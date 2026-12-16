<#
.SYNOPSIS
Fast parallel build & test orchestrator for Blind.

.DESCRIPTION
Splits Rust tests into a fast parallel pass (for ~97% of tests, including Lean 4 / Z3)
and a short serial pass (`--test-threads=1`) strictly for microsecond-latency checks,
then executes Python tests in parallel via `scripts/run_py_tests.py`.

.EXAMPLE
.\scripts\fast_check.ps1 -Mode Quick
.\scripts\fast_check.ps1 -Mode Release -Backends both
.\scripts\fast_check.ps1 -Mode Full
#>
[CmdletBinding()]
param(
    [ValidateSet("Quick", "Release", "Full")]
    [string]$Mode = "Release",
    [ValidateSet("pyo3", "ctypes", "both")]
    [string]$Backends = "both",
    [switch]$SkipBuild,
    [int]$PyJobs = 8
)

$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path -Parent $PSScriptRoot
Set-Location $RepoRoot

$Timings = [System.Collections.Generic.List[object]]::new()
function Invoke-Step {
    param([string]$Label, [scriptblock]$Body)
    Write-Host "`n>>> $Label" -ForegroundColor Cyan
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    & $Body
    if ($LASTEXITCODE -ne 0) {
        throw "Step '$Label' failed with exit code $LASTEXITCODE"
    }
    $sw.Stop()
    $Timings.Add([pscustomobject]@{ Step = $Label; Seconds = [math]::Round($sw.Elapsed.TotalSeconds, 2) })
}

$SerialCoreFilters = @(
    "d0_algebraic_ring",
    "hierarchy_comp_accel",
    "wave52_birkhoff_b4_deg9_and_deg10_tipl_synthesis",
    "hierarchy_hoist",
    "l0_pair_phases",
    "l0_res_fast",
    "hierarchy_l2_compose",
    "hierarchy_fast_eval"
)

if ($Mode -eq "Quick") {
    Invoke-Step "Rust fast-test (parallel)" {
        cargo test --profile fast-test --workspace
    }
    Invoke-Step "Python tests (parallel, pyo3)" {
        python -B scripts/run_py_tests.py --backend pyo3 --jobs $PyJobs
    }
} else {
    if (-not $SkipBuild) {
        Invoke-Step "Cargo build --release --workspace + sync _core.pyd & blind_ffi.dll" {
            cargo build --release --workspace
            if ($LASTEXITCODE -ne 0) { return }
            cargo build --release -p blind-py --features extension-module
            if ($LASTEXITCODE -ne 0) { return }
            Copy-Item -LiteralPath target\release\_core.dll -Destination python\blind_tipl\_core.pyd -Force
            Copy-Item -LiteralPath target\release\blind_ffi.dll -Destination python\blind_tipl\blind_ffi.dll -Force
        }
    }

    Invoke-Step "Rust non-core crates --release (parallel)" {
        cargo test --release -p blind-bigint -p blind-codec -p blind-cone -p blind-ir -p blind-its -p blind-bb -p blind-circuit -p blind-ehrhart -p blind-table -p blind-store -p blind-dispatch -p blind-ffi -p blind-cli -p blind-py -p blind-wasm
    }

    Invoke-Step "Rust blind-core functional/Lean/Z3 --release (parallel)" {
        $skipArgs = @()
        foreach ($f in $SerialCoreFilters) {
            $skipArgs += "--skip"
            $skipArgs += $f
        }
        cargo test --release -p blind-core -- @skipArgs
    }

    Invoke-Step "Rust blind-core latency-sensitive tests --release (serial)" {
        foreach ($f in $SerialCoreFilters) {
            cargo test --release -p blind-core --test suite $f -- --test-threads=1
            if ($LASTEXITCODE -ne 0) { return }
        }
    }

    Invoke-Step "Python tests (parallel, $Backends)" {
        python -B scripts/run_py_tests.py --backend $Backends --jobs $PyJobs
    }

    if ($Mode -eq "Full") {
        Invoke-Step "Rust 100k SQLite v5 WAL audit" {
            cargo test --release -p blind-store --test suite scale_100k_pids_sqlite_v5_wal_audit -- --ignored --test-threads=1
        }
        Invoke-Step "cargo fmt --check + clippy -D warnings + wasm32 + ruff" {
            cargo fmt --check
            if ($LASTEXITCODE -ne 0) { return }
            cargo clippy --workspace --all-targets -- -D warnings
            if ($LASTEXITCODE -ne 0) { return }
            cargo check -p blind-cone -p blind-table -p blind-core -p blind-its -p blind-circuit -p blind-bb -p blind-ehrhart -p blind-dispatch -p blind-wasm --target wasm32-unknown-unknown
            if ($LASTEXITCODE -ne 0) { return }
            cargo check -p blind-dispatch --features extended --target wasm32-unknown-unknown
            if ($LASTEXITCODE -ne 0) { return }
            cargo check -p blind-store --no-default-features --target wasm32-unknown-unknown
            if ($LASTEXITCODE -ne 0) { return }
            ruff check python tests scripts benchmarks
        }
        Invoke-Step "Lean 4.36.0 full kernel corpus (>= 155/155)" {
            $env:PYTHONPATH = "$RepoRoot\python;$RepoRoot"
            python -B scripts/lean4_v240_corpus.py
        }
    }
}

Write-Host "`n=== Timing Summary ($Mode) ===" -ForegroundColor Green
$Timings | Format-Table -AutoSize
$total = ($Timings | Measure-Object -Property Seconds -Sum).Sum
Write-Host ("Total wall: {0:N2}s" -f $total) -ForegroundColor Green
