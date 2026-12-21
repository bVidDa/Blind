<#
.SYNOPSIS
Full 100% Lean 4 audit across all 11 BlindTheory modules and key theorems.

.DESCRIPTION
Phase 0: Anti-drift check verifying every lean/**/*.lean file on disk equals $AllModules.
Phase 1: Comment- and string-aware static scan rejecting forbidden constructs and linter disables.
Phase 2: Strict zero-warning parallel DAG .olean compilation with optional -SkipUpToDate cache.
Phase 3: Single-session `lean --stdin -R lean` `#print axioms` audit across all 10 theory/theorem modules.
Optional `-WithCorpus`: also executes `python -B scripts/lean4_v240_corpus.py`.
#>
[CmdletBinding()]
param(
    [int]$Jobs = 0,
    [switch]$SkipUpToDate,
    [switch]$WithCorpus
)

$ErrorActionPreference = "Stop"
if ($Jobs -le 0) {
    $Jobs = [Math]::Max(1, [Math]::Min([Environment]::ProcessorCount, 12))
}

$Root = Split-Path -Parent $PSScriptRoot
$IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
$LeanExeName = if ($IsWin) { "lean.exe" } else { "lean" }
$LeanBin = Join-Path (& lean --print-prefix).Trim() "bin"
$lean = Join-Path $LeanBin $LeanExeName
$OutDir = Join-Path (Join-Path $Root "target") "lean"
New-Item -ItemType Directory -Force -Path (Join-Path $OutDir "BlindTheory") | Out-Null
New-Item -ItemType Directory -Force -Path (Join-Path (Join-Path $OutDir "BlindTheory") "Theorems") | Out-Null

$AllModules = @(
    "BlindTheory/Semantics",
    "BlindTheory/Invariants",
    "BlindTheory/Its",
    "BlindTheory/Theorems/OneOpBound",
    "BlindTheory/Theorems/L1H1D0Decidable",
    "BlindTheory/Theorems/TwoOpDecidable",
    "BlindTheory/Theorems/UniversalBct340",
    "BlindTheory/Theorems/UniversalCts785",
    "BlindTheory/Theorems/UniversalRc2cmCanon222",
    "BlindTheory/Theorems/UniversalRc2cmD0254",
    "Audit"
)

$AuditTheorems = @(
    # BlindTheory.Semantics (8)
    "BlindTheory.Semantics.runSteps_zero", "BlindTheory.Semantics.runSteps_one",
    "BlindTheory.Semantics.runSteps_succ", "BlindTheory.Semantics.runSteps_add",
    "BlindTheory.Semantics.runSteps_mul", "BlindTheory.Semantics.checkPrefixPos_sound",
    "BlindTheory.Semantics.checkRunAndPos_eq", "BlindTheory.Semantics.checkRunAndPos_pos",
    # BlindTheory.Invariants (8)
    "BlindTheory.Invariants.inductive_invariant_never_zero",
    "BlindTheory.Invariants.prefixed_invariant_never_zero",
    "BlindTheory.Invariants.periodic_invariant_never_zero",
    "BlindTheory.Invariants.farkas_dual_never_zero",
    "BlindTheory.Invariants.homogeneous_scaling_never_zero",
    "BlindTheory.Invariants.projection_lift_never_zero",
    "BlindTheory.Invariants.nat_pigeonhole",
    "BlindTheory.Invariants.finite_pigeonhole_orbit",
    # BlindTheory.Its (7)
    "BlindTheory.Its.Reach.trans", "BlindTheory.Its.inductive_safety",
    "BlindTheory.Its.ranking_termination", "BlindTheory.Its.finite_step_termination",
    "BlindTheory.Its.dag_depth_termination", "BlindTheory.Its.per_loc_safety",
    "BlindTheory.Its.per_loc_ranking",
    # OneOpBound (3)
    "BlindOneOpL0Bound.one_op_l0_idempotent",
    "BlindOneOpL0Bound.one_op_l0_stabilizes",
    "BlindOneOpL0Bound.one_op_cannot_step_twice",
    # L1H1D0Decidable (7)
    "BlindL1H1D0Decidable.projBool_stepOp",
    "BlindL1H1D0Decidable.single_op_support_idempotent",
    "BlindL1H1D0Decidable.projBool_iterBody_idemp",
    "BlindL1H1D0Decidable.projBool_stepCall",
    "BlindL1H1D0Decidable.l1h1_d0_support_idemp_decidable",
    "BlindL1H1D0Decidable.l1h1_d0_single_op_body_decidable",
    "BlindL1H1D0Decidable.sampleProg_decidable",
    # TwoOpDecidable (6)
    "BlindTwoOpDecidable.nat_pigeonhole",
    "BlindTwoOpDecidable.zero_delta_decidable",
    "BlindTwoOpDecidable.weighted_bounded_core_mass_decidable",
    "BlindTwoOpDecidable.check_prime_sound",
    "BlindTwoOpDecidable.all_771_count",
    "BlindTwoOpDecidable.all_771_k2_primes_decidable",
    # UniversalBct340 (7)
    "BlindUniversalBCT.stepPass_eq_flat",
    "BlindUniversalBCT.control_token_conserved_bct",
    "BlindUniversalBCT.halt_fixed_point",
    "BlindUniversalBCT.init_to_active",
    "BlindUniversalBCT.fetch_to_rem",
    "BlindUniversalBCT.bct_step_halts",
    "BlindUniversalBCT.bct_step_simulates",
    # UniversalCts785 (12)
    "BlindUniversalCTS.inc_sound", "BlindUniversalCTS.jzdec_z_sound",
    "BlindUniversalCTS.jzdec_nz_sound", "BlindUniversalCTS.jzdec_inc_nz_sound",
    "BlindUniversalCTS.jzdec_inc_zinc_nz_sound", "BlindUniversalCTS.shadow_commit_sound",
    "BlindUniversalCTS.inactive_op_noop", "BlindUniversalCTS.stepPass_eq_flat",
    "BlindUniversalCTS.stepPass_simulates_fused_bounded",
    "BlindUniversalCTS.runSteps_simulates_fused",
    "BlindUniversalCTS.control_token_conserved", "BlindUniversalCTS.halt_fixed_point",
    # UniversalRc2cmCanon222 (6)
    "BlindUniversalRc2cmCanon.stepCallCBody_tok",
    "BlindUniversalRc2cmCanon.stepCallC_tok",
    "BlindUniversalRc2cmCanon.halt_fixed_point",
    "BlindUniversalRc2cmCanon.rc2cm_canon_step_simulates",
    "BlindUniversalRc2cmCanon.rc2cmStep_preserves_valid",
    "BlindUniversalRc2cmCanon.rc2cm_canon_run_simulates",
    # UniversalRc2cmD0254 (6)
    "BlindUniversalRc2cmD0.stepCallCBody_tok",
    "BlindUniversalRc2cmD0.stepCallC_tok",
    "BlindUniversalRc2cmD0.halt_fixed_point_zero",
    "BlindUniversalRc2cmD0.halt_fixed_point_drained",
    "BlindUniversalRc2cmD0.halt_drain_s0",
    "BlindUniversalRc2cmD0.rc2cm_d0_step_simulates"
)

$AllowedAxioms = @("propext", "Classical.choice", "Quot.sound")
$ForbiddenRe = [regex]'\b(sorry|axiom|admit|unsafe|implemented_by|ofReduceBool|trustCompiler|native_decide|partial|Mathlib)\b'
$LinterDisableRe = [regex]'set_option\s+linter\.[A-Za-z0-9_.]+\s+false\b'

function Strip-LeanComments {
    param([string]$Text)
    $sb = New-Object System.Text.StringBuilder($Text.Length)
    $n = $Text.Length
    $i = 0
    $blockDepth = 0
    $inLine = $false
    $inString = $false
    while ($i -lt $n) {
        $c = $Text[$i]
        $next = if ($i + 1 -lt $n) { $Text[$i + 1] } else { [char]0 }
        if ($inLine) {
            if ($c -eq "`n") {
                $inLine = $false
                [void]$sb.Append($c)
            }
            $i++
        } elseif ($blockDepth -gt 0) {
            if ($c -eq '/' -and $next -eq '-') {
                $blockDepth++
                $i += 2
            } elseif ($c -eq '-' -and $next -eq '/') {
                $blockDepth--
                $i += 2
            } else {
                if ($c -eq "`n") { [void]$sb.Append($c) }
                $i++
            }
        } elseif ($inString) {
            if ($c -eq '\' -and $i + 1 -lt $n) {
                $i += 2
            } else {
                if ($c -eq '"') {
                    $inString = $false
                    [void]$sb.Append('"')
                } elseif ($c -eq "`n") {
                    [void]$sb.Append($c)
                }
                $i++
            }
        } else {
            if ($c -eq '-' -and $next -eq '-') {
                $inLine = $true
                $i += 2
            } elseif ($c -eq '/' -and $next -eq '-') {
                $blockDepth = 1
                $i += 2
            } elseif ($c -eq '"') {
                $inString = $true
                [void]$sb.Append('"')
                $i++
            } else {
                [void]$sb.Append($c)
                $i++
            }
        }
    }
    return $sb.ToString()
}

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $pathSep = [System.IO.Path]::PathSeparator
    $env:PATH = "$LeanBin$pathSep$env:PATH"
    $env:LEAN_PATH = $OutDir
    $leanDir = Join-Path $Root "lean"

    Write-Host "==> 0. Anti-drift check ($($AllModules.Count) modules)" -ForegroundColor Cyan
    $discovered = @(Get-ChildItem -Path $leanDir -Recurse -Filter *.lean |
        ForEach-Object {
            ($_.FullName.Substring($leanDir.Length + 1) -replace '\.lean$', '') -replace '\\', '/'
        })
    if ($discovered.Count -ne $AllModules.Count) {
        throw "Lean file count drift: disk has $($discovered.Count) files, audit expects $($AllModules.Count)"
    }
    foreach ($d in $discovered) {
        if ($AllModules -notcontains $d) { throw "Unaudited Lean module on disk: lean/$d.lean" }
    }
    Write-Host "  [ok] 11/11 modules match disk exactly"

    Write-Host "==> 1. Static forbidden-construct & linter scan ($($AllModules.Count) Lean files)" -ForegroundColor Cyan
    foreach ($mod in $AllModules) {
        $modRel = $mod -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $src = Join-Path $leanDir "$modRel.lean"
        $stripped = Strip-LeanComments ([System.IO.File]::ReadAllText($src))
        $lines = $stripped -split "`r?`n"
        for ($ln = 0; $ln -lt $lines.Length; $ln++) {
            $m = $ForbiddenRe.Match($lines[$ln])
            if ($m.Success) {
                throw "Forbidden construct '$($m.Value)' in lean/$mod.lean:$($ln + 1): $($lines[$ln].Trim())"
            }
            $lm = $LinterDisableRe.Match($lines[$ln])
            if ($lm.Success) {
                throw "Disallowed linter suppression '$($lm.Value)' in lean/$mod.lean:$($ln + 1): $($lines[$ln].Trim())"
            }
        }
    }
    Write-Host "  [ok] 0 forbidden constructs and 0 linter disables across $($AllModules.Count)/$($AllModules.Count) files"

    Write-Host "==> 2. Strict zero-warning parallel DAG compilation ($($AllModules.Count) modules, jobs=$Jobs)" -ForegroundColor Cyan
    $totalSw = [System.Diagnostics.Stopwatch]::StartNew()
    $modSet = New-Object 'System.Collections.Generic.HashSet[string]'
    foreach ($m in $AllModules) { [void]$modSet.Add($m) }
    $deps = @{}
    $rdeps = @{}
    $indeg = @{}
    foreach ($m in $AllModules) {
        $deps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $rdeps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $indeg[$m] = 0
    }
    foreach ($m in $AllModules) {
        $mRel = $m -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $mSrc = Join-Path $leanDir "$mRel.lean"
        foreach ($line in [System.IO.File]::ReadAllLines($mSrc)) {
            if ($line -match '^\s*import\s+([A-Za-z0-9_.]+)') {
                $imp = $Matches[1] -replace '\.', '/'
                if ($modSet.Contains($imp)) {
                    $deps[$m].Add($imp)
                    $rdeps[$imp].Add($m)
                    $indeg[$m]++
                }
            }
        }
    }

    $prio = @{}
    function Get-ChainHeight([string]$m) {
        if ($prio.ContainsKey($m)) { return $prio[$m] }
        $best = 0
        foreach ($nxt in $rdeps[$m]) {
            $h = 1 + (Get-ChainHeight $nxt)
            if ($h -gt $best) { $best = $h }
        }
        $prio[$m] = $best
        return $best
    }
    foreach ($m in $AllModules) { [void](Get-ChainHeight $m) }

    $maxSrcTicks = @{}
    function Get-TransitiveSrcTicks([string]$m) {
        if ($maxSrcTicks.ContainsKey($m)) { return $maxSrcTicks[$m] }
        $mRel = $m -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $best = [System.IO.File]::GetLastWriteTimeUtc((Join-Path $leanDir "$mRel.lean")).Ticks
        foreach ($u in $deps[$m]) {
            $ut = Get-TransitiveSrcTicks $u
            if ($ut -gt $best) { $best = $ut }
        }
        $maxSrcTicks[$m] = $best
        return $best
    }
    if ($SkipUpToDate) {
        foreach ($m in $AllModules) { [void](Get-TransitiveSrcTicks $m) }
    }

    $ready = New-Object 'System.Collections.Generic.List[string]'
    foreach ($m in $AllModules) {
        if ($indeg[$m] -eq 0) { $ready.Add($m) }
    }
    $running = New-Object 'System.Collections.Generic.List[object]'
    $completed = 0
    $rebuilt = 0
    $cached = 0
    $wasRebuilt = @{}
    try {
        while ($ready.Count -gt 0 -or $running.Count -gt 0) {
            while ($ready.Count -gt 0 -and $running.Count -lt $Jobs) {
                $bestIdx = 0
                $bestH = $prio[$ready[0]]
                for ($k = 1; $k -lt $ready.Count; $k++) {
                    $kh = $prio[$ready[$k]]
                    if ($kh -gt $bestH) { $bestH = $kh; $bestIdx = $k }
                }
                $mod = $ready[$bestIdx]
                $ready.RemoveAt($bestIdx)
                $modRel = $mod -replace '/', [System.IO.Path]::DirectorySeparatorChar
                $src = Join-Path $leanDir "$modRel.lean"
                $olean = Join-Path $OutDir "$modRel.olean"

                $upToDate = $false
                if ($SkipUpToDate -and (Test-Path -LiteralPath $olean)) {
                    $upstreamRebuilt = $false
                    foreach ($u in $deps[$mod]) {
                        if ($wasRebuilt[$u]) { $upstreamRebuilt = $true; break }
                    }
                    if (-not $upstreamRebuilt) {
                        $oleanTicks = [System.IO.File]::GetLastWriteTimeUtc($olean).Ticks
                        if ($oleanTicks -ge $maxSrcTicks[$mod]) { $upToDate = $true }
                    }
                }
                if ($upToDate) {
                    $wasRebuilt[$mod] = $false
                    $cached++
                    $completed++
                    Write-Host ("  [ok] {0,-42} (cached)" -f ($mod -replace '/', '.'))
                    foreach ($nxt in $rdeps[$mod]) {
                        $indeg[$nxt]--
                        if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                    }
                    continue
                }

                $psi = New-Object System.Diagnostics.ProcessStartInfo
                $psi.FileName = $lean
                $psi.Arguments = "-R lean -o `"$olean`" `"$src`""
                $psi.WorkingDirectory = $Root
                $psi.UseShellExecute = $false
                $psi.RedirectStandardOutput = $true
                $psi.RedirectStandardError = $true
                $psi.EnvironmentVariables["LEAN_PATH"] = $OutDir
                $sw = [System.Diagnostics.Stopwatch]::StartNew()
                $proc = [System.Diagnostics.Process]::Start($psi)
                $running.Add([PSCustomObject]@{
                    Mod = $mod
                    Proc = $proc
                    OutTask = $proc.StandardOutput.ReadToEndAsync()
                    ErrTask = $proc.StandardError.ReadToEndAsync()
                    Sw = $sw
                })
            }
            if ($running.Count -gt 0) {
                $anyDone = $false
                for ($r = $running.Count - 1; $r -ge 0; $r--) {
                    $job = $running[$r]
                    if ($job.Proc.HasExited) {
                        $anyDone = $true
                        $job.Proc.WaitForExit()
                        $job.Sw.Stop()
                        $stdout = $job.OutTask.GetAwaiter().GetResult()
                        $stderr = $job.ErrTask.GetAwaiter().GetResult()
                        $code = $job.Proc.ExitCode
                        $job.Proc.Dispose()
                        $running.RemoveAt($r)
                        $combined = @($stdout, $stderr) -join "`n"
                        if ($code -ne 0) {
                            throw "Lean compilation failed on lean/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        if ($combined.Trim().Length -gt 0) {
                            throw "Warnings/output on lean/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        Write-Host ("  [ok] {0,-42} ({1,4} ms)" -f ($job.Mod -replace '/', '.'), $job.Sw.ElapsedMilliseconds)
                        $wasRebuilt[$job.Mod] = $true
                        $rebuilt++
                        $completed++
                        foreach ($nxt in $rdeps[$job.Mod]) {
                            $indeg[$nxt]--
                            if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                        }
                    }
                }
                if (-not $anyDone) { [System.Threading.Thread]::Sleep(20) }
            }
        }
        if ($completed -ne $AllModules.Count) {
            throw "Lean DAG cycle or unresolved dependency: compiled $completed/$($AllModules.Count) modules"
        }
    } finally {
        foreach ($job in $running) {
            try { if (-not $job.Proc.HasExited) { $job.Proc.Kill() } } catch {}
            try { $job.Proc.Dispose() } catch {}
        }
    }
    $totalSw.Stop()

    Write-Host "==> 3. Single-session kernel axiom audit ($($AuditTheorems.Count) theorems)" -ForegroundColor Cyan
    $stdinLines = New-Object System.Collections.Generic.List[string]
    $stdinLines.Add("import Audit")
    foreach ($thm in $AuditTheorems) {
        $stdinLines.Add("#print axioms $thm")
    }
    $auditOut = (($stdinLines -join "`n") + "`n") | & $lean --stdin -R lean 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "Kernel axiom audit failed:`n$($auditOut -join "`n")"
    }

    $seen = New-Object 'System.Collections.Generic.HashSet[string]'
    foreach ($line in $auditOut) {
        $text = $line.ToString()
        if ($text -match "sorryAx|ofReduceBool|trustCompiler") {
            throw "Disallowed axiom detected: $text"
        }
        if ($text -match "^'([^']+)' does not depend on any axioms$") {
            [void]$seen.Add($Matches[1])
        } elseif ($text -match "^'([^']+)' depends on axioms: \[([^\]]+)\]$") {
            [void]$seen.Add($Matches[1])
            foreach ($ax in ($Matches[2] -split ",\s*")) {
                if ($AllowedAxioms -notcontains $ax) {
                    throw "Non-standard axiom '$ax' in: $text"
                }
            }
        } elseif ($text.Trim().Length -gt 0) {
            throw "Unexpected axiom audit output: $text"
        }
    }
    foreach ($thm in $AuditTheorems) {
        if (-not $seen.Contains($thm)) { throw "Missing theorem in axiom audit output: $thm" }
    }
    if ($seen.Count -ne $AuditTheorems.Count) {
        throw "Expected $($AuditTheorems.Count) audited theorems, saw $($seen.Count)"
    }

    Write-Host ("LEAN FULL AUDIT PASSED: {0}/{0} modules ({1} rebuilt, {2} cached, {3} ms), {4}/{4} theorems, 0 warnings, standard axioms only." -f $AllModules.Count, $rebuilt, $cached, $totalSw.ElapsedMilliseconds, $seen.Count) -ForegroundColor Green

    if ($WithCorpus) {
        Write-Host "==> 4. Live Lean 4 corpus verification" -ForegroundColor Cyan
        $env:PYTHONPATH = "$Root\python;$Root"
        python -B (Join-Path $Root "scripts\lean4_v240_corpus.py")
        if ($LASTEXITCODE -ne 0) {
            throw "lean4_v240_corpus.py failed with exit code $LASTEXITCODE"
        }
    }
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
