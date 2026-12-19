# North Star Benchmarks (`BENCHMARKS.md`)

Blind replaces synthetic 64-bit PID censuses as an optimization target with **5 reproducible North Star suites** measured on real wall-clock time, throughput, RAM footprint, and SQLite disk roundtrip. Orthogonal engine coverage is tracked separately via `blind census`.

## Suites

1. **`d0_core`**: Uniform D0 matrices, wide functional permutations, Cayley-Hamilton cores (Fibonacci), branching `GuardFlowPlan` cycles at $T = 10^9$, and a 12-variable 3-block SCC D0 system (`d0_scc_12var_T1e9`).
2. **`l0_deltas`**: Nonrenewable/finite-supply transitions to D0 (`pid1771_T1e12_stop`), Type A (`DeltaClosed`: `1879`, `2402`, `2420`), quadratic dynamic induction (`quadratic_induction_T1e6`), dormant-delta D0 wakeup handoff (`dormant_delta_d0_wake_T5183`), and 1M-step multi-stage CRT pulse relay (`dormant_delta_crt_1M_steps`).
3. **`hierarchy_tipl`**: Multi-level TIPL workloads (`arithmetic`, `binomial_inverse`, `stern_brocot`, `counter_machine`) including `$divmod`, `$triangular`, `$binomial_inv2`, and full parse+eval.
4. **`mnemotechnics`**: Cold cook vs warm RAM reuse, SQLite WAL reload (`50_pids_sqlite_wal_reload_eval`), incremental dirty-only delta persistence (`50_plus_10_incremental_delta_save`), and attached WAL session flushing (`attached_wal_incremental_flush_10`) with `tracked_bytes` and payload disk reporting.
5. **`throughput_corpus`**: High-volume `analyze` + `apply` throughput (`200_mixed_pids_analyze_eval_T5`) measured in PIDs/s and retained RAM.

## Running Benchmarks & Census

```powershell
# Build release engine + CLI first
cargo build --release

# Run North Star suites (smoke | quick | full)
$env:PYTHONPATH = "python"
python benchmarks/run.py --mode quick

# Save a baseline and compare against it (prints speedup ratios and dRAM/dDisk KiB)
python benchmarks/run.py --mode full --save benchmarks/results/baseline.json
python benchmarks/run.py --mode quick --compare benchmarks/results/baseline.json

# Run parallel orthogonal structural coverage census (L0 or canonical) + ROBDD quotienting
.\target\release\blind.exe census --l0 --start 1 --count 1000000 --quotient
.\target\release\blind.exe census --start 1 --count 1000000 --quotient
```

## `v3.2.0` Measured Baselines

Windows x64 (16 logical CPUs), Lean `4.37.0`, 13-crate workspace:

| Workload | Measured Result | Notes |
| :--- | ---: | :--- |
| Canonical census (`1..=2,000,000`, `limits=None`) | **`15.88M PIDs/s`** (`0.1259 s`) | `0` `GeneralHierarchical`, `306,856` `BoundedMacroL0`, `100%` parity |
| Warm Rust suite (`cargo test --profile fast-test --workspace`) | **`15.86 s`** (`707` passed, `0` failed) | `2.6×` faster than prior 16-crate baseline |
| Dual-backend Python suite (`--backend both --jobs 8`) | **`9.43 s`** (`532/532` PASS) | `pyo3` `266/266` == `ctypes` `266/266` |
| `scripts/audit_all_lean.ps1` (`lean/BlindTheory/`, `11/11` mods) | **`4.78 s`** cold / **`0.46 s`** warm | `68/68` `#print axioms` clean, `0` warnings (`26 ms` cached) |
| `scripts/lean4_v240_corpus.py` (`132/132` mods, `154/154` thms) | **`8.77 s`** wall (16 workers) | `1,905` public theorems `#print axioms` clean, `0` warnings |
| `FRACTRAN -> MultiLocIts` Conway `PRIMEGAME` (14 fracs) | **`846 µs`** (`NeverHalts`) | Verified live in Lean `4.37.0` (`0` warnings, standard axioms) |
| `FRACTRAN -> MultiLocIts` Conway `ADDER` / `MULT` ($\forall a, b \ge 0$) | **`562 µs`** / **`36.9 ms`** (`Terminates`) | 2-level lex `PerLocRanking` + live Lean `4.37.0` |
| 100k SQLite WAL v5 `DiskStore` audit | **`8.45 s`** (`PASS`) | Schema v5 unchanged |

## RC2 internal benchmarks (rc1.2 to rc1.3)

Windows x64, release builds, PyO3 unless specified. The reference extension
was built from `d455ffe`. Alternate the order of the two extensions in fresh
processes. Use `python -B benchmarks/run.py --mode full` for 64 pairs,
16 on each of logical processors 0, 2, 4 and 6. Keep both versions on the
same logical processor for each pair.
Take the median of each case's p50 values per version, then the geometric
mean of the new/old ratios in each suite. Negative changes mean less time.
The geometric mean speedup across all 24 cases was **1.091×**. A separate quick run matched all
24 cases at 1.091×. Single-processor controls below used logical processor 2.

| Suite | Full latency change | Repeated blocks |
|---|---:|---:|
| d0_core | −19.97% | −12.40% |
| l0_deltas | −1.05% | −2.52% |
| hierarchy_xd | −8.59% | −7.79% |
| mnemotechnics | −2.37% | — |
| throughput_corpus | −8.29% | −8.18% |

To check timer sensitivity, measure the same callables in 31 blocks after
ten warmups, alternating another 16 process pairs. Each block contains 250
calls for D0 and L0, 100 for hierarchy and 30 for throughput. File operations
stay in the full run. The only increase among the 24 full case
medians was the million-step CRT relay, 8.3 to 8.4 µs (+1.20%).
In repeated blocks it took 8.02 to 7.80 µs. The 200-PID batch fell from
122.50 to 112.35 µs. The counter-machine script went from 12.375 to
8.40 µs after bounding the work of short nested delta calls.

As a further control, alternate individual blocks between two fresh
interpreters, reversing the starting version every block. Use 24 process
pairs and 20 blocks per pair. Block sizes are 256, 128, 64 and 4 calls for
D0, L0, hierarchy and throughput respectively. For PyO3 the latency changes
were −12.28%, −2.95%, −6.49% and −7.68%. With ctypes they were −12.89%, −1.19%, −5.69% and
+0.29%. The small-PID GIL optimization applies to PyO3 only. Individual
cases vary by timing method. In this interleaved check, triangular took
4.12% longer, compared with a 13.79% reduction in the full run.

The native 25 µs `pos_fir_h4_T100` test is sensitive to host load. One
release run exceeded the threshold at 38.67 µs. Seven isolated runs on
processor 2 measured 21.92 to 22.78 µs. The full serial rerun passed the original
threshold. With the Python bridge included, the median time changed by
−0.66% over 16 PyO3 process pairs.

### Retained memory and SQLite

| Pool workload | rc1.2 bytes | rc1.3 bytes | Reduction |
|---|---:|---:|---:|
| 200 mixed PIDs | 149,976 | 118,640 | 20.89% |
| 50 PIDs | 57,148 | 50,736 | 11.22% |
| Period 4, T = 10⁹ | 21,893 | 8,105 | 62.98% |
| Period 5, T = 10⁹ | 18,837 | 6,817 | 63.81% |
| Period 6, T = 10⁹ | 67,893 | 21,845 | 67.82% |

These are pool-accounted bytes. They exclude Python objects and process
overhead. On this target the inline size of `PortSignature` fell from 128 to
40 bytes and `RegionIr` from 192 to 104 bytes. The North Star disk payloads
were unchanged. Each version opened a SQLite v5 database with 10,000 L0
PIDs from the other, appended 100 PIDs and saved again with zero dirty rows.
Both directions went from 629,303 to 636,487 payload bytes and passed
`quick_check` and 200 oracle comparisons on reload. With a 1 MiB pool the
reported load count rose from 7,499 to 11,127 entries. The separate
release audit over 100,011 PIDs measured 0.0891 ms p50 and 0.1548 ms p95
for `load_selected` with a 2 ms p95 limit.

### Shared atlas queries

Run `python -B benchmarks/sequence_batches.py --rounds 21` on rc1.3 with
`BLIND_FORCE_CTYPES` set to 0 and 1. Compare ten individual queries on
one atlas with `query_orbit_batch` on the same inputs, seed (1, 1) and
five ranked results. Timings are median microseconds per prefix. The
400-PID case includes one index build and teardown per group in both
arms. The 4,000-PID case uses an existing index.

| Binding | L0 PIDs | Individual | Grouped | Speedup |
|---|---:|---:|---:|---:|
| PyO3 | 400 | 777.30 | 279.06 | 2.79× |
| ctypes | 400 | 1,639.86 | 389.18 | 4.21× |
| PyO3 | 4,000 | 5,327.82 | 221.12 | 24.09× |
| ctypes | 4,000 | 12,672.10 | 266.88 | 47.48× |

Rust alone took 5,159.5 versus 966.5 µs per group on the existing
4,000-PID index. A separate counting allocator reported a peak of
186,640 versus 7,916 additional live heap bytes during the queries,
excluding stack, inputs and the prebuilt pool and index. These Rust runs
checked 1,440 results against scalar calls. In the 400-PID
all-miss case both used 1,504 bytes. The Python bridge has a small fixed
cost. With 4,000 PIDs and only misses, the peak traced by `tracemalloc`
rose from 5,532 to 6,704 bytes with PyO3 and 5,628 to 9,173 bytes with
ctypes. Unbounded rankings use individual queries.

### Certified periodic powers

Run `python -B benchmarks/periodic_d0.py --rounds 31` for each release.
Use 12 alternating process pairs and take the median of process medians.
The period tests vary T around 10⁹ and check all residues against a formula.
Cold timings include pool creation, analysis and teardown. Synthesis is
excluded. Hot timings reuse a prepared program. Units are µs per evaluation.
Ratios use the timings before rounding for display.

| Workload | rc1.2 | rc1.3 | Speedup |
|---|---:|---:|---:|
| Period 4, hot | 147.25 | 1.99 | 74.09× |
| Period 4, cold | 169.40 | 22.30 | 7.60× |
| Period 5, hot | 138.63 | 1.24 | 112.03× |
| Period 5, cold | 159.35 | 19.00 | 8.39× |
| Period 6, hot | 688.54 | 3.53 | 194.98× |
| Period 6, cold | 727.15 | 40.10 | 18.13× |
| Shifted Fibonacci, cold, T = 20,000 | 79.83 | 46.71 | 1.71× |

The same harness checks functional and branching controls at widths 12,
19 and 48. All six improved, with speedups ranging from 1.33× to
2.55×. The width-48 branching chain went from 49.22 to 35.13 µs.
A separate differential run compared 3,456 outcomes
across the three periods, including STOP results, errors, tight budgets,
large inputs and horizons beyond u64. All matched. See
[ADR 0019](adr/0019-compact-ports-orbit-batches-and-periods.md) for the
conditions and fallback paths.

## RC2 internal sequence benchmarks (rc1.1 to rc1.2)

Use the release build with `python -B benchmarks/sequence_batches.py --rounds 41`.
Set `BLIND_FORCE_CTYPES=1` for the other binding. Each process interleaves the
variants in seeded random order, checks complete results and discards a warmup.
These are local Windows x64 measurements. The table gives the median of five PyO3 process medians
in microseconds per item. The baseline uses separate scalar calls on the
same rc1.2 build. The last two rows isolate observation and index construction.

| Input | Separate | Grouped | Speedup |
|---|---:|---:|---:|
| One Fibonacci prefix | 59.90 | 60.80 | 0.99× |
| Fibonacci and Lucas | 59.85 | 32.00 | 1.87× |
| 32 seeds, one recurrence | 60.61 | 5.55 | 10.92× |
| 32 seeds, four recurrences | 65.72 | 11.55 | 5.69× |
| 32 seeds, five cyclic recurrences | 65.70 | 35.63 | 1.84× |
| 16 distinct matrices | 66.38 | 65.72 | 1.01× |
| 10 seeds above 128 bits | 87.75 | 38.95 | 2.25× |
| Full local OEIS catalog, 30 entries | 40.41 | 38.26 | 1.06× |
| Three predictions for each of 29 solved prefixes | 7.66 | 2.63 | 2.91× |
| Ten L0 queries over 400 PIDs | 2384.24 | 810.52 | 2.94× |

Use the scalar API for a single sequence. On distinct matrices, disabling
template retention took 64.58 µs per item. Group inputs with related transitions when possible.
A separate ctypes run (21 rounds) measured 7.26× on one recurrence and 4.49×
on four. The atlas comparison measures two existing API usage patterns and
includes pool construction and cleanup. Prediction timings exclude synthesis.

### North Star control

The quick run matched all 24 cases at 1.008× overall. For the release comparison,
alternate rc1.1 and rc1.2 PyO3 extensions in fresh processes, using
`python benchmarks/run.py --mode full` for each arm. Across 16 pairs, take
the median p50 per case, then the geometric mean of the case time ratios
within each suite. Negative changes indicate lower latency.

| Suite | Time change vs rc1.1 |
|---|---:|
| d0_core | −0.66% |
| l0_deltas | −1.98% |
| hierarchy_xd | −3.23% |
| mnemotechnics | −1.40% |
| throughput_corpus | −11.00% |

All reported RAM and SQLite sizes matched in every pair. This measures the
existing pool and disk workloads. The new batch's 8 KiB ceiling covers estimated
template storage only, as specified in [ADR 0018](adr/0018-sequence-batches.md).
The PyO3 tuple conversion also removes one temporary vector per state.

Individual measurements fluctuate. The largest increase in the full comparison
was `xd_triangular_100k` (2.60 to 2.65 µs). A follow-up across 16 process
pairs timed 31 blocks of 100 calls per case in the hierarchy suite. The
increase did not reproduce (2.501 vs 2.396 µs, rc1.1 followed by rc1.2).
A separate D0 and L0 control timed 31 blocks of 250 calls after warmup,
alternating 48 process pairs. PID 7 took 0.356 vs 0.333 µs and quadratic
induction took 7.468 vs 7.441 µs (rc1.1 followed by rc1.2). No case in that control had a higher
median. These local results cannot guarantee a speedup for every input or host.

Both bindings reproduced 1,252 scalar descriptors from rc1.1 across four
limit combinations. Six batch budgets gave 7,512 matching outputs per binding,
including unsolved prefixes. These counts include repeated inputs.

## SQLite maintenance comparison

The [v5 snapshot decision](adr/0015-compact-sqlite-snapshots.md) restores single-transaction creation and limits write tracking to cases that can reuse it. These are local Windows measurements. Each of three PyO3 binaries ran the five quick suites in 12 fresh Python processes, with the order rotated and reversed. The harness and inputs stayed fixed. Entries below are medians of the per-run p50s. Each quick run includes one first save and seven incremental saves per case.

| Workload | Previous 1.8.1 binary (ms) | Intermediate 21d609f (ms) | Revised (ms) |
| --- | ---: | ---: | ---: |
| Analyze, evaluate and save 50 PIDs to a new database | 1.926 | 17.931 | 2.008 |
| Re-evaluate the 50 PIDs in RAM | 0.084 | 0.083 | 0.084 |
| Reload 50 PIDs and evaluate | 0.975 | 0.978 | 1.013 |
| Load 50 PIDs, add 10 and save | 2.751 | 7.016 | 2.859 |
| Attach 50 PIDs, add 10 and flush | 2.055 | 6.049 | 2.067 |

The revised first save was 8.93× faster than the intermediate writer and took 0.081 ms longer than 1.8.1. For each suite, take the geometric mean of the per-case ratios of median latencies (baseline divided by revised). The geometric mean speedup for `mnemotechnics` was 2.279× against the intermediate writer and 0.976× against 1.8.1. Relative to the intermediate build, the other suite speedups were 1.003× for `d0_core`, 1.113× for `l0_deltas`, 1.007× for `hierarchy_xd` and 0.987× for `throughput_corpus`. Small timings are sensitive to machine load. No performance threshold was changed.

### Footprint and compatibility

The harness reports logical payload. To measure physical storage separately, analyze L0 PIDs 1 through N, apply 20 steps from all twos, save to a missing path and measure the main file. Load it in a fresh pool, add the next ten PIDs, save and measure the active WAL before opening a separate SQLite connection. Each database passed `PRAGMA quick_check`.

| N | Previous main file (bytes) | Revised main file (bytes) | Previous WAL (bytes) | Revised WAL (bytes) | Logical payload at N (bytes) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 53,248 | 32,768 | 37,112 | 18,680 | 2,945 |
| 1,000 | 319,488 | 241,664 | 111,272 | 62,192 | 66,163 |
| 10,000 | 2,662,400 | 2,103,296 | 148,352 | 80,840 | 663,989 |

Tracked pool RAM was unchanged at 58,164 bytes for 50 PIDs and 16,402,124 bytes for 10,000 PIDs. Separate Windows process measurements used the median of six fresh processes per build. Using the Windows process counters, subtract private bytes immediately before saving from the lifetime peak commit charge sampled immediately after saving. This estimate for 10,000 PIDs fell from 3,132 to 2,552 KiB relative to 1.8.1. Immediately after save, private bytes above that baseline increased from 2,070 to 2,552 KiB. At 50 PIDs the corresponding peak rose from 190 to 290 KiB. These process figures include SQLite, Python, the allocator and prior process peaks. They do not measure live Rust objects alone.

Both binaries could load, extend and reopen the other's files without missing any seeded PID. The revised writer reported 3,609 payload bytes after the 50 + 10 save. The 1.8.1 writer reported only the 664-byte delta.

The release audit seeded 100,011 PIDs and passed rollback, pruning, checkpoint and integrity checks. Selective load took 0.103 ms at p50 and 0.193 ms at p95 (limit 2 ms). Run it with `cargo test --release -p blind-store --test suite -- --ignored --nocapture scale_100k_pids_sqlite_v5_wal_audit`.

## Verified v1.3.0 Release Gate (Waves 28–31)

Measured on `v1.3.0` release build (`blind.exe`, `blind_tipl._core` PyO3 `abi3-py310` + `blind_ffi.dll` ctypes parity, `cargo test --workspace --release -- --test-threads=1` 100% PASS including `wave28_tropical_dag_bisim`, `wave29_proof_certs_and_seq_synth`, `wave30_ehrhart_densities`, `wave30_succinct_store`, `wave31_simd_census`, **61/61 PyO3** (`2.70 s`) + **61/61 `BLIND_FORCE_CTYPES=1`** (`3.03 s`), `clippy -D warnings`, `wasm32` zero-warning, `ruff`, `OVER_1000=0`):

- **SIMD `AVX2` L0 Census `1..1,000,000` (`--l0 --simd`):** **`14.00 ms` (`71,408,679 PIDs/s`, `1.46x` vs scalar `fast_census` `20.48 ms`)**, **`100.0000%` exact class-count parity**, **`0 GeneralL0`**.
- **SIMD `AVX2` L0 Census `1..10,000,000` (`--l0 --simd`):** **`215.33 ms` (`46,440,477 PIDs/s`)**, **`99.9964%` covered** (`360 GeneralL0` across 10M PIDs, `2,003 ConeClosedL0`, `9,285 GradedKerFaceL0`).
- **Algebraic `Program-from-Sequence` (`blind search-seq --synthesize "1,1,2,3,5,8,13,21"`):** synthesizes 3-op, 3-var canonical D0 PID `299189` (`init=[1,1,0]`, `out_var=1`, `CompanionDag { order: 2 }`) verified on all 8 prefix terms + unseen term `34`.
- **North Star `benchmarks/run.py --mode quick` (zero regressions):** `pid7_hot_stop 0.50 us`, `fib_2x2_T200_bigint 1.20 us`, `guard_flow_cycle_T1e9 0.80 us`, `perm_12_cycle_T1e9 1.40 us`, `pid1771_T1e12_stop 2.50 us`, `loops_1879_2402_2420_T500 2.10 us`, `xd_divmod_1e9_7 2.80 us`, `xd_triangular_100k 2.60 us`, `xd_binomial_inv2_5e9 2.30 us`, `xd_stern_brocot_1e9_7 3.20 us`, `50_pids_warm_ram_eval 88.60 us`, `200_mixed_pids_analyze_eval_T5 131.80 us` (**`1,517,451 PIDs/s`**, `146.5 KiB` RAM).

## Verified v1.2.1 Block 1 & 2 Verification (`L6`, `L7a`, `L3`, `L5`, `L1`, `L4`)

Measured on `v1.2.1` release build (`blind.exe`, `blind_tipl._core` PyO3 `abi3-py310` + `blind_ffi.dll` ctypes parity, `cargo test --workspace --release -- --test-threads=1` 100% PASS including `wave27_v121_blocks12` 7/7, 56/56 PyO3 + 56/56 `BLIND_FORCE_CTYPES=1` Python `unittest` PASS including the 15,000-PID differential fuzz campaign, `clippy -D warnings`, `wasm32`, `ruff`, `OVER_1000=0`):

- **Census L0 `1..1,000,000`:** `18.04 ms` (**`55,430,529 PIDs/s`**), **`100.0000%` covered** (`0 GeneralL0`).
- **Census Canonical `1..1,000,000`:** `230.70 ms` (**`4,334,632 PIDs/s`**), **`100.0000%` covered** (`0 GeneralL0`, `0 GeneralHierarchical`).
- **Census Canonical 32-bit `50k` (`4,293,967,296 + 50k`, `--quotient`):** `27.77 ms` (`1,800,498 PIDs/s`), `GeneralHierarchical` **`66 -> 55`** (`0.11%` of total), `GeneralL0 1`.
- **Census Canonical 64-bit `50k` (`2^64 - 10^6 + 50k`, `--quotient`):** `GeneralHierarchical` reduced to **`165`** (`0.33%` of total), `GeneralL0 6` (`0.01%`), `PureD0Unguarded` `3.35x`, `GuardFlowD0` `1.73x`.
- **North Star `benchmarks/run.py --mode quick` (zero regressions):** `pid7_hot_stop 0.50 us`, `fib_2x2_T200_bigint 1.20 us`, `guard_flow_cycle_T1e9 0.70 us`, `perm_12_cycle_T1e9 1.30 us`, `pid1771_T1e12_stop 2.60 us`, `loops_1879_2402_2420_T500 2.10 us`, `xd_divmod_1e9_7 2.90 us`, `xd_binomial_inv2_5e9 2.60 us`, `xd_stern_brocot_1e9_7 3.20 us`, `50_pids_warm_ram_eval 87.90 us`, `200_mixed_pids_analyze_eval_T5 132.80 us` (**`1,506,024 PIDs/s`**, `146.5 KiB` RAM).

## Verified v1.2.0 Final Gate Census, Full Benchmarks & Blind-A3 v8 Comparison

Measured on merged `master` (`blind.exe` v1.2.0 release build + `blind_tipl._core` PyO3 `abi3-py310` native extension + `python -B benchmarks/run.py --mode full` + `python -B benchmarks/compare_a3.py --mode full` + 6×1M censuses + `cargo test --workspace --release` + 56/56 PyO3 & 56/56 `BLIND_FORCE_CTYPES=1` Python tests) across Waves 21–26:

### 6×1M Censuses (`v1.2.0`, Zero Decode Errors)

- **L0 `1..1,000,000`:** **`17.32 ms` (`57,751,725 PIDs/s`, `25.6x` faster than `v1.1.0`)**, **`100.0000%` covered** — `GeneralL0` **`7 -> 0` (`-100.00%`)** (`7 ConeClosedL0`, `173 GradedKerFaceL0`).
- **L0 32-bit Tail `1M` (`4,293,967,296`):** **`80.50 ms` (`12,422,916 PIDs/s`, `5.90x` faster than `v1.1.0`)**, `GeneralL0` **`843 -> 181` (`-78.53%`, `99.9819%` covered)** (`662 ConeClosedL0`, `2,910 GradedKerFaceL0`, `30 OuterD0QuotientL0`).
- **L0 64-bit Tail `1M` (`18,446,744,073,708,551,616`):** **`721.34 ms` (`1,386,313 PIDs/s`, `1.43x` faster than `v1.1.0`)**, `GeneralL0` **`7,417 -> 2,047` (`-72.40%`, `99.7953%` covered)** (`5,370 ConeClosedL0`, `10,906 GradedKerFaceL0`, `537 OuterD0QuotientL0`).
- **Canonical `1..1,000,000` + Quotient:** **`300.00 ms` (`3,333,313 PIDs/s`, `1.56x` faster than `v1.1.0`)**, **`100.0000%` covered** — **`0 GeneralHierarchical` & `0 GeneralL0`** (`AutonomousCalls 169,963`, `BoundedMacroL0 138,616`, `PureD0Tree 102,965`, `ConstantTimerLinear 1,619`, `FinitePrefixController 1,136`, `PartialAutonomousCalls 34`, `GradedKerFaceL0 26`), `PureD0Unguarded` `15.75x`, `GuardFlowD0` ROBDD `1.81x`.
- **Canonical 32-bit Tail `1M` + Quotient:** **`494.03 ms` (`2,024,178 PIDs/s`, `1.36x` faster than `v1.1.0`)**, `GeneralHierarchical` **`850 -> 441` (`-48.12%`, `0.04%` of total)** (`BoundedMacroL0 301,331`, `FinitePrefixController 5,948`, `PartialAutonomousCalls 679`), `GeneralL0` **`201 -> 49` (`-75.62%`, `0.0049%` of total)** (`152 ConeClosedL0`), `PureD0Unguarded` `9.43x`, `GuardFlowD0` `1.67x`.
- **Canonical 64-bit Tail `1M` + Quotient:** **`1,500.95 ms` (`666,245 PIDs/s`)**, `GeneralHierarchical` **`7,875 -> 3,354` (`-57.41%`, `0.34%` of total)** (`BoundedMacroL0 514,077`, `FinitePrefixController 25,576`, `PartialAutonomousCalls 1,448`), `GeneralL0` **`1,365 -> 428` (`-68.64%`, `0.04%` of total)** (`937 ConeClosedL0`), `PureD0Unguarded` `6.11x`, `GuardFlowD0` `1.71x`.

### North Star `benchmarks/run.py --mode full` vs v1.1.0 (`Overall Geomean Speedup: 2.077x`, 0 Suite Regressions `> 2%`)

- **Suite Geomeans vs `v1.1.0`:** `d0_core` **`0.991x`**, `l0_deltas` **`1.545x`**, `hierarchy_xd` **`4.370x`**, `mnemotechnics` **`2.058x`**, `throughput_corpus` **`0.999x`**.

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v1.1.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 0.40 | 0.70 | 1.00x | |
| d0_core | fib_2x2_T200_bigint | 1.00 | 1.20 | 1.00x | |
| d0_core | guard_flow_cycle_T1e9 | 0.70 | 0.80 | 1.00x | |
| d0_core | perm_12_cycle_T1e9 | 1.20 | 1.30 | 1.08x | |
| d0_core | d0_scc_12var_T1e9 | 2.15 | 2.40 | 0.88x | |
| l0_deltas | pid1771_T1e12_stop | 2.60 | 2.70 | 1.15x | |
| l0_deltas | loops_1879_2402_2420_T500 | 2.20 | 2.40 | **5.86x** | Wave 21 `scc_dag` + `res_fast` |
| l0_deltas | quadratic_induction_T1e6 | 8.40 | 9.50 | 1.01x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 53.75 | 56.90 | 1.08x | |
| l0_deltas | dormant_delta_crt_1M_steps | 77.90 | 82.50 | **1.19x** | |
| hierarchy_xd | xd_divmod_1e9_7 | 2.60 | 3.60 | **1.38x** | |
| hierarchy_xd | script_arithmetic.xd | 11.20 | 13.10 | **17.89x** | Deferred `Path.resolve` + AST cache |
| hierarchy_xd | xd_triangular_100k | 3.10 | 7.90 | 0.84x | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 2.50 | 2.80 | 0.80x | |
| hierarchy_xd | script_binomial_inverse.xd | 9.80 | 10.20 | **19.25x** | Deferred `Path.resolve` + AST cache |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 3.00 | 3.30 | **1.90x** | |
| hierarchy_xd | script_stern_brocot.xd | 10.10 | 10.80 | **17.17x** | Deferred `Path.resolve` + AST cache |
| hierarchy_xd | script_counter_machine.xd | 13.00 | 13.90 | **12.74x** | Deferred `Path.resolve` + AST cache |
| mnemotechnics | 50_pids_cold_cook_and_save | 1917.60 | 1917.60 | 0.96x | RAM=56.8 KiB (`-11.5%`), Disk=2.9 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 92.95 | 98.60 | 1.04x | RAM=56.8 KiB, Disk=2.9 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 965.90 | 1076.10 | 0.96x | RAM=56.8 KiB, Disk=2.9 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 2274.40 | 2476.00 | **5.67x** | `NO_CKPT_ON_CLOSE` WAL v5 |
| mnemotechnics | attached_wal_incremental_flush_10 | 1600.70 | 1863.50 | **6.82x** | `NO_CKPT_ON_CLOSE` WAL v5 |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 134.60 | 143.50 | 1.00x | RAM=146.5 KiB (`-25.3%`), **1,485,884 PIDs/s** |

### Full `Blind-A3 v8` Head-to-Head (`compare_a3.py --mode full`, **`9.65x` Geomean, `27/27` Parity OK, `0` Timeouts**)

| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status |
|---|---|---:|---:|---:|---|
| core | pid7_T2_stop0 | 0.40 | 2.90 | 7.25x | parity OK |
| core | v6_12var_T1_ones | 0.50 | 4.30 | 8.60x | parity OK |
| core | fib_2x2_T200 | 1.10 | 3.30 | 3.00x | parity OK |
| core | d0_scc_12var_T1e9 | 2.00 | 4.80 | 2.40x | parity OK |
| core | unipotent_12var_T2p96 | 10.40 | 12.70 | 1.22x | parity OK |
| core | unipotent_12var_T2p512 | 17.10 | 16.90 | 0.99x | parity OK |
| core | pid1771_T1e12_stop2 | 2.80 | 31.60 | 11.29x | parity OK |
| core | xd_divmod_1e9_7 | 4.40 | 112.10 | **25.48x** | parity OK |
| core | xd_stern_brocot_1e9_7 | 3.20 | 356.20 | **111.31x** | parity OK |
| a3_hard | l0_18446744073689374622_T1e6 | 1.50 | 67.60 | **45.07x** | parity OK |
| a3_hard | l0_18446744073689374622_T1e18 | 1.50 | 69.50 | **46.33x** | parity OK |
| a3_hard | l0_frontier_slice_T1e6 | 0.30 | 0.90 | 3.00x | parity OK |
| a3_hard | coexist_1039958 | 0.90 | 26.60 | **29.56x** | parity OK |
| a3_hard | coexist_5535814 | 0.90 | 23.20 | **25.78x** | parity OK |
| a3_hard | pay_ring_T2p96 | 2.30 | 8.20 | 3.57x | parity OK |
| a3_hard | pay_siblings | 3.60 | 9.80 | 2.72x | parity OK |
| a3_hard | fb_variable_T2p64 | 16.60 | 160.30 | 9.66x | parity OK |
| a3_hard | fb_coupled_T1e6 | 3.00 | 34.40 | **11.47x** | parity OK |
| a3_hard | fb_guard_cut_returns_partial | 13.40 | 79.00 | 5.90x | parity OK |
| a3_hard | fb_large_interior_cut_replenish | 15.50 | 80.50 | 5.19x | parity OK |
| a3_hard | fb_root_samples_nested | 33.40 | 153.50 | **4.60x** | parity OK |
| a3_hard | clk_rearmed_T2p96 | 21.70 | 472.20 | **21.76x** | parity OK |
| a3_hard | clk_recharge_T2p96 | 9.80 | 24.30 | 2.48x | parity OK |
| a3_hard | tanda4_alt_2p96 | 2.40 | 100.85 | **42.02x** | parity OK |
| a3_hard | stop_dag_10279_T2p96 | 1.60 | 37.40 | **23.37x** | parity OK |
| a3_hard | stop_dag_1633_T2p96 | 1.50 | 36.10 | **24.07x** | parity OK |
| a3_hard | pos_fir_h4_T100 | 24.40 | 585.00 | **23.98x** | parity OK |

## Verified v1.1.0 Gate 20 Census, Full Benchmarks & Blind-A3 v8 Comparison

Measured on merged `master` (`blind.exe` v1.1.0 release build + `blind_tipl._core` PyO3 `abi3-py310` native extension + `python -B benchmarks/run.py --mode full` + `python -B benchmarks/compare_a3.py --mode full` + 6×1M censuses + 180-PID `GeneralL0` parity audit) across Waves 17–20:

### 6×1M Censuses (`v1.1.0`, Zero Decode Errors)

- **L0 `1..1,000,000` + Quotient:** `443.38 ms` (`2,255,388 PIDs/s`), `GeneralL0` **`180 -> 7` (`-96.11%`)** (`173 GradedKerFaceL0`), `PureD0Unguarded` `19.08x` (`32,629 -> 1,710`), `GuardFlowD0` ROBDD `1.95x` (`155,833 -> 80,045`).
- **L0 32-bit Tail `1M` (`4,293,967,296`):** `474.66 ms` (`2,106,765 PIDs/s`), `GeneralL0` **`3,783 -> 843` (`-77.72%`)** (`2,910 GradedKerFaceL0`, `30 OuterD0QuotientL0`).
- **L0 64-bit Tail `1M` (`18,446,744,073,708,551,616`):** `1,033.92 ms` (`967,190 PIDs/s`), `GeneralL0` **`18,860 -> 7,417` (`-60.67%`)** (`10,906 GradedKerFaceL0`, `537 OuterD0QuotientL0`).
- **Canonical `1..1,000,000` + Quotient:** `468.29 ms` (`2,135,443 PIDs/s`), **`100.0000%` covered** — `GeneralHierarchical` **`73,368 -> 0` (`-100.00%`)** & `GeneralL0` **`26 -> 0` (`-100.00%`)** (`AutonomousCalls 169,963`, `BoundedMacroL0 137,880`, `PureD0Tree 102,965`, `FinitePrefixController 1,714`, `ConstantTimerLinear 1,619`, `PartialAutonomousCalls 192`, `GradedKerFaceL0 26`), `PureD0Unguarded` `15.75x`, `GuardFlowD0` ROBDD `1.81x`.
- **Canonical 32-bit Tail `1M` + Quotient:** `674.17 ms` (`1,483,309 PIDs/s`), `GeneralHierarchical` **`237,525 -> 850` (`-99.64%`, `0.09%` of total)** (`BoundedMacroL0 292,315`, `FinitePrefixController 13,379`, `PartialAutonomousCalls 1,855`), `GeneralL0 201` (`0.02%`), `PureD0Unguarded` `9.43x`, `GuardFlowD0` `1.67x`.
- **Canonical 64-bit Tail `1M` + Quotient:** `1,125.88 ms` (`888,195 PIDs/s`), `GeneralHierarchical` **`480,207 -> 7,875` (`-98.36%`, `0.79%` of total)** (`BoundedMacroL0 479,753`, `FinitePrefixController 53,732`, `PartialAutonomousCalls 3,055`, `IdempotentCallSummary 40`), `GeneralL0 1,365` (`0.14%`), `PureD0Unguarded` `6.11x`, `GuardFlowD0` `1.71x`.

### North Star `benchmarks/run.py --mode full` vs v1.0.0 (`Overall Geomean Speedup: 1.942x`, 0 Suite Regressions)

- **Suite Geomeans vs `v1.0.0`:** `d0_core` **`1.059x`**, `l0_deltas` **`2.883x`**, `hierarchy_xd` **`2.432x`**, `mnemotechnics` **`1.834x`**, `throughput_corpus` **`1.239x`**.

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v1.0.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 0.40 | 1.00 | 1.00x | |
| d0_core | fib_2x2_T200_bigint | 1.00 | 1.80 | 1.30x | |
| d0_core | guard_flow_cycle_T1e9 | 0.70 | 1.00 | 1.14x | |
| d0_core | perm_12_cycle_T1e9 | 1.30 | 1.50 | 1.00x | |
| d0_core | d0_scc_12var_T1e9 | 1.90 | 2.20 | 0.89x | |
| l0_deltas | pid1771_T1e12_stop | 3.00 | 3.30 | 1.97x | |
| l0_deltas | loops_1879_2402_2420_T500 | 12.90 | 13.60 | 1.87x | |
| l0_deltas | quadratic_induction_T1e6 | 8.50 | 9.30 | 1.19x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 58.20 | 61.90 | **4.60x** | `PersistentGuardFlow` + `L0PlanCache` |
| l0_deltas | dormant_delta_crt_1M_steps | 92.60 | 95.60 | **9.92x** | `PersistentGuardFlow` + `L0PlanCache` |
| hierarchy_xd | xd_divmod_1e9_7 | 3.60 | 5.90 | **7.42x** | `L0PlanCache` |
| hierarchy_xd | script_arithmetic.xd | 200.40 | 299.10 | 1.06x | |
| hierarchy_xd | xd_triangular_100k | 2.60 | 3.10 | 0.88x | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 2.00 | 2.30 | **14.88x** | `L0PlanCache` |
| hierarchy_xd | script_binomial_inverse.xd | 188.65 | 254.50 | 1.23x | |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 5.70 | 10.00 | **7.35x** | `L0PlanCache` + lazy `Wave18Plan` |
| hierarchy_xd | script_stern_brocot.xd | 173.40 | 275.30 | 1.25x | |
| hierarchy_xd | script_counter_machine.xd | 165.60 | 189.30 | 1.05x | |
| mnemotechnics | 50_pids_cold_cook_and_save | 1840.90 | 1840.90 | **12.01x** | RAM=64.2 KiB, Disk=2.9 KiB (`fast_io` WAL v5) |
| mnemotechnics | 50_pids_warm_ram_eval | 96.25 | 152.70 | 1.34x | RAM=64.2 KiB, Disk=2.9 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 928.40 | 1144.30 | 1.50x | RAM=64.2 KiB, Disk=2.9 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 12897.70 | 13085.80 | 0.93x | RAM=64.2 KiB, Disk=2.9 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 10919.20 | 12163.10 | 0.92x | RAM=64.2 KiB, Disk=2.9 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 134.50 | 144.50 | **1.24x** | RAM=196.0 KiB (-28.8 KiB), **1,486,989 PIDs/s** |

### Full `Blind-A3 v8` Head-to-Head (`compare_a3.py --mode full`, **`5.92x` Geomean, `27/27` Parity OK, `27/27` Wins, `0` Timeouts**)

| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status |
|---|---|---:|---:|---:|---|
| core | pid7_T2_stop0 | 0.50 | 2.80 | 5.60x | parity OK |
| core | v6_12var_T1_ones | 0.50 | 4.40 | 8.80x | parity OK |
| core | fib_2x2_T200 | 1.00 | 3.50 | 3.50x | parity OK |
| core | d0_scc_12var_T1e9 | 1.90 | 4.90 | 2.58x | parity OK |
| core | unipotent_12var_T2p96 | 10.30 | 13.00 | 1.26x | parity OK |
| core | unipotent_12var_T2p512 | 16.20 | 16.60 | 1.02x | parity OK |
| core | pid1771_T1e12_stop2 | 2.60 | 32.40 | 12.46x | parity OK |
| core | xd_divmod_1e9_7 | 1.90 | 111.70 | **58.79x** | parity OK |
| core | xd_stern_brocot_1e9_7 | 2.90 | 357.60 | **123.31x** | parity OK |
| a3_hard | l0_18446744073689374622_T1e6 | 44.40 | 68.20 | 1.54x | parity OK |
| a3_hard | l0_18446744073689374622_T1e18 | 43.20 | 70.30 | 1.63x | parity OK |
| a3_hard | l0_frontier_slice_T1e6 | 0.40 | 0.90 | 2.25x | parity OK |
| a3_hard | coexist_1039958 | 4.60 | 27.90 | 6.07x | parity OK |
| a3_hard | coexist_5535814 | 0.50 | 23.90 | **47.80x** | parity OK |
| a3_hard | pay_ring_T2p96 | 2.30 | 8.90 | 3.87x | parity OK |
| a3_hard | pay_siblings | 3.90 | 9.50 | 2.44x | parity OK |
| a3_hard | fb_variable_T2p64 | 18.70 | 159.40 | 8.52x | parity OK |
| a3_hard | fb_coupled_T1e6 | 4.10 | 34.00 | 8.29x | parity OK |
| a3_hard | fb_guard_cut_returns_partial | 12.70 | 83.00 | **6.54x** | parity OK |
| a3_hard | fb_large_interior_cut_replenish | 15.30 | 82.00 | **5.36x** | parity OK |
| a3_hard | fb_root_samples_nested | 104.50 | 152.20 | 1.46x | parity OK |
| a3_hard | clk_rearmed_T2p96 | 23.70 | 488.40 | **20.61x** | parity OK |
| a3_hard | clk_recharge_T2p96 | 10.10 | 24.00 | 2.38x | parity OK |
| a3_hard | tanda4_alt_2p96 | 50.70 | 99.20 | 1.96x | parity OK |
| a3_hard | stop_dag_10279_T2p96 | 1.70 | 37.20 | **21.88x** | parity OK |
| a3_hard | stop_dag_1633_T2p96 | 1.60 | 37.40 | **23.37x** | parity OK |
| a3_hard | pos_fir_h4_T100 | 115.80 | 587.30 | 5.07x | parity OK |

## Verified v1.0.0 Gate 16 Census, Full Benchmarks & Blind-A3 v8 Comparison

Measured on merged `master` (`blind.exe` release build + `blind_tipl._core` PyO3 `abi3-py310` native extension + `python benchmarks/run.py --mode full` + `python benchmarks/compare_a3.py --mode full` + `scale_100k` `--release --ignored`) across Waves 13–16:

### 1M Censuses & 100k SQLite v5 WAL Audit (`v1.0.0`)

- **L0 `1..1,000,000` + Quotient:** `461.87 ms` (`2,165,110 PIDs/s`), `GeneralL0` reduced **`242 -> 180` (`-25.62%`)** via Rank-4 coexistence prefix pruning (`PostPass1PrefixL0 = 974`), `PureD0Unguarded` `19.08x` (`32,629 -> 1,710`), `GuardFlowD0` ROBDD `1.95x` (`155,833 -> 80,045`).
- **Canonical `1..1,000,000` + Quotient:** `370.82 ms` (`2,696,720 PIDs/s`), `99.9974%` covered (`26 GeneralL0`, `0.00%`; `414,333` Hierarchical), `PureD0Unguarded` `15.75x`, `GuardFlowD0` ROBDD `1.81x`.
- **100k SQLite v5 WAL Audit (`scale_100k --release --ignored`):** `100,011` seeded PIDs (`4.00s` total audit), `load_selected` **`p50 = 0.1097 ms`**, **`p95 = 0.1915 ms` (`<< 2.0 ms`)**, `0` cold-restart misses across v5 `d0_entries (1..=6, 80)` & `hier_entries (100..=103)`, `PRAGMA quick_check = ok`, `0 B` on hot repeat.
- **Lazy `blind repl` Session (`benchmarks/console_session.py`, `16 / 128 / 1,024` PIDs):** `Lazy p50 = 0.0454–0.0649 ms`, `Lazy p95 = 0.1433–0.1808 ms`, `Preload = 0.5492–0.9648 ms`, `Hot Repeat = 0 B`, `New Orbit (+first_zero) = 13 B`, `Sync Full = 0 B`.

### North Star `benchmarks/run.py --mode full` vs v0.6.0 (`Geomean Speedup: 1.326x`)

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v0.6.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 0.40 | 1.20 | 5.75x | |
| d0_core | fib_2x2_T200_bigint | 1.30 | 1.90 | 3.08x | |
| d0_core | guard_flow_cycle_T1e9 | 0.80 | 1.10 | 5.25x | |
| d0_core | perm_12_cycle_T1e9 | 1.30 | 1.60 | 2.08x | |
| d0_core | d0_scc_12var_T1e9 | 1.70 | 2.10 | 2.00x | |
| l0_deltas | pid1771_T1e12_stop | 5.90 | 6.20 | 1.22x | |
| l0_deltas | loops_1879_2402_2420_T500 | 24.10 | 43.30 | 1.05x | |
| l0_deltas | quadratic_induction_T1e6 | 10.10 | 11.10 | 1.03x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 267.80 | 473.70 | 0.89x | |
| l0_deltas | dormant_delta_crt_1M_steps | 918.30 | 1037.10 | 0.97x | |
| hierarchy_xd | xd_divmod_1e9_7 | 26.70 | 29.60 | 0.55x | |
| hierarchy_xd | script_arithmetic.xd | 212.40 | 290.10 | 1.01x | |
| hierarchy_xd | xd_triangular_100k | 2.30 | 2.90 | 1.59x | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 29.75 | 31.10 | 0.61x | |
| hierarchy_xd | script_binomial_inverse.xd | 232.30 | 305.30 | 0.97x | |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 41.90 | 61.00 | 0.50x | |
| hierarchy_xd | script_stern_brocot.xd | 216.75 | 295.10 | 0.96x | |
| hierarchy_xd | script_counter_machine.xd | 173.20 | 181.30 | 1.07x | |
| mnemotechnics | 50_pids_cold_cook_and_save | 22113.20 | 22113.20 | 1.03x | RAM=53.6 KiB, Disk=2.9 KiB, dRAM=+0.0 KiB, dDisk=+0.6 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 129.00 | 131.30 | 1.67x | RAM=53.6 KiB, Disk=2.9 KiB, dRAM=+0.0 KiB, dDisk=+0.6 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1397.10 | 1966.80 | 1.08x | RAM=53.6 KiB, Disk=2.9 KiB, dRAM=+0.0 KiB, dDisk=+0.6 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 12052.10 | 12997.00 | 0.99x | RAM=53.6 KiB, Disk=2.9 KiB, dRAM=+0.0 KiB, dDisk=+0.6 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 10002.10 | 11132.30 | 1.00x | RAM=53.6 KiB, Disk=2.9 KiB, dRAM=+0.0 KiB, dDisk=+0.6 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 166.60 | 177.20 | 3.95x | RAM=224.8 KiB, 1,200,480 PIDs/s, dRAM=+0.0 KiB |

### Full `Blind-A3 v8` Head-to-Head (`compare_a3.py --mode full`, `2.32x` Geomean, `26/26` Completed Parity OK)

| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status |
|---|---|---:|---:|---:|---|
| core | pid7_T2_stop0 | 0.40 | 2.80 | 7.00x | parity OK |
| core | v6_12var_T1_ones | 0.60 | 4.30 | 7.17x | parity OK |
| core | fib_2x2_T200 | 1.30 | 3.50 | 2.69x | parity OK |
| core | d0_scc_12var_T1e9 | 1.80 | 4.90 | 2.72x | parity OK |
| core | unipotent_12var_T2p96 | 18.60 | 13.10 | 0.70x | parity OK |
| core | unipotent_12var_T2p512 | 27.70 | 16.60 | 0.60x | parity OK |
| core | pid1771_T1e12_stop2 | 4.60 | 31.30 | 6.80x | parity OK |
| core | xd_divmod_1e9_7 | 26.40 | 112.40 | 4.26x | parity OK |
| core | xd_stern_brocot_1e9_7 | 42.50 | 356.20 | 8.38x | parity OK |
| a3_hard | l0_18446744073689374622_T1e6 | 27.80 | 68.10 | 2.45x | parity OK |
| a3_hard | l0_18446744073689374622_T1e18 | 37.00 | 70.60 | 1.91x | parity OK |
| a3_hard | l0_frontier_slice_T1e6 | 0.40 | 0.90 | 2.25x | parity OK |
| a3_hard | coexist_1039958 | 3.30 | 27.70 | 8.39x | parity OK |
| a3_hard | coexist_5535814 | 3.30 | 23.50 | 7.12x | parity OK |
| a3_hard | pay_ring_T2p96 | 3.10 | 8.50 | 2.74x | parity OK |
| a3_hard | pay_siblings | 4.20 | 10.10 | 2.40x | parity OK |
| a3_hard | fb_variable_T2p64 | 33.50 | 161.00 | 4.81x | parity OK |
| a3_hard | fb_coupled_T1e6 | 1.80 | 34.60 | 19.22x | parity OK |
| a3_hard | fb_guard_cut_returns_partial | 19950.70 | 81.00 | 0.00x | parity OK |
| a3_hard | fb_large_interior_cut_replenish | TIMEOUT | 81.70 | N/A | A4:TIMEOUT |
| a3_hard | fb_root_samples_nested | 316.50 | 217.70 | 0.69x | parity OK |
| a3_hard | clk_rearmed_T2p96 | 98.70 | 484.40 | 4.91x | parity OK |
| a3_hard | clk_recharge_T2p96 | 21.40 | 23.60 | 1.10x | parity OK |
| a3_hard | tanda4_alt_2p96 | 9.40 | 99.30 | 10.56x | parity OK |
| a3_hard | stop_dag_10279_T2p96 | 19.20 | 36.60 | 1.91x | parity OK |
| a3_hard | stop_dag_1633_T2p96 | 224.20 | 37.10 | 0.17x | parity OK |
| a3_hard | pos_fir_h4_T100 | 139.50 | 586.10 | 4.20x | parity OK |

## Verified v0.6.0 Gate 12 Census, Full Benchmarks & Blind-A3 v8 Comparison

Measured on merged `master` (`blind.exe` release build + `python benchmarks/run.py --mode full` + `python benchmarks/compare_a3.py --mode full`) after Waves 11–12 and the `l0/returns.rs::try_comp` positive-gap accumulation fix:

### 1M Censuses (`v0.6.0`)

- **L0 `1..1,000,000` + Quotient:** `424.58 ms` (`2,355,289 PIDs/s`), `99.98%` covered (`242 GeneralL0`, `0.02%`), `PureD0Unguarded` `19.08x` (`32,629 -> 1,710`), `GuardFlowD0` ROBDD `1.95x` (`155,833 -> 80,045`).
- **Canonical `1..1,000,000` + Quotient:** `457.68 ms` (`2,184,912 PIDs/s`), `99.9974%` covered (`26 GeneralL0`, `0.00%`; `414,333` Hierarchical split into `169,963` `AutonomousCalls`, `102,965` `PureD0Tree`, `73,368` `GeneralHierarchical`, `66,418` `BoundedMacroL0`, `1,619` `ConstantTimerLinear`), `PureD0Unguarded` `15.75x`, `GuardFlowD0` ROBDD `1.81x`.

### North Star `benchmarks/run.py --mode full` vs v0.5.0 (`Geomean Speedup: 1.006x`)

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v0.5.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 2.30 | 3.40 | 1.00x | |
| d0_core | fib_2x2_T200_bigint | 4.00 | 5.00 | 0.97x | |
| d0_core | guard_flow_cycle_T1e9 | 4.20 | 8.10 | 0.67x | |
| d0_core | perm_12_cycle_T1e9 | 2.70 | 3.30 | 1.04x | |
| d0_core | d0_scc_12var_T1e9 | 3.40 | 3.80 | 0.96x | |
| l0_deltas | pid1771_T1e12_stop | 7.20 | 7.50 | 1.01x | |
| l0_deltas | loops_1879_2402_2420_T500 | 25.40 | 25.90 | 0.86x | |
| l0_deltas | quadratic_induction_T1e6 | 10.40 | 10.70 | 2.34x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 239.65 | 284.20 | 1.12x | |
| l0_deltas | dormant_delta_crt_1M_steps | 888.80 | 972.40 | 0.98x | |
| hierarchy_xd | xd_divmod_1e9_7 | 14.80 | 18.40 | 0.98x | |
| hierarchy_xd | script_arithmetic.xd | 214.10 | 237.80 | 1.01x | |
| hierarchy_xd | xd_triangular_100k | 3.65 | 4.30 | 0.99x | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 18.00 | 18.50 | 0.99x | |
| hierarchy_xd | script_binomial_inverse.xd | 225.70 | 315.40 | 1.02x | |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 21.10 | 23.20 | 0.95x | |
| hierarchy_xd | script_stern_brocot.xd | 208.70 | 464.20 | 0.95x | |
| hierarchy_xd | script_counter_machine.xd | 185.35 | 231.60 | 0.97x | |
| mnemotechnics | 50_pids_cold_cook_and_save | 22692.50 | 22692.50 | 1.01x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+0.0 KiB, dDisk=+0.0 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 215.85 | 221.30 | 0.92x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+0.0 KiB, dDisk=+0.0 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1502.10 | 1771.40 | 0.98x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+0.0 KiB, dDisk=+0.0 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 11972.50 | 13069.30 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+0.0 KiB, dDisk=+0.0 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 9989.20 | 11224.00 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+0.0 KiB, dDisk=+0.0 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 658.40 | 748.80 | 1.01x | RAM=224.8 KiB, 303,767 PIDs/s, dRAM=+0.0 KiB |

### Full `Blind-A3 v8` Head-to-Head (`compare_a3.py --mode full`, `1.60x` Geomean, `26/26` Completed Parity OK)

| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status |
|---|---|---:|---:|---:|---|
| core | pid7_T2_stop0 | 2.30 | 2.90 | 1.26x | parity OK |
| core | v6_12var_T1_ones | 2.20 | 4.40 | 2.00x | parity OK |
| core | fib_2x2_T200 | 3.70 | 3.30 | 0.89x | parity OK |
| core | d0_scc_12var_T1e9 | 3.40 | 4.70 | 1.38x | parity OK |
| core | unipotent_12var_T2p96 | 22.30 | 12.70 | 0.57x | parity OK |
| core | unipotent_12var_T2p512 | 28.40 | 16.20 | 0.57x | parity OK |
| core | pid1771_T1e12_stop2 | 6.70 | 31.40 | 4.69x | parity OK |
| core | xd_divmod_1e9_7 | 15.50 | 113.00 | 7.29x | parity OK |
| core | xd_stern_brocot_1e9_7 | 20.50 | 358.30 | 17.48x | parity OK |
| a3_hard | l0_18446744073689374622_T1e6 | 18.50 | 68.40 | 3.70x | parity OK |
| a3_hard | l0_18446744073689374622_T1e18 | 28.20 | 70.10 | 2.49x | parity OK |
| a3_hard | l0_frontier_slice_T1e6 | 2.80 | 0.80 | 0.29x | parity OK |
| a3_hard | coexist_1039958 | 8.40 | 28.70 | 3.42x | parity OK |
| a3_hard | coexist_5535814 | 4.90 | 23.30 | 4.76x | parity OK |
| a3_hard | pay_ring_T2p96 | 9.40 | 7.70 | 0.82x | parity OK |
| a3_hard | pay_siblings | 9.70 | 9.90 | 1.02x | parity OK |
| a3_hard | fb_variable_T2p64 | 38.50 | 166.20 | 4.32x | parity OK |
| a3_hard | fb_coupled_T1e6 | 3.80 | 34.00 | 8.95x | parity OK |
| a3_hard | fb_guard_cut_returns_partial | 13935.30 | 92.55 | 0.01x | parity OK |
| a3_hard | fb_large_interior_cut_replenish | TIMEOUT | 99.90 | N/A | A4:TIMEOUT |
| a3_hard | fb_root_samples_nested | 342.10 | 152.80 | 0.45x | parity OK |
| a3_hard | clk_rearmed_T2p96 | 77.40 | 493.50 | 6.38x | parity OK |
| a3_hard | clk_recharge_T2p96 | 18.50 | 24.20 | 1.31x | parity OK |
| a3_hard | tanda4_alt_2p96 | 13.90 | 107.80 | 7.76x | parity OK |
| a3_hard | stop_dag_10279_T2p96 | 23.70 | 37.50 | 1.58x | parity OK |
| a3_hard | stop_dag_1633_T2p96 | 230.30 | 37.15 | 0.16x | parity OK |
| a3_hard | pos_fir_h4_T100 | 123.70 | 588.50 | 4.76x | parity OK |

## Verified v0.5.0 Gate 10 Census, Full Benchmarks & Blind-A3 v8 Comparison

Measured on merged `master` (`blind.exe` release build + `python benchmarks/run.py --mode full` + `python benchmarks/compare_a3.py --mode full`):

### 1M Censuses (`v0.5.0`)

- **L0 `1..1,000,000` + Quotient:** `459.51 ms` (`2,176,231 PIDs/s`), `99.98%` covered (`242 GeneralL0`, `0.02%`), `PureD0Unguarded` `19.08x` (`32,629 -> 1,710`), `GuardFlowD0` ROBDD `1.95x` (`155,833 -> 80,045`).
- **Canonical `1..1,000,000` + Quotient:** `374.70 ms` (`2,668,773 PIDs/s`), `99.9974%` covered (`26 GeneralL0`, `0.00%`; `414,333` Hierarchical), `PureD0Unguarded` `15.75x`, `GuardFlowD0` ROBDD `1.81x`.

### North Star `benchmarks/run.py --mode full` vs v0.4.0 (`Geomean Speedup: 1.109x`)

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v0.4.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 2.30 | 3.70 | 1.00x | |
| d0_core | fib_2x2_T200_bigint | 3.90 | 5.10 | **4.24x** | Power cache + single-pass bin FFI |
| d0_core | guard_flow_cycle_T1e9 | 2.80 | 4.40 | 0.93x | |
| d0_core | perm_12_cycle_T1e9 | 2.80 | 3.60 | 1.00x | |
| d0_core | d0_scc_12var_T1e9 | 3.25 | 4.10 | **3.57x** | `MatrixPowerCache` |
| l0_deltas | pid1771_T1e12_stop | 7.30 | 7.50 | 0.99x | |
| l0_deltas | loops_1879_2402_2420_T500 | 21.90 | 22.70 | 1.00x | |
| l0_deltas | quadratic_induction_T1e6 | 24.30 | 24.90 | 0.42x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 268.90 | 417.40 | 0.98x | |
| l0_deltas | dormant_delta_crt_1M_steps | 870.90 | 1084.80 | 1.05x | Multi-stage CRT relay |
| hierarchy_xd | xd_divmod_1e9_7 | 14.55 | 16.00 | 1.01x | |
| hierarchy_xd | script_arithmetic.xd | 217.30 | 314.90 | 0.99x | |
| hierarchy_xd | xd_triangular_100k | 3.60 | 4.70 | **2.28x** | Cached hierarchy + bin FFI |
| hierarchy_xd | xd_binomial_inv2_5e9 | 17.80 | 18.30 | 0.99x | |
| hierarchy_xd | script_binomial_inverse.xd | 229.35 | 331.10 | 0.97x | |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 20.10 | 41.20 | 0.99x | |
| hierarchy_xd | script_stern_brocot.xd | 198.65 | 340.60 | 1.00x | |
| hierarchy_xd | script_counter_machine.xd | 179.05 | 189.90 | 0.99x | |
| mnemotechnics | 50_pids_cold_cook_and_save | 22879.40 | 22879.40 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB, dRAM=+2.9 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 198.10 | 239.20 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1466.90 | 1611.00 | 0.97x | RAM=53.6 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 11930.00 | 12139.10 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 9997.80 | 11122.00 | 1.00x | RAM=53.6 KiB, Disk=2.3 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 665.20 | 1119.20 | 0.97x | RAM=224.8 KiB, **300,661 PIDs/s**, dRAM=-2.8 KiB |

### Head-to-Head: Blind v0.5.0 vs Blind-A3 v8 (`compare_a3.py --mode full`, 22/22 Parity OK)

Executed read-only against a sibling `../Blind-A3` checkout (`22/22` matched cases with `100%` exact parity; **Geometric mean speedup A4/A3: `1.82x`**):

| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status |
|---|---|---:|---:|---:|---|
| core | pid7_T2_stop0 | 2.30 | 2.90 | 1.26x | parity OK |
| core | v6_12var_T1_ones | 2.10 | 4.40 | 2.10x | parity OK |
| core | fib_2x2_T200 | 3.80 | 3.40 | 0.89x | parity OK |
| core | d0_scc_12var_T1e9 | 3.30 | 4.80 | 1.45x | parity OK |
| core | unipotent_12var_T2p96 | 22.70 | 13.00 | 0.57x | parity OK |
| core | unipotent_12var_T2p512 | 29.50 | 16.60 | 0.56x | parity OK |
| core | pid1771_T1e12_stop2 | 6.90 | 31.20 | 4.52x | parity OK |
| core | xd_divmod_1e9_7 | 15.00 | 112.70 | 7.51x | parity OK |
| core | xd_stern_brocot_1e9_7 | 20.10 | 356.50 | **17.74x** | parity OK |
| a3_hard | l0_18446744073689374622_T1e6 | 18.30 | 68.40 | 3.74x | parity OK |
| a3_hard | l0_18446744073689374622_T1e18 | 27.80 | 73.60 | 2.65x | parity OK |
| a3_hard | l0_frontier_slice_T1e6 | 2.80 | 0.90 | 0.32x | parity OK |
| a3_hard | coexist_1039958 | 8.20 | 28.10 | 3.43x | parity OK |
| a3_hard | coexist_5535814 | 4.70 | 23.60 | **5.02x** | parity OK |
| a3_hard | pay_ring_T2p96 | 6.20 | 7.60 | 1.23x | parity OK |
| a3_hard | pay_siblings | 9.70 | 10.40 | 1.07x | parity OK |
| a3_hard | fb_variable_T2p64 | 77.80 | 160.60 | 2.06x | parity OK |
| a3_hard | fb_coupled_T1e6 | 45.90 | 35.15 | 0.77x | parity OK |
| a3_hard | clk_rearmed_T2p96 | 92.20 | 495.90 | **5.38x** | parity OK |
| a3_hard | clk_recharge_T2p96 | 147.10 | 24.40 | 0.17x | parity OK |
| a3_hard | tanda4_alt_2p96 | 23.70 | 115.80 | **4.89x** | parity OK |
| a3_hard | stop_dag_10279_T2p96 | 23.20 | 37.65 | 1.62x | parity OK (`Found(1)`) |

## Verified v0.4.0 Gate 8 Census, Full Benchmarks & Blind-V3 Comparison

Measured on merged `master` (`blind.exe` release build + `python benchmarks/run.py --mode full` + `python benchmarks/compare_v3.py --mode quick`):

### Engine Coverage Census (`1,000,000` PIDs across `1..1M`, `32-bit tail`, `64-bit tail` & ROBDD Quotient)

**L0 1M (`blind.exe census --l0 --start 1 --count 1000000 --samples 6 --quotient`):** 1,000,000 decoded, 0 errors, `399.61 ms` (`2,502,441 PIDs/s`), **`99.98%` covered (`242 GeneralL0`, `0.02%`)**:

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| NonrenewableL0 | 492969 | 49.30% | 2, 4, 6, 8, 10, 12 |
| FiniteSupplyL0 | 263034 | 26.30% | 691, 697, 727, 733, 763, 769 |
| GuardFlowD0 | 155833 | 15.58% | 3, 5, 9, 11, 15, 17 |
| ResourceLoopDeltaClosed | 50085 | 5.01% | 1771, 1879, 2402, 2420, 2421, 2425 |
| PureD0Unguarded | 32629 | 3.26% | 1, 7, 13, 19, 25, 31 |
| SynchronizedPairL0 | 2184 | 0.22% | 4693, 4801, 5991, 6099, 6398, 7289 |
| ResourceLoopAutonomousD0 | 2112 | 0.21% | 40633, 40741, 44521, 44629, 48409, 48517 |
| PostPass1PrefixL0 | 912 | 0.09% | 154142, 155324, 161918, 166988, 169694, 177470 |
| GeneralL0 | 242 | 0.02% | 260084, 271748, 328255, 365299, 376963, 400376 |

- **L0 1M Quotient (`PureD0Unguarded`):** `total=32629`, `unique=1710`, **`compression=19.08x`** (top class: `c63c0201b0dff09346ada91c11914ade`, count `1689`, `5.18%`, min PID `649`).
- **L0 1M Quotient (`GuardFlowD0`, canonical `LeafMatrixHash`):** `total=155833`, `unique=80045`, **`compression=1.95x`** (top class: `5873fc93143c0b6a18df10efd359115a`, count `564`, `0.36%`, min PID `631`).

**Canonical 1M (`blind.exe census --start 1 --count 1000000 --samples 5 --quotient`):** 1,000,000 decoded, 0 errors, `441.52 ms` (`2,264,928 PIDs/s`), **`26 GeneralL0` (`0.00%`, `99.9974%` covered)**:

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| Hierarchical(1) | 331155 | 33.12% | 19, 20, 21, 22, 41 |
| NonrenewableL0 | 297789 | 29.78% | 2, 4, 6, 8, 10 |
| FiniteSupplyL0 | 145989 | 14.60% | 1019, 1025, 1063, 1069, 1107 |
| GuardFlowD0 | 90139 | 9.01% | 3, 5, 9, 11, 15 |
| Hierarchical(2) | 73312 | 7.33% | 415, 416, 417, 418, 437 |
| ResourceLoopDeltaClosed | 29550 | 2.96% | 2603, 2735, 3550, 3572, 3573 |
| PureD0Unguarded | 19351 | 1.94% | 1, 7, 13, 23, 29 |
| Hierarchical(3) | 9090 | 0.91% | 9127, 9129, 9149, 9151, 9171 |
| SynchronizedPairL0 | 1463 | 0.15% | 6965, 7097, 8903, 9035, 9490 |
| ResourceLoopAutonomousD0 | 992 | 0.10% | 72277, 72409, 78085, 78217, 83893 |
| Hierarchical(4) | 776 | 0.08% | 200791, 200793, 200835, 200837, 201275 |
| PostPass1PrefixL0 | 368 | 0.04% | 276658, 278456, 288274, 295880, 299890 |
| GeneralL0 | 26 | 0.00% | 469768, 487192, 594887, 661811, 679235 |

**Canonical 1M Hierarchical Sub-Class Breakdown (`414,333` Hierarchical PIDs in `1..1,000,000`):**

| Hierarchical Sub-Class | Count | Share (Hier) | Share (Total) | Samples |
|---|---:|---:|---:|---|
| AutonomousCalls | 169963 | 41.02% | 17.00% | 41, 42, 43, 44, 85 |
| GeneralHierarchical | 139786 | 33.74% | 13.98% | 526, 528, 570, 572, 614 |
| PureD0Tree | 102965 | 24.85% | 10.30% | 19, 20, 21, 22, 63 |
| ConstantTimerLinear | 1619 | 0.39% | 0.16% | 32364, 41076, 43014, 43018, 44470 |

- **Canonical 1M Quotient (`PureD0Unguarded`):** `total=19351`, `unique=1229`, **`compression=15.75x`** (top class: `c63c0201b0dff09346ada91c11914ade`, count `1035`, `5.35%`, min PID `881`).
- **Canonical 1M Quotient (`GuardFlowD0`, canonical `LeafMatrixHash`):** `total=90139`, `unique=49864`, **`compression=1.81x`** (top class: `5873fc93143c0b6a18df10efd359115a`, count `396`, `0.44%`, min PID `859`).

**L0 32-bit Tail 1M (`blind.exe census --l0 --start 4293967296 --count 1000000 --samples 6`):** 1,000,000 decoded, 0 errors, `477.92 ms` (`2,092,400 PIDs/s`), **`99.49%` covered (`5,066 GeneralL0`, `0.51%`)**:
- `FiniteSupplyL0`: `424074` (`42.41%`), `NonrenewableL0`: `333644` (`33.36%`), `ResourceLoopDeltaClosed`: `110627` (`11.06%`), `GuardFlowD0`: `95346` (`9.53%`), `PureD0Unguarded`: `15980` (`1.60%`), `ResourceLoopAutonomousD0`: `7977` (`0.80%`), `GeneralL0`: `5066` (`0.51%`), `PostPass1PrefixL0`: `5056` (`0.51%`), `SynchronizedPairL0`: `2204` (`0.22%`), `ResourceLoopMixed`: `26` (`0.00%`).

**L0 64-bit Tail 1M (`blind.exe census --l0 --start 18446744073708551616 --count 1000000 --samples 6`):** 1,000,000 decoded, 0 errors, `820.74 ms` (`1,218,410 PIDs/s`), **`97.42%` covered (`25,789 GeneralL0`, `2.58%`)**:
- `FiniteSupplyL0`: `506996` (`50.70%`), `ResourceLoopDeltaClosed`: `222979` (`22.30%`), `NonrenewableL0`: `148380` (`14.84%`), `GuardFlowD0`: `42608` (`4.26%`), `GeneralL0`: `25789` (`2.58%`), `ResourceLoopAutonomousD0`: `22848` (`2.28%`), `PostPass1PrefixL0`: `19885` (`1.99%`), `PureD0Unguarded`: `5124` (`0.51%`), `SynchronizedPairL0`: `4080` (`0.41%`), `ResourceLoopMixed`: `1311` (`0.13%`).

### North Star `benchmarks/run.py --mode full` vs v0.3.0 (`Geomean Speedup: 1.508x`)

| Suite | Case | p50 (us) | p95 (us) | Speedup vs v0.3.0 | Extra |
|---|---|---:|---:|---:|---|
| d0_core | pid7_hot_stop | 2.30 | 3.40 | 0.96x | |
| d0_core | fib_2x2_T200_bigint | 16.55 | 19.70 | 0.98x | |
| d0_core | guard_flow_cycle_T1e9 | 2.60 | 2.90 | 1.00x | |
| d0_core | perm_12_cycle_T1e9 | 2.80 | 3.00 | 1.00x | |
| d0_core | d0_scc_12var_T1e9 | 11.60 | 11.80 | 0.99x | |
| l0_deltas | pid1771_T1e12_stop | 7.20 | 7.40 | 0.89x | |
| l0_deltas | loops_1879_2402_2420_T500 | 21.80 | 22.20 | 0.95x | |
| l0_deltas | quadratic_induction_T1e6 | 10.30 | 11.60 | 1.00x | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 264.15 | 311.60 | 0.80x | |
| l0_deltas | dormant_delta_crt_1M_steps | 912.90 | 1013.60 | **199.18x** | Multi-stage CRT relay |
| hierarchy_xd | xd_divmod_1e9_7 | 14.70 | 17.00 | 1.25x | |
| hierarchy_xd | script_arithmetic.xd | 214.85 | 391.20 | **2.32x** | Direct `.xd` interpreter |
| hierarchy_xd | xd_triangular_100k | 8.20 | 8.50 | 1.13x | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 17.60 | 18.10 | 1.17x | |
| hierarchy_xd | script_binomial_inverse.xd | 223.35 | 244.70 | **2.63x** | Direct `.xd` interpreter |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 19.90 | 20.50 | 1.13x | |
| hierarchy_xd | script_stern_brocot.xd | 199.00 | 314.70 | **7.96x** | Direct `.xd` interpreter |
| hierarchy_xd | script_counter_machine.xd | 176.55 | 198.20 | **2.24x** | Direct `.xd` interpreter |
| mnemotechnics | 50_pids_cold_cook_and_save | 22889.10 | 22889.10 | 0.98x | RAM=50.6 KiB, Disk=2.3 KiB, dRAM=+11.6 KiB, dDisk=+0.0 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 197.65 | 201.00 | 0.86x | RAM=50.6 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1421.90 | 1542.10 | 0.97x | RAM=50.6 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 11886.10 | 12257.40 | 0.93x | RAM=50.6 KiB, Disk=2.3 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 9992.20 | 11717.10 | 1.00x | RAM=50.6 KiB, Disk=2.3 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 644.00 | 773.60 | 0.99x | RAM=227.7 KiB, **310,559 PIDs/s** |

### Head-to-Head: Blind v0.4.0 (`blind_ffi.dll`) vs Blind-V3 (Python Engine, `compare_v3.py --mode quick`)

Executed read-only against `3_PID_system` (`23/24` matched cases with 100% parity; **Geometric mean speedup A4/V3: `2.65x`**; `dormant_delta_crt_1M_steps` timed out in Blind-V3 at `>3.0s`):

| Case | Blind p50 (us) | Blind-V3 p50 (us) | Speedup A4/V3 | Parity / RAM / Notes |
|---|---:|---:|---:|---|
| pid7_T2_stop0 | 2.60 | 4.80 | 1.85x | parity OK |
| fib_2x2_T200 | 17.70 | 5.00 | 0.28x | BigInt parity OK (FFI ctypes marshaling overhead on single small call) |
| perm_12_cycle_T1e9_5 | 2.90 | 7.60 | 2.62x | parity OK |
| d0_scc_12var_T1e9 | 13.00 | 5.50 | 0.42x | BigInt parity OK (FFI ctypes marshaling overhead on single small call) |
| guard_flow_cycle_T1e9 | 2.90 | 4.20 | 1.45x | parity OK |
| dormant_delta_d0_wake_T5183 | 240.20 | 94780.80 | **394.59x** | parity OK |
| dormant_delta_crt_1M_steps | 768.75 | TIMEOUT | **N/A** | V3 timed out (>3.0s) |
| pid1771_T1e12_stop2 | 6.90 | 31.80 | 4.61x | parity OK |
| loops_1879_2402_2420_T500 | 19.50 | 23.70 | 1.22x | parity OK |
| quadratic_induction_T2e6_stop | 15.10 | 199.95 | **13.24x** | parity OK |
| pair_4693_T1e9 | 7.00 | 6.20 | 0.89x | apply+stop parity OK |
| pair_5990_T1e9 | 12.40 | 22.00 | 1.77x | apply+stop parity OK |
| pair_6398_T1e9 | 4.30 | 4.00 | 0.93x | apply+stop parity OK |
| cross_pass_154142_T1e9 | 2.20 | 2.40 | 1.09x | apply+stop parity OK |
| cross_pass_155324_T1e9 | 4.20 | 5.40 | 1.29x | apply+stop parity OK |
| cross_pass_196501_T1e9 | 4.90 | 13.40 | 2.73x | apply+stop parity OK |
| xd_triangular_100k | 9.00 | 13.10 | 1.46x | PID+out parity OK |
| xd_divmod_1e9_7 | 14.20 | 112.00 | 7.89x | PID+out parity OK |
| xd_stern_brocot_1e9_7 | 19.80 | 356.40 | **18.00x** | PID+out parity OK |
| 200_mixed_pids_analyze_eval_T5 | 885.30 | 1894.25 | 2.14x | A4=225,912 PIDs/s (227.7 KiB) vs V3=105,583 PIDs/s (334.9 KiB) |
| 50_pids_cold_cook_save_sqlite | 22618.20 | 91863.50 | 4.06x | RAM 50.6 vs 489.6 KiB (**9.68x less**); Disk 2.3 vs 40.0 KiB (**17.39x smaller**) |
| 50_pids_warm_ram_eval | 192.80 | 237.40 | 1.23x | parity OK |
| 50_pids_sqlite_reload_eval | 1532.90 | 2839.45 | 1.85x | parity OK |
| census_20k_decode_classify | 10065.30 | 95330.10 | **9.47x** | A4=1,987,025 vs V3=209,797 PIDs/s (1k decode parity OK) |

## Historical v0.3.0 Census & Full Snapshot (Post-Wave-5 Gate 5 Measurement)

Measured on `master` (`blind.exe` release build + `python benchmarks/run.py --mode full`):

### Engine Coverage Census (`1..100,000`, `1,000,000+`, `1,000,000,000+`)

**L0 (`blind.exe census --l0 --start 1 --count 100000`):** 100,000 decoded, 0 errors, 150.52 ms (`664,356 PIDs/s`), **`0 GeneralL0` (`100.00%` static/pair coverage)**:

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| NonrenewableL0 | 54796 | 54.80% | 2, 4, 6, 8, 10, 12 |
| FiniteSupplyL0 | 21468 | 21.47% | 691, 697, 727, 733, 763, 769 |
| GuardFlowD0 | 15479 | 15.48% | 3, 5, 9, 11, 15, 17 |
| ResourceLoopDeltaClosed | 4601 | 4.60% | 1771, 1879, 2402, 2420, 2421, 2425 |
| PureD0Unguarded | 3343 | 3.34% | 1, 7, 13, 19, 25, 31 |
| SynchronizedPairL0 | 274 | 0.27% | 4693, 4801, 5991, 6099, 6398, 7289 |
| ResourceLoopAutonomousD0 | 39 | 0.04% | 40633, 40741, 44521, 44629, 48409, 48517 |

- **L0 1M slice (`1,000,000..1,049,999`):** 50,000 decoded, 0 errors, 83.71 ms (`597,304 PIDs/s`) — `99.70%` covered (`150 GeneralL0`, `0.30%`).
- **L0 1B slice (`1,000,000,000..1,000,019,999`):** 20,000 decoded, 0 errors, 48.19 ms (`415,066 PIDs/s`) — `99.16%` covered (`169 GeneralL0`, `0.84%`).

**Canonical (`blind.exe census --start 1 --count 100000`):** 100,000 decoded, 0 errors, 181.94 ms (`549,623 PIDs/s`), **`0 GeneralL0`**:

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| NonrenewableL0 | 35595 | 35.59% | 2, 4, 6, 8, 10 |
| Hierarchical(1) | 28590 | 28.59% | 19, 20, 21, 22, 41 |
| FiniteSupplyL0 | 13712 | 13.71% | 1019, 1025, 1063, 1069, 1107 |
| GuardFlowD0 | 10398 | 10.40% | 3, 5, 9, 11, 15 |
| Hierarchical(2) | 6008 | 6.01% | 415, 416, 417, 418, 437 |
| ResourceLoopDeltaClosed | 3051 | 3.05% | 2603, 2735, 3550, 3572, 3573 |
| PureD0Unguarded | 1922 | 1.92% | 1, 7, 13, 23, 29 |
| Hierarchical(3) | 544 | 0.54% | 9127, 9129, 9149, 9151, 9171 |
| SynchronizedPairL0 | 170 | 0.17% | 6965, 7097, 8903, 9035, 9490 |
| ResourceLoopAutonomousD0 | 10 | 0.01% | 72277, 72409, 78085, 78217, 83893 |

**Hierarchical Sub-Class Breakdown (`35,142` Hierarchical PIDs in `1..100,000`):**

| Hierarchical Sub-Class | Count | Share (Hier) | Share (Total) | Samples |
|---|---:|---:|---:|---|
| AutonomousCalls | 15776 | 44.89% | 15.78% | 41, 42, 43, 44, 85 |
| PureD0Tree | 10498 | 29.87% | 10.50% | 19, 20, 21, 22, 63 |
| GeneralHierarchical | 8805 | 25.06% | 8.80% | 526, 528, 570, 572, 614 |
| ConstantTimerLinear | 63 | 0.18% | 0.06% | 32364, 41076, 43014, 43018, 44470 |

### North Star `benchmarks/run.py --mode full` (v0.3.0 — `1.271x` Geomean vs v0.2.0)

| Suite | Case | p50 (us) | p95 (us) | Extra |
|---|---|---:|---:|---|
| d0_core | pid7_hot_stop | 2.20 | 3.10 | |
| d0_core | fib_2x2_T200_bigint | 16.30 | 21.50 | |
| d0_core | guard_flow_cycle_T1e9 | 2.60 | 2.90 | |
| d0_core | perm_12_cycle_T1e9 | 2.80 | 9.80 | |
| d0_core | d0_scc_12var_T1e9 | 11.50 | 13.30 | |
| l0_deltas | pid1771_T1e12_stop | 6.40 | 6.60 | |
| l0_deltas | loops_1879_2402_2420_T500 | 20.70 | 21.20 | |
| l0_deltas | quadratic_induction_T1e6 | 10.30 | 10.70 | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 210.70 | 257.20 | |
| l0_deltas | dormant_delta_crt_1M_steps | 181833.60 | 193953.50 | |
| hierarchy_xd | xd_divmod_1e9_7 | 18.40 | 20.10 | |
| hierarchy_xd | script_arithmetic.xd | 498.90 | 650.00 | |
| hierarchy_xd | xd_triangular_100k | 9.30 | 10.30 | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 20.65 | 26.40 | |
| hierarchy_xd | script_binomial_inverse.xd | 586.60 | 764.40 | |
| hierarchy_xd | xd_stern_brocot_1e9_7 | 22.45 | 23.40 | |
| hierarchy_xd | script_stern_brocot.xd | 1584.25 | 1767.10 | |
| hierarchy_xd | script_counter_machine.xd | 396.00 | 494.70 | |
| mnemotechnics | 50_pids_cold_cook_and_save | 22343.50 | 22343.50 | RAM=39.1 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 169.60 | 174.00 | RAM=39.1 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1377.20 | 1487.30 | RAM=39.1 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 11004.40 | 13021.90 | RAM=39.1 KiB, Disk=2.3 KiB |
| mnemotechnics | attached_wal_incremental_flush_10 | 10026.00 | 11104.80 | RAM=39.1 KiB, Disk=2.3 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 637.00 | 698.20 | RAM=158.6 KiB, 313,972 PIDs/s |

## Historical v0.2.0 Snapshot (Post-Wave-3 Gate 3 Measurement)

Measured on `master` (`blind.exe` release build + `python benchmarks/run.py --mode full`):

### North Star `benchmarks/run.py --mode full`

| Suite | Case | p50 (us) | p95 (us) | Extra |
|---|---|---:|---:|---|
| d0_core | pid7_hot_stop | 2.30 | 3.20 | |
| d0_core | fib_2x2_T200_bigint | 15.70 | 18.20 | |
| d0_core | guard_flow_cycle_T1e9 | 3.30 | 3.70 | |
| d0_core | perm_12_cycle_T1e9 | 3.00 | 3.10 | |
| d0_core | d0_scc_12var_T1e9 | 11.50 | 11.70 | |
| l0_deltas | pid1771_T1e12_stop | 38.60 | 39.20 | |
| l0_deltas | loops_1879_2402_2420_T500 | 19.30 | 20.20 | |
| l0_deltas | quadratic_induction_T1e6 | 9.60 | 10.00 | |
| l0_deltas | dormant_delta_d0_wake_T5183 | 849.10 | 968.20 | |
| hierarchy_xd | xd_divmod_1e9_7 | 17.90 | 20.10 | |
| hierarchy_xd | script_arithmetic.xd | 876.75 | 1063.90 | |
| hierarchy_xd | xd_triangular_100k | 9.30 | 10.00 | |
| hierarchy_xd | xd_binomial_inv2_5e9 | 20.20 | 21.40 | |
| hierarchy_xd | script_binomial_inverse.xd | 894.60 | 1067.10 | |
| hierarchy_xd | script_stern_brocot.xd | 1835.05 | 2332.00 | |
| hierarchy_xd | script_counter_machine.xd | 638.70 | 740.00 | |
| mnemotechnics | 50_pids_cold_cook_and_save | 22739.70 | 22739.70 | RAM=36.8 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_warm_ram_eval | 184.50 | 185.60 | RAM=36.8 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_pids_sqlite_wal_reload_eval | 1423.30 | 1568.00 | RAM=36.8 KiB, Disk=2.3 KiB |
| mnemotechnics | 50_plus_10_incremental_delta_save | 10997.00 | 12255.30 | RAM=36.8 KiB, Disk=2.3 KiB |
| throughput_corpus | 200_mixed_pids_analyze_eval_T5 | 618.90 | 625.80 | RAM=157.1 KiB, 323,154 PIDs/s |

### Engine Coverage Census (`1..100,000`)

**L0 (`blind.exe census --l0 --start 1 --count 100000`):** 100,000 decoded, 0 errors, 148.12 ms (`675,105 PIDs/s`):

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| NonrenewableL0 | 57019 | 57.02% | 2, 4, 6, 8, 10, 12, 14, 16 |
| FiniteSupplyL0 | 23432 | 23.43% | 691, 697, 727, 733, 763, 769, 799, 805 |
| GuardFlowD0 | 14085 | 14.09% | 3, 5, 9, 11, 15, 17, 21, 23 |
| ResourceLoopDeltaClosed | 4308 | 4.31% | 1771, 1879, 2402, 2420, 2421, 2425, 2510, 2528 |
| GeneralL0 | 579 | 0.58% | 4693, 4801, 5990, 6098, 6099, 6398, 6416 |
| PureD0Unguarded | 524 | 0.52% | 1, 7, 13, 19, 25, 31, 127, 133 |
| ResourceLoopAutonomousD0 | 53 | 0.05% | 40633, 40741, 44521, 44629, 48409, 48517, 52297, 52405 |

**Canonical (`blind.exe census --start 1 --count 100000`):** 100,000 decoded, 0 errors, 176.05 ms (`568,009 PIDs/s`):

| Engine Class | Count | Share | Samples |
|---|---:|---:|---|
| NonrenewableL0 | 36780 | 36.78% | 2, 4, 6, 8, 10 |
| Hierarchical(1) | 28590 | 28.59% | 19, 20, 21, 22, 41 |
| FiniteSupplyL0 | 14838 | 14.84% | 1019, 1025, 1063, 1069, 1107 |
| GuardFlowD0 | 9659 | 9.66% | 3, 5, 9, 11, 15 |
| Hierarchical(2) | 6008 | 6.01% | 415, 416, 417, 418, 437 |
| ResourceLoopDeltaClosed | 2854 | 2.85% | 2603, 2735, 3550, 3572, 3573 |
| Hierarchical(3) | 544 | 0.54% | 9127, 9129, 9149, 9151, 9171 |
| GeneralL0 | 367 | 0.37% | 6965, 7097, 8902, 8903, 9034 |
| PureD0Unguarded | 350 | 0.35% | 1, 7, 13, 23, 29 |
| ResourceLoopAutonomousD0 | 10 | 0.01% | 72277, 72409, 78085, 78217, 83893 |

## Pool pressure (rc0.1)

Internal build on `dev1.9.0-RC1` compared with the native engine from v1.8.2.
Run the [pressure benchmark](../benchmarks/pool_pressure.py) in a fresh Python process
per case, with the same SQLite file for both versions. Set `BLIND_FORCE_CTYPES=1` for
the C bridge. The default uses PyO3 when installed. The memory fields require optional
`psutil`. The seed path must be unused.

```powershell
$env:PYTHONPATH = "python"
$db = Join-Path $PWD ("target/pressure-" + [guid]::NewGuid() + ".sqlite")
python benchmarks/pool_pressure.py seed_db --db $db
python benchmarks/pool_pressure.py handles --kib 64
python benchmarks/pool_pressure.py stream --kib 1024
python benchmarks/pool_pressure.py stream --kib 4096
python benchmarks/pool_pressure.py load --db $db --kib 1024
python benchmarks/pool_pressure.py load --db $db --kib 4096
python benchmarks/run.py --mode full
```

The handles workload repeats the 200-PID corpus 500 times after ten warm-up passes.
Stream analyzes L0 PIDs 1 through 10,000 and evaluates 20 steps each. Load opens
the same v5 snapshot of that stream. Its timed section excludes a follow-up check
of the last 100 PIDs. A partial warm-up favors IR over auxiliary records. The
`updated_at` values can tie for programs saved in one transaction. Selective load
remains preferable when the exact target set is known.

### Results on Windows x64, 2026-12-12

Medians of five alternating pairs per pressure case. Memory is the increase in
private process bytes during the timed section, in MiB. A zero median means no
measurable growth after warm-up. It does not imply a zero-sized pool.

| Case and cache budget | 1.8.2 ms | rc0.1 ms | 1.8.2 MiB | rc0.1 MiB |
|---|---:|---:|---:|---:|
| Handles, PyO3, 64 KiB | 274.96 | 193.31 | 51.59 | 0.00 |
| Handles, ctypes, 64 KiB | 542.21 | 458.24 | 51.70 | 0.00 |
| Stream, 1 MiB | 116.21 | 77.52 | 8.50 | 5.27 |
| Stream, 4 MiB | 220.58 | 76.08 | 15.36 | 12.28 |
| Stream, 256 MiB | 74.74 | 73.19 | 35.17 | 35.00 |
| Load, 1 MiB | 68.72 | 5.96 | 7.09 | 2.07 |
| Load, 4 MiB | 67.90 | 15.27 | 8.50 | 8.79 |
| Load, 256 MiB | 13.90 | 14.46 | 12.78 | 13.03 |

The last handle changed from 101999 to 199. PyO3 grew by at most 72 KiB over
the five runs. At 1 MiB, load retained 2,855 IRs and hit 28 of the 100 follow-up
queries. At 4 MiB it retained all 10,000 IRs and hit all 100. Both budgets previously
retained zero IRs. At 4 MiB the process retained 0.29 MiB more after load while
the increase in peak private commit fell from 12.51 to 9.91 MiB. At 256 MiB the
reload difference changed direction on repeated loads in one process (14.39 to
13.55 ms). There is no consistent speedup claim for that budget.

For each North Star case, take the median p50 across 16 alternating pairs of
fresh processes in full mode. The table gives the geometric mean of rc0.1 latency
divided by baseline latency, minus one. Positive values indicate more time.

| Suite | Latency change |
|---|---:|
| d0_core | −6.49% |
| l0_deltas | +1.88% |
| hierarchy_xd | −1.57% |
| mnemotechnics | +1.45% |
| throughput_corpus | 0.00% |

Cold cook and save for 50 PIDs measured 1.911 to 2.004 ms. A separate run of
12 pairs with 21 new files per process gave 1.564 to 1.574 ms. The quick check
gave 1.913 to 1.893 ms. The 200-PID hot corpus measured 136.1 µs in both builds.
The largest L0 slowdown was `dormant_delta_crt_1M_steps` at 80.65 to 85.10 µs.
A separate 400-round L0 run across 12 pairs confirmed the direction (79.8 to
84.5 µs). The aggregate L0 change in that run was +0.62%. No L0 solver changed.

The C bridge can pay to rebuild an old evicted ID, particularly when alternating
between multiple evicted programs. PyO3 program objects keep their own IR alive.
The registry grows with distinct programs. See the [limits in ADR 0016](adr/0016-pool-pressure.md).

## L0 wake-up (rc0.2)

[ADR 0017](adr/0017-l0-residuals.md) describes the post-jump reduction. The
previous 5.5% slowdown was on the CRT case alone. On Windows x64, run the
unchanged full suite in fresh Python processes with PyO3 release binaries.
Use each of the six orders of the three versions three times, for 18 runs
per version. Each cell below is the median of the per-run p50s in µs.

| Case | v1.8.2 | rc0.1 | rc0.2 |
|---|---:|---:|---:|
| Dormant delta, CRT, STOP at 1,078,207 | 80.25 | 85.00 | 8.25 |
| Dormant delta, STOP at 5,183 | 58.175 | 59.475 | 9.55 |
| D0, three four-variable blocks | 7.10 | 6.10 | 7.10 |
| Cook and save 50 PIDs | 1,916.95 | 1,908.80 | 1,919.25 |
| Evaluate 50 warm PIDs | 82.50 | 82.35 | 82.10 |
| Mixed 200-PID corpus | 135.55 | 136.85 | 136.40 |

Geometric mean of per-case latency ratios minus one. Positive means slower.

| Suite | rc0.2 vs v1.8.2 | rc0.2 vs rc0.1 |
|---|---:|---:|
| d0_core | −0.97% | +1.14% |
| l0_deltas | −61.13% | −61.81% |
| hierarchy_xd | +0.36% | −1.06% |
| mnemotechnics | +0.06% | −0.06% |
| throughput_corpus | +0.63% | −0.33% |

The D0 block case was 16.4% slower than rc0.1 in the 50-sample full harness.
The difference did not persist in a separate check using all six orders twice.
At 1,000 calls the medians were 5.70 µs for rc0.1 and 5.65 µs for rc0.2.
Timing 51 batches of 100 calls after 50 warm-ups gave 5.478 and 5.419 µs per
call. The D0 suite took 0.99% and 2.40% less time respectively in those checks.
Keep the full-mode result for the acceptance gate.

In a separate eight-round comparison at 200 calls per case, starting at the CRT
wake state cut the remaining evaluation from 60.6 to 6.3 µs. Finishing on the
first active delta took 4.2 and 3.7 µs. Short horizons ending exactly at wake
rose from 41.5 to 43.55 µs for CRT and from 71.85 to 73.95 µs for the other
relay. Those horizons do not use the long tail optimization.

### Retained bytes and pressure

Read `Pool.stats()["tracked_bytes"]` after evaluating each relay in its own pool.
Use 100 warm calls after four warm-ups. For the corpus runs, use 20 steps and
initial twos, as in `pool_ram_compaction_and_evict_heap_coalescing_exact_lru`
and `benchmarks/pool_pressure.py stream`.

| Case | rc0.1 bytes | rc0.2 bytes |
|---|---:|---:|
| CRT | 13,060 | 15,968 |
| Other relay | 12,500 | 17,104 |
| 50 L0 PIDs | 58,164 | 57,148 |
| 200 mixed PIDs at 20 steps | 209,828 | 208,628 |
| 10,000 L0 PIDs | 16,402,124 | 16,062,536 |

The two relays pay for a reusable continuation. Neither evicted any entries at
32 KiB. At 16 KiB the second relay evicted one entry and stayed warm. At 8 KiB
both evicted 315 entries over 105 evaluations, up from 210, while median times
fell from 120.5 to 53.05 µs for CRT and 93.75 to 57.75 µs for the other relay.
Six alternating pairs of 10,000-PID streams retained 2,041 IRs at 4 MiB, up
from 1,997. Median stream time changed from 75.67 to 76.11 ms at that budget.

For a changing support, start the 62-variable relay at pass 5,083. In canonical
order, select the first nine zero coordinates of its first cycle. Toggle these
to one according to masks 0 through 499, then replay all 500. Use a fresh 32 KiB
pool, warm the seed once, allow 200 passes and stop on the drain. In eight
alternating pairs, all state digests matched and all stops were at pass 100.
Median private-byte growth between warm-up and replay completion fell from
1,228,800 bytes to zero. This process counter includes allocator effects. The
old derived-region map was outside pool accounting. Median replay time per
query fell from 26.28 to 16.43 µs.

## Acceptance Gate (Required by `AGENTS.md`)

Every proposed optimization must pass:
- 100% differential oracle verification (`python -m unittest discover -s tests`)
- `>= 1.20x` suite geomean speedup OR `>= 2.00x` family speedup OR `>= 20%` RAM/disk reduction
- Zero regressions `> 2%` on any North Star suite geomean.
