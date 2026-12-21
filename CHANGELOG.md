# Changelog

All notable releases of **Blind-TIPL** are summarized below. Measured performance baselines live in [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).

## [3.2.1] - 2026-12-21

Capstone Audit Fixes & Ecosystem Alignment (paired with `Limb-TILC v1.2.2` and `Pimp-PLIM v0.8.1`):

- **Iterated `U-RC2CM` 222-Bit Simulation Theorem (`lean/BlindTheory/Theorems/UniversalRc2cmCanon222.lean`):** Added `rc2cmRun`, `ValidCfg`, `SafeStep`, `rc2cmStep_preserves_valid`, and the `n`-step iterated simulation theorem `rc2cm_canon_run_simulates`, explicitly documenting that unrestricted `(op = 0, q >= 1, s = 1, e = 1)` exits `{0, 1}` unless guarded by `SafeStep`; audited in `scripts/audit_all_lean.ps1` (`70/70` `#print axioms`, `0` warnings).
- **Checked `FRACTRAN` Exponent Normalization & Unreduced Semantics Docs (`blind-core`, `docs/`, `README.md`):** Replaced silent `saturating_add` in `normalize_exps` with `checked_add` (`try_normalize_exps`, `FractranFraction::try_from_exps`, `FractranProgram::try_from_exps`, fail-fast `from_exps`), added regression tests for `u32` overflow rejection and `4/2` vs `2/1` behavior, and documented unreduced-fraction semantics in `README.md`, `docs/ARCHITECTURE.md`, and `docs/SEMANTICS.md`.
- **GFM Table Fix & Ecosystem Diagram (`README.md`):** Replaced raw `` `|B| = 1` `` inside the `README.md` table cell with `` `card(B) = 1` `` and aligned the ASCII ecosystem diagram with `Limb-TILC v1.2.2` (`40` BLC tags, `81` Lean, `382` theorems) and `Pimp-PLIM v0.8.1` (`27` Lean, `350` theorems).

## [3.2.0] - 2026-12-19

First-Billion L0 Closure, `lean/BlindTheory/` Precompiled Library, Depth-Independent Hierarchical-Delta Rules, Generic `blind-its` + Native `FRACTRAN`, Workspace Pruning & 15.88M PIDs/s Canonical Census Release:

- **Focused 13-Crate Workspace & Core Speedups (`-40,500` LOC):** Removed unrelated external competition satellites (`blind-bb`, `blind-circuit`, `blind-ehrhart`, `d0::qdq_{int8,lean4}*`, and satellite Python/script wrappers) while preserving 100% of core TIPL (`l0::ehrhart*`, `d0::seq_synth*`, `blind-cone`, `blind-its`, `blind-table`, `blind-store`, `blind-wasm`, and `Plim`/`Limb` downstream APIs), trimming MCP tools to `38` (`blind_discover` `7 -> 5` formats); added the Canonical `BoundedMacroL0` stack fast-path in split `census_fast_tree/{mod,decode}.rs` (`15.88M PIDs/s` on `1..=2M`, `0` `GeneralHierarchical`, `100%` parity) and cut warm Rust (`15.86 s`) and dual-backend Python (`9.43 s`, `532/532`) test wall times by `2.6×–4×`.
- **Precompiled `lean/BlindTheory/` Library, `audit_all_lean.ps1` & Zero-Gap Lean 4.37.0 Verification (`lean/`, `blind-core`, `blind-its`, `scripts/`):** Created 11 real zero-warning `.lean` modules on disk (`BlindTheory/{Semantics,Invariants,Its}.lean`, 7 standalone `< 1,000` LOC theorem modules backed via `wasm32`-clean `include_str!` removing `~2,740` Rust LOC, and `lean/Audit.lean`) plus parallel DAG `.olean` auditor `scripts/audit_all_lean.ps1` (`68/68` `#print axioms`, `4.78 s` cold / `0.46 s` warm); fixed `FiniteStepTermination` (`max_steps >= 3` via recursive `emit_rcases_tree`), `ConstGuardProjected`/`HierSinkProjected` nested `namespace Sub` collisions (`CgSub`/`HierSub`), `GeometricSaturation` chunked prefixes, removed the `SemigroupGrowthWitness` `rfl` tautology and Python hardcoded/regex-scraped Lean strings (`export_l1h1_d0_decidable_lean4()`), and upgraded `lean4_v240_corpus.py` with comment-aware scanning, automatic `#print axioms` across all `1,905` public theorems (`132/132` modules, `154/154` theorems, `8.77 s`), and 10 newly verified core axiom certificates.
- **Depth-Independent Hierarchical-Delta Rules (`blind-core`):** Generalized `CountdownTimerClosed` (arbitrary depth/width `region_support_closure` + Brent cycle with `BitBudget` pre-check) and recursive `TreeIdempotent` (fixing `full = true` + static `partial_auto` hook); added Pass-1 delta peeling inside `CALL` via the sound 1-unit debit/flag gadget with linear op-by-op Lean 4.37.0 proofs (`l1_reduce/{peel,lean4_peel}.rs`) and exact 1-pass bottom-up `L(d) -> L(d-1)` lowering; split `macro_lower/` and `dag_split_graph.rs`, extending `dag_split` to multi-stage `D <= 8`, Autonomous Source-SCC peeling, monotonic call guards (incl. multi-writer additive `write_only` guard fix on `PID 63704094`), and memoized `PeeledClock` with unconditional `STOP`-before-`BitBudget` safety.
- **Generic `blind-its` Upgrades, `L2+` Summaries & Native `FRACTRAN -> MultiLocIts` (`blind-its`, `blind-core`):** Added 2-level lexicographic `PerLocRanking` with `per_loc_inv` and double `Nat` induction in Lean 4.37.0, coupled `PerLocPolyhedron x PerLocModular` synthesis, exact pure-`LIA` `ItsDivWitness` on `ItsRule`/`MultiLocRule`, and `multiloc/accel.rs` (SCC-local active-variable projection + `accelerate_self_loops`); wired recursive `L2+` `HierItsSummary` and summary-assisted `HierMultiLocIts` (`multiloc_prove/export_lean.rs`); added thin native `crates/blind-core/src/fractran.rs` (unreduced fraction semantics + 1-hot state-prime phase splitting + `BlindFractran` Lean 4.37.0 bridge) proving Conway `PRIMEGAME` non-halting (`846 µs`) and `ADDER` (`562 µs`) / `MULT` ($\forall a, b \ge 0$, `36.9 ms`) terminating with live Lean 4.37.0 proofs.
- **Expanded 22-Entry Verified `champion_catalog` (`blind-core`, `blind-ffi`, `blind-wasm`, Python):** Added `AntihydraL0` (`74`b `L0`), `4` Graham's Number exceeders (`GrahamL4-64b-g1` `u64` Canonical, `GrahamL0-206b`, `GrahamL2-279b`, `GrahamL2-Kless-325b`), and `4` Laver table $q(5)$ champions (`LaverQ5-L0-273b`, `LaverQ5-L0-293b-Canon`, `LaverQ5-L1-287b`, `LaverQ5-L2-269b`), all verified for codec roundtrip and `batch(T) == step-by-step(T)` parity across Rust, WASM, PyO3, and `ctypes`.
- **Axioms 20–21, Chunked Lean 4.37.0 & Macro-Step Busy Beavers (`blind-core`, `blind-table`, `blind-cli`):** Added `ProofAxiom::ModularConeRouter` (Axiom 20, mod-`m` cone routing with zero-`omega` `InRes{q}` Lean 4.37.0 & pure-`LIA` SMT2), `ProofAxiom::HomogeneousScaling` (Axiom 21, flat-only `scaleState` Lean 4.37.0 & phased `LIA` SMT2), `ProofAxiom::ConstGuardProjected`, raised `PeriodicOrbit`/`RecurrentGuardLock` prefix caps to `2048` with 64-step chunked Lean 4 prefixes, moved `SinkProjected` directly after `cvass_mod`, and wired budget-safe `try_first_zero_macro_step` in `Pool::first_zero_until` (closing `28/32` first-billion L0 cases and solving Busy Beavers `282099293`, `259927990`, `713655646` in `< 1 ms`).
- **`GeneralL0` & `ConeClosedL0` Tail Latency Collapse (`blind-core`):** Fixed dormancy starvation in `eval_delta_plan` (`BurstOutcome`, `DeltaLoopState`, wired `modular_epoch`, `macro_step`, `cone_router`), added core-projected `periodic_block` and quadratic-sink `periodic_stride` ($q u_s + \binom{q}{2} du_s$), hardened `NatMatrix::apply_power` & `ConeClosedL0` (`check_matrix_power_budget`, `scc` `n >= 2`, `poly_pow_mod_t` closed forms, `dp.cone_plan` reuse, `stride: 2` `odd_matrix` and `EuclideanReflect` `snap1` fixes, and 4 classifier/evaluator alignments), plus ephemeral `StrictRedirect` and `WCC <= 4` splitting (cutting slow `eval(1M)` tails from `52–66 ms` to `0.007–8.7 ms` / `~2 ms` post-NTT).
- **Zero-Alloc `u64` Stack Censuses, 5-Stage Frontier Hunt & 5-Layer `CensusReport` Parity (`blind-core`, `blind-py`, `blind-ffi`, `blind-cli`):** Added zero-heap `u64` stack tree decoder (`census_fast_tree/`) with `q`-tail factoring and bounded `L1H1-D0` TLS caching (`8.12M–40.08M PIDs/s` on 1M windows, `100.0000%` parity), 5-stage `hunt_frontier_worker` (stack decode -> `u128` Brent -> bounded `macro_step` -> collision-free `FrontierDedupKey` cache -> single `prove_never_certificate`), 4 static `O(ops)` hierarchy slots (`L2AlgLoop`, `CoupledSiblings`, `DagSplitHierarchy`, `HoistedHierarchy`), and identical `l0_frontier`, `l1h1_d0_breakdown`, and MCP `quotient` reporting across PyO3, `ctypes`, CLI, and MCP.
- **3-Prime 31-Bit CRT-NTT, Deep Hierarchy & DiskStore v5-Safe `Pool` Compaction (`blind-bigint`, `blind-core`, `blind-store`):** Added 31-bit CRT-NTT (`P1=998244353`, `P2=2013265921`, `P3=2130706433`, `>= 512` limbs, `2.5×–5.4×` faster 1M-bit `mul`/`sqr`), `Nat::sqr_ref`, zero-clone `SignedInt` ops, zero-alloc `Nat::write_le_bytes`/`bit`, vector-first `MatrixPowerCache`, persistent `BrentState` in `inductive`/`feedback`, structural `DISPATCH_NO_*` bits (`0..=11`), ephemeral matrix powers, and `Pool` compaction (`Alias` `16 B`, inline `IrEntry::dispatch_mask` `40 B`, bit-63 `ENTRY_FLAG_EPHEMERAL` `24 B`, `EvictKey::PhaseAtlas` `24 B`, `O(1)` `dirty_hier`, bounded `QuotientCache`) with 100% DiskStore v5 compatibility.

## [3.1.0] - 2026-12-17

Bottom-Up Hierarchical Execution, Inversion, Formal Proof & `L1H1-D0` Surface Release:

- **Canonical `L1H1-D0` Core & Fast Codec (`blind-codec`, `blind-core`):** Added `Limits::l1h1_d0()` (`max_depth=1, max_deltas=0, max_children=1`), zero-alloc `decode_l1h1_d0_u64`, `BudgetWitness` diagonal witness checks, `L1H1D0Plan` lazy per-entry-mask body-orbit classification (`GuardTerminating`, R1 `Periodic` finite-phase automaton beyond 256-bit horizons, R2 unipotent `Polynomial`, R3 `Exponential` O(1) tetration cutoff with strict pass-`t` STOP precedence), date-only `try_first_zero_l1h1_d0`, ephemeral `HierAux` negative-cache slots, and `L1H1-D0` census/inspect breakdown.
- **Bottom-Up `RegionSummary` & Hierarchical DAG Peeling (`blind-ir`, `blind-core`):** Added general `mazurkiewicz` commutation in `blind-ir`, cached bottom-up `RegionSummary` (`GrowthSummary`, `SupportSummary`, `ChildEvalPlan` integrating `L1H1D0`, `Idempotent` L1+ trees, `compile_k_pass_matrix`, and `build_support_orbit`), Tarjan-SCC feed-forward 1-stage and 2-stage timer/payment peeling (`dag_split` / `dag_split_stop`) with shadow-budget exclusion and write-only sink anti-recursion fixes.
- **Hierarchical Formal Proofs & Lean `4.37.0` Exporters (`blind-its`, `blind-core`):** Added `HierSinkSlice` (`ProofAxiom::HierSinkProjected` & `HierBackwardBasin`, lifting Canonical `L2` `PhaseAtlas(0)` closure across `1..=10,000` to `288/368`), native `L1H1-D0` `PhaseAtlas`, multi-`CALL` `l1_reduce` proofs, `BlindL1H1D0Decidable` (`|B| = 1` dichotomy in Lean `4.37.0`), `OneHotRingDivMod` call summaries, exact `L2+` tree `MultiLocIts` with `FlatBlock` chunking, wider `blind-its/multiloc` modular discovery (`n <= 12`), and stuttering-basin / `arith_filter` preservation fixes.
- **Hierarchical Past Inversion, Prime Sieve & Grand Table (`blind-ir`, `blind-table`):** Added static WCC read-only guard specialization and exact Cartesian `P^{-1}` / `Past Age` assembly, `RegionImageConstraints`, 3-regime `L1H1-D0` past inversion, hierarchical `classify_prime_sieve_region` / `prime_factorize_region` across `L0`–`L2+`, exact zero-float WCC box-GoE product in `blind-table`, and `TableLimitsKind::L1H1D0` across `render_table_window`, `render_macro_pyramid`, and `inspect_table_cell`.
- **Full 5-Layer `l1h1_d0` Parity (`blind-store`, `blind-dispatch`, `blind-ffi`, `blind-py`, `blind-cli`, `blind-wasm`, Python):** Wired `"l1h1_d0"` across `PrimeAtlas` (`tag = 3`), JSON dispatch, `blind_prime_decompose_query_json` C ABI (preserving `blind_prime_decompose_json`), PyO3 & `ctypes` `render_macro_pyramid` / `prime_decompose(..., limits=...)`, and MCP tool schemas with 100% PyO3 == `ctypes` parity and `wasm32` compatibility.
- **Build, Test & Lean `4.37.0` Proof Speedups:** Added `--profile release-fast`, consolidated `24 -> 9` Rust integration test binaries with Lean/Z3 batching and parallel LPT runners (`scripts/run_rust_tests.py`, `scripts/run_py_tests.py`), eliminated redundant dual-backend parity subprocesses, and sped up Lean `4.37.0` proof checking via minimal Nat octagon clauses (`OctagonDbm::minimal_nat_clauses`), streamlined `cones` / `cone_router` / `qdq_lean4` emitters, GIL release in `prove_never`, and pipelined LPT corpus verification (`scripts/lean4_v240_corpus.py`).

## [3.0.2] - 2026-12-17

Lean `4.37.0` Label Sweep & Ecosystem Patch Alignment:

- **Consistent Lean `4.37.0` Labels Across Active Code & Scripts:** Replaced all remaining `4.36.0` references across `72` active source, test, exporter prelude, and script files (`crates/`, `python/`, `scripts/`, `tests/`) to match the pinned `leanprover/lean4:v4.37.0` toolchain (`0` stale active references left).
- **Ecosystem Alignment:** Bumped workspace and Python package metadata to `3.0.2`, aligned with `Limb-TILC v1.0.2` and `Pimp-PLIM v0.5.2`.

## [3.0.1] - 2026-12-16

Pre-publication Hygiene & CI Hardening Hotfix:

- **Hardened CI Zero-Float Gate:** Updated `.github/workflows/ci.yml` so core `f32`/`f64` scanning explicitly scopes telemetry reporting fields (`census.rs`, `prime_frontier.rs`, `simd_census.rs`) and fails (`exit 1`) on any other core floating-point usage.
- **Removed Local Machine Paths & Fixed Links:** Replaced developer-local paths in `axioms_pisano_census.rs` (`std::env::temp_dir()`), `benchmarks/cone_vs_cdd.py`, `docs/BENCHMARKS.md`, and `docs/research/TIPL_FRONTIER_V2.md`; fixed relative link to `docs/BENCHMARKS.md` in `CHANGELOG.md`; updated Lean `4.36.0` display strings to `4.37.0` in `scripts/lean4_v240_corpus.py` and `scripts/fast_check.ps1`.

## [3.0.0] - 2026-12-16

Pure-Leaf Ecosystem Release (`Blind-TIPL v3.0.0`, aligned with `Limb-TILC v1.0.0` and `Pimp-PLIM v0.5.0`):

- **Clean `.xd` Handoff to `Pimp-PLIM`:** Removed `python/blind_tipl/compiler/`, `docs/XD_LANGUAGE.md`, `examples/*.xd`, and `tests/test_compiler_xd.py` while retaining `blind_core::tipl_parse::compile_tipl_source` and all `10` core tools in `crates/blind-cli/src/mcp_programs.rs`.
- **Single Offline UI Posture:** Removed embedded HTTP UIs from `blind-cli` (`ui*` and `blind ui`) and Python duplicates (`observatory*`, `studio_api`, `static/`), preserving the decoupled `web/blind-wasm-demo/` (`wasm-release`) and migrating API/dispatch coverage to `tests/test_api_dispatch.py` and `dispatch_wasm_json`.
- **Legacy Pruning & Domain Tests (`-31,296` net LOC):** Removed `ROADMAP*`, 6 legacy expedition/packaging scripts, `benchmarks/challenges/` (25 synthetic competition scripts), and 5 obsolete benchmark suites (`benchmarks/run.py` updated to `run_hierarchy_tipl`); renamed 24 Python and 87 Rust test modules by subsystem domain with zero lost assertions; pinned `lean-toolchain` (`leanprover/lean4:v4.37.0`, `141` modules / `163` theorems).
- **Packaging, Dual Licensing & CI:** Added root `LICENSE-MIT` and `LICENSE-APACHE` (`Copyright (c) 2026 David Beteta`), updated `Cargo.toml` (`3.0.0`, inherited across all 16 crates with `0` warnings) and `pyproject.toml` (`blind-tipl` `3.0.0`), updated `.github/workflows/{ci.yml,release.yml}` for Lean `v4.37.0`, `< 1,000` LOC, zero-float core, and PyO3/`ctypes` parity, and refreshed `README.md`, `AGENTS.md`, `docs/ARCHITECTURE.md`, `docs/BRIDGE_CONTRACT.md`, and `docs/DEAD_ENDS.md`.

## [2.9.1] - 2026-12-16

Correctness & Boundary-Case Maintenance Release:

- Hardened `hierarchy/{inductive.rs, l2_compose.rs}` initial ties and constant-factor polynomial scaling; reused compiled topology in `l0/resources.rs` only when all operations remain reachable; clipped `simd_census` ranges at `u64::MAX`; added `STOP` at $t = 0$, width, and `BitBudget` checks to standalone `pisano_accel.rs`.
- Added signed binary full-width fallback (`|x| >= 2^62`) and `max_depth`/`depth_limit_met` reporting in `blind-circuit::cmm`; distinguished `all_regions_resolved` from `is_pointwise_closed` with checked 32-pass `LiteralReplay` in `PhaseAtlas`; changed `ArithFilter::density_factor` to `Option<(u64, u64)>` with exact `gcd` and bounded joint periods.

## [2.9.0] - 2026-12-15

Structural `GF(2)` Synthesis, Multi-Input `CMM`, 64-Bit Census & `k = 3` `PhaseAtlas`:

- Added Union-Find block decomposition, `GF(2^8)` structural seeding (Horner bit-plane, input-`xtime`, Hadamard–Karatsuba), exact `u8` window SAT reduction, and `s-XOR`/`XOR3` hardware metrics in `blind-circuit` (`Whirlpool`/`Khazad` `64x64` `414` XOR, `AES InvMixColumns` `94` XOR, `ARIA 128x128` `384`/`416` XOR with Lean 4 proofs).
- Upgraded `mcm_shl` (`ExactBasisKey` up to 24 fundamentals, distance-1/2 MITM tables certifying `SCM 699829` & `FIR-12b`) and added multi-input `CMM` synthesis + O(k) term-mode Lean 4 exporter (`lean4_cmm.rs`).
- Added zero-redecode 64-bit `simd_census`, period-2 / modular-guard `PassLinearInvariant`, and faster `k = 3` `PhaseAtlas` / `past_age` closure.

## [2.8.0] - 2026-12-15

Memory Compaction, Warm `L0` Hot-Paths, `CountdownTimerClosedL0` & 100M/200M Cryptid Closure:

- Compacted `GuardFlowPlan` (`536 B -> 160 B`), `L0Plan` (`392 B -> 104 B`), and `Pool` metadata (`-59.8%` tracked analyze RAM, `DiskStore v5` unchanged); added O(log T) Pisano macro-epoch accelerator and `CountdownTimerClosedL0` (`100%` collapse of `GeneralHierarchical` on `1..=10M`).
- Added Axiom 19 (`PisanoDoubling`) + `PassLinearInvariant` pullback + stride-64 lookup, closing `4/4` remaining `100M` L0 cryptids (`0` survivors) and the sole `200M` open prime with live Lean 4 proofs.

## [2.7.0] - 2026-12-14

Depth-Bounded `GF(2)`/`u128` LNS, Exact `MCM`, `771/771` `k = 2` `PhaseAtlas` & `340`-Bit Universal `L0`:

- Added depth-bounded `GF(2)` optimizer, wide `u128` LNS, O(k) term-mode Lean 4 `GF(2)`/`MCM` exporters, and exact A-op IDA* `MCM` search (`699051 == 5` ops `proved_optimal = true`).
- Closed `771/771` (`100%`) irreducible `k = 2` L0 primes in `PhaseAtlas` (with `DiskStore v5` V2 codec) and proved the strict `k >= 3` universality lower bound in Lean 4; compressed `UniversalBctL0` to `340` bits and added `222`-bit `U-RC2CM` `L1` + 13-entry `champion_catalog`.

## [2.6.0] - 2026-12-14

Guarded BCT Universal `L0`, `Past Age` Mutual Exclusion, General `L2` Algebraic Loops & `L1` `PhaseAtlas`:

- Added `UniversalBctL0` + formal `k >= 2` Lean 4 lower bound, mutual-exclusion `Past Age` propagation (`97.5%` `Unknown` reduction), `L2` algebraic loop recognizers (`IteratedDiv`, `IteratedMul`, `ValP`), `L1 -> L0` reduction v2 (`90.4%`), and native `L1` `PhaseAtlas` (`98.1%`).

## [2.5.0] - 2026-12-14

Workspace Consolidation:

- Enforced workspace-wide `fmt`, `clippy -D warnings`, `wasm32`, and `< 1,000` LOC gates; introduced unified `wasm32`-clean `blind-dispatch`; extracted standalone `blind-bb` and decoupled `blind-circuit`; unified Lean 4 / SMT-LIB2 emitters and consolidated `scripts/lean4_corpus/`.

## [2.0.0] – [2.4.1] - 2026-12-11 to 2026-12-13

La Gran Tabla, Backward Past ($P^{-1}$), `PhaseAtlas`, `UniversalCtsL0` & Soundness Hardening:

- Introduced `blind-table` (`Fate`, `Past`, `Age`, `render_macro_pyramid`, `trace_genealogy`), `blind-ir::past` ($P^{-1}$, GoE counting, `10^18+` exact `Past Age`), `PrimeAtlas` + depth-3 MITM / hierarchical inverse synthesis, `PhaseAtlas`, `785`-bit guardless `UniversalCtsL0` + Lean 4 proof, `compile_tipl_source`, and `blind-wasm` offline demo.
- Fixed `Past Age` infinite-parent boundary (`PID 775`: `age = 1`), `UniversalCts` halting/verification edge cases, and 53-bit JavaScript PID serialization in `v2.4.1`.

## [1.0.0] – [1.9.2] - 2026-12-06 to 2026-12-10

Core TIPL Engine, Formal Proof Certificates & Satellite Research Crates:

- Established `pid-tree-v1`, `SmallNat`, `RegionIr`, SQLite WAL v5 `DiskStore`, `BLNDSUCC` succinct stores, PyO3 `_core` + `ctypes` parity, `blind mcp`, collaborative `D0`/`L0`/hierarchical engines, Axioms 1–18 with zero-axiom Lean 4 & SMT-LIB2 export, and satellites (`blind-its`, `blind-circuit`, `blind-ehrhart`, `blind-bb`).
