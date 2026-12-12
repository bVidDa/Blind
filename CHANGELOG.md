# Changelog

All notable changes to **Blind** are documented in this file.
Measured gate numbers and head-to-head comparisons are maintained in [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).

## [1.9.0-rc1.3] - 2026-12-12

Internal RC2 checkpoint on top of rc1.2. The published package version stays at 1.9.1.

- Compact port sets use inline masks for narrow regions and one packed index buffer for wide regions. SQLite v5 keeps the same ordered lists. Rust clients reading `PortSignature` vectors should switch to `reads()`, `consumes()`, `writes()` and `write_only()`, which yield `u32` values.
- Added ordered `SequenceAtlas.query_orbit_batch` in Rust, PyO3 and ctypes. Bounded queries share trajectories while preserving all prediction buckets, exact weights and stable ties.
- Added exact periodic powers for eligible binary D0 transitions with transient coordinates. Certificates count toward the power-plan cache and are regenerated from canonical matrices. STOP and reverse PID links retain their existing paths.
- Skip unit-weight partial laps, avoid impossible nontrivial spectral periods on reduced cores and propagate L0 reachability in both directions. Count retained ladder storage even after a budget error.
- Skip redundant canonical cache probes and avoid a PyO3 GIL handoff on uncontended analysis of small PIDs without instruction limits.
- Reuse the checked short evaluator for bounded flat delta calls without a local stop, including exact replay if a u64 addition overflows.
- Reuse exact Fibonacci doubling for powers whose polynomial is a monomial multiple of `x² - x - 1`. This avoids a large coefficient ladder during hierarchical evaluation.

## [1.9.0-rc1.2] - 2026-12-12

Internal RC2 checkpoint on top of rc1.1. The published package version stays at 1.9.1.

- Added ordered batch synthesis for related sequences through Rust, PyO3 and ctypes. The optional compilation cache holds at most four verified D0 templates and expires at the end of each batch. Every prefix is checked independently.
- ActiveScientist predictions and consecutive OEIS and Ehrhart checks advance from the complete previous state after one initial jump. Isolated horizons and timed synthesis calls retain their original semantics.
- PyO3 fills the state buffer in place and builds result tuples without a temporary vector of Python objects.
- Documented scoped SequenceAtlas reuse and added `benchmarks/sequence_batches.py` for reproducible comparisons.

## [1.9.0-rc1.1] - 2026-12-12

Internal RC2 checkpoint on top of 1.9.1. The published package version stays at 1.9.1.

- ActiveScientist uses the synthesized program's encoding limits and checks the descriptor before registration. A failed prediction leaves the hypothesis registry unchanged.
- Observatory preserves the encoding and large decimal inputs through the Microscope handoff. The CLI reports the actual synthesis mode for both canonical and D0 programs.

## [1.9.1] - 2026-12-12

Maintenance release (no new wave; benchmark rigor, semantic bugfixes & external sweeper wiring):

- **Fixed `termcomp_ari_real.py` non-termination vs safety labeling bug:** Two guarded regression loops (`ari_synth_safety_coupled_guard`, `ari_synth_safety_4var_invariant`) that decrement `y` to `0` under `:guard (and (> x 0) (> y 0))` terminate in 5 and 3 steps; they are now properly classified as `safety_invariant` (`x > 0` holds at every reachable step) rather than `non_terminating`, with a regression guard in `tests/test_challenge_benchmarks.py`.
- **Wired real `--external-dir` verification in `chccomp_lia_lin.py` and `termcomp_ari_real.py`:** `_sweep_external_chc_dir` and `_run_external_ari_sweep` now invoke `parse_chc_to_multiloc_spec` / `parse_ari_to_multiloc_spec` + `verify_multiloc_its` on genuine external `.smt2` and `.ari` files instead of returning hardcoded `"unsolved"` / compile-only statuses.
- **Documentation & benchmark precision cleanup:** Clearly separated internal synthetic regression benchmarks from official competition corpora across `benchmarks/challenges/` and `README.md` (accurately qualifying the `4 x 5M` 3-seed L0 frontier scan, AES `94` XORs vs `91–92` published heuristic SOTA with Lean 4 `BitVec 32` proofs, classical Birkhoff `B_4`, separable ROBDD `EdgeDd` vs coupled `verify_qdq_int8`, and `min(c, q)` 1-token zero-test in guardless `L0`).
- **Version Bump:** Bumped workspace crates (`Cargo.toml`), `pyproject.toml`, `blind_tipl.__version__`, and MCP/UI version strings to **`1.9.1`**.

## [1.9.0] - 2026-12-12

Waves 53–56 + `dev1.9.0-RC1` (`rc0.1`/`rc0.2`): 3-Level Prime PID Sieve (`99.05%` 28-bit Frontier Filter), `MultiLocIts` CFG Verification Engine, Hybrid `L1 -> L0` Stuttering Flattening & `HierarchicalMultiLocIts`, Cross-Level `L1`/`L2`/`L3` Mazurkiewicz Hoisting (`111x` speedup), Deterministic Parallel `blind-circuit` (`7.7x` AES) & `blind-ehrhart` (`3.4x` `B_4`), Blind Studio v3, GIL-Free Heavy `AnalyzedProgram` Eval, 26 MCP Tools & `76/76` Live Lean 4.36.0 Kernel Verification.

- **Pool Pressure, Handle Reuse & O(1) Alias Eviction (`rc0.1`):** Reuse pool-local program IDs across repeated analyses and equivalent sublanguages (preserving handles after LRU eviction while checking every request's limits), evict only the departing IR's PID aliases via compact owner lists, and bound bulk v5 SQLite hydration under memory pressure (`51.6 MiB -> 0 MiB` handle growth, `11.5x` faster 1 MiB load). See [ADR 0016](docs/adr/0016-pool-pressure.md) and [pool measurements](docs/BENCHMARKS.md#pool-pressure-rc01).
- **Budgeted L0 Residual Plan Reuse (`rc0.2`):** Reuse the reachable part of an L0 plan after dormant D0 jumps, advance independent residual components to the exact STOP date, route unit transfers via D0 functional powering without dense matrices, and replace the unbudgeted 512-entry derived-region map with one LRU-budgeted reduction per resident plan (`-61.1%` `l0_deltas`, `9.7x` faster CRT wake-up). See [ADR 0017](docs/adr/0017-l0-residuals.md) and [L0 measurements](docs/BENCHMARKS.md#l0-wake-up-rc02).
- **Wave 53 — 3-Level Prime PID Sieve & Exact Rewrite Algebra (`blind_ir::prime_sieve`, `blind_core::l0::prime_frontier`):**
  - Strictly separated Level 1 exact $\mathbb{N}^W$-equivalent `StrictNormalForm` (rank-$\le 4$ dead-op/dead-target elimination + Mazurkiewicz trace canonicalization + alpha-renaming, reducing e.g. `PID 16,777,232 -> PID 8`), Level 2 `PrimeFactorization` (disjoint connected-component factorization $P = P_1 \otimes \dots \otimes P_k$, passive sinks, and preserved const-guard static bifurcations), and Level 3 `AsymptoticConjugacy` (explicitly marked asymptotic-only).
  - Added fast zero-heap stack-decoded `hunt_prime_frontier` filtering `99.05%` of the 28-bit L0 frontier before instantiating `Pool` or the prover.
- **Wave 54A — `blind-its` v2 Multi-Location CFG Engine (`MultiLocIts`):**
  - Added zero-float `MultiLocIts` CFG verification (`PerLocOctagon`, `PerLocFarkasPolyhedron`, `PerLocModular`, `PerLocRanking`, `FinitePathTermination`) with independent certificate micro-verification, exact BFS counterexamples, pure-`LIA` SMT-LIB2 (`z3`) export, and zero-`axiom` Lean 4.36.0 (`namespace BlindIts`) proof export.
- **Wave 54B — Hybrid `L1 -> L0` Stuttering Flattening & Complete `L1 -> MultiLocIts` Verification:**
  - Added `flatten_l1_to_l0` (1-token `JZDEC` phase automaton with exact $k+1$ stuttering simulation on `PID 342,709,206,928,087`) and `ProofAxiom::HierarchicalMultiLocIts` covering 100% of `L1` guard arities (0/1/2-guard `CALL` bodies + mid-pass `x[sv] == 0` drops restored in post-ops) with live Z3 and Lean 4.36.0 proofs, plus pure-Python multi-location `.ari` / `.smt2` parsers (`benchmarks/challenges/multiloc_formats.py`).
- **Wave 55A — Cross-Level `L1`/`L2`/`L3` Mazurkiewicz Hoisting & Sibling Fusion (`blind_ir::hier_hoist`, `blind_core::hierarchy::hoist_eval`):**
  - Added sound port-signature Mazurkiewicz sibling fusion and loop-invariant disjoint child hoisting (`analyze_hoist_plan`, `verify_hoist_soundness`, `eval_hoisted_hierarchy`) preserving exact `STOP` and `BitBudget` semantics (`111x` speedup on hoisted hierarchical workloads).
- **Wave 55B — Deterministic Parallel `blind-circuit` & `blind-ehrhart` Engines:**
  - Added deterministic `std::thread::scope` multi-threaded search in `blind-circuit` (`7.7x` speedup on AES `32x32` MixColumns) and parallel cone decomposition in `blind-ehrhart` (`3.4x` speedup on Birkhoff `B_4`).
- **Wave 56 — Blind Studio v3, Full-Stack `v1.9.0` Parity, GIL-Free Heavy Eval, 26 MCP Tools & `76/76` Live Lean 4.36.0:**
  - Built offline zero-CDN, XSS-safe **Blind Studio v3** (`ui_studio.html`/`css`/`js` + `ui_studio.rs` + Python `studio_api.py` `/api/discover` bridge) with 4 tabs (Prime PID Explorer, Proof & Verification Lab, Circuit & Polytope Studio, Universal Discover) while preserving all legacy `blind ui` endpoints.
  - Exposed `prime_decompose`, `hunt_prime_frontier`, `verify_multiloc_its`, `flatten_l1_to_l0`, and `hoist_hierarchy_info` across PyO3 (`blind-py`), C ABI (`blind-ffi`), and Python (`blind_tipl._v190`) with 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity; released the GIL inside `AnalyzedProgram::eval_inner` for heavy evaluations (`steps > 1000`); updated `blind_discover` for multi-location ITS auto-detection and L0 PID `prime_decompose` summaries.
  - Expanded stdio MCP v2 server to **26 tools + 5 resources** (`blind_prime_decompose`, `blind_hunt_prime_frontier`, `blind_verify_multiloc_its`, `blind_hoist_hierarchy`) and expanded `scripts/verify_lean4_kernel.py` (`lean4_corpus_v190.py`) to **76/76 live Lean 4.36.0 kernel-verified theorems**.
  - **Version Bump:** Bumped workspace crates (`Cargo.toml`), `pyproject.toml`, `blind_tipl.__version__`, and MCP server version to **`1.9.0`**.

## [1.8.2] - 2026-12-12

Maintenance release (no new wave; merged from `dev1.8.2` with portable `~/.elan/bin` Lean fallback):

- Fixed STOP evaluation under tight integer budgets. For PID `293` with input `(1, 0, 1, 1, 0)`, horizon 9 and STOP on coordinate 0, `first_zero_until` finds step 1 even with a one-bit budget. Full evaluation requires two bits to return `(0, 1, 0, 2, 1)` and raises a budget error at one bit.
- Enforced instruction limits on cached analyses, protected D0 support lookups from immediate eviction and rejected malformed delta operands before octagon transfer.
- Corrected SQLite payload totals after incremental saves, direct writes, rollback and external commits. Stale LRU entries now preserve pending writes and ephemeral flags.
- Restored single-transaction first saves and compacted new v5 caches. Existing v5 files remain readable and writable. Normal mode stages new files privately and initializes an empty WAL separately from fact writes. Full synchronization is unchanged. See [measurements](docs/BENCHMARKS.md#sqlite-maintenance-comparison) and [durability limits](docs/adr/0015-compact-sqlite-snapshots.md).
- Fixed high-bit loss when aligning dyadic weights, released ctypes pools retained by the `.xd` cache and reported the active Python backend after automatic fallback.
- Made live Lean tests portable across `PATH` and `~/.elan/bin` on Windows/Linux/macOS, kept strict latency checks in optimized builds, and formatted/split long Rust modules while preserving public imports.

## [1.8.1] - 2026-12-10

Maintenance release (no new wave): integrated the 20-challenge external benchmark suite from `blind_bench` directly into `master`.

- **20-Challenge External Benchmark Suite (`benchmarks/challenges/` + `tests/test_challenge_benchmarks.py`):**
  - Merged Waves 1–3 external competition & research benchmarks (20 challenges covering `SV-COMP`, `CHC-COMP`, `TermCOMP/TPDB-ARI`, `MCC PNML`, `BioModels SBML`, `Normaliz/LattE`, `SPIRAL/MDS`, `Skolem/Purser`, `VNN-COMP ONNX INT8`, `bbchallenge`/Lean 4, OEIS, Sandpile, Petri/CRN, Matrix Mortality/JSR, and SLP chains) plus `run_all.py`, `analyze_results.py`, and `external_formats.py`.
  - Standardized all remaining documentation/comment references in `benchmarks/challenges/` and `tests/test_challenge_benchmarks.py` to `Blind`, `blind_tipl`, and `BLIND_FORCE_CTYPES`.
  - Synchronized `blind_bench` (`Blind-A4-bench`) with `master` at `v1.8.1` for isolated development of future benchmark waves.

## [1.8.0] - 2026-12-10

Waves 49–52: Constructive Guardless `L0` Universality, Fast-Path `RelayFusion` & `MonotoneSubTuring`, Compositional `depth >= 1` `CALL -> blind-its` Proofs, `blind-circuit` v2 (`u128` `cols <= 128` + `BlindCircuit` Lean 4.36.0), `blind-ehrhart` Exact H-Rep Barvinok Engine, `BlindQdq` Lean 4.36.0, Hankel `F_p` `seq_synth` deg `<= 10`, Universal `blind_discover`, `bb_bridge` v2, 22 MCP Tools & `61/61` Live Lean 4.36.0 Kernel Verification.

- **Wave 49 — Constructive Guardless `L0` Universality & Fast-Path L0 Architecture:**
  - Added `blind_core::l0::universal_l0` (`build_universal_l0`, `compile_minsky_to_l0`, `export_lean4_jzdec_soundness`) compiling a 53-state, 7-register Universal FRACTRAN Minsky machine into a single guardless `L0` PID with zero-`axiom` Lean 4.36.0 (`namespace BlindUniversal`) soundness proofs.
  - Added `blind_core::l0::{relay_fusion, macro_step}` and `blind_core::pool::quotient_cache`: sound $O(\text{ops})$ `MonotoneSubTuring` vs `ZeroTestCapable` classification, `fuse_relays` internal IR reduction + conserved ping-pong pair detection, `QuotientCache`, and 4-stage `MacroStep` screening.
- **Wave 50 — Compositional `depth >= 1` Hierarchical Verification (`CALL -> blind-its`):**
  - Added `blind_core::hierarchy::compositional_prove` (`ProofAxiom::HierarchicalItsSummary` with `DeadCall`, `SingleStepCall`, `AffineDrainCall`, and `DivModCall` exact summaries), live Lean 4.36.0 + pure-`LIA` SMT-LIB2 proof export, and deterministic `census_depth1_frontier`.
- **Wave 51 — `blind-circuit` v2 (`cols <= 128`) & `crates/blind-ehrhart` Exact H-Rep Engine:**
  - Upgraded `blind-circuit` (`synthesize_gf2_xor_v2`, `Gf2SynthOptions`, `u128` `cols <= 128` supporting Whirlpool `64x64`, Tellegen transposition duality, XZL 4-dual lookahead, exact Kraft `max_depth`, and `BlindCircuit` Lean 4.36.0 equivalence proofs for both `GF(2)` XOR and MCM/SHL).
  - Added standalone workspace crate `crates/blind-ehrhart` (`compute_ehrhart_hrep`, `parse_normaliz`, `birkhoff_polytope`, `magic_square_polytope`, `eval_ehrhart_at`) with zero-float HNF lattice projection, symmetry-orbit Barvinok decomposition (`B_4` in `< 50 ms`), and Ehrhart-Macdonald reciprocity verification.
- **Wave 52 — `BlindQdq` Lean 4.36.0, Hankel `F_p` `seq_synth` deg `<= 10`, Full-Stack `v1.8.0` Parity, `blind_discover` & 22 MCP Tools:**
  - Added zero-`axiom` Lean 4.36.0 exporter for signed `INT8 QDQ` networks (`blind_core::d0::qdq_lean4::export_qdq_lean4`, `namespace BlindQdq`) covering both IBP and mixed-sign cancellation BaB proofs, plus Hankel `F_p` fast screening (`l0/seq_hankel.rs`) and `seq_synth` degree `<= 10`.
  - Exposed `build_universal_l0`, `fuse_relays`, `census_depth1_frontier`, `ehrhart_hrep`, upgraded `synthesize_gf2_xor` (`cols <= 128`, `max_depth`, `num_trials`, `lean4`), `synthesize_mcm_shl(..., lean4)`, and `verify_qdq_int8(..., lean4)` across PyO3 (`blind-py`), C ABI (`blind-ffi`), and Python (`blind_tipl`) with 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity.
  - Added universal auto-detecting entry point `blind_tipl.blind_discover` (7 formats: Normaliz `.in`, integer sequence, `bbchallenge` TM, `NondetIts`, `QdqInt8`, Petri net, PID), `blind_tipl.bb_bridge.infer_inductive_tape_rules`, **22 MCP tools + 5 resources** (`blind_build_universal_l0`, `blind_ehrhart_hrep`, `blind_census_depth1`, `blind_fuse_relays` + `lean4` options), and expanded `scripts/verify_lean4_kernel.py` to **61/61 live Lean 4.36.0 kernel-verified theorems**.
  - **Version Bump:** Bumped workspace crates (`Cargo.toml`), `pyproject.toml`, `blind_tipl.__version__`, and MCP server version to **`1.8.0`**.

## [1.7.2] - 2026-12-10

Naming Cleanup & Packaging Standardization (non-wave maintenance; from `v1.8.0` onward changelog entries will use `Blind` / `blind-tipl` exclusively):

- **Project & Library Naming:** Standardized project name to **Blind** across CLI, MCP (`serverInfo.name = "blind"`), docs, CI, and comments; renamed the Python PyPI package to **`blind-tipl`** (`pyproject.toml`, wheel `dist/blind_tipl-*.whl`) and Python import module to **`blind_tipl`** (`python/blind_tipl/`, native extension `blind_tipl._core`).
- **Short Environment Variables:** Renamed `BLIND_A4_FORCE_CTYPES` → **`BLIND_FORCE_CTYPES`** and `BLIND_A4_LIB` → **`BLIND_LIB`**.
- **Lean 4 Proof Namespaces:** Renamed generated Lean 4 namespaces `BlindA4Cert` → **`BlindCert`**, `BlindA4Spec` → **`BlindSpec`**, `BlindA4Proof` → **`BlindProof`**, and `BlindA4Its` → **`BlindIts`** (`45/45` live Lean 4.36.0 kernel verified).

## [1.7.1] - 2026-12-10

Build & Verification Infrastructure Release (non-wave maintenance preparing for `v1.8.0`):

- **Independent Workspace Satellite Crates (`blind-its` & `blind-circuit`):** Extracted `NondetIts` (`crates/blind-its`) and non-destructive circuit SLP synthesizers (`crates/blind-circuit`) out of monolithic `blind-core` with 100% backwards-compatible `pub use` re-exports in `blind_core::{its, circuit}` (`~6,500` LOC decoupled; isolated crate builds finish in seconds without recompiling `blind-core`/`blind-store`).
- **Unified Integration Test Binaries (`61 -> 5` Link Targets):** Consolidated 49 `blind-core`, 8 `blind-store`, and 2 `blind-cli` integration test files into 3 single-binary suites (`tests/suite.rs`), eliminating ~56 redundant ThinLTO link invocations on Windows.
- **Fast-Iteration Build Profile (`[profile.fast-test]`):** Added `opt-level = 1`, `debug = 0`, `lto = false`, `codegen-units = 16`, `incremental = false` for rapid `sccache`-cached multi-worktree development.
- **High-Parallelism Lean 4 Kernel Script (`scripts/verify_lean4_kernel.py`):** Default `--jobs` raised to `min(12, cpu_count)` with explicit wall-clock + cumulative kernel reporting.

## [1.7.0] - 2026-12-10

Waves 45–48: 12D Ehrhart 2.0, `EdgeDd` v3 (`rel<=256`), Backward Sink-Slicing (`20M -> 0` Open L0 Survivors), Real Lean 4.36.0 `45/45` Kernel Verification, `NondetIts` (5/5 ARI/CHC Gaps Closed), Signed `INT8 QDQ` Verifier, Certified Signed Skolem LRS, Non-Destructive MCM/SHL & `GF(2)` XOR Circuit Synthesis, `seq_synth` deg `<= 8` + `BB(6)` Bridge & 18 MCP Tools.

- **Wave 45 — QW1–QW4, Backward Sink-Slicing (`20M -> 0`) & Real Lean 4.36.0 Kernel (`73609d9`, `ac0995a`, `f5f8524`):**
  - **QW1 (12D Ehrhart 2.0) & QW2 (`EdgeDd` v2 `k <= 8`):** Unlocked 12-dimensional Ehrhart 2.0 cone density evaluation (`0.58–1.97 ms`) and eliminated the `k = 5..8` `LeafMatrix` synthesis cliff (`170 ms -> 9.8 µs` `edge_dd_v2` / `4 ms` auto).
  - **Backward Sink-Slicing (`20M -> 0`):** Added sink-projected `ModularEpochReturn` / `SinkProjected` reduction closing the final 2 surviving 24-bit L0 cryptids (`PID 12,315,829` & `PID 13,015,669`), reducing open 20,000,000-PID L0 survivors from **`2 -> 0` (`100%` closure)**.
  - **QW3 (`lower_petri_net`) & QW4 (`SawtoothCycle` SMT2):** Exposed exact Petri-net / SBML lowering (`lower_petri_net`) across Rust, PyO3, FFI, and Python, and added phased `SawtoothCycle` SMT-LIB2 emission slashing Z3 solve time **`9,700 ms -> 4.55 ms`**.
  - **Real Lean 4.36.0 Verification (`scripts/verify_lean4_kernel.py`):** Fixed all Axioms 1–16, `SinkProjected`, and parametric exporters to pass live `lean 4.36.0` kernel type-checking **`45/45`** with zero `axiom` and zero `sorry`.
- **Wave 46 — `NondetIts` Relational/Modular Verifier (`a080693`, `3efa5df`):**
  - Added `crates/blind-core/src/its/` (`NondetIts` exact safety & termination solver with pure-`LIA` SMT-LIB2 and Lean 4.36.0 proof export), closing all **5/5** ARI/CHC benchmark gaps, wired across PyO3, FFI (`ctypes`), Python (`verify_its`), and MCP (`blind_verify_its`).
- **Wave 47 — `EdgeDd` v3 (`rel <= 256`), Signed `INT8 QDQ` & Certified Signed Skolem LRS (`d6a719e`, `104c9af`, `63bf2ef`):**
  - Added `EdgeDd` v3 (`Mask256`, `rel <= 256` guards with exact `k = 64..128` auto-dispatch and sacred `k <= 8` v1 hash invariance).
  - Added zero-float signed `INT8 QDQ` multi-layer neural network verifier (`d0/qdq_int8.rs`; IBP + symbolic linear relaxation + FBBT + branch-and-bound + pure `QF_LIA` SMT2 export; `verify_qdq_int8` / `blind_verify_qdq_int8`).
  - Added certified zero-float signed Skolem & positivity solver for Linear Recurrence Sequences of orders `<= 5` (`l0/skolem_signed.rs`; independent micro-verifier + optional `QF_LIA` SMT2; `decide_skolem_lrs` / `blind_decide_skolem`).
- **Wave 48 — Non-Destructive Circuit SLP Synthesizers, `seq_synth` deg `<= 8`, `BB(6)` Bridge & `v1.7.0` Release Gate (`a4a1f38`, `4c9c0fa`):**
  - Added `crates/blind-core/src/circuit/` with two independently verified, zero-float Straight-Line Program synthesizers:
    - **MCM/SHL (`synthesize_mcm_shl`):** 0-cost `SHL` + 1-cost signed `ADD`/`SUB` exact branch-and-bound + `Hcub`/CSD synthesizer (`[713, 1245, 2039]` exact optimal `6` ops, `[713, 1435, 2039]` exact optimal `5` ops, `[15]` `1`, `[77]` `3`).
    - **`GF(2)` XOR (`synthesize_gf2_xor`):** Exact branch-and-bound + incremental bitmask Boyar-Peralta/RNBP (`cols <= 64`: `SKINNY 4x4` exact `3`, `Midori 4x4` exact `6`, Challenge-15 `8x8` circulant `<= 16`, full `32x32` FIPS 197 AES MixColumns `<= 97` XORs vs `152` naive).
  - Upgraded `seq_synth` to degree `<= 8` / quasi-polynomial period `<= 6`, added `blind_a4.bb_bridge` (`bbchallenge` TM parser, exact simulator & `NondetIts` `BB(6)` holdout bridge), and wired `synthesize_mcm_shl` & `synthesize_gf2_xor` across PyO3, C ABI (`blind-ffi`), Python (`ctypes` 100% parity), and MCP (`blind_synthesize_mcm_shl`, `blind_synthesize_gf2_xor` — **18 MCP tools + 5 resources**).
  - **Version Bump:** Bumped workspace crates (`Cargo.toml`), `pyproject.toml`, `blind_a4.__version__`, and MCP server version to **`1.7.0`**.

## [1.6.0] — Waves 41–44: Axioms 13–16 (`98 -> 2` Cryptid Collapse), Hierarchical SMT-LIB2 & Comparator Lean 4, Ehrhart 2.0 & `EdgeDd` v2, Sound Canonical Synthesis, Sub-4 µs Sandpile `10^12` Stabilization & Open Cryptid Challenge Pack

- **Wave 41 — Axioms 13, 14 & 16 + 36-op `OctagonInvariant` (`f280142`, `e0a9d0b`, `bb87be3`):**
  - Added unified **Axioms 13 & 14 (`PeriodicAffineStride`)** (`l0/periodic_stride.rs`) with O(1) evaluation, zero-`axiom` Lean 4, and pure-`LIA` SMT-LIB2 export, certifying multi-phase guarded/2-delta quasi-affine pumps (`PID 20,598,152`, `27` newly closed 24–27b cryptids).
  - Added **Axiom 16 (`PassLinearInvariant`)** (`l0/pass_polyhedron.rs`, `l0/pass_polyhedron_export.rs`) with Farkas branch witnesses, zero-`axiom` Lean 4, and LIA SMT-LIB2 export (closing `PID 67,504,929` and `PID 68,090,162`, `10` newly closed 24–27b cryptids), and raised `OctagonInvariant` cap to `<= 36` ops (`52` newly closed 24–27b cryptids including `PID 10,061,672` and `PID 34,904,462`).
- **Wave 42 — Axiom 15 (`ModularEpochReturn`), Hierarchical SMT-LIB2 (`depth >= 1`) & Comparator-Split Lean 4 (`bdb5f2f`, `11fb1e2`, `9bcb685`):**
  - Added **Axiom 15 (`ModularEpochReturn`)** (`l0/modular_epoch.rs`, `l0/modular_epoch_export.rs`) with $O(\log T)$ epoch evaluation, zero-`axiom` Lean 4, and live-`z3` verified LIA SMT-LIB2 proofs — formally closing `PID 7,354,741` (`[1,6,4,1]` 9 Z3 VCs & `[5,7,11,13]` 49 Z3 VCs `unsat`) and `PID 12,160,868` (`25` Z3 VCs `unsat`).
  - Extended SMT-LIB2 export to hierarchical `depth >= 1` `CALL` regions (`PID 7,900,273`: `3/3` Z3 VCs `unsat`), added `Comparator`-style immutable `BlindA4Spec` / `BlindA4Proof` split Lean 4 bundles and parametric quantified proofs (`lean4_export/parametric.rs`), and wired full MCP/PyO3/FFI support.
- **Wave 43 — Ehrhart 2.0, `EdgeDd` v2, SCC Berkowitz & Sound Canonical Synthesis (`ac04d5e`, `e1029ed`, `67350c8`, `178a982`):**
  - Added exact Ehrhart 2.0 (`d <= 12` Cartesian/order-polytope DP, step-2 `TransientMatrix` refinement, sound cyclic cone fallback, `PID 1100 = 5/6`), public `EdgeDd` v2 API (`rel <= 64`), `inspect` `Polynomial(d)` propagation, SCC-factorized Berkowitz (`rows <= 24`), and sound algebraic pruning + transposition dominance + L0 lower bounds for canonical synthesis (`n = 6..8` proved, signed `3x3` `6.7x` faster).
- **Wave 44 — Sandpile Sub-4 µs Acceleration, Open Cryptid Challenge Pack (`98 -> 2`), `seq_synth` v3 & `v1.6.0` Release Gate:**
  - **Sandpile `GradedKerFace` Caching & Stride `1..=4` Fast Probe (`l0/grading.rs`, `l0/plan.rs`, `pool/stop_fast.rs`, `tests/wave44_sandpile_cache.rs`):** Cached `drain_mask`, `pruned_ker_ops`, `ker_d0_ops`, and `GuardFlowPlan` per `GradingLayer`, extended zero-alloc stack `probe_fast_deg12` to periodic affine strides `1..=4` (`t0 <= 4`), and added a zero-alloc fast-probe pre-check in `try_first_zero_fast` before `O(W^3)` octagon widening — slashing `10^12 + 5`-chip sandpile stabilization across all 7 graphs to **`2.2–3.6 µs`** (`first_zero_until`) and **`1.4–3.1 µs`** (`apply`): `P2` `3,436 -> 2.4 µs` (`1,432x`), `P3` `10,260 -> 2.2 µs` (`4,663x`), `P4` `22,946 -> 3.2 µs` (`7,171x`), `S3` `27,633 -> 2.2 µs` (`12,561x`), `C3_sink` `14,245 -> 2.3 µs` (`6,193x`), `K3_sink` `17,770 -> 3.6 µs` (`4,936x`), `cascade_3` `3,955 -> 2.5 µs` (`1,582x`), with 100% bit-for-bit literal oracle parity.
  - **Post-Axiom-16 Cryptid Re-Audit & Open Cryptid Challenge Pack ([`docs/research/OPEN_CRYPTID_CHALLENGE_PACK.md`](docs/research/OPEN_CRYPTID_CHALLENGE_PACK.md), [`docs/research/formalization.yaml`](docs/research/formalization.yaml), MCP `blind://cryptids/open_pack`):** Re-audited all 12 historical landmarks (**`28/28` non-halting pairs = `100%` closed**, `136/136` live `z3 4.16.0` VCs `unsat`) and all `98` surviving `v1.5.0` 24–27b cryptids (**`96/98` closed = `97.96%`** in `0.91 s`: `OctagonInvariant: 52`, `PeriodicAffineStride: 27`, `PassLinearInvariant: 10`, `ModularEpochReturn: 5`, `PositiveRegimeLock: 2`; `96/96` zero-`axiom` Lean 4, `366/366` live `z3 4.16.0` VCs `unsat`), collapsing the 20,000,000-PID survivor set **`98 -> 2`** (`0.00001%`, only sink-coupled mod-5 Lucas cousins `PID 12,315,829` & `PID 13,015,669` remain open). Published `Comparator`-style immutable Lean 4 `Spec` templates for all 6 remaining frontiers (the 2 L0 survivors + `Antihydra BB(6)`, `5n+1 Hydra`, `Mahler floor(3x/2)`, and `Post 1921 3-Tag 0100`), exposed via new 5th MCP resource `blind://cryptids/open_pack`.
  - **`seq_synth` v3 — Quasi-Polynomials, Rational Order-1 P-Recursive & Stern Diatomic `CALL` (`l0/seq_synth_quasi.rs`, `l0/seq_synth_hier.rs`, `l0/seq_synth.rs`):** Added non-negative cyclotomic-Pascal D0 block synthesis (`p in [2,3,4,6]`, `2 <= d <= 4`, closing `quasi_p2_half_triangle_frontier` with `< 1 ms` exact $r = 10^{12}$ evaluation), universal canonical `depth=1` rational P-recursive `CALL` synthesis (closing `A000108` Catalan, `A000984` Central Binomials, and `A001700` on one universal PID with exact blind generalization), and universal canonical `depth=1` Dijkstra binary `CALL` synthesis closing `A002487` Stern diatomic (0/1-indexed & scaled).
  - **Version Bump:** Bumped workspace crates (`Cargo.toml`), `pyproject.toml`, and `blind_a4.__version__` to **`1.6.0`**.

## [1.5.0] — Waves 37–40: Exact Perf & `i128` Parity, Axioms 10–12 & SMT-LIB2 (`z3`), `seq_synth` v2 + Hierarchical Lean 4 + Compact ROBDD/SIMD, AI-Native `MCP v2`, 20M-PID 24–27b Expedition & Observatory v2.1

- **Wave 37 — P0 Exactness & Core Speedups (`41b612f`, `20a27c8`):**
  - **OPT-01 / OPT-04 / OPT-12 (`56592b0`, `a353b1d`):** Eliminated `f64` JSON rounding in `OctagonInvariant` certificates via exact `i128` serialization across PyO3 and `ctypes` (verified at $2^{96}..2^{130}$), extended `RecurrentGuardLock` to `<= 16` prefix steps with countdown `support_mask`-repeat soundness (`PID 389,701,053,447,688`, `PID 10,428,840,568`), and cached Pascal polynomial synthesis in `seq_synth` (`2.74–3.12 µs` on quadratics).
  - **OPT-02 / OPT-03 (`9e6d330`):** Added exact zero-float O(1) `BitBudget` pre-check (`crates/blind-core/src/d0/budget_bound.rs`, slashing Fibonacci `PID 299,189` at $T=2^{21}$ **`94,171.10 -> 31.20 µs` (`3,018x`)**, `0.85–1.6 µs` warm) and zero-alloc `u128`/`Nat` literal stepping + mod-$2^{64}$ `fit_newton_strided` pre-filtering (`literal.rs`, `l0/dynamic.rs`, cutting `PID 3,342,217` **`351.70 -> 29.30 µs` (`12.00x`)** and `PID 6,686,005` **`403.00 -> 51.60 µs` (`7.81x`)**).
- **Wave 38 — Mathematical Leap II (Axioms 10–12) & Pure-`LIA` SMT-LIB2 Exporter (`74fa05d`, `a0fe5c7`, `32b8c4d`):**
  - **Axioms 10–12 + Zero-`axiom` Lean 4 (`7b75cec`, `295bcd8`):** Added **Axiom 10 (`PeriodicOrbit`)** (`l0/periodic_orbit.rs`; `PID 7,354,737` `[5,7,11,13]` proven in `9.7–18.0 µs`, `>200x` speedup), **Axiom 11 (`PositiveRegimeLock`)** (`l0/positive_regime.rs`; period-1/2 self-invariant polyhedral cones + $O(\log t)$ `NatMatrix` powering closing tri-spectral exponentials `PID 3,342,217`, `3,343,513`, `6,686,005` and 24–25b cryptids `9,451,340`, `17,723,714`, `18,011,084`), and **Axiom 12 (`PassModularInvariant`)** (`l0/cvass_never.rs`), each with standalone zero-`axiom`/zero-`sorry`/zero-Mathlib Lean 4 proofs (`skolem_lrs`: `23/28 -> 26/28`, `0` partial).
  - **Independent SMT-LIB2 (`LIA`) Exporter (`1fd84e8`, `32b8c4d`):** Added `crates/blind-core/src/smt2_export.rs` covering all flat proof axioms including Axioms 10–12, exposed via `blind prove --smt2`, C ABI `blind-ffi`, PyO3 `blind-py`, and `blind_a4.prove_never(..., smt2=True)` with `['unsat','unsat','unsat']` verification in live `z3 4.16.0` and 100% PyO3/`ctypes` parity.
- **Wave 39 — `seq_synth` v2, Hierarchical `depth >= 1` Lean 4 & Compact ROBDD/Scalar/SIMD (`71c61e8`, `bdb25d1`):**
  - **`seq_synth` v2 & Hierarchical `prove_never` (`db721da`, `6512750`):** Added `AffineCompanionDag` (`A000225` Mersenne -> `PID 47,134,913,625`), `SignedOrder2MatrixDag` (`A001906` EvenFibonacci -> `PID 156,917,488,709`), and `PRecursiveCallLoop` (`depth=1` `CALL` loop `PID 5,354,477,617,757,154,288` solving `A000142` Factorials in `10.5 µs` with exact blind tail generalization; **`27/30` OEIS solved**, `27/27` blind generalization). Extended `prove_never` and layout-valid zero-`axiom` Lean 4 export to `depth >= 1` (`hierarchy/hier_prove.rs`, `lean4_export/hier.rs`), certifying canonical hardware `MOD` `PID 7,900,273` (`[2,1,3,7]`, `sv=2`).
  - **OPT-10 / OPT-09 / OPT-11 (`6b57da9`, `5d5ce9b`):** Added guarded-op peeling & liveness-recycling ROBDD leaf synthesis (`d0/leaf_synth_opt.rs`, exact 128-bit `LeafMatrixHash` verified; `leaf_ring_5`: **`186 ops / 50 aux (46.5x) -> 4 ops / 0 aux (1.0x)`**, `leaf_tri_guard_4`: **`45 ops / 12 aux (15.0x) -> 3 ops / 0 aux (1.0x)`**), clean `1x1` Euclidean scalar chains (`d0/synth_dag.rs`, PyO3 & `blind-ffi` parity; `[[65535]]`: **`51 -> 25` ops / 2 aux**, `[[12509]]`: **`39 -> 21` ops / 2 aux**, `A003313` ratio `1.215`), and multithreaded AVX2 `hunt_frontier_batch` (`l0/simd_census.rs`, PyO3/`ctypes` bit-identical; 2M 24b PIDs **`1,201 -> 105.5 ms` (`11.4x`)**).
- **Wave 40 — AI-Native `MCP v2`, 20M-PID 24–27b Expedition, Observatory v2.1 & `v1.5.0` Release Gate:**
  - **AI-Native `MCP v2` Server (`crates/blind-cli/src/{mcp,mcp_resources,mcp_research}.rs`):** Added MCP `2024-11-05` `resources/list` + `resources/read` (`blind://guide/ai_researcher`, `blind://grammar/xd`, `blind://catalog/atoms_top15`, `blind://catalog/open_cryptids`) and 4 new research tools (`blind_compile_xd`, `blind_conjecture_check`, `blind_hunt_frontier`, `blind_export_formal`) alongside all 9 existing tools (**13 tools total**).
  - **20M-PID Deep Frontier Expedition (`24–27` Bits) & Post-Axiom-12 Cryptid Audit ([`docs/research/TIPL_EXPEDITION_V150.md`](docs/research/TIPL_EXPEDITION_V150.md), `scripts/tipl_expedition_26b.py`, `docs/research/tipl_expedition_v150_data.json`):**
    - Audited all 12 landmark 22–25b cryptids (`32` canonical pairs): **`24/28` non-halting pairs (`6/7 = 85.71%`)** formally proven (`10/12` PIDs 100% closed, including `6/6` former 24–25b targets `9448010`, `9451340`, `17723714`, `18011084`, `18108303`, `18127724`; `PositiveRegimeLock: 12`, `OctagonInvariant: 9`, `PeriodicOrbit: 2`, `FarkasDual: 1`), with **`24/24`** zero-`axiom`/zero-`sorry` Lean 4 proofs and **`72/72`** SMT-LIB2 VCs `unsat` in live `z3 4.16.0`.
    - Swept **20,000,000 PIDs** (`4 × 5M` windows across 24–27 bits) in **`1,500.48 ms`** engine time (`922.15 ms` SIMD, **`13.33M PIDs/s`** AVX2), isolating `154,129` frontier PIDs, `1,109` `ParametricClosedL0`, `777` `GeneralL0`, and **`98` unproven cryptids** (`0.00049%`; `83 never` + `15 up_to`; `98/98` unique `quotient_hash`; **`0`** exponential survivors). Established **`BB_TIPL(24,25,26,27) = 235` steps** on `[1,6,4,1,...]` anchored by minimal 24b mod-10 Pisano epoch-doubler **`PID 11,811,272`** (with syntactic twin `PID 12,160,868` executing the zero-free period-12 Lucas mod-10 orbit), and dissected the top 5 quotient-distinct surviving cryptids (`10061672`, `20598152`, `34904462`, `67504929`, `68090162`).
  - **Observatory v2.1 & `v1.5.0` Release Bump:** Added `POST /api/export` `format="smt2"` (`blind_pid_{pid}.smt2`), `Export SMT-LIB2 (z3)` button in Tab 1, 24b cryptid Phase Portrait presets (`PID 9451340`, `PID 10061672`) in Tab 2, distinct Axiom 10–12 colors (`PeriodicOrbit`, `PositiveRegimeLock`, `PassModularInvariant`), and bumped Rust workspace (`Cargo.toml`), `pyproject.toml`, and `blind_a4.__version__` to `1.5.0`.

## [1.4.0] — Waves 33–36: Parametric Axiom Leap, Zero-Axiom Lean 4 Proof Compiler, Frontier Science v2, `BLNDSUCC` `SuccinctStore` + TIPL Chemistry & Modular Observatory v2

- **Wave 32 / `v1.3.1` Research & Observatory Baseline (`04a5f8c`):**
  - Published the initial empirical TIPL Frontier Study ([`docs/research/TIPL_FRONTIER_STUDY.md`](docs/research/TIPL_FRONTIER_STUDY.md), `scripts/tipl_frontier_study.py`): catalogued **487** irreducible single-component atoms (`408` L0, `121` D0, `42` overlap) across `1..50,000`, mapped the `1..10M` L0 independence frontier (`56,966` frontier PIDs; `368` ST / `360` MT `GeneralL0` headed by Euclidean-divisibility specimen `PID 1,223,239`), verified Levin's Coding Theorem on `L0 1..10,000` ($r = 0.997391$, $R^2 = 0.99479$), and established the `0`-undecided `L0 1..3,000` halting measure $\Omega_{\text{TIPL}}^{\text{L0}}$.
  - Added compositional `ActiveScientist` (`python/blind_a4/active_lab.py`) and the original loopback TIPL Observatory (`python/blind_a4/observatory.py`).
- **Wave 33 — Deterministic `ConeEval` Parity & Parametric Axiom Leap (`3e875e6`, `b490729`):**
  - Made `ConeEval` certification 100% history-independent (`crates/blind-core/src/l0/cone_eval.rs`, `tests/determinism_parity.rs`), eliminating the Wave 32 8-PID thread-parity discrepancy so `simd_census_l0(1, 10_000_000)` produces **100% bit-identical `ST == MT`** class counts and all `56,966` frontier PIDs (`ConeClosedL0 = 2,003` on both 1 and 4 threads; `645.00 ms` at `15.50M PIDs/s` AVX2).
  - Added **Axiom 8 (`EuclideanDivisibility`)** (`l0/euclidean_never.rs`), **Axiom 9 (`GeometricSaturation`)** (`l0/geometric_accel.rs`), and shared parametric helpers (`l0/parametric_util.rs`, `tests/axiom_leap.rs`), closing **275** `ParametricClosedL0` programs (completely absorbing `PID 1,223,239`, 2-delta `PID 2,548,519`, and sole 3-delta `PID 8,847,079`) and slashing residual `GeneralL0` in `1..10M` by **-76.39%** (`360 -> 85`, or `-76.90%` vs `368` ST).
- **Wave 34 — Zero-`axiom`/Zero-`sorry` Lean 4 Proof Compiler & Experimental Frontier Science v2 (`c4b8bfe`, `e579dc9`):**
  - Implemented a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib scalar-field Lean 4 core proof compiler (`crates/blind-core/src/lean4_export.rs`, `tests/lean4_axiom_free.rs`) compiling all 7 non-termination axioms (`NoReachableConsumer`, `FarkasDual`, `ModularInvariant`, `RecurrentGuardLock`, `OctagonInvariant`, `EuclideanDivisibility`, `GeometricSaturation`) directly into kernel-checkable `theorem never_zero`.
  - Published Experimental Frontier Science v2 ([`docs/research/TIPL_FRONTIER_V2.md`](docs/research/TIPL_FRONTIER_V2.md), `scripts/tipl_frontier_v2.py`, `docs/research/tipl_frontier_v2_data.json`):
    - Exhaustive taxonomy of all **85** residual `GeneralL0` PIDs (`66` graded, `19` ungraded), isolating the tri-spectral ungraded algebraic exponential family (`PID 3,342,217` $\varphi^t$, `PID 3,343,513` $2^t$, `PID 6,686,005` $(1+\sqrt{2})^t$ matching theory to 10 decimal places), the exact torus oscillator `PID 7,354,737` ($P = (a+b+c+d)/\gcd(a+c,b+d)$, verified `625/625`), and the **2** non-periodic Pisano epoch-doublers (`PID 7,354,741` & `PID 7,401,397`, reaching `17,187` halting steps on `[18,2,2,2]` and exposing the unproven Lucas-mod-5 witness `[1,6,4,1]`).
    - `Canonical 1..20M` census (`9.17 s` at `2.18M PIDs/s`, `77` `GeneralHierarchical` = `0.0004%`) and exact closed-form hardware `MOD` theorem for minimal hierarchical specimen **`PID 7,900,273`** (verified `9,360/9,360` on a 4D grid and `512/512` on a 2D slice with `0` counterexamples).
    - Exact zero-float `Fraction` $\Omega_{\text{TIPL}}(x_0)$ 2D phase surface atlas (`L0 1..2,000`, `184,000` queries, `0` undecided, exact positive scale invariance at `0.999986` and sharp cliffs `0.999986 -> 0.750920 -> 0.550463` plus hyperplane ridge $x_0 - x_1 = x_2$) and the 1–23 bit TIPL Busy Beaver ladder $BB_{\text{TIPL}}(b)$ (`PID 518,858`, `1,223,239`, `7,354,741`, `7,900,273`).
- **Wave 35 — `BLNDSUCC` `SuccinctStore` Ecosystem & TIPL Molecular Chemistry (`f5dace5`, `6bcfcae`):**
  - Added canonical 128-bit FNV-1a behavioral fingerprinting (`crates/blind-store/src/behavioral_index.rs`) and full-stack zero-copy mmap `BLNDSUCC` v1 snapshots (`<0.3 ms` cold open; `~0.08 ms` median for 10k PIDs, O(1) lookup) across Rust, C ABI (`blind-ffi/src/succinct_ffi.rs`), PyO3 (`blind-py/src/succinct_py.rs`), Python (`SuccinctStore`, `build_succinct_store`, `behavioral_hash` with PyO3/ctypes parity), CLI (`blind store build-succinct`, `blind store lookup-succinct`), and stdio MCP (`lookup_succinct_store`, expanding MCP to 9 tools).
  - Added zero-float TIPL Molecular Chemistry algebra (`python/blind_a4/chemistry.py`, `tests/test_chemistry.py`) with **5** sound AST combinators (`compose_sequential`, `compose_parallel`, `compose_guarded`, `compose_feedback`, `compose_call_loop`), **7** verified nonlinear synthesis targets (`min`, `abs_diff`, `max`, `divmod`, `mod`, `gcd`, `pow2_scale`), `BidirectionalSynthesizer`, and bit-for-bit Rust/Python 128-bit behavioral hash parity.
- **Wave 36 — Modular TIPL Observatory v2 & `v1.4.0` Release Gate:**
  - Replaced the `observatory.html` monolith with modular loopback-only components (`python/blind_a4/observatory.py`, `python/blind_a4/observatory_api.py`, and `python/blind_a4/static/{observatory.html,observatory.css,observatory_core.js,observatory_v2.js}`) featuring zero `innerHTML`, zero external CDNs, and strict path-traversal containment.
  - Added Observatory v2 endpoints (`/api/phase_portrait`, `/api/molecule/compose`, `/api/challenge/step`, `/api/export` for `.xd` / zero-axiom Lean 4 / JSON, plus v2 frontier data on `GET /api/frontier` and full v1 route compatibility).
  - Bumped Rust workspace crates (`Cargo.toml`), `pyproject.toml`, and `blind_a4.__version__` to `1.4.0`.

## [1.3.0] — Waves 28–31: Tropical Octagons, DAG Synthesis, Behavioral Bisimulation, Formal Proof Certificates + Lean 4, `Program-from-Sequence`, Exact Ehrhart Densities, `SuccinctQuotientStore` & SIMD `AVX2` Census

- **Wave 28 — Core Math, Block 3b DAG Synthesis & Behavioral Bisimulation (`ba619c1`):**
  - Added exact zero-float `i128` octagon/DBM domain (`l0/tropical_octagon.rs`) with Miné integer strong closure, exact $\min(x_a, x_b)$ delta splitting, inductive `OctagonNeverCert` verification (wired into `pool/stop_fast.rs`), and inductive dominant-delta detection.
  - Added Block 3b Pippenger shared-subset DAG matrix synthesis & local rewrite saturation (`d0/synth_dag.rs`) with strict `NatMatrix::from_d0_ops == target` self-verification.
  - Added exact fraction-free Hankel/Krylov behavioral bisimulation hashing (`d0/bisim.rs`) invariant under hidden auxiliary registers and wired `QuotientMode::Behavioral` into `SequenceAtlas` (`blind-store/src/seq_search.rs`).
- **Wave 29 — Independent Proof Verifier, Lean 4 Export & `Program-from-Sequence` (`d8bf4d6`):**
  - Added unified `ProofCertificate`, standalone micro-verifier (`verify_proof_certificate`), self-contained Lean 4 theorem exporter (`proof_cert.rs`), and `blind prove` CLI (`prove_cmd.rs`).
  - Added exact algebraic multi-step sequence synthesis (`l0/seq_synth.rs`, `blind search-seq --synthesize`) compiling minimal C-finite companion matrices, periodic cycles, and Pascal/unipotent polynomial systems directly to verified Blind D0 PIDs.
- **Wave 30 — Exact Parametric Ehrhart Densities & Block 3a `SuccinctQuotientStore` (`e1c7a99`):**
  - Added exact zero-float rational simplicial halfspace clipping ($d \le 5$), exact Ehrhart lattice-point polynomial interpolation ($d \le 4$), and `compute_cone_densities` (`l0/ehrhart.rs`).
  - Added immutable zero-copy `BLNDSUCC` v1 snapshot format (`blind-store/src/succinct_store.rs`) combining `EliasFanoVec`, 2-level CHD `CompactMphf`, `ReadOnlyMmap`, and FNV-1a integrity verification (`SCHEMA_VERSION = 5` untouched).
- **Wave 31 — `q`-Tail-Factored + `AVX2` SIMD L0 Census & Full `v1.3.0` Interface Parity:**
  - Added `q`-tail-factored (18-in-6) + 4-lane `AVX2` SIMD L0 census & frontier sweeper (`l0/simd_census.rs`, `blind census --l0 --simd`, `blind sweep-succinct`) with 100.0000% exact parity against `classify_region_engine`.
  - Exposed `prove_never`, `synthesize_sequence`, `cone_densities`, and `simd_census_l0` across C ABI (`blind-ffi`), PyO3 (`blind-py`), Python (`ctypes` + PyO3 parity), and stdio MCP (`blind_prove_never`, `blind_synthesize_sequence`).
  - Documented in [`docs/adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md`](docs/adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md).

## [1.2.1] — Exact Matrix Semigroup Growth, Hybrid-WCC Path Peeling, `CVASS` Never Prover, `EFMDD`, Rational Spectrum & Order-5 C-Finite Positivity

- **L6 — Exact Zero-Float Matrix Semigroup Growth (`d0/semigroup_growth.rs`)**: Implemented the exact `O(m W^3)` Mandel–Simon / Weber–Seidl (EDA/IDA) / Jungers–Protasov–Blondel trichotomy (`Zero` / `Bounded` / `Polynomial(d)` / `Exponential`), wired into `PersistentGuardFlow` (`d0/mortality.rs`, enabling self-verified `PolyJumpSummary` leaps for polynomial-growth `GuardFlowD0` phases violating `sum <= 1`) and `Pool::inspect` (`inspect.rs`).
- **L7a — Bottom-Up Hybrid-WCC Path-Expression Peeling (`hierarchy/path_expr.rs`)**: Peels disjoint private `k`-state-idempotent WCCs bottom-up across `depth = 1..4` `CallNode` chains (collapsing empty-body `CALL(t|g|c)[]` to exact `(t|g|c)`), wired into `hierarchy/mod.rs` and `census.rs`.
- **L3 — Exact `CVASS` (Farkas Dual) + `Mod-m` + Recurrent Guard-Lock `Never` Prover (`l0/cvass_never.rs`)**: Exact integer two-phase Bland rational simplex + independent arbitrary-precision verifier (`verify_farkas_cert`) + `Mod-m` + `LoAT`-style guard-lock certificates, wired into `pool/stop_fast.rs` (zero heuristic `Never`).
- **L5 — `LeafMatrix v2` Edge-Factored Matrix Decision Diagram (`d0/edge_dd.rs`)**: `EVBDD`/`MEDDLY`/`LIMDD`-inspired canonical `EdgeDd` compiling `k = 11..=64` independent additive guards into `<= k + 1` nodes and `1` terminal while keeping `LeafMatrix` v1 & `LeafMatrixHash` 100% bit-identical for `rel <= 8`; wired as `quotient_hash` fallback in `inspect.rs`.
- **L1 — Division-Free Berkowitz & Periodic Rational Spectrum (`l0/rational_spectrum.rs`)**: Exact `chi_M(lambda) in Z[lambda]`, cyclotomic torsion `Phi_d(lambda)` (`d in {2..24}`), and unipotent lift `M^p` wired into `d0/power.rs`.
- **L4 — Exact Zero-Float Order `d <= 5` C-Finite Positivity & First-Zero (`l0/cfinite_positivity.rs`)**: Exact primitive Sturm chains in dyadic intervals `[a / 2^s, b / 2^s]`, Vieta/Rouché subdominant modulus bounds, and explicit dominance thresholds `N_0` extending `l0/algebraic_ring.rs` to order `1..=5`.
- Documented in [`docs/adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md`](docs/adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md).

## [1.2.0] — Waves 21–26: Engine Composition, Structural `inspect`, Universal `Never`, Fast Census/WAL, Quotient Sequence Search & Stdio MCP

- **Wave 21 — Derived-IR Unified `Pool` Caching, WCC Call Splitting, `L2+` Barrier Lifting & L0 SCC Condensation DAG:**
  - Split canonical vs. derived `IrHash` persistence (`canonical_irs` + RAM-only `ephemeral_matrices`/`ephemeral_supports`) so lowered/residual IRs reuse warm `Pool` caches without dirtying SQLite v5 (`SCHEMA_VERSION = 5`), eliminated scratch `Pool::new` paths in `macro_lower.rs`/`partial_auto.rs`, added inner-`Call` WCC splitting (`hierarchy/call_split.rs`) and symbolic `k`-state-idempotent lowering ($k \in \{1, 2, 3\}$), and lifted `L1`-only barriers across `clocks.rs`/`feedback_split.rs`/`siblings.rs`/`lift.rs`/`summary.rs` (`tanda4_alt_2p96` `50.7 -> 1.66 us`, `PID 4293974908` `3,163 -> 0.77 us`).
  - Added block-triangular Tarjan SCC powering (`d0/scc.rs`), directed L0 SCC condensation DAG evaluation (`l0/scc_dag.rs`), multi-layer `GradingPlan` peeling (`l0/grading.rs`), O(1) constant-debit super-cycle reservoir leaps (`l0/res_fast.rs`), fixed-point read-only guard pruning (`l0/returns.rs`), and period `1..=2` `GeoExpr` (`l0/dynamic.rs`).
- **Wave 22 — Symbolic Piecewise-Affine Cone Unrolling & Structural PID Radiograph (`Pool::inspect`):**
  - Added exact zero-float `i128` piecewise-affine cone unrolling (`l0/cone_unroll.rs`, read-only guard cofactoring, `write_only` sink linear projection, $k$-step idempotence + 1-Euclidean modulo/period-2 reflection) closing residual `1..1M` L0 and 32-bit `GeneralL0` frontier cases (`PID 656899`).
  - Added simulation-free `Pool::inspect` / `Pool::inspect_ir` -> `ProgramCertificate` (`crates/blind-core/src/inspect.rs`, `~66.5 us` avg) exposed via `blind inspect`, C ABI `blind_pool_inspect_json`, and Python `Pool.inspect()` / `AnalyzedProgram.inspect()` with 100% PyO3 and `BLIND_A4_FORCE_CTYPES=1` parity.
- **Wave 23 — Universal Date-Only `first_zero_until` & Proven `StopResult::Never` Composition:**
  - Added backward `stop_var` cone slicing + CRT (`d0/support.rs`) and date-only zero-materialization `first_zero_until` (`pool/stop_fast.rs`), resolving `PureD0`/`GuardFlowD0`/`LinearPass` at $T = 2^{96}$ without computing $M^T v$, wired L0 stop solvers into `Pool::first_zero_until`, propagated strictly proven `StopResult::Never` across `pair_phases`/`resources`/`lift`/`feedback_clock`/`feedback_split`, and fixed the `clocks.rs` `UpTo(rem)` cascade.
- **Wave 24 — Instant `.xd` Scripts, Turbo Incremental WAL v5, Zero-Heap L0 Fast Census & RAM/Codec/D0 Polish:**
  - Deferred `Path.resolve()` + `@lru_cache(maxsize=128)` for import-free `.xd` scripts (`python/blind_a4/compiler/script.py`) and lock-free `AtomicBool` `PyPool._ptr` (`8.4–13.2 us` whole scripts); added `SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE` on `SyncMode::Normal` (`< 4 MiB` WAL) + WAL-read-safe `open_readonly_fast` (`2.12–2.69 ms` incremental flushes, preserving `SyncMode::Full` & `SCHEMA_VERSION = 5`).
  - Added zero-heap stack-bitmask `l0/fast_census.rs` (`2.54M PIDs/s` 1t / `16.47M PIDs/s` 16t, `0` diff across 315k PIDs), inline `u64` `PortSignature` bitmasks, 16-slot `EvictHeap` touch coalescing, `NatMatrix` compaction (`-17%` to `-23%` `Pool` RAM), `blind-codec` `u128` hardware loop, generalized Jordan $(rI + N)^T$ `UnipotentPlan`, and low-degree minimal polynomials ($d \in 2..=4$).
- **Wave 25 — Deterministic Quotient Sequence Search & Algorithmic Probability Atlas:**
  - Added `crates/blind-store/src/seq_search.rs` (`SequenceAtlas`, `QuotientCluster`, exact zero-float `DyadicWeight` $\sum 2^{-\text{bit\_len}(p)}$, `query_orbit` + `query_io` with ranked divergence predictions), `blind search-seq` CLI (`crates/blind-cli/src/search_cmd.rs`), and Python `SequenceAtlas` / `search_sequence` (`python/blind_a4/search.py`) with exact `Fraction` weights and 100% PyO3/ctypes parity.
- **Wave 26 — Exact Quadratic Algebraic Ring, `PositiveFirClock` Ladder & Zero-Dep Stdio MCP Server (`blind mcp`):**
  - Added exact zero-float $\mathbb{Z}[z]/(z^2 - pz + q)$ powering & threshold-crossing solver (`l0/algebraic_ring.rs`) + precompiled companion power ladder in `PositiveFirClock` (`l0/positive_fir.rs`).
  - Added zero-extra-dep newline-delimited JSON-RPC 2.0 stdio MCP server `blind mcp` (`crates/blind-cli/src/mcp.rs`) serving 6 bounded/paginated tools (`blind_evaluate`, `blind_first_zero`, `blind_inspect`, `blind_search_sequence`, `blind_census`, `blind_synth_matrix`) backed by a persistent warm `Pool` + WAL v5 `DiskStore`.
  - Documented Waves 21–26 architecture and invariants in [`docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md`](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md).

## [1.1.0] — Waves 17–20: `L0PlanCache`, L0/D0/Hierarchy Frontier Engines, Symbolic ADD & Turbo WAL/Mmap Store

- **Wave 17 — FFI `first_zero_until` Direct Wiring, Exact `poly_roots` & Sparse `UnipotentPlan`:**
  - Added exact zero-float arbitrary-precision degree `0..=4` polynomial root-finding (`crates/blind-core/src/l0/poly_roots.rs`) and zero-panic `euclid_qzero` (`l0/returns_loops.rs`).
  - Wired `AnalyzedProgram::first_zero_until` directly to `CorePool::first_zero_until` across PyO3 `_core` (with mutex poison recovery) and `BLIND_A4_FORCE_CTYPES=1` (`stop_dag_1633_T2p96`: `224.20 -> 1.50 us`, **149x**).
  - Extracted sparse active-row `UnipotentPlan` (`crates/blind-core/src/d0/unipotent.rs`) and upgraded `blind-bigint` (`nat.rs`) + `blind-py` (`lib.rs`) with in-place `Nat` arithmetic, zero-alloc `u64` `div_rem`, and zero-copy `Nat <-> PyInt` `BigUint` conversion (`unipotent_12var_T2p96/512`: `11.10 / 15.90 us`, both beating `Blind-A3`).
- **Wave 18 — `L0PlanCache` & Exact L0 Coverage Engines (`GradedKerFaceL0`, `OuterD0QuotientL0`, `PeriodicBlock`):**
  - Added reusable `Arc<L0Plan>` caching under `Pool` LRU eviction (`crates/blind-core/src/l0/plan.rs`, `pool/l0_cache.rs`) with cascaded stripped-guard soundness (`stripped_guards`), zero-alloc stack `probe_fast_deg12`, and lazy `Wave18Plan` dispatch — cutting `.xd` `$divmod` to `1.90 us` (**58.6x** vs A3), `$binomial_inv2` to `2.10 us`, and `$stern_brocot_steps` to `2.90 us` (**122.6x** vs A3).
  - Added exact rational simplex cone grading & `kerFace` peeling (`l0/grading.rs`) and `(delta_core, outer_d0)` quotient + multi-phase periodic block selection (`l0/periodic_block.rs`), slashing 1M L0 `GeneralL0` by **-96.11%** (`180 -> 7` on `1..1M`), **-77.72%** (`3,783 -> 843` on 32-bit tail), and **-60.67%** (`18,860 -> 7,417` on 64-bit tail).
- **Wave 19 — Symbolic ADD `LeafMatrix` Algebra, D0 Mortality & `PersistentGuardFlow`:**
  - Added symbolic ordered ROBDD/MTBDD `LeafMatrix` compiler (`crates/blind-core/src/d0/leaf_algebra.rs`, scaling to `rel <= 64`, `MAX_BDD_NODES = 2048`) with row-liveness dead-cascade collapse, 100% bit-identical `LeafMatrixHash` for `rel <= 8`, and closed algebra ops (`compose_step`, `essential_vars`, `restrict_zero_vars`, `normalize_dead_ports`).
  - Added exact zero-float `MonomialRigidity` + Support-NFA mortality / greatest inductive `MustPos` invariant (`d0/mortality.rs`, wired into `d0/guard_flow.rs`) and `PersistentGuardFlow` sub-stochastic jump caching (wired into `l0/phase.rs` & `pool/l0_cache.rs`), cutting `dormant_delta_crt_1M_steps` **`918.30 -> 95.00 us` (9.67x)** and `dormant_delta_d0_wake_T5183` **`267.80 -> 56.40 us` (4.75x)**.
- **Wave 20 — Deep `GeneralHierarchical` Coverage, `feedback_split` Speedup & Turbo WAL v5 + Stratified `mmap` Index:**
  - Added multi-op bounded L1→L0 macro lowering with dead-sink pre-pruning (`hierarchy/macro_lower.rs`), partial autonomous call extraction, finite-prefix sibling/controller decoupling, and Simon idempotent (`e^2 = e`) summarization (`hierarchy/partial_auto.rs`), plus `apply_power_linear_fast` (`l0/resources.rs`) and terminal-state reuse (`hierarchy/feedback_split.rs`) — achieving **100.00% structural coverage** (`GeneralHierarchical: 73,368 -> 0`, `GeneralL0: 26 -> 0`) on `1..1M` canonical census, `-99.64%` on 32-bit tail, `-98.36%` on 64-bit tail, and **27/27 wins vs `Blind-A3`** (`6.04x` geomean; `fb_guard_cut_returns_partial` `12.30 us`, `fb_large_interior_cut_replenish` `15.60 us`).
  - Added `SCHEMA_VERSION = 5`-compatible `crates/blind-store/src/fast_io.rs` (skip-DDL open, read-only zero-write-lock load, incremental `PayloadTracker` eliminating full-table scans on `Pool.save()`, one-shot cold WAL v5 writer) and zero-dep `crates/blind-store/src/mmap_index.rs` (`BLNDMMAP` v1 + FNV-1a checksum + delta overlay + Windows-safe `Drop`/compaction) — cutting `50_pids_cold_cook_and_save` **`22.1 ms -> 1.79 ms` (12.37x)**.
  - Documented Waves 17–20 architecture and invariants in [`docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md`](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md).

## [1.0.0] — Wave 16: 100k Scale Audit, `blind ui` & Multi-OS Release Packaging

- **100k+ SQLite v5 WAL Scale & Crash Audit:** Added `crates/blind-store/tests/scale_100k.rs` (`scale_10k_wal_v5_fast_smoke` and `#[ignore]` `scale_100k_pids_sqlite_v5_wal_audit`) and `100,000`-PID `--preload-first` support in `benchmarks/console_session.py`, verifying `load_selected` latency, `0` cold-restart misses across v5 caches, `prune_lru` + `checkpoint_truncate` bounds, `SyncMode::Full` rollback + `PRAGMA quick_check = ok`, and `0` written bytes on hot repeats.
- **Zero-Bloat Loopback Workbench (`blind ui`):** Added `crates/blind-cli/src/ui.rs` + embedded `ui.html` (pure `std::net::TcpListener` on `127.0.0.1`, zero external HTTP crates or CDNs) providing matrix synthesis (`POST /api/synth-matrix`), signed synthesis (`POST /api/synth-signed`), `LeafMatrix` ROBDD synthesis (`POST /api/synth-leaf`), and optional `--db` reverse PID lookup (`POST /api/reverse-lookup`), verified by `tests/test_cli_ui.py`.
- **Release Packaging & CI Gates:**
  - Bumped workspace and Python package version to `1.0.0` (`MIT OR Apache-2.0`).
  - Extended [`.github/workflows/ci.yml`](.github/workflows/ci.yml) with `ruff check python tests benchmarks`, `cargo check -p blind-core --target wasm32-unknown-unknown`, PyO3 `_core` release build (`maturin develop --release`), and full Python test parity with and without `BLIND_A4_FORCE_CTYPES=1`.
  - Added [`.github/workflows/release.yml`](.github/workflows/release.yml) building `maturin` `abi3-py310` wheels (`manylinux_2_28_x86_64`, `manylinux_2_28_aarch64`, `win_amd64`, `macosx_universal2`), standalone `blind` CLI binaries, clean-venv wheel smoke runs (`benchmarks/run.py --mode smoke`), and `SHA256SUMS`.
  - Documented Waves 13–16 architecture in [`docs/adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md`](docs/adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md).

## [0.9.0] — Wave 15: L0 32-bit/64-bit Frontier Push

- **Rank-4 Non-Coexistence & `Rate`/`Ladder` Bounds:** Added `crates/blind-ir/src/coexistence.rs` (`cook_coexistence`, `recognize_coexistence`, `prune_coexistence_prefix`, `<= 32` passes), wired into `blind-ir` and `crates/blind-core/src/census.rs`; extended `crates/blind-core/src/l0/bounds.rs` with `BoundKind::Rate`, `BoundKind::Ladder`, and finite core-quotient cycle evaluation (`compute_core_quotient_slice`, `try_eval_core_quotient_first_zero`).
- **Generalized Pair-Phase Compression:** Added `crates/blind-core/src/l0/pair_phases.rs` (wired via `l0/pair.rs`) for gap-signed pair compression with resource debit operators and phase-cycle doubling.
- **`ResourceLoopMixed` Phase-Block & Rate Shortcuts:** Added `crates/blind-core/src/l0/res_fast.rs` (wired via `l0/resources.rs` and `l0/phase.rs`) projecting non-reservoir `u_vars` onto `GuardFlowPlan` phase blocks with `(M_cyc, debit_cyc)` doubling and `CycleRate` mean-rate shortcuts.

## [0.8.0] — Wave 14: Hierarchy L2+/L3+ & Quotient-Indexed Subtree Reuse

- **Alpha-Quotient Subtree & `HierEntry` Reuse:** Added `crates/blind-core/src/hierarchy/quotient.rs` (`alpha_normalize`, `quotient_key`, `QuotientSummary`, `PureD0TreeEntry`, `CachedLowerPlan`, `CachedProjCycle`) wired into `hierarchy/summary.rs` and `pool/evict.rs`.
- **L2+/L3+ Symbolic Composition & Multi-Phase `STOP`:** Added `crates/blind-core/src/hierarchy/l2_compose.rs` (wired into `hierarchy/feedback.rs` and `hierarchy/inductive.rs`) supporting degree `1..=4` `NewtonPoly` replay across nested calls (`sym_eval_call_poly`) and `period = 2..=8` `STOP` evaluation (`try_proj_cycle_multi_phase`).
- **Interacting Non-Identical Siblings:** Added `crates/blind-core/src/hierarchy/siblings.rs` (wired into `hierarchy/{clocks,mod}.rs`) for `2..=8` coupled sibling `CallNode`s sharing coordinates under a flat controller.

## [0.7.0] — Wave 13: PyO3 `_core` Bridge, SQLite WAL v5 & Persistent `blind repl`

- **PyO3 `abi3-py310` Native Extension (`crates/blind-py`):** Added `blind_a4._core` via `maturin` with GIL-free evaluation (`py.allow_threads`), `num-bigint` conversion, `WeakKeyDictionary` compatibility, and 2D `uint64` `memoryview`/NumPy batching, retaining `blind_a4._bridge` (`ctypes`) fallback and adding `tests/test_py_bridge_parity.py`.
- **SQLite `SCHEMA_VERSION = 5` & `Pool` Persistence:** Added `crates/blind-core/src/pool/persist.rs`, `crates/blind-store/src/power_hier.rs`, and `crates/blind-store/tests/wal_v5_roundtrip.rs`, persisting `MatrixPowerCache` (`d0_entries` slots `1..=4`) and `HierEntry` (`hier_entries` slots `100..=103`) with transitive-closure `DiskStore::load_selected`.
- **`DiskWindow` & Lazy Batch `blind repl`:** Added `crates/blind-store/src/window.rs` (`64`-PID WAL window + `>= 4 MiB` auto-truncate with `+16` backoff), `crates/blind-cli/src/repl.rs` (`--batch`, `--preload-first`, `--sync normal|full`), `blind_pool_attach_disk_ex` in `crates/blind-ffi/src/fast.rs`, and `benchmarks/console_session.py`.

## [0.6.0] — Waves 11–12: L0 Bounds, Finite Returns, Synthesis & WAL Audit

- Added integer-CSP flow/core bounds + `P`-saturation (`l0/bounds.rs`), `PositiveFirClock` + `FunctionalCrossing` (`l0/positive_fir.rs`), and finite-returns `Comparable`/`Monomial`/`Euclid` loops (`l0/{returns,returns_loops}.rs`).
- Reordered hierarchy dispatch in `hierarchy/inductive.rs`, added $O(1)$ `SignedInt::div_floor` clock jumps in `hierarchy/clocks.rs`, and separated `BoundedMacroL0` in `census.rs`.
- Upgraded D0/ROBDD synthesis (`d0/{synthesis,synth_search,leaf_matrix,leaf_synth}.rs`) with DP fanout-vs-doubling, register coalescing, signed-delta synthesis (`--signed`), canonical branch-and-bound (`--canonical`), and `guardDirectly`/`routeProgram` hoisting.
- Added `Pool.load_selected_disk`, `SyncMode::Full` crash/rollback audit (`wal_crash_audit.rs`), and expanded `Blind-A3` parity (`ADR 0009`).

## [0.5.0] — Waves 8–10: D0 Power Cache, WAL v4, Binary BigInt FFI & Projected Hierarchy

- Added `UnipotentPlan`, `CayleyHamiltonPlan` ($n \le 16$), `PreparedMatrix`, `TransientPeelPlan`, `MatrixPowerCache` (`d0/power.rs`), and $O(\log N)$ `EvictHeap` (`pool/evict.rs`).
- Upgraded `blind-store` to `SCHEMA_VERSION = 4` (`d0_entries` incremental slots `5, 6, 80` and BFS `DiskStore::load_selected`).
- Added single-pass binary BigInt & batch `u64` C ABI (`blind-ffi/src/fast.rs`), projected hierarchy feedback/lowering/date-only `STOP` slicing, and hardened `.xd` compiler anti-DoS bounds (`ADR 0008`).

## [0.4.0] — Wave 7: `LeafMatrix` ROBDDs, Matrix Synthesis & Direct `.xd` Interpreter

- Added direct PID-backed `.xd` RPN evaluation (`python/blind_a4/compiler/{expressions,script,programs}.py`).
- Added $O(\log M)$ `synthesize_matrix`, `shortest_matrix_word`, canonical ROBDD `LeafMatrix` (`d0/leaf_matrix.rs`), `GuardKey::Leaf` sharing, SQLite v3 `reverse_pids`, and multi-stage CRT `RelayStack` (`ADR 0007`).

## [0.3.0] — Wave 6: Synchronized Pair Contraction, CRT Dormancy & WAL v2

- Added intra-pass `prune_dead_at_cut`, reservoir closure, iterative `try_eval_synchronized_pair` (`l0/pair.rs`), `ComponentOrbitPlan` CRT dormancy (`d0/crt.rs`), L1 `(M, B)` semigroup lifting (`hierarchy/lift.rs`), and SQLite v2 `pid_index` (`ADR 0006`).

## [0.2.0] — Wave 5: Collaborative Phase Engines, Sparse D0 & Incremental Store

- Added collaborative `l0/phase.rs` handoff, finite-DAG closure (`blind-ir/src/decompose.rs`), Tarjan SCC + sparse `CsrMatrix` powering (`d0/scc.rs`), unified `NewtonPoly` + `GeoExpr` induction (`l0/dynamic.rs`), autonomous child calls, `blind census`, and `save_pool_delta` / `prune_lru` (`ADR 0005`).

## [0.1.0] — Phases 0–4: Foundations, Core Engines & Tiered Mnemotechnics

- Established `blind-bigint` (`SmallNat` + `BitBudget`), immutable `pid-tree-v1` `blind-codec`, content-addressed `blind-ir`, L0/D0/hierarchical engines (`blind-core`), SQLite WAL `blind-store`, panic-safe `blind-ffi` C ABI, `blind-cli`, `.xd` compiler frontend, differential `oracle.py`, and 5 North Star benchmark suites (`ADRs 0001–0004`).
