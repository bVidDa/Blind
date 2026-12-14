# Blind Roadmap

Each milestone is gated on 100% differential oracle verification, zero-float exactness, PyO3 == `ctypes` parity, live Lean 4.36.0 / Z3 kernel checks, and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) measurements.

---

## Completed Foundations (`v0.1.0` – `v1.3.0`)

### Phase 0 — Foundations & Sacred Contracts (`v0.1.0`)
- Normative specs (`FORMAT.md`, `SEMANTICS.md`, `XD_LANGUAGE.md`, `ARCHITECTURE.md`, `BENCHMARKS.md`), `blind-bigint` (`SmallNat` SVO + `BitBudget`), `blind-codec` (`pid-tree-v1`), and pure-Python differential oracle (`python/blind_tipl/oracle.py`).

### Phase 1 — Canonical IR & Core L0-D0 Engine (`v0.1.0`)
- `blind-ir` (`RegionIr`, 128-bit `IrHash`, Union-Find partitioning) and `blind-core` D0 (`NatMatrix`, 4 power engines, lazy `SupportGraph`, lazy `GuardFlow`).

### Phase 2 — L0 Deltas, Resources & Dynamic Induction (`v0.1.0`)
- Topology classifier (`PureD0`, `Nonrenewable`, `FiniteSupply`, `ResourceLoop`, `GeneralL0`), `(M, B)` debit-operator semigroup, and `DynamicInductor` ($d = 1..4$).

### Phase 3 — Compositional Multi-Level Hierarchy (`v0.1.0`)
- Regional `ChildSummary` keyed by child `IrHash`, multi-level `InductiveLoop`, and explicit-stack fallback with Brent cycle detection.

### Phase 4 — Tiered Mnemotechnics & Interfaces (`v0.1.0`)
- RAM-bounded `Pool`, SQLite WAL `blind-store`, `blind-ffi` C ABI, `blind-cli`, `.xd` compiler, and 5 North Star benchmark suites.

### Phase 5 — Collaborative Phase Engines, Sparse D0 & Incremental Mnemotechnics (`v0.2.0`)
- Bidirectional `l0/phase.rs` handoff, exact finite-DAG closure (`GeneralL0` in `1..100k` down to `0.58%`), Tarjan SCC + `CsrMatrix` powering, `GeoExpr` induction, hierarchical scaling v2, and `save_pool_delta` / `prune_lru`.

### Phase 6 — Synchronized Pair Contraction, CRT Dormancy, L1 Lifting & WAL v2 (`v0.3.0`)
- `prune_dead_at_cut`, reservoir closure, iterative pair contraction (**100.00% coverage across `1..100k`**), `ComponentOrbitPlan` CRT dormancy, L1 `(M, B)` lifting, and WAL v2 `pid_index`.

### Phase 7 — Canonical `LeafMatrix` ROBDDs, Matrix Synthesis & Direct `.xd` RPN (`v0.4.0`)
- PID-backed `.xd` RPN interpreter, $O(\log M)$ matrix synthesis, canonical ROBDD `LeafMatrix`, WAL v3 `reverse_pids`, `post_pass1` pruning, and `RelayStack`.

### Phase 8 — D0 Power Cache, SQLite WAL v4, Binary BigInt FFI & Projected Hierarchy (`v0.5.0`)
- `UnipotentPlan` ($T = 2^{512}$), `CayleyHamiltonPlan` ($n \le 16$), `MatrixPowerCache`, $O(\log N)$ `EvictHeap`, WAL v4 `d0_entries` + BFS `load_selected`, binary BigInt FFI, date-only `STOP` slicing, and `.xd` anti-DoS hardening.

### Phase 9 — L0 Bounds & Finite Returns, Matrix/ROBDD Synthesis & Selective WAL Audit (`v0.6.0`)
- See [ADR 0009](docs/adr/0009-l0-bounds-returns-and-matrix-synthesis.md): integer CSP bounds (`TotalFlow`/`CoreBounded`), `P`-saturation, `PositiveFirClock`, finite-returns loops, `BoundedMacroL0`, signed/canonical branch-and-bound synthesis, and `SyncMode::Full` crash audit.

### Waves 13–16 — Road to `v1.0.0`
- See [ADR 0010](docs/adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md): PyO3 `blind-py` (`abi3-py310`), SQLite `SCHEMA_VERSION = 5`, `DiskWindow`, L2+ alpha-quotient & `NewtonPoly` composition, rank-4 coexistence, `res_fast`, 100k-PID WAL audit, and loopback `blind ui`.

### Waves 17–20 — Road to `v1.1.0`
- See [ADR 0011](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md): Direct `first_zero_until`, `L0PlanCache`, rational simplex grading, symbolic ADD `LeafMatrix`, `PersistentGuardFlow`, deep `GeneralHierarchical` (**100% canonical `1..1M` coverage**), and turbo WAL v5 + stratified mmap index.

### Waves 21–26 — Road to `v1.2.0`
- See [ADR 0012](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md): Derived-IR caching, `cone_unroll`, simulation-free `Pool::inspect`, date-only `first_zero_until` + proven `StopResult::Never`, `SequenceAtlas` dyadic Solomonoff search, quadratic algebraic ring, and stdio `blind mcp`.

### `v1.2.1` — Semigroup Growth, Hybrid-WCC Peeling, `CVASS`, `EdgeDd`, Rational Spectrum & Order-5 C-Finite
- See [ADR 0013](docs/adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md): `O(m W^3)` matrix semigroup growth trichotomy, hybrid-WCC path peeling, `CVASS` Farkas/`Mod-m`/`RecurrentGuardLock` prover, `EdgeDd` (`k <= 64`), Berkowitz cyclotomic lift, and order `<= 5` C-finite positivity.

### Waves 28–31 (`v1.3.0`) — Tropical Octagons, Bisimulation, Lean 4 Certs, `seq_synth`, Ehrhart, `BLNDSUCC` & SIMD
- See [ADR 0014](docs/adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md): `i128` octagon DBMs, Pippenger DAG synthesis, Hankel bisimulation, independent proof micro-verifier + Lean 4 export, `seq_synth`, simplicial Ehrhart densities, `BLNDSUCC` mmap store, and `AVX2` SIMD census.

---

## Frontier Proofs, Satellites & Exact Atlas Era (`v1.4.0` – `v2.4.1`, Waves 32–76)

- **`v1.4.0` (Waves 32–36) — Parametric Axiom Leap & Zero-Axiom Lean 4:** Deterministic `ST == MT` `ConeEval`, Axioms 8–9 (`EuclideanDivisibility`, `GeometricSaturation`, `-76.4%` `1..10M` `GeneralL0`), zero-`axiom`/zero-Mathlib Lean 4 compiler, Frontier Studies v1/v2, `BLNDSUCC` ecosystem, TIPL Molecular Chemistry, and modular Observatory v2.
- **`v1.5.0` (Waves 37–40) — Axioms 10–12, SMT-LIB2, MCP v2 & 20M-PID Expedition:** O(1) `BitBudget` pre-check (`3,018x`), Axioms 10–12 (`PeriodicOrbit`, `PositiveRegimeLock`, `PassModularInvariant`), pure-`LIA` SMT-LIB2 (`z3`) exporter, `seq_synth` v2 + hierarchical `depth >= 1` Lean 4, AI-native MCP v2 (13 tools + 4 resources), 20M-PID 24–27b expedition (`98` survivors), and Observatory v2.1.
- **`v1.6.0` (Waves 41–44) — Axioms 13–16 (`98 -> 2`), Sandpiles & Challenge Pack:** Axioms 13–16 (`PeriodicAffineStride`, `ModularEpochReturn`, `PassLinearInvariant`, 36-op `OctagonInvariant`), hierarchical SMT2 + Comparator Lean 4, 12D Ehrhart 2.0 + `EdgeDd` v2, sub-4 µs $10^{12}$-chip sandpile stabilization, `seq_synth` v3 (Catalan/Stern), and Open Cryptid Challenge Pack (5th MCP resource).
- **`v1.7.0`–`v1.7.2` (Waves 45–48) — `20M -> 0` Closure, Live Lean 4.36.0 & Satellites:** Backward Sink-Slicing closing the final 2 24-bit L0 survivors (`20M -> 0`), live `lean 4.36.0` kernel suite (`45/45`), `NondetIts`, `EdgeDd` v3 (`rel <= 256`), signed `INT8 QDQ`, signed Skolem LRS, MCM/SHL & `GF(2)` XOR SLPs, extracted `blind-its`/`blind-circuit` crates, unified test suites, and `blind-tipl` naming standardization.
- **`v1.8.0`–`v1.8.2` (Waves 49–52) — Guardless `L0` Universality, `blind-ehrhart` & Compact Snapshots:** 53-state guardless `L0` Minsky compiler (`BlindUniversal` Lean 4), `HierarchicalItsSummary`, `blind-circuit` v2 (`cols <= 128`), `crates/blind-ehrhart` Barvinok H-rep engine, `BlindQdq` Lean 4, Hankel `F_p` `seq_synth` deg `<= 10`, universal `blind_discover`, 20-challenge regression suite, compact SQLite v5 snapshots ([ADR 0015](docs/adr/0015-compact-sqlite-snapshots.md)), and `61/61` live Lean 4.
- **`v1.9.0`–`v1.9.2` (Waves 53–56 + RC1/RC2) — Prime Sieve, `MultiLocIts`, Mazurkiewicz Hoisting & Studio v3:** 3-Level Prime PID Sieve, `MultiLocIts` + `HierarchicalMultiLocIts`, cross-level Mazurkiewicz hoisting (`111x`), deterministic parallel `blind-circuit`/`blind-ehrhart`, Blind Studio v3, pool/residual/batch/compact-port optimizations ([ADRs 0016–0019](docs/adr/0019-compact-ports-orbit-batches-and-periods.md)), and `76/76` live Lean 4.
- **`v2.0.0` (Waves 57–60) — La Gran Tabla, `PrimeAtlas`, `blind-circuit` v3 & `bbchallenge`:** `crates/blind-table` 2D Grand Table (`10^300+` Gödel/Morton), `PrimeAtlas` (`BLNDPRAT` v1) + compositional inverse synthesis, `blind-circuit` v3 (`92`-XOR AES MixColumns + external `GF(2)` Lean 4 certifier), `decide_bb_tm` (`PeriodicCycler`/`TranslatedCycler`/`CTL` + `BlindBB` Lean 4), Blind Studio v4, 30 MCP tools, and `92/92` live Lean 4.
- **`v2.1.0`–`v2.1.1` (Waves 61–64) — `blind-cone`, Forest of the Past ($P^{-1}$) & Depth-3 MITM:** `crates/blind-cone` + Axiom 17 (`ConeRouterLock`), Forest of the Past ($P^{-1}$) + Axiom 18 (`BackwardBasinSaturation`), La Gran Tabla v2 (`Past` mode), `PrimeAtlas` v2 + depth-3 MITM & batch inverse synthesis ([ADR 0020](docs/adr/0020-prime-atlas-batches.md)), Blind Studio v4.1, 32 MCP tools, and `102/102` live Lean 4.
- **`v2.2.0`–`v2.2.1` (Waves 65–68) — Hierarchical Past, Wildcard MITM & `14.8M PIDs/s` Prime Frontier:** Depth-1 `CALL` past inversion + `InDegreeKind::Unknown` soundness ([ADR 0021](docs/adr/0021-past-bounds.md)), `41x–52x` zero-churn GoE, partial `None`-wildcard MITM, accurate `Pool` RAM accounting + `shrink_to_fit()`, zero-alloc `PathCone`, zero-copy `as_bytes=True` Grand Table, `14.8M PIDs/s` parallel `hunt_prime_frontier` (4M-PID `28–31b` expedition), Blind Studio v4.2, 34 MCP tools, and `110/110` live Lean 4.
- **`v2.3.0` (Waves 69–72) — Symbolic `L1 -> L0`, $10^{18}+$ Age & Global `PhaseAtlas`:** Exact symbolic `reduce_l1_to_l0` + `CALL`-lift `inverse_search_hier`, $10^{18}+$ exact backward age accelerator (`TableMode::Age`), depth `2..4` `CALL` past inversion + Hierarchical Axiom 18, global zero-float `PhaseAtlas` with parametric Lean 4 / `QF_LIA` proofs, `DiskStore v5` slots `110..114` (`SCHEMA_VERSION = 5`), Blind Studio v4.3, and 39 MCP tools.
- **`v2.4.0`–`v2.4.1` (Waves 73–76 + Audit) — `785`-Bit `UniversalCTS L0`, Macro-Zoom, TIPL Compiler, `blind-wasm` & Studio v5:** Macro-Scale Grand Table Pyramid (`1x -> 10^6x`), `Blind Query`, `trace_genealogy`, **`785`-bit guardless `UniversalCTS L0`** record + zero-axiom Lean 4 soundness proof + 9M-PID 32-bit expedition, readable `compile_tipl_source`, zero-dependency `blind-wasm` + offline WASM Explorer, Blind Studio v5 (6 tabs), 44 MCP tools, `162/162` live Lean 4.36.0 corpus, and `v2.4.1` exact age/precision/Cook-precondition hardening.

---

## Completed Milestone — `v2.5.0` Architectural Consolidation

An in-place 4-phase structural consolidation cycle prioritizing soundness, maintainability, zero-duplication dispatch/codegen, warm-path convergence, and clean Core vs. Satellite boundaries with zero behavioral regressions:

- **Phase 0 — Hygiene & Gate Baseline (Completed):** Workspace-wide `cargo fmt` + `cargo clippy --workspace --all-targets -- -D warnings` + `0` files `> 1,000 LOC` + full pure-crate `wasm32-unknown-unknown` verification.
- **Phase 1 — Unified `blind-dispatch` & Domain Persistence (Completed):** Extracted single `wasm32`-clean `blind-dispatch` JSON facade eliminating 4× plumbing across `blind-wasm`, `blind-ffi`, and `blind-cli`; renamed versioned store persistence to domain modules (`persist_atlas.rs`, `persist_atlas_phase.rs`); replaced wave-stamped Python shims with domain modules; expanded `scripts/fast_check.ps1` and `.github/workflows/ci.yml` to cover all 16 crates, all pure `wasm32` targets, and the `162/162` Lean 4.36.0 corpus.
- **Phase 2a — Satellite Decoupling & UI Preservation (Completed):** Extracted standalone `crates/blind-bb` from `blind-its`, decoupled `blind-circuit` from `blind-core`, gated optional satellite routes behind `blind-dispatch --features extended`, and preserved all 3 offline UIs (Blind Studio v5, Observatory v2.1, Offline WASM Explorer).
- **Phase 3 — Core Prover, Common Codegen & L0 Pipeline Convergence (Completed — `v2.5.0` Released):**
  - Removed subsumed `ProofAxiom::ModularInvariant`, fixed P0/P1 prover & `Pool::prove_never` cached `Halts` bugs, and routed MCP formal export & conjecture checking through `Pool::prove_never`.
  - Consolidated `-1,666 LOC` across Lean 4 and SMT-LIB2 codegen into `lean4_export/common*.rs` and `smt2_export/common.rs`, maintaining `162/162` live zero-`axiom` Lean 4.36.0 theorems.
  - Deduplicated L0 cone/plan/resource helpers (`-420` production LOC), eliminated double `try_eval_cone_unroll`, converged warm `Pool::evaluate` (`eval_delta_plan`) and `pool/stop_fast.rs` (O(1) cached `PhaseAtlas` `Never` + huge-horizon provers), exposed `export_lean4_call_infinite_ray`, and consolidated Lean 4 verification scripts into `scripts/lean4_corpus/`.

---

## Completed Milestone — `v2.6.0` Four-Wave Research & Engine Leap

- **Wave 1 — `544`-Bit Guarded Native BCT Universal `L0` & Formal `k >= 2` Bound (Completed):** Shared zero-shadow `divmod2` BCT interpreter in `544` bits (`36` ops, `19` vars, `26` guards), standalone zero-`axiom` Lean 4.36.0 simulation soundness + 1-op idempotence (`k >= 2`) bound, and unified `build_universal_bct_l0` / `eval_universal_bct_l0` across PyO3, `ctypes`, and WASM (`universal_bct`).
- **Wave 2 — Past Age Mutual-Exclusion & `k = 2` Euclidean `PhaseAtlas` (Completed):** Prefix `min(a,b) == 0` propagation closing `1..=5,000` Past Age `Unknown`s `118 -> 3` (`97.5%`, 0 FP) and polyhedral `EuclideanReflect` drain closing `41/41` (`100%`) polyhedrally separable `k = 2` `L0` primes (`532/557 = 95.5%` closed across `1..=100,000`).
- **Wave 3 — General `L2` Algebraic Loop Composition (Completed):** General `RegionIr` recognizers for `IteratedDiv`, `IteratedMul`, and `ValP` (`1–5 µs` on `5 * 2^2000` and `10^1000 / 16^400`) cached in `Pool` with zero hardcoded PID templates.
- **Wave 4 — `reduce_l1_to_l0` v2 & Native `L1` `PhaseAtlas` (Completed):** `IdempotentGuardRelay` (`extra_vars == 1` + Lean 4.36.0 proof) lifting `L1 -> L0` reduction to `90.39%` (`81.62%` exact 1-pass) and native `build_l1_phase_atlas` closing `98.07%` of stratified `L1` atlases seamlessly via `build_phase_atlas` / `phase_atlas_classify` (`limits="l1"` / `"canonical"`).

---

## Future Research Horizons — `v3.0.0`

- **L0 Universality Gap Compression:** Push the constructive guardless `L0` (`785`-bit) and guarded `L0` (`544`-bit) universality upper bounds even lower via tighter tag/counter encodings, backed by machine-checked Lean 4 proofs.
- **4-Op Open Phase-Space Anatomy:** Exhaustively classify residual `Open` regions in the minimal 4-op `L0` phase space (including the 25 non-polyhedral divisibility/parity `k = 2` primes), closing mixed-fate `PhaseAtlas` holdouts with modular-lattice invariants and exact rational density partitions.
- **Formal 2-Op Decidability Lower Bound:** Extend the completed zero-`axiom` Lean 4 1-op idempotence (`k >= 2`) bound to a formal Lean 4 proof establishing exact decidability for all 2-op flat `L0` programs.
- **Backward Busy Beaver Synthesis:** Combine backward pre-image calculus (`PastCone`, `trace_genealogy`), `CALL`-lift inverse synthesis, and prime frontier sieving to systematically synthesize maximal-age primordial states and high-step $BB_{\text{TIPL}}(b)$ champions.
- **Optional Hardware Acceleration (`crates/blind-gpu`):** Isolated `wgpu` compute backend for $2^{32}+$ exhaustive prime-sieve and frontier sweeps.
