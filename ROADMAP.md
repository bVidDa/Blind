# Blind Roadmap

Each phase is gated on 100% differential oracle verification and `docs/BENCHMARKS.md` measurements.

## Phase 0 — Foundations & Sacred Contracts (Completed in v0.1.0)
- Normative specs: `FORMAT.md`, `SEMANTICS.md`, `XD_LANGUAGE.md`, `ARCHITECTURE.md`, `BENCHMARKS.md`.
- `blind-bigint`: `SmallNat` (`u64` inline SVO + `Box<BigUint>` overflow) & preventive `BitBudget`.
- `blind-codec`: immutable `pid-tree-v1` (`decode`, `encode`, `translate`) with 100% parity.
- Minimal pure-Python differential oracle (`python/blind_tipl/oracle.py`).

## Phase 1 — Canonical IR & Core L0-D0 Engine (Completed in v0.1.0)
- `blind-ir`: `RegionIr` decoupled from `(PID, Limits)` via structural `IrHash`, port signatures, and Union-Find component partitioning with write-only accumulators.
- `blind-core` D0: `NatMatrix`, 4 clean power engines (zero/id peeling, functional graph cycles, Cayley-Hamilton minimal polynomial for small cores, binary exp), lazy `SupportGraph` with canonical cycle rotation, lazy `GuardFlow` DAG.

## Phase 2 — L0 Deltas, Resources & Dynamic Induction (Completed in v0.1.0)
- Topology classifier: `PureD0`, `Nonrenewable`, `FiniteSupply`, `ResourceLoop` (`DeltaClosed` Type A vs `AutonomousD0` Type B), `GeneralL0`.
- `(M, B)` debit-operator semigroup for finite-supply resource loops + potential saturation for `STOP`.
- `DynamicInductor`: finite-difference polynomial induction ($d = 1..4$) with exact symbolic verification and exact root/cutoff bisection on original instruction cuts.

## Phase 3 — Compositional Multi-Level Hierarchy (Completed in v0.1.0)
- `ChildSummary`: regional port signatures + closed-form affine/polynomial summaries keyed by child `IrHash`.
- Multi-level `InductiveLoop`: accelerates `CALL` bodies and parent loops in $O(1)$ per phase without enumerating syntactic templates.
- Exact explicit-stack fallback with idle-call skipping and Brent cycle detection.

## Phase 4 — Tiered Mnemotechnics (RAM LRU + SQLite WAL) & Interfaces (Completed in v0.1.0)
- `Pool` memory accounting (`tracked_bytes`) with configurable `max_ram_bytes` LRU eviction.
- `blind-store`: versioned relational SQLite WAL store for IR, matrices, support orbits, and regional summaries.
- `blind-ffi` (C ABI `cdylib`), `blind-cli` (single REPL + batch/eval), `blind_tipl.compiler` (`.xd`), and 5 North Star benchmark suites.

## Phase 5 — Collaborative Phase Engines, Sparse D0 & Incremental Mnemotechnics (Completed in v0.2.0)
- **Collaborative L0 Phase Handoff (`l0/phase.rs` & `GuardFlowPlan`)**: monotone positivity dead-op pruning, bitwise `u64` same-face run-length batching in `GuardFlowPlan`, dormant-delta D0 dormancy jumping (`evaluate_until_predicate`), and bidirectional handoff with `Nonrenewable`/`FiniteSupply`/`ResourceLoop` (`O(1)` stationary + doubling `(M, B)`) and unified `GeneralL0` dynamic induction.
- **Exact Finite-DAG Closure (`blind-ir/src/decompose.rs`)**: acyclic delta targets with at least one finite source propagate bounded lifetime inflows, reducing `GeneralL0` in `1..100,000` to `0.58%` (579 PIDs).
- **Tarjan SCC & Sparse CSR Matrix Powering (`d0/scc.rs`)**: unreachable coordinate pruning, Tarjan SCC nilpotency short-circuit, weakly-connected subblock splitting, and sparse `CsrMatrix` binary powering for `n >= 8`, density `< 25%`.
- **Unified Dynamic Induction (`l0/dynamic.rs`)**: period-1 (`deg 1..4`), period-2/3 (`deg 1..3`), and exact affine-geometric `GeoExpr` (`r_coeff * r^k + k_coeff * k + const_coeff`) leaps.
- **Hierarchical Scaling v2 (`hierarchy/`)**: autonomous disjoint `CALL` payment accumulation (`try_eval_autonomous_calls`), unipotent order-2/order-3 symbolic child composition (`apply_unipotent_poly_timer`), guarded flat D0 child acceleration, period-2 induction, and Brent core probing + `write_only` linear scaling.
- **Orthogonal Census & Incremental Mnemotechnics**: `blind census` CLI + `ba.census` API, `Pool.decomp_cache`, `DiskStore::save_pool_delta`, `prune_lru` + `checkpoint_truncate`, and `Pool.prune_disk`.

## Phase 6 — Synchronized Pair Contraction, CRT Dormancy, L1 Lifting & Persistent WAL v2 (Completed in v0.3.0)
- **Dead-at-Cut Pruning, Reservoir Closure & Iterative Synchronized Pair Contraction (`blind-ir`, `l0/pair.rs`)**: `prune_dead_at_cut` eliminates statically unreachable intra-pass ops, monotone reservoir fixed-point closure classifies finite-cut cyclic reservoirs, and `try_eval_synchronized_pair` contracts $u - v$ invariant delta pairs iteratively to D0 — achieving **100.00% static/pair L0 coverage (`0 GeneralL0`) across `1..100,000`**.
- **Component-Factored Orbit & CRT Dormancy (`d0/crt.rs`, `d0/guard_flow.rs`)**: `ComponentOrbitPlan` solves multi-component non-coprime CRT alignments in $O(1)$ (`earliest_any_event_u128`), wired into `GuardFlowPlan::try_crt_face_step` alongside active-op face matrix deduplication (`active_matrices`).
- **Hierarchical Sub-Classification, Read-Only Guard Stripping & L1 `(M, B)` Lifting (`hierarchy/lift.rs`, `mod.rs`, `inductive.rs`)**: `HierarchyClass` sub-classification, static elimination/stripping of read-only guarded calls, $O(\log T)$ `(M, debit_rows)` semigroup lifting for L1 `ConstantTimerLinear` loops, and adaptive stall backoff (`1..256`) for Brent core probing.
- **Persistent SQLite v2 `pid_index` & Attached Sessions (`blind-store`, `blind-ffi`, `blind_tipl`)**: `SCHEMA_VERSION = 2` adds `pid_index` for zero-decode cold reloads (`ir_hits > 0, ir_misses == 0`) with orphan cleanup in `prune_lru`, plus `Pool.attach_disk` / `Pool.flush_disk` FFI session caching.
- **10,000+ Differential Fuzz & Stress Audit**: expanded Python + Rust differential, `BitBudget`, RAM/WAL LRU, and `.xd` large-scale (`10^9..10^12`) verification with 0 mismatches.

## Phase 7 — Canonical `LeafMatrix` ROBDDs, Matrix Synthesis, Direct `.xd` Interpretation & Multi-Stage CRT Relays (Completed in v0.4.0)
- **Direct PID-Backed `.xd` RPN Interpreter (`python/blind_tipl/compiler/`)**: `expressions.py` (`evaluate_parsed_expression`, `evaluate_expression`), `script.py` (`run_script`), and `programs.py` (`WeakKeyDictionary` `_ANALYZED_CACHE`) execute `.xd` calls directly against cached per-program PIDs without destructive tree inlining, while preserving `compile_expression`.
- **Exact D0 Matrix Synthesis & Canonical `LeafMatrix` ROBDD (`d0/synthesis.rs`, `d0/leaf_matrix.rs`)**: $O(\log M)$ binary-doubling `synthesize_matrix`, 0-aux exact BFS `shortest_matrix_word` ($1 \le n \le 4$), canonical ROBDD `LeafMatrix` closed language (`lm(width=N) { ... }`), and zero-constant-1 inverse synthesis (`synthesize_leaf_matrix`).
- **ROBDD `Pool` Sharing, SQLite v3 `reverse_pids` & Synthesis Surfaces (`pool.rs`, `blind-store`, `blind-ffi/src/synth.rs`, `blind-cli`, `blind_tipl`)**: `GuardKey::Leaf(LeafMatrixHash)` sharing across guarded D0 PIDs, `SCHEMA_VERSION = 3` `reverse_pids` (`MatrixHash` / `LeafMatrixHash -> min PID`), CLI `synth-matrix` / `leaf-matrix`, FFI `blind_*_matrix_json` / `blind_pool_lookup_reverse_pid`, and Python `synthesize_matrix` / `leaf_matrix` / `synthesize_leaf_matrix` / `Pool.lookup_*_pid`.
- **L0 Cross-Pass Pruning, Frontier Linear Resolve, Guarded Hierarchy Dispatch & Multi-Stage CRT `RelayStack`**: cross-pass `post_pass1_mz_inv` / `prune_post_pass1` (`PostPass1PrefixL0`), `resolve_unguarded_linear_pass` (resolving PID `196501` and `32b`/`64b` frontier cases), `strip_readonly_guards` / `is_parametric_guard_covered`, dead-call pruning & depth-2+ `PureD0Tree` folding, `step_flat_delta_call_symbolic` (`526`/`528`/`570`), hierarchical `RelayStack` multi-stage CRT pulse relay compression, and multi-threaded `1M+` census with `--quotient` compression metrics.

## Phase 8 — D0 Power Cache, SQLite WAL v4, Binary BigInt FFI, Projected Hierarchy & Compiler Hardening (Completed in v0.5.0)
- **D0 Algebraic Powering & $O(\log N)$ Pool LRU (`d0/power.rs`, `pool/{mod.rs, evict.rs}`)**: `UnipotentPlan` exact binomial powering $(I+N)^T v$ (`T = 2^96+31337`, `2^512+7`), generalized `CayleyHamiltonPlan` up to $n \le 16$, `PreparedMatrix` active-coordinate reduction, `TransientPeelPlan` prefix/suffix peeling, `MatrixPowerCache` ($M^{2^k}$ ladders + materialized products), and `EvictHeap` $O(\log N)$ LRU eviction.
- **SQLite WAL v4 Incremental `d0_entries` & BFS `load_selected` (`blind-store`)**: `SCHEMA_VERSION = 4` adds `d0_entries` (`SLOT_SUPPORT_ORBIT`, `SLOT_FIRST_ZERO`, `SLOT_LEAF_OR_GUARD`) for append-only incremental orbit/stop persistence, v3→v4 matrix codec migration, and transitive-closure `DiskStore::load_selected`.
- **Single-Pass Binary BigInt FFI (`blind-ffi/src/fast.rs`, `python/blind_tipl/`)**: `blind_pool_evaluate_bin`, `blind_free_bytes`, and `blind_pool_evaluate_batch_u64` (`evaluate_batch` / `apply_batch`), cached per-width `u64` scratch buffers, and adaptive `_prefer_bin_steps` BigInt routing.
- **Projected Hierarchy, Feedback Coupling & Date-Only `STOP` (`hierarchy/`)**: coupled feedback projection across child calls, bounded-call macro lowering to flat L0, `activation_bound` arrival/recharge `Never` certification, backward `date_slice` isolation for `stop_variable` queries, and cached payment/clock calendars.
- **`.xd` Compiler Anti-DoS Hardening & `optimize=True/False` Parity (`python/blind_tipl/compiler/`)**: chunked bounded import reads (`read_source`), `_SOURCE_CHARS_PER_STATEMENT`, `remaining_chars`, `remaining_statements`, `read_program` instruction budgets, `_preflight_lowering` AST size checks, and explicit `optimize=False` execution parity.

---

## Phase 9 — L0 Bounds & Finite Returns, Matrix/ROBDD Synthesis & Selective WAL Audit (Completed in v0.6.0)
See [`docs/adr/0009-l0-bounds-returns-and-matrix-synthesis.md`](docs/adr/0009-l0-bounds-returns-and-matrix-synthesis.md).
- **L0 Bounds, `P`-Saturation, `PositiveFIR` & Finite Returns (`l0/{bounds,positive_fir,returns,returns_loops}.rs`)**: compact integer CSP flow/core bounds (`TotalFlow`/`CoreBounded`) + topological `P`-saturation for sound `StopResult::Never` promotion, `PositiveFirClock` + geometric/nilpotent/`FunctionalCrossing` shortcuts lifting the `width <= 16` reservoir doubling wall, and finite-returns loops (`Comparable`, single-lag `Monomial`, `Euclid`).
- **Hierarchy & Census Improvements (`hierarchy/{inductive,clocks}.rs`, `census.rs`)**: reordered lowering/feedback checks after degree-2 symbolic induction (`quadratic_induction_T1e6` `24.60 -> 10.20 us`), $O(1)$ `SignedInt::div_floor` linear jump + orbit stride in `clocks.rs` (`clk_recharge_T2p96` `146.10 -> 18.20 us`), and `BoundedMacroL0` census separation (`66,418` PIDs = `16.03%` of Hierarchical in 1M).
- **`matrix.html`-Grade D0 & ROBDD Synthesis (`d0/{synthesis,synth_search,leaf_matrix,leaf_synth}.rs`, `blind-ffi/src/synth.rs`, `blind-cli`)**: DP fanout-vs-doubling, register coalescing, signed-delta synthesis (`synthesize_signed_matrix`), canonical branch-and-bound PID search with Fibonacci bounds + radix-$B$ `guardMaskBank` verification, `guardDirectly` / `routeProgram` hoisting, and CLI `--signed` / `--canonical`.
- **Selective Disk Hydration, `SyncMode::Full` Audit & A3 Parity (`blind-ffi/src/fast.rs`, `blind-store/tests/wal_crash_audit.rs`, `benchmarks/compare_a3.py`)**: `Pool.load_selected_disk`, `full_sync=True` (`SyncMode::Full`) WAL crash/rollback & 0-miss/0-waste byte-accounting verification, and 22/22 `Blind-A3` differential parity.

---

## Waves 13–16 — Road to `v1.0.0` (Completed)

See [`docs/ROADMAP_WAVES_13_16.md`](docs/ROADMAP_WAVES_13_16.md), [`docs/adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md`](docs/adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md), and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md):
- **Wave 13 (`v0.7.0`, Completed) — Native Speed Bridge & Full WAL v5 Persistence:** PyO3 `crates/blind-py` (`abi3-py310`, `maturin`, `ctypes` fallback parity), SQLite `SCHEMA_VERSION = 5` (`MatrixPowerCache` slots `1..=4`, `first_zero`, `LeafMatrix`/`GuardFlowPlan` via `GuardKey::Leaf`, `HierEntry` `hier_entries` slots `100..=103`), `DiskWindow` (`64`-PID WAL window + `>= 4 MiB` auto-truncate), and lazy persistent `blind repl --batch --db`.
- **Wave 14 (`v0.8.0`, Completed) — Hierarchy L2+/L3+ & Quotient-Indexed Subtree Reuse:** Alpha-quotient `ChildSummary` / `HierEntry` reuse across `PureD0`, `GuardedD0`, `PureD0Tree`, and `AffineDelta` (`hierarchy/quotient.rs`), degree `1..=4` `NewtonPoly` L2+ symbolic composition + period `2..=8` `STOP` (`hierarchy/l2_compose.rs`), and interacting non-identical ordered siblings (`hierarchy/siblings.rs`).
- **Wave 15 (`v0.9.0`, Completed) — L0 32-bit/64-bit Frontier Push:** Rank-4 non-coexistence fixed point & prefix peeling (`blind-ir/src/coexistence.rs`), `Rate`/`Ladder` & finite core-quotient cycle bounds (`l0/bounds.rs`), generalized gap-signed pair-phase compression (`l0/pair_phases.rs`), and `ResourceLoopMixed` `GuardFlowPlan`-projected `(M, debit)` doubling + `CycleRate` shortcuts (`l0/res_fast.rs`).
- **Wave 16 (`v1.0.0`, Completed) — 100k+ DB Audit, `blind ui` & Multi-OS Packaging:** 100,000-PID SQLite v5 WAL crash/scale audit (`crates/blind-store/tests/scale_100k.rs`, `benchmarks/console_session.py`), zero-bloat loopback `blind ui` Matrix→PID editor (`crates/blind-cli/src/ui.rs`, `ui.html`), `wasm32-unknown-unknown` & `ruff` & PyO3/ctypes parity CI, and multi-OS `abi3-py310` wheels + standalone CLI binaries (`SHA256SUMS`).

---

## Waves 17–20 — Road to `v1.1.0` (Completed)

See [`docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md`](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md) and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md):
- **Wave 17 (Completed) — Direct `first_zero_until`, Exact `poly_roots` & Sparse `UnipotentPlan`:** Arbitrary-precision degree `0..=4` `l0/poly_roots.rs`, zero-panic `euclid_qzero`, direct `CorePool::first_zero_until` + mutex poison recovery across PyO3 and `ctypes` (`stop_dag_1633_T2p96` `224.2 -> 1.5 us`), and sparse active-row `d0/unipotent.rs`.
- **Wave 18 (Completed) — `L0PlanCache` & Exact L0 Frontier Engines:** Reusable `Arc<L0Plan>` (`l0/plan.rs`, `pool/l0_cache.rs`) with cascaded stripped-guard soundness and `probe_fast_deg12`, exact rational simplex cone grading + `kerFace` peeling (`l0/grading.rs`), and `(delta_core, outer_d0)` quotient + periodic block selector (`l0/periodic_block.rs`), cutting 1M L0 `GeneralL0` by `-96.11%` (`1..1M`), `-77.72%` (`32b`), and `-60.67%` (`64b`).
- **Wave 19 (Completed) — Symbolic ADD `LeafMatrix`, D0 Mortality, `PersistentGuardFlow` & In-Place `blind-bigint`:** Ordered ROBDD/MTBDD symbolic `LeafMatrix` compiler (`d0/leaf_algebra.rs`, `rel <= 64`, bit-identical `LeafMatrixHash` for `rel <= 8`), exact `MonomialRigidity` + Support-NFA mortality (`d0/mortality.rs`), `PersistentGuardFlow` sub-stochastic dormant jump cache (`dormant_delta_crt_1M_steps` `918 -> 95 us`, `dormant_delta_d0_wake_T5183` `268 -> 56.4 us`), and in-place `blind-bigint` `Nat` ops + zero-copy PyO3 BigInt conversion (`unipotent_12var_T2p96/512` `11.1 / 15.9 us`, both beating A3).
- **Wave 20 (`v1.1.0`, Completed) — Deep `GeneralHierarchical` Coverage, `feedback_split` Speedup & Turbo WAL v5 + Stratified `mmap` Index:** Multi-op bounded L1→L0 macro lowering (`hierarchy/macro_lower.rs`), partial autonomous / finite-prefix / Simon idempotent summarization (`hierarchy/partial_auto.rs`), `apply_power_linear_fast` + `feedback_split` terminal reuse (**100.00% canonical `1..1M` coverage**, **27/27 wins vs `Blind-A3`** at `6.04x` geomean), and `SCHEMA_VERSION = 5`-compatible `blind-store/src/{fast_io,mmap_index}.rs` (`50_pids_cold_cook_and_save` `22.1 -> 1.79 ms`, **12.37x**).

### Waves 21–26 — Road to `v1.2.0` (Completed)

See [`docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md`](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md) and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md):
- **Wave 21 (Completed) — Engine Composition & Derived-IR Caching:** Canonical vs. derived `IrHash` persistence split (`pool/{mod,persist,l0_cache,evict}.rs`), inner-`Call` WCC splitting (`hierarchy/call_split.rs`), symbolic `k`-state-idempotent lowering, `L2+` barrier lifting, triangular D0 SCC powering (`d0/scc.rs`), directed L0 SCC condensation DAG (`l0/scc_dag.rs`), multi-layer `GradingPlan`, and O(1) super-cycle reservoir leaps (`l0/res_fast.rs`).
- **Wave 22 (Completed) — Symbolic Piecewise-Affine Cone Unrolling & Structural PID Radiograph:** Exact zero-float `i128` cone unrolling (`l0/cone_unroll.rs`, closing remaining `1..1M` L0 and 32-bit `GeneralL0` frontier cases) and simulation-free `Pool::inspect` -> `ProgramCertificate` (`blind-core/src/inspect.rs`, `blind inspect`, C ABI, PyO3/ctypes parity).
- **Wave 23 (Completed) — Universal Date-Only `first_zero_until` & Proven `StopResult::Never` Composition:** Backward `stop_var` cone-CRT (`d0/support.rs`), zero-materialization date-only `first_zero_until` (`pool/stop_fast.rs`) at $T = 2^{96}$, L0 stop solver wiring, strictly proven `StopResult::Never` propagation across `pair_phases`/`resources`/`lift`/`feedback_clock`/`feedback_split`, and `clocks.rs` `UpTo(rem)` cascade fix.
- **Wave 24 (Completed) — Instant `.xd` Scripts, Turbo Incremental WAL v5, Zero-Heap L0 Fast Census & Codec/D0/RAM Polish:** Cached import-free `.xd` parsing + lock-free `PyPool._ptr`, `NO_CKPT_ON_CLOSE` incremental WAL v5 + WAL-read-safe `open_readonly_fast`, stack-bitmask `l0/fast_census.rs`, `PortSignature`/`EvictHeap`/`NatMatrix` RAM compaction, `u128` `blind-codec`, Jordan $(rI+N)^T$ `UnipotentPlan`, and low-degree minimal polynomials.
- **Wave 25 (Completed) — Deterministic Quotient Sequence Search & Algorithmic Probability Atlas:** `SequenceAtlas` with exact zero-float dyadic Solomonoff weights (`blind-store/src/seq_search.rs`), `blind search-seq` CLI, and Python `SequenceAtlas` / `search_sequence` (`python/blind_tipl/search.py`, PyO3/ctypes parity).
- **Wave 26 (`v1.2.0`, Completed) — Exact Quadratic Algebraic Ring, `PositiveFirClock` Ladder & Zero-Dep Stdio MCP Server:** Exact $\mathbb{Z}[z]/(z^2 - pz + q)$ powering & threshold-crossing (`l0/algebraic_ring.rs`), precompiled companion ladder in `PositiveFirClock` (`l0/positive_fir.rs`), and zero-extra-dep JSON-RPC 2.0 stdio `blind mcp` server (`blind-cli/src/mcp.rs`).

### `v1.2.1` (Completed) — Exact Semigroup Growth, Hybrid-WCC Path Peeling, `CVASS` Never, `EFMDD`, Rational Spectrum & Order-5 C-Finite Positivity
See [`docs/adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md`](docs/adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md) and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md):
- **L6 (`d0/semigroup_growth.rs`, `d0/mortality.rs`, `inspect.rs`)**: Exact zero-float `O(m W^3)` matrix semigroup growth trichotomy (`Zero`/`Bounded`/`Polynomial(d)`/`Exponential`) via Mandel–Simon / Weber–Seidl EDA/IDA on $G \times G$ / Jungers–Protasov–Blondel, unlocking `PolyJumpSummary` leaps in `PersistentGuardFlow` and exact `GrowthLaw` in `Pool::inspect`.
- **L7a (`hierarchy/path_expr.rs`, `hierarchy/mod.rs`, `census.rs`)**: Bottom-up hybrid-WCC path-expression peeling of private `k`-state-idempotent WCCs (collapsing empty-body `CALL`s to exact flat ops while preserving canonical `PortSignature` and compacted `local_to_parent`).
- **L3 (`l0/cvass_never.rs`, `pool/stop_fast.rs`)**: Exact `CVASS` Farkas dual (fast-path + two-phase Bland rational simplex) + `Mod-m` + 3-step `RecurrentGuardLock` `Never` prover with independent exact certificate verification.
- **L5 (`d0/edge_dd.rs`, `inspect.rs`)**: Edge-factored `EdgeDd` (`EFMDD`) breaking the `k = 11` `LeafMatrix` v1 barrier up to `k = 64` in `<= k + 1` nodes and 1 terminal while keeping `LeafMatrixHash` bit-identical for `rel <= 8`.
- **L1 (`l0/rational_spectrum.rs`, `d0/power.rs`)**: Division-free Berkowitz characteristic polynomial + cyclotomic torsion extraction lifting unit-root-torsion `M` to unipotent `M^p` for $O(W^3)$ powering up to $T = 2^{512}$.
- **L4 (`l0/cfinite_positivity.rs`)**: Exact zero-float order `d <= 5` C-finite positivity & first-zero solver via primitive dyadic Sturm chains and Vieta/Rouché subdominant modulus bounds up to $T = 2^{96}$.

### Waves 28–31 (`v1.3.0`, Completed) — Tropical Octagons, DAG Synthesis, Behavioral Bisimulation, Proof Certificates + Lean 4, `Program-from-Sequence`, Exact Ehrhart Densities, `SuccinctQuotientStore` & SIMD `AVX2` Census
See [`docs/adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md`](docs/adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md) and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md):
- **Wave 28 (Completed):** Tropical/octagon `i128` domain (`l0/tropical_octagon.rs`), Block 3b Pippenger/DAG synthesis (`d0/synth_dag.rs`), and exact Hankel behavioral bisimulation quotient (`d0/bisim.rs`, `SequenceAtlas` `QuotientMode::Behavioral`).
- **Wave 29 (Completed):** Independent proof micro-verifier + Lean 4 theorem export (`proof_cert.rs`, `blind prove`) and algebraic multi-step `Program-from-Sequence` synthesis (`l0/seq_synth.rs`, `blind search-seq --synthesize`).
- **Wave 30 (Completed):** Exact rational simplicial volume & Ehrhart lattice-point density counting (`l0/ehrhart.rs`, $W \le 5$) and Block 3a immutable `SuccinctQuotientStore` (`EliasFanoVec` + 2-level CHD `CompactMphf` over `ReadOnlyMmap`).
- **Wave 31 (Completed):** `q`-tail-factored + 4-lane `AVX2` SIMD L0 census (`l0/simd_census.rs`, `blind census --l0 --simd`, `blind sweep-succinct`), MCP `blind_prove_never`/`blind_synthesize_sequence`, and full PyO3 + `ctypes` parity.

### Deferred Future Backlog (Post-`v1.3.0`)
- Optional isolated GPU compute crate (`crates/blind-gpu`, `wgpu`) for $2^{32}+$ exhaustive hardware sweeps.
- Residual deep 64-bit coupled hierarchy and nonlinear multi-delta L0 frontier cases.
