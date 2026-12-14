# Architecture (`ARCHITECTURE.md`)

Blind (`v2.5.0`) separates **Syntax & Encoding** from **Canonical IR**, **Exact Execution, Inversion & Proof Synthesis**, **Tiered Mnemotechnics (RAM + Disk)**, **Shared JSON Dispatch**, and **Independent Satellite Research Crates**.

> **v2.5.0 Consolidation Complete:** All 4 phases — Phase 0 (workspace fmt/clippy/`wasm32`/`<= 1,000 LOC` hygiene), Phase 1 (unified `blind-dispatch` facade + domain-named store persistence `persist_atlas.rs` + domain Python modules), Phase 2a (standalone `blind-bb` and decoupled `blind-circuit` satellites, all 3 offline UIs preserved), and Phase 3 (prover bugfixes & dead-axiom cleanup, shared `lean4_export/common*.rs` & `smt2_export/common.rs` codegen, warm L0/`stop_fast` convergence, `export_lean4_call_infinite_ray`, and consolidated `scripts/lean4_corpus/`) — are landed and verified.

---

## 1. 16-Crate Workspace Layout (Core TIPL vs. Satellites)

```text
  Entry & Binding Layer
  ┌──────────────┐   ┌──────────────┐   ┌──────────────┐   ┌──────────────┐
  │  blind-cli   │   │  blind-ffi   │   │  blind-wasm  │   │   blind-py   │
  │ (CLI/MCP/UI) │   │ (C ABI cdylib│   │ (5-sym WASM) │   │ (PyO3 abi3)  │
  └──────┬───────┘   └──────┬───────┘   └──────┬───────┘   └──────┬───────┘
         │                  │                  │                  │
         └──────────────────┴────────┬─────────┘                  │
                                     ▼                            │
                         ┌───────────────────────┐                │
                         │    blind-dispatch     │ (wasm32-clean  │
                         │  unified JSON facade  │  shared layer) │
                         └──┬─────────────────┬──┘                │
                            │                 │ (optional feature │
                            │                 │    `extended`)    │
                            ▼                 ▼                   │
  Core TIPL Stack           │        Satellite Research Crates    │
  ┌─────────────────────┐   │        ┌────────────────────────┐   │
  │ blind-store (v5 WAL,│◄──┤        │ blind-its  (NondetIts/ │◄──┤
  │ BLNDSUCC,PrimeAtlas)│   │        │             MultiLoc)  │   │
  └─────────┬───────────┘   │        ├────────────────────────┤   │
            │               │        │ blind-bb   (bbchallenge│◄──┤
  ┌─────────┴───────────┐   │        │             + BlindBB) │   │
  │ blind-table (Grand  │◄──┤        ├────────────────────────┤   │
  │ Table, Macro, Geneal│   │        │ blind-circuit (GF(2)v3 │◄──┤
  └─────────┬───────────┘   │        │             + MCM/SHL) │   │
            │               │        ├────────────────────────┤   │
  ┌─────────┴───────────┐   │        │ blind-ehrhart (H-rep   │◄──┘
  │ blind-core (D0, L0, │◄──┘        │  Barvinok / Normaliz)  │
  │ PhaseAtlas, Hier,   │            └───────────┬────────────┘
  │ UniversalCTS, Pool) │                        │ (blind-its/ehrhart
  └───────┬──────┬──────┘                        │  use blind-bigint)
          │      └───────────────┐               │
          ▼                      ▼               │
  ┌──────────────┐       ┌──────────────┐        │
  │   blind-ir   │──────▶│  blind-cone  │        │
  │ (IR/Past/Pr) │       │ (PathCone/DD)│        │
  └──────┬───────┘       └──────────────┘        │
         ▼                                       │
  ┌──────────────┐       ┌──────────────┐        │
  │ blind-codec  │──────▶│ blind-bigint │◄───────┘
  │ (pid-tree-v1)│       │ (SmallNat/BB)│
  └──────────────┘       └──────────────┘
```

No cyclic crate dependencies exist. All Core TIPL mathematical crates and all 4 Satellite crates are zero-float and compile cleanly for `wasm32-unknown-unknown`.

---

## 2. Core TIPL Crates (12)

1. **`blind-bigint`** (`nat.rs`, `signed.rs`, `limits.rs`): Exact `Nat` (`Small(u64)` inline SVO + `Box<BigUint>` overflow), exact `SignedInt`, and preventive `BitBudget`.
2. **`blind-codec`** (`codec.rs`, `alphabet.rs`): Immutable `pid-tree-v1` bijection (`decode`, `encode`, `translate`) with `u128` fast paths.
3. **`blind-cone`** (`lib.rs`, `dd.rs`, `path_cone.rs`, `simplex.rs`): Zero-float homogeneous hyperplane sign resolution and zero-allocation stack-first `PathCone` (`I128History` + flat SoA `DdConeI128` + exact Phase-I Bland Simplex fallback).
4. **`blind-ir`** (`ir.rs`, `hash.rs`, `lower.rs`, `decompose.rs`, `coexistence.rs`, `cone_prune.rs`, `prime_sieve.rs`, `hier_hoist.rs`, `past/`):
   - Compact `RegionIr` (`104 B`) & `PortSignature` (`40 B` inline bitmasks for `width <= 64`), 128-bit `IrHash`, Union-Find component partitioning, rank-4 non-coexistence peeling, homogeneous-cone dead-op pruning, 3-level Prime PID Sieve, and cross-level `hier_hoist`.
   - **`past/`** (`mod.rs`, `fast_u64.rs`, `hier_past.rs`, `hier_past_call.rs`, `age.rs`, `age_bounds.rs`): Exact backward pre-image engine ($P^{-1}$) for flat `L0` and nested `CALL` depth `1..=4`, `41x–52x` zero-churn GoE counting, and $10^{18}+$ exact backward age acceleration (`ExactFinite`, `InfiniteCycle`, `InfiniteRay`, `Unknown`).
5. **`blind-core`**:
   - **`d0/`**: `NatMatrix`, `UnipotentPlan`, `CayleyHamiltonPlan` ($n \le 16$), `SparsePeriod` binary powers, Tarjan SCC + `CsrMatrix`, `SupportGraph`, `GuardFlowPlan` / `PersistentGuardFlow`, `ComponentOrbitPlan` CRT + `RelayStack`, `EdgeDd` v3 (`rel <= 256`) + ROBDD `LeafMatrix`, exact matrix/DAG synthesis (`synthesis.rs`, `synth_dag.rs`, `synth_search.rs`), semigroup growth trichotomy (`semigroup_growth.rs`), behavioral bisimulation (`bisim.rs`), and signed `INT8 QDQ` verifier + `BlindQdq` Lean 4 exporter (`qdq_int8.rs`, `qdq_lean4.rs`).
   - **`l0/`**: Collaborative phase orchestrator (`phase.rs`, `plan.rs`), `bounds.rs`, `positive_fir.rs`, `resources.rs`, `res_fast.rs`, `returns.rs`, `dynamic.rs`, `pair.rs`, `pair_phases.rs`, `grading.rs`, `cone_unroll.rs`, `scc_dag.rs`, `algebraic_ring.rs`, `rational_spectrum.rs`, `cfinite_positivity.rs`, `skolem_signed.rs`, `tropical_octagon.rs`, `cvass_never.rs`, `euclidean_never.rs`, `geometric_accel.rs`, `periodic_orbit.rs`, `positive_regime.rs`, `periodic_stride.rs`, `modular_epoch.rs`, `pass_polyhedron.rs`, `past_basin.rs`, `hier_past_basin.rs`, `phase_atlas*.rs`, `ehrhart*.rs`, `seq_synth*.rs` (deg `<= 10` + Hankel `F_p` + quasi/P-recursive/Stern `CALL`), `simd_census.rs`, `prime_frontier.rs`, `blind_query.rs`, `universal_l0.rs`, and `universal_cts*.rs` (`785`-bit guardless Universal CTS + Lean 4 soundness).
   - **`hierarchy/`**: Alpha-normalized `QuotientKey` / `ChildSummary`, `l2_compose.rs`, `lift.rs`, `siblings.rs`, `clocks.rs`, `stop.rs`, `macro_lower.rs`, `partial_auto.rs`, `path_expr.rs`, `call_split.rs`, `hoist_eval.rs`, `l1_reduce*.rs` (exact symbolic `L1 -> L0` reduction + Lean 4 proofs), and `compositional_prove.rs` / `hier_prove.rs`.
   - **`proof_cert/` & `lean4_export/` & `smt2_export/`**: Unified `ProofCertificate` micro-verifier (Axioms 1–18 + `SinkProjected` + hierarchical + `PhaseAtlas` + `UniversalCTS`), shared zero-`axiom` Lean 4.36.0 (`lean4_export/common*.rs`) & pure-`LIA` SMT-LIB2 (`smt2_export/common.rs`) emitters, and live `export_lean4_call_infinite_ray`.
   - **`pool/`**, **`tipl_parse.rs`**, **`inspect.rs`**, **`census.rs`**, **`literal.rs`**: $O(\log N)$ `EvictHeap` RAM-governed `Pool` (`budget.rs`, `shrink_to_fit`, `persist.rs`, warm-converged `l0_cache.rs`, cached-`PhaseAtlas` `stop_fast.rs` & `disk_api.rs`), readable TIPL compiler (`compile_tipl_source`), and simulation-free `Pool::inspect`.
6. **`blind-table`** (`window.rs`, `inspect.rs`, `fate*.rs`, `age_render.rs`, `macro_zoom.rs`, `genealogy.rs`, `suffix_dag.rs`): Standalone 2D Grand Table renderer (`Fate`, `Past`, `Age` in Gödel p-adic & Morton Z-order up to $10^{300}+$), `render_macro_pyramid` (`1x -> 10^6x`), and `trace_genealogy`.
7. **`blind-store`**:
   - **`sqlite` (default):** Versioned SQLite WAL `DiskStore` (`SCHEMA_VERSION = 5`), `persist_atlas.rs` + `persist_atlas_phase.rs` (`hier_entries` slots `110..=114`: `PastForestRecord`, `PhaseAtlasRecord`, forward/reverse `QuotientRecord`, `PrimeAtlas`), `fast_io.rs`, `mmap_index.rs`, `succinct_store.rs` (`BLNDSUCC` mmap), `window.rs` (`64`-PID `DiskWindow`), `behavioral_index.rs`.
   - **`--no-default-features` (`wasm32`-clean):** `PrimeAtlas` (`BLNDPRAT` v2), `prime_inverse*.rs` (depth-3 MITM + partial `None` wildcards + batch synthesis), `hier_inverse.rs` (`CALL`-lift synthesis), `seq_search.rs` (`SequenceAtlas` + `query_orbit_batch`), and `orbit_bridge.rs`.
8. **`blind-dispatch`**: Single `wasm32`-clean JSON dispatch and schema facade shared by `blind-wasm`, `blind-ffi`, and `blind-cli` (eliminating duplicate request parsing and serialization across entrypoints). Core TIPL routes require zero satellites; `--features extended` adds satellite routes (`blind-bb`, `blind-circuit`, `blind-ehrhart`).
9. **`blind-wasm`**: Zero-dependency `cdylib` (`[profile.wasm-release]`) exporting the 5-symbol linear-memory ABI (`blind_wasm_alloc`, `blind_wasm_dealloc`, `blind_wasm_version_ptr`, `blind_wasm_version_len`, `blind_wasm_dispatch`) over `blind-dispatch`, powering [`web/blind-wasm-demo/`](../web/blind-wasm-demo/).
10. **`blind-ffi`**: Panic-safe C ABI `cdylib` powering `blind_tipl._bridge` (`BLIND_FORCE_CTYPES=1` fallback with 100% PyO3 parity) and delegating JSON routes to `blind-dispatch`.
11. **`blind-py`**: PyO3 `abi3-py310` native extension (`blind_tipl._core`, built by `maturin`) with GIL-free heavy eval, zero-copy `memoryview`/NumPy batching, and direct `num-bigint` conversion.
12. **`blind-cli`**: Single `blind` binary exposing 14 subcommands (`decode`, `translate`, `eval`, `repl`, `census`, `synth-matrix`, `leaf-matrix`, `ui`, `inspect`, `search-seq`, `mcp`, `prove`, `sweep-succinct`, `store`), stdio JSON-RPC 2.0 **MCP v2** (`44 tools + 5 resources`), and loopback-only **Blind Studio v5** (`ui.rs`, `ui_studio.*`, `ui_table.*`, `ui_lab.*`).

---

## 3. Satellite Research Crates (4)

| Crate | Purpose | Independence & Proofs |
| :--- | :--- | :--- |
| **`blind-its`** | `NondetIts` & `MultiLocIts` relational/modular CFG safety and termination verifier | `wasm32`-clean; emits pure-`LIA` SMT2 + zero-axiom `BlindIts` Lean 4 proofs |
| **`blind-bb`** | Standalone `bbchallenge` Turing machine decider (`PeriodicCycler`, `TranslatedCycler`, `CTL`) | Extracted from `blind-its`; `wasm32`-clean; emits zero-axiom `BlindBB` Lean 4 proofs |
| **`blind-circuit`** | Non-destructive `GF(2)` XOR v3 (`cols <= 128`, `92`-XOR AES MixColumns) & MCM/SHL synthesizers + external certifier | Decoupled from `blind-core`; `wasm32`-clean; emits `BlindCircuit` Lean 4 `BitVec` proofs |
| **`blind-ehrhart`** | Exact zero-float Barvinok H-rep Ehrhart polynomials/quasi-polynomials & Normaliz `.in` parser | `wasm32`-clean; deterministic parallel cone decomposition (`std::thread::scope` on native) |

---

## 4. `wasm32-unknown-unknown` Coverage Matrix

CI (`.github/workflows/ci.yml`) and `scripts/fast_check.ps1 -Mode Full` continuously enforce `wasm32-unknown-unknown` compilation across **all pure/dual crates** (13 of 16 workspace crates directly or transitively, with `blind-store` dual-mode via `--no-default-features`):
- **Direct check:** `blind-cone`, `blind-table`, `blind-core`, `blind-its`, `blind-circuit`, `blind-bb`, `blind-ehrhart`, `blind-dispatch` (default & `--features extended`), `blind-wasm`, and `blind-store --no-default-features`.
- **Transitive pure foundations:** `blind-bigint`, `blind-codec`, `blind-ir`.
- **Native-only host crates (4):** `blind-store` (`sqlite` default feature), `blind-ffi` (C ABI `cdylib`), `blind-py` (PyO3 extension), and `blind-cli` (CLI/HTTP/stdio binary).

---

## 5. Architecture Decision Records (`0001`–`0021`)

| ADR | Summary |
| :--- | :--- |
| [0001](adr/0001-rust-core-and-c-abi.md) | Rust core architecture & panic-safe C ABI |
| [0002](adr/0002-small-nat-svo-and-ir.md) | `SmallNat` inline SVO & canonical `RegionIr` |
| [0003](adr/0003-tiered-mnemotechnics-ram-disk.md) | Tiered RAM LRU + SQLite WAL disk mnemotechnics |
| [0004](adr/0004-compositional-multilevel.md) | Compositional multi-level `CALL` hierarchy |
| [0005](adr/0005-collaborative-phase-engines.md) | Collaborative L0 phase handoff & sparse D0 |
| [0006](adr/0006-pair-contraction-crt-and-persistent-wal.md) | Pair contraction, CRT dormancy & WAL v2 `pid_index` |
| [0007](adr/0007-leaf-matrix-robdd-synthesis-and-xd-interpreter.md) | Canonical `LeafMatrix` ROBDD synthesis & `.xd` RPN |
| [0008](adr/0008-mnemotechnics-v2-and-projected-hierarchy.md) | WAL v4 incremental `d0_entries` & projected hierarchy |
| [0009](adr/0009-l0-bounds-returns-and-matrix-synthesis.md) | L0 CSP bounds, finite returns & matrix synthesis |
| [0010](adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md) | PyO3 `_core`, SQLite WAL v5, L2 hierarchy & `v1.0.0` |
| [0011](adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md) | `L0PlanCache`, symbolic ADD & frontier engines (`v1.1.0`) |
| [0012](adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md) | Engine composition, `Pool::inspect`, `Never` & `SequenceAtlas` (`v1.2.0`) |
| [0013](adr/0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md) | Semigroup growth, `EdgeDd`, `CVASS`, rational spectrum & C-finite (`v1.2.1`) |
| [0014](adr/0014-v130-tropical-bisim-proof-certs-ehrhart-succinct-and-simd.md) | Tropical octagons, bisimulation, Lean 4 certs, Ehrhart, `BLNDSUCC` & SIMD (`v1.3.0`) |
| [0015](adr/0015-compact-sqlite-snapshots.md) | Single-transaction compact SQLite v5 snapshots & durability |
| [0016](adr/0016-pool-pressure.md) | Pool handle reuse, O(1) alias eviction & bounded hydration |
| [0017](adr/0017-l0-residuals.md) | Budgeted L0 residual plan reuse after dormant jumps |
| [0018](adr/0018-sequence-batches.md) | Batch sequence synthesis (`synthesize_sequences`) with scoped template cache |
| [0019](adr/0019-compact-ports-orbit-batches-and-periods.md) | Compact `PortSignature`/`RegionIr`, `query_orbit_batch` & `SparsePeriod` D0 powers |
| [0020](adr/0020-prime-atlas-batches.md) | Compact intrusive `PrimeAtlas` & shared-atlas MITM batch synthesis |
| [0021](adr/0021-past-bounds.md) | Exact `Past` search-limit soundness & non-saturation invariants |

For measured performance gates and benchmarks, see [`docs/BENCHMARKS.md`](BENCHMARKS.md).
