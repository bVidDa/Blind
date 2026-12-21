# Architecture (`ARCHITECTURE.md`)

**Blind-TIPL (`v3.2.0`)** is organized as an acyclic 13-crate Rust workspace separating **Bijective Encoding (`pid-tree-v1`)**, **Canonical IR & Backward Inversion ($P^{-1}$)**, **Exact Execution & Formal Proof Synthesis**, **Tiered Mnemotechnics (RAM + SQLite WAL v5)**, **Shared JSON Dispatch**, **Formal ITS Verification (`blind-its`)**, and the precompiled **Lean `4.37.0` library (`lean/BlindTheory/`)**.

`Blind-TIPL` is a pure leaf repository with zero dependencies on `Limb-TILC` or `Pimp-PLIM`. The `.xd` scripting language lives in [`Pimp-PLIM`](https://github.com/bVidDa/Plim), and the sole browser UI surface is the decoupled static demo in [`web/blind-wasm-demo/`](../web/blind-wasm-demo/).

---

## 1. 13-Crate Acyclic Workspace Layout

```text
  Entry & Binding Layer
  ┌──────────────┐   ┌──────────────┐   ┌──────────────┐   ┌──────────────┐
  │  blind-cli   │   │  blind-ffi   │   │  blind-wasm  │   │  blind-py    │
  │  (CLI / MCP) │   │ (C ABI cdylib│   │ (5-sym WASM) │   │ (PyO3 abi3)  │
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
  Core TIPL Stack           │        Formal ITS Verifier          │
  ┌─────────────────────┐   │        ┌────────────────────────┐   │
  │ blind-store (v5 WAL,│◄──┤        │ blind-its  (NondetIts/ │◄──┘
  │ BLNDSUCC,PrimeAtlas)│   │        │  MultiLocIts, lex rank,│
  └─────────┬───────────┘   │        │  ItsDivWitness, accel) │
            │               │        └───────────┬────────────┘
  ┌─────────┴───────────┐   │                    │ (uses blind-bigint)
  │ blind-table (Grand  │◄──┤                    │
  │ Table, Macro, Geneal│   │                    │
  └─────────┬───────────┘   │                    │
            │               │                    │
  ┌─────────┴───────────┐   │                    │
  │ blind-core (D0, L0, │◄──┘                    │
  │ PhaseAtlas, Hier,   │                        │
  │ FRACTRAN, Pool)     │                        │
  └───────┬──────┬──────┘                        │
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

All Core TIPL mathematical crates and `blind-its` are strictly zero-float and compile cleanly for `wasm32-unknown-unknown`.

---

## 2. Core TIPL Crates (12)

1. **`blind-bigint`**: Exact `Nat` (`Small(u64)` inline SVO + `Box<BigUint>`), 3-prime 31-bit CRT-NTT (`>= 512` limbs) + `Nat::sqr_ref`, zero-clone `SignedInt`, zero-alloc `write_le_bytes`/`bit`, and preventive `BitBudget`.
2. **`blind-codec`**: Immutable `pid-tree-v1` bijection (`decode`, `encode`, `translate`) with `u128` fast paths.
3. **`blind-cone`**: Zero-float homogeneous hyperplane sign resolution and stack-first `PathCone` (`I128History`, flat SoA `DdConeI128`, exact Phase-I Bland Simplex fallback).
4. **`blind-ir`**: Compact `RegionIr` (`104 B`) & `PortSignature` (`40 B` inline bitmasks for `width <= 64`), 128-bit `IrHash`, Union-Find decomposition, coexistence peeling, cone dead-op pruning, 3-level Prime PID Sieve, cross-level `hier_hoist`, and exact backward pre-image engine `past/` ($P^{-1}$, GoE counting, mutual-exclusion `Past Age` leaping to $10^{18}+$).
5. **`blind-core`**:
   - **`d0/`**: `NatMatrix`, `UnipotentPlan`, `CayleyHamiltonPlan`, `SparsePeriod`, Tarjan SCC + `CsrMatrix`, compact `GuardFlowPlan` (`160 B`), CRT `RelayStack`, `EdgeDd` v3 + ROBDD `LeafMatrix`, exact matrix/DAG synthesis, semigroup growth trichotomy, and behavioral bisimulation.
   - **`l0/`**: Collaborative phase orchestrator, compact `L0Plan` (`104 B`), bounds/returns/pair-phases/grading, `ConeUnroll`, `ConeRouter` evaluator, rational spectrum & signed Skolem LRS, tropical octagons, CVASS/Euclidean/periodic/modular-epoch/pass-polyhedron/macro-step provers, `PisanoDoubling` (Axiom 19), `ModularConeRouter` (Axiom 20), `HomogeneousScaling` (Axiom 21), `ConstGuardProjected`, `PhaseAtlas` (`771/771` `k = 2` pointwise closure + Lean 4 `k >= 3` bound + `k = 3` closure + `LiteralReplay` boundary certification), 5-stage 64-bit `simd_census`, `blind_query`, and universal machines (`340`-bit `UniversalBctL0`, `785`-bit guardless `UniversalCtsL0`, `222`-bit `U-RC2CM`, verified `champion_catalog`).
   - **`hierarchy/`**: Alpha-normalized `QuotientKey` / `ChildSummary`, `l2_compose` polynomial induction, `l2_alg_loops` (`IteratedDiv`, `IteratedMul`, `ValP`), persistent `BrentState` in `inductive`/`feedback`, `L1H1-D0`, depth-independent `CountdownTimerClosed` + recursive `TreeIdempotent`, Pass-1 delta peeling inside `CALL` + exact 1-pass bottom-up `L(d) -> L(d-1)` lowering (`l1_reduce/{peel,lean4_peel}.rs`), multi-stage `D <= 8` `dag_split` + Autonomous Source-SCC + monotonic call guards, recursive `L2+` `HierItsSummary` & summary-assisted `HierMultiLocIts`, native `L1`/`L1H1-D0` `PhaseAtlas`, and hierarchical backward basin proofs.
   - **`fractran.rs` & `fractran/export_lean.rs`**: Thin native `FRACTRAN -> MultiLocIts` frontend with **unreduced fraction semantics** (fractions `num/den` are never reduced by `gcd(num, den)`, so e.g. `4/2` requires `x_2 >= 1` and halts at `x_2 = 0`, intentionally differing from Conway/MathWorld's reduced-fraction convention when `gcd(num, den) > 1`), checked `u32` exponent normalization (`try_from_exps` / fail-fast `from_exps`), priority decision chain, 1-hot state-prime phase splitting, and `BlindFractran` Lean 4.37.0 simulation bridge.
   - **`proof_cert/` & `lean4_export/` & `smt2_export/`**: Unified micro-verifier (Axioms 1–21 + `SinkProjected` + `ConstGuardProjected` + hierarchical + `PhaseAtlas` + universal machines backed by `lean/BlindTheory/` via `include_str!`) emitting standalone Lean `4.37.0` (incl. 64-step chunked prefixes, `0` `sorry`, `0` custom axioms, `0` warnings, zero Mathlib) and pure-`LIA` SMT-LIB2.
   - **`pool/`**, **`tipl_parse.rs`**, **`inspect.rs`**, **`census.rs`**, **`census_fast_tree/`**, **`literal.rs`**: RAM-governed `Pool` (`EvictHeap`, compacted `Alias` `16 B`, inline `IrEntry::dispatch_mask` `40 B`, bit-63 `ENTRY_FLAG_EPHEMERAL` `24 B`, `O(1)` `dirty_hier`, bounded `QuotientCache`), zero-alloc `u64` stack tree census (`BoundedMacroL0` Canonical fast-path at `15.88M PIDs/s`), native readable TIPL parser (`compile_tipl_source`), and simulation-free `Pool::inspect`.
6. **`blind-table`**: 2D Grand Table renderer (`Fate`, `Past`, `Age` in Gödel & Morton coordinates), `render_macro_pyramid`, and `trace_genealogy`.
7. **`blind-store`**: Versioned SQLite WAL `DiskStore` (`SCHEMA_VERSION = 5`, backward-compatible V1/V2 `PhaseAtlas` codec, `BLNDSUCC` mmap, `DiskWindow`) plus `--no-default-features` `wasm32`-clean `PrimeAtlas`, MITM inverse synthesis, `hier_inverse`, and `SequenceAtlas`.
8. **`blind-dispatch`**: Single `wasm32`-clean JSON dispatch and schema facade shared by `blind-wasm`, `blind-ffi`, and `blind-cli` (`--features extended` adds satellite routes).
9. **`blind-wasm`**: Zero-dependency `cdylib` (`[profile.wasm-release]`) exporting the 5-symbol WASM ABI powering [`web/blind-wasm-demo/`](../web/blind-wasm-demo/).
10. **`blind-ffi`**: Panic-safe C ABI `cdylib` backing `BLIND_FORCE_CTYPES=1` with 100% PyO3 parity.
11. **`blind-py`**: PyO3 `abi3-py310` native extension (`blind_tipl._core`) with GIL-free evaluation and direct `num-bigint` conversion.
12. **`blind-cli`**: Single `blind` binary with 13 subcommands (`decode`, `translate`, `eval`, `repl`, `census`, `synth-matrix`, `leaf-matrix`, `inspect`, `search-seq`, `mcp`, `prove`, `sweep-succinct`, `store`) and stdio JSON-RPC 2.0 MCP server (`38` tools + `5` resources; see [`docs/BRIDGE_CONTRACT.md`](BRIDGE_CONTRACT.md)).

---

## 3. Formal ITS Verifier (`blind-its`) & Precompiled Lean 4.37.0 Library (`lean/BlindTheory/`)

| Component | Purpose | Independence & Proofs |
| :--- | :--- | :--- |
| **`blind-its`** | `NondetIts` & `MultiLocIts` relational/modular CFG safety and termination verifier (2-level lex `PerLocRanking` + `per_loc_inv`, coupled `PerLocPolyhedron × PerLocModular`, exact pure-`LIA` `ItsDivWitness`, SCC-local projection & `accelerate_self_loops`) | `wasm32`-clean; emits pure-`LIA` SMT2 + zero-axiom `BlindIts` Lean 4.37.0 proofs (used directly by `hierarchy/` and `fractran.rs`) |
| **`lean/BlindTheory/`** | 11 precompiled `.lean` modules (`Semantics`, `Invariants`, `Its`, 7 standalone theorem modules embedded via `include_str!`, and `lean/Audit.lean`) | Zero warnings, zero `set_option linter.*`, zero Mathlib; verified in `scripts/audit_all_lean.ps1` with single-session `#print axioms` |

---

## 4. `wasm32-unknown-unknown` Coverage Matrix

CI (`.github/workflows/ci.yml`) and `scripts/fast_check.ps1 -Mode Full` continuously verify `wasm32-unknown-unknown` compilation across all 9 pure/dual crates:
- **Direct check:** `blind-cone`, `blind-table`, `blind-core`, `blind-its`, `blind-dispatch` (default & `--features extended`), `blind-wasm`, and `blind-store --no-default-features`.
- **Transitive pure foundations:** `blind-bigint`, `blind-codec`, `blind-ir`.
- **Native-only host crates (4):** `blind-store` (`sqlite` default feature), `blind-ffi`, `blind-py`, and `blind-cli`.

---

## 5. Architecture Decision Records (`0001`–`0021`)

| ADR | Summary |
| :--- | :--- |
| [0001](adr/0001-rust-core-and-c-abi.md) – [0005](adr/0005-collaborative-phase-engines.md) | Rust core, `SmallNat` SVO, `RegionIr`, tiered mnemotechnics, compositional hierarchy, collaborative L0 phases |
| [0006](adr/0006-pair-contraction-crt-and-persistent-wal.md) – [0010](adr/0010-pyo3-store-v5-l2-hierarchy-and-v1-release.md) | Pair contraction, CRT dormancy, `LeafMatrix` ROBDD, PyO3 `_core`, SQLite WAL v5, L2 hierarchy |
| [0011](adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md) – [0015](adr/0015-compact-sqlite-snapshots.md) | `L0PlanCache`, `Pool::inspect`, `SequenceAtlas`, `EdgeDd`, `CVASS`, Lean 4 certs, `BLNDSUCC`, compact WAL snapshots |
| [0016](adr/0016-pool-pressure.md) – [0021](adr/0021-past-bounds.md) | Pool pressure, L0 residuals, sequence batches, compact ports, `PrimeAtlas` MITM batches, exact `Past` bounds |

For measured baselines, see [`docs/BENCHMARKS.md`](BENCHMARKS.md); for external contracts, see [`docs/BRIDGE_CONTRACT.md`](BRIDGE_CONTRACT.md).
