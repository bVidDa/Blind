# ADR 0014 — `v1.3.0` (Waves 28–31): Tropical Octagons, DAG Synthesis, Behavioral Bisimulation, Proof Certificates + Lean 4, `Program-from-Sequence`, Exact Ehrhart Densities, `SuccinctQuotientStore` & SIMD `AVX2` Census

- **Status:** Accepted (`Blind v1.3.0`)
- **Date:** 2026-12-08
- **Supersedes / Extends:** [ADR 0013](0013-v121-semigroup-growth-edge-dd-cvass-tarjan-and-cfinite.md)

---

## 1. Architectural Decisions Across Waves 28–31

1. **Wave 28 — Core Math, DAG Synthesis & Behavioral Quotient (`ba619c1`):**
   - **Tropical / Octagon Abstract Domain (`crates/blind-core/src/l0/tropical_octagon.rs`)**: Exact zero-float `i128` Difference Bound Matrix (`±x_i ± x_j <= c`) with Miné's exact integer strong closure ($O(W^3)$), exact case-splitting for $\min(x_a, x_b)$ deltas, inductive widening, independent certificate verification (`verify_octagon_never_cert`), and inductive branch-dominance certification (`find_inductive_dominant_deltas`) for coupled multi-delta cores; wired into `pool/stop_fast.rs`.
   - **Block 3b — Pippenger / Shared-Subset DAG Synthesis & Local Rewrite Saturation (`crates/blind-core/src/d0/synth_dag.rs`)**: Extracts shared column subsets across target rows, saturates semantics-preserving D0 local rewrites (forwarding-chain fusion, dead-clear elimination, disjoint live-interval auxiliary coloring), and strictly self-verifies via `NatMatrix::from_d0_ops == target` selecting minimal `(ops.len(), auxiliaries, pid.bit_len())`.
   - **Behavioral Bisimulation Quotient (`crates/blind-core/src/d0/bisim.rs`, `blind-store/src/seq_search.rs`)**: Exact fraction-free Hankel minimal recurrence extraction (`BehavioralHash`) invariant under hidden auxiliary registers and state-space representation for `PureD0`, plus observable backward-cone face hashing for `GuardFlowD0`; integrated as `QuotientMode::Behavioral` in `SequenceAtlas` with exact `DyadicWeight` conservation.

2. **Wave 29 — Formal Proof Certificates, Lean 4 Export & Multi-Step Inverse Synthesis (`d8bf4d6`):**
   - **Independent Micro-Verifier & Lean 4 Exporter (`crates/blind-core/src/proof_cert.rs`, `crates/blind-cli/src/prove_cmd.rs`)**: Unifies `NoReachableConsumer`, `FarkasDual`, `ModularInvariant`, `RecurrentGuardLock`, `OctagonInvariant`, and `SemigroupGrowthWitness` into serializable `ProofCertificate`s independently re-verified via `verify_proof_certificate` (pure `blind-bigint` + literal semantics) and exported as self-contained Lean 4 `.lean` theorem modules via `blind prove --lean4`.
   - **Algebraic `Program-from-Sequence` Synthesis (`crates/blind-core/src/l0/seq_synth.rs`, `blind search-seq --synthesize`)**: Fraction-free minimal C-finite recurrence inference ($d \le 5$), non-negative companion matrix compilation (Fibonacci, Lucas, Tribonacci, Pell, geometric), periodic cycle rotation, and forward finite-difference Pascal/unipotent DAG compilation ($n, n^2, n^3, \dots$) with strict literal prefix verification.

3. **Wave 30 — Exact Parametric Cone Densities (`Ehrhart`) & `SuccinctQuotientStore` (`e1c7a99`):**
   - **Exact Simplicial Volume & Ehrhart Counting (`crates/blind-core/src/l0/ehrhart.rs`)**: Exact zero-float rational arithmetic (`Rat`), Kuhn triangulation of $[0, 1]^d$ ($d \le 5$) with inductive simplicial halfspace clipping and exact determinant volume, exact lattice Ehrhart polynomial interpolation ($d \le 4$), and `compute_cone_densities` verifying total leaf density `== 1/1` and exact `Never` density on `ConeUnroll` partitions.
   - **Block 3a — `SuccinctQuotientStore` (`crates/blind-store/src/succinct_store.rs`)**: Immutable `BLNDSUCC` v1 snapshot over zero-copy `ReadOnlyMmap` combining `EliasFanoVec` monotone PID compression, a 2-level CHD Minimal Perfect Hash Function (`CompactMphf`, $O(1)$ zero-collision lookup), and full FNV-1a 64-bit integrity verification (`SCHEMA_VERSION = 5` untouched).

4. **Wave 31 — `q`-Tail-Factored + `AVX2` SIMD L0 Census & `v1.3.0` Full Interface Parity:**
   - **SIMD L0 Census (`crates/blind-core/src/l0/simd_census.rs`)**: Exploits the exact `pid-tree-v1` structural identity that every block of 18 consecutive L0 PIDs `18*q + 1..=18*q + 18` shares only 6 distinct `(q, w0)` decoded tails, combined with runtime-dispatched 4-lane `AVX2` bitmask screening and portable scalar fallback (`wasm32` green), guaranteeing 100.0000% parity with `classify_region_engine`.
   - Exposed `prove_never`, `synthesize_sequence`, `cone_densities`, and `simd_census_l0` across C ABI (`blind-ffi`), PyO3 (`blind-py`), Python (`ctypes` + PyO3 parity), CLI (`blind prove`, `blind search-seq --synthesize`, `blind census --simd`, `blind sweep-succinct`), and stdio MCP (`blind_prove_never`, `blind_synthesize_sequence`).

---

## 2. Sacred Invariants Verified

- Zero floats in all exact arithmetic, certificates, bisimulation, synthesis, and Ehrhart volume/counting.
- `pid-tree-v1` immutable, `SCHEMA_VERSION = 5` intact, `LeafMatrixHash` bit-identical for `rel <= 8`.
- Every `.rs`/`.py`/`.html` file strictly `< 1,000` raw lines (`OVER_1000=0`).
- 100% pass across Rust workspace `--release`, `wasm32`, `clippy -D warnings`, `ruff`, PyO3 and `BLIND_FORCE_CTYPES=1` Python test suites, and North Star benchmarks.
