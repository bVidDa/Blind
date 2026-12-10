# ADR 0013 — `v1.2.1`: Semigroup Growth, Hybrid-WCC Path Peeling, `CVASS` Never Prover, `EFMDD`, Rational Spectrum & Order-5 C-Finite Positivity

- **Status:** Accepted (`Blind v1.2.1`)
- **Date:** 2026-12-08
- **Supersedes / Extends:** [ADR 0012](0012-engine-composition-structural-inspect-never-and-sequence-search.md)

---

## 1. Context & Empirical Motivation

Following the `v1.2.0` release (Waves 21–26), an empirical falsification study of the external bibliography (`Informe_papers.md`) directly against `Blind v1.2.0` identified six high-ROI exact algebraic upgrades across two blocks — strictly preserving all sacred invariants (immutable `pid-tree-v1`, zero floats in exact arithmetic, never promoting heuristics to `StopResult::Never`, bit-identical `LeafMatrixHash` for `rel <= 8`, `SCHEMA_VERSION = 5`, `< 1,000` LOC per file):

1. **L6 — Matrix Semigroup Growth Classification (`d0/semigroup_growth.rs`)**:
   - Empirically, `54.6%` of `GuardFlowD0` PIDs in `1..5,000` and `84.8%` in 32-bit violate `is_sum_non_increasing`, yet `99.8%–100%` of them are bounded or polynomial-growth.
   - Implements the exact zero-float `O(m W^3)` trichotomy (`Zero` / `Bounded` / `Polynomial(d)` / `Exponential`) of Mandel–Simon (1977), Weber–Seidl (1991, EDA/IDA on `G x G`), and Jungers–Protasov–Blondel (LAA 2008).
   - Wired into `PersistentGuardFlow` (`d0/mortality.rs`, enabling self-verified exact `PolyJumpSummary` leaps for polynomial-growth `GuardFlowD0` phases with `BitBudget` verification) and `Pool::inspect` (`inspect.rs`, populating exact `GrowthLaw` for `GuardFlowD0`).

2. **L7a — Bottom-Up Hybrid-WCC Path-Expression Peeling (`hierarchy/path_expr.rs`)**:
   - Empirically, `99%` of residual 32-bit `GeneralHierarchical` PIDs in `v1.2.0` were `depth = 1` single-`CallNode` programs mixing a coupled `GuardFlowD0` WCC with a disjoint private `k`-idempotent L0 WCC (e.g. `PID 4293983619`), while `44%` of 64-bit residuals were `depth = 2..4` nested `CALL` chains (e.g. `PID 18446744073708554872`).
   - Peels private `k`-state-idempotent WCCs bottom-up (collapsing empty-body `CALL(timer | guard | counter)[]` to exact flat `(timer | guard | counter)`), certifying fixed-point saturation `F_wcc(state) == state` before delegating the remaining horizon to `core_region` via `Pool::evaluate`. Wired into `hierarchy/mod.rs` and `census.rs`.

3. **L3 — Exact `CVASS` (Farkas Dual) + `Mod-m` + Recurrent Guard-Lock `Never` Prover (`l0/cvass_never.rs`)**:
   - Grounded in Blondin–Haase (LICS 2017), Leroux (POPL 2011), and Frohn–Giesl (`LoAT`, TACAS 2020).
   - Uses monotone support over-approximation (`reachable_ops_from_state`), fast-path + exact two-phase Bland rational simplex for Farkas dual certificates `y in Z^W` (`y[sv] > 0`, `y[v] <= 0` for `v != sv`, `y . delta(op) >= 0`, `y . initial > 0`), exact `Mod-m` invariants, and 3-step `RecurrentGuardLock` detection.
   - Every emitted certificate is independently verified in exact arbitrary-precision `Nat`/`SignedInt` arithmetic before returning `StopResult::Never`. Wired into `pool/stop_fast.rs`.

4. **L5 — `LeafMatrix v2`: Edge-Factored Matrix Decision Diagram (`d0/edge_dd.rs`)**:
   - Grounded in `EVBDD` (Lai–Pedram–Vrudhula 1996), `MEDDLY` (Babar–Miner 2010), and `LIMDD` (Vinkhuijzen et al., *Quantum* 2023).
   - Preserves `LeafMatrix` v1 and `LeafMatrixHash` bit-identically for `rel <= 8`, while factoring elementary sparse D0 row-transfer operators onto diagram edges so `k = 11..=64` independent additive guards (which exhaust `MAX_BDD_NODES = 2048` at `k = 11` in v1) compile into `<= k + 1` nodes and `1` single `Terminal`. Wired as canonical `quotient_hash` fallback in `inspect.rs`.

5. **L1 — Division-Free Berkowitz & Periodic Rational Spectrum (`l0/rational_spectrum.rs`)**:
   - Grounded in Berkowitz (1984) and Kincaid, Breck, Cyphert & Reps (POPL 2019).
   - Computes exact `chi_M(lambda) in Z[lambda]` without divisions, extracts exact cyclotomic orders `Phi_d(lambda)` (`d in {2..24}`), negative integer roots, and scaled binomials to find exact periodic torsion `p`, and lifts unit-root-torsion matrices `M` to unipotent `M^p` in `d0/power.rs` (`try_eval_cyclotomic_power`) for `O(W^3)` resolution up to `T = 2^512`.

6. **L4 — Exact Zero-Float Order `d <= 5` C-Finite Positivity & First-Zero Solver (`l0/cfinite_positivity.rs`)**:
   - Grounded in Ouaknine & Worrell (SODA 2014 / ICALP 2014 / J. ACM 2015).
   - Extends `l0/algebraic_ring.rs` (`d = 2`) to arbitrary integer C-finite recurrences of order `1..=5` using exact primitive Sturm chains over dyadic intervals `[a / 2^s, b / 2^s]`, exact Vieta/Rouché subdominant modulus certification, exact residue intervals `A(rho) / P'(rho)`, and explicit dominance thresholds `N_0` with zero floats and zero false `Never`.

---

## 2. Verification Summary (`v1.2.1`)

- All six engines verified via `crates/blind-core/tests/wave27_v121_blocks12.rs` with literal differential parity and zero false `StopResult::Never`.
- Full Rust workspace (`--release`), `wasm32-unknown-unknown`, `ruff`, `cargo fmt`, `clippy -D warnings`, Python PyO3 + `BLIND_FORCE_CTYPES=1` parity, and `< 1,000` LOC ceiling verified.
- Updated 32-bit / 64-bit census and benchmark deltas recorded in [`docs/BENCHMARKS.md`](../BENCHMARKS.md).
