# Documented Dead Ends (`DEAD_ENDS.md`)

This log records approaches that looked promising during `Blind-TIPL` development, hit a concrete mathematical or engineering wall, and were deliberately closed or pruned. Future contributors and AI agents should read this file before re-proposing any of these directions.

---

### 1. Competing in External Verification Benchmarks on Synthetic Instances (`CHC-COMP`, `TermCOMP`, `Ehrhart B_4`)

- **Attempt:** Package hand-crafted loops and small polytopes (`Birkhoff B_4`, large-constant countdown loops, single-variable non-zero loops) as head-to-head challenge suites claiming competitive parity with `z3 Spacer`, `TermCOMP`, and `Normaliz`/`LattE`.
- **Why it looked promising:** `Blind` solved those instances in milliseconds with standalone Lean 4 certificates, and `z3 Spacer` timed out on large-constant countdowns (`a = 100000, b = 100001`).
- **Why it failed (exact wall):** External review exposed three fatal flaws: (a) the large-constant PDR/IC3 pathology is trivial for 25-year-old octagonal domains (`b - a = 1`), (b) `prove_never` on one variable proves safety/invariance rather than `TermCOMP` non-termination (mislabelling terminating loops), and (c) `B_4` has only 24 vertices in a single symmetry orbit, whereas hard open Ehrhart cases begin at $B_9$–$B_{10}$.
- **Reproducible evidence:** All 25 synthetic challenge scripts (`benchmarks/challenges/`) and `33` wave logs were pruned in `v3.0.0`, and the remaining unrelated external competition satellites (`blind-bb`, `blind-circuit`, `blind-ehrhart`, `qdq_int8`) were pruned in `v3.2.0`; `Blind` now focuses exclusively on native TIPL counter machines, `blind-its`, and counter-machine frontends (`FRACTRAN -> MultiLocIts`) with Lean 4.37.0 proofs.
- **Condition to reopen:** Only if running unmodified official competition benchmark archives (`.smt2`/`.ari`/`.onnx`) end-to-end with exact competition semantics and independent scoring.

---

### 2. Whole-Emulator Signature Detection by PID / Syntax vs. Compositional Inside-Out Acceleration

- **Attempt:** Detect full compiled interpreters or large high-level algorithms (e.g., an L0 self-interpreter or prime-stack machine) by recognizing whole-program PIDs or rigid macro-signatures to dispatch straight to a native Rust implementation.
- **Why it looked promising:** A direct native shortcut on a known universal interpreter PID would yield instant multi-order-of-magnitude speedups on showcase scripts.
- **Why it failed (exact wall):** Whole-program signature matching is brittle under trivial variable permutations, auxiliary registers, or guard reorderings, yielding near-zero coverage on unseen programs and degenerating into an unmaintainable lookup table of special-case PIDs.
- **Reproducible evidence:** Compositional inside-out recognizers operating on canonical `RegionIr` idioms (`IteratedDiv`, `IteratedMul`, `ValP`, `PisanoDoubling`, `CountdownTimerClosedL0`, `l1_reduce`) generalized across millions of unseen PIDs — collapsing `GeneralHierarchical` by `100%` on `1..=10M` canonical PIDs and evaluating `val_p(5 * 2^2000, 2)` in microseconds (`tests/test_universal_bct_and_l1.py`, `tests/test_pool_compact_and_pisano.py`).
- **Condition to reopen:** Only via semantic equivalence proving (e.g., bisimulation or verified rewrite rules on canonical `RegionIr`), never via hardcoded PID allowlists.

---

### 3. Inferring Formal Universality Lower Bounds from Sampled Censuses & Conflating Infinite In-Degree with `Past Age = InfiniteRay`

- **Attempt:** (a) Report a proven lower bound `(32, 785]` for minimal universal `L0` programs based on 32-bit sampled census sweeps over fixed seeds; (b) classify any state with infinitely many predecessors in `Past Age` as `InfiniteRay` (infinite backward depth).
- **Why it looked promising:** Sampling 9M+ 32-bit PIDs found zero surviving undecidable candidates, and in many simple loops an unbounded predecessor ray coincides with arbitrarily long histories.
- **Why it failed (exact wall):** (a) Testing a finite sample of PIDs on fixed inputs provides empirical evidence, not a mathematical proof of non-universality over all inputs; (b) `L0 PID 775` implements $P(a, b) = (b, 0)$, so $P^2(a, b) = (0, 0)$ — state $(1, 0)$ has infinitely many parents $(a, 1)$ yet zero grandparents, so its exact backward age is `1`, not `InfiniteRay`.
- **Reproducible evidence:** Fixed in `v2.4.1` (`tests/test_past_and_cts_fixes.py`: `PID 775` at `(1, 0)` returns `ExactFinite(1)`); formal universality lower bounds now rely exclusively on Lean 4 kernel theorems (`export_two_op_decidable_lean4()` proving $k \ge 3$ across all `771 / 771` irreducible `k = 2` primes).
- **Condition to reopen:** Lower bounds above $k \ge 3$ require an exhaustive, input-universal formal proof in Lean 4 covering every irreducible equivalence class of the target size.
