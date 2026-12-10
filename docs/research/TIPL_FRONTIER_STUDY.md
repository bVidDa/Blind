# Empirical Frontier Study of TIPL (`pid-tree-v1`) on Blind v1.3.0

**Engine:** Blind v1.3.0 (`pid-tree-v1`, PyO3 `_core` + AVX2 SIMD census)  
**Reproducibility:** `PYTHONPATH=python python scripts/tipl_frontier_study.py` (~13.5 s end-to-end)  
**Machine-Readable Dataset:** [`docs/research/tipl_frontier_data.json`](tipl_frontier_data.json)  
**Generator Script:** [`scripts/tipl_frontier_study.py`](../../scripts/tipl_frontier_study.py)

---

## Executive Summary

Four concrete, falsifiable empirical and mathematical findings emerge from scanning up to $10^7$ flat TIPL programs on Blind v1.3.0:

1. **Periodic Table of Irreducible Atoms (`1..=50,000` in L0 and D0):** Across 100,000 inspected programs (`50,000` L0 + `50,000` D0), `Pool.inspect` deduplicates the entire connected single-component non-trivial universe (`width <= 5`, excluding `Zero`/`TrivialNoOp`) to exactly **487** distinct irreducible quotient classes (**408** in L0, **121** in D0, **42** shared across L0 ∩ D0). Exact Ehrhart `cone_densities` reveals non-trivial rational phase volumes including `1/2 + 1/2`, `1/6 + 5/6`, and `1/4 + 1/4 + 1/4 + 1/4`.
2. **The TIPL Independence Frontier (`1..=10,000,000` L0):** An AVX2 SIMD sweep of $10^7$ L0 programs (217.4 ms multi-threaded at 46.0M PIDs/s; 1,624.1 ms single-threaded) isolates **56,966** frontier PIDs and **368** exact `GeneralL0` residual programs (every one quotient-distinct). The smallest residual specimen in the entire $1..10^7$ universe is **PID `1223239`** (`width=3, ops=3`, unguarded):
   $$T(a, b, c) = \bigl((c - b)^+,\; (b - c)^+,\; a + \min(b, c)\bigr), \qquad x_0 + x_2 = a + c \text{ conserved.}$$
   For $b \ge c > 0$, register $x_2$ reaches $0$ **if and only if $(a + c) \mid (b - c)$** (verified 576/576 = 100.0% on a grid), proving that the minimal TIPL independence barrier is a **non-semilinear Euclidean divisibility predicate** that defeats Support, Farkas, Mod-$m$, GuardLock, Octagon (for $b > c$), Grading, and finite ConeUnroll.
   - *Thread-Parity Audit Finding:* Single-threaded `simd_census_l0(..., threads=1)` and per-PID exact `census()` both yield **368** `GeneralL0` and **1,995** `ConeClosedL0`, whereas default multi-threaded `simd_census_l0` reports **360** `GeneralL0` and **2,003** `ConeClosedL0` (an 8-PID shift between `ConeClosedL0` and `GeneralL0` while emitting the identical 56,966 `frontier_pids` and identical minimal specimens).
3. **Algorithmic Probability & Simplicity Bias (`L0 1..=10,000`):** Syntactically, `pid-tree-v1` is 100% bijective (`10,000 / 10,000` distinct `ir_hash`), while semantic `quotient_hash` collapses dead-at-cut aliases to **9,100** distinct classes (91.0%). Under the Kraft-exact Elias-gamma universal prior $\ell_\gamma(p) = 2\lfloor \log_2 p \rfloor + 1$, Levin's Coding Theorem holds sharply:
   $$-\log_2 m_\gamma(B) = 1.001704 \cdot \ell_\gamma(\min B) - 0.061392 \qquad (r = 0.997391,\; R^2 = 0.99479).$$
   Under uniform sampling $P_{\text{unif}}(B) = |B|/10^4$, redundancy concentrates in two discrete dead-at-cut waves at `bit_len = 4` (`max_size = 23`) and `bit_len = 9` (`max_size = 55`, PID `409`), followed by monotone envelope decay across `bit_len = 11..14`.
4. **Exact Halting Measure $\Omega_{\text{TIPL}}^{\text{L0}}$ & Symmetry-Breaking Transition (`L0 1..=3,000`):** Every single halting query in `1..=3,000` (3,000 `stop_var=0` queries and 17,830 all-variable queries, horizon $H = 10^4$) achieves **100.00% proof-certified completeness (0 undecided)**. Under the exact Kraft-equality Elias-gamma measure ($\sum_{p=1}^{\infty} 2^{-\ell_\gamma(p)} = 1$, truncation tail $3.7467 \times 10^{-4}$):
   - Symmetric probe `[2, 2, ...]`, `stop_var=0`: **2,908** halt / **92** certified never $\implies \Omega_{\text{TIPL}}^{\text{L0}}([2,\dots,2]) \in [0.99960363,\; 0.99997830]$.
   - Breaking the diagonal tie by 1 unit (`[3, 2, ...]`, `stop_var=0`) triggers a massive phase transition via `FarkasDual` (+1,215 certificates): **1,679** halt / **1,321** certified never $\implies \Omega_{\text{TIPL}}^{\text{L0}}([3,2,\dots,2]) \in [0.75060642,\; 0.75098109]$.

---

## 1. Periodic Table of Irreducible Atoms (`1..=50,000`)

An **irreducible atom** is defined as a `quotient_hash` equivalence class whose `Pool.inspect` condensation DAG has a single strongly connected component spanning all variables (`len(components) == 1`, `len(components[0].vars) == width`), `width <= 5`, `growth_law != Zero`, and `engine_class != TrivialNoOp`.

### 1.1 Universe & Growth-Law Distribution

| Metric / GrowthLaw | Flat L0 (`1..50,000`) | Flat D0 (`1..50,000`) | Merged L0 ∪ D0 |
| :--- | ---: | ---: | ---: |
| Total unique `quotient_hash` | 45,598 | 32,615 | — |
| Single-component `width <= 5` (incl. `Zero`) | 409 | 124 | 490 |
| **Irreducible non-trivial atoms** | **408** | **121** | **487** (42 overlap) |
| `BoundedFinite` | 284 (69.6%) | 0 (0.0%) | 284 (58.3%) |
| `Constant` | 25 (6.1%) | 77 (63.6%) | 82 (16.8%) |
| `Unknown` (non-D0 L0 resource loops / sync pairs) | 76 (18.6%) | 0 (0.0%) | 76 (15.6%) |
| `Affine` | 14 (3.4%) | 28 (23.1%) | 29 (6.0%) |
| `Polynomial(2)` | 9 (2.2%) | 16 (13.2%) | 16 (3.3%) |

**Structural observation:** In `D0` (`1..50,000`), all 121 non-trivial single-component atoms belong to `GuardFlowD0` (`PureD0` contributes only 1 single-component atom, the trivial `Zero` drain `x0 -> 0`, because unguarded multi-variable `PureD0` chains zero intermediate sources at the pass cut, creating upstream `Zero` SCCs; e.g., D0 PID `33034` has an `Exponential` SCC `{0}` fed by two `Zero` SCCs `{1}, {2}`). In `L0`, 48 atoms are `GuardFlowD0` (42 overlapping with D0 `1..50,000` via dead-delta pruning, e.g., `L0 1335` ≡ `D0 425`) and 360 are genuinely `FlatL0` (`156 NonrenewableL0`, `128 FiniteSupplyL0`, `69 ResourceLoopDeltaClosed`, `6 SynchronizedPairL0`, `1 ResourceLoopAutonomousD0`).

### 1.2 Top 15 Canonical Irreducible Atoms

Selected deterministically: Tier 1 picks the highest-multiplicity (tie-break: minimal L0 PID) canonical atom from every distinct `(GrowthLaw, EngineClass)` group; Tier 2 fills to 15 by descending total multiplicity across L0+D0.

| # | L0 PID | D0 PID | Space | Mult (L0+D0) | $w$ | GrowthLaw | EngineClass | Decoded TIPL Tree | Ehrhart `cone_densities` (`sv=0`) |
| ---: | ---: | ---: | :--- | ---: | ---: | :--- | :--- | :--- | :--- |
| 1 | 1425 | 362 | L0+D0 | 10 (2+8) | 2 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> 0; x0 -> x1` | `Lin 1/1`, never `0/1` |
| 2 | 1335 | 425 | L0+D0 | 6 (2+4) | 2 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> 0; (x0,x1) -> 0` | `Lin 1/1`, never `0/1` |
| 3 | 38271 | 5285 | L0+D0 | 5 (2+3) | 2 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> 0; (x0,x1) -> 0; x0 -> 0` | `Lin 1/1`, never `0/1` |
| 4 | 4617 | 1490 | L0+D0 | 4 (3+1) | 3 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> x2; (x1,x2) [if x0>0] -> 0` | `Lin 1/1`, never `0/1` |
| 5 | 3303 | 833 | L0+D0 | 3 (1+2) | 3 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> x2; x1 [if x2>0] -> 0` | `Lin 1/1`, never `0/1` |
| 6 | 3699 | 932 | L0+D0 | 3 (1+2) | 3 | `Constant` | `GuardFlowD0` | `x0 [if x1>0] -> x2; x2 -> x1` | `Lin 1/1`, never `0/1` |
| 7 | 5029 | 1264 | L0+D0 | 3 (1+2) | 3 | `Constant` | `GuardFlowD0` | `x0 -> x1; x2 [if x1>0] -> x0` | `Lin 1/1`, never `0/1` |
| 8 | 5747 | 1443 | L0+D0 | 3 (1+2) | 3 | `Affine` | `GuardFlowD0` | `x0 [if x1>0,x2>0] -> 0; x0 -> x1,x2` | `Lin 1/1`, never `0/1` |
| 9 | 21831 | — | L0 | 3 (3+0) | 4 | `Affine` | `GuardFlowD0` | `x0 [if x1>0] -> x2,x3; (x1,x2) [if x0>0,x3>0] -> 0` | `Lin 1/1`, never `0/1` |
| 10 | 18969 | 4751 | L0+D0 | 2 (1+1) | 4 | `Polynomial(2)` | `GuardFlowD0` | `x0 [if x1>0] -> x2,x3; x2 [if x3>0] -> x1` | `Lin 1/1`, never `0/1` |
| 11 | 2 | — | L0 | 1 (1+0) | 2 | `BoundedFinite` | `NonrenewableL0` | `(x0,x1) -> 0` | `Lin 1/2 + Lin 1/2`, **never `1/2`** |
| 12 | 1424 | — | L0 | 1 (1+0) | 2 | `BoundedFinite` | `FiniteSupplyL0` | `(x0,x1) -> 0; x0 -> x1` | `Lin 1/2 + Lin 1/2`, never `0/1` |
| 13 | 1771 | — | L0 | 1 (1+0) | 3 | `Unknown` | `ResourceLoopDeltaClosed` | `x0 -> x1; (x1,x2) -> x0` | **`Trans 1/6 + Lin 5/6`**, never `0/1` |
| 14 | 4693 | — | L0 | 1 (1+0) | 3 | `Unknown` | `SynchronizedPairL0` | `x0 -> x1,x2; (x1,x2) -> x0` | `Lin 1/2 + Lin 1/2`, **never `1/1`** |
| 15 | 40633 | — | L0 | 1 (1+0) | 3 | `Unknown` | `ResourceLoopAutonomousD0` | `x0 -> x1; x1 -> x0; (x0,x2) -> 0` | **`Lin 1/6 + Lin 5/6`**, **never `5/6`** |

Note how `L0 1335` (`x0 [if x1>0] -> 0; (x0,x1) -> 0`) and `D0 425` (`x0 [if x1>0] -> 0; x1 [if x0>0] -> 0`) collapse to the exact same `quotient_hash`: in `L0 1335`, if `x1 > 0` op 0 zeroes `x0` making the delta `(x0,x1)` dead, and if `x1 = 0` the delta is already dead.

---

## 2. The TIPL Independence Frontier (`1..=10,000,000`)

### 2.1 10-Million SIMD Census & Thread-Parity Audit

| Engine Class | Exact (`threads=1` & single-PID) | Multi-thread (`simd_census_l0`) | Share of $10^7$ |
| :--- | ---: | ---: | ---: |
| `NonrenewableL0` | 4,321,408 | 4,321,408 | 43.2141% |
| `FiniteSupplyL0` | 3,268,272 | 3,268,272 | 32.6827% |
| `GuardFlowD0` | 1,415,251 | 1,415,251 | 14.1525% |
| `ResourceLoopDeltaClosed` | 661,218 | 661,218 | 6.6122% |
| `PureD0Unguarded` | 241,833 | 241,833 | 2.4183% |
| `ResourceLoopAutonomousD0` | 35,052 | 35,052 | 0.3505% |
| `PostPass1PrefixL0` *(frontier)* | 23,456 | 23,456 | 0.2346% |
| `SynchronizedPairL0` *(frontier)* | 21,849 | 21,849 | 0.2185% |
| `GradedKerFaceL0` *(frontier)* | 9,285 | 9,285 | 0.0929% |
| `ConeClosedL0` *(frontier)* | **1,995** | **2,003** | 0.0200% |
| **`GeneralL0`** *(frontier)* | **368** | **360** | **0.0037%** |
| `OuterD0QuotientL0` *(frontier)* | 13 | 13 | 0.0001% |
| **Total Frontier PIDs** | **56,966** | **56,966** | **0.5697%** |

*Audit Note:* In fresh processes, `simd_census_l0(1, 10_000_000, threads=1)` yields `GeneralL0 = 368`, `ConeClosedL0 = 1,995`, matching per-PID exact `census(pid, 1, L0)` on all 56,966 frontier PIDs (368/368 exact). Default multi-threaded execution shifts exactly 8 PIDs from `GeneralL0` to `ConeClosedL0` (likely via thread-local Fourier-Motzkin budget / cone cache state), while returning the identical 56,966 `frontier_pids` and identical smallest specimens. All 368 exact `GeneralL0` PIDs have distinct `quotient_hash` values.

### 2.2 The 6 Smallest `GeneralL0` Specimens in `1..=10,000,000`

All 6 specimens return `cone_densities = None`, have 3 instructions (`op_count = 3`), and have `GrowthLaw = Unknown`.

| Rank | PID | $w$ | Decoded TIPL Tree | Grading $w^\top$ | Dynamics & Unproven `Never` Witness |
| ---: | ---: | ---: | :--- | :--- | :--- |
| 1 | **1223239** | 3 | `x0 -> x1,x2; x2 -> x0; (x0,x1) -> x2` | `[1,0,1]` | **Euclidean division** (`x2=0` iff `(a+c)\|(b-c)`). On `[1,3,2]`, `x2` never halts (`2->3->1->2->1...`), `prove_never = None`. |
| 2 | **1246567** | 4 | `x0 -> x1,x2; x2 -> x0; (x0,x1) -> x2,x3` | `[1,0,1]` | Conservative extension of `1223239` with `WriteOnlySink` `x3` (`NoReachableConsumer`). |
| 3 | **1502851** | 3 | `x0 -> x1,x2; x1 -> x0; (x0,x2) -> x1` | `[1,1,0]` | Exact `x1<->x2` isomorph of `1223239`. On `[1,2,3]` (`x1`) and `[1,11,3]` (`x0,x1`), `fz = never`, `prove_never = None`. |
| 4 | **1526179** | 4 | `x0 -> x1,x2; x1 -> x0; (x0,x2) -> x1,x3` | `[1,1,0]` | `WriteOnlySink` extension of `1502851` (`x1<->x2` isomorph of `1246567`). |
| 5 | **1741759** | 4 | `x0 -> x1; (x1,x2) -> x0,x3; x3 -> x0,x2` | `[0,0,1,1]` | **Exp-to-linear transition**: `x3->0` at $t=1$, `x2` locks to $c'=c+d$; doubles `x0` while `x0+x1<c'`, then saturates at `x0=2c'=2(c+d)` and grows `x1 += c'=c+d`. |
| 6 | **1908943** | 4 | `x0 -> x1; (x1,x2) -> x0,x3; x3 [if x1>0] -> x2` | `[1,1,1,1]` | **Minimal guarded `GeneralL0`**: fixed point on `[1,11,3,2]` (`[5,7,5,0]`), period 2 on `[2,2,2,2]`, period 3 on `[1,2,3,4]`, period **35** on `[1,2,100,3]` (`x0,x2` never halt, `prove_never = None`), period **335** on `[1,2,1000,3]`. |

### 2.3 Mathematical Anatomy of the Minimal Specimen (`PID 1223239`)

Evaluating the 3 instructions of `PID 1223239` on $(a, b, c) \in \mathbb{N}^3$:
1. `x0 -> x1, x2`: $(0,\; b + a,\; c + a)$
2. `x2 -> x0`: $(c + a,\; b + a,\; 0)$
3. `(x0, x1) -> x2`: with $m = \min(c+a, b+a) = a + \min(b, c)$,
$$T(a, b, c) = \bigl((c - b)^+,\; (b - c)^+,\; a + \min(b, c)\bigr).$$

**Theorem (Exact Divisibility Barrier for PID `1223239`).** *Let $(a, b, c) \in \mathbb{N}^3$ with $b \ge c > 0$ (so $x_2(0) = c > 0$ and $s = a + c > 0$), and write $b - c = q s + r$ with $q \in \mathbb{N}$ and $0 \le r < s$. Then:*
1. *$x_0(t) + x_2(t) = s$ is strictly invariant for all $t \ge 0$.*
2. *For $1 \le t \le q + 1$, $T^t(a, b, c) = (0,\; (b - c) - (t - 1)s,\; s)$, executing Euclidean subtraction.*
3. *At $t = q + 2$, the trajectory locks into the period-2 involution $(s - r, 0, r) \leftrightarrow (r, 0, s - r)$.*
4. *Consequently, $\exists t \ge 0,\; x_2(t) = 0 \iff r = 0 \iff (a + c) \mid (b - c)$, with exact first-zero step $t^* = 2 + (b - c)/(a + c)$.*

*Empirical Verification:* Exhaustively checked on all $6 \times 6 \times 16 = 576$ states $(a, b, c) \in [1..6] \times [c..c+15] \times [1..6]$: **576 / 576 = 100.0%** exact match on both halting truth value and exact step $t^*$.

**Why PID `1223239` defeats all 7 current Blind axiom families:**

| Axiom Family | Why It Fails on PID `1223239` (e.g., `init = [1, 3, 2]`, `sv = 2`) |
| :--- | :--- |
| **Support (`NoReachableConsumer`)** | All 3 variables form one SCC; `x2 -> x0` consumes `x2` on every pass. |
| **Farkas Dual (continuous VASS)** | In the rational relaxation, mass transfers freely along the involution $x_0 \leftrightarrow x_2$, so no separating hyperplane $y^\top x > 0$ excludes the face $x_2 = 0$. |
| **Modular Invariant (`Mod-m`)** | Along `[1,3,2] -> [0,1,3] -> [2,0,1] -> [1,0,2] -> ...`, $x_2$ takes consecutive values $\{1, 2, 3\}$, so $\gcd$ of step differences is $1$ (no modulus $m \ge 2$ excludes $0$). |
| **Recurrent Guard Lock (`GuardLock`)** | The program is completely unguarded (`nguard = 0` on all 3 ops). |
| **Octagon Invariant (DBM)** | Succeeds when $b < c$ (e.g. `[1,2,3]` enters `(1,0,3)<->(3,0,1)` immediately with `transient_steps=0`), but fails when $b > c$ (`[1,3,2]`) because during Euclidean descent $x_0 = 0$ and $x_2 = s$, and the post-descent minimum $r = (b-c) \bmod (a+c)$ is a non-octagonal quadratic remainder. |
| **Lyapunov Grading (`GradedKerFaceL0`)** | Grading vector $w = [1, 0, 1]$ gives exact conservation $w^\top x' = w^\top x$ ($\Delta = 0$), not a strict descent to a D0 kernel face; meanwhile $\Phi = x_0 + x_1 + x_2$ has $\Delta \Phi = -\min(b,c) = 0$ on the entire $x_1 = 0$ face where the delta remains live. |
| **Finite Cone Unrolling (`ConeClosedL0`)** | Inside the cone $x_0 = 0, x_1 \ge x_2 > 0$, the affine update $(0, x_1, x_2) \mapsto (0, x_1 - x_2, x_2)$ has unbounded dwell time $q = \lfloor x_1 / x_2 \rfloor$, violating finite-depth cone closure (`cone_densities = None`). |

---

## 3. Algorithmic Probability: Simplicity Bias & Halting Measure $\Omega_{\text{TIPL}}^{\text{L0}}$

### 3.1 Simplicity Bias & Levin's Coding Theorem (`L0 1..=10,000`)

Over `L0 1..=10,000`, all `10,000` programs have distinct `ir_hash` (`10,000 / 10,000`), while `quotient_hash` partitions them into **9,100** distinct semantic classes (`distinct_semantic_ratio = 0.91`). For each cluster $B$, we measure both:
- Uniform neutral-network probability $P_{\text{unif}}(B) = |B| / 10000$, and
- Kraft-exact Elias-gamma Solomonoff measure $m_\gamma(B) = Z^{-1} \sum_{p \in B} 2^{-\ell_\gamma(p)}$, where $\ell_\gamma(p) = 2\lfloor \log_2 p \rfloor + 1$ and $Z = \sum_{p=1}^{10000} 2^{-\ell_\gamma(p)} = 0.99990717$.

| `bit_len(min_pid)` | Clusters | Total PIDs | Max Size | Mean Size | $\min(-\log_2 P_{\text{unif}})$ | Mean $-\log_2 P_{\text{unif}}$ | $\min(-\log_2 m_\gamma)$ | Mean $-\log_2 m_\gamma$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 2 | 2.000 | 12.2877 | 12.2877 | 0.9998 | 0.9998 |
| 2 | 2 | 5 | 4 | 2.500 | 11.2877 | 12.2877 | 2.9998 | 2.9998 |
| 3 | 4 | 15 | 7 | 3.750 | 10.4804 | 11.9396 | 4.9994 | 4.9997 |
| 4 | 8 | 60 | **23** | **7.500** | **8.7642** | **11.4607** | 6.9979 | 6.9995 |
| 5 | 16 | 46 | 11 | 2.875 | 9.8283 | 12.3287 | 8.9970 | 8.9993 |
| 6 | 32 | 44 | 6 | 1.375 | 10.7027 | 13.0507 | 10.9991 | 10.9998 |
| 7 | 64 | 69 | 2 | 1.078 | 12.2877 | 13.2096 | 12.9984 | 12.9998 |
| 8 | 128 | 134 | 2 | 1.047 | 12.2877 | 13.2408 | 14.9984 | 14.9998 |
| 9 | 236 | 457 | **55** | **1.936** | **7.5064** | 13.1257 | 14.6390 | 16.9255 |
| 10 | 477 | 514 | 13 | 1.078 | 9.5873 | 13.2502 | 16.4149 | 18.9794 |
| 11 | 892 | 1,039 | 26 | 1.165 | 8.5873 | 13.2352 | 17.6779 | 20.9672 |
| 12 | 1,859 | 2,052 | 26 | 1.104 | 8.5873 | 13.2496 | 19.1172 | 22.9729 |
| 13 | 3,724 | 3,882 | 16 | 1.042 | 9.2877 | 13.2669 | 21.5080 | 24.9813 |
| 14 | 1,657 | 1,681 | 8 | 1.015 | 10.2877 | 13.2792 | 23.9998 | 26.9913 |

- **Levin Coding Theorem OLS (`-log2 m_gamma` vs `elias_len(min_pid)`):** slope = **1.001704**, intercept = **-0.061392**, Pearson $r = \mathbf{0.997391}$ ($R^2 = 0.99479$). Against `bit_len(min_pid)`: slope = **2.003409** (matching the exact Elias-gamma factor $2$).
- **Neutral-Network Mechanism (`P_unif`):** Because `pid-tree-v1` is canonical and syntactically bijective, global uniform correlation is modest ($r = 0.1362$), and semantic degeneracy arises specifically from **dead-at-cut op pruning**: the largest cluster (`min_pid = 409`, `bit_len = 9`, `size = 55`) is `x0 -> x1,x2; (x0,x3) [if x4>0] -> 0`, where op 0 zeroes `x0` so all 55 width-5 second instructions reading `x0` collapse to the identical live `PureD0` quotient.

### 3.2 Exact Verified Halting Measure $\Omega_{\text{TIPL}}^{\text{L0}}$ (`L0 1..=3,000`, $H = 10,000$)

Using the Kraft-equality Elias-gamma prior ($\sum_{p=1}^{\infty} 2^{-\ell_\gamma(p)} = 1$, exact tail $\sum_{p>3000} 2^{-\ell_\gamma(p)} = 0.00037467$):

| Regime (`L0 1..=3,000`) | Queries | Static Mortal / Immortal / Cond | Halted (Exact) | Never (Static + `prove_never`) | Undecided | Certified Completeness | Elias-Gamma $\Omega_{\text{TIPL}}^{\text{L0}}$ Bounds |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | :--- |
| **Canonical `[2,2,...]`, `sv=0`** | 3,000 | 566 / 14 / 2,420 | **2,908** (96.93%) | **92** (14 + 78) | **0** | **100.00%** | **`[0.99960363, 0.99997830]`** |
| **Tie-broken `[3,2,...]`, `sv=0`** | 3,000 | 566 / 14 / 2,420 | **1,679** (55.97%) | **1,321** (14 + 1,307) | **0** | **100.00%** | **`[0.75060642, 0.75098109]`** |
| **All variables `[2,2,...]`** | 17,830 | 1,137 / 9,954 / 6,739 | **6,758** (37.90%) | **11,072** (9,954 + 1,118) | **0** | **100.00%** | *(multi-var ensemble)* |

**Key Findings:**
1. **Zero Proof Gap on `1..=3,000`:** Across all 3,000 programs (and all 17,830 `(pid, var)` queries), Blind achieves **0 undecided** and **0 uncertified solver-only `never`** outcomes. Every halting program on `[2, 2, ...]` halts in $\le 2$ steps (`2,850` at step 1, `58` at step 2; `max_halt_step = 2` at PID `775`).
2. **Proof Axiom Breakdown:** On `[2, 2, ...]` (`sv=0`), non-static `never` proofs come from **74 `RecurrentGuardLock`** + **4 `OctagonInvariant`** (PIDs `2761`, `2797`, `2869`, `2905`). On `[3, 2, ...]` (`sv=0`), breaking the diagonal tie `x0 == x1` on 2-source deltas activates **1,215 `FarkasDual`** certificates (+88 `RecurrentGuardLock` + 4 `OctagonInvariant`), cutting $\Omega_{\text{TIPL}}^{\text{L0}}$ by **0.2490** (driven by `PID 2`: `(x0,x1) -> 0` carrying $1/8 = 0.125$ of total Elias-gamma weight, plus its 2-op descendants!).
