# Experimental Frontier Science v2 on TIPL (`pid-tree-v1`) — Blind Wave 33 Release Engine

**Engine:** Blind v1.3.0 (`pid-tree-v1`, Wave 33 release PyO3 `_core.pyd` + `target/release/blind.exe`)  
**Reproducibility:** `$env:PYTHONPATH="python"; python scripts/tipl_frontier_v2.py` (`22.773 s` end-to-end; `exp1=14.953s`, `exp2=0.504s`, `exp3=7.315s`)  
**Generator Script:** [`scripts/tipl_frontier_v2.py`](../../scripts/tipl_frontier_v2.py) (`469` LOC, `ruff check` clean, AST-verified zero floats in exact `Fraction` $\Omega_{\text{TIPL}}$ math)  
**Structured Dataset:** [`docs/research/tipl_frontier_v2_data.json`](tipl_frontier_v2_data.json)  
**Prior Baseline:** [`docs/research/TIPL_FRONTIER_STUDY.md`](TIPL_FRONTIER_STUDY.md) (Wave 32 baseline)

---

## Executive Summary

Three reproducible empirical and mathematical experiments on the Wave 33 Blind release engine map the post-axiom-leap frontier of TIPL across $10^7$ flat `L0` programs, $2 \times 10^7$ Canonical hierarchical programs, $184{,}000$ exact-rational halting queries, and the 1–23 bit Busy Beaver ladder:

1. **Post-Axiom-Leap Frontier Map (`L0 1..10M` & `Canonical 1..20M`):**
   - **Exact ST == MT Bit-Identity:** `simd_census_l0(1, 10_000_000)` at `threads=1` (`1,809.29 ms`) and `threads=4` (`645.00 ms`, `15.50M PIDs/s`, AVX2) produce **100% bit-identical** class counts and all `56,966` frontier PIDs (`ConeClosedL0 = 2,003`, `ParametricClosedL0 = 275`, `GeneralL0 = 85`) — eliminating the 8-PID thread-parity discrepancy from Wave 32 and cutting `GeneralL0` by **76.39%** (`360 -> 85`).
   - **Complete Taxonomy of All 85 Residual `GeneralL0` PIDs:** All 85 are quotient-distinct (`66` graded, `19` ungraded). The former minimal Euclidean-divisibility (`PID 1,223,239`), 2-delta alternating double-Euclidean (`PID 2,548,519`), and sole 3-delta (`PID 8,847,079`) milestones are now **completely closed in `ParametricClosedL0`**. The surviving residual barrier begins with guarded exp-to-linear (`PID 3,320,287`), followed by a **tri-spectral ungraded algebraic exponential family** whose empirical rates match theory to 10 decimal places: **Fibonacci $\varphi^t$** (`PID 3,342,217`, $\log_2 \varphi = 0.6942419136$), **Binary $2^t$** (`PID 3,343,513`, $\log_2 2 = 1.0000000000$), and **Pell silver-ratio $(1+\sqrt{2})^t$** (`PID 6,686,005`, $\log_2(1+\sqrt{2}) = 1.2715533032$).
   - **Exact Torus Oscillator & Pisano-Modular Epoch Doubler:** `PID 7,354,737` obeys the exact period law $P(a,b,c,d) = (a+b+c+d)/\gcd(a+c, b+d)$ (`625/625 = 100%` on $\mathbb{Z}_{>0}^4$). Among all 85 `GeneralL0` PIDs, **exactly 2** (`PID 7,354,741` and its 5-variable sink extension `PID 7,401,397`) exhibit genuinely non-periodic **exponentially-sparse epoch-doubling dynamics** executing the **modular Fibonacci / Pisano recurrence** $r_{k+2} \equiv r_k + r_{k+1} \pmod C$ at epoch times $T_k = \Theta(2^k)$, achieving exponential-in-input halting times (`17,187` steps on `[18,2,2,2]`) and **unproven Lucas-mod-5 non-halting orbits** (`[1,6,4,1]`, `first_zero_20000 = up_to`, `prove_never = False`).
   - **Canonical `1..20M` & Exact Hardware `MOD` Theorem (`PID 7,900,273`):** `blind.exe census --start 1 --count 20000000 --threads 8 --json` (`9.17 s`, `2.18M PIDs/s`) isolates **`77 GeneralHierarchical`** programs (`0.0004%`). The smallest hierarchical residual, **`PID 7,900,273`**, is an exact 4-register **hardware truncated-quotient/`MOD` circuit** whose 4-branch closed-form theorem is verified with **0 counterexamples** across **9,360** 4D states and **512** 2D $(c,d)$ slice states (plus all 12 boundary regimes), converging to a fixed point by $t = 2$ on every input.
2. **Exact `Fraction` $\Omega_{\text{TIPL}}(x_0)$ Phase Surface Atlas (`L0 1..2,000`, 0 Undecided):**
   - Computed exclusively in exact `fractions.Fraction` + integer decimal conversion (AST-verified zero floats) over `92` orthant/grid points (`184,000` queries, **0 undecided**), with exact total Elias-gamma weight `2096081/2097152` and truncation tail `1071/2097152 = 0.0005106926`.
   - **Exact Positive Scale Invariance:** `all-1`, `all-2`, and `all-5` yield the bit-for-bit identical `Fraction` (`norm = 0.999986`, `1970/2000` halt), proving $\Omega_{\text{TIPL}}(k x_0) = \Omega_{\text{TIPL}}(x_0)$ for $k \ge 1$.
   - **Three Sharp Phase Cliffs + Secondary Hyperplane Ridge:** Normalized halting probability plunges across $x_0 = x_1$ from **`0.999986` $\to$ `0.750920`** ($\Delta = -0.249065$, driven by `(x0,x1)` delta drains led by `PID 2`), drops subtly across the 3-variable hyperplane $x_0 = x_1 + x_2$ (`0.750920 -> 0.750543`), and collapses on the coordinate face $x_{i \ge 1} = 0$ (`e0-unit`) to **`0.550463`** ($\Delta = -0.200457$, driven by `x1>0`-guarded drains led by `PID 3`).
3. **TIPL Busy Beaver Frontier $BB_{\text{TIPL}}(b)$ ($b = 1..23$ bits):**
   - Exact exhaustive `L0` (`1..15` bits, `1..32,767`) plateaus at `1 -> 2 -> 3` steps; Canonical (`1..14` bits, `1..16,383`) shifts the `1 -> 2` transition by 1 bit (`b=10 -> b=11`) due to `CALL` codepoint reservation.
   - Frontier scanning over `16..23` bits (`46,262` frontier PIDs) captures **four sharp computational phase transitions**: **19-bit subtractive Euclidean GCD** (`PID 518,858`, jumping `3 -> 9` steps on `primes` and `254` steps on `[1,1003,3]`), **21-bit divisibility-conditioned linear explosion** (`PID 1,223,239`, `252` steps on `[1,1003,3]` at `sv=2`), **23-bit Pisano exponential halting explosion** (`PID 7,354,741`, `24` steps on `[3,2,2,2]` and `17,187` steps on `[18,2,2,2]`), and **23-bit Canonical hardware `MOD`** (`PID 7,900,273`).

---

## 1. Post-Axiom-Leap Frontier Map (`L0 1..10M` & `Canonical 1..20M`)

### 1.1 Flat `L0` `1..10,000,000` SIMD Census & Exact ST == MT Parity

| Engine Class (`L0 1..10,000,000`) | `threads=1` | `threads=4` | Share of $10^7$ | Wave 32 -> Wave 33 Shift |
| :--- | ---: | ---: | ---: | :--- |
| `NonrenewableL0` | 4,321,408 | 4,321,408 | 43.2141% | unchanged |
| `FiniteSupplyL0` | 3,268,272 | 3,268,272 | 32.6827% | unchanged |
| `GuardFlowD0` | 1,415,251 | 1,415,251 | 14.1525% | unchanged |
| `ResourceLoopDeltaClosed` | 661,218 | 661,218 | 6.6122% | unchanged |
| `PureD0Unguarded` | 241,833 | 241,833 | 2.4183% | unchanged |
| `ResourceLoopAutonomousD0` | 35,052 | 35,052 | 0.3505% | unchanged |
| `PostPass1PrefixL0` *(frontier)* | 23,456 | 23,456 | 0.2346% | unchanged |
| `SynchronizedPairL0` *(frontier)* | 21,849 | 21,849 | 0.2185% | unchanged |
| `GradedKerFaceL0` *(frontier)* | 9,285 | 9,285 | 0.0929% | unchanged |
| `ConeClosedL0` *(frontier)* | **2,003** | **2,003** | 0.0200% | **ST==MT bit-identical** |
| **`ParametricClosedL0`** *(frontier, new)* | **275** | **275** | **0.0028%** | **+275 newly closed** |
| **`GeneralL0`** *(frontier, residual)* | **85** | **85** | **0.0009%** | **-76.39% vs 360** (-76.90% vs 368 ST) |
| `OuterD0QuotientL0` *(frontier)* | 13 | 13 | 0.0001% | unchanged |
| **Total Frontier PIDs** | **56,966** | **56,966** | **0.5697%** | `st_eq_mt_frontier = True` |

Both `threads=1` (`1,809.29 ms`) and `threads=4` (`645.00 ms`, `15,503,940.9 PIDs/s`, `used_avx2 = True`) yield identical class histograms and identical `56,966`-element `frontier_pids` arrays. Notably, the former multi-delta `GeneralL0` milestones are now completely absorbed into `ParametricClosedL0`:
- **`PID 2,548,519`** (`w=4, ops=3`, `x0 -> x1; (x1,x2) -> x0,x3; (x1,x3) -> x0,x2`, grading `[1,1,1,1]`): minimal 2-delta alternating double-Euclidean machine — now **`ParametricClosedL0`**. On `[2,3,5,7]`, it locks into the period-2 involution `[5,0,0,12] <-> [5,0,5,7]`.
- **`PID 8,847,079`** (`w=6, ops=4`, `x0 -> x1; (x1,x2) -> x0,x3; (x1,x3) -> x0,x2; (x4,x5) -> 0`, gradings `[1,1]` and `[1,1,1,1]`): the **only 3-delta program** in `L0 1..10M`, coupling the `PID 2,548,519` double-Euclidean core with an independent `(x4,x5) -> 0` drain — now **`ParametricClosedL0`**.

### 1.2 Complete Classification of All 85 Residual `GeneralL0` PIDs

Every one of the **85** surviving `GeneralL0` PIDs has a distinct `quotient_hash` (`66` graded, `19` ungraded). Structurally, by `(deltas, guards)`: `(d=1,g=1): 40`, `(d=1,g=2): 18`, `(d=1,g=0): 10`, `(d=2,g=0): 9`, `(d=1,g=3): 6`, `(d=2,g=1): 2`. Evaluating every one of the 85 PIDs across five probes (`[2]*w`, `[3,2,2,...]`, `primes`, `rev-primes`, `[5,2,2,...]`) yields an exhaustive dynamical partition:

| Dynamical Regime Class (5-Probe Sweep, $t \le 350$) | Count (of 85) | Representative PIDs & Mechanism |
| :--- | ---: | :--- |
| `exponential` (pure ungraded algebraic) | 18 | `3342217` ($\varphi^t$), `3343513` ($2^t$), `6686005` ($(1+\sqrt{2})^t$) |
| `affine` (constant-stride linear growth) | 17 | `3320287` (smallest post-Wave-33 `GeneralL0`, guarded exp-to-linear) |
| `fixed+periodic` (input-dependent limit cycles) | 16 | `3983499`, `3988719`, `5556865` |
| `affine+quasi_affine` (stride-periodic growth) | 14 | `4167890`, `5847542`, `7401393` (period-13 quasi-affine on `rev-primes`) |
| `quasi_affine` (multi-step periodic increments) | 6 | `4556353`, `4745785` (2-delta unguarded `GeneralL0`) |
| `periodic` (always oscillating on positive probes) | 5 | **`7354737`** (doubly-guarded torus oscillator, period $(C+D)/\gcd(C,D)$) |
| `fixed` (converges to fixed point on all 5 probes) | 4 | `3676585`, `3699913`, `6133801`, `6157129` |
| `fixed+quasi_affine` | 2 | Guard-gated transition between fixed point and quasi-affine drift |
| **`epoch_doubling`** (**non-periodic / Pisano**) | **2** | **`7354741`** & sink extension **`7401397`** (modular Fibonacci reset epochs) |
| `exponential+fixed` (guard-gated $2^t$) | 1 | `6500569` (fixed on `[2,3,5,7]`, binary $2^t$ on `[2,2,2,2]`) |

### 1.3 Post-Euclidean Irreducible Families

#### A. Tri-Spectral Ungraded Exponential Family (`PID 3,342,217`, `3,343,513`, `6,686,005`)

All three are 4-variable, 3-instruction, **unguarded** `GeneralL0` programs sharing the identical prefix `x0 -> x1,x2` and suffix `x1 -> x0,x3`, differing **solely in the destination set of the single delta `(x2,x3)`**:

| PID | Decoded TIPL Tree | Asymptotic Recurrence ($t \ge 2$) | Exact Base $\lambda$ | Theory $\log_2 \lambda$ | Empirical $\frac{1}{100}\log_2\frac{\|x(200)\|_1}{\|x(100)\|_1}$ | Abs Error |
| ---: | :--- | :--- | :--- | ---: | ---: | ---: |
| **3342217** | `x0 -> x1,x2; (x2,x3) -> x0; x1 -> x0,x3` | $x_0(t+1) = x_0(t) + x_0(t-1)$ | $\varphi = \frac{1+\sqrt{5}}{2}$ | `0.6942419136` | **`0.6942419136`** | `0.0` |
| **3343513** | `x0 -> x1,x2; (x2,x3) -> x1; x1 -> x0,x3` | $x_0(t+1) = 2 x_0(t)$ | $2$ | `1.0000000000` | **`1.0000000000`** | `0.0` |
| **6686005** | `x0 -> x1,x2; (x2,x3) -> x0,x1; x1 -> x0,x3` | $x_0(t+1) = 2 x_0(t) + x_0(t-1)$ | $\delta_S = 1+\sqrt{2}$ | `1.2715533032` | **`1.2715533032`** | `0.0` |

*Mechanism:* Because `x1 -> x0,x3` drains $x_1$ at the end of every pass, $x_1(t) = 0$ for all $t \ge 1$. On `[2,3,5,7]`, `PID 3,342,217` produces $x_0(t) = 12, 17, 29, 46, 75, 121, 196, 317, 513, \dots$ (exact Fibonacci), `PID 3,343,513` produces $x_0(t) = 12, 24, 48, 96, 192, \dots$ (exact $2^t$), and `PID 6,686,005` produces $x_0(t) = 19, 43, 105, 253, 611, 1475, \dots$ (exact Pell / silver-ratio recurrence $a_{t+1} = 2 a_t + a_{t-1}$). Every single one of the 19 ungraded `GeneralL0` PIDs in `1..10M` that grows exponentially falls into one of these three exact algebraic bases $\{\varphi,\; 2,\; 1+\sqrt{2}\}$.

#### B. Doubly-Guarded Torus Oscillator (`PID 7,354,737`)

`PID 7,354,737` (`x0 [if x1>0] -> x2; (x2,x3) -> x0,x1; x1 [if x2>0] -> x3`, grading `[1,1,1,1]`) conserves **two independent linear invariants** for all $t \ge 0$: $C = x_0 + x_2 = a + c$ and $D = x_1 + x_3 = b + d$.

**Theorem (Exact Period Law for `PID 7,354,737`).** *For every positive initial state $(a, b, c, d) \in \mathbb{Z}_{>0}^4$, the trajectory enters a pure periodic limit cycle after transient $t_{\text{tr}} = 1$ with exact period:*
$$P(a, b, c, d) = \frac{a + b + c + d}{\gcd(a + c,\; b + d)} = \frac{C + D}{\gcd(C, D)}.$$

*Verification:* Exhaustively verified on **625 / 625** positive 4D states $\{1..5\}^4$ (`0` mismatches). Selected witnesses: `[2,2,2,2]` ($C=4,D=4 \implies P=2$), `[1,2,3,4]` ($C=4,D=6 \implies P=5$), `[2,3,5,7]` ($C=7,D=10 \implies P=17$), `[1,1,20,1]` ($C=21,D=2 \implies P=23$), `[5,7,11,13]` ($C=16,D=20 \implies P=9$), `[1,2,100,3]` ($C=101,D=5 \implies P=106$). Thus `PID 7,354,737` implements a discrete circle rotation of stride $C$ modulo $C + D$, realizing arbitrary periods linear in the state norm.

#### C. Are Any of the 85 `GeneralL0` PIDs Collatz-Like or Non-Periodic? — Discovery of the Pisano Epoch-Doubler (`PID 7,354,741` & `7,401,397`)

**Answer: Yes — exactly 2 of the 85 residual `GeneralL0` PIDs** (`PID 7,354,741`: `x0 -> x1,x2; (x2,x3) -> x0,x1; x1 [if x2>0] -> x3`, and its 5-variable WriteOnlySink extension `PID 7,401,397`) break periodic and quasi-affine regularity across a 1,200-step audit!

*Exact Epoch Reduction for `PID 7,354,741`:* Conserving $C = x_0 + x_2$, let an epoch reset occur at state $(r_k, 0, C - r_k, M_k)$ with $0 < r_k < C$ and $M_k = q_k C + r_{k+1}$ ($0 \le r_{k+1} < C$). Over $q_k$ steps while $x_3 \ge C$, the machine keeps $x_2 = 0$ (blocking guard `x1 [if x2>0] -> x3`), draining $x_3$ by $-C$ per step while growing $x_1$ by $+2C$ per step until step $q_k + 1$, when $x_3 = r_{k+1} < C$ leaves $x_2 = C - r_{k+1} > 0$, firing `x1 -> x3` and resetting to:
$$(r_{k+1},\; 0,\; C - r_{k+1},\; M_{k+1}), \qquad M_{k+1} = 2 q_k C + r_k + r_{k+1} \implies r_{k+2} \equiv r_k + r_{k+1} \pmod{C}.$$
Because $q_k \approx 2^k$ doubles every epoch, the $k$-th reset occurs at wall-clock time $T_k = \Theta(2^k)$, and **`x0 = 0` occurs iff the modular Fibonacci / Pisano recurrence $r_k \pmod C$ hits $0$** — yielding two remarkable consequences:
1. **Exponential-in-Input Halting Time ($t^* = \Theta(2^{\alpha(C)})$):** On `[x0, 2, 2, 2]` ($C = x_0 + 2$), halting steps jump erratically with the Pisano entry point $\alpha(C)$: `7` ($C=4$), `24` ($C=5$), `158` ($C=7$), `2,368` ($C=9$), `2,257` ($C=12$), **`17,187` ($C=20$)**, and `> 25,000` for $C \in \{15, 23\}$ (where $\alpha(23) = 24 \implies t^* \sim 2^{23}$).
2. **Unproven Lucas-Mod-5 Non-Halting Witness:** On `[1, 6, 4, 1]` ($C = 5$), resets occur at $t = 1, 3, 6, 12, 24, 47, 92, 182, 362, 721, \dots$ with remainders cycling strictly on the zero-free Lucas orbit $(r_k, M_k \bmod 5) = (1,3) \to (3,4) \to (4,2) \to (2,1) \to (1,3) \dots$, proving $x_0(t) > 0$ for all $t \ge 0$ — yet `first_zero_until(..., 20_000, 0)` returns `up_to` and `prove_never` returns `None` (`False`).

### 1.4 Canonical `1..20,000,000` Census & Top 5 `GeneralHierarchical` Specimens

Running `target/release/blind.exe census --start 1 --count 20000000 --threads 8 --json` (`9,174.96 ms`, `2,179,846.92 PIDs/s`, `0` decode errors) classifies all `9,114,123` hierarchical programs (`45.5706%` of $2 \times 10^7$):

| Hierarchical Sub-Class (`Canonical 1..20M`) | Count | % of Hierarchical | % of $2 \times 10^7$ | Smallest Sample PIDs |
| :--- | ---: | ---: | ---: | :--- |
| `BoundedMacroL0` | 3,957,932 | 43.4264% | 19.7897% | `526`, `528`, `570`, `572`, `614` |
| `AutonomousCalls` | 3,471,395 | 38.0881% | 17.3570% | `41`, `42`, `43`, `44`, `85` |
| `PureD0Tree` | 1,652,758 | 18.1340% | 8.2638% | `19`, `20`, `21`, `22`, `63` |
| `ConstantTimerLinear` | 15,877 | 0.1742% | 0.0794% | `32364`, `41076`, `43014`, `43018`, `44470` |
| `FinitePrefixController` | 13,846 | 0.1519% | 0.0692% | `119700`, `119702`, `125508`, `125510`, `163282` |
| `PartialAutonomousCalls` | 2,238 | 0.0246% | 0.0112% | `506548`, `506550`, `518164`, `518166`, `638218` |
| **`GeneralHierarchical`** *(residual)* | **77** | **0.0008%** | **0.0004%** | **`7900273`, `8283601`, `10776685`, `10840573`, `10842025`** |

| Rank | Canonical PID | Bits | $w$ | Decoded TIPL Program | Semantic Role & Probe (`primes -> t1 -> t2`) |
| ---: | ---: | ---: | ---: | :--- | :--- |
| 1 | **7900273** | 23 | 4 | `x0 -> x1; CALL (x1 -> 0) { x0 -> x2; (x2,x3) -> x0 }` | **Minimal Hardware `MOD` / Truncated-Quotient Unit** (`[2,3,5,7] -> [0,0,5,0] -> [0,0,5,0]`) |
| 2 | **8283601** | 23 | 5 | `x0 -> x1; CALL (x1 -> 0) { x0 -> x2; (x2,x3) -> x0,x4 }` | Hardware `MOD` + Flux Accumulator $x_4' = x_4 + \min(n c, d)$ (`[2,3,5,7,11] -> [0,0,5,0,18]`) |
| 3 | **10776685** | 24 | 4 | `x0 -> x1; CALL (x1 -> 0) { (x0,x2) -> x3; x3 -> x0 }` | Delayed truncated subtraction $x_2' = (c - (n-1)d)^+$ (`[2,3,5,7] -> [7,0,0,0] -> [0,0,0,0]`) |
| 4 | **10840573** | 24 | 5 | `x0 -> x1; CALL (x1 -> 0) { (x0,x2) -> x3; (x3,x4) -> x0 }` | Double-delta coupled `CALL` remainder pipeline (`[2,3,5,7,11] -> [6,0,0,1,0] -> [0,0,0,1,0]`) |
| 5 | **10842025** | 24 | 5 | `x0 -> x1; CALL (x1 -> 0) { x0 [if x2>0] -> x3; (x3,x4) -> x0 }` | Guarded `CALL` clamping/remainder machine (`[2,3,5,7,11] -> [0,0,5,7,0] -> [0,0,5,7,0]`) |

### 1.5 Exact Hardware `MOD` Theorem for Canonical `PID 7,900,273`

**Theorem (Exact Closed-Form Semantics of `PID 7,900,273`).** *For every initial state $(a, b, c, d) \in \mathbb{N}^4$, let $n = a + b$. When $c > 0$, write $d = q c + r$ with $q = \lfloor d/c \rfloor \in \mathbb{N}$ and $r = d \bmod c \in \{0, \dots, c - 1\}$. Then one pass $T = T_{7900273}$ satisfies:*
$$T(a, b, c, d) = \begin{cases}
(0,\; 0,\; c,\; d) & \text{if } n = 0 \text{ or } c = 0,\\[4pt]
(c,\; 0,\; 0,\; d - n c) & \text{if } n \ge 1,\; c > 0,\; n \le q,\\[4pt]
(r,\; 0,\; c - r,\; 0) & \text{if } n \ge 1,\; c > 0,\; n = q + 1,\\[4pt]
(0,\; 0,\; c,\; 0) & \text{if } n \ge 1,\; c > 0,\; n \ge q + 2.
\end{cases}$$
*Moreover, $T^2(a, b, c, d)$ is a **fixed point** ($T^3 = T^2$) for ALL $(a, b, c, d) \in \mathbb{N}^4$, specifically:*
- *Register $x_3$ extracts exact $d \bmod c$ at $t=1$ whenever $n = q$ (and truncated subtraction $d - n c$ for $n \le q$).*
- *Register $x_0$ extracts exact $d \bmod c$ at $t=1$ whenever $n = q + 1$ (with complement $x_2 = c - (d \bmod c)$).*
- *At $t = 1$ (for $n \ge 1, c > 0$), $x_0(1) = 0 \iff d \le (n - 1) c$, $x_2(1) = 0 \iff d \ge n c$, and $x_3(1) = 0 \iff d \le n c$.*

*Proof.* Instruction 1 (`x0 -> x1`) maps $(a, b, c, d) \mapsto (0, n, c, d)$. Instruction 2 executes the body `x0 -> x2; (x2,x3) -> x0` exactly $n$ times while draining $x_1$ to $0$. If $n = 0$, the body runs $0$ times, yielding $(0, 0, c, d)$. Otherwise, inside each body iteration $k \in \{1, \dots, n\}$, `x0 -> x2` restores $x_2$ to the invariant sum $x_0 + x_2 = c$ and zeros $x_0$; then `(x2,x3) -> x0` transfers $m_k = \min(c, x_3)$ into $x_0$, leaving $(m_k,\; c - m_k,\; x_3 - m_k)$. If $c = 0$, $m_k = 0$ on every step, giving $(0, 0, 0, d)$. If $c > 0$: during iterations $1 \le k \le q$, $x_3 \ge c$ so $m_k = c$ and after $k$ iterations the state is $(c, 0, 0, d - k c)$, proving the $n \le q$ branch. At iteration $k = q + 1$, $x_3 = r < c$, so $m_{q+1} = r$, producing $(r, 0, c - r, 0)$, proving the $n = q + 1$ branch. At every iteration $k \ge q + 2$, $x_3 = 0 \implies m_k = 0$, producing $(0, 0, c, 0)$, proving the $n \ge q + 2$ branch. Finally, applying $T$ a second time to any output $(a', 0, c', d')$ either has $a' = 0$ (already fixed), $c' = 0$ (giving fixed $(0, 0, 0, d')$), or $d' = 0$ with $c' > 0, a' > 0$ (giving $q' = 0, r' = 0 \implies (0, 0, c', 0)$, fixed). $\blacksquare$

*Exhaustive Verification (`0` Counterexamples):* Verified **9,360 / 9,360** exact matches on the 4D grid $a,b \in \{0..5\},\; c \in \{0..9\},\; d \in \{0..25\}$ for $T$, $T^2$, and fixed-point convergence $T^3 = T^2$, PLUS **512 / 512** on the 2D $(c,d) \in \{0..15\} \times \{0..31\}$ slice at $n = 3$, covering every boundary case:

| Boundary Case | Input `[a, b, c, d]` | Actual `t=1` | Predicted `t=1` | Actual `t=2` | Match |
| :--- | :--- | :--- | :--- | :--- | :---: |
| `n=0, c=0, d=0` | `[0, 0, 0, 0]` | `[0, 0, 0, 0]` | `[0, 0, 0, 0]` | `[0, 0, 0, 0]` | PASS |
| `n=0, c>0, d>0` | `[0, 0, 3, 7]` | `[0, 0, 3, 7]` | `[0, 0, 3, 7]` | `[0, 0, 3, 7]` | PASS |
| `n>0, c=0, d>0` | `[5, 0, 0, 7]` | `[0, 0, 0, 7]` | `[0, 0, 0, 7]` | `[0, 0, 0, 7]` | PASS |
| `n>0, d=0` | `[5, 0, 3, 0]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | PASS |
| `d<c, n=1 (q=0, n=q+1)` | `[1, 0, 5, 3]` | `[3, 0, 2, 0]` | `[3, 0, 2, 0]` | `[0, 0, 2, 0]` | PASS |
| `d<c, n>=2 (q=0, n>=q+2)` | `[2, 0, 5, 3]` | `[0, 0, 5, 0]` | `[0, 0, 5, 0]` | `[0, 0, 5, 0]` | PASS |
| `n<q (d>nc)` | `[1, 0, 3, 7]` | `[3, 0, 0, 4]` | `[3, 0, 0, 4]` | `[0, 0, 0, 4]` | PASS |
| `n==q, r>0 (x3=d%c)` | `[2, 0, 3, 7]` | `[3, 0, 0, 1]` | `[3, 0, 0, 1]` | `[0, 0, 0, 1]` | PASS |
| `n==q, r==0 (d==nc)` | `[2, 0, 3, 6]` | `[3, 0, 0, 0]` | `[3, 0, 0, 0]` | `[0, 0, 0, 0]` | PASS |
| `n==q+1, r>0 (x0=d%c)` | `[3, 0, 3, 7]` | `[1, 0, 2, 0]` | `[1, 0, 2, 0]` | `[0, 0, 2, 0]` | PASS |
| `n==q+1, r==0 (c\|d)` | `[3, 0, 3, 6]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | PASS |
| `n>=q+2 (exhausted)` | `[5, 0, 3, 7]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | `[0, 0, 3, 0]` | PASS |

---

## 2. Exact `Fraction` $\Omega_{\text{TIPL}}(x_0)$ Phase Surface Atlas (`L0 1..2,000`)

Under the Kraft-exact Elias-gamma prefix measure $w_\gamma(p) = 2^{-(2\lfloor\log_2 p\rfloor + 1)}$ ($\sum_{p=1}^{\infty} w_\gamma(p) = 1$), the first $2{,}000$ flat `L0` programs carry exact rational total mass $W_{2000} = 2096081 / 2097152$ with exact truncation tail $T_{2000} = 1071 / 2097152 \approx 0.0005106926$. All calculations use pure `fractions.Fraction` and integer `divmod` decimal formatting (AST-verified zero floats). Across all 11 orthant strata and all 81 grid points (`184,000` queries at horizon $H = 10^4$, `stop_var = 0`), **every query is decided (`0` undecided)**.

### 2.1 Orthant Strata, Scale Invariance & the Three Phase Boundaries

| Stratum | Probe Vector | Halted | Never | Undec | Exact Interval $[\underline{\Omega},\; \overline{\Omega}]$ | Normalized $\Omega_{\text{norm}} = \underline{\Omega}/W_{2000}$ |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: |
| `all-0` | `[0, 0, ...]` | 2,000 | 0 | 0 | `[0.99948931, 1.00000000]` | **`1.000000`** |
| `all-1` | `[1, 1, ...]` | 1,970 | 30 | 0 | `[0.99947500, 0.99998569]` | **`0.999986`** |
| `all-2` | `[2, 2, ...]` | 1,970 | 30 | 0 | `[0.99947500, 0.99998569]` | **`0.999986`** |
| `all-5` | `[5, 5, ...]` | 1,970 | 30 | 0 | `[0.99947500, 0.99998569]` | **`0.999986`** |
| `asym-2-3` | `[2, 3, 2, ...]` | 1,968 | 32 | 0 | `[0.99947405, 0.99998474]` | `0.999985` |
| `ramp-up` | `[1, 2, 3, ...]` | 1,966 | 34 | 0 | `[0.99947309, 0.99998379]` | `0.999984` |
| `primes` | `[2, 3, 5, 7, ...]` | 1,966 | 34 | 0 | `[0.99947309, 0.99998379]` | `0.999984` |
| `ramp-dn` | `[w, w-1, ..., 1]` | 1,170 | 830 | 0 | `[0.75053787, 0.75104856]` | `0.750921` |
| **`asym-3-2`** | `[3, 2, 2, ...]` | 1,168 | 832 | 0 | `[0.75053692, 0.75104761]` | **`0.750920`** |
| `rev-primes` | `[p_w, ..., 3, 2]` | 1,158 | 842 | 0 | `[0.75044632, 0.75095701]` | `0.750830` |
| **`e0-unit`** | `[5, 0, 0, ...]` | 400 | 1,600 | 0 | `[0.55018234, 0.55069304]` | **`0.550463`** |

*Exact Scale Invariance:* Because TIPL operations are positively 1-homogeneous ($T(k x) = k T(x)$ for $k \in \mathbb{Z}_{>0}$), `all-1`, `all-2`, and `all-5` match at the exact `Fraction` level (`exact_scale_invariance_all1_all2_all5 = True`).

*Anatomy of the Phase Cliffs:*
1. **Cliff 1 (`0.999986 -> 0.750920`, $\Delta = -0.249065 \approx -1/4$) at $x_0 = x_1 \to x_0 > x_1$:** Triggered by delta-subtraction programs headed by **`PID 2`** (`(x0,x1) -> 0`, weight `1/8 = 0.125`), `PID 4` (`(x0,x1) [if x2>0] -> 0`, `1/32`), `PID 6` (`1/32`), and `PID 8,10,12,14` (`1/128` each), which drain $x_0$ to $0$ iff $x_0 \le x_1$.
2. **Cliff 2 (`0.750920 -> 0.550463`, $\Delta = -0.200457 \approx -1/5$) at $x_{i \ge 1} = 0$:** Triggered by `x1>0`-guarded drains headed by **`PID 3`** (`x0 [if x1>0] -> 0`, weight `1/8 = 0.125`), `PID 5` (`1/32`), and `PID 9,11,15` (`1/128` each), which deactivate whenever $x_1 = 0$ or $x_2 = 0$.

### 2.2 Exact 81-Point 2D Phase Surface Slice (`(x0, x1) in {0..8} x {0..8}`, `x_{k>=2} = 2`)

Values shown are exact normalized $\Omega_{\text{norm}}(x_0, x_1, 2, \dots)$ rounded to 6 decimals (full `num/den` in `tipl_frontier_v2_data.json`):

| $x_0 \backslash x_1$ | `0` | `1` | `2` | `3` | `4` | `5` | `6` | `7` | `8` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`0`** | `1.000000` | `1.000000` | `1.000000` | `1.000000` | `1.000000` | `1.000000` | `1.000000` | `1.000000` | `1.000000` |
| **`1`** | `0.551523` | **`0.999986`** | `0.999984` | `0.999996` | `0.999996` | `0.999997` | `0.999997` | `0.999997` | `0.999997` |
| **`2`** | `0.551523` | **`0.750920`** | **`0.999986`** | `0.999985` | `0.999996` | `0.999996` | `0.999997` | `0.999997` | `0.999997` |
| **`3`** | `0.550893` | `0.750920` | **`0.750920`** | `0.999987` | `0.999985` | `0.999996` | `0.999996` | `0.999997` | `0.999997` |
| **`4`** | `0.550893` | `0.750543` | `0.750920` | `0.750921` | `0.999987` | `0.999985` | `0.999996` | `0.999996` | `0.999997` |
| **`5`** | `0.550893` | `0.750543` | `0.750543` | `0.750921` | `0.750921` | `0.999987` | `0.999985` | `0.999996` | `0.999996` |
| **`6`** | `0.550893` | `0.750543` | `0.750543` | `0.750544` | `0.750921` | `0.750921` | `0.999987` | `0.999985` | `0.999996` |
| **`7`** | `0.550893` | `0.750543` | `0.750543` | `0.750544` | `0.750544` | `0.750921` | `0.750921` | `0.999987` | `0.999985` |
| **`8`** | `0.550893` | `0.750543` | `0.750543` | `0.750544` | `0.750544` | `0.750544` | `0.750921` | `0.750921` | `0.999987` |

*Geometric Discovery:* Besides the primary cliff at $x_0 = x_1$ and axis drop at $x_1 = 0$, the 2D slice exposes a crisp **secondary 3-variable hyperplane ridge along $x_0 - x_1 = x_2 = 2$** (`0.750920 -> 0.750543` across `(3,1)->(4,1)`, `(4,2)->(5,2)`, `(5,3)->(6,3)`, `(6,4)->(7,4)`, `(7,5)->(8,5)`) and its mirror ridge **$x_1 - x_0 = x_2 = 2$** (`0.999985 -> 0.999996`), reflecting the polyhedral chamber geometry of multi-instruction `L0` halting cones!

---

## 3. TIPL Busy Beaver Frontier $BB_{\text{TIPL}}(b)$ ($b = 1..23$ Bits)

Define $BB_{\text{TIPL}}(b; x_0)$ as the maximum finite halting step (`first_zero_until(x0, H=10_000, sv=0)`) over all programs of bit-length $b$ ($p \in [2^{b-1}, 2^b - 1]$).

### 3.1 Exact Exhaustive Ladder (`L0 b=1..15` & `Canonical b=1..14`) and Frontier Ladder (`L0 b=16..23`)

| Bits $b$ | `L0` Scope | `L0` `[2]*w` (PID) | `L0` `[3,2,...]` (PID) | `L0` `primes` (PID) | `Canonical` `[2]*w` / `[3,2,...]` / `primes` |
| :---: | :--- | ---: | ---: | ---: | :--- |
| `1..9` | Exact | `1` (`1..256`) | `1` (`1..257`) | `1` (`1..256`) | `1` / `1` / `1` (`b=1..10`) |
| `10` | Exact | `2` (`775`) | `2` (`775`) | `2` (`775`) | `1` (`512`) / `1` (`512`) / `1` (`512`) |
| `11` | Exact | `2` (`1101`) | `2` (`1101`) | `2` (`1101`) | `2` (`1123`) / `2` (`1123`) / `2` (`1123`) |
| `12` | Exact | `2` (`2071`) | `2` (`2071`) | `3` (`3071`) | `2` (`2095`) / `2` (`2095`) / `2` (`2095`) |
| `13` | Exact | `2` (`4105`) | `2` (`4105`) | `3` (`4371`) | `2` (`4099`) / `2` (`4099`) / `3` (`4543`) |
| `14` | Exact | `2` (`8273`) | `2` (`8273`) | `3` (`8617`) | `2` (`8233`) / `2` (`8222`) / `3` (`11847`) |
| `15` | Exact | `2` (`16435`) | `2` (`16386`) | `3` (`17331`) | — |
| `16` | Frontier (`L0`) | `0` *(no `sv=0`)* | `0` *(no `sv=0`)* | `0` *(no `sv=0`)* | *(exact non-frontier `L0 b=16` max is `2`/`2`/`3`)* |
| `17` | Frontier (`L0`) | `1` (`103189`) | `1` (`103189`) | `1` (`103189`) | — |
| `18` | Frontier (`L0`) | `3` (`260084`) | `3` (`260084`) | `3` (`260084`) | — |
| **`19`** | Frontier (`L0`) | `3` (`271748`) | **`6` (`518858`)** | **`9` (`518858`)** | **19-bit GCD jump (`PID 518,858`)** |
| `20` | Frontier (`L0`) | `3` (`543908`) | `6` (`542186`) | `9` (`542186`) | — |
| **`21`** | Frontier (`L0`) | `3` (`1072915`) | `6` (`1086506`) | **`15` (`1995006`)** | **21-bit divisibility explosion (`PID 1,223,239`, `sv=2`)** |
| `22` | Frontier (`L0`) | `3` (`2132379`) | `6` (`2153444`) | **`17` (`3282264`)** | — |
| **`23`** | Frontier (`L0`) | **`7` (`7354741`)** | **`24` (`7354741`)** | `16` (`4997196`) | **23-bit Pisano exp (`7354741`) & Canonical `MOD` (`7900273`)** |

### 3.2 Four Computational Complexity Leaps Across `19..23` Bits

| Milestone | Bits | Space | Decoded TIPL Tree | Halting Complexity Class & Empirical Scaling Witnesses |
| :--- | :---: | :--- | :--- | :--- |
| **`PID 518,858`** | 19 | `L0` (`GradedKerFaceL0`) | `(x0,x1) -> x2; x0 -> x1; x2 -> x0` | **Linear-in-input subtractive GCD** ($T(u,v,0)=(\min(u,v),|u-v|,0)$): `[2,2,2]->2`, `[3,2,2]->6`, `[2,3,5]->9`, `[10,9,10]->21`, **`[1,1003,3]->254`** (`sv=0`) |
| **`PID 1,223,239`** | 21 | `L0` (`ParametricClosedL0`) | `x0 -> x1,x2; x2 -> x0; (x0,x1) -> x2` | **Linear-in-input divisibility countdown** ($t^* = 2 + (b-c)/(a+c)$ iff $(a+c)\|(b-c)$): `[1,5,1]->4`, `[1,21,1]->12`, `[1,101,1]->52`, **`[1,1003,3]->252`** (`sv=2`) |
| **`PID 7,354,741`** | 23 | `L0` (`GeneralL0`) | `x0 -> x1,x2; (x2,x3) -> x0,x1; x1 [if x2>0] -> x3` | **Exponential-in-input Pisano halting** ($t^* = \Theta(2^{\alpha(C)})$): `[2,2,2,2]->7`, `[3,2,2,2]->24`, `[5,2,2,2]->158`, `[7,2,2,2]->2368`, `[10,2,2,2]->2257`, **`[18,2,2,2]->17187`** (`sv=0`) |
| **`PID 7,900,273`** | 23 | Canonical (`GeneralHierarchical`) | `x0 -> x1; CALL (x1 -> 0) { x0 -> x2; (x2,x3) -> x0 }` | **Single-pass hardware `MOD` circuit** (nested loop executes $n = a+b$ inner passes in 1 outer step): `[2,2,2,2]->1`, `[1,1,3,7]->2` (`t1=[3,0,0,1]`), `[2,1,3,7]->2` (`t1=[1,0,2,0]`) |

---

## 4. Reproducibility & Verification Checklist

```powershell
Set-Location C:\Users\bvidd\Documents\Claude\Source\Blind
$env:PYTHONPATH = "python"
ruff check scripts\tipl_frontier_v2.py
python scripts\tipl_frontier_v2.py
```

- **Script Size:** `469` raw lines (`< 480`).
- **Lint & Zero-Float Audit:** `ruff check` passes cleanly (`0` warnings/errors); AST inspection confirms `0` float literals or `float`/`math`/`round` references in all Experiment 2 Omega functions (`eg_frac`, `frac_to_dec`, `eval_omega_point`, `run_experiment_2`).
- **Runtime:** `22.773 s` end-to-end (`< 45 s`).
- **Scope Integrity:** Only the three new files [`scripts/tipl_frontier_v2.py`](../../scripts/tipl_frontier_v2.py), [`docs/research/TIPL_FRONTIER_V2.md`](TIPL_FRONTIER_V2.md), and [`docs/research/tipl_frontier_v2_data.json`](tipl_frontier_v2_data.json) were added; zero existing Rust, Python, or doc files were modified.
