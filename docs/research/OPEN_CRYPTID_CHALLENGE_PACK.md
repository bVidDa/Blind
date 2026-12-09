# Blind-A4 Open Cryptid Challenge Pack (`v1.6.0`)

**Engine:** Blind-A4 `v1.6.0` (`pid-tree-v1`, Axioms 1–16: Wave 41 `PeriodicAffineStride` & `PassLinearInvariant` + 36-op `OctagonInvariant`, Wave 42 `ModularEpochReturn` + Hierarchical SMT-LIB2 + Comparator-Split Lean 4)  
**Formal Verifiers:** Zero-`axiom`/zero-`sorry`/zero-Mathlib Lean 4 core proof compiler + live **Z3 `4.16.0`** (`(set-logic LIA)`)  
**Machine-Readable Manifest:** [`docs/research/formalization.yaml`](formalization.yaml)  
**MCP Resource URI:** `blind://cryptids/open_pack`  
**Baseline Dataset:** [`docs/research/tipl_expedition_v150_data.json`](tipl_expedition_v150_data.json) (`20,000,000` L0 PIDs across 24–27 bits)

---

## 1. Executive Re-Audit: `v1.5.0 -> v1.6.0` Cryptid Collapse (`98 -> 2`)

Re-auditing the entire `v1.5.0` 20,000,000-PID (`24–27` bit) deep frontier survivor set and all 12 historical landmark cryptids under the Wave 41–42 engine (`Axioms 13–16` + 36-op `OctagonInvariant`) closes **100% of all 12 landmarks** and **97.96% (`96 / 98`) of all surviving 24–27 bit cryptids** in **`0.91 s`**, with **100% zero-`axiom`/zero-`sorry` Lean 4** and **100% live `z3 4.16.0` `unsat`** verification:

### 1.1 Before/After Frontier Comparison (`20,000,000` L0 PIDs, `24–27` Bits)

| Suite / Bit Window | `v1.5.0` Open | `v1.6.0` Closed | `v1.6.0` Open | Closure Rate | Lean 4 Clean | Live `z3 4.16.0` `unsat` VCs |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| **12 Historical Landmarks** (`28` non-halting pairs) | `4` pairs (`2` PIDs) | **`28 / 28`** (`+4`) | **`0`** | **`100.00%`** | `28 / 28` | **`136 / 136`** |
| **24-bit Window** (`8,388,608..13,388,607`, 5M) | `12` (`7 never`, `5 up_to`) | **`10`** | **`2`** (`up_to`) | `83.33%` | `10 / 10` | `10 / 10` scripts |
| **25-bit Window** (`16,777,216..21,777,215`, 5M) | `15` (`15 never`, `0 up_to`) | **`15`** | **`0`** | **`100.00%`** | `15 / 15` | `15 / 15` scripts |
| **26-bit Window** (`33,554,432..38,554,431`, 5M) | `28` (`27 never`, `1 up_to`) | **`28`** | **`0`** | **`100.00%`** | `28 / 28` | `28 / 28` scripts |
| **27-bit Window** (`67,108,864..72,108,863`, 5M) | `43` (`34 never`, `9 up_to`) | **`43`** | **`0`** | **`100.00%`** | `43 / 43` | `43 / 43` scripts |
| **Total 20M Survivor Re-Audit** | **`98`** (`83` / `15`) | **`96`** (`83` / `13`) | **`2`** (`0` / `2`) | **`97.96%`** | **`96 / 96`** | **`366 / 366` VCs** |

- **Survivor density across 20,000,000 PIDs (`24–27` bits):** **`0.00049%` (`98`) -> `0.00001%` (`2`)** (`49x` reduction).
- **100% closure of `never`-classified survivors:** All **`83 / 83`** `v1.5.0` `never` survivors are now formally certified.
- **100% closure of 25-, 26-, and 27-bit windows:** Zero unproven cryptids survive anywhere in the 15,000,000 PIDs scanned across `25–27` bits.

### 1.2 Proof Axiom Breakdown (Newly Closed Survivors & Landmarks)

| Proof Axiom | `96` Newly Closed `24–27b` Survivors | `28` Landmark Non-Halting Pairs | Representative Closed Specimens |
| :--- | ---: | ---: | :--- |
| **`OctagonInvariant`** (expanded Wave 41, `<= 36` ops) | **52** | **11** | `PID 10,061,672` (all 3 probes), `PID 34,904,462` (`2-delta` pump) |
| **`PeriodicAffineStride`** (Axioms 13–14, Wave 41) | **27** | **0** | `PID 20,598,152` (period-6 sawtooth, 289 Lean lines) |
| **`PassLinearInvariant`** (Axiom 16, Wave 41) | **10** | **0** | `PID 67,504,929` (mod-9 counter), `PID 68,090,162` (dyadic lock) |
| **`ModularEpochReturn`** (Axiom 15, Wave 42) | **5** | **2** | `PID 7,354,741` (`[1,6,4,1]` 9 VCs & `[5,7,11,13]` 49 VCs), `PID 12,160,868` (25 VCs) |
| **`PositiveRegimeLock`** (Axiom 11, Wave 38) | **2** | **12** | `PID 9,451,340`, `PID 17,723,714`, `PID 18,011,084` |
| **`PeriodicOrbit`** (Axiom 10) / **`FarkasDual`** (Axiom 2) | **0** | **3** (`2` / `1`) | `PID 7,354,737`, `PID 9,448,010`, `PID 10,061,672` (`[3,2,2,2]`) |
| **Total Verified Proofs** | **`96 / 98`** (`366` Z3 VCs) | **`28 / 28`** (`136` Z3 VCs) | **100% Lean 4 zero-`axiom`/zero-`sorry` + 100% `z3 4.16.0` `unsat`** |

All five `v1.5.0` Top-5 dissected cryptids (`10061672`, `20598152`, `34904462`, `67504929`, `68090162`) plus both Pisano/Lucas landmarks (`7354741`, `12160868`) are now **formally closed**.

---

## 2. Curated Open Challenge Dossier (`6` Remaining Frontiers)

Only **2** flat `L0` programs survive out of 20,000,000 `24–27b` PIDs, joined by **4** classical depth-1 hierarchical `CALL` mathematical frontiers. Every entry below ships with its exact `pid-tree-v1` PID, decoded TIPL source, initial state, empirical dynamical law, and an immutable `Comparator`-style Lean 4 `BlindA4Spec` template ready for mathematicians and autonomous theorem-proving agents.

---

### Challenge 1 — `PID 12,315,829` (24-bit Flat L0: Sink-Coupled Mod-5 Lucas Epoch-Doubler A)

- **Space / Metadata:** Flat `L0` (`max_depth=0`), `24` bits, `width = 5`, `ops = 3`, `quotient_hash = 6b1b44956d7ae777e6b478679e9442cc`
- **Decoded TIPL Tree:** `x0 -> x1, x2; (x2, x3) -> x0, x1; x1 [if x0>0, x2>0] -> x3, x4`
- **Initial State & Stop Variable:** `init = [1, 6, 4, 1, 2]`, `stop_var = 0` (`first_zero_until(5000) = up_to(5000)`)
- **Empirical Trace Law:**
  - Exact `x1 == 0` reset epochs (`t <= 3000`):
    `t=1: [1,0,4,8,10]` $\to$ `t=3: [3,0,2,14,24]` $\to$ `t=6: [4,0,1,27,51]` $\to$ `t=12: [2,0,3,56,107]` $\to$ `t=24: [1,0,4,113,220]` $\to$ `t=47: [3,0,2,224,444]` $\to$ `t=92: [4,0,1,447,891]` $\to$ `t=182: [2,0,3,896,1787]` $\to$ `t=362: [1,0,4,1793,3580]` $\to$ `t=721: [3,0,2,3584,7164]` $\to$ `t=1438: [4,0,1,7167,14331]` $\to$ `t=2872: [2,0,3,14336,28667]`.
  - Conserves `x0 + x2 = 5` for all $t \ge 1$. Core `(x0, x1, x2, x3)` executes the identical zero-free period-4 Lucas mod-5 orbit `x0 in {1, 3, 4, 2}` as closed landmark `PID 7,354,741`, while write-only sink `x4` accumulates monotonically (`x4_{k+1} = x4_k + x3_{k+1}`) at every reset!
- **Why Still Open:** `ModularEpochReturn` (Axiom 15) currently tracks a single counter `M` and does not yet project out monotone write-only sink registers (`x4`) during epoch return synthesis.
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 1: Comparator Spec (immutable, zero tactics)
-- PID: 12315829 (L0, 24b) | width: 5 | stop_var: 0
namespace BlindA4Spec

structure State where
  x0 : Nat; x1 : Nat; x2 : Nat; x3 : Nat; x4 : Nat
  deriving DecidableEq, Repr

def initState : State := { x0 := 1, x1 := 6, x2 := 4, x3 := 1, x4 := 2 }

def stepOp0 (s : State) : State :=
  { s with x0 := 0, x1 := s.x1 + s.x0, x2 := s.x2 + s.x0 }

def stepOp1 (s : State) : State :=
  let m := min s.x2 s.x3
  { s with x2 := s.x2 - m, x3 := s.x3 - m, x0 := s.x0 + m, x1 := s.x1 + m }

def stepOp2 (s : State) : State :=
  if s.x0 > 0 ∧ s.x2 > 0 then
    { s with x1 := 0, x3 := s.x3 + s.x1, x4 := s.x4 + s.x1 }
  else s

def stepPass (s : State) : State := stepOp2 (stepOp1 (stepOp0 s))

def runSteps : Nat → State → State
  | 0, s => s
  | n + 1, s => runSteps n (stepPass s)

def TargetProp : Prop := ∀ (t : Nat), (runSteps t initState).x0 > 0

end BlindA4Spec
```

---

### Challenge 2 — `PID 13,015,669` (24-bit Flat L0: Guarded Sink-Coupled Mod-5 Lucas Epoch-Doubler B)

- **Space / Metadata:** Flat `L0` (`max_depth=0`), `24` bits, `width = 6`, `ops = 3`, `quotient_hash = e456431124f11b0c7bc41c88cace7d58`
- **Decoded TIPL Tree:** `x0 -> x1, x2; (x2, x3) -> x0, x1; x1 [if x2>0, x4>0] -> x3, x5`
- **Initial State & Stop Variable:** `init = [1, 6, 4, 1, 2, 3]`, `stop_var = 0` (`first_zero_until(5000) = up_to(5000)`)
- **Empirical Trace Law:**
  - Identical reset schedule to Challenge 1 (`t = 1, 3, 6, 12, 24, 47, 92, 182, 362, 721, 1438, 2872`), conserving read-only guard `x4 = 2` and `x0 + x2 = 5`, cycling `x0 in {1, 3, 4, 2}` forever while pumping sink `x5` (`11 -> 25 -> 52 -> 108 -> ... -> 28668` at `t = 2872`).
- **Why Still Open:** Combines a read-only positive guard `x4 > 0` with an accumulating write-only sink `x5` outside the 4-variable modular epoch core. Closing Challenges 1 & 2 via sink-projected `ModularEpochReturn` will bring the entire 20,000,000-PID (`24–27b`) L0 frontier to **`0 / 20,000,000` unproven cryptids**!
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 2: Comparator Spec (immutable, zero tactics)
-- PID: 13015669 (L0, 24b) | width: 6 | stop_var: 0
namespace BlindA4Spec

structure State where
  x0 : Nat; x1 : Nat; x2 : Nat; x3 : Nat; x4 : Nat; x5 : Nat
  deriving DecidableEq, Repr

def initState : State := { x0 := 1, x1 := 6, x2 := 4, x3 := 1, x4 := 2, x5 := 3 }

def stepOp0 (s : State) : State :=
  { s with x0 := 0, x1 := s.x1 + s.x0, x2 := s.x2 + s.x0 }

def stepOp1 (s : State) : State :=
  let m := min s.x2 s.x3
  { s with x2 := s.x2 - m, x3 := s.x3 - m, x0 := s.x0 + m, x1 := s.x1 + m }

def stepOp2 (s : State) : State :=
  if s.x2 > 0 ∧ s.x4 > 0 then
    { s with x1 := 0, x3 := s.x3 + s.x1, x5 := s.x5 + s.x1 }
  else s

def stepPass (s : State) : State := stepOp2 (stepOp1 (stepOp0 s))

def runSteps : Nat → State → State
  | 0, s => s
  | n + 1, s => runSteps n (stepPass s)

def TargetProp : Prop := ∀ (t : Nat), (runSteps t initState).x0 > 0

end BlindA4Spec
```

---

### Challenge 3 — `Antihydra BB(6)` (128-bit Depth-1 `CALL` Cryptid, June 2024 `bbchallenge`)

- **Space / Metadata:** Canonical unlimited (`depth = 1`), `128` bits, `width = 8`, `PID = 303934434990895781206196329848261191293`
- **Decoded TIPL Tree:**
  `x0 -> x1, x2; CALL (x1 [if x2>0] -> 0) { (x2, x3) -> x4; x4 [if x2>0] -> x3, x5; (x2, x5) -> x6 }; x1 -> x0, x2; x2 -> x0; x6 -> x0; x3 -> x5, x7; x5 -> x3, x7; x4 -> x0, x5; (x5, x7) -> x3`
- **Initial State & Stop Variable:** `init = [8, 0, 0, 1, 0, 0, 0, 1]` (`n0 = 8, one = 1, B0 = 1`), `stop_var = 7` (`B == 0` iff Antihydra halts!)
- **Exact Dynamical Law:**
  $$(n, B) \mapsto \begin{cases} (3n/2,\; B + 2) & n \text{ even,} \\ ((3n-1)/2,\; B - 1) & n \text{ odd,} \end{cases} \qquad \text{halts iff } B = 0.$$
  - First 10 states `(n, B)`: `(8,1) -> (12,3) -> (18,5) -> (27,7) -> (40,6) -> (60,8) -> (90,10) -> (135,12) -> (202,11) -> (303,13) -> (454,12)`.
  - Verified halting witnesses on the exact same PID: `n0=16` halts at `t=22`! Open conjecture: starting at `(8, 1)`, $B(t) > 0$ for all $t \ge 0$ (random-walk drift $+1/2$ per step, analogous to Collatz-type 2-adic equidistribution).
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 3: Antihydra BB(6) Comparator Spec (immutable)
-- Canonical PID: 303934434990895781206196329848261191293 (depth=1 CALL, 128b) | stop_var: 7 (B)
namespace BlindA4Spec

structure State where
  n : Nat; B : Nat
  deriving DecidableEq, Repr

def initState : State := { n := 8, B := 1 }

def stepPass (s : State) : State :=
  if s.n % 2 = 0 then { n := (3 * s.n) / 2, B := s.B + 2 }
  else { n := (3 * s.n - 1) / 2, B := s.B - 1 }

def runSteps : Nat → State → State
  | 0, s => s
  | k + 1, s => runSteps k (stepPass s)

def TargetProp : Prop := ∀ (t : Nat), (runSteps t initState).B > 0

end BlindA4Spec
```

---

### Challenge 4 — `5n + 1` Collatz Hydra (220-bit Depth-1 `CALL` Open Divergence Frontier)

- **Space / Metadata:** Canonical unlimited (`depth = 1`), `220` bits, `width = 7`, `PID = 1031270974948529537510845749138645779277424444002131481518971217533`
- **Decoded TIPL Tree:**
  `x0 -> x1, x2; CALL (x1 [if x2>0] -> 0) { (x2, x3) -> x4; x4 [if x2>0] -> x3, x5; (x2, x5) -> x6 }; x1 [if x3>0] -> 0; x6 -> x0; x1 -> x0, x2; x2 -> x1, x5; x1 -> x2, x6; x5 -> x2, x6; x2 -> x0, x5; x5 -> x0, x6; x6 -> x0; x4 -> x2, x3; x2 -> x5, x6; x5 -> x2, x6; x2 -> x6; x6 -> x0, x2; x2 -> x0`
- **Initial State & Stop Variable:** `init = [7, 0, 0, 1, 0, 0, 0]` (`n0 = 7, one = 1`), `stop_var = 0`
- **Empirical Trace Law:**
  - `T(n) = n/2` if $2 \mid n$, else `5n + 1`. Blind-A4 already formally proves `n0 = 1` (period-7 cycle) and `n0 = 13` (period-10 cycle) via depth-1 `PeriodicOrbit` + Lean 4 + SMT-LIB2; **`n0 = 7`** (`7 -> 36 -> 18 -> 9 -> 46 -> 23 -> 116 -> 58 -> 29 -> 146 -> 73 -> 366 -> 183 -> ...`) is conjectured to diverge to $+\infty$ without entering any cycle or zero!
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 4: 5n+1 Hydra Comparator Spec (immutable)
-- Canonical PID: 1031270974948529537510845749138645779277424444002131481518971217533 (220b)
namespace BlindA4Spec

def initN : Nat := 7
def step5n1 (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 5 * n + 1
def runSteps : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => runSteps k (step5n1 n)

def TargetProp : Prop := ∀ (t : Nat), runSteps t initN > 0
def DivergenceConjecture : Prop := ∀ (M : Nat), ∃ (t : Nat), runSteps t initN > M

end BlindA4Spec
```

---

### Challenge 5 — `Mahler floor(3x/2)` Bulk-Firing Digraph (338-bit Depth-1 `CALL`)

- **Space / Metadata:** Canonical unlimited (`depth = 1`), `338` bits, `width = 10`, `PID = 332928860665334621590524282446633119765319176219741755070372340440820972333290116438236779765869004655`
- **Decoded TIPL Tree:** Two bulk-firing depth-1 `CALL` loops on 2 vertices (`out_mult = (2, 3)`):
  `x0 -> 0; x1 -> x2, x3; x2 -> x1; x4 -> x2, x5; x2 -> x4; CALL (x3 [if x5>0] -> 0) { x5 -> 0; (x1, x4) -> x2; x2 [if x1>0] -> x4, x6; x2 -> x1, x4; (x1, x6) -> x5, x7; x7 -> x8, x9; x9 -> x0, x8 }; x3 -> 0; x5 -> 0; x8 -> x2, x3; x2 -> x8; x4 -> x2, x5; x2 -> x4; CALL (x3 [if x5>0] -> 0) { x5 -> 0; (x4, x8) -> x2; x2 [if x8>0] -> x4, x6; x2 -> x4, x8; (x6, x8) -> x5, x7; x7 -> x1, x9; x9 -> x1, x7; x7 -> x0, x1 }; x3 -> 0; x5 -> 0`
- **Initial State & Stop Variable:** `init = [1, 2, 0, 0, 1, 0, 0, 0, 0, 0]` (`fcnt=1, v0=2, one=1`), `stop_var = 0` (`fcnt`)
- **Empirical Trace Law:**
  - Exact Mahler recurrence $x_{t+1} = \lfloor 3 x_t / 2 \rfloor$: `2, 3, 4, 6, 9, 13, 19, 28, 42, 63, 94, ...` (`OEIS A061419`, linked to Mahler's 1968 $Z$-number problem on fractional parts $\{(3/2)^t\}$). While $x_t \ge 2 \implies \lfloor 3x_t/2 \rfloor \ge 3$ is trivially inductive at the semantic level, proving it *automatically* through the nested depth-1 `CALL` division-by-2 loop requires **hierarchical inductive lower-bound invariants** beyond `PeriodicOrbit`!
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 5: Mahler floor(3x/2) Bulk Digraph Spec (immutable)
-- Canonical PID: 332928860665334621590524282446633119765319176219741755070372340440820972333290116438236779765869004655 (338b)
namespace BlindA4Spec

def initX : Nat := 2
def stepMahler (x : Nat) : Nat := (3 * x) / 2
def runSteps : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => runSteps k (stepMahler x)

-- Note: Semantic monotonicity is elementary; the TIPL challenge is certifying
-- `(runSteps t initState).x0 > 0` directly across the depth-1 CALL bulk-firing loops!
def TargetProp : Prop := ∀ (t : Nat), runSteps t initX ≥ 2

end BlindA4Spec
```

---

### Challenge 6 — `Post 1921 3-Tag System (0 -> 00, 1 -> 1101)` (515-bit Depth-1 `CALL`)

- **Space / Metadata:** Canonical unlimited (`depth = 1`), `515` bits, `width = 10`, `PID = 62998431687158967123214187881025284885573113066504386682612580030737891078865984524868242056605194794757427155133906188654244657007280815343379100075714173`
- **Decoded TIPL Tree:** Four depth-1 `CALL` parity/div2 loops implementing exact `(W, Q = 2^(L-3))` binary queue arithmetic (`v = 3`, `0 -> 00`, `1 -> 1101`).
- **Initial State & Stop Variable:** Open seed `"(100)^11"` (`L = 33`): `init = [1227133513, 0, 0, 1, 0, 0, 0, 0, 1073741824, 0]` (`W = 1227133513, one = 1, Q = 2^30 = 1073741824`), `stop_var = 8` (`Q == 0` iff word length `< 3`!).
- **Empirical Trace Law:**
  - Exact Emil Post (1921) open problem! Blind-A4 already verifies halting on `"0100"` (`t = 2`) and formally proves `"110"` non-halting via depth-1 `PeriodicOrbit` + Lean 4; the classic open seed `(100)^11` (`W = 0x49249249, Q = 2^30`) remains undecided after over a century of mathematics.
- **Comparator-Style Immutable Lean 4 `Spec` Template:**
```lean
-- Blind-A4 Open Cryptid Challenge 6: Post 1921 3-Tag (0->00, 1->1101) Spec (immutable)
-- Canonical PID: 62998431687158967123214187881025284885573113066504386682612580030737891078865984524868242056605194794757427155133906188654244657007280815343379100075714173 (515b)
namespace BlindA4Spec

def stepTag3 (w : List Bool) : Option (List Bool) :=
  match w with
  | false :: _ :: _ :: rest => some (rest ++ [false, false])
  | true  :: _ :: _ :: rest => some (rest ++ [true, true, false, true])
  | _ => none

def seed100_11 : List Bool :=
  (List.replicate 11 [true, false, false]).flatten

def aliveAfter : Nat → List Bool → Bool
  | 0, _ => true
  | k + 1, w => match stepTag3 w with
    | none => false
    | some w' => aliveAfter k w'

def TargetProp : Prop := ∀ (t : Nat), aliveAfter t seed100_11 = true

end BlindA4Spec
```
