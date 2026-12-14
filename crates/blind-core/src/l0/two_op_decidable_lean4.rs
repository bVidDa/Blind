//! Standalone Zero-`axiom`, Zero-`sorry`, Zero-`native_decide`, Zero-Mathlib Lean 4.36.0
//! Proof Exporter for the `k >= 3` Universality Lower Bound of Flat `L0` (`all_771_k2_primes_decidable`).
//!
//! Enumerates all `30,105` canonical `k = 2` L0 programs across all of `N` (`PID 19..=6,546,114`),
//! extracts all `771` irreducible `k = 2` primes (widths `2..=8`), synthesizes a verified
//! decidability witness for every prime (`66` `ZeroDelta` + `705` `WeightedBoundedCoreMass` =
//! `562` unit-total + `127` unit-core + `16` weighted in `{1,2,3}^core`), and emits a standalone
//! Lean 4.36.0 module that proves:
//! 1. `zero_delta_decidable`: every zero-delta 2-op program has decidable halting via `2^w` support DFA.
//! 2. `weighted_bounded_core_mass_decidable`: every weighted-core-mass + monotone-latch 2-op program
//!    has decidable halting via explicit `(coreMass + 2)^w + 1` finite pigeonhole step bound.
//! 3. `check_prime_sound`: kernel-verified boolean witness checker soundness.
//! 4. `all_771_k2_primes_decidable`: discharges all `771 / 771` irreducible `k = 2` primes via kernel `decide`.

use core::fmt::Write;

use blind_ir::CompactOp;

use crate::l0::prime_frontier::decode_l0_u64_to_compact;
use crate::l0::prime_sieve::prime_decompose;

const MIN_K2_PID: u64 = 19;
const MAX_K2_PID: u64 = 6_546_114;
const LEAN_CHUNK_SIZE: usize = 50;

const EMPTY_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

/// Decidability witness class for an irreducible `k = 2` L0 prime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TwoOpWitness {
    /// Zero active deltas (both ops have `nsrc == 1`): support mask evolves as a `2^w` DFA.
    ZeroDelta,
    /// Per-op non-increasing weighted core mass (`wt[v] > 0` for core, `0` for monotone latches).
    Weighted(Vec<u8>),
}

/// One canonical irreducible `k = 2` L0 prime together with its verified decidability witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoOpPrimeWitness {
    pub pid: u64,
    pub width: usize,
    pub ops: [CompactOp; 2],
    pub witness: TwoOpWitness,
}

/// Exact census breakdown across all canonical `k = 2` L0 programs in `N`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoOpCensusSummary {
    pub total_k2: usize,
    pub total_primes: usize,
    pub zero_delta: usize,
    pub unit_total: usize,
    pub unit_core: usize,
    pub weighted: usize,
}

fn check_weight_vec(ops: &[CompactOp; 2], width: usize, src_mask: u16, wt: &[u8]) -> bool {
    if wt.len() != width {
        return false;
    }
    for (v, &w) in wt.iter().enumerate().take(width) {
        if ((src_mask >> v) & 1 != 0) && w == 0 {
            return false;
        }
    }
    ops.iter().all(|op| {
        let loss: u32 = op
            .src_slice()
            .iter()
            .map(|&s| u32::from(wt[s as usize]))
            .sum();
        let gain: u32 = op
            .target_slice()
            .iter()
            .map(|&t| u32::from(wt[t as usize]))
            .sum();
        gain <= loss
    })
}

fn synthesize_witness(ops: &[CompactOp; 2], width: usize) -> Option<(TwoOpWitness, u8)> {
    if ops.iter().all(|op| !op.is_delta()) {
        return Some((TwoOpWitness::ZeroDelta, 0));
    }
    let mut src_mask = 0u16;
    for op in ops {
        for &s in op.src_slice() {
            src_mask |= 1u16 << s;
        }
    }
    let ones = vec![1u8; width];
    if check_weight_vec(ops, width, src_mask, &ones) {
        return Some((TwoOpWitness::Weighted(ones), 1));
    }
    let unit_core: Vec<u8> = (0..width)
        .map(|v| u8::from((src_mask >> v) & 1 != 0))
        .collect();
    if check_weight_vec(ops, width, src_mask, &unit_core) {
        return Some((TwoOpWitness::Weighted(unit_core), 2));
    }
    let core_vars: Vec<usize> = (0..width).filter(|&v| (src_mask >> v) & 1 != 0).collect();
    let total = 3usize.pow(core_vars.len() as u32);
    let mut wt = vec![0u8; width];
    for code in 0..total {
        let mut c = code;
        for &v in &core_vars {
            wt[v] = 1 + (c % 3) as u8;
            c /= 3;
        }
        if check_weight_vec(ops, width, src_mask, &wt) {
            return Some((TwoOpWitness::Weighted(wt), 3));
        }
    }
    None
}

/// Enumerate all `30,105` canonical `k = 2` L0 programs (`PID 19..=6,546,114`), filter to the
/// `771` irreducible primes, and synthesize a verified witness for every single prime.
#[must_use]
pub fn enumerate_all_771_k2_primes_with_witnesses() -> (Vec<TwoOpPrimeWitness>, TwoOpCensusSummary)
{
    let mut buf = [EMPTY_OP; 32];
    let mut out = Vec::with_capacity(771);
    let mut summary = TwoOpCensusSummary {
        total_k2: 0,
        total_primes: 0,
        zero_delta: 0,
        unit_total: 0,
        unit_core: 0,
        weighted: 0,
    };
    for pid in MIN_K2_PID..=MAX_K2_PID {
        let Some((len, width)) = decode_l0_u64_to_compact(pid, &mut buf) else {
            continue;
        };
        if len != 2 {
            continue;
        }
        summary.total_k2 += 1;
        let ops = [buf[0], buf[1]];
        if !prime_decompose(&ops, width).is_irreducible_prime {
            continue;
        }
        summary.total_primes += 1;
        let (witness, bucket) = synthesize_witness(&ops, width).expect(
            "every irreducible k=2 L0 prime has a ZeroDelta or WeightedBoundedCoreMass witness",
        );
        match bucket {
            0 => summary.zero_delta += 1,
            1 => summary.unit_total += 1,
            2 => summary.unit_core += 1,
            _ => summary.weighted += 1,
        }
        out.push(TwoOpPrimeWitness {
            pid,
            width,
            ops,
            witness,
        });
    }
    (out, summary)
}

fn fmt_list<T: core::fmt::Display>(xs: &[T]) -> String {
    let mut s = String::from("[");
    for (i, v) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{v}");
    }
    s.push(']');
    s
}

fn fmt_op(op: &CompactOp) -> String {
    format!(
        "⟨{}, {}, {}⟩",
        fmt_list(op.src_slice()),
        fmt_list(op.guard_slice()),
        fmt_list(op.target_slice())
    )
}

const LEAN4_THEORY_PREAMBLE: &str = r#"-- Auto-generated by Blind v2.7.0 `two_op_decidable_lean4` (Lean 4.36.0)
-- Standalone kernel-checked proof of `all_771_k2_primes_decidable` (formal `k >= 3` L0 lower bound).
namespace BlindTwoOpDecidable
abbrev State := Nat -> Nat
structure Op where
  srcs : List Nat
  guards : List Nat
  tgts : List Nat
  deriving DecidableEq, Repr
structure Prime2Op where
  pid : Nat
  width : Nat
  op0 : Op
  op1 : Op
  deriving DecidableEq, Repr
inductive Witness2Op where
  | zeroDelta
  | weighted (wt : List Nat)
  deriving DecidableEq, Repr
def guardsHold (gs : List Nat) (s : State) : Bool :=
  gs.all (fun g => decide (0 < s g))
def fireAmt (srcs : List Nat) (s : State) : Nat :=
  match srcs with
  | [a] => s a
  | [a, b] => Nat.min (s a) (s b)
  | _ => 0
def subVars (xs : List Nat) (d : Nat) (s : State) : State :=
  match xs with
  | [] => s
  | x :: rest => subVars rest d (fun v => if v = x then s v - d else s v)
def addVars (xs : List Nat) (d : Nat) (s : State) : State :=
  match xs with
  | [] => s
  | x :: rest => addVars rest d (fun v => if v = x then s v + d else s v)
def stepOp (op : Op) (s : State) : State :=
  if guardsHold op.guards s then
    let d := fireAmt op.srcs s
    addVars op.tgts d (subVars op.srcs d s)
  else
    s
def stepL0 (p : Prime2Op) (s : State) : State :=
  stepOp p.op1 (stepOp p.op0 s)
def evalN (p : Prime2Op) : Nat -> State -> State
  | 0, s => s
  | n + 1, s => evalN p n (stepL0 p s)
def Halts (p : Prime2Op) (sv : Nat) (s : State) : Prop :=
  ∃ t, evalN p t s sv = 0
def haltsWithinBool (p : Prime2Op) (sv : Nat) (s : State) : Nat -> Bool
  | 0 => false
  | k + 1 => decide (evalN p k s sv = 0) || haltsWithinBool p sv s k
theorem haltsWithinBool_eq_true (p : Prime2Op) (sv : Nat) (s : State) (B : Nat) :
    haltsWithinBool p sv s B = true ↔ ∃ t, t < B ∧ evalN p t s sv = 0 := by
  induction B with
  | zero => simp [haltsWithinBool]
  | succ k ih =>
    simp only [haltsWithinBool, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro h; cases h with
      | inl hk => exact ⟨k, Nat.lt_succ_self _, hk⟩
      | inr hlt => obtain ⟨t, ht, hz⟩ := hlt; exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self _), hz⟩
    · intro ⟨t, ht, hz⟩
      by_cases he : t = k
      · subst he; exact Or.inl hz
      · exact Or.inr ⟨t, by omega, hz⟩
def HaltingDecidable (p : Prime2Op) : Prop :=
  ∃ bound : State -> Nat, ∀ (sv : Nat) (s : State),
    Halts p sv s ↔ haltsWithinBool p sv s (bound s) = true
def allLt (w : Nat) (xs : List Nat) : Bool := xs.all (fun v => decide (v < w))
def nodupBool : List Nat -> Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs
def disjointBool (xs ys : List Nat) : Bool := xs.all (fun x => !(ys.contains x))
def validOp (w : Nat) (op : Op) : Bool :=
  (op.srcs.length == 1 || op.srcs.length == 2) &&
  nodupBool op.srcs && nodupBool op.tgts && disjointBool op.srcs op.tgts &&
  allLt w op.srcs && allLt w op.guards && allLt w op.tgts
def checkZeroDeltaOp (w : Nat) (op : Op) : Bool := validOp w op && (op.srcs.length == 1)
def checkZeroDelta (p : Prime2Op) : Bool := checkZeroDeltaOp p.width p.op0 && checkZeroDeltaOp p.width p.op1
def wtVal (wt : List Nat) (v : Nat) : Nat := wt.getD v 0
def sumWt (wt : List Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => wtVal wt x + sumWt wt xs
def checkWeightedOp (w : Nat) (wt : List Nat) (op : Op) : Bool :=
  validOp w op && op.srcs.all (fun v => decide (0 < wtVal wt v)) &&
  decide (sumWt wt op.tgts ≤ sumWt wt op.srcs)
def checkWeighted (p : Prime2Op) (wt : List Nat) : Bool :=
  decide (wt.length = p.width) && checkWeightedOp p.width wt p.op0 && checkWeightedOp p.width wt p.op1
def checkPrime (p : Prime2Op) (w : Witness2Op) : Bool :=
  match w with
  | .zeroDelta => checkZeroDelta p
  | .weighted wt => checkWeighted p wt
private def findEq (f : Nat -> Nat) (target : Nat) : Nat -> Option Nat
  | 0 => none
  | m + 1 => if f m = target then some m else findEq f target m
private theorem findEq_some {f : Nat -> Nat} {target m i : Nat}
    (h : findEq f target m = some i) : i < m ∧ f i = target := by
  induction m with
  | zero => simp [findEq] at h
  | succ k ih =>
    simp only [findEq] at h; split at h
    · injection h with hi; subst hi; exact ⟨Nat.lt_succ_self _, ‹_›⟩
    · have ⟨hlt, heq⟩ := ih h; exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), heq⟩
private theorem findEq_none {f : Nat -> Nat} {target m : Nat}
    (h : findEq f target m = none) : ∀ i, i < m → f i ≠ target := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [findEq] at h; split at h
    · cases h
    · intro i hi; by_cases he : i = k
      · subst he; assumption
      · exact ih h i (by omega)
theorem nat_pigeonhole :
    ∀ (N : Nat) (f : Nat -> Nat), (∀ i, i ≤ N → f i < N) →
      ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N; induction N with
  | zero => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro f hf
    cases hfind : findEq f (f (k + 1)) (k + 1) with
    | some i => have ⟨hlt, heq⟩ := findEq_some hfind; exact ⟨i, k + 1, hlt, Nat.le_refl _, heq⟩
    | none =>
      have hne := findEq_none hfind
      let g : Nat -> Nat := fun i => if f i < f (k + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ k → g i < k := by
        intro i hi
        have h1 : f i < k + 1 := hf i (by omega)
        have h2 : f i ≠ f (k + 1) := hne i (by omega)
        have h3 : f (k + 1) < k + 1 := hf (k + 1) (Nat.le_refl _)
        dsimp only [g]; split <;> omega
      obtain ⟨i, j, hij, hjk, hgeq⟩ := ih g hg
      have hni : f i ≠ f (k + 1) := hne i (by omega)
      have hnj : f j ≠ f (k + 1) := hne j (by omega)
      have hfeq : f i = f j := by dsimp only [g] at hgeq; split at hgeq <;> split at hgeq <;> omega
      exact ⟨i, j, hij, by omega, hfeq⟩
def encBase (base : Nat) : Nat -> State -> Nat
  | 0, _ => 0
  | w + 1, s => encBase base w s * base + s w
private theorem encBase_lt (base : Nat) :
    ∀ (w : Nat) (s : State), (∀ v, v < w → s v < base) → encBase base w s < base ^ w := by
  intro w; induction w with
  | zero => intro _ _; simp [encBase]
  | succ k ih =>
    intro s hs
    have h1 := ih s (fun v hv => hs v (by omega))
    have h2 : s k < base := hs k (Nat.lt_succ_self _)
    simp only [encBase, Nat.pow_succ]
    have h4 : (encBase base k s + 1) * base ≤ base ^ k * base := Nat.mul_le_mul_right base h1
    rw [Nat.add_mul, Nat.one_mul] at h4; omega
private theorem encBase_inj (base : Nat) :
    ∀ (w : Nat) (s1 s2 : State),
      (∀ v, v < w → s1 v < base) → (∀ v, v < w → s2 v < base) →
      encBase base w s1 = encBase base w s2 → ∀ v, v < w → s1 v = s2 v := by
  intro w; induction w with
  | zero => intro _ _ _ _ _ v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ k ih =>
    intro s1 s2 h1 h2 heq v hv
    simp only [encBase] at heq
    have hk1 : s1 k < base := h1 k (Nat.lt_succ_self _)
    have hk2 : s2 k < base := h2 k (Nat.lt_succ_self _)
    have hq1 : (encBase base k s1 * base + s1 k) / base = encBase base k s1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk1, Nat.add_zero]
    have hq2 : (encBase base k s2 * base + s2 k) / base = encBase base k s2 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk2, Nat.add_zero]
    have hq : encBase base k s1 = encBase base k s2 := by rw [← hq1, heq, hq2]
    have hrem : s1 k = s2 k := by rw [hq] at heq; omega
    by_cases hvk : v = k
    · subst hvk; exact hrem
    · exact ih s1 s2 (fun u hu => h1 u (by omega)) (fun u hu => h2 u (by omega)) hq v (by omega)
private theorem evalN_add (p : Prime2Op) (a b : Nat) (s : State) :
    evalN p (a + b) s = evalN p b (evalN p a s) := by
  induction a generalizing s with
  | zero => simp [evalN]
  | succ n ih =>
    have h : n + 1 + b = (n + b) + 1 := by omega
    rw [h, evalN]; exact ih (stepL0 p s)
private theorem proj_evalN (p : Prime2Op) (proj : State -> State)
    (hidem : ∀ s, proj (proj s) = proj s)
    (hstep : ∀ s, proj (stepL0 p s) = proj (stepL0 p (proj s))) :
    ∀ (t : Nat) (s : State), proj (evalN p t s) = proj (evalN p t (proj s)) := by
  intro t; induction t with
  | zero => intro s; simp only [evalN, hidem]
  | succ n ih => intro s; simp only [evalN]; rw [ih (stepL0 p s), hstep s, ← ih (stepL0 p (proj s))]
private theorem proj_periodic (p : Prime2Op) (proj : State -> State)
    (hidem : ∀ s, proj (proj s) = proj s)
    (hstep : ∀ s, proj (stepL0 p s) = proj (stepL0 p (proj s)))
    (s0 : State) (i j : Nat) (hij : i < j)
    (heq : proj (evalN p i s0) = proj (evalN p j s0)) :
    ∀ t, ∃ t', t' < j ∧ proj (evalN p t s0) = proj (evalN p t' s0) := by
  have hshift : ∀ r, proj (evalN p (i + r) s0) = proj (evalN p (j + r) s0) := by
    intro r
    rw [evalN_add, evalN_add, proj_evalN p proj hidem hstep r (evalN p i s0),
        heq, ← proj_evalN p proj hidem hstep r (evalN p j s0)]
  intro t; refine Nat.strongRecOn t ?_; intro n ih
  by_cases hlt : n < j
  · exact ⟨n, hlt, rfl⟩
  · obtain ⟨t', ht', ht'eq⟩ := ih (i + (n - j)) (by omega)
    refine ⟨t', ht', ?_⟩
    have hnj : j + (n - j) = n := by omega
    rw [← ht'eq]; have hs := hshift (n - j); rw [hnj] at hs; exact hs.symm
private theorem decidable_of_finite_proj (p : Prime2Op) (proj : State -> State) (baseOf : State -> Nat)
    (hidem : ∀ s, proj (proj s) = proj s)
    (hstep : ∀ s, proj (stepL0 p s) = proj (stepL0 p (proj s)))
    (hzero : ∀ s v, v < p.width → (proj s v = 0 ↔ s v = 0))
    (hout : ∀ s v, ¬(v < p.width) → stepL0 p s v = s v)
    (hzero_ge : ∀ s v, ¬(v < p.width) → proj s v = 0)
    (hbound : ∀ s t v, v < p.width → proj (evalN p t s) v < baseOf s) :
    HaltingDecidable p := by
  refine ⟨fun s => baseOf s ^ p.width + 1, ?_⟩
  intro sv s0; rw [haltsWithinBool_eq_true]
  by_cases hsv : sv < p.width
  · let base := baseOf s0; let B := base ^ p.width
    constructor
    · intro ⟨t, ht⟩
      have hlt_all : ∀ k, k ≤ B → encBase base p.width (proj (evalN p k s0)) < B :=
        fun k _ => encBase_lt base p.width _ (hbound s0 k)
      obtain ⟨i, j, hij, hjB, henc⟩ := nat_pigeonhole B (fun k => encBase base p.width (proj (evalN p k s0))) hlt_all
      have hpeq : proj (evalN p i s0) = proj (evalN p j s0) := by
        funext v; by_cases hv : v < p.width
        · exact encBase_inj base p.width _ _ (hbound s0 i) (hbound s0 j) henc v hv
        · rw [hzero_ge _ v hv, hzero_ge _ v hv]
      obtain ⟨t', ht'j, hpt'⟩ := proj_periodic p proj hidem hstep s0 i j hij hpeq t
      refine ⟨t', by dsimp only [B, base] at *; omega, ?_⟩
      rw [← hzero (evalN p t' s0) sv hsv, ← hpt', hzero (evalN p t s0) sv hsv]; exact ht
    · intro ⟨t, _, ht⟩; exact ⟨t, ht⟩
  · have hconst : ∀ t, evalN p t s0 sv = s0 sv := by
      intro t; induction t generalizing s0 with
      | zero => rfl
      | succ k ih => rw [evalN, ih (stepL0 p s0), hout s0 sv hsv]
    constructor
    · intro ⟨t, ht⟩; refine ⟨0, Nat.zero_lt_succ _, ?_⟩; rwa [hconst t] at ht
    · intro ⟨t, _, ht⟩; exact ⟨t, ht⟩
private theorem subVars_other (xs : List Nat) (d : Nat) (s : State) (v : Nat)
    (hv : xs.contains v = false) : subVars xs d s v = s v := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
    simp only [subVars]; rw [ih _ hv.2]; have hne : v ≠ x := fun h => hv.1 h; simp [hne]
private theorem addVars_other (xs : List Nat) (d : Nat) (s : State) (v : Nat)
    (hv : xs.contains v = false) : addVars xs d s v = s v := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
    simp only [addVars]; rw [ih _ hv.2]; have hne : v ≠ x := fun h => hv.1 h; simp [hne]
private theorem addVars_mem (xs : List Nat) (d : Nat) (s : State) (v : Nat)
    (hv : xs.contains v = true) : s v + d ≤ addVars xs d s v := by
  induction xs generalizing s with
  | nil => simp at hv
  | cons x rest ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hv; simp only [addVars]
    cases hv with
    | inl heq =>
      subst heq
      have hge : ∀ (ys : List Nat) (st : State), st v ≤ addVars ys d st v := by
        intro ys; induction ys with
        | nil => intro st; exact Nat.le_refl _
        | cons y r ihr =>
          intro st; simp only [addVars]
          have h1 : st v ≤ (if v = y then st v + d else st v) := by split <;> omega
          exact Nat.le_trans h1 (ihr (fun u => if u = y then st u + d else st u))
      simpa using hge rest (fun u => if u = v then s u + d else s u)
    | inr hmem =>
      have h1 := ih (fun u => if u = x then s u + d else s u) hmem
      by_cases hvx : v = x
      · subst hvx; simp only [ite_true] at h1; omega
      · simp only [hvx, ite_false] at h1; exact h1
private theorem allLt_contains_false {w : Nat} {xs : List Nat} (hlt : allLt w xs = true)
    {v : Nat} (hv : ¬(v < w)) : xs.contains v = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨by omega, ih hlt.2⟩
private theorem stepOp_out {w : Nat} {op : Op} (hvop : validOp w op = true)
    (s : State) (v : Nat) (hv : ¬(v < w)) : stepOp op s v = s v := by
  simp only [validOp, Bool.and_eq_true] at hvop
  have hsrcs := allLt_contains_false hvop.1.1.2 hv
  have htgts := allLt_contains_false hvop.2 hv
  unfold stepOp; split
  · rw [addVars_other _ _ _ v htgts, subVars_other _ _ _ v hsrcs]
  · rfl
private theorem guardsHold_ext (gs : List Nat) (s1 s2 : State)
    (h : ∀ g, gs.contains g = true → (0 < s1 g ↔ 0 < s2 g)) :
    guardsHold gs s1 = guardsHold gs s2 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [guardsHold, List.all_cons]
    have hg : decide (0 < s1 g) = decide (0 < s2 g) := by
      have := h g (by simp); by_cases h1 : 0 < s1 g
      · have h2 := this.mp h1; simp [h1, h2]
      · have h2 : ¬(0 < s2 g) := fun x => h1 (this.mpr x); simp [h1, h2]
    have hrest : rest.all (fun g => decide (0 < s1 g)) = rest.all (fun g => decide (0 < s2 g)) :=
      ih (fun u hu => h u (List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp hu))))
    rw [hg, hrest]
def projBool (w : Nat) (s : State) : State :=
  fun v => if v < w then (if 0 < s v then 1 else 0) else 0
private theorem projBool_idem (w : Nat) (s : State) : projBool w (projBool w s) = projBool w s := by
  funext v; simp only [projBool]; by_cases hv : v < w
  · simp only [hv, ite_true]; split <;> simp
  · simp [hv]
private theorem projBool_stepOp (w : Nat) (op : Op) (hok : checkZeroDeltaOp w op = true) (s : State) :
    projBool w (stepOp op s) = projBool w (stepOp op (projBool w s)) := by
  simp only [checkZeroDeltaOp, validOp, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hdisj⟩, hlt_s⟩, hlt_g⟩, _⟩, hlen1⟩ := hok
  cases hsrcs : op.srcs with
  | nil => simp [hsrcs] at hlen1
  | cons a rest =>
    cases rest with
    | cons _ _ => simp [hsrcs] at hlen1
    | nil =>
      have ha_lt : a < w := by
        simp only [hsrcs, allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt_s; exact hlt_s.1
      have ha_not_tgt : op.tgts.contains a = false := by
        simp only [hsrcs, disjointBool, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hdisj; exact hdisj.1
      have hge : guardsHold op.guards s = guardsHold op.guards (projBool w s) := by
        apply guardsHold_ext; intro g hg
        have hg_lt : g < w := of_decide_eq_true ((List.all_eq_true.mp hlt_g) g (List.contains_iff_mem.mp hg))
        simp only [projBool, hg_lt, ite_true]; split <;> omega
      funext v; unfold stepOp; rw [← hge]
      by_cases hgrd : guardsHold op.guards s = true
      · simp only [hgrd, ite_true, hsrcs, fireAmt, subVars, projBool]
        by_cases hv : v < w
        · simp only [hv, ite_true]
          by_cases hva : v = a
          · subst hva; rw [addVars_other _ _ _ v ha_not_tgt, addVars_other _ _ _ v ha_not_tgt]; simp
          · by_cases hvt : op.tgts.contains v = true
            · by_cases hsa : 0 < s a
              · have h1 := addVars_mem op.tgts (s a) (fun u => if u = a then s u - s a else s u) v hvt
                have h2 := addVars_mem op.tgts (if 0 < s a then 1 else 0)
                  (fun u => if u = a then (if u < w then if 0 < s u then 1 else 0 else 0) - (if 0 < s a then 1 else 0) else (if u < w then if 0 < s u then 1 else 0 else 0)) v hvt
                simp only [ha_lt, ite_true, hsa] at h1 h2 ⊢
                have hp1 : 0 < addVars op.tgts (s a) (fun u => if u = a then s u - s a else s u) v := by omega
                have hp2 : 0 < addVars op.tgts 1 (fun u => if u = a then (if u < w then if 0 < s u then 1 else 0 else 0) - 1 else (if u < w then if 0 < s u then 1 else 0 else 0)) v := by omega
                simp [hp1, hp2]
              · have hsa0 : s a = 0 := by omega
                have hadd0 : ∀ (ys : List Nat) (st : State), addVars ys 0 st v = st v := by
                  intro ys; induction ys with
                  | nil => intro st; rfl
                  | cons y r ihr => intro st; simp only [addVars]; rw [ihr]; split <;> omega
                simp only [hsa0, Nat.lt_irrefl, ite_false, ha_lt, ite_true]; rw [hadd0, hadd0]
                simp only [hva, ite_false, hv, ite_true]; split <;> simp
            · have hvtf : op.tgts.contains v = false := by cases h : op.tgts.contains v <;> simp_all
              rw [addVars_other _ _ _ v hvtf, addVars_other _ _ _ v hvtf]
              simp only [hva, ite_false, hv, ite_true]; split <;> simp
        · simp [hv]
      · simp only [hgrd, Bool.false_eq_true, ite_false]; exact congrFun (projBool_idem w s).symm v
theorem zero_delta_decidable (p : Prime2Op) (h : checkZeroDelta p = true) :
    HaltingDecidable p := by
  simp only [checkZeroDelta, Bool.and_eq_true] at h
  have hv0 : validOp p.width p.op0 = true := (Bool.and_eq_true _ _ |>.mp h.1).1
  have hv1 : validOp p.width p.op1 = true := (Bool.and_eq_true _ _ |>.mp h.2).1
  apply decidable_of_finite_proj p (projBool p.width) (fun _ => 2) (projBool_idem p.width)
  · intro s; unfold stepL0
    rw [projBool_stepOp p.width p.op1 h.2, projBool_stepOp p.width p.op0 h.1, ← projBool_stepOp p.width p.op1 h.2]
  · intro s v hv; simp only [projBool, hv, ite_true]; split <;> omega
  · intro s v hv; unfold stepL0; rw [stepOp_out hv1 _ v hv, stepOp_out hv0 _ v hv]
  · intro s v hv; simp [projBool, hv]
  · intro s t v hv; simp only [projBool, hv, ite_true]; split <;> omega
def projWt (w : Nat) (wt : List Nat) (s : State) : State :=
  fun v => if v < w then (if 0 < wtVal wt v then s v else if 0 < s v then 1 else 0) else 0
def coreMass (wt : List Nat) : Nat -> State -> Nat
  | 0, _ => 0
  | n + 1, s => coreMass wt n s + wtVal wt n * s n
private theorem projWt_idem (w : Nat) (wt : List Nat) (s : State) :
    projWt w wt (projWt w wt s) = projWt w wt s := by
  funext v; simp only [projWt]; by_cases hv : v < w
  · simp only [hv, ite_true]; by_cases hw : 0 < wtVal wt v
    · simp [hw]
    · simp only [hw, ite_false]; split <;> simp
  · simp [hv]
private theorem coreMass_sub_one (wt : List Nat) (w a d : Nat) (s : State)
    (ha : a < w) (hd : d ≤ s a) :
    coreMass wt w (fun v => if v = a then s v - d else s v) + wtVal wt a * d = coreMass wt w s := by
  induction w with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [coreMass]; by_cases hak : a = k
    · subst hak
      have hgen : ∀ n, n ≤ a → coreMass wt n (fun v => if v = a then s v - d else s v) = coreMass wt n s := by
        intro n hn; induction n with
        | zero => rfl
        | succ m ihm =>
          simp only [coreMass]; rw [ihm (by omega)]
          have hne : m ≠ a := by omega
          simp [hne]
      rw [hgen a (Nat.le_refl _)]; simp only [ite_true]
      have hmul : wtVal wt a * (s a - d) + wtVal wt a * d = wtVal wt a * s a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hd]
      omega
    · have hne : k ≠ a := fun h => hak h.symm
      simp only [hne, ite_false]; have h1 := ih (by omega); omega
private theorem coreMass_add_one (wt : List Nat) (w a d : Nat) (s : State) (ha : a < w) :
    coreMass wt w (fun v => if v = a then s v + d else s v) = coreMass wt w s + wtVal wt a * d := by
  induction w with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [coreMass]; by_cases hak : a = k
    · subst hak
      have hgen : ∀ n, n ≤ a → coreMass wt n (fun v => if v = a then s v + d else s v) = coreMass wt n s := by
        intro n hn; induction n with
        | zero => rfl
        | succ m ihm =>
          simp only [coreMass]; rw [ihm (by omega)]
          have hne : m ≠ a := by omega
          simp [hne]
      rw [hgen a (Nat.le_refl _)]; simp only [ite_true]; rw [Nat.mul_add]; omega
    · have hne : k ≠ a := fun h => hak h.symm
      simp only [hne, ite_false]; rw [ih (by omega)]; omega
private theorem coreMass_subVars (wt : List Nat) (w : Nat) (xs : List Nat) (d : Nat) (s : State)
    (hnd : nodupBool xs = true) (hlt : allLt w xs = true)
    (hle : ∀ x, xs.contains x = true → d ≤ s x) :
    coreMass wt w (subVars xs d s) + sumWt wt xs * d = coreMass wt w s := by
  induction xs generalizing s with
  | nil => simp [subVars, sumWt]
  | cons x rest ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    simp only [subVars, sumWt]
    have hdx : d ≤ s x := hle x (by simp)
    have hle' : ∀ y, rest.contains y = true → d ≤ (if y = x then s y - d else s y) := by
      intro y hy
      have hne : y ≠ x := by intro heq; subst heq; rw [hnd.1] at hy; cases hy
      simp only [hne, ite_false]
      exact hle y (List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp hy)))
    have h1 := ih (fun v => if v = x then s v - d else s v) hnd.2 hlt.2 hle'
    have h2 := coreMass_sub_one wt w x d s hlt.1 hdx
    rw [Nat.add_mul]; omega
private theorem coreMass_addVars (wt : List Nat) (w : Nat) (xs : List Nat) (d : Nat) (s : State)
    (hlt : allLt w xs = true) :
    coreMass wt w (addVars xs d s) = coreMass wt w s + sumWt wt xs * d := by
  induction xs generalizing s with
  | nil => simp [addVars, sumWt]
  | cons x rest ih =>
    simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    simp only [addVars, sumWt]
    rw [ih _ hlt.2, coreMass_add_one wt w x d s hlt.1, Nat.add_mul]; omega
private theorem fireAmt_le_mem (srcs : List Nat) (s : State)
    (hlen : (srcs.length == 1 || srcs.length == 2) = true) :
    ∀ x, srcs.contains x = true → fireAmt srcs s ≤ s x := by
  cases srcs with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      intro x hx; simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hx
      subst hx; simp [fireAmt]
    | cons b tail =>
      cases tail with
      | nil =>
        intro x hx; simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx
        simp only [fireAmt]; cases hx with
        | inl h => subst h; exact Nat.min_le_left _ _
        | inr h => subst h; exact Nat.min_le_right _ _
      | cons _ _ => simp at hlen
private theorem coreMass_stepOp_le (w : Nat) (wt : List Nat) (op : Op)
    (hok : checkWeightedOp w wt op = true) (s : State) :
    coreMass wt w (stepOp op s) ≤ coreMass wt w s := by
  simp only [checkWeightedOp, validOp, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hnd_s⟩, _⟩, _⟩, hlt_s⟩, _⟩, hlt_t⟩, _⟩, hwt_le⟩ := hok
  unfold stepOp; split
  · dsimp only
    have hsub := coreMass_subVars wt w op.srcs (fireAmt op.srcs s) s hnd_s hlt_s (fireAmt_le_mem op.srcs s hlen)
    have hadd := coreMass_addVars wt w op.tgts (fireAmt op.srcs s) (subVars op.srcs (fireAmt op.srcs s) s) hlt_t
    have hmul : sumWt wt op.tgts * fireAmt op.srcs s ≤ sumWt wt op.srcs * fireAmt op.srcs s :=
      Nat.mul_le_mul_right _ hwt_le
    omega
  · exact Nat.le_refl _
private theorem coreMass_term_le (wt : List Nat) :
    ∀ (w v : Nat) (s : State), v < w → wtVal wt v * s v ≤ coreMass wt w s := by
  intro w; induction w with
  | zero => intro v _ hv; exact absurd hv (Nat.not_lt_zero _)
  | succ k ih =>
    intro v s hv; simp only [coreMass]
    by_cases hvk : v = k
    · subst hvk; omega
    · have h1 := ih v s (by omega); omega
private theorem subVars_eq_on (xs : List Nat) (d : Nat) (s1 s2 : State) (v : Nat)
    (h : s1 v = s2 v) : subVars xs d s1 v = subVars xs d s2 v := by
  induction xs generalizing s1 s2 with
  | nil => exact h
  | cons x rest ih =>
    simp only [subVars]; apply ih
    by_cases hvx : v = x
    · subst hvx; simp [h]
    · simp [hvx, h]
private theorem addVars_eq_on (xs : List Nat) (d : Nat) (s1 s2 : State) (v : Nat)
    (h : s1 v = s2 v) : addVars xs d s1 v = addVars xs d s2 v := by
  induction xs generalizing s1 s2 with
  | nil => exact h
  | cons x rest ih =>
    simp only [addVars]; apply ih
    by_cases hvx : v = x
    · subst hvx; simp [h]
    · simp [hvx, h]
private theorem addVars_pos_iff (xs : List Nat) (d : Nat) (s1 s2 : State) (v : Nat)
    (h : 0 < s1 v ↔ 0 < s2 v) : 0 < addVars xs d s1 v ↔ 0 < addVars xs d s2 v := by
  induction xs generalizing s1 s2 with
  | nil => exact h
  | cons x rest ih =>
    simp only [addVars]; apply ih; by_cases hvx : v = x
    · subst hvx; simp only [ite_true]; omega
    · simp only [hvx, ite_false]; exact h
private theorem projWt_stepOp (w : Nat) (wt : List Nat) (op : Op)
    (hok : checkWeightedOp w wt op = true) (s : State) :
    projWt w wt (stepOp op s) = projWt w wt (stepOp op (projWt w wt s)) := by
  simp only [checkWeightedOp, validOp, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlt_s⟩, hlt_g⟩, _⟩, hsrc_core⟩, _⟩ := hok
  have hge : guardsHold op.guards s = guardsHold op.guards (projWt w wt s) := by
    apply guardsHold_ext; intro g hg
    have hg_lt : g < w := of_decide_eq_true ((List.all_eq_true.mp hlt_g) g (List.contains_iff_mem.mp hg))
    simp only [projWt, hg_lt, ite_true]; split <;> (try split) <;> omega
  have hsrc_eq : ∀ x, op.srcs.contains x = true → projWt w wt s x = s x := by
    intro x hx
    have hm := List.contains_iff_mem.mp hx
    have hlt := of_decide_eq_true ((List.all_eq_true.mp hlt_s) x hm)
    have hwt := of_decide_eq_true ((List.all_eq_true.mp hsrc_core) x hm)
    simp [projWt, hlt, hwt]
  have hfire : fireAmt op.srcs (projWt w wt s) = fireAmt op.srcs s := by
    cases hxs : op.srcs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp only [fireAmt]; exact hsrc_eq a (by simp [hxs])
      | cons b tail =>
        cases tail with
        | nil => simp only [fireAmt]; rw [hsrc_eq a (by simp [hxs]), hsrc_eq b (by simp [hxs])]
        | cons _ _ => rfl
  funext v; unfold stepOp; rw [← hge]
  by_cases hgrd : guardsHold op.guards s = true
  · simp only [hgrd, ite_true, hfire, projWt]
    by_cases hv : v < w
    · simp only [hv, ite_true]
      by_cases hwv : 0 < wtVal wt v
      · simp only [hwv, ite_true]
        apply addVars_eq_on; apply subVars_eq_on; simp [projWt, hv, hwv]
      · simp only [hwv, ite_false]
        have hnot_src : op.srcs.contains v = false := by
          cases hc : op.srcs.contains v with
          | false => rfl
          | true =>
            exact absurd (of_decide_eq_true ((List.all_eq_true.mp hsrc_core) v (List.contains_iff_mem.mp hc))) hwv
        have hpos : 0 < addVars op.tgts (fireAmt op.srcs s) (subVars op.srcs (fireAmt op.srcs s) s) v ↔
            0 < addVars op.tgts (fireAmt op.srcs s) (subVars op.srcs (fireAmt op.srcs s) (projWt w wt s)) v := by
          apply addVars_pos_iff
          rw [subVars_other _ _ _ v hnot_src, subVars_other _ _ _ v hnot_src]
          simp only [projWt, hv, ite_true, hwv, ite_false]; split <;> omega
        by_cases h1 : 0 < addVars op.tgts (fireAmt op.srcs s) (subVars op.srcs (fireAmt op.srcs s) s) v
        · have h2 := hpos.mp h1; simp [h1, h2]
        · have h2 : ¬(0 < addVars op.tgts (fireAmt op.srcs s) (subVars op.srcs (fireAmt op.srcs s) (projWt w wt s)) v) :=
            fun x => h1 (hpos.mpr x)
          simp [h1, h2]
    · simp [hv]
  · simp only [hgrd, Bool.false_eq_true, ite_false]; exact congrFun (projWt_idem w wt s).symm v
theorem weighted_bounded_core_mass_decidable (p : Prime2Op) (wt : List Nat)
    (h : checkWeighted p wt = true) : HaltingDecidable p := by
  simp only [checkWeighted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hok0⟩, hok1⟩ := h
  have hv0 : validOp p.width p.op0 = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hok0).1).1
  have hv1 : validOp p.width p.op1 = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hok1).1).1
  have hmass_step : ∀ s, coreMass wt p.width (stepL0 p s) ≤ coreMass wt p.width s := by
    intro s; unfold stepL0
    exact Nat.le_trans (coreMass_stepOp_le p.width wt p.op1 hok1 _) (coreMass_stepOp_le p.width wt p.op0 hok0 s)
  have hmass_eval : ∀ t s, coreMass wt p.width (evalN p t s) ≤ coreMass wt p.width s := by
    intro t; induction t with
    | zero => intro s; exact Nat.le_refl _
    | succ k ih => intro s; rw [evalN]; exact Nat.le_trans (ih (stepL0 p s)) (hmass_step s)
  apply decidable_of_finite_proj p (projWt p.width wt) (fun s => coreMass wt p.width s + 2) (projWt_idem p.width wt)
  · intro s; unfold stepL0
    rw [projWt_stepOp p.width wt p.op1 hok1, projWt_stepOp p.width wt p.op0 hok0,
        ← projWt_stepOp p.width wt p.op1 hok1]
  · intro s v hv; simp only [projWt, hv, ite_true]
    by_cases hw : 0 < wtVal wt v
    · simp [hw]
    · simp only [hw, ite_false]; split <;> omega
  · intro s v hv; unfold stepL0; rw [stepOp_out hv1 _ v hv, stepOp_out hv0 _ v hv]
  · intro s v hv; simp [projWt, hv]
  · intro s t v hv
    simp only [projWt, hv, ite_true]
    by_cases hw : 0 < wtVal wt v
    · simp only [hw, ite_true]
      have h1 : evalN p t s v ≤ wtVal wt v * evalN p t s v := by
        simpa using Nat.mul_le_mul_right (evalN p t s v) hw
      have h2 := coreMass_term_le wt p.width v (evalN p t s) hv
      have h3 := hmass_eval t s; omega
    · simp only [hw, ite_false]; split <;> omega
theorem check_prime_sound (p : Prime2Op) (w : Witness2Op)
    (h : checkPrime p w = true) : HaltingDecidable p := by
  cases w with
  | zeroDelta => exact zero_delta_decidable p h
  | weighted wt => exact weighted_bounded_core_mass_decidable p wt h
private theorem list_all_check_sound (xs : List (Prime2Op × Witness2Op))
    (h : xs.all (fun pw => checkPrime pw.1 pw.2) = true) :
    ∀ pw ∈ xs, HaltingDecidable pw.1 := by
  intro pw hmem
  exact check_prime_sound pw.1 pw.2 ((List.all_eq_true.mp h) pw hmem)
"#;

/// Export the complete standalone Lean 4.36.0 proof (`namespace BlindTwoOpDecidable`) discharging
/// all `771 / 771` irreducible `k = 2` L0 primes via kernel `decide` (zero `sorry`, zero custom
/// `axiom`, zero `native_decide`, zero Mathlib).
#[must_use]
pub fn export_two_op_decidable_lean4() -> String {
    let (primes, summary) = enumerate_all_771_k2_primes_with_witnesses();
    debug_assert_eq!(summary.total_k2, 30_105);
    debug_assert_eq!(summary.total_primes, 771);
    let mut s = String::with_capacity(140_000);
    s.push_str(LEAN4_THEORY_PREAMBLE);

    let chunks: Vec<&[TwoOpPrimeWitness]> = primes.chunks(LEAN_CHUNK_SIZE).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        let _ = writeln!(s, "def primesChunk{ci} : List (Prime2Op × Witness2Op) := [");
        for (i, item) in chunk.iter().enumerate() {
            let wit = match &item.witness {
                TwoOpWitness::ZeroDelta => ".zeroDelta".to_string(),
                TwoOpWitness::Weighted(wt) => format!(".weighted {}", fmt_list(wt)),
            };
            let comma = if i + 1 == chunk.len() { "" } else { "," };
            let _ = writeln!(
                s,
                "  (⟨{}, {}, {}, {}⟩, {wit}){comma}",
                item.pid,
                item.width,
                fmt_op(&item.ops[0]),
                fmt_op(&item.ops[1])
            );
        }
        let _ = writeln!(
            s,
            "]\n\ntheorem chunk{ci}_ok : primesChunk{ci}.all (fun pw => checkPrime pw.1 pw.2) = true := by decide\n"
        );
    }

    let chunk_names: Vec<String> = (0..chunks.len())
        .map(|ci| format!("primesChunk{ci}"))
        .collect();
    let _ = writeln!(
        s,
        "def all771Primes : List (Prime2Op × Witness2Op) :=\n  {}\n",
        chunk_names.join(" ++ ")
    );
    let _ = writeln!(
        s,
        "theorem all_771_count : all771Primes.length = {} := by\n  \
         simp only [all771Primes, List.length_append]\n  decide\n",
        primes.len()
    );
    let _ = writeln!(
        s,
        "theorem all_771_k2_primes_decidable : ∀ pw ∈ all771Primes, HaltingDecidable pw.1 := by\n  \
         intro pw hmem\n  simp only [all771Primes, List.mem_append] at hmem"
    );
    // Binary-nested `rcases` / `cases` over left-associated `++`
    fn emit_append_dispatch(s: &mut String, n: usize) {
        if n == 1 {
            let _ = writeln!(
                s,
                "  exact list_all_check_sound primesChunk0 chunk0_ok pw hmem"
            );
            return;
        }
        for ci in (1..n).rev() {
            let _ = writeln!(
                s,
                "  rcases hmem with hmem | hc{ci}\n  case inr => exact list_all_check_sound primesChunk{ci} chunk{ci}_ok pw hc{ci}"
            );
        }
        let _ = writeln!(
            s,
            "  exact list_all_check_sound primesChunk0 chunk0_ok pw hmem"
        );
    }
    emit_append_dispatch(&mut s, chunks.len());
    s.push_str("\nend BlindTwoOpDecidable\n");
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_op_decidable_census_and_lean4_export_clean() {
        let (primes, sum) = enumerate_all_771_k2_primes_with_witnesses();
        assert_eq!(sum.total_k2, 30_105);
        assert_eq!(sum.total_primes, 771);
        assert_eq!(primes.len(), 771);
        assert_eq!(sum.zero_delta, 66);
        assert_eq!(sum.unit_total, 562);
        assert_eq!(sum.unit_core, 127);
        assert_eq!(sum.weighted, 16);
        assert_eq!(
            sum.zero_delta + sum.unit_total + sum.unit_core + sum.weighted,
            771
        );

        let lean = export_two_op_decidable_lean4();
        assert!(!lean.contains("sorry"), "Lean export must have zero sorry");
        assert!(
            !lean.contains("axiom "),
            "Lean export must have zero custom axioms"
        );
        assert!(
            !lean.contains("native_decide"),
            "Lean export must not use native_decide"
        );
        assert!(
            !lean.contains("Mathlib"),
            "Lean export must not depend on Mathlib"
        );
        assert!(lean.contains("theorem zero_delta_decidable"));
        assert!(lean.contains("theorem weighted_bounded_core_mass_decidable"));
        assert!(lean.contains("theorem check_prime_sound"));
        assert!(lean.contains("theorem all_771_count"));
        assert!(lean.contains("theorem all_771_k2_primes_decidable"));

        #[cfg(not(target_arch = "wasm32"))]
        if let Ok(path) = std::env::var("BLIND_DUMP_K2_LEAN") {
            std::fs::write(path, &lean).unwrap();
        }
    }
}
