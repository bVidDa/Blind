-- BlindTheory.Semantics: Shared L0 TIPL operational semantics & prefix checking lemmas.
-- Pure Lean 4 core: zero axiom, zero sorry, zero admit, zero native_decide, zero Mathlib.
namespace BlindTheory.Semantics

abbrev State (w : Nat) := Fin w → Nat

inductive OpSources (w : Nat) where
  | one (s0 : Fin w) : OpSources w
  | two (s0 s1 : Fin w) (hne : s0 ≠ s1) : OpSources w

def OpSources.mem {w : Nat} (v : Fin w) : OpSources w → Prop
  | .one s0 => v = s0
  | .two s0 s1 _ => v = s0 ∨ v = s1

structure L0Op (w : Nat) where
  sources : OpSources w
  guards : List (Fin w)
  targets : List (Fin w)
  disjoint_src_tgt : ∀ v, sources.mem v → v ∉ targets
  disjoint_src_grd : ∀ v, sources.mem v → v ∉ guards
  disjoint_grd_tgt : ∀ v, v ∈ guards → v ∉ targets

def guardsHold {w : Nat} (gs : List (Fin w)) (s : State w) : Bool :=
  gs.all (fun g => decide (s g > 0))

def fireAmt {w : Nat} (srcs : OpSources w) (s : State w) : Nat :=
  match srcs with
  | .one s0 => s s0
  | .two s0 s1 _ => Nat.min (s s0) (s s1)

def subSources {w : Nat} (srcs : OpSources w) (amt : Nat) (s : State w) : State w :=
  match srcs with
  | .one s0 => fun v => if v = s0 then s v - amt else s v
  | .two s0 s1 _ => fun v => if v = s0 ∨ v = s1 then s v - amt else s v

def addTargets {w : Nat} (ts : List (Fin w)) (amt : Nat) (s : State w) : State w :=
  fun v => s v + ts.count v * amt

def stepOp {w : Nat} (op : L0Op w) (s : State w) : State w :=
  if guardsHold op.guards s then
    let d := fireAmt op.sources s
    addTargets op.targets d (subSources op.sources d s)
  else
    s

def stepPass {w : Nat} : List (L0Op w) → State w → State w
  | [], s => s
  | op :: rest, s => stepPass rest (stepOp op s)

def runSteps {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => runSteps step n (step s)

theorem runSteps_zero {α : Type} (step : α → α) (s : α) :
    runSteps step 0 s = s := rfl

theorem runSteps_one {α : Type} (step : α → α) (s : α) :
    runSteps step 1 s = step s := rfl

theorem runSteps_succ {α : Type} (step : α → α) (n : Nat) (s : α) :
    runSteps step (n + 1) s = step (runSteps step n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ m ih => exact ih (step s)

theorem runSteps_add {α : Type} (step : α → α) (a b : Nat) (s : α) :
    runSteps step (a + b) s = runSteps step b (runSteps step a s) := by
  induction a generalizing s with
  | zero => simp only [Nat.zero_add, runSteps]
  | succ m ih =>
    have h : m + 1 + b = (m + b) + 1 := by omega
    rw [h, runSteps, runSteps]
    exact ih (step s)

theorem runSteps_mul {α : Type} (step : α → α) (p n : Nat) (s : α) :
    runSteps step (p * n) s = runSteps (runSteps step p) n s := by
  induction n generalizing s with
  | zero => simp only [Nat.mul_zero, runSteps]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, runSteps_add, runSteps]
    exact ih (runSteps step p s)

theorem guardsHold_true_iff {w : Nat} (gs : List (Fin w)) (s : State w) :
    guardsHold gs s = true ↔ ∀ g ∈ gs, s g > 0 := by
  unfold guardsHold
  simp only [List.all_eq_true, decide_eq_true_eq]

theorem fireAmt_le_src {w : Nat} (srcs : OpSources w) (s : State w) (v : Fin w)
    (hv : srcs.mem v) : fireAmt srcs s ≤ s v := by
  cases srcs with
  | one s0 =>
    simp only [OpSources.mem] at hv
    subst hv
    exact Nat.le_refl _
  | two s0 s1 hne =>
    simp only [OpSources.mem] at hv
    cases hv with
    | inl h0 => subst h0; exact Nat.min_le_left _ _
    | inr h1 => subst h1; exact Nat.min_le_right _ _

theorem stepOp_preserves_untouched {w : Nat} (op : L0Op w) (s : State w) (v : Fin w)
    (hns : ¬op.sources.mem v) (hnt : v ∉ op.targets) :
    stepOp op s v = s v := by
  unfold stepOp
  split
  · have hcnt : op.targets.count v = 0 := List.count_eq_zero.mpr hnt
    cases hsrc : op.sources with
    | one s0 =>
      have hne : v ≠ s0 := by intro h; exact hns (by simp only [hsrc, OpSources.mem, h])
      simp only [addTargets, subSources, hcnt, Nat.zero_mul, Nat.add_zero, hne, ite_false]
    | two s0 s1 _ =>
      have hne : ¬(v = s0 ∨ v = s1) := by
        intro h; exact hns (by simp only [hsrc, OpSources.mem]; exact h)
      simp only [addTargets, subSources, hcnt, Nat.zero_mul, Nat.add_zero, hne, ite_false]
  · rfl

def checkPrefixPos {α : Type} (step : α → α) (obs : α → Nat) : Nat → α → Bool
  | 0, _ => true
  | k + 1, s => decide (obs s > 0) && checkPrefixPos step obs k (step s)

theorem checkPrefixPos_sound {α : Type} (step : α → α) (obs : α → Nat)
    (k : Nat) (s : α) (h : checkPrefixPos step obs k s = true)
    (t : Nat) (ht : t < k) : obs (runSteps step t s) > 0 := by
  induction k generalizing s t with
  | zero => omega
  | succ m ih =>
    simp only [checkPrefixPos, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t' => exact ih (step s) h.2 t' (by omega)

def checkRunAndPos {α : Type} [BEq α] (step : α → α) (obs : α → Nat) :
    Nat → α → α → Bool
  | 0, s, tgt => s == tgt
  | k + 1, s, tgt => decide (obs s > 0) && checkRunAndPos step obs k (step s) tgt

theorem checkRunAndPos_eq {α : Type} [BEq α] [LawfulBEq α]
    (step : α → α) (obs : α → Nat) (k : Nat) (s tgt : α)
    (h : checkRunAndPos step obs k s tgt = true) :
    runSteps step k s = tgt := by
  induction k generalizing s with
  | zero =>
    simp only [checkRunAndPos, beq_iff_eq] at h
    exact h
  | succ m ih =>
    simp only [checkRunAndPos, Bool.and_eq_true] at h
    exact ih (step s) h.2

theorem checkRunAndPos_pos {α : Type} [BEq α] (step : α → α) (obs : α → Nat)
    (k : Nat) (s tgt : α) (h : checkRunAndPos step obs k s tgt = true)
    (t : Nat) (ht : t < k) : obs (runSteps step t s) > 0 := by
  induction k generalizing s t with
  | zero => omega
  | succ m ih =>
    simp only [checkRunAndPos, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t' => exact ih (step s) h.2 t' (by omega)

end BlindTheory.Semantics
