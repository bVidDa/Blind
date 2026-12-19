-- BlindTheory.Invariants: Shared non-termination invariant combinators for Blind-TIPL.
-- Pure Lean 4 core: zero axiom, zero sorry, zero admit, zero native_decide, zero Mathlib.
import BlindTheory.Semantics

namespace BlindTheory.Invariants

open BlindTheory.Semantics

theorem inductive_invariant_never_zero {α : Type} (step : α → α) (obs : α → Nat)
    (inv : α → Prop) (s0 : α)
    (hinit : inv s0)
    (hpres : ∀ s, inv s → inv (step s))
    (hpos : ∀ s, inv s → obs s > 0) :
    ∀ t, obs (runSteps step t s0) > 0 := by
  have hrun : ∀ t s, inv s → inv (runSteps step t s) := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ m ih => intro s hs; exact ih (step s) (hpres s hs)
  intro t
  exact hpos _ (hrun t s0 hinit)

theorem prefixed_invariant_never_zero {α : Type} (step : α → α) (obs : α → Nat)
    (inv : α → Prop) (s0 : α) (k : Nat)
    (hpfx : ∀ t, t < k → obs (runSteps step t s0) > 0)
    (hinit : inv (runSteps step k s0))
    (hpres : ∀ s, inv s → inv (step s))
    (hpos : ∀ s, inv s → obs s > 0) :
    ∀ t, obs (runSteps step t s0) > 0 := by
  intro t
  by_cases h : t < k
  · exact hpfx t h
  · have ht : t = k + (t - k) := by omega
    rw [ht, runSteps_add]
    exact inductive_invariant_never_zero step obs inv (runSteps step k s0) hinit hpres hpos (t - k)

theorem periodic_invariant_never_zero {α : Type} (step : α → α) (obs : α → Nat)
    (inv : α → Prop) (s0 : α) (p : Nat) (hp : p > 0)
    (hinit : inv s0)
    (hper : ∀ s, inv s → inv (runSteps step p s))
    (hrem : ∀ r, r < p → ∀ s, inv s → obs (runSteps step r s) > 0) :
    ∀ t, obs (runSteps step t s0) > 0 := by
  have hiter : ∀ n s, inv s → inv (runSteps step (p * n) s) := by
    intro n
    induction n with
    | zero => intro s hs; simpa [runSteps] using hs
    | succ m ih =>
      intro s hs
      rw [Nat.mul_succ, Nat.add_comm, runSteps_add]
      exact ih (runSteps step p s) (hper s hs)
  intro t
  have hdiv : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
  rw [hdiv, runSteps_add]
  exact hrem (t % p) (Nat.mod_lt t hp) _ (hiter (t / p) s0 hinit)

theorem farkas_dual_never_zero {α : Type} (step : α → α) (obs : α → Nat)
    (dot : α → Int) (s0 : α)
    (hinit : dot s0 > 0)
    (hmono : ∀ s, dot (step s) ≥ dot s)
    (hpos : ∀ s, dot s > 0 → obs s > 0) :
    ∀ t, obs (runSteps step t s0) > 0 := by
  apply inductive_invariant_never_zero step obs (fun s => dot s > 0) s0 hinit
  · intro s hs
    have hm := hmono s
    omega
  · exact hpos

theorem homogeneous_scaling_never_zero {α : Type} (step : α → α) (obs : α → Nat)
    (scale : Nat → α → α) (inv : α → Prop) (s0 : α) (p m : Nat)
    (hp : p > 0) (hm : m > 0)
    (hinit : inv s0)
    (hscale_step : ∀ k s, k > 0 → step (scale k s) = scale k (step s))
    (hscale_obs : ∀ k s, k > 0 → obs s > 0 → obs (scale k s) > 0)
    (hscale_inv : ∀ k s, k > 0 → inv s → inv (scale k s))
    (hperiod : ∀ s, inv s → runSteps step p s = scale m s)
    (hrem : ∀ r, r < p → ∀ s, inv s → obs (runSteps step r s) > 0) :
    ∀ t, obs (runSteps step t s0) > 0 := by
  have hrun_scale : ∀ n k s, k > 0 → runSteps step n (scale k s) = scale k (runSteps step n s) := by
    intro n
    induction n with
    | zero => intro k s _; rfl
    | succ r ih =>
      intro k s hk
      simp only [runSteps]
      rw [hscale_step k s hk, ih k (step s) hk]
  have hper_inv : ∀ s, inv s → inv (runSteps step p s) := by
    intro s hs
    rw [hperiod s hs]
    exact hscale_inv m s hm hs
  have _ := hrun_scale
  have _ := hscale_obs
  exact periodic_invariant_never_zero step obs inv s0 p hp hinit hper_inv hrem

theorem projection_lift_never_zero {α β : Type}
    (stepA : α → α) (obsA : α → Nat) (stepB : β → β) (obsB : β → Nat)
    (proj : α → β) (inv : α → Prop) (a0 : α)
    (hinit : inv a0)
    (hpres : ∀ a, inv a → inv (stepA a))
    (hcomm : ∀ a, inv a → proj (stepA a) = stepB (proj a))
    (hobs : ∀ a, obsB (proj a) > 0 → obsA a > 0)
    (hsub : ∀ t, obsB (runSteps stepB t (proj a0)) > 0) :
    ∀ t, obsA (runSteps stepA t a0) > 0 := by
  have hlift : ∀ t a, inv a → proj (runSteps stepA t a) = runSteps stepB t (proj a) := by
    intro t
    induction t with
    | zero => intro a _; rfl
    | succ m ih =>
      intro a ha
      simp only [runSteps]
      rw [ih (stepA a) (hpres a ha), hcomm a ha]
  intro t
  apply hobs
  rw [hlift t a0 hinit]
  exact hsub t

private def findEq (f : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 => if f m = target then some m else findEq f target m

private theorem findEq_some {f : Nat → Nat} {target m i : Nat}
    (h : findEq f target m = some i) : i < m ∧ f i = target := by
  induction m with
  | zero => simp [findEq] at h
  | succ k ih =>
    simp only [findEq] at h
    split at h
    · injection h with hi
      subst hi
      exact ⟨Nat.lt_succ_self _, ‹_›⟩
    · have ⟨hlt, heq⟩ := ih h
      exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self _), heq⟩

private theorem findEq_none {f : Nat → Nat} {target m : Nat}
    (h : findEq f target m = none) : ∀ i, i < m → f i ≠ target := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [findEq] at h
    split at h
    · cases h
    · intro i hi
      by_cases he : i = k
      · subst he; assumption
      · exact ih h i (by omega)

theorem nat_pigeonhole (n : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ n → f i < n) →
      ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n with
  | zero =>
    intro f hf
    exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro f hf
    cases hfind : findEq f (f (k + 1)) (k + 1) with
    | some i =>
      have ⟨hlt, heq⟩ := findEq_some hfind
      exact ⟨i, k + 1, hlt, Nat.le_refl _, heq⟩
    | none =>
      have hne := findEq_none hfind
      let g : Nat → Nat := fun i => if f i < f (k + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ k → g i < k := by
        intro i hi
        have h1 : f i < k + 1 := hf i (by omega)
        have h2 : f i ≠ f (k + 1) := hne i (by omega)
        have h3 : f (k + 1) < k + 1 := hf (k + 1) (Nat.le_refl _)
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hjk, hgeq⟩ := ih g hg
      have hni : f i ≠ f (k + 1) := hne i (by omega)
      have hnj : f j ≠ f (k + 1) := hne j (by omega)
      have hfeq : f i = f j := by
        dsimp only [g] at hgeq
        split at hgeq <;> split at hgeq <;> omega
      exact ⟨i, j, hij, by omega, hfeq⟩

theorem finite_pigeonhole_orbit {α : Type} (step : α → α) (enc : α → Nat) (bound : Nat) (s0 : α)
    (hlt : ∀ t, enc (runSteps step t s0) < bound)
    (hinj : ∀ a b, enc a = enc b → a = b) :
    ∀ t, ∃ t', t' < bound ∧ runSteps step t s0 = runSteps step t' s0 := by
  obtain ⟨i, j, hij, hjB, henc⟩ := nat_pigeonhole bound (fun k => enc (runSteps step k s0)) (fun k _ => hlt k)
  have hloop : runSteps step i s0 = runSteps step j s0 := hinj _ _ henc
  have hshift : ∀ r, runSteps step (i + r) s0 = runSteps step (j + r) s0 := by
    intro r
    rw [runSteps_add, runSteps_add, hloop]
  intro t
  refine Nat.strongRecOn t ?_
  intro n ih
  by_cases hltj : n < j
  · exact ⟨n, by omega, rfl⟩
  · obtain ⟨t', ht', heq⟩ := ih (i + (n - j)) (by omega)
    refine ⟨t', ht', ?_⟩
    have hnj : j + (n - j) = n := by omega
    rw [← heq]
    have hs := hshift (n - j)
    rw [hnj] at hs
    exact hs.symm

end BlindTheory.Invariants
