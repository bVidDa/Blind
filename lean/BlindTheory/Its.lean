-- BlindTheory.Its: Shared nondeterministic & multi-location ITS safety/termination theory.
-- Pure Lean 4 core: zero axiom, zero sorry, zero admit, zero native_decide, zero Mathlib.
import BlindTheory.Semantics

namespace BlindTheory.Its

inductive Reach {α : Type} (Step : α → α → Prop) : α → α → Prop where
  | refl (s : α) : Reach Step s s
  | step {s s' t : α} : Step s s' → Reach Step s' t → Reach Step s t

theorem Reach.trans {α : Type} {Step : α → α → Prop} {a b c : α}
    (hab : Reach Step a b) (hbc : Reach Step b c) : Reach Step a c := by
  induction hab with
  | refl _ => exact hbc
  | step h _ ih => exact Reach.step h (ih hbc)

theorem inductive_safety {α : Type} (Init Bad Inv : α → Prop) (Step : α → α → Prop)
    (hinit : ∀ s, Init s → Inv s)
    (hpres : ∀ s s', Inv s → Step s s' → Inv s')
    (hdisj : ∀ s, Inv s → ¬Bad s) :
    ∀ s t, Init s → Reach Step s t → ¬Bad t := by
  have hreach : ∀ s t, Reach Step s t → Inv s → Inv t := by
    intro s t hr
    induction hr with
    | refl _ => intro hs; exact hs
    | step hstep _ ih => intro hs; exact ih (hpres _ _ hs hstep)
  intro s t hi hr
  exact hdisj t (hreach s t hr (hinit s hi))

def TerminatesFrom {α : Type} (Step : α → α → Prop) (s : α) : Prop :=
  Acc (fun s' s => Step s s') s

theorem ranking_termination {α : Type} (Step : α → α → Prop) (rank : α → Nat)
    (hdec : ∀ s s', Step s s' → rank s' < rank s) :
    ∀ s, TerminatesFrom Step s := by
  have haux : ∀ n s, rank s = n → TerminatesFrom Step s := by
    intro n
    refine Nat.strongRecOn n ?_
    intro k ih s hEq
    refine Acc.intro s ?_
    intro s' hstep
    have hlt : rank s' < k := by rw [← hEq]; exact hdec s s' hstep
    exact ih (rank s') hlt s' rfl
  intro s
  exact haux (rank s) s rfl

inductive HasStepChain {α : Type} (Step : α → α → Prop) : Nat → α → Prop where
  | zero (s : α) : HasStepChain Step 0 s
  | succ {n : Nat} {s s' : α} : Step s s' → HasStepChain Step n s' → HasStepChain Step (n + 1) s

theorem finite_step_termination {α : Type} (Step : α → α → Prop) (bound : Nat)
    (hbound : ∀ s, ¬HasStepChain Step bound s) :
    ∀ s, TerminatesFrom Step s := by
  have haux : ∀ k s, (∀ m, k ≤ m → ¬HasStepChain Step m s) → TerminatesFrom Step s := by
    intro k
    induction k with
    | zero =>
      intro s h0
      exact absurd (HasStepChain.zero s) (h0 0 (Nat.le_refl 0))
    | succ r ih =>
      intro s hr
      refine Acc.intro s ?_
      intro s' hstep
      apply ih s'
      intro m hm hchain
      exact hr (m + 1) (by omega) (HasStepChain.succ hstep hchain)
  intro s
  apply haux bound s
  intro m hm hchain
  have htrunc : ∀ a b x, a ≤ b → HasStepChain Step b x → HasStepChain Step a x := by
    intro a
    induction a with
    | zero => intro _ x _ _; exact HasStepChain.zero x
    | succ a' iha =>
      intro b x hab hc
      cases hc with
      | zero _ => omega
      | succ hs hc' => exact HasStepChain.succ hs (iha _ _ (by omega) hc')
  exact hbound s (htrunc bound m s hm hchain)

theorem dag_depth_termination {α : Type} (Step : α → α → Prop) (depth : α → Nat)
    (hdag : ∀ s s', Step s s' → depth s' < depth s) :
    ∀ s, TerminatesFrom Step s :=
  ranking_termination Step depth hdag

structure LocState (Loc Var : Type) where
  loc : Loc
  env : Var

theorem per_loc_safety {Loc Var : Type}
    (Init Bad : LocState Loc Var → Prop)
    (Step : LocState Loc Var → LocState Loc Var → Prop)
    (Inv : Loc → Var → Prop)
    (hinit : ∀ st, Init st → Inv st.loc st.env)
    (hpres : ∀ st st', Inv st.loc st.env → Step st st' → Inv st'.loc st'.env)
    (hdisj : ∀ st, Inv st.loc st.env → ¬Bad st) :
    ∀ s t, Init s → Reach Step s t → ¬Bad t :=
  inductive_safety Init Bad (fun st => Inv st.loc st.env) Step hinit hpres hdisj

theorem per_loc_ranking {Loc Var : Type}
    (Step : LocState Loc Var → LocState Loc Var → Prop)
    (rank : Loc → Var → Nat)
    (hdec : ∀ st st', Step st st' → rank st'.loc st'.env < rank st.loc st.env) :
    ∀ st, TerminatesFrom Step st :=
  ranking_termination Step (fun st => rank st.loc st.env) hdec

end BlindTheory.Its
