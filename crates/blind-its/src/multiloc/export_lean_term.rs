//! Lean 4.37.0 termination proof emitters (1-level & 2-level lex `PerLocRanking` with
//! `per_loc_inv` + `FinitePathTermination` + `ItsDivWitness`).
//!
//! Strictly zero-float, zero-Mathlib, zero-`sorry`, zero-`axiom`, 0 warnings.

use core::fmt::Write;

use crate::{ItsConjunction, ItsLinExpr};

use super::export_lean::{
    lean_conj, lean_int, lean_lin_expr, lean_match_nat_table, lean_step_rcases_pattern, lean_vars,
};
use super::verify::{FinitePathAnalysis, RankingAnalysis};
use super::MultiLocIts;

fn emit_lean_cfg_state_and_inv(
    s: &mut String,
    its: &MultiLocIts,
    reachable: &[bool],
    per_loc_inv: &[ItsConjunction],
) {
    let n = its.num_vars;
    let xs = lean_vars("x", n);
    let xps = lean_vars("x'", n);
    let has_inv = !per_loc_inv.is_empty();

    let _ = writeln!(s, "structure CfgState where\n  loc : Nat");
    for i in 0..n {
        let _ = writeln!(s, "  x{i} : Int");
    }
    let _ = writeln!(s);

    let _ = writeln!(
        s,
        "def Inv (loc : Nat) ({xs} : Int) : Prop :=\n  match loc with"
    );
    for (loc, &r) in reachable.iter().enumerate() {
        let body = if !r {
            "False".to_owned()
        } else if has_inv {
            lean_conj("x", &per_loc_inv[loc])
        } else {
            "True".to_owned()
        };
        let _ = writeln!(s, "  | {loc} => {body}");
    }
    let _ = writeln!(s, "  | _ => False\n");

    if !has_inv {
        let _ = writeln!(
            s,
            "theorem inv_init ({xs} : Int) (h : Init {xs}) : Inv {} {xs} := trivial\n",
            its.init_loc
        );
    } else {
        let _ = writeln!(
            s,
            "theorem inv_init ({xs} : Int) (h : Init {xs}) : Inv {} {xs} := by\n\
             \x20 (try simp [Init, Inv] at *)\n\
             \x20 all_goals (repeat' apply And.intro)\n\
             \x20 all_goals (first | trivial | omega)\n",
            its.init_loc
        );
    }

    let _ = writeln!(
        s,
        "theorem inv_step (loc loc' : Nat) ({xs} {xps} : Int)\n\
         \x20   (hi : Inv loc {xs}) (hs : Step loc {xs} loc' {xps}) : Inv loc' {xps} := by\n\
         \x20 unfold Step at hs"
    );
    if its.rules.is_empty() {
        let _ = writeln!(s, "  exact False.elim hs\n");
    } else {
        let _ = writeln!(
            s,
            "  rcases hs with {}",
            lean_step_rcases_pattern(&its.rules, n, "hg", "q")
        );
        for (rj, rule) in its.rules.iter().enumerate() {
            if !reachable[rule.from_loc] {
                let _ = writeln!(s, "  · exact False.elim hi");
            } else if !has_inv {
                let _ = writeln!(s, "  · trivial");
            } else {
                let _ = writeln!(s, "  · (try simp [Inv, Guard_{rj}] at *)");
                let _ = writeln!(s, "    all_goals (repeat' apply And.intro)");
                let _ = writeln!(s, "    all_goals (first | trivial | omega)");
            }
        }
        let _ = writeln!(s);
    }
}

fn state_fields(st: &str, n: usize) -> String {
    (0..n)
        .map(|i| format!("{st}.x{i}"))
        .collect::<Vec<_>>()
        .join(" ")
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_lean_ranking(
    s: &mut String,
    its: &MultiLocIts,
    per_loc_rank: &[ItsLinExpr],
    lower_bound: i64,
    per_loc_inv: &[ItsConjunction],
    per_loc_rank2: &[ItsLinExpr],
    lower_bound2: i64,
    analysis: &RankingAnalysis,
) {
    let n = its.num_vars;
    let l = its.num_locs;
    let xs = lean_vars("x", n);
    let xps = lean_vars("x'", n);
    let lb1_s = lean_int(i128::from(lower_bound));
    let lb2_s = lean_int(i128::from(lower_bound2));
    let l_int = lean_int(l as i128);

    emit_lean_cfg_state_and_inv(s, its, &analysis.reachable, per_loc_inv);

    let _ = writeln!(
        s,
        "def sccRank (loc : Nat) : Nat :=\n  match loc with\n{}\n",
        lean_match_nat_table(&analysis.scc_rank)
    );
    let _ = writeln!(
        s,
        "def phi (loc : Nat) : Nat :=\n  match loc with\n{}\n",
        lean_match_nat_table(&analysis.phi)
    );
    let _ = writeln!(
        s,
        "def psi (loc : Nat) : Nat :=\n  match loc with\n{}\n",
        lean_match_nat_table(&analysis.psi)
    );
    let _ = writeln!(
        s,
        "theorem sccRank_le (loc : Nat) : sccRank loc ≤ {l} := by\n  unfold sccRank; split <;> omega\n"
    );
    let _ = writeln!(
        s,
        "theorem psi_lt (loc : Nat) : psi loc < {l} := by\n  unfold psi; split <;> omega\n"
    );

    let _ = writeln!(
        s,
        "def Rank (loc : Nat) ({xs} : Int) : Int :=\n  match loc with"
    );
    for (loc, r) in per_loc_rank.iter().enumerate() {
        let _ = writeln!(
            s,
            "  | {loc} => {}",
            lean_lin_expr("x", &r.coeffs, r.constant)
        );
    }
    let _ = writeln!(s, "  | _ => (0 : Int)\n");

    let tr_t = state_fields("(tr t)", n);
    let tr_tp1 = state_fields("(tr (t + 1))", n);
    let tr_0 = state_fields("(tr 0)", n);
    let tr_k = state_fields("(tr k)", n);
    let tr_kp1 = state_fields("(tr (k + 1))", n);
    let tr_j = state_fields("(tr j)", n);
    let tr_jp1 = state_fields("(tr (j + 1))", n);
    let tr_ki = state_fields("(tr (K + i))", n);
    let tr_kip1 = state_fields("(tr (K + i + 1))", n);

    if !analysis.is_lex2 {
        let _ = writeln!(
            s,
            "def LexRank (loc : Nat) ({xs} : Int) : Int :=\n  {l_int} * Rank loc {xs} + (phi loc : Int)\n"
        );
        let _ = writeln!(
            s,
            "theorem step_progress (loc loc' : Nat) ({xs} {xps} : Int)\n\
             \x20   (hi : Inv loc {xs}) (hs : Step loc {xs} loc' {xps}) :\n\
             \x20   sccRank loc' < sccRank loc ∨\n\
             \x20   (sccRank loc' = sccRank loc ∧\n\
             \x20    LexRank loc' {xps} ≤ LexRank loc {xs} - 1 ∧\n\
             \x20    (Rank loc {xs} ≥ {lb1_s} ∨ psi loc' < psi loc)) := by\n\
             \x20 unfold Step at hs"
        );
        if its.rules.is_empty() {
            let _ = writeln!(s, "  exact False.elim hs\n");
        } else {
            let _ = writeln!(
                s,
                "  rcases hs with {}",
                lean_step_rcases_pattern(&its.rules, n, "hg", "q")
            );
            for (rj, rule) in its.rules.iter().enumerate() {
                if !analysis.reachable[rule.from_loc] {
                    let _ = writeln!(s, "  · exact False.elim hi");
                } else if !analysis.rule_is_intra_scc[rj] {
                    let _ = writeln!(s, "  · left; (try simp [sccRank]); all_goals omega");
                } else {
                    let _ = writeln!(
                        s,
                        "  · right; (try simp [Inv, sccRank, LexRank, Rank, phi, psi, Guard_{rj}] at *)"
                    );
                    let _ = writeln!(s, "    all_goals (repeat' apply And.intro)");
                    let _ = writeln!(
                        s,
                        "    all_goals (first | omega | (left; omega) | (right; omega))"
                    );
                }
            }
            let _ = writeln!(s);
        }

        let _ = writeln!(
            s,
            "theorem no_inf_in_scc (s_id : Nat) (tr : Nat → CfgState)\n\
             \x20   (hinv : ∀ t, Inv (tr t).loc {tr_t})\n\
             \x20   (hstep : ∀ t, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1})\n\
             \x20   (hscc : ∀ t, sccRank (tr t).loc = s_id) : False := by\n\
             \x20 have hdec : ∀ k : Nat, LexRank (tr k).loc {tr_k} ≤ LexRank (tr 0).loc {tr_0} - (k : Int) := by\n\
             \x20   intro k\n\
             \x20   induction k with\n\
             \x20   | zero => omega\n\
             \x20   | succ j ihj =>\n\
             \x20     have hp := step_progress (tr j).loc (tr (j + 1)).loc {tr_j} {tr_jp1} (hinv j) (hstep j)\n\
             \x20     have hs0 := hscc j\n\
             \x20     have hs1 := hscc (j + 1)\n\
             \x20     rcases hp with hlt | ⟨_, hld, _⟩ <;> omega\n\
             \x20 let K : Nat := Int.toNat (LexRank (tr 0).loc {tr_0} - {l_int} * {lb1_s} + 1)\n\
             \x20 have hpsi : ∀ j : Nat, psi (tr (K + j)).loc + j ≤ psi (tr K).loc := by\n\
             \x20   intro j\n\
             \x20   induction j with\n\
             \x20   | zero => simp\n\
             \x20   | succ i ihi =>\n\
             \x20     have hkm : K + (i + 1) = (K + i) + 1 := by omega\n\
             \x20     rw [hkm]\n\
             \x20     have hp := step_progress (tr (K + i)).loc (tr (K + i + 1)).loc {tr_ki} {tr_kip1} (hinv (K + i)) (hstep (K + i))\n\
             \x20     have hs0 := hscc (K + i)\n\
             \x20     have hs1 := hscc (K + i + 1)\n\
             \x20     have hki := hdec (K + i)\n\
             \x20     have hlex : LexRank (tr (K + i)).loc {tr_ki} = {l_int} * Rank (tr (K + i)).loc {tr_ki} + (phi (tr (K + i)).loc : Int) := rfl\n\
             \x20     rcases hp with hlt | ⟨_, _, hrb | hps⟩ <;> omega\n\
             \x20 have hfin := hpsi {l}\n\
             \x20 have hlt := psi_lt (tr K).loc\n\
             \x20 omega\n"
        );
    } else {
        let _ = writeln!(
            s,
            "def Rank2 (loc : Nat) ({xs} : Int) : Int :=\n  match loc with"
        );
        for (loc, r2) in per_loc_rank2.iter().enumerate() {
            let _ = writeln!(
                s,
                "  | {loc} => {}",
                lean_lin_expr("x", &r2.coeffs, r2.constant)
            );
        }
        let _ = writeln!(s, "  | _ => (0 : Int)\n");
        let _ = writeln!(
            s,
            "def LexRank2 (loc : Nat) ({xs} : Int) : Int :=\n  {l_int} * Rank2 loc {xs} + (phi loc : Int)\n"
        );

        let _ = writeln!(
            s,
            "theorem step_progress (loc loc' : Nat) ({xs} {xps} : Int)\n\
             \x20   (hi : Inv loc {xs}) (hs : Step loc {xs} loc' {xps}) :\n\
             \x20   sccRank loc' < sccRank loc ∨\n\
             \x20   (sccRank loc' = sccRank loc ∧\n\
             \x20    ((Rank loc' {xps} ≤ Rank loc {xs} - 1 ∧ Rank loc {xs} ≥ {lb1_s}) ∨\n\
             \x20     (Rank loc' {xps} ≤ Rank loc {xs} ∧\n\
             \x20      LexRank2 loc' {xps} ≤ LexRank2 loc {xs} - 1 ∧\n\
             \x20      (Rank2 loc {xs} ≥ {lb2_s} ∨ psi loc' < psi loc)))) := by\n\
             \x20 unfold Step at hs"
        );
        if its.rules.is_empty() {
            let _ = writeln!(s, "  exact False.elim hs\n");
        } else {
            let _ = writeln!(
                s,
                "  rcases hs with {}",
                lean_step_rcases_pattern(&its.rules, n, "hg", "q")
            );
            for (rj, rule) in its.rules.iter().enumerate() {
                if !analysis.reachable[rule.from_loc] {
                    let _ = writeln!(s, "  · exact False.elim hi");
                } else if !analysis.rule_is_intra_scc[rj] {
                    let _ = writeln!(s, "  · left; (try simp [sccRank]); all_goals omega");
                } else if analysis.rule_is_strict[rj] {
                    let _ = writeln!(s, "  · right; constructor");
                    let _ = writeln!(s, "    · (try simp [sccRank]); all_goals omega");
                    let _ = writeln!(
                        s,
                        "    · left; (try simp [Inv, Rank, Guard_{rj}] at *); exact ⟨by omega, by omega⟩"
                    );
                } else {
                    let _ = writeln!(s, "  · right; constructor");
                    let _ = writeln!(s, "    · (try simp [sccRank]); all_goals omega");
                    let _ = writeln!(
                        s,
                        "    · right; (try simp [Inv, Rank, LexRank2, Rank2, phi, psi, Guard_{rj}] at *)"
                    );
                    let _ = writeln!(s, "      all_goals (repeat' apply And.intro)");
                    let _ = writeln!(
                        s,
                        "      all_goals (first | omega | (left; omega) | (right; omega))"
                    );
                }
            }
            let _ = writeln!(s);
        }

        // Clean double Nat induction: outer on `b1 = Int.toNat (Rank (tr 0) - lb1 + 1)`,
        // inner on `k` / `j` via `LexRank2` + `psi`!
        let _ = writeln!(
            s,
            "theorem no_inf_in_scc : ∀ (b1 : Nat) (s_id : Nat) (tr : Nat → CfgState),\n\
             \x20   (∀ t, Inv (tr t).loc {tr_t}) →\n\
             \x20   (∀ t, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1}) →\n\
             \x20   (∀ t, sccRank (tr t).loc = s_id) →\n\
             \x20   Int.toNat (Rank (tr 0).loc {tr_0} - {lb1_s} + 1) ≤ b1 →\n\
             \x20   False := by\n\
             \x20 intro b1\n\
             \x20 induction b1 with\n\
             \x20 | zero =>\n\
             \x20   intro s_id tr hinv hstep hscc hb1\n\
             \x20   have hdec : ∀ k : Nat,\n\
             \x20       Rank (tr k).loc {tr_k} ≤ Rank (tr 0).loc {tr_0} ∧\n\
             \x20       LexRank2 (tr k).loc {tr_k} ≤ LexRank2 (tr 0).loc {tr_0} - (k : Int) := by\n\
             \x20     intro k\n\
             \x20     induction k with\n\
             \x20     | zero => omega\n\
             \x20     | succ j ihj =>\n\
             \x20       have hp := step_progress (tr j).loc (tr (j + 1)).loc {tr_j} {tr_jp1} (hinv j) (hstep j)\n\
             \x20       have hs0 := hscc j\n\
             \x20       have hs1 := hscc (j + 1)\n\
             \x20       rcases hp with hlt | ⟨_, ⟨h1d, h1b⟩ | ⟨h1w, h2d, _⟩⟩ <;> omega\n\
             \x20   let K : Nat := Int.toNat (LexRank2 (tr 0).loc {tr_0} - {l_int} * {lb2_s} + 1)\n\
             \x20   have hpsi : ∀ j : Nat, psi (tr (K + j)).loc + j ≤ psi (tr K).loc := by\n\
             \x20     intro j\n\
             \x20     induction j with\n\
             \x20     | zero => simp\n\
             \x20     | succ i ihi =>\n\
             \x20       have hkm : K + (i + 1) = (K + i) + 1 := by omega\n\
             \x20       rw [hkm]\n\
             \x20       have hp := step_progress (tr (K + i)).loc (tr (K + i + 1)).loc {tr_ki} {tr_kip1} (hinv (K + i)) (hstep (K + i))\n\
             \x20       have hs0 := hscc (K + i)\n\
             \x20       have hs1 := hscc (K + i + 1)\n\
             \x20       have hki := hdec (K + i)\n\
             \x20       have hlex : LexRank2 (tr (K + i)).loc {tr_ki} = {l_int} * Rank2 (tr (K + i)).loc {tr_ki} + (phi (tr (K + i)).loc : Int) := rfl\n\
             \x20       rcases hp with hlt | ⟨_, ⟨h1d, h1b⟩ | ⟨_, _, hrb | hps⟩⟩ <;> omega\n\
             \x20   have hfin := hpsi {l}\n\
             \x20   have hlt := psi_lt (tr K).loc\n\
             \x20   omega\n\
             \x20 | succ b1' ih1 =>\n\
             \x20   intro s_id tr hinv hstep hscc hb1\n\
             \x20   have hdec : ∀ k : Nat,\n\
             \x20       Rank (tr k).loc {tr_k} ≤ Rank (tr 0).loc {tr_0} ∧\n\
             \x20       LexRank2 (tr k).loc {tr_k} ≤ LexRank2 (tr 0).loc {tr_0} - (k : Int) := by\n\
             \x20     intro k\n\
             \x20     induction k with\n\
             \x20     | zero => omega\n\
             \x20     | succ j ihj =>\n\
             \x20       by_cases hdrop : Int.toNat (Rank (tr (j + 1)).loc {tr_jp1} - {lb1_s} + 1) ≤ b1'\n\
             \x20       · exact False.elim (ih1 s_id (fun t => tr (j + 1 + t)) (fun t => hinv (j + 1 + t)) (fun t => hstep (j + 1 + t)) (fun t => hscc (j + 1 + t)) hdrop)\n\
             \x20       · have hp := step_progress (tr j).loc (tr (j + 1)).loc {tr_j} {tr_jp1} (hinv j) (hstep j)\n\
             \x20         have hs0 := hscc j\n\
             \x20         have hs1 := hscc (j + 1)\n\
             \x20         rcases hp with hlt | ⟨_, ⟨h1d, h1b⟩ | ⟨h1w, h2d, _⟩⟩ <;> omega\n\
             \x20   let K : Nat := Int.toNat (LexRank2 (tr 0).loc {tr_0} - {l_int} * {lb2_s} + 1)\n\
             \x20   have hpsi : ∀ j : Nat, psi (tr (K + j)).loc + j ≤ psi (tr K).loc := by\n\
             \x20     intro j\n\
             \x20     induction j with\n\
             \x20     | zero => simp\n\
             \x20     | succ i ihi =>\n\
             \x20       have hkm : K + (i + 1) = (K + i) + 1 := by omega\n\
             \x20       rw [hkm]\n\
             \x20       by_cases hdrop : Int.toNat (Rank (tr (K + i + 1)).loc {tr_kip1} - {lb1_s} + 1) ≤ b1'\n\
             \x20       · exact False.elim (ih1 s_id (fun t => tr (K + i + 1 + t)) (fun t => hinv (K + i + 1 + t)) (fun t => hstep (K + i + 1 + t)) (fun t => hscc (K + i + 1 + t)) hdrop)\n\
             \x20       · have hp := step_progress (tr (K + i)).loc (tr (K + i + 1)).loc {tr_ki} {tr_kip1} (hinv (K + i)) (hstep (K + i))\n\
             \x20         have hs0 := hscc (K + i)\n\
             \x20         have hs1 := hscc (K + i + 1)\n\
             \x20         have hki := hdec (K + i)\n\
             \x20         have hlex : LexRank2 (tr (K + i)).loc {tr_ki} = {l_int} * Rank2 (tr (K + i)).loc {tr_ki} + (phi (tr (K + i)).loc : Int) := rfl\n\
             \x20         rcases hp with hlt | ⟨_, ⟨h1d, h1b⟩ | ⟨_, _, hrb | hps⟩⟩ <;> omega\n\
             \x20   have hfin := hpsi {l}\n\
             \x20   have hlt := psi_lt (tr K).loc\n\
             \x20   omega\n"
        );
    }

    let call_in_scc = |sid: &str| {
        if analysis.is_lex2 {
            format!(
                "no_inf_in_scc (Int.toNat (Rank (tr 0).loc {tr_0} - {lb1_s} + 1)) {sid} tr hinv hstep hsame (Nat.le_refl _)"
            )
        } else {
            format!("no_inf_in_scc {sid} tr hinv hstep hsame")
        }
    };

    let _ = writeln!(
        s,
        "theorem no_inf_bound : ∀ (n : Nat) (tr : Nat → CfgState),\n\
         \x20   (∀ t, Inv (tr t).loc {tr_t}) →\n\
         \x20   (∀ t, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1}) →\n\
         \x20   sccRank (tr 0).loc ≤ n →\n\
         \x20   False := by\n\
         \x20 intro n\n\
         \x20 induction n with\n\
         \x20 | zero =>\n\
         \x20   intro tr hinv hstep hscc\n\
         \x20   have hsame : ∀ k : Nat, sccRank (tr k).loc = 0 := by\n\
         \x20     intro k\n\
         \x20     induction k with\n\
         \x20     | zero => omega\n\
         \x20     | succ j ihj =>\n\
         \x20       have hp := step_progress (tr j).loc (tr (j + 1)).loc {tr_j} {tr_jp1} (hinv j) (hstep j)\n\
         \x20       rcases hp with hlt | ⟨heq, _⟩ <;> omega\n\
         \x20   exact {}\n\
         \x20 | succ m ih =>\n\
         \x20   intro tr hinv hstep hscc\n\
         \x20   have hsame : ∀ k : Nat, sccRank (tr k).loc = m + 1 := by\n\
         \x20     intro k\n\
         \x20     induction k with\n\
         \x20     | zero =>\n\
         \x20       by_cases h0 : sccRank (tr 0).loc ≤ m\n\
         \x20       · exact False.elim (ih tr hinv hstep h0)\n\
         \x20       · omega\n\
         \x20     | succ j ihj =>\n\
         \x20       by_cases hj : sccRank (tr (j + 1)).loc ≤ m\n\
         \x20       · exact False.elim (ih (fun t => tr (j + 1 + t)) (fun t => hinv (j + 1 + t)) (fun t => hstep (j + 1 + t)) hj)\n\
         \x20       · have hp := step_progress (tr j).loc (tr (j + 1)).loc {tr_j} {tr_jp1} (hinv j) (hstep j)\n\
         \x20         rcases hp with hlt | ⟨heq, _⟩ <;> omega\n\
         \x20   exact {}\n",
        call_in_scc("0"),
        call_in_scc("(m + 1)")
    );

    let _ = writeln!(
        s,
        "theorem no_infinite_run (tr : Nat → CfgState)\n\
         \x20   (hloc : (tr 0).loc = {})\n\
         \x20   (h0 : Init {tr_0})\n\
         \x20   (hstep : ∀ t : Nat, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1}) : False := by\n\
         \x20 have hinv : ∀ t : Nat, Inv (tr t).loc {tr_t} := by\n\
         \x20   intro t\n\
         \x20   induction t with\n\
         \x20   | zero => rw [hloc]; exact inv_init {tr_0} h0\n\
         \x20   | succ k ih => exact inv_step _ _ {tr_k} {tr_kp1} ih (hstep k)\n\
         \x20 exact no_inf_bound {l} tr hinv hstep (sccRank_le (tr 0).loc)",
        its.init_loc
    );
}

pub(crate) fn emit_lean_finite_path(
    s: &mut String,
    its: &MultiLocIts,
    max_steps: usize,
    analysis: &FinitePathAnalysis,
) {
    let n = its.num_vars;
    let xs = lean_vars("x", n);
    let xps = lean_vars("x'", n);
    let tr_t = state_fields("(tr t)", n);
    let tr_tp1 = state_fields("(tr (t + 1))", n);
    let tr_0 = state_fields("(tr 0)", n);
    let tr_k = state_fields("(tr k)", n);
    let tr_kp1 = state_fields("(tr (k + 1))", n);

    match analysis {
        FinitePathAnalysis::StructuralDag { reachable, depths } => {
            emit_lean_cfg_state_and_inv(s, its, reachable, &[]);
            let _ = writeln!(
                s,
                "def dagDepth (loc : Nat) : Nat :=\n  match loc with\n{}\n",
                lean_match_nat_table(depths)
            );
            let _ = writeln!(
                s,
                "theorem step_depth (loc loc' : Nat) ({xs} {xps} : Int)\n\
                 \x20   (hi : Inv loc {xs}) (hs : Step loc {xs} loc' {xps}) :\n\
                 \x20   dagDepth loc' + 1 ≤ dagDepth loc := by\n\
                 \x20 unfold Step at hs"
            );
            if its.rules.is_empty() {
                let _ = writeln!(s, "  exact False.elim hs\n");
            } else {
                let _ = writeln!(
                    s,
                    "  rcases hs with {}",
                    lean_step_rcases_pattern(&its.rules, n, "hg", "q")
                );
                for rule in &its.rules {
                    if !reachable[rule.from_loc] {
                        let _ = writeln!(s, "  · exact False.elim hi");
                    } else {
                        let _ = writeln!(s, "  · (try simp [dagDepth]); all_goals omega");
                    }
                }
                let _ = writeln!(s);
            }
            let _ = writeln!(
                s,
                "theorem no_infinite_run (tr : Nat → CfgState)\n\
                 \x20   (hloc : (tr 0).loc = {})\n\
                 \x20   (h0 : Init {tr_0})\n\
                 \x20   (hstep : ∀ t : Nat, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1}) : False := by\n\
                 \x20 have hinv : ∀ t : Nat, Inv (tr t).loc {tr_t} := by\n\
                 \x20   intro t\n\
                 \x20   induction t with\n\
                 \x20   | zero => rw [hloc]; exact inv_init {tr_0} h0\n\
                 \x20   | succ k ih => exact inv_step _ _ {tr_k} {tr_kp1} ih (hstep k)\n\
                 \x20 have hdrop : ∀ t : Nat, dagDepth (tr t).loc + t ≤ dagDepth (tr 0).loc := by\n\
                 \x20   intro t\n\
                 \x20   induction t with\n\
                 \x20   | zero => omega\n\
                 \x20   | succ k ih =>\n\
                 \x20     have hd := step_depth _ _ {tr_k} {tr_kp1} (hinv k) (hstep k)\n\
                 \x20     omega\n\
                 \x20 have hfin := hdrop {}\n\
                 \x20 rw [hloc] at hfin\n\
                 \x20 (try simp [dagDepth] at hfin)\n\
                 \x20 all_goals omega",
                its.init_loc,
                max_steps + 1
            );
        }
        FinitePathAnalysis::SymbolicPaths { .. } => {
            emit_lean_cfg_state_and_inv(s, its, &its.reachable_locs(), &[]);
            let steps = max_steps + 1;
            let mut params_str = String::new();
            for t in 0..=steps {
                let _ = write!(
                    params_str,
                    " (l{t} : Nat) ({} : Int)",
                    lean_vars(&format!("s{t}_"), n)
                );
            }
            let mut hyps_str = format!(
                " (hloc : l0 = {}) (h0 : Init {})",
                its.init_loc,
                lean_vars("s0_", n)
            );
            for t in 0..steps {
                let _ = write!(
                    hyps_str,
                    " (hs{t} : Step l{t} {} l{} {})",
                    lean_vars(&format!("s{t}_"), n),
                    t + 1,
                    lean_vars(&format!("s{}_", t + 1), n)
                );
            }
            let _ = writeln!(s, "theorem no_chain{params_str}{hyps_str} : False := by");
            if its.rules.is_empty() {
                let _ = writeln!(s, "  unfold Step at hs0\n  exact False.elim hs0\n");
            } else {
                let hs_list: String = (0..steps)
                    .map(|t| format!("hs{t}"))
                    .collect::<Vec<_>>()
                    .join(" ");
                let _ = writeln!(s, "  unfold Step at {hs_list}");
                let _ = writeln!(s, "  subst hloc");
                emit_lean_chain_cases(s, its, 0, steps, its.init_loc, &mut Vec::new(), 2);
                let _ = writeln!(s);
            }

            let mut call_args = String::new();
            for t in 0..=steps {
                let _ = write!(
                    call_args,
                    " (tr {t}).loc {}",
                    state_fields(&format!("(tr {t})"), n)
                );
            }
            let mut step_args = String::new();
            for t in 0..steps {
                let _ = write!(step_args, " (hstep {t})");
            }
            let _ = writeln!(
                s,
                "theorem no_infinite_run (tr : Nat → CfgState)\n\
                 \x20   (hloc : (tr 0).loc = {})\n\
                 \x20   (h0 : Init {tr_0})\n\
                 \x20   (hstep : ∀ t : Nat, Step (tr t).loc {tr_t} (tr (t + 1)).loc {tr_tp1}) : False :=\n\
                 \x20 no_chain{call_args} hloc h0{step_args}",
                its.init_loc
            );
        }
    }
}

fn emit_lean_chain_cases(
    s: &mut String,
    its: &MultiLocIts,
    depth: usize,
    total_steps: usize,
    cur_loc: usize,
    used_rules: &mut Vec<usize>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let n = its.num_vars;
    let pat = its
        .rules
        .iter()
        .map(|rule| {
            let k = rule.div_witnesses.len();
            let mut elems: Vec<String> = Vec::with_capacity(k * 2 + n + 3);
            for j in 0..k {
                elems.push(format!("q{depth}_{j}"));
            }
            elems.push(format!("hl{depth}"));
            elems.push(format!("hg{depth}"));
            for j in 0..k {
                elems.push(format!("hw{depth}_{j}"));
            }
            elems.push("rfl".to_owned());
            elems.extend(std::iter::repeat_n("rfl".to_owned(), n));
            format!("⟨{}⟩", elems.join(", "))
        })
        .collect::<Vec<_>>()
        .join(" | ");
    let _ = writeln!(s, "{pad}rcases hs{depth} with {pat}");
    for (rj, rule) in its.rules.iter().enumerate() {
        if rule.from_loc != cur_loc {
            let _ = writeln!(s, "{pad}· omega");
        } else {
            used_rules.push(rj);
            if depth + 1 == total_steps {
                let mut names = vec!["Init".to_owned()];
                for &ur in used_rules.iter() {
                    let gn = format!("Guard_{ur}");
                    if !names.contains(&gn) {
                        names.push(gn);
                    }
                }
                let _ = writeln!(
                    s,
                    "{pad}· (try simp [{}] at *); all_goals omega",
                    names.join(", ")
                );
            } else {
                let _ = writeln!(s, "{pad}·");
                emit_lean_chain_cases(
                    s,
                    its,
                    depth + 1,
                    total_steps,
                    rule.to_loc,
                    used_rules,
                    indent + 2,
                );
            }
            used_rules.pop();
        }
    }
}
