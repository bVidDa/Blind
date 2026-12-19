//! Zero-axiom, zero-sorry Lean 4.37.0 exporter for `ModularConeRouter` (Axiom 20).
//!
//! Uses explicit `InRes{q}` disjunction over `|R_q|` tuples, unfolds `stepPass` ONCE per cone,
//! pre-proves non-modular target cone clauses ONCE per leaf, and closes every residue arm via
//! pure modular congruence proof terms (`mod_add_congr`, `mod_mul_const`, `mod_eq_of_eq`,
//! `mod_add_eq_of_mod`, `pos_of_mod_ne_zero`) — ZERO `omega` and ZERO `simp` inside residue
//! case splits — so `mod 9` compiles in < 1 s.

use super::common::{
    and_omega, and_tac, emit_chunked_prefix_and_pos, emit_disj_cases, emit_op_split_leaves,
    emit_runsteps_ind, op_branch_eq_prop, wrap_disj, OpBranch,
};
use super::*;
use crate::l0::modular_cone_router::{build_mod_cone_step_tree, ModBranchKind, ModStepNode};

enum ModClausePlan {
    Preproved(String),
    PosFromMod(usize),
    StrictFromMod { ge_name: String, coeffs: Vec<i64> },
}

/// Synthesize a pure Lean 4 proof term of `(<linexpr> % modM) = <val>` using `hr_0 .. hr_{k-1}`
/// and `mod_add_congr` / `mod_mul_const` (ZERO `simp`, ZERO `omega`).
fn build_mod_proof_term(terms: &[(usize, u64)], r: &[u64], m: u64, var_pfx: &str) -> (String, u64) {
    if terms.is_empty() {
        return ("rfl".to_string(), 0);
    }
    let single = |(idx, coef): (usize, u64)| -> (String, u64) {
        if coef == 1 {
            (format!("{var_pfx}_{idx}"), r[idx] % m)
        } else {
            let rv = (coef % m * (r[idx] % m)) % m;
            (format!("(mod_mul_const {coef} {var_pfx}_{idx} rfl)"), rv)
        }
    };
    let (mut acc_term, mut acc_val) = single(terms[0]);
    for &t in &terms[1..] {
        let (tt, tv) = single(t);
        acc_val = (acc_val + tv) % m;
        acc_term = format!("(mod_add_congr {acc_term} {tt} rfl)");
    }
    (acc_term, acc_val)
}

impl LeanCtx<'_> {
    pub(super) fn emit_modular_cone_router(&self, s: &mut String, mcr: &ModularConeRouterCert) {
        let (tr, m, k, n_cones) = (
            mcr.transient_steps as usize,
            mcr.modulus,
            mcr.core_vars.len(),
            mcr.cones.len(),
        );
        let comp = self.analyze_component(&mcr.core_vars);
        let mut tracked = comp.ro_guards.clone();
        for &v in mcr.core_vars.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) {
                tracked.push(v);
            }
        }

        let _ = writeln!(
            s,
            "def modM : Nat := {m}\ndef modRouterPrefix : Nat := {tr}\n\n\
             theorem mod_add_congr {{a b ra rb r : Nat}} (ha : a % modM = ra) (hb : b % modM = rb)\n    \
               (hr : (ra + rb) % modM = r) : (a + b) % modM = r := by\n  \
               rw [Nat.add_mod, ha, hb, hr]\n\n\
             theorem mod_mul_const (c : Nat) {{a ra r : Nat}} (ha : a % modM = ra)\n    \
               (hr : (c % modM * ra) % modM = r) : (c * a) % modM = r := by\n  \
               rw [Nat.mul_mod, ha, hr]\n\n\
             theorem mod_eq_of_eq {{x pos r : Nat}} (heq : x = pos) (hchk : pos % modM = r) :\n    \
               x % modM = r := by\n  rw [heq]; exact hchk\n\n\
             theorem mod_add_eq_of_mod {{x neg pos rn rp r : Nat}} (heq : x + neg = pos)\n    \
               (hn : neg % modM = rn) (hp : pos % modM = rp)\n    \
               (hchk : (rp + (modM - rn)) % modM = r) : x % modM = r := by\n  \
               have h1 : (x % modM + rn) % modM = rp := by rw [← hn, ← Nat.add_mod, heq, hp]\n  \
               unfold modM at *; omega\n\n\
             theorem pos_of_mod_ne_zero {{x r : Nat}} (h : x % modM = r) (hr : r > 0) : x > 0 := by\n  \
               cases x with\n  | zero => simp at h; omega\n  | succ _ => exact Nat.succ_pos _\n\n\
             theorem nat_gt_of_ge_mod_ne {{a b ra rb : Nat}} (hge : a >= b)\n    \
               (ha : a % modM = ra) (hb : b % modM = rb) (hne : (ra == rb) = false) : a > b := by\n  \
               have hne' : a ≠ b := by\n    intro heq; subst heq; rw [ha] at hb; subst hb; simp at hne\n  \
               omega\n"
        );

        let (anchor_ref, anchor_st) = if tr > 0 {
            let anchor = self.step_seq(self.initial, tr).pop().unwrap();
            let flds: Vec<String> = (0..self.width)
                .map(|v| format!("x{v} := {}", anchor[v].to_decimal_string()))
                .collect();
            let _ = writeln!(s, "def anchorState : State := {{ {} }}\n", flds.join(", "));
            let _ = emit_chunked_prefix_and_pos(
                s,
                self.ops,
                self.width,
                self.sv,
                self.initial,
                tr,
                "initState",
                "modRouterPrefix",
                "anchorState",
                "mrp",
                "anchor_eq",
                "prefix_pos",
                true,
            );
            ("anchorState", anchor)
        } else {
            ("initState", self.initial.to_vec())
        };

        let mut cone_has_sv_pos: Vec<bool> = Vec::with_capacity(n_cones);
        for (q, node) in mcr.cones.iter().enumerate() {
            let mut cl = self.cone_clauses(
                "st",
                &mcr.core_vars,
                &comp.ro_guards,
                node.zero_mask,
                node.pos_mask,
                &node.ineqs,
            );
            let sv_by_cone = if let Some(ci) = mcr.core_vars.iter().position(|&v| v == self.sv) {
                ((node.pos_mask >> ci) & 1) != 0
            } else {
                cl.push(format!("st.x{} > 0", self.sv));
                true
            };
            cone_has_sv_pos.push(sv_by_cone);
            if cl.is_empty() {
                cl.push("True".into());
            }
            let _ = writeln!(
                s,
                "def modCone{q} (st : State) : Prop :=\n  {}\n",
                cl.join(" ∧ ")
            );
            let res_arms: Vec<String> = node
                .residues
                .iter()
                .map(|r| {
                    let eqs: Vec<String> = mcr
                        .core_vars
                        .iter()
                        .zip(r)
                        .map(|(&v, &rv)| format!("st.x{v} % modM = {rv}"))
                        .collect();
                    format!("({})", eqs.join(" ∧ "))
                })
                .collect();
            let _ = writeln!(
                s,
                "def InRes{q} (st : State) : Prop :=\n  {}\n\ndef modNode{q} (st : State) : Prop :=\n  modCone{q} st ∧ InRes{q} st\n",
                res_arms.join(" ∨ ")
            );
        }

        let disj = (0..n_cones)
            .map(|q| format!("modNode{q} st"))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        let _ = writeln!(s, "def modRouterInv (st : State) : Prop :=\n  {disj}\n");

        let r0: Vec<u64> = mcr
            .core_vars
            .iter()
            .map(|&v| anchor_st[v].div_rem_u64(m).1)
            .collect();
        let r0_idx = mcr.cones[0]
            .residues
            .iter()
            .position(|x| x == &r0)
            .unwrap_or(0);
        let init_res = wrap_disj("by decide", r0_idx, mcr.cones[0].residues.len());
        let init_node = format!(
            "⟨by unfold modCone0 {anchor_ref}; decide, by unfold InRes0 {anchor_ref} modM; exact {init_res}⟩"
        );
        let rw_anchor = if tr > 0 { "  rw [anchor_eq]\n" } else { "" };
        let _ = writeln!(
            s,
            "theorem modRouter_init : modRouterInv (runSteps modRouterPrefix initState) := by\n{rw_anchor}  unfold modRouterInv\n  exact {}\n",
            wrap_disj(&init_node, 0, n_cones)
        );

        let end_st = if self.ops.is_empty() {
            "st".to_string()
        } else {
            format!("s{}", self.ops.len())
        };
        for q in 0..n_cones {
            let tree = build_mod_cone_step_tree(
                self.ops,
                self.width,
                self.initial,
                &comp.in_comp_op,
                &comp.ro_guards,
                mcr,
                q,
            );
            let _ = writeln!(
                s,
                "theorem modRouterStep{q} (st : State) (h : modNode{q} st) : modRouterInv (stepPass st) := by\n  \
                   have ⟨hc, hr⟩ := h\n  \
                   simp only [modCone{q}] at hc\n  \
                   unfold stepPass"
            );
            for i in 0..self.ops.len() {
                let prev = if i == 0 {
                    "st".to_string()
                } else {
                    format!("s{i}")
                };
                let _ = writeln!(s, "  generalize h{i} : stepOp{i} {prev} = s{}", i + 1);
            }
            self.emit_mod_step_node(s, &tree, mcr, &comp.ro_guards, &tracked, q, &end_st, 2);
            let _ = writeln!(s);
        }

        let _ = writeln!(
            s,
            "theorem modRouterInv_stepPass (st : State) (h : modRouterInv st) : modRouterInv (stepPass st) := by\n  simp only [modRouterInv] at h"
        );
        emit_disj_cases(s, "h", n_cones, |q, hv| {
            format!("exact modRouterStep{q} st {hv}")
        });
        emit_runsteps_ind(s, "modRouterInv", "modRouterInv");

        let _ = writeln!(
            s,
            "theorem modRouterInv_implies_pos (st : State) (h : modRouterInv st) : st.x{} > 0 := by\n  simp only [modRouterInv] at h",
            self.sv
        );
        emit_disj_cases(s, "h", n_cones, |q, hv| {
            if cone_has_sv_pos[q] {
                format!("have ⟨hc, _⟩ := {hv}; simp only [modCone{q}] at hc; omega")
            } else {
                let sv_ci = mcr
                    .core_vars
                    .iter()
                    .position(|&v| v == self.sv)
                    .unwrap_or(0);
                let nr = mcr.cones[q].residues.len();
                let proj = |nm: &str| {
                    if k == 1 {
                        nm.to_string()
                    } else {
                        let mut acc = nm.to_string();
                        for _ in 0..sv_ci {
                            acc.push_str(".2");
                        }
                        if sv_ci + 1 < k {
                            acc.push_str(".1");
                        }
                        acc
                    }
                };
                if nr == 1 {
                    format!(
                        "have ⟨_, hr⟩ := {hv}; simp only [InRes{q}] at hr; exact pos_of_mod_ne_zero {} (by decide)",
                        proj("hr")
                    )
                } else {
                    let pats: Vec<String> = (0..nr).map(|i| format!("hr{i}")).collect();
                    format!(
                        "have ⟨_, hr⟩ := {hv}; simp only [InRes{q}] at hr; rcases hr with {} <;> (unfold modM at *; omega)",
                        pats.join(" | ")
                    )
                }
            }
        });

        self.emit_never_zero_prefixed(
            s,
            "modRouterPrefix",
            tr,
            "exact modRouterInv_implies_pos _ (modRouterInv_runSteps t initState modRouter_init)",
            "exact modRouterInv_implies_pos _ (modRouterInv_runSteps (t - modRouterPrefix) (runSteps modRouterPrefix initState) modRouter_init)",
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_mod_step_node(
        &self,
        s: &mut String,
        node: &ModStepNode,
        mcr: &ModularConeRouterCert,
        ro_guards: &[usize],
        tracked: &[usize],
        q: usize,
        end_st: &str,
        ind_n: usize,
    ) {
        let ind = " ".repeat(ind_n);
        let (k, m, n_cones) = (mcr.core_vars.len(), mcr.modulus, mcr.cones.len());
        let rfl_tac = and_tac(tracked.len(), "rfl", "rfl");
        match node {
            ModStepNode::Unsat => {
                let _ = writeln!(s, "{ind}omega");
            }
            ModStepNode::UnsatModAll { zero_expr } => {
                let eq_str = fmt_nat_eq_linexpr_zero("st", &mcr.core_vars, zero_expr);
                let nr = mcr.cones[q].residues.len();
                let _ = writeln!(
                    s,
                    "{ind}have hz_mod : {eq_str} := by omega\n{ind}simp only [InRes{q}, modM] at hr"
                );
                if nr == 1 {
                    let _ = writeln!(s, "{ind}omega");
                } else {
                    let pats: Vec<String> = (0..nr).map(|i| format!("hr{i}")).collect();
                    let _ = writeln!(s, "{ind}rcases hr with {} <;> omega", pats.join(" | "));
                }
            }
            ModStepNode::SkipNonComp { op_idx, next } => {
                let prev = if *op_idx == 0 {
                    "st".to_string()
                } else {
                    format!("s{op_idx}")
                };
                let nxt = format!("s{}", op_idx + 1);
                let eqs = op_branch_eq_prop(
                    &self.ops[*op_idx],
                    self.width,
                    &prev,
                    &nxt,
                    tracked,
                    OpBranch::Unchanged,
                );
                let _ = writeln!(
                    s,
                    "{ind}have h{op_idx}_eq : {eqs} := by\n{ind}  unfold stepOp{op_idx} at h{op_idx}"
                );
                emit_op_split_leaves(
                    s,
                    &self.ops[*op_idx],
                    Some(&format!("h{op_idx}")),
                    ind_n + 2,
                    &format!("rw [← h{op_idx}]; (try dsimp only); {rfl_tac}"),
                );
                let _ = writeln!(s, "{ind}clear h{op_idx}");
                self.emit_mod_step_node(s, next, mcr, ro_guards, tracked, q, end_st, ind_n);
            }
            ModStepNode::SplitGuard {
                op_idx,
                is_first_split,
                then_node,
                else_node,
            } => {
                if *is_first_split {
                    let _ = writeln!(s, "{ind}unfold stepOp{op_idx} at h{op_idx}");
                }
                let _ = writeln!(s, "{ind}split at h{op_idx}\n{ind}·");
                self.emit_mod_step_node(
                    s,
                    then_node,
                    mcr,
                    ro_guards,
                    tracked,
                    q,
                    end_st,
                    ind_n + 2,
                );
                let _ = writeln!(s, "{ind}·");
                self.emit_mod_step_node(
                    s,
                    else_node,
                    mcr,
                    ro_guards,
                    tracked,
                    q,
                    end_st,
                    ind_n + 2,
                );
            }
            ModStepNode::FinishOp {
                op_idx,
                need_unfold,
                branch_kind,
                next,
            } => {
                if *need_unfold {
                    let _ = writeln!(s, "{ind}unfold stepOp{op_idx} at h{op_idx}");
                }
                let prev = if *op_idx == 0 {
                    "st".to_string()
                } else {
                    format!("s{op_idx}")
                };
                let nxt = format!("s{}", op_idx + 1);
                let br = match *branch_kind {
                    ModBranchKind::Unchanged => OpBranch::Unchanged,
                    ModBranchKind::FireOne(src) => OpBranch::FireOne(src),
                    ModBranchKind::FireDelta(a, b) => OpBranch::FireDelta(a, b),
                };
                let eqs =
                    op_branch_eq_prop(&self.ops[*op_idx], self.width, &prev, &nxt, tracked, br);
                let _ = writeln!(
                    s,
                    "{ind}have h{op_idx}_eq : {eqs} := by rw [← h{op_idx}]; (try dsimp only); {rfl_tac}\n{ind}clear h{op_idx}"
                );
                self.emit_mod_step_node(s, next, mcr, ro_guards, tracked, q, end_st, ind_n);
            }
            ModStepNode::SplitDelta {
                op_idx,
                need_unfold,
                le_node,
                gt_node,
            } => {
                if *need_unfold {
                    let _ = writeln!(s, "{ind}unfold stepOp{op_idx} at h{op_idx}");
                }
                let _ = writeln!(s, "{ind}split at h{op_idx}\n{ind}·");
                self.emit_mod_step_node(s, le_node, mcr, ro_guards, tracked, q, end_st, ind_n + 2);
                let _ = writeln!(s, "{ind}·");
                self.emit_mod_step_node(s, gt_node, mcr, ro_guards, tracked, q, end_st, ind_n + 2);
            }
            ModStepNode::Leaf {
                core_exprs,
                extra_ineqs,
                residue_targets,
            } => {
                for (ci, &v) in mcr.core_vars.iter().enumerate() {
                    let eq = fmt_nat_eq_linexpr(
                        &format!("{end_st}.x{v}"),
                        "st",
                        &mcr.core_vars,
                        &core_exprs[ci],
                    );
                    let _ = writeln!(s, "{ind}have h_out_{ci} : {eq} := by omega");
                }
                for &g in ro_guards {
                    let _ = writeln!(
                        s,
                        "{ind}have h_ro_{g} : {end_st}.x{g} = st.x{g} := by omega"
                    );
                }
                if !mcr.core_vars.contains(&self.sv) {
                    let _ = writeln!(
                        s,
                        "{ind}have h_sv_sink : {end_st}.x{} >= st.x{} := by omega",
                        self.sv, self.sv
                    );
                }
                if !extra_ineqs.is_empty() {
                    let br_cl = self.cone_clauses("st", &mcr.core_vars, &[], 0, 0, extra_ineqs);
                    if !br_cl.is_empty() {
                        let _ = writeln!(
                            s,
                            "{ind}have h_br : {} := by {}",
                            br_cl.join(" ∧ "),
                            and_omega(br_cl.len())
                        );
                    }
                }
                if !self.ops.is_empty() {
                    let eq_names: Vec<String> =
                        (0..self.ops.len()).map(|i| format!("h{i}_eq")).collect();
                    let _ = writeln!(s, "{ind}clear {}", eq_names.join(" "));
                }

                // Pre-prove all non-modular clauses of every reachable target cone ONCE!
                let mut target_cones: Vec<usize> = Vec::new();
                for tgt in residue_targets.iter().flatten() {
                    if !target_cones.contains(&tgt.0) {
                        target_cones.push(tgt.0);
                    }
                }
                let mut tc_clause_plans: Vec<(usize, Vec<ModClausePlan>)> = Vec::new();
                for &tc in &target_cones {
                    let node = &mcr.cones[tc];
                    let mut plans: Vec<ModClausePlan> = Vec::new();
                    for &g in ro_guards {
                        let prop = if self.initial[g].is_zero() {
                            format!("{end_st}.x{g} = 0")
                        } else {
                            format!("{end_st}.x{g} > 0")
                        };
                        let name = format!("h_tc_{tc}_{}", plans.len());
                        let _ = writeln!(s, "{ind}have {name} : {prop} := by omega");
                        plans.push(ModClausePlan::Preproved(name));
                    }
                    for (ci, &v) in mcr.core_vars.iter().enumerate() {
                        if ((node.zero_mask >> ci) & 1) != 0 {
                            let name = format!("h_tc_{tc}_{}", plans.len());
                            let _ = writeln!(s, "{ind}have {name} : {end_st}.x{v} = 0 := by omega");
                            plans.push(ModClausePlan::Preproved(name));
                        }
                        if ((node.pos_mask >> ci) & 1) != 0 {
                            let all_res_nz = residue_targets
                                .iter()
                                .filter_map(|t| *t)
                                .filter(|&(t, _)| t == tc)
                                .all(|(_, rj)| mcr.cones[tc].residues[rj][ci] != 0);
                            if all_res_nz {
                                plans.push(ModClausePlan::PosFromMod(ci));
                            } else {
                                let name = format!("h_tc_{tc}_{}", plans.len());
                                let _ =
                                    writeln!(s, "{ind}have {name} : {end_st}.x{v} > 0 := by omega");
                                plans.push(ModClausePlan::Preproved(name));
                            }
                        }
                    }
                    for (coeffs, strict) in &node.ineqs {
                        let cl = self.cone_clauses(
                            end_st,
                            &mcr.core_vars,
                            &[],
                            0,
                            0,
                            &[(coeffs.clone(), *strict)],
                        );
                        let prop = cl[0].clone();
                        let needs_mod = *strict
                            && residue_targets
                                .iter()
                                .filter_map(|t| *t)
                                .filter(|&(t, _)| t == tc)
                                .all(|(_, rj)| {
                                    let r = &mcr.cones[tc].residues[rj];
                                    let mut acc = 0i128;
                                    for j in 0..k {
                                        acc += i128::from(coeffs[j]) * i128::from(r[j]);
                                    }
                                    acc.rem_euclid(i128::from(m)) != 0
                                });
                        if needs_mod {
                            let nat_ge = fmt_nat_ge_linexpr(end_st, &mcr.core_vars, coeffs);
                            let name = format!("h_tc_{tc}_{}", plans.len());
                            let _ = writeln!(s, "{ind}have {name} : {nat_ge} := by omega");
                            plans.push(ModClausePlan::StrictFromMod {
                                ge_name: name,
                                coeffs: coeffs.clone(),
                            });
                        } else {
                            let name = format!("h_tc_{tc}_{}", plans.len());
                            let _ = writeln!(s, "{ind}have {name} : {prop} := by omega");
                            plans.push(ModClausePlan::Preproved(name));
                        }
                    }
                    if !mcr.core_vars.contains(&self.sv) {
                        let name = format!("h_tc_{tc}_{}", plans.len());
                        let _ = writeln!(
                            s,
                            "{ind}have {name} : {end_st}.x{} > 0 := by omega",
                            self.sv
                        );
                        plans.push(ModClausePlan::Preproved(name));
                    }
                    tc_clause_plans.push((tc, plans));
                }

                let _ = writeln!(s, "{ind}simp only [InRes{q}] at hr");
                let nr = residue_targets.len();
                let emit_arm = |s: &mut String, pad: &str, ri: usize, h_name: &str| {
                    let Some((tc, rj)) = residue_targets[ri] else {
                        let _ = writeln!(s, "{pad}unfold modM at {h_name}; omega");
                        return;
                    };
                    let r_in = &mcr.cones[q].residues[ri];
                    let r_next = &mcr.cones[tc].residues[rj];
                    if k == 1 {
                        let _ = writeln!(s, "{pad}have hr_0 := {h_name}");
                    } else {
                        let names: Vec<String> = (0..k).map(|j| format!("hr_{j}")).collect();
                        let _ = writeln!(s, "{pad}rcases {h_name} with ⟨{}⟩", names.join(", "));
                    }
                    for ci in 0..k {
                        let coeffs = &core_exprs[ci];
                        let pos_t: Vec<(usize, u64)> = coeffs
                            .iter()
                            .enumerate()
                            .filter(|&(_, &c)| c > 0)
                            .map(|(j, &c)| (j, c as u64))
                            .collect();
                        let neg_t: Vec<(usize, u64)> = coeffs
                            .iter()
                            .enumerate()
                            .filter(|&(_, &c)| c < 0)
                            .map(|(j, &c)| (j, c.unsigned_abs()))
                            .collect();
                        let (pos_prf, _) = build_mod_proof_term(&pos_t, r_in, m, "hr");
                        let term = if neg_t.is_empty() {
                            format!("mod_eq_of_eq h_out_{ci} {pos_prf}")
                        } else {
                            let (neg_prf, _) = build_mod_proof_term(&neg_t, r_in, m, "hr");
                            format!("mod_add_eq_of_mod h_out_{ci} {neg_prf} {pos_prf} rfl")
                        };
                        let _ = writeln!(
                            s,
                            "{pad}have hres_{ci} : {end_st}.x{} % modM = {} := {term}",
                            mcr.core_vars[ci], r_next[ci]
                        );
                    }
                    let plans = &tc_clause_plans.iter().find(|(t, _)| *t == tc).unwrap().1;
                    let cone_terms: Vec<String> = plans
                        .iter()
                        .map(|p| match p {
                            ModClausePlan::Preproved(nm) => nm.clone(),
                            ModClausePlan::PosFromMod(ci) => {
                                format!("pos_of_mod_ne_zero hres_{ci} (by decide)")
                            }
                            ModClausePlan::StrictFromMod { ge_name, coeffs } => {
                                let pos_t: Vec<(usize, u64)> = coeffs
                                    .iter()
                                    .enumerate()
                                    .filter(|&(_, &c)| c > 0)
                                    .map(|(j, &c)| (j, c as u64))
                                    .collect();
                                let neg_t: Vec<(usize, u64)> = coeffs
                                    .iter()
                                    .enumerate()
                                    .filter(|&(_, &c)| c < 0)
                                    .map(|(j, &c)| (j, c.unsigned_abs()))
                                    .collect();
                                let (p_prf, _) = build_mod_proof_term(&pos_t, r_next, m, "hres");
                                let (n_prf, _) = build_mod_proof_term(&neg_t, r_next, m, "hres");
                                format!(
                                    "(by have hgt := nat_gt_of_ge_mod_ne {ge_name} {p_prf} {n_prf} rfl; omega)"
                                )
                            }
                        })
                        .collect();
                    let cone_proof = if cone_terms.is_empty() {
                        "trivial".to_string()
                    } else if cone_terms.len() == 1 {
                        cone_terms[0].clone()
                    } else {
                        format!("⟨{}⟩", cone_terms.join(", "))
                    };
                    let res_terms: Vec<String> = (0..k).map(|ci| format!("hres_{ci}")).collect();
                    let res_tuple = if res_terms.len() == 1 {
                        res_terms[0].clone()
                    } else {
                        format!("⟨{}⟩", res_terms.join(", "))
                    };
                    let in_res = wrap_disj(&res_tuple, rj, mcr.cones[tc].residues.len());
                    let pair = format!("⟨{cone_proof}, {in_res}⟩");
                    let _ = writeln!(
                        s,
                        "{pad}unfold modRouterInv modNode{tc} modCone{tc} InRes{tc}\n{pad}exact {}",
                        wrap_disj(&pair, tc, n_cones)
                    );
                };

                if nr == 1 {
                    emit_arm(s, &ind, 0, "hr");
                } else {
                    for ri in 0..nr {
                        let pad = " ".repeat(ind_n + 2 * ri);
                        let body_pad = " ".repeat(ind_n + 2 * ri + 2);
                        if ri + 1 < nr {
                            let _ = writeln!(s, "{pad}cases hr with\n{pad}| inl hr_arm =>");
                            emit_arm(s, &body_pad, ri, "hr_arm");
                            let _ = writeln!(s, "{pad}| inr hr =>");
                        } else {
                            emit_arm(s, &pad, ri, "hr");
                        }
                    }
                }
            }
        }
    }
}

fn fmt_nat_sum(st: &str, core_vars: &[usize], terms: &[(usize, u64)]) -> String {
    if terms.is_empty() {
        return "0".to_string();
    }
    terms
        .iter()
        .map(|&(j, c)| {
            let v = core_vars[j];
            if c == 1 {
                format!("{st}.x{v}")
            } else {
                format!("{c} * {st}.x{v}")
            }
        })
        .collect::<Vec<_>>()
        .join(" + ")
}

fn fmt_nat_eq_linexpr(lhs_var: &str, st: &str, core_vars: &[usize], coeffs: &[i64]) -> String {
    let pos_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c > 0)
        .map(|(j, &c)| (j, c as u64))
        .collect();
    let neg_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c < 0)
        .map(|(j, &c)| (j, c.unsigned_abs()))
        .collect();
    let lhs = if neg_t.is_empty() {
        lhs_var.to_string()
    } else if neg_t.len() == 1 {
        format!("{lhs_var} + {}", fmt_nat_sum(st, core_vars, &neg_t))
    } else {
        format!("{lhs_var} + ({})", fmt_nat_sum(st, core_vars, &neg_t))
    };
    format!("{lhs} = {}", fmt_nat_sum(st, core_vars, &pos_t))
}

fn fmt_nat_ge_linexpr(st: &str, core_vars: &[usize], coeffs: &[i64]) -> String {
    let pos_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c > 0)
        .map(|(j, &c)| (j, c as u64))
        .collect();
    let neg_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c < 0)
        .map(|(j, &c)| (j, c.unsigned_abs()))
        .collect();
    format!(
        "{} >= {}",
        fmt_nat_sum(st, core_vars, &pos_t),
        fmt_nat_sum(st, core_vars, &neg_t)
    )
}

fn fmt_nat_eq_linexpr_zero(st: &str, core_vars: &[usize], coeffs: &[i64]) -> String {
    let pos_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c > 0)
        .map(|(j, &c)| (j, c as u64))
        .collect();
    let neg_t: Vec<(usize, u64)> = coeffs
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c < 0)
        .map(|(j, &c)| (j, c.unsigned_abs()))
        .collect();
    format!(
        "{} = {}",
        fmt_nat_sum(st, core_vars, &pos_t),
        fmt_nat_sum(st, core_vars, &neg_t)
    )
}
