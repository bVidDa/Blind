//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof emitter for
//! `ProofAxiom::HierSinkProjected { kept_vars, inner }` across `L1, L2+` regions.
//!
//! Recursively emits simulation lemmas (`DropOp`, `KeepOp`, `DropCall`, `CollapseCall`,
//! `KeepCall`) culminating in `proj_runSteps` and `never_zero`.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr};
use core::fmt::Write;

use super::common::dedup_guards;
use super::hier::{export_lean4_region_theorem, CompiledStep};
use crate::hierarchy::hier_slice::{
    make_inner_region_cert, validate_and_project_hier_slice, HierSlicePlan,
};
use crate::proof_cert::ProofAxiom;

fn emit_proj_op_cases(
    s: &mut String,
    conds: &[(String, String)],
    idx: usize,
    hyps: &mut Vec<String>,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == conds.len() {
        let _ = writeln!(s, "{ind}simp only [{}]", hyps.join(", "));
        return;
    }
    let (hname, prop) = &conds[idx];
    let _ = writeln!(s, "{ind}by_cases {hname} : {prop}\n{ind}·");
    hyps.push(format!("{hname}, ite_true"));
    emit_proj_op_cases(s, conds, idx + 1, hyps, ind_n + 2);
    hyps.pop();
    let _ = writeln!(s, "{ind}·");
    hyps.push(format!("{hname}, ite_false"));
    if hname.starts_with("hg") {
        let _ = writeln!(s, "{ind}  simp only [{}]", hyps.join(", "));
    } else {
        emit_proj_op_cases(s, conds, idx + 1, hyps, ind_n + 2);
    }
    hyps.pop();
}

fn op_conds(op: &CompactOp) -> Vec<(String, String)> {
    let mut conds: Vec<(String, String)> = dedup_guards(op)
        .iter()
        .enumerate()
        .map(|(gi, &g)| (format!("hg{gi}"), format!("st.x{g} > 0")))
        .collect();
    if op.nsrc == 2 && op.sources[0] != op.sources[1] {
        conds.push((
            "hd".into(),
            format!("st.x{} <= st.x{}", op.sources[0], op.sources[1]),
        ));
    }
    conds
}

fn emit_drop_step(s: &mut String, step: &CompiledStep) -> String {
    match step {
        CompiledStep::Op { id, op } => {
            let name = format!("proj_stepOp_{id}");
            let conds = op_conds(op);
            if conds.is_empty() {
                let _ = writeln!(
                    s,
                    "theorem {name} (st : State) : projState (stepOp_{id} st) = projState st := rfl\n"
                );
            } else {
                let _ = writeln!(
                    s,
                    "theorem {name} (st : State) : projState (stepOp_{id} st) = projState st := by\n  unfold stepOp_{id} projState\n  try dsimp only"
                );
                emit_proj_op_cases(s, &conds, 0, &mut Vec::new(), 2);
                let _ = writeln!(s);
            }
            name
        }
        CompiledStep::Call {
            id,
            timer,
            guard,
            body,
            ..
        } => {
            let mut rws = Vec::new();
            for sub in body {
                rws.push(emit_drop_step(s, sub));
            }
            let _ = writeln!(
                s,
                "theorem proj_stepBody_{id} (st : State) : projState (stepBody_{id} st) = projState st := by"
            );
            if rws.is_empty() {
                let _ = writeln!(s, "  rfl\n");
            } else {
                rws.reverse();
                let _ = writeln!(s, "  unfold stepBody_{id}\n  rw [{}]\n", rws.join(", "));
            }
            if guard.is_some() {
                let _ = writeln!(
                    s,
                    "theorem proj_runCall_{id} (n done : Nat) (st : State) :\n    projState (runCall_{id} n done st).1 = projState st := by\n  induction n generalizing done st with\n  | zero => rfl\n  | succ m ih =>\n    simp only [runCall_{id}]; split\n    · rw [ih (done + 1) (stepBody_{id} st), proj_stepBody_{id}]\n    · rfl\n\n\
                     theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = projState st := by\n  unfold stepCall_{id}; split\n  · split\n    · dsimp only; exact proj_runCall_{id} st.x{timer} 0 st\n    · rfl\n  · rfl\n"
                );
            } else {
                let _ = writeln!(
                    s,
                    "theorem proj_runCall_{id} (n : Nat) (st : State) :\n    projState (runCall_{id} n st) = projState st := by\n  induction n generalizing st with\n  | zero => rfl\n  | succ m ih => simp only [runCall_{id}]; rw [ih (stepBody_{id} st), proj_stepBody_{id}]\n\n\
                     theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = projState st := by\n  unfold stepCall_{id}; split\n  · dsimp only; exact proj_runCall_{id} st.x{timer} st\n  · rfl\n"
                );
            }
            format!("proj_stepCall_{id}")
        }
    }
}

fn sub_op_name(sub_has_calls: bool, idx: usize) -> String {
    if sub_has_calls {
        format!("HierSub.stepOp_{idx}")
    } else {
        format!("HierSub.stepOp{idx}")
    }
}

fn emit_proj_steps(
    s: &mut String,
    steps: &[CompiledStep],
    plans: &[HierSlicePlan],
    kept_vars: &[usize],
    sub_has_calls: bool,
) -> Vec<String> {
    let mut rws = Vec::with_capacity(steps.len());
    for (step, plan) in steps.iter().zip(plans) {
        match (step, plan) {
            (_, HierSlicePlan::DropOp | HierSlicePlan::DropCall) => {
                rws.push(emit_drop_step(s, step));
            }
            (CompiledStep::Op { id, op }, HierSlicePlan::KeepOp { sub_op_idx }) => {
                let sub_fn = sub_op_name(sub_has_calls, *sub_op_idx);
                let name = format!("proj_stepOp_{id}");
                let conds = op_conds(op);
                if conds.is_empty() {
                    let _ = writeln!(
                        s,
                        "theorem {name} (st : State) : projState (stepOp_{id} st) = {sub_fn} (projState st) := rfl\n"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem {name} (st : State) : projState (stepOp_{id} st) = {sub_fn} (projState st) := by\n  unfold stepOp_{id} {sub_fn} projState\n  try dsimp only"
                    );
                    emit_proj_op_cases(s, &conds, 0, &mut Vec::new(), 2);
                    let _ = writeln!(s);
                }
                rws.push(name);
            }
            (
                CompiledStep::Call {
                    id,
                    timer,
                    guard,
                    body,
                    ..
                },
                HierSlicePlan::CollapseCall { sub_op_idx },
            ) => {
                let sub_fn = sub_op_name(sub_has_calls, *sub_op_idx);
                let mut brws = Vec::new();
                for sub in body {
                    brws.push(emit_drop_step(s, sub));
                }
                let _ = writeln!(
                    s,
                    "theorem proj_stepBody_{id} (st : State) : projState (stepBody_{id} st) = projState st := by"
                );
                if brws.is_empty() {
                    let _ = writeln!(s, "  rfl\n");
                } else {
                    brws.reverse();
                    let _ = writeln!(s, "  unfold stepBody_{id}\n  rw [{}]\n", brws.join(", "));
                }
                if let Some(gv) = *guard {
                    let g_sub = kept_vars.binary_search(&gv).expect("guard kept");
                    let _ = writeln!(
                        s,
                        "theorem proj_runCall_{id} (n done : Nat) (st : State) (hg : st.x{gv} > 0) :\n\
                         \x20   projState (runCall_{id} n done st).1 = projState st ∧ (runCall_{id} n done st).2 = done + n := by\n\
                         \x20 induction n generalizing done st with\n\
                         \x20 | zero => exact ⟨rfl, by omega⟩\n\
                         \x20 | succ m ih =>\n\
                         \x20   simp only [runCall_{id}, hg, ite_true]\n\
                         \x20   have hpb := proj_stepBody_{id} st\n\
                         \x20   have hgb : (stepBody_{id} st).x{gv} = st.x{gv} := congrArg (fun u => u.x{g_sub}) hpb\n\
                         \x20   have hg' : (stepBody_{id} st).x{gv} > 0 := by omega\n\
                         \x20   have hih := ih (done + 1) (stepBody_{id} st) hg'\n\
                         \x20   exact ⟨by rw [hih.1, hpb], by omega⟩\n\n\
                         theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = {sub_fn} (projState st) := by\n\
                         \x20 unfold stepCall_{id} {sub_fn}\n\
                         \x20 by_cases hg : st.x{gv} > 0\n\
                         \x20 · have hg_sub : (projState st).x{g_sub} > 0 := hg\n\
                         \x20   by_cases ht : st.x{timer} > 0\n\
                         \x20   · simp only [ht, hg, hg_sub, ite_true]\n\
                         \x20     have hr := proj_runCall_{id} st.x{timer} 0 st hg"
                    );
                    for (j, &ov) in kept_vars.iter().enumerate() {
                        let _ = writeln!(
                            s,
                            "      have hf_{j} : (runCall_{id} st.x{timer} 0 st).1.x{ov} = st.x{ov} := congrArg (fun u => u.x{j}) hr.1"
                        );
                    }
                    let _ = writeln!(
                        s,
                        "      have hdone : (runCall_{id} st.x{timer} 0 st).2 = st.x{timer} := by omega\n\
                         \x20     dsimp only [projState] at *; congr 1 <;> omega\n\
                         \x20   · simp only [ht, hg, hg_sub, ite_true, ite_false]\n\
                         \x20     dsimp only [projState] at *; congr 1 <;> omega\n\
                         \x20 · have hg_sub : ¬ ((projState st).x{g_sub} > 0) := hg\n\
                         \x20   simp only [hg, hg_sub, ite_false]\n\
                         \x20   split <;> rfl\n"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem proj_runCall_{id} (n : Nat) (st : State) :\n\
                         \x20   projState (runCall_{id} n st) = projState st := by\n\
                         \x20 induction n generalizing st with\n\
                         \x20 | zero => rfl\n\
                         \x20 | succ m ih => simp only [runCall_{id}]; rw [ih (stepBody_{id} st), proj_stepBody_{id}]\n\n\
                         theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = {sub_fn} (projState st) := by\n\
                         \x20 unfold stepCall_{id} {sub_fn}\n\
                         \x20 by_cases ht : st.x{timer} > 0\n\
                         \x20 · simp only [ht, ite_true]\n\
                         \x20   have hr := proj_runCall_{id} st.x{timer} st"
                    );
                    for (j, &ov) in kept_vars.iter().enumerate() {
                        let _ = writeln!(
                            s,
                            "    have hf_{j} : (runCall_{id} st.x{timer} st).x{ov} = st.x{ov} := congrArg (fun u => u.x{j}) hr"
                        );
                    }
                    let _ = writeln!(
                        s,
                        "    dsimp only [projState] at *; congr 1 <;> omega\n\
                         \x20 · simp only [ht, ite_false]\n\
                         \x20   dsimp only [projState] at *; congr 1 <;> omega\n"
                    );
                }
                rws.push(format!("proj_stepCall_{id}"));
            }
            (
                CompiledStep::Call {
                    id,
                    timer,
                    guard,
                    body,
                    ..
                },
                HierSlicePlan::KeepCall {
                    sub_call_idx,
                    body_plans,
                },
            ) => {
                let scid = *sub_call_idx;
                let mut brws = emit_proj_steps(s, body, body_plans, kept_vars, sub_has_calls);
                let _ = writeln!(
                    s,
                    "theorem proj_stepBody_{id} (st : State) : projState (stepBody_{id} st) = HierSub.stepBody_{scid} (projState st) := by"
                );
                if brws.is_empty() {
                    let _ = writeln!(s, "  rfl\n");
                } else {
                    brws.reverse();
                    let _ = writeln!(
                        s,
                        "  unfold stepBody_{id} HierSub.stepBody_{scid}\n  rw [{}]\n",
                        brws.join(", ")
                    );
                }
                let t_sub = kept_vars.binary_search(timer).expect("timer kept");
                if let Some(gv) = *guard {
                    let g_sub = kept_vars.binary_search(&gv).expect("guard kept");
                    let _ = writeln!(
                        s,
                        "theorem proj_runCall_{id} (n done : Nat) (st : State) :\n\
                         \x20   projState (runCall_{id} n done st).1 = (HierSub.runCall_{scid} n done (projState st)).1 ∧\n\
                         \x20   (runCall_{id} n done st).2 = (HierSub.runCall_{scid} n done (projState st)).2 := by\n\
                         \x20 induction n generalizing done st with\n\
                         \x20 | zero => exact ⟨rfl, rfl⟩\n\
                         \x20 | succ m ih =>\n\
                         \x20   simp only [runCall_{id}, HierSub.runCall_{scid}]\n\
                         \x20   by_cases hg : st.x{gv} > 0\n\
                         \x20   · have hg_sub : (projState st).x{g_sub} > 0 := hg\n\
                         \x20     simp only [hg, hg_sub, ite_true]\n\
                         \x20     have hih := ih (done + 1) (stepBody_{id} st)\n\
                         \x20     rw [proj_stepBody_{id}] at hih; exact hih\n\
                         \x20   · have hg_sub : ¬ ((projState st).x{g_sub} > 0) := hg\n\
                         \x20     simp only [hg, hg_sub, ite_false, and_self]\n\n\
                         theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = HierSub.stepCall_{scid} (projState st) := by\n\
                         \x20 unfold stepCall_{id} HierSub.stepCall_{scid}\n\
                         \x20 by_cases ht : st.x{timer} > 0\n\
                         \x20 · have ht_sub : (projState st).x{t_sub} > 0 := ht\n\
                         \x20   by_cases hg : st.x{gv} > 0\n\
                         \x20   · have hg_sub : (projState st).x{g_sub} > 0 := hg\n\
                         \x20     simp only [ht, ht_sub, hg, hg_sub, ite_true]\n\
                         \x20     have ht_eq : (projState st).x{t_sub} = st.x{timer} := rfl\n\
                         \x20     rw [ht_eq]\n\
                         \x20     have hr := proj_runCall_{id} st.x{timer} 0 st"
                    );
                    for (j, &ov) in kept_vars.iter().enumerate() {
                        let _ = writeln!(
                            s,
                            "      have hf_{j} : (runCall_{id} st.x{timer} 0 st).1.x{ov} = (HierSub.runCall_{scid} st.x{timer} 0 (projState st)).1.x{j} := congrArg (fun u => u.x{j}) hr.1"
                        );
                    }
                    let _ = writeln!(
                        s,
                        "      have hdone : (runCall_{id} st.x{timer} 0 st).2 = (HierSub.runCall_{scid} st.x{timer} 0 (projState st)).2 := hr.2\n\
                         \x20     dsimp only [projState] at *; congr 1 <;> omega\n\
                         \x20   · have hg_sub : ¬ ((projState st).x{g_sub} > 0) := hg\n\
                         \x20     simp only [ht, ht_sub, hg, hg_sub, ite_true, ite_false]\n\
                         \x20 · have ht_sub : ¬ ((projState st).x{t_sub} > 0) := ht\n\
                         \x20   simp only [ht, ht_sub, ite_false]\n"
                    );
                } else {
                    let _ = writeln!(
                        s,
                        "theorem proj_runCall_{id} (n : Nat) (st : State) :\n\
                         \x20   projState (runCall_{id} n st) = HierSub.runCall_{scid} n (projState st) := by\n\
                         \x20 induction n generalizing st with\n\
                         \x20 | zero => rfl\n\
                         \x20 | succ m ih =>\n\
                         \x20   simp only [runCall_{id}, HierSub.runCall_{scid}]\n\
                         \x20   rw [ih (stepBody_{id} st), proj_stepBody_{id}]\n\n\
                         theorem proj_stepCall_{id} (st : State) : projState (stepCall_{id} st) = HierSub.stepCall_{scid} (projState st) := by\n\
                         \x20 unfold stepCall_{id} HierSub.stepCall_{scid}\n\
                         \x20 by_cases ht : st.x{timer} > 0\n\
                         \x20 · have ht_sub : (projState st).x{t_sub} > 0 := ht\n\
                         \x20   simp only [ht, ht_sub, ite_true]\n\
                         \x20   have ht_eq : (projState st).x{t_sub} = st.x{timer} := rfl\n\
                         \x20   rw [ht_eq]\n\
                         \x20   have hr := proj_runCall_{id} st.x{timer} st"
                    );
                    for (j, &ov) in kept_vars.iter().enumerate() {
                        let _ = writeln!(
                            s,
                            "    have hf_{j} : (runCall_{id} st.x{timer} st).x{ov} = (HierSub.runCall_{scid} st.x{timer} (projState st)).x{j} := congrArg (fun u => u.x{j}) hr"
                        );
                    }
                    let _ = writeln!(
                        s,
                        "    dsimp only [projState] at *; congr 1 <;> omega\n\
                         \x20 · have ht_sub : ¬ ((projState st).x{t_sub} > 0) := ht\n\
                         \x20   simp only [ht, ht_sub, ite_false]\n"
                    );
                }
                rws.push(format!("proj_stepCall_{id}"));
            }
            _ => unreachable!("HierSlicePlan must match CompiledStep 1-to-1"),
        }
    }
    rws
}

/// Emit the complete Lean 4.37.0 proof body for `ProofAxiom::HierSinkProjected`.
pub(super) fn emit_hier_sink_projected_lean4(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    initial: &[Nat],
    sv: usize,
    kept_vars: &[usize],
    inner: &ProofAxiom,
) {
    let proj = validate_and_project_hier_slice(region, initial, sv, kept_vars)
        .expect("verified hier sink slice");
    let inner_cert = make_inner_region_cert(&proj, inner);
    let inner_lean = export_lean4_region_theorem(&proj.slice.sliced_ir, &proj.initial, &inner_cert);

    let mut sub_body = inner_lean.replacen("namespace BlindCert", "namespace HierSub", 1);
    if let Some(pos) = sub_body.rfind("end BlindCert") {
        sub_body.replace_range(pos..pos + "end BlindCert".len(), "end HierSub");
    }
    s.push_str(&sub_body);

    let pf: Vec<String> = kept_vars
        .iter()
        .enumerate()
        .map(|(j, &ov)| format!("x{j} := st.x{ov}"))
        .collect();
    let _ = writeln!(
        s,
        "\ndef projState (st : State) : HierSub.State :=\n  {{ {} }}\n\n\
         theorem proj_init : projState initState = HierSub.initState := rfl\n",
        pf.join(", ")
    );

    let sub_has_calls = proj.slice.sliced_ir.has_calls;
    let mut rws = emit_proj_steps(s, root_steps, &proj.slice.plan, kept_vars, sub_has_calls);
    if rws.is_empty() {
        let _ = writeln!(
            s,
            "theorem proj_stepPass (st : State) : projState (stepPass st) = HierSub.stepPass (projState st) := rfl\n"
        );
    } else {
        rws.reverse();
        let _ = writeln!(
            s,
            "theorem proj_stepPass (st : State) : projState (stepPass st) = HierSub.stepPass (projState st) := by\n  unfold stepPass HierSub.stepPass\n  rw [{}]\n",
            rws.join(", ")
        );
    }

    let _ = writeln!(
        s,
        "theorem proj_runSteps (t : Nat) (st : State) :\n\
         \x20   projState (runSteps t st) = HierSub.runSteps t (projState st) := by\n\
         \x20 induction t generalizing st with\n\
         \x20 | zero => rfl\n\
         \x20 | succ m ih =>\n\
         \x20   unfold runSteps HierSub.runSteps\n\
         \x20   rw [ih (stepPass st), proj_stepPass]\n\n\
         theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n\
         \x20 have h := HierSub.never_zero t\n\
         \x20 rw [← proj_init, ← proj_runSteps] at h\n\
         \x20 exact h"
    );
}
