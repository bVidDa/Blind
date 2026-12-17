//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof compiler for
//! `ProofAxiom::HierarchicalItsSummary(HierItsSummaryCert)` (Wave 50).
//!
//! Composes per-call summary lemmas (emitted by `hier_its_summaries.rs`) with the
//! `blind-its` inductive invariant `itsInv` to prove `theorem never_zero`.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr};
use blind_its::{ItsCert, ItsLinIneq, ItsModGuard};
use core::fmt::Write;

use super::common::{
    and_omega, and_tac, dedup_guards, emit_op_split_leaves, emit_runsteps_ind, fmt_int_const,
    fmt_int_linexpr, op_branch_eq_prop_all, OpBranch,
};
use super::hier::{emit_prefix_pos, CompiledStep};
use super::hier_its_summaries::{
    collect_body_ops, dm_cond, emit_call_summary_lemmas, fixed_cond, ring_cond,
};
use crate::hierarchy::compositional_prove::{
    CallSummaryKind, DeadCallReason, HierItsSummaryCert, SingleStepMode,
};

fn its_cert_clauses(st: &str, cert: &ItsCert) -> Vec<String> {
    let lin = |cs: &[i64]| fmt_int_linexpr(st, &cs.iter().copied().enumerate().collect::<Vec<_>>());
    let eq = |e: &ItsLinIneq| format!("{} = {}", lin(&e.coeffs), fmt_int_const(e.rhs));
    let iq = |i: &ItsLinIneq| format!("{} <= {}", lin(&i.coeffs), fmt_int_const(i.rhs));
    let mg = |m: &ItsModGuard| {
        format!(
            "({}) % {} = {}",
            lin(&m.coeffs),
            fmt_int_const(m.modulus),
            fmt_int_const(m.residue)
        )
    };
    match cert {
        ItsCert::Octagon { ineqs } => ineqs.iter().map(iq).collect(),
        ItsCert::FarkasPolyhedron { equalities, ineqs } => equalities
            .iter()
            .map(eq)
            .chain(ineqs.iter().map(iq))
            .collect(),
        ItsCert::ModularInvariant { congruences, ineqs } => congruences
            .iter()
            .map(mg)
            .chain(ineqs.iter().map(iq))
            .collect(),
        _ => Vec::new(),
    }
}

fn eq_all_vars(lhs: &str, rhs: &str, w: usize) -> String {
    (0..w)
        .map(|v| format!("{lhs}.x{v} = {rhs}.x{v}"))
        .collect::<Vec<_>>()
        .join(" ∧ ")
}

pub(super) fn emit_body_preserves_var(
    s: &mut String,
    cid: usize,
    body: &[CompiledStep],
    var: usize,
) {
    let mut rws = Vec::new();
    for step in body {
        if let CompiledStep::Op { id, op } = step {
            let _ = writeln!(s, "theorem body_{cid}_pres_{var}_op_{id} (st : State) : (stepOp_{id} st).x{var} = st.x{var} := by\n  unfold stepOp_{id}");
            emit_op_split_leaves(s, op, None, 2, "rfl");
            let _ = writeln!(s);
            rws.push(format!("body_{cid}_pres_{var}_op_{id}"));
        }
    }
    let _ = writeln!(s, "theorem stepBody_{cid}_pres_{var} (st : State) : (stepBody_{cid} st).x{var} = st.x{var} := by\n  unfold stepBody_{cid}");
    if rws.is_empty() {
        let _ = writeln!(s, "  rfl\n");
    } else {
        rws.reverse();
        let _ = writeln!(s, "  rw [{}]\n", rws.join(", "));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_op_split_seq(
    s: &mut String,
    ops: &[(usize, CompactOp)],
    width: usize,
    st_pfx: &str,
    h_pfx: &str,
    start_st: &str,
    idx: usize,
    gp: usize,
    leaf: &str,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == ops.len() {
        let _ = writeln!(s, "{ind}{leaf}");
        return;
    }
    let (oid, op) = &ops[idx];
    let guards = dedup_guards(op);
    let (prev, next, h) = (
        if idx == 0 {
            start_st.to_owned()
        } else {
            format!("{st_pfx}{idx}")
        },
        format!("{st_pfx}{}", idx + 1),
        format!("{h_pfx}{idx}"),
    );
    if gp == 0 {
        let _ = writeln!(s, "{ind}unfold stepOp_{oid} at {h}");
    }
    let finish = |s: &mut String, pad: &str, br: OpBranch, ni: usize| {
        let eqs = op_branch_eq_prop_all(op, width, &prev, &next, br);
        let _ = writeln!(
            s,
            "{pad}have {h}_eq : {eqs} := by rw [← {h}]; (try dsimp only); {}\n{pad}clear {h}",
            and_tac(width, "rfl", "rfl")
        );
        emit_op_split_seq(s, ops, width, st_pfx, h_pfx, start_st, idx + 1, 0, leaf, ni);
    };
    if gp < guards.len() {
        let _ = writeln!(s, "{ind}split at {h}\n{ind}·");
        emit_op_split_seq(
            s,
            ops,
            width,
            st_pfx,
            h_pfx,
            start_st,
            idx,
            gp + 1,
            leaf,
            ind_n + 2,
        );
        let _ = writeln!(s, "{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::Unchanged, ind_n + 2);
    } else if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        finish(s, &ind, OpBranch::FireOne(op.sources[0] as usize), ind_n);
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let _ = writeln!(s, "{ind}split at {h}\n{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::FireDelta(a, b), ind_n + 2);
        let _ = writeln!(s, "{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::FireDelta(b, a), ind_n + 2);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_pass_step_tree(
    s: &mut String,
    steps: &[CompiledStep],
    summaries: &[Option<&CallSummaryKind>],
    width: usize,
    n_inv: usize,
    idx: usize,
    gp: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if idx == steps.len() {
        let _ = writeln!(s, "{ind}simp only [itsInv]\n{ind}{}", and_omega(n_inv));
        return;
    }
    let (prev, next) = (
        if idx == 0 {
            "st".into()
        } else {
            format!("s{idx}")
        },
        format!("s{}", idx + 1),
    );
    match &steps[idx] {
        CompiledStep::Op { id, op } => {
            let guards = dedup_guards(op);
            if gp == 0 {
                let _ = writeln!(s, "{ind}unfold stepOp_{id} at h{idx}");
            }
            let finish = |s: &mut String, pad: &str, br: OpBranch, ni: usize| {
                let eqs = op_branch_eq_prop_all(op, width, &prev, &next, br);
                let _ = writeln!(s, "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}", and_tac(width, "rfl", "rfl"));
                emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ni);
            };
            if gp < guards.len() {
                let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
                emit_pass_step_tree(s, steps, summaries, width, n_inv, idx, gp + 1, ind_n + 2);
                let _ = writeln!(s, "{ind}·");
                finish(s, &format!("{ind}  "), OpBranch::Unchanged, ind_n + 2);
            } else if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                finish(s, &ind, OpBranch::FireOne(op.sources[0] as usize), ind_n);
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
                finish(s, &format!("{ind}  "), OpBranch::FireDelta(a, b), ind_n + 2);
                let _ = writeln!(s, "{ind}·");
                finish(s, &format!("{ind}  "), OpBranch::FireDelta(b, a), ind_n + 2);
            }
        }
        CompiledStep::Call {
            id,
            timer,
            guard,
            counter,
            body,
        } => {
            let summary = summaries[idx].expect("verified call summary");
            let emit_guarded_summary = |s: &mut String, gv: usize| {
                let _ = writeln!(s, "{ind}by_cases hcg_{idx} : {prev}.x{gv} > 0\n{ind}· have h{idx}_eq := stepCall_{id}_summary {prev} hf_{idx} hcg_{idx}\n{ind}  rw [h{idx}] at h{idx}_eq; clear h{idx}");
                emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n + 2);
                let _ = writeln!(s, "{ind}· have h{idx}_eq : {} := by\n{ind}    unfold stepCall_{id} at h{idx}; (try simp only [if_neg hcg_{idx}] at h{idx}); split at h{idx} <;> (try omega); rw [← h{idx}]; {}\n{ind}  clear h{idx}", eq_all_vars(&next, &prev, width), and_tac(width, "rfl", "rfl"));
                emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n + 2);
            };
            match summary {
                CallSummaryKind::DeadCall { reason } => {
                    let zv = match reason {
                        DeadCallReason::TimerZero => *timer,
                        DeadCallReason::GuardZero { guard_var } => *guard_var,
                    };
                    let _ = writeln!(s, "{ind}have hz_{idx} : {prev}.x{zv} = 0 := by omega\n{ind}have h{idx}_eq : {} := by\n{ind}  have hd := stepCall_{id}_dead {prev} hz_{idx}; rw [hd] at h{idx}; rw [← h{idx}]; {}\n{ind}clear h{idx}", eq_all_vars(&next, &prev, width), and_tac(width, "rfl", "rfl"));
                    emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n);
                }
                CallSummaryKind::SingleStepCall { mode } => {
                    let bops = collect_body_ops(body);
                    let emit_skip = |s: &mut String, pad: &str, neg_if: &str, ni: usize| {
                        let _ = writeln!(s, "{pad}have h{idx}_eq : {} := by\n{pad}  unfold stepCall_{id} at h{idx}; simp only [{neg_if}] at h{idx}; rw [← h{idx}]; {}\n{pad}clear h{idx}", eq_all_vars(&next, &prev, width), and_tac(width, "rfl", "rfl"));
                        emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ni);
                    };
                    let emit_enter = |s: &mut String, pad: &str, args: &str, ni: usize| {
                        let _ = writeln!(
                            s,
                            "{pad}have hcs_{idx} := stepCall_{id}_summary {prev} {args}"
                        );
                        for (bi, (oid, _)) in bops.iter().enumerate() {
                            let bp = if bi == 0 {
                                prev.clone()
                            } else {
                                format!("cb{idx}_{bi}")
                            };
                            let _ = writeln!(
                                s,
                                "{pad}generalize hcb{idx}_{bi} : stepOp_{oid} {bp} = cb{idx}_{}",
                                bi + 1
                            );
                        }
                        let b_end = if bops.is_empty() {
                            prev.clone()
                        } else {
                            format!("cb{idx}_{}", bops.len())
                        };
                        let rws: Vec<String> =
                            (0..bops.len()).map(|bi| format!("hcb{idx}_{bi}")).collect();
                        let rw_t = if rws.is_empty() {
                            "rfl".into()
                        } else {
                            format!("unfold stepBody_{id}; rw [{}]", rws.join(", "))
                        };
                        let eqs: Vec<String> = (0..width)
                            .map(|v| {
                                let rhs = if v == *timer {
                                    match mode {
                                        SingleStepMode::IdempotentBody => "0".into(),
                                        SingleStepMode::GuardClearedInOne { .. } => {
                                            format!("{prev}.x{timer} - 1")
                                        }
                                    }
                                } else if *counter == Some(v) {
                                    match mode {
                                        SingleStepMode::IdempotentBody => {
                                            format!("{b_end}.x{v} + {prev}.x{timer}")
                                        }
                                        SingleStepMode::GuardClearedInOne { .. } => {
                                            format!("{b_end}.x{v} + 1")
                                        }
                                    }
                                } else {
                                    format!("{b_end}.x{v}")
                                };
                                format!("{next}.x{v} = {rhs}")
                            })
                            .collect();
                        let _ = writeln!(s, "{pad}have hbd_{idx} : stepBody_{id} {prev} = {b_end} := by {rw_t}\n{pad}rw [hbd_{idx}] at hcs_{idx}; rw [hcs_{idx}] at h{idx}\n{pad}have h{idx}_eq : {} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx} hcs_{idx} hbd_{idx}", eqs.join(" ∧ "), and_tac(width, "rfl", "rfl"));
                        emit_inline_body_splits(
                            s, &bops, steps, summaries, width, n_inv, idx, &prev, 0, 0, ni,
                        );
                    };
                    let _ = writeln!(s, "{ind}by_cases hct_{idx} : {prev}.x{timer} > 0");
                    if let Some(gv) = *guard {
                        let _ =
                            writeln!(s, "{ind}· by_cases hcg_{idx} : {prev}.x{gv} > 0\n{ind}  ·");
                        emit_enter(
                            s,
                            &format!("{ind}    "),
                            &format!("hct_{idx} hcg_{idx}"),
                            ind_n + 4,
                        );
                        let _ = writeln!(s, "{ind}  ·");
                        emit_skip(
                            s,
                            &format!("{ind}    "),
                            &format!("if_pos hct_{idx}, if_neg hcg_{idx}"),
                            ind_n + 4,
                        );
                        let _ = writeln!(s, "{ind}·");
                        emit_skip(
                            s,
                            &format!("{ind}  "),
                            &format!("if_neg hct_{idx}"),
                            ind_n + 2,
                        );
                    } else {
                        let _ = writeln!(s, "{ind}·");
                        emit_enter(s, &format!("{ind}  "), &format!("hct_{idx}"), ind_n + 2);
                        let _ = writeln!(s, "{ind}·");
                        emit_skip(
                            s,
                            &format!("{ind}  "),
                            &format!("if_neg hct_{idx}"),
                            ind_n + 2,
                        );
                    }
                }
                CallSummaryKind::AffineDrainCall(aff) => {
                    let _ = writeln!(
                        s,
                        "{ind}have hf_{idx} : {} := by {}",
                        fixed_cond(&prev, &aff.fixed_vars),
                        and_omega(aff.fixed_vars.len())
                    );
                    let g_drains =
                        guard.is_some_and(|g| aff.deltas.iter().any(|&(v, d)| v == g && d == -1));
                    if let Some(gv) = guard.filter(|_| !g_drains) {
                        emit_guarded_summary(s, gv);
                    } else {
                        let _ = writeln!(s, "{ind}have h{idx}_eq := stepCall_{id}_summary {prev} hf_{idx}\n{ind}rw [h{idx}] at h{idx}_eq; clear h{idx}");
                        emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n);
                    }
                }
                CallSummaryKind::DivModCall(dm) => {
                    let _ = writeln!(
                        s,
                        "{ind}have hf_{idx} : {} := by {}",
                        dm_cond(&prev, dm),
                        and_omega(dm.fixed_vars.len() + 1)
                    );
                    if let Some(gv) = *guard {
                        emit_guarded_summary(s, gv);
                    } else {
                        let _ = writeln!(s, "{ind}have h{idx}_eq := stepCall_{id}_summary {prev} hf_{idx}\n{ind}rw [h{idx}] at h{idx}_eq; clear h{idx}");
                        emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n);
                    }
                }
                CallSummaryKind::OneHotRingDivMod(ring) => {
                    let _ = writeln!(
                        s,
                        "{ind}have hf_{idx} : {} := by {}",
                        ring_cond(&prev, ring),
                        and_omega(ring.fixed_vars.len() + 1)
                    );
                    if let Some(gv) = *guard {
                        emit_guarded_summary(s, gv);
                    } else {
                        let _ = writeln!(s, "{ind}have h{idx}_eq := stepCall_{id}_summary {prev} hf_{idx}\n{ind}rw [h{idx}] at h{idx}_eq; clear h{idx}");
                        emit_pass_step_tree(s, steps, summaries, width, n_inv, idx + 1, 0, ind_n);
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_inline_body_splits(
    s: &mut String,
    bops: &[(usize, CompactOp)],
    steps: &[CompiledStep],
    summaries: &[Option<&CallSummaryKind>],
    width: usize,
    n_inv: usize,
    call_idx: usize,
    call_prev: &str,
    bi: usize,
    gp: usize,
    ind_n: usize,
) {
    let ind = " ".repeat(ind_n);
    if bi == bops.len() {
        emit_pass_step_tree(s, steps, summaries, width, n_inv, call_idx + 1, 0, ind_n);
        return;
    }
    let (oid, op) = &bops[bi];
    let guards = dedup_guards(op);
    let (bp, bn, h) = (
        if bi == 0 {
            call_prev.to_owned()
        } else {
            format!("cb{call_idx}_{bi}")
        },
        format!("cb{call_idx}_{}", bi + 1),
        format!("hcb{call_idx}_{bi}"),
    );
    if gp == 0 {
        let _ = writeln!(s, "{ind}unfold stepOp_{oid} at {h}");
    }
    let finish = |s: &mut String, pad: &str, br: OpBranch, ni: usize| {
        let eqs = op_branch_eq_prop_all(op, width, &bp, &bn, br);
        let _ = writeln!(
            s,
            "{pad}have {h}_eq : {eqs} := by rw [← {h}]; (try dsimp only); {}\n{pad}clear {h}",
            and_tac(width, "rfl", "rfl")
        );
        emit_inline_body_splits(
            s,
            bops,
            steps,
            summaries,
            width,
            n_inv,
            call_idx,
            call_prev,
            bi + 1,
            0,
            ni,
        );
    };
    if gp < guards.len() {
        let _ = writeln!(s, "{ind}split at {h}\n{ind}·");
        emit_inline_body_splits(
            s,
            bops,
            steps,
            summaries,
            width,
            n_inv,
            call_idx,
            call_prev,
            bi,
            gp + 1,
            ind_n + 2,
        );
        let _ = writeln!(s, "{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::Unchanged, ind_n + 2);
    } else if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        finish(s, &ind, OpBranch::FireOne(op.sources[0] as usize), ind_n);
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let _ = writeln!(s, "{ind}split at {h}\n{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::FireDelta(a, b), ind_n + 2);
        let _ = writeln!(s, "{ind}·");
        finish(s, &format!("{ind}  "), OpBranch::FireDelta(b, a), ind_n + 2);
    }
}

/// Emit the complete Lean 4.37.0 proof body for `ProofAxiom::HierarchicalItsSummary`.
pub(super) fn emit_hier_its_lean4(
    s: &mut String,
    region: &RegionIr,
    root_steps: &[CompiledStep],
    _initial: &[Nat],
    sv: usize,
    cert: &HierItsSummaryCert,
) {
    let (width, pfx) = (region.width, cert.prefix_steps);
    let mut step_summaries: Vec<Option<&CallSummaryKind>> = vec![None; root_steps.len()];
    let mut cidx = 0usize;
    for (si, step) in root_steps.iter().enumerate() {
        if matches!(step, CompiledStep::Call { .. }) {
            if let Some(e) = cert.call_summaries.get(cidx) {
                step_summaries[si] = Some(&e.summary);
            }
            cidx += 1;
        }
    }
    for (si, step) in root_steps.iter().enumerate() {
        if let CompiledStep::Call {
            id,
            timer,
            guard,
            counter,
            body,
        } = step
        {
            if let Some(summary) = step_summaries[si] {
                emit_call_summary_lemmas(s, width, *id, *timer, *guard, *counter, body, summary);
            }
        }
    }
    let clauses = its_cert_clauses("st", &cert.its_cert);
    let inv_body = if clauses.is_empty() {
        "True".into()
    } else {
        clauses.join(" ∧ ")
    };
    if pfx > 0 {
        let _ = writeln!(s, "def prefixSteps : Nat := {pfx}\n");
        emit_prefix_pos(s, sv, "prefixSteps");
    }
    let _ = writeln!(s, "def itsInv (st : State) : Prop :=\n  {inv_body}\n");
    if pfx > 0 {
        let _ = writeln!(s, "theorem itsInv_init : itsInv (runSteps prefixSteps initState) := by\n  unfold itsInv; decide\n");
    } else {
        let _ = writeln!(
            s,
            "theorem itsInv_init : itsInv initState := by\n  simp only [itsInv, initState]\n  {}\n",
            and_omega(clauses.len())
        );
    }
    let _ = writeln!(s, "theorem itsInv_stepPass (st : State) (h : itsInv st) : itsInv (stepPass st) := by\n  simp only [itsInv] at h\n  unfold stepPass");
    for (i, step) in root_steps.iter().enumerate() {
        let prev = if i == 0 { "st".into() } else { format!("s{i}") };
        let fname = match step {
            CompiledStep::Op { id, .. } => format!("stepOp_{id}"),
            CompiledStep::Call { id, .. } => format!("stepCall_{id}"),
        };
        let _ = writeln!(s, "  generalize h{i} : {fname} {prev} = s{}", i + 1);
    }
    emit_pass_step_tree(
        s,
        root_steps,
        &step_summaries,
        width,
        clauses.len(),
        0,
        0,
        2,
    );
    let _ = writeln!(s);
    emit_runsteps_ind(s, "itsInv", "itsInv");
    let _ = writeln!(s, "theorem itsInv_implies_pos (st : State) (h : itsInv st) : st.x{sv} > 0 := by\n  simp only [itsInv] at h; omega\n");
    if pfx == 0 {
        let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  itsInv_implies_pos _ (itsInv_runSteps t initState itsInv_init)");
    } else {
        let _ = writeln!(s, "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    rw [ht, runSteps_add]\n    exact itsInv_implies_pos _ (itsInv_runSteps (t - prefixSteps) (runSteps prefixSteps initState) itsInv_init)");
    }
}
