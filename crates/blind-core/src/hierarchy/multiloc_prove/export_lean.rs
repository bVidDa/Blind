//! Standalone zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof bridge for
//! summary-assisted [`HierMultiLocCert`] (Wave 4 Deliverable 2.2).
//!
//! Reuses [`crate::lean4_export::common`] codegen primitives, emits per-call summary theorems
//! `call_{k}_summary` (by `Nat` induction on `runCall_{k}`), proves `ml_stepCall_{k}` using
//! `call_{k}_summary` (`have hsum := call_{k}_summary ...`) + `omega`, and composes into
//! `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0`.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr, RegionItem};
use blind_its::{ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard, MultiLocCert};
use core::fmt::Write;

use crate::hierarchy::compositional_prove::{
    AffineDrainSummary, CallSummaryKind, DeadCallReason, DivModSummary, OneHotRingDivModSummary,
};
use crate::lean4_export::common::{
    and_omega, and_tac, dedup_guards, emit_init_state, emit_op_split_leaves, emit_state_struct,
    emit_step_op_def, emit_step_pass_and_run_steps, fmt_int_const, fmt_int_linexpr,
    op_branch_eq_prop_all, OpBranch,
};

use super::lower::chunk_flat_ops_ranges;
use super::{verify_hier_multiloc_cert, HierMultiLocCert, MultiLocCallSummary};

struct CompiledCall {
    cid: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    in_loc: usize,
    post_loc: usize,
    body_ops: Vec<(usize, CompactOp)>,
    post_ops: Vec<(usize, CompactOp)>,
}

fn fmt_lin(st: &str, coeffs: &[i64], constant: i64) -> String {
    let terms: Vec<(usize, i64)> = coeffs.iter().copied().enumerate().collect();
    let base = fmt_int_linexpr(st, &terms);
    if constant == 0 {
        base
    } else if base == "(0 : Int)" {
        fmt_int_const(constant)
    } else {
        format!("{base} + {}", fmt_int_const(constant))
    }
}

fn lean_ineq(st: &str, iq: &ItsLinIneq) -> String {
    format!(
        "{} <= {}",
        fmt_lin(st, &iq.coeffs, 0),
        fmt_int_const(iq.rhs)
    )
}

fn lean_mod(st: &str, mg: &ItsModGuard) -> String {
    format!(
        "({}) % {} = {}",
        fmt_lin(st, &mg.coeffs, 0),
        fmt_int_const(mg.modulus),
        fmt_int_const(mg.residue)
    )
}

fn join_prop(parts: Vec<String>, op: &str, empty: &str) -> String {
    if parts.is_empty() {
        empty.to_owned()
    } else {
        parts
            .into_iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(op)
    }
}

fn lean_conj(st: &str, conj: &ItsConjunction) -> String {
    let mut parts: Vec<String> = conj.ineqs.iter().map(|iq| lean_ineq(st, iq)).collect();
    parts.extend(conj.mods.iter().map(|mg| lean_mod(st, mg)));
    join_prop(parts, " ∧ ", "True")
}

fn lean_inv_bodies(cert: &MultiLocCert) -> Vec<String> {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { per_loc_inv } => {
            per_loc_inv.iter().map(|c| lean_conj("st", c)).collect()
        }
        MultiLocCert::PerLocOctagon { per_loc_bounds } => per_loc_bounds
            .iter()
            .map(|b| {
                join_prop(
                    b.iter().map(|iq| lean_ineq("st", iq)).collect(),
                    " ∧ ",
                    "True",
                )
            })
            .collect(),
        MultiLocCert::PerLocModular {
            modulus,
            per_loc_expr,
            per_loc_residues,
        } => {
            let m_s = fmt_int_const(*modulus);
            per_loc_expr
                .iter()
                .zip(per_loc_residues.iter())
                .map(|(expr, res): (&ItsLinExpr, &Vec<i64>)| {
                    let e_s = fmt_lin("st", &expr.coeffs, expr.constant);
                    let disj = res
                        .iter()
                        .map(|&r| format!("({e_s}) % {m_s} = {}", fmt_int_const(r)))
                        .collect();
                    join_prop(disj, " ∨ ", "False")
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

fn close_mlinv_tac(
    cert: &MultiLocCert,
    from_loc: Option<usize>,
    to_loc: usize,
    extra: &str,
) -> String {
    let simp = if extra.is_empty() {
        "MLInv".to_owned()
    } else {
        format!("MLInv, {extra}")
    };
    let MultiLocCert::PerLocModular {
        per_loc_residues, ..
    } = cert
    else {
        return format!(
            "(try simp only [{simp}] at *); all_goals (repeat' apply And.intro); all_goals (first | trivial | omega)"
        );
    };
    let from_len = from_loc
        .and_then(|l| per_loc_residues.get(l))
        .map_or(1, Vec::len);
    let to_len = per_loc_residues.get(to_loc).map_or(0, Vec::len);
    let mut out = format!("(try simp only [{simp}] at *); ");
    if from_loc.is_some() && from_len == 0 {
        out.push_str("all_goals exact False.elim hi");
        return out;
    }
    if from_loc.is_some() && from_len > 1 {
        let _ = write!(
            out,
            "all_goals (rcases hi with {}); ",
            vec!["hi"; from_len].join(" | ")
        );
    }
    out.push_str(if to_len <= 1 {
        "all_goals omega"
    } else {
        "all_goals (apply Decidable.byContradiction; intro hnot; simp only [not_or] at hnot; omega)"
    });
    out
}

#[allow(clippy::too_many_arguments)]
fn emit_op_split_seq(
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

fn emit_gen_and_split(s: &mut String, ops: &[(usize, CompactOp)], width: usize, leaf: &str) {
    if ops.is_empty() {
        let _ = writeln!(s, "  {leaf}\n");
        return;
    }
    for (i, &(oid, _)) in ops.iter().enumerate() {
        let prev = if i == 0 {
            "st".to_owned()
        } else {
            format!("s{i}")
        };
        let _ = writeln!(s, "  generalize h{i} : stepOp_{oid} {prev} = s{}", i + 1);
    }
    emit_op_split_seq(s, ops, width, "s", "h", "st", 0, 0, leaf, 2);
    let _ = writeln!(s);
}

fn fmt_aff_expr(st: &str, v: usize, delta: i64, n_expr: &str, fixed: Option<i64>) -> String {
    if let Some(c) = fixed {
        return c.to_string();
    }
    match (delta, n_expr == "1") {
        (0, _) => format!("{st}.x{v}"),
        (1, true) => format!("{st}.x{v} + 1"),
        (1, false) => format!("{st}.x{v} + {n_expr}"),
        (-1, true) => format!("{st}.x{v} - 1"),
        (-1, false) => format!("{st}.x{v} - {n_expr}"),
        (k, true) if k > 0 => format!("{st}.x{v} + {k}"),
        (k, false) if k > 0 => format!("{st}.x{v} + {k} * {n_expr}"),
        (k, true) => format!("{st}.x{v} - {}", k.unsigned_abs()),
        (k, false) => format!("{st}.x{v} - {} * {n_expr}", k.unsigned_abs()),
    }
}

fn fixed_cond(st: &str, fvs: &[(usize, i64)]) -> String {
    if fvs.is_empty() {
        "True".into()
    } else {
        fvs.iter()
            .map(|&(v, c)| format!("{st}.x{v} = {c}"))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    }
}

fn emit_call_summary_theorem(
    s: &mut String,
    width: usize,
    c: &CompiledCall,
    summary: &CallSummaryKind,
) {
    let (cid, tv, gv_opt, cv_opt) = (c.cid, c.timer, c.guard, c.counter);
    match summary {
        CallSummaryKind::DeadCall { reason } => match reason {
            DeadCallReason::TimerZero => {
                let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hz : st.x{tv} = 0) : stepCall_{cid} st = st := by\n  unfold stepCall_{cid}; split\n  · omega\n  · rfl\n");
            }
            DeadCallReason::GuardZero { guard_var } => {
                let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hz : st.x{guard_var} = 0) : stepCall_{cid} st = st := by\n  unfold stepCall_{cid}; split\n  · split\n    · omega\n    · rfl\n  · rfl\n");
            }
        },
        CallSummaryKind::AffineDrainCall(aff) => {
            emit_affine_summary_theorem(s, width, c, aff);
        }
        CallSummaryKind::DivModCall(dm) => {
            emit_divmod_summary_theorem(s, width, c, dm);
        }
        CallSummaryKind::OneHotRingDivMod(ring) => {
            emit_ring_summary_theorem(s, width, c, ring);
        }
        CallSummaryKind::SingleStepCall { .. } => {
            let _ = (gv_opt, cv_opt);
        }
    }
}

fn emit_affine_summary_theorem(
    s: &mut String,
    width: usize,
    c: &CompiledCall,
    aff: &AffineDrainSummary,
) {
    let (cid, tv, gv_opt, cv_opt) = (c.cid, c.timer, c.guard, c.counter);
    let (mut fmap, mut dmap) = (vec![None; width], vec![0i64; width]);
    for &(v, fv) in &aff.fixed_vars {
        fmap[v] = Some(fv);
    }
    for &(v, d) in &aff.deltas {
        dmap[v] = d;
    }
    let (fc, fcb) = (
        fixed_cond("st", &aff.fixed_vars),
        fixed_cond(&format!("(stepBody_{cid} st)"), &aff.fixed_vars),
    );
    let g_drains = gv_opt.is_some_and(|g| dmap[g] == -1);
    let hg_arg = gv_opt.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
    let body_eqs = (0..width)
        .map(|v| {
            format!(
                "(stepBody_{cid} st).x{v} = {}",
                fmt_aff_expr("st", v, dmap[v], "1", fmap[v])
            )
        })
        .collect::<Vec<_>>()
        .join(" ∧ ");
    let _ = writeln!(s, "theorem stepBody_{cid}_affine (st : State) (hf : {fc}){hg_arg} :\n    {body_eqs} := by\n  unfold stepBody_{cid}");
    emit_gen_and_split(s, &c.body_ops, width, &and_omega(width));
    let sc_post = |done_e: &str, t_rhs: String| {
        (0..width)
            .map(|v| {
                let rhs = if v == tv {
                    t_rhs.clone()
                } else if cv_opt == Some(v) {
                    format!("st.x{v} + {done_e}")
                } else {
                    fmt_aff_expr("st", v, dmap[v], done_e, fmap[v])
                };
                format!("(stepCall_{cid} st).x{v} = {rhs}")
            })
            .collect::<Vec<_>>()
            .join(" ∧ ")
    };
    let nf = aff.fixed_vars.len();
    if g_drains {
        let gv = gv_opt.unwrap();
        let rc = core::iter::once(format!(
            "(runCall_{cid} n done st).2 = done + min n st.x{gv}"
        ))
        .chain((0..width).map(|v| {
            format!(
                "(runCall_{cid} n done st).1.x{v} = {}",
                fmt_aff_expr("st", v, dmap[v], &format!("min n st.x{gv}"), fmap[v])
            )
        }))
        .collect::<Vec<_>>()
        .join(" ∧ ");
        let _ = writeln!(s, "theorem runCall_{cid}_affine (n done : Nat) (st : State) (hf : {fc}) :\n    {rc} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    by_cases hgp : st.x{gv} > 0\n    · rw [runCall_{cid}]; simp only [if_pos hgp]\n      have hb := stepBody_{cid}_affine st hf hgp\n      have hf' : {fcb} := by {}\n      have hr := ih (done + 1) (stepBody_{cid} st) hf'; {}\n    · rw [runCall_{cid}]; simp only [if_neg hgp]; {}\n", and_omega(width + 1), and_omega(nf), and_omega(width + 1), and_omega(width + 1));
        let post = sc_post(
            &format!("min st.x{tv} st.x{gv}"),
            format!("st.x{tv} - min st.x{tv} st.x{gv}"),
        );
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {fc}) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · split\n    · have hr := runCall_{cid}_affine st.x{tv} 0 st hf; dsimp only; {}\n    · {}\n  · {}\n", and_omega(width), and_omega(width), and_omega(width));
    } else if let Some(gv) = gv_opt {
        let rc = core::iter::once(format!("(runCall_{cid} n done st).2 = done + n"))
            .chain((0..width).map(|v| {
                format!(
                    "(runCall_{cid} n done st).1.x{v} = {}",
                    fmt_aff_expr("st", v, dmap[v], "n", fmap[v])
                )
            }))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let _ = writeln!(s, "theorem runCall_{cid}_affine (n done : Nat) (st : State) (hf : {fc}) (hg : st.x{gv} > 0) :\n    {rc} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [if_pos hg]\n    have hb := stepBody_{cid}_affine st hf hg\n    have hf' : {fcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", and_omega(width + 1), and_omega(nf), and_omega(width + 1));
        let post = sc_post(&format!("st.x{tv}"), "0".into());
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {fc}) (hg : st.x{gv} > 0) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · rw [if_pos hg]; have hr := runCall_{cid}_affine st.x{tv} 0 st hf hg; dsimp only; {}\n  · {}\n", and_omega(width), and_omega(width));
    } else {
        let rc = (0..width)
            .map(|v| {
                format!(
                    "(runCall_{cid} n st).x{v} = {}",
                    fmt_aff_expr("st", v, dmap[v], "n", fmap[v])
                )
            })
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let _ = writeln!(s, "theorem runCall_{cid}_affine (n : Nat) (st : State) (hf : {fc}) :\n    {rc} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_affine st hf\n    have hf' : {fcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", and_omega(width), and_omega(nf), and_omega(width));
        let post = sc_post(&format!("st.x{tv}"), "0".into());
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {fc}) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_affine st.x{tv} st hf; dsimp only; {}\n  · {}\n", and_omega(width), and_omega(width));
    }
}

fn emit_divmod_summary_theorem(s: &mut String, width: usize, c: &CompiledCall, dm: &DivModSummary) {
    let (cid, tv, gv_opt, cv_opt) = (c.cid, c.timer, c.guard, c.counter);
    let (d, q, r, sv) = (
        dm.divisor,
        dm.quotient_var,
        dm.remainder_var,
        dm.complement_var,
    );
    let (mut fmap, mut emap) = (vec![None; width], vec![0i64; width]);
    for &(v, fv) in &dm.fixed_vars {
        fmap[v] = Some(fv);
    }
    for &(v, e) in &dm.extra_deltas {
        emap[v] = e;
    }
    let dm_cond = |st: &str| {
        let mut p: Vec<String> = dm
            .fixed_vars
            .iter()
            .map(|&(v, c)| format!("{st}.x{v} = {c}"))
            .collect();
        p.push(format!("{st}.x{r} + {st}.x{sv} = {}", d - 1));
        p.join(" ∧ ")
    };
    let (dc, dcb) = (dm_cond("st"), dm_cond(&format!("(stepBody_{cid} st)")));
    let hg_arg = gv_opt.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
    let rel = |lhs: &str, n: &str, is_call: bool| -> Vec<String> {
        let mut cl: Vec<String> = dm
            .fixed_vars
            .iter()
            .map(|&(fv, fc)| format!("{lhs}.x{fv} = {fc}"))
            .collect();
        cl.push(format!("{lhs}.x{r} + {lhs}.x{sv} = {}", d - 1));
        cl.push(format!(
            "{d} * {lhs}.x{q} + {lhs}.x{r} = {d} * st.x{q} + st.x{r} + {n}"
        ));
        for v in 0..width {
            if fmap[v].is_some() || v == q || v == r || v == sv {
                continue;
            }
            let rhs = if is_call && v == tv {
                "0".into()
            } else if is_call && cv_opt == Some(v) {
                format!("st.x{v} + {n}")
            } else {
                fmt_aff_expr("st", v, emap[v], n, None)
            };
            cl.push(format!("{lhs}.x{v} = {rhs}"));
        }
        cl
    };
    let step_cl = rel(&format!("(stepBody_{cid} st)"), "1", false);
    let _ = writeln!(s, "theorem stepBody_{cid}_divmod (st : State) (hf : {dc}){hg_arg} :\n    {} := by\n  unfold stepBody_{cid}", step_cl.join(" ∧ "));
    emit_gen_and_split(s, &c.body_ops, width, &and_omega(step_cl.len()));
    let nd = dm.fixed_vars.len() + 1;
    let sc_cl = rel(&format!("(stepCall_{cid} st)"), &format!("st.x{tv}"), true);
    if let Some(gv) = gv_opt {
        let mut rc = vec![format!("(runCall_{cid} n done st).2 = done + n")];
        rc.extend(rel(&format!("(runCall_{cid} n done st).1"), "n", false));
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n done : Nat) (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [if_pos hg]\n    have hb := stepBody_{cid}_divmod st hf hg\n    have hf' : {dcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · rw [if_pos hg]; have hr := runCall_{cid}_divmod st.x{tv} 0 st hf hg; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    } else {
        let rc = rel(&format!("(runCall_{cid} n st)"), "n", false);
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n : Nat) (st : State) (hf : {dc}) :\n    {} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_divmod st hf\n    have hf' : {dcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {dc}) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_divmod st.x{tv} st hf; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    }
}

fn emit_ring_summary_theorem(
    s: &mut String,
    width: usize,
    c: &CompiledCall,
    ring: &OneHotRingDivModSummary,
) {
    let (cid, tv, gv_opt, cv_opt) = (c.cid, c.timer, c.guard, c.counter);
    let (d, q) = (ring.ring_vars.len(), ring.quotient_var);
    let (mut fmap, mut emap) = (vec![None; width], vec![0i64; width]);
    for &(v, fv) in &ring.fixed_vars {
        fmap[v] = Some(fv);
    }
    for &(v, e) in &ring.extra_deltas {
        emap[v] = e;
    }
    let ring_cond = |st: &str| {
        let mut p: Vec<String> = ring
            .fixed_vars
            .iter()
            .map(|&(v, c)| format!("{st}.x{v} = {c}"))
            .collect();
        p.push(format!(
            "{} = 1",
            ring.ring_vars
                .iter()
                .map(|&v| format!("{st}.x{v}"))
                .collect::<Vec<_>>()
                .join(" + ")
        ));
        p.join(" ∧ ")
    };
    let phase_e = |st: &str| {
        let t: Vec<String> = ring
            .ring_vars
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, &v)| {
                if i == 1 {
                    format!("{st}.x{v}")
                } else {
                    format!("{i} * {st}.x{v}")
                }
            })
            .collect();
        if t.is_empty() {
            "0".into()
        } else {
            t.join(" + ")
        }
    };
    let (rc, rcb) = (ring_cond("st"), ring_cond(&format!("(stepBody_{cid} st)")));
    let hg_arg = gv_opt.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
    let st_ph = phase_e("st");
    let rel = |lhs: &str, n: &str, is_call: bool| -> Vec<String> {
        let mut cl: Vec<String> = ring
            .fixed_vars
            .iter()
            .map(|&(fv, fc)| format!("{lhs}.x{fv} = {fc}"))
            .collect();
        cl.push(format!(
            "{} = 1",
            ring.ring_vars
                .iter()
                .map(|&v| format!("{lhs}.x{v}"))
                .collect::<Vec<_>>()
                .join(" + ")
        ));
        cl.push(format!(
            "{d} * {lhs}.x{q} + ({}) = {d} * st.x{q} + ({st_ph}) + {n}",
            phase_e(lhs)
        ));
        for v in 0..width {
            if fmap[v].is_some() || v == q || ring.ring_vars.contains(&v) {
                continue;
            }
            let rhs = if is_call && v == tv {
                "0".into()
            } else if is_call && cv_opt == Some(v) {
                format!("st.x{v} + {n}")
            } else {
                fmt_aff_expr("st", v, emap[v], n, None)
            };
            cl.push(format!("{lhs}.x{v} = {rhs}"));
        }
        cl
    };
    let step_cl = rel(&format!("(stepBody_{cid} st)"), "1", false);
    let _ = writeln!(s, "theorem stepBody_{cid}_ring (st : State) (hf : {rc}){hg_arg} :\n    {} := by\n  unfold stepBody_{cid}", step_cl.join(" ∧ "));
    emit_gen_and_split(s, &c.body_ops, width, &and_omega(step_cl.len()));
    let nd = ring.fixed_vars.len() + 1;
    let sc_cl = rel(&format!("(stepCall_{cid} st)"), &format!("st.x{tv}"), true);
    if let Some(gv) = gv_opt {
        let mut rcc = vec![format!("(runCall_{cid} n done st).2 = done + n")];
        rcc.extend(rel(&format!("(runCall_{cid} n done st).1"), "n", false));
        let _ = writeln!(s, "theorem runCall_{cid}_ring (n done : Nat) (st : State) (hf : {rc}) (hg : st.x{gv} > 0) :\n    {} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [if_pos hg]\n    have hb := stepBody_{cid}_ring st hf hg\n    have hf' : {rcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", rcc.join(" ∧ "), and_omega(rcc.len()), and_omega(nd), and_omega(rcc.len()));
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {rc}) (hg : st.x{gv} > 0) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · rw [if_pos hg]; have hr := runCall_{cid}_ring st.x{tv} 0 st hf hg; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    } else {
        let rcc = rel(&format!("(runCall_{cid} n st)"), "n", false);
        let _ = writeln!(s, "theorem runCall_{cid}_ring (n : Nat) (st : State) (hf : {rc}) :\n    {} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_ring st hf\n    have hf' : {rcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", rcc.join(" ∧ "), and_omega(rcc.len()), and_omega(nd), and_omega(rcc.len()));
        let _ = writeln!(s, "theorem call_{cid}_summary (st : State) (hf : {rc}) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_ring st.x{tv} st hf; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    }
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof module for a
/// verified summary-assisted `L1` [`HierMultiLocCert`].
///
/// Proves `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0` by composing
/// `call_{k}_summary` theorems with `MLInv` preservation across every block and summarized call.
#[must_use]
pub fn export_hier_multiloc_summary_lean4(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    cert: &HierMultiLocCert,
) -> Option<String> {
    if cert.prefix_steps != 0 || region.depth != 1 {
        return None;
    }
    verify_hier_multiloc_cert(region, initial, stop_var, cert).ok()?;
    let width = region.width;
    let inv_bodies = lean_inv_bodies(&cert.multiloc_cert);
    if inv_bodies.is_empty() {
        return None;
    }

    // Compile top-level flat blocks and leaf CallNodes matching `lower.rs` pre-order.
    let mut next_op = 0usize;
    let mut pre_ops: Vec<(usize, CompactOp)> = Vec::new();
    let mut calls: Vec<CompiledCall> = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    let id = next_op;
                    next_op += 1;
                    if let Some(last) = calls.last_mut() {
                        last.post_ops.push((id, op));
                    } else {
                        pre_ops.push((id, op));
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let raw = child.flat_ops()?;
                let cid = calls.len();
                let mut body_ops = Vec::with_capacity(raw.len());
                for op in raw {
                    let id = next_op;
                    next_op += 1;
                    body_ops.push((id, op.remap(local_to_parent)));
                }
                calls.push(CompiledCall {
                    cid,
                    timer: *timer as usize,
                    guard: guard.map(|g| g as usize),
                    counter: counter.map(|c| c as usize),
                    in_loc: 1 + 2 * cid,
                    post_loc: 2 + 2 * cid,
                    body_ops,
                    post_ops: Vec::new(),
                });
            }
        }
    }
    if calls.is_empty() {
        return None;
    }

    let mut s = String::with_capacity(4096);
    let _ = writeln!(
        s,
        "-- Auto-generated by Blind Wave 4 Summary-Assisted MultiLocIts Lean 4.37.0 Bridge\n\
         -- Self-contained Lean 4 core proof (no Mathlib, zero-float, zero-axiom).\n\n\
         set_option linter.unusedVariables false\n\n\
         namespace BlindCert\n"
    );
    emit_state_struct(&mut s, width);
    emit_init_state(&mut s, width, initial);

    for &(oid, ref op) in &pre_ops {
        emit_step_op_def(&mut s, &format!("stepOp_{oid}"), width, op);
    }
    for c in &calls {
        for &(oid, ref op) in &c.body_ops {
            emit_step_op_def(&mut s, &format!("stepOp_{oid}"), width, op);
        }
        let body_expr = c.body_ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
            format!("stepOp_{oid} ({acc})")
        });
        let (cid, tv) = (c.cid, c.timer);
        let _ = writeln!(
            s,
            "\ndef stepBody_{cid} (st : State) : State := {body_expr}\n"
        );
        if let Some(gv) = c.guard {
            let upd = match c.counter {
                Some(cv) => {
                    format!("{{ r.1 with x{tv} := r.1.x{tv} - r.2, x{cv} := r.1.x{cv} + r.2 }}")
                }
                None => format!("{{ r.1 with x{tv} := r.1.x{tv} - r.2 }}"),
            };
            let _ = writeln!(
                s,
                "def runCall_{cid} : Nat -> Nat -> State -> (State × Nat)\n  \
                   | 0, done, st => (st, done)\n  \
                   | n + 1, done, st => if st.x{gv} > 0 then runCall_{cid} n (done + 1) (stepBody_{cid} st) else (st, done)\n\n\
                 def stepCall_{cid} (st : State) : State :=\n  \
                   if st.x{tv} > 0 then\n    if st.x{gv} > 0 then\n      let r := runCall_{cid} st.x{tv} 0 st\n      {upd}\n    else st\n  else st\n"
            );
        } else {
            let upd = match c.counter {
                Some(cv) => {
                    format!("{{ r with x{tv} := r.x{tv} - st.x{tv}, x{cv} := r.x{cv} + st.x{tv} }}")
                }
                None => format!("{{ r with x{tv} := r.x{tv} - st.x{tv} }}"),
            };
            let _ = writeln!(
                s,
                "def runCall_{cid} : Nat -> State -> State\n  \
                   | 0, st => st\n  \
                   | n + 1, st => runCall_{cid} n (stepBody_{cid} st)\n\n\
                 def stepCall_{cid} (st : State) : State :=\n  \
                   if st.x{tv} > 0 then\n    let r := runCall_{cid} st.x{tv} st\n    {upd}\n  else st\n"
            );
        }
        for &(oid, ref op) in &c.post_ops {
            emit_step_op_def(&mut s, &format!("stepOp_{oid}"), width, op);
        }
    }

    let mut pass_expr = pre_ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
        format!("stepOp_{oid} ({acc})")
    });
    for c in &calls {
        pass_expr = format!("stepCall_{} ({pass_expr})", c.cid);
        pass_expr = c
            .post_ops
            .iter()
            .fold(pass_expr, |acc, &(oid, _)| format!("stepOp_{oid} ({acc})"));
    }
    emit_step_pass_and_run_steps(&mut s, &pass_expr);

    // Emit MLInv matching `lower_l1_to_multiloc_its_with_summaries` location indices!
    let _ = writeln!(
        s,
        "def MLInv (loc : Nat) (st : State) : Prop :=\n  match loc with"
    );
    for (loc, body) in inv_bodies.iter().enumerate() {
        let _ = writeln!(s, "  | {loc} => {body}");
    }
    let _ = writeln!(s, "  | _ => False\n");

    let mut next_loc = 1 + 2 * calls.len() + usize::from(!cert.call_summaries.is_empty());
    let emit_blk = |s: &mut String,
                    name: &str,
                    ops: &[(usize, CompactOp)],
                    from_loc: usize,
                    to_loc: usize,
                    next_loc: &mut usize| {
        let raw: Vec<CompactOp> = ops.iter().map(|&(_, op)| op).collect();
        let ranges = chunk_flat_ops_ranges(&raw);
        if ranges.len() == 1 {
            let tgt = ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            let leaf = close_mlinv_tac(&cert.multiloc_cert, Some(from_loc), to_loc, "");
            let _ = writeln!(s, "theorem {name} (st : State) (hi : MLInv {from_loc} st) : MLInv {to_loc} ({tgt}) := by");
            emit_gen_and_split(s, ops, width, &leaf);
        } else {
            let mut cur_from = from_loc;
            let mut cnames = Vec::new();
            for (ci, &(a, b)) in ranges.iter().enumerate() {
                let cur_to = if ci + 1 == ranges.len() {
                    to_loc
                } else {
                    let m = *next_loc;
                    *next_loc += 1;
                    m
                };
                let sub = &ops[a..b];
                let tgt = sub.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                    format!("stepOp_{oid} ({acc})")
                });
                let cname = format!("{name}_c{ci}");
                let leaf = close_mlinv_tac(&cert.multiloc_cert, Some(cur_from), cur_to, "");
                let _ = writeln!(s, "theorem {cname} (st : State) (hi : MLInv {cur_from} st) : MLInv {cur_to} ({tgt}) := by");
                emit_gen_and_split(s, sub, width, &leaf);
                cnames.push((cname, a, b));
                cur_from = cur_to;
            }
            let full_tgt = ops.iter().fold("st".to_owned(), |acc, &(oid, _)| {
                format!("stepOp_{oid} ({acc})")
            });
            let _ = writeln!(s, "theorem {name} (st : State) (hi : MLInv {from_loc} st) : MLInv {to_loc} ({full_tgt}) := by");
            let (mut ce, mut ch) = ("st".to_owned(), "hi".to_owned());
            for (ci, (cname, a, b)) in cnames.iter().enumerate() {
                let _ = writeln!(s, "  have hc{ci} := {cname} ({ce}) {ch}");
                ce = ops[*a..*b]
                    .iter()
                    .fold(ce, |acc, &(oid, _)| format!("stepOp_{oid} ({acc})"));
                ch = format!("hc{ci}");
            }
            let _ = writeln!(s, "  exact {ch}\n");
        }
    };

    emit_blk(
        &mut s,
        "ml_pre",
        &pre_ops,
        0,
        calls[0].in_loc,
        &mut next_loc,
    );

    for (k, c) in calls.iter().enumerate() {
        let cid = c.cid;
        let next_target = if k + 1 < calls.len() {
            calls[k + 1].in_loc
        } else {
            0
        };
        let summ_opt: Option<&MultiLocCallSummary> =
            cert.call_summaries.iter().find(|cs| cs.call_index == k);
        if let Some(cs) = summ_opt {
            emit_call_summary_theorem(&mut s, width, c, &cs.summary);
            let close_tac = close_mlinv_tac(&cert.multiloc_cert, Some(c.in_loc), c.post_loc, "");
            let _ = writeln!(
                s,
                "theorem ml_stepCall_{cid} (st : State) (hi : MLInv {} st) : MLInv {} (stepCall_{cid} st) := by",
                c.in_loc, c.post_loc
            );
            match &cs.summary {
                CallSummaryKind::DeadCall { reason } => {
                    let zv = match reason {
                        DeadCallReason::TimerZero => c.timer,
                        DeadCallReason::GuardZero { guard_var } => *guard_var,
                    };
                    let _ = writeln!(
                        s,
                        "  have hz : st.x{zv} = 0 := by (try simp only [MLInv] at hi); omega\n\
                         \x20 rw [call_{cid}_summary st hz]\n  {close_tac}\n"
                    );
                }
                CallSummaryKind::AffineDrainCall(aff) => {
                    let fc = fixed_cond("st", &aff.fixed_vars);
                    let g_drains = c
                        .guard
                        .is_some_and(|g| aff.deltas.iter().any(|&(v, d)| v == g && d == -1));
                    let _ = writeln!(
                        s,
                        "  have hf : {fc} := by (try simp only [MLInv] at hi); {}",
                        and_omega(aff.fixed_vars.len())
                    );
                    if let Some(gv) = c.guard.filter(|_| !g_drains) {
                        let _ = writeln!(
                            s,
                            "  by_cases hcg : st.x{gv} > 0\n\
                             \x20 · have hsum := call_{cid}_summary st hf hcg\n\
                             \x20   {close_tac}\n\
                             \x20 · have hskip : stepCall_{cid} st = st := by unfold stepCall_{cid}; split; · simp only [if_neg hcg]; · rfl\n\
                             \x20   rw [hskip]; {close_tac}\n"
                        );
                    } else {
                        let _ = writeln!(
                            s,
                            "  have hsum := call_{cid}_summary st hf\n  {close_tac}\n"
                        );
                    }
                }
                CallSummaryKind::DivModCall(dm) => {
                    let mut p: Vec<String> = dm
                        .fixed_vars
                        .iter()
                        .map(|&(v, fv)| format!("st.x{v} = {fv}"))
                        .collect();
                    p.push(format!(
                        "st.x{} + st.x{} = {}",
                        dm.remainder_var,
                        dm.complement_var,
                        dm.divisor - 1
                    ));
                    let _ = writeln!(
                        s,
                        "  have hf : {} := by (try simp only [MLInv] at hi); {}",
                        p.join(" ∧ "),
                        and_omega(dm.fixed_vars.len() + 1)
                    );
                    if let Some(gv) = c.guard {
                        let _ = writeln!(
                            s,
                            "  by_cases hcg : st.x{gv} > 0\n\
                             \x20 · have hsum := call_{cid}_summary st hf hcg\n    {close_tac}\n\
                             \x20 · have hskip : stepCall_{cid} st = st := by unfold stepCall_{cid}; split; · simp only [if_neg hcg]; · rfl\n\
                             \x20   rw [hskip]; {close_tac}\n"
                        );
                    } else {
                        let _ = writeln!(
                            s,
                            "  have hsum := call_{cid}_summary st hf\n  {close_tac}\n"
                        );
                    }
                }
                CallSummaryKind::OneHotRingDivMod(ring) => {
                    let mut p: Vec<String> = ring
                        .fixed_vars
                        .iter()
                        .map(|&(v, fv)| format!("st.x{v} = {fv}"))
                        .collect();
                    p.push(format!(
                        "{} = 1",
                        ring.ring_vars
                            .iter()
                            .map(|&v| format!("st.x{v}"))
                            .collect::<Vec<_>>()
                            .join(" + ")
                    ));
                    let _ = writeln!(
                        s,
                        "  have hf : {} := by (try simp only [MLInv] at hi); {}",
                        p.join(" ∧ "),
                        and_omega(ring.fixed_vars.len() + 1)
                    );
                    if let Some(gv) = c.guard {
                        let _ = writeln!(
                            s,
                            "  by_cases hcg : st.x{gv} > 0\n\
                             \x20 · have hsum := call_{cid}_summary st hf hcg\n    {close_tac}\n\
                             \x20 · have hskip : stepCall_{cid} st = st := by unfold stepCall_{cid}; split; · simp only [if_neg hcg]; · rfl\n\
                             \x20   rw [hskip]; {close_tac}\n"
                        );
                    } else {
                        let _ = writeln!(
                            s,
                            "  have hsum := call_{cid}_summary st hf\n  {close_tac}\n"
                        );
                    }
                }
                CallSummaryKind::SingleStepCall { .. } => return None,
            }
        } else {
            // Standard unsummarized CallNode induction.
            let tv = c.timer;
            let adj = format!("adjState_{cid}");
            let adj_f = match c.counter {
                Some(cv) => format!("x{tv} := st.x{tv} - done, x{cv} := st.x{cv} + done"),
                None => format!("x{tv} := st.x{tv} - done"),
            };
            let _ = writeln!(
                s,
                "def {adj} (st : State) (done : Nat) : State :=\n  {{ st with {adj_f} }}\n"
            );
            let mut prws = Vec::new();
            for &(oid, ref op) in &c.body_ops {
                let _ = writeln!(s, "theorem op_{oid}_pres_{tv} (st : State) : (stepOp_{oid} st).x{tv} = st.x{tv} := by\n  unfold stepOp_{oid}");
                emit_op_split_leaves(&mut s, op, None, 2, "rfl");
                let _ = writeln!(s);
                prws.push(format!("op_{oid}_pres_{tv}"));
            }
            prws.reverse();
            let rw_t = if prws.is_empty() {
                "rfl".into()
            } else {
                format!("rw [{}]", prws.join(", "))
            };
            let _ = writeln!(s, "theorem stepBody_{cid}_pres_{tv} (st : State) : (stepBody_{cid} st).x{tv} = st.x{tv} := by\n  unfold stepBody_{cid}; {rw_t}\n");
            let body_leaf = close_mlinv_tac(&cert.multiloc_cert, Some(c.in_loc), c.in_loc, &adj);
            let gp = c
                .guard
                .map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
            let _ = writeln!(s, "theorem ml_body_step_{cid} (st : State) (done : Nat) (hrem : done < st.x{tv}){gp} (hi : MLInv {} ({adj} st done)) : MLInv {} ({adj} (stepBody_{cid} st) (done + 1)) := by\n  unfold stepBody_{cid}", c.in_loc, c.in_loc);
            emit_gen_and_split(&mut s, &c.body_ops, width, &body_leaf);
            let exit_tac = close_mlinv_tac(&cert.multiloc_cert, Some(c.in_loc), c.post_loc, "");
            let _ = writeln!(s, "theorem ml_exit_timer_{cid} (st : State) (hi : MLInv {} st) (hz : st.x{tv} = 0) : MLInv {} st := by\n  {exit_tac}\n", c.in_loc, c.post_loc);
            if let Some(gv) = c.guard {
                let _ = writeln!(s, "theorem ml_exit_guard_{cid} (st : State) (hi : MLInv {} st) (hz : st.x{gv} = 0) : MLInv {} st := by\n  {exit_tac}\n", c.in_loc, c.post_loc);
                let _ = writeln!(
                    s,
                    "theorem ml_runCall_{cid} (n done : Nat) (st : State) (hrem : done + n = st.x{tv}) (hi : MLInv {} ({adj} st done)) : MLInv {} ({adj} (runCall_{cid} n done st).1 (runCall_{cid} n done st).2) := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; exact ml_exit_timer_{cid} ({adj} st done) hi (by simp only [{adj}]; omega)\n  | succ m ih =>\n    simp only [runCall_{cid}]; split\n    · rename_i hg; have hstep := ml_body_step_{cid} st done (by omega) hg hi; have hpres := stepBody_{cid}_pres_{tv} st; exact ih (done + 1) (stepBody_{cid} st) (by omega) hstep\n    · exact ml_exit_guard_{cid} ({adj} st done) hi (by simp only [{adj}]; omega)\n\ntheorem ml_stepCall_{cid} (st : State) (hi : MLInv {} st) : MLInv {} (stepCall_{cid} st) := by\n  unfold stepCall_{cid}; split\n  · split\n    · have h0 : {adj} st 0 = st := by cases st; simp [{adj}]\n      have hres := ml_runCall_{cid} st.x{tv} 0 st (by omega) (by rw [h0]; exact hi); simpa [{adj}] using hres\n    · exact ml_exit_guard_{cid} st hi (by omega)\n  · exact ml_exit_timer_{cid} st hi (by omega)\n",
                    c.in_loc, c.post_loc, c.in_loc, c.post_loc
                );
            } else {
                let _ = writeln!(
                    s,
                    "theorem ml_runCall_{cid} (n done : Nat) (st : State) (hrem : done + n = st.x{tv}) (hi : MLInv {} ({adj} st done)) : MLInv {} ({adj} (runCall_{cid} n st) (done + n)) := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; exact ml_exit_timer_{cid} ({adj} st (done + 0)) (by simpa [Nat.add_zero] using hi) (by simp only [{adj}]; omega)\n  | succ m ih =>\n    simp only [runCall_{cid}]; have hstep := ml_body_step_{cid} st done (by omega) hi; have hpres := stepBody_{cid}_pres_{tv} st\n    have hres := ih (done + 1) (stepBody_{cid} st) (by omega) hstep; simpa [show done + 1 + m = done + (m + 1) by omega] using hres\n\ntheorem ml_stepCall_{cid} (st : State) (hi : MLInv {} st) : MLInv {} (stepCall_{cid} st) := by\n  unfold stepCall_{cid}; split\n  · have h0 : {adj} st 0 = st := by cases st; simp [{adj}]\n    have hres := ml_runCall_{cid} st.x{tv} 0 st (by omega) (by rw [h0]; exact hi); simpa [{adj}, Nat.zero_add] using hres\n  · exact ml_exit_timer_{cid} st hi (by omega)\n",
                    c.in_loc, c.post_loc, c.in_loc, c.post_loc
                );
            }
        }
        emit_blk(
            &mut s,
            &format!("ml_post_{cid}"),
            &c.post_ops,
            c.post_loc,
            next_target,
            &mut next_loc,
        );
    }

    let chain = calls.iter().fold("ml_pre st hi".to_owned(), |acc, c| {
        format!("ml_post_{} _ (ml_stepCall_{} _ ({acc}))", c.cid, c.cid)
    });
    let init_tac = close_mlinv_tac(&cert.multiloc_cert, None, 0, "initState");
    let _ = writeln!(
        s,
        "theorem ml_stepPass (st : State) (hi : MLInv 0 st) : MLInv 0 (stepPass st) := by\n  unfold stepPass; exact {chain}\n\n\
         theorem ml_runSteps (n : Nat) (st : State) (hi : MLInv 0 st) : MLInv 0 (runSteps n st) := by\n\
         \x20 induction n generalizing st with\n\
         \x20 | zero => exact hi\n\
         \x20 | succ m ih => exact ih (stepPass st) (ml_stepPass st hi)\n\n\
         theorem ml_safe (st : State) (hi : MLInv 0 st) : st.x{stop_var} > 0 := by\n  (try simp only [MLInv] at hi); omega\n\n\
         theorem ml_init : MLInv 0 initState := by\n  {init_tac}\n\n\
         theorem never_zero (t : Nat) : (runSteps t initState).x{stop_var} > 0 :=\n  ml_safe _ (ml_runSteps t initState ml_init)\n\n\
         end BlindCert"
    );
    Some(s)
}
