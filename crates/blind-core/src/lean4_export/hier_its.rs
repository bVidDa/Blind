//! Zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.36.0 proof compiler for
//! `ProofAxiom::HierarchicalItsSummary(HierItsSummaryCert)` (Wave 50).
//!
//! Emits compositional summary lemmas for every `CallSummaryKind` (`DeadCall`,
//! `SingleStepCall`, `AffineDrainCall`, `DivModCall`) and composes them with the
//! `blind-its` inductive invariant `itsInv` to prove `theorem never_zero`.

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr};
use blind_its::{ItsCert, ItsLinIneq, ItsModGuard};
use core::fmt::Write;

use super::hier::{emit_prefix_pos, CompiledStep};
use super::{
    and_omega, and_tac, dedup_guards, emit_op_split_leaves, emit_runsteps_ind, fmt_int_linexpr,
    op_branch_eq_prop, OpBranch,
};
use crate::hierarchy::compositional_prove::{
    AffineDrainSummary, CallSummaryKind, DeadCallReason, DivModSummary, HierItsSummaryCert,
    SingleStepMode,
};

fn fmt_int_const(v: i64) -> String {
    if v >= 0 {
        format!("({v} : Int)")
    } else {
        format!("(-{} : Int)", v.unsigned_abs())
    }
}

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

fn dm_cond(st: &str, dm: &DivModSummary) -> String {
    let mut parts: Vec<String> = dm
        .fixed_vars
        .iter()
        .map(|&(v, c)| format!("{st}.x{v} = {c}"))
        .collect();
    parts.push(format!(
        "{st}.x{} + {st}.x{} = {}",
        dm.remainder_var,
        dm.complement_var,
        dm.divisor - 1
    ));
    parts.join(" ∧ ")
}

fn eq_all_vars(lhs: &str, rhs: &str, w: usize) -> String {
    (0..w)
        .map(|v| format!("{lhs}.x{v} = {rhs}.x{v}"))
        .collect::<Vec<_>>()
        .join(" ∧ ")
}

fn zero_prop(st: &str, zs: &[usize]) -> String {
    if zs.is_empty() {
        "True".into()
    } else {
        zs.iter()
            .map(|&v| format!("{st}.x{v} = 0"))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    }
}

fn collect_body_ops(body: &[CompiledStep]) -> Vec<(usize, CompactOp)> {
    body.iter()
        .filter_map(|s| match s {
            CompiledStep::Op { id, op } => Some((*id, *op)),
            _ => None,
        })
        .collect()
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

fn emit_body_zeros_lemma(
    s: &mut String,
    cid: usize,
    body: &[CompiledStep],
    width: usize,
) -> Vec<usize> {
    let mut z = vec![false; width];
    let mut z_lists: Vec<Vec<usize>> = vec![Vec::new()];
    for step in body {
        if let CompiledStep::Op { op, .. } = step {
            let dead = op.src_slice().iter().any(|&v| z[v as usize])
                || op.guard_slice().iter().any(|&g| z[g as usize]);
            if !dead {
                for &t in op.target_slice() {
                    z[t as usize] = false;
                }
                if op.nguard == 0
                    && (op.nsrc == 1 || op.sources[0] == op.sources[1])
                    && !op.target_slice().contains(&op.sources[0])
                {
                    z[op.sources[0] as usize] = true;
                }
            }
        }
        z_lists.push((0..width).filter(|&v| z[v]).collect());
    }
    for (k, step) in body.iter().enumerate() {
        let CompiledStep::Op { id, op } = step else {
            continue;
        };
        let (pre, post) = (
            zero_prop("st", &z_lists[k]),
            zero_prop(&format!("(stepOp_{id} st)"), &z_lists[k + 1]),
        );
        let _ = writeln!(
            s,
            "theorem body_{cid}_z_{k} (st : State) (_hz : {pre}) : {post} := by"
        );
        if z_lists[k + 1].is_empty() {
            let _ = writeln!(s, "  trivial\n");
        } else {
            let _ = writeln!(s, "  unfold stepOp_{id}");
            emit_op_split_leaves(
                s,
                op,
                None,
                2,
                &format!("(try dsimp only at *); {}", and_omega(z_lists[k + 1].len())),
            );
            let _ = writeln!(s);
        }
    }
    let final_zs = z_lists.last().cloned().unwrap_or_default();
    let _ = writeln!(
        s,
        "theorem stepBody_{cid}_zeros (st : State) : {} := by",
        zero_prop(&format!("(stepBody_{cid} st)"), &final_zs)
    );
    if final_zs.is_empty() {
        let _ = writeln!(s, "  trivial\n");
    } else {
        let (mut cur, mut chain) = ("st".to_string(), "trivial".to_string());
        for (k, step) in body.iter().enumerate() {
            let CompiledStep::Op { id, .. } = step else {
                continue;
            };
            chain = format!("body_{cid}_z_{k} ({cur}) ({chain})");
            cur = format!("stepOp_{id} ({cur})");
        }
        let _ = writeln!(s, "  unfold stepBody_{cid}\n  exact {chain}\n");
    }
    final_zs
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
    let all_v: Vec<usize> = (0..width).collect();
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
        let eqs = op_branch_eq_prop(op, width, &prev, &next, &all_v, br);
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
fn emit_call_summary_lemmas(
    s: &mut String,
    width: usize,
    cid: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body: &[CompiledStep],
    summary: &CallSummaryKind,
) {
    match summary {
        CallSummaryKind::DeadCall {
            reason: DeadCallReason::TimerZero,
        } => {
            let _ = writeln!(s, "theorem stepCall_{cid}_dead (st : State) (hz : st.x{timer} = 0) : stepCall_{cid} st = st := by\n  unfold stepCall_{cid}; split\n  · omega\n  · rfl\n");
        }
        CallSummaryKind::DeadCall {
            reason: DeadCallReason::GuardZero { guard_var },
        } => {
            let _ = writeln!(s, "theorem stepCall_{cid}_dead (st : State) (hz : st.x{guard_var} = 0) : stepCall_{cid} st = st := by\n  unfold stepCall_{cid}; split\n  · split\n    · omega\n    · rfl\n  · rfl\n");
        }
        CallSummaryKind::SingleStepCall { mode } => {
            emit_body_preserves_var(s, cid, body, timer);
            let fz = emit_body_zeros_lemma(s, cid, body, width);
            match mode {
                SingleStepMode::IdempotentBody => {
                    if let Some(gv) = guard {
                        emit_body_preserves_var(s, cid, body, gv);
                    }
                    let zp = zero_prop("st", &fz);
                    let mut rws = Vec::new();
                    for (k, step) in body.iter().enumerate() {
                        let CompiledStep::Op { id, op } = step else {
                            continue;
                        };
                        let _ = writeln!(s, "theorem body_{cid}_noop_{k} (st : State) (hz : {zp}) : stepOp_{id} st = st := by\n  unfold stepOp_{id}");
                        emit_op_split_leaves(s, op, None, 2, "first | rfl | omega | (cases st; (try dsimp only at *); congr 1 <;> omega)");
                        let _ = writeln!(s);
                        rws.push(format!("body_{cid}_noop_{k} st hz"));
                    }
                    let rw_s = if rws.is_empty() {
                        "rfl".into()
                    } else {
                        format!("rw [{}]", rws.join(", "))
                    };
                    let _ = writeln!(s, "theorem stepBody_{cid}_noop (st : State) (hz : {zp}) : stepBody_{cid} st = st := by\n  unfold stepBody_{cid}; {rw_s}\n\ntheorem stepBody_{cid}_idemp (st : State) : stepBody_{cid} (stepBody_{cid} st) = stepBody_{cid} st :=\n  stepBody_{cid}_noop _ (stepBody_{cid}_zeros st)\n");
                    let upd = match counter {
                        Some(cv) => format!("{{ stepBody_{cid} st with x{timer} := 0, x{cv} := (stepBody_{cid} st).x{cv} + st.x{timer} }}"),
                        None => format!("{{ stepBody_{cid} st with x{timer} := 0 }}"),
                    };
                    if let Some(gv) = guard {
                        let _ = writeln!(s, "theorem runCall_{cid}_succ (n done : Nat) (st : State) (hg : st.x{gv} > 0) :\n    runCall_{cid} (n + 1) done st = (stepBody_{cid} st, done + n + 1) := by\n  induction n generalizing done st with\n  | zero => rw [runCall_{cid}]; simp only [ite_eq_left_iff]; intro h; exact absurd hg h\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [if_pos hg]\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by rw [stepBody_{cid}_pres_{gv}]; exact hg\n    rw [ih (done + 1) (stepBody_{cid} st) hg', stepBody_{cid}_idemp]; congr 1; omega\n");
                        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) (hg : st.x{gv} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} 0 st = (stepBody_{cid} st, st.x{timer}) := by\n    cases h : st.x{timer} with | zero => omega | succ m => rw [runCall_{cid}_succ m 0 st hg]; congr 1; omega\n  unfold stepCall_{cid}; rw [if_pos ht, if_pos hg, hr]; dsimp only; rw [stepBody_{cid}_pres_{timer} st, Nat.sub_self]\n");
                    } else {
                        let _ = writeln!(s, "theorem runCall_{cid}_succ (n : Nat) (st : State) : runCall_{cid} (n + 1) st = stepBody_{cid} st := by\n  induction n generalizing st with\n  | zero => rfl\n  | succ m ih => rw [runCall_{cid}, ih (stepBody_{cid} st), stepBody_{cid}_idemp]\n");
                        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} st = stepBody_{cid} st := by\n    cases h : st.x{timer} with | zero => omega | succ m => exact runCall_{cid}_succ m st\n  unfold stepCall_{cid}; rw [if_pos ht, hr]; dsimp only; rw [stepBody_{cid}_pres_{timer} st, Nat.sub_self]\n");
                    }
                }
                SingleStepMode::GuardClearedInOne { guard_var } => {
                    let upd = match counter {
                        Some(cv) => format!("{{ stepBody_{cid} st with x{timer} := st.x{timer} - 1, x{cv} := (stepBody_{cid} st).x{cv} + 1 }}"),
                        None => format!("{{ stepBody_{cid} st with x{timer} := st.x{timer} - 1 }}"),
                    };
                    let _ = writeln!(s, "theorem stepBody_{cid}_clears_g (st : State) : (stepBody_{cid} st).x{guard_var} = 0 := by\n  have hz := stepBody_{cid}_zeros st; omega\n");
                    let _ = writeln!(s, "theorem runCall_{cid}_one (n done : Nat) (st : State) (hg : st.x{guard_var} > 0) :\n    runCall_{cid} (n + 1) done st = (stepBody_{cid} st, done + 1) := by\n  rw [runCall_{cid}]; simp only [if_pos hg]\n  cases n with\n  | zero => rfl\n  | succ m =>\n    have hz : ¬ ((stepBody_{cid} st).x{guard_var} > 0) := by have h0 := stepBody_{cid}_clears_g st; omega\n    rw [runCall_{cid}]; simp only [if_neg hz]\n");
                    let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) (hg : st.x{guard_var} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} 0 st = (stepBody_{cid} st, 1) := by\n    cases h : st.x{timer} with | zero => omega | succ m => exact runCall_{cid}_one m 0 st hg\n  unfold stepCall_{cid}; rw [if_pos ht, if_pos hg, hr]; dsimp only; rw [stepBody_{cid}_pres_{timer} st]\n");
                }
            }
        }
        CallSummaryKind::AffineDrainCall(aff) => {
            emit_affine_lemmas(s, width, cid, timer, guard, counter, body, aff)
        }
        CallSummaryKind::DivModCall(dm) => {
            emit_divmod_lemmas(s, width, cid, timer, guard, counter, body, dm)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_affine_lemmas(
    s: &mut String,
    width: usize,
    cid: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body: &[CompiledStep],
    aff: &AffineDrainSummary,
) {
    let bops = collect_body_ops(body);
    let (mut fmap, mut dmap) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &aff.fixed_vars {
        fmap[v] = Some(c);
    }
    for &(v, d) in &aff.deltas {
        dmap[v] = d;
    }
    let (fc, fcb) = (
        fixed_cond("st", &aff.fixed_vars),
        fixed_cond(&format!("(stepBody_{cid} st)"), &aff.fixed_vars),
    );
    let g_drains = guard.is_some_and(|g| dmap[g] == -1);
    let hg_arg = guard.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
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
    for (i, (oid, _)) in bops.iter().enumerate() {
        let prev = if i == 0 { "st".into() } else { format!("b{i}") };
        let _ = writeln!(s, "  generalize hb{i} : stepOp_{oid} {prev} = b{}", i + 1);
    }
    emit_op_split_seq(s, &bops, width, "b", "hb", "st", 0, 0, &and_omega(width), 2);
    let _ = writeln!(s);

    let sc_post = |done_e: &str, t_rhs: String| {
        (0..width)
            .map(|v| {
                let rhs = if v == timer {
                    t_rhs.clone()
                } else if counter == Some(v) {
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
        let gv = guard.unwrap();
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
            &format!("min st.x{timer} st.x{gv}"),
            format!("st.x{timer} - min st.x{timer} st.x{gv}"),
        );
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {fc}) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · split\n    · have hr := runCall_{cid}_affine st.x{timer} 0 st hf; dsimp only; {}\n    · {}\n  · {}\n", and_omega(width), and_omega(width), and_omega(width));
    } else if let Some(gv) = guard {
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
        let post = sc_post(&format!("st.x{timer}"), "0".into());
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {fc}) (hg : st.x{gv} > 0) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · rw [if_pos hg]; have hr := runCall_{cid}_affine st.x{timer} 0 st hf hg; dsimp only; {}\n  · {}\n", and_omega(width), and_omega(width));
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
        let post = sc_post(&format!("st.x{timer}"), "0".into());
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {fc}) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_affine st.x{timer} st hf; dsimp only; {}\n  · {}\n", and_omega(width), and_omega(width));
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_divmod_lemmas(
    s: &mut String,
    width: usize,
    cid: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body: &[CompiledStep],
    dm: &DivModSummary,
) {
    let bops = collect_body_ops(body);
    let (d, q, r, sv) = (
        dm.divisor,
        dm.quotient_var,
        dm.remainder_var,
        dm.complement_var,
    );
    let (mut fmap, mut emap) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &dm.fixed_vars {
        fmap[v] = Some(c);
    }
    for &(v, e) in &dm.extra_deltas {
        emap[v] = e;
    }
    let (dc, dcb) = (
        dm_cond("st", dm),
        dm_cond(&format!("(stepBody_{cid} st)"), dm),
    );
    let hg_arg = guard.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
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
            let rhs = if is_call && v == timer {
                "0".into()
            } else if is_call && counter == Some(v) {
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
    for (i, (oid, _)) in bops.iter().enumerate() {
        let prev = if i == 0 { "st".into() } else { format!("b{i}") };
        let _ = writeln!(s, "  generalize hb{i} : stepOp_{oid} {prev} = b{}", i + 1);
    }
    emit_op_split_seq(
        s,
        &bops,
        width,
        "b",
        "hb",
        "st",
        0,
        0,
        &and_omega(step_cl.len()),
        2,
    );
    let _ = writeln!(s);

    let nd = dm.fixed_vars.len() + 1;
    let sc_cl = rel(
        &format!("(stepCall_{cid} st)"),
        &format!("st.x{timer}"),
        true,
    );
    if let Some(gv) = guard {
        let mut rc = vec![format!("(runCall_{cid} n done st).2 = done + n")];
        rc.extend(rel(&format!("(runCall_{cid} n done st).1"), "n", false));
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n done : Nat) (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [if_pos hg]\n    have hb := stepBody_{cid}_divmod st hf hg\n    have hf' : {dcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · rw [if_pos hg]; have hr := runCall_{cid}_divmod st.x{timer} 0 st hf hg; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    } else {
        let rc = rel(&format!("(runCall_{cid} n st)"), "n", false);
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n : Nat) (st : State) (hf : {dc}) :\n    {} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_divmod st hf\n    have hf' : {dcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {dc}) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_divmod st.x{timer} st hf; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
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
    let (prev, next, all_v) = (
        if idx == 0 {
            "st".into()
        } else {
            format!("s{idx}")
        },
        format!("s{}", idx + 1),
        (0..width).collect::<Vec<_>>(),
    );
    match &steps[idx] {
        CompiledStep::Op { id, op } => {
            let guards = dedup_guards(op);
            if gp == 0 {
                let _ = writeln!(s, "{ind}unfold stepOp_{id} at h{idx}");
            }
            let finish = |s: &mut String, pad: &str, br: OpBranch, ni: usize| {
                let eqs = op_branch_eq_prop(op, width, &prev, &next, &all_v, br);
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
    let all_v: Vec<usize> = (0..width).collect();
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
        let eqs = op_branch_eq_prop(op, width, &bp, &bn, &all_v, br);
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

/// Emit the complete Lean 4.36.0 proof body for `ProofAxiom::HierarchicalItsSummary`.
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
