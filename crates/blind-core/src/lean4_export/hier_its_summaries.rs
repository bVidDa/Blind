//! Per-`CallSummaryKind` Lean 4.37.0 lemma emitters for `HierarchicalItsSummary`.
//!
//! Extracted from `hier_its.rs` so each call-summary family (`DeadCall`, `SingleStepCall`,
//! `AffineDrainCall`, `DivModCall`, and `OneHotRingDivMod`) lives in its own focused module.

use blind_ir::CompactOp;
use core::fmt::Write;

use super::common::{and_omega, emit_op_split_leaves};
use super::hier::CompiledStep;
use super::hier_its::{emit_body_preserves_var, emit_op_split_seq};
use crate::hierarchy::compositional_prove::{
    AffineDrainSummary, CallSummaryKind, DeadCallReason, DivModSummary, OneHotRingDivModSummary,
    SingleStepMode,
};

pub(super) fn fixed_cond(st: &str, fvs: &[(usize, i64)]) -> String {
    if fvs.is_empty() {
        "True".into()
    } else {
        fvs.iter()
            .map(|&(v, c)| format!("{st}.x{v} = {c}"))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    }
}

pub(super) fn dm_cond(st: &str, dm: &DivModSummary) -> String {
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

pub(super) fn ring_cond(st: &str, ring: &OneHotRingDivModSummary) -> String {
    let mut parts: Vec<String> = ring
        .fixed_vars
        .iter()
        .map(|&(v, c)| format!("{st}.x{v} = {c}"))
        .collect();
    let sum_r = ring
        .ring_vars
        .iter()
        .map(|&v| format!("{st}.x{v}"))
        .collect::<Vec<_>>()
        .join(" + ");
    parts.push(format!("{sum_r} = 1"));
    parts.join(" ∧ ")
}

fn ring_phase_expr(st: &str, ring: &OneHotRingDivModSummary) -> String {
    let terms: Vec<String> = ring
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
    if terms.is_empty() {
        "0".into()
    } else {
        terms.join(" + ")
    }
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

pub(super) fn collect_body_ops(body: &[CompiledStep]) -> Vec<(usize, CompactOp)> {
    body.iter()
        .filter_map(|s| match s {
            CompiledStep::Op { id, op } => Some((*id, *op)),
            _ => None,
        })
        .collect()
}

pub(super) fn fmt_aff_expr(
    st: &str,
    v: usize,
    delta: i64,
    n_expr: &str,
    fixed: Option<i64>,
) -> String {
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
pub(super) fn emit_call_summary_lemmas(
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
                        emit_op_split_leaves(
                            s,
                            op,
                            None,
                            2,
                            "first | rfl | omega | (cases st; (try dsimp only at *); congr 1 <;> omega)",
                        );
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
                        let _ = writeln!(s, "theorem runCall_{cid}_succ (n done : Nat) (st : State) (hg : st.x{gv} > 0) :\n    runCall_{cid} (n + 1) done st = (stepBody_{cid} st, done + n + 1) := by\n  induction n generalizing done st with\n  | zero => rw [runCall_{cid}]; simp only [ite_eq_left_iff]; intro h; exact absurd hg h\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [hg, ite_true]\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by rw [stepBody_{cid}_pres_{gv}]; exact hg\n    rw [ih (done + 1) (stepBody_{cid} st) hg', stepBody_{cid}_idemp]; congr 1; omega\n");
                        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) (hg : st.x{gv} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} 0 st = (stepBody_{cid} st, st.x{timer}) := by\n    cases h : st.x{timer} with | zero => omega | succ m => rw [runCall_{cid}_succ m 0 st hg]; congr 1; omega\n  unfold stepCall_{cid}; simp only [ht, hg, ite_true]; rw [hr]; (try dsimp only); rw [stepBody_{cid}_pres_{timer} st, Nat.sub_self]\n");
                    } else {
                        let _ = writeln!(s, "theorem runCall_{cid}_succ (n : Nat) (st : State) : runCall_{cid} (n + 1) st = stepBody_{cid} st := by\n  induction n generalizing st with\n  | zero => rfl\n  | succ m ih => rw [runCall_{cid}, ih (stepBody_{cid} st), stepBody_{cid}_idemp]\n");
                        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} st = stepBody_{cid} st := by\n    cases h : st.x{timer} with | zero => omega | succ m => exact runCall_{cid}_succ m st\n  unfold stepCall_{cid}; simp only [ht, ite_true]; rw [hr]; (try dsimp only); rw [stepBody_{cid}_pres_{timer} st, Nat.sub_self]\n");
                    }
                }
                SingleStepMode::GuardClearedInOne { guard_var } => {
                    let upd = match counter {
                        Some(cv) => format!("{{ stepBody_{cid} st with x{timer} := st.x{timer} - 1, x{cv} := (stepBody_{cid} st).x{cv} + 1 }}"),
                        None => format!("{{ stepBody_{cid} st with x{timer} := st.x{timer} - 1 }}"),
                    };
                    let _ = writeln!(s, "theorem stepBody_{cid}_clears_g (st : State) : (stepBody_{cid} st).x{guard_var} = 0 := by\n  have hz := stepBody_{cid}_zeros st; omega\n");
                    let _ = writeln!(s, "theorem runCall_{cid}_one (n done : Nat) (st : State) (hg : st.x{guard_var} > 0) :\n    runCall_{cid} (n + 1) done st = (stepBody_{cid} st, done + 1) := by\n  rw [runCall_{cid}]; simp only [hg, ite_true]\n  cases n with\n  | zero => rfl\n  | succ m =>\n    have hz : ¬ ((stepBody_{cid} st).x{guard_var} > 0) := by have h0 := stepBody_{cid}_clears_g st; omega\n    rw [runCall_{cid}]; simp only [hz, ite_false]\n");
                    let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (ht : st.x{timer} > 0) (hg : st.x{guard_var} > 0) :\n    stepCall_{cid} st = {upd} := by\n  have hr : runCall_{cid} st.x{timer} 0 st = (stepBody_{cid} st, 1) := by\n    cases h : st.x{timer} with | zero => omega | succ m => exact runCall_{cid}_one m 0 st hg\n  unfold stepCall_{cid}; simp only [ht, hg, ite_true]; rw [hr]; (try dsimp only); rw [stepBody_{cid}_pres_{timer} st]\n");
                }
            }
        }
        CallSummaryKind::AffineDrainCall(aff) => {
            emit_affine_lemmas(s, width, cid, timer, guard, counter, body, aff);
        }
        CallSummaryKind::DivModCall(dm) => {
            emit_divmod_lemmas(s, width, cid, timer, guard, counter, body, dm);
        }
        CallSummaryKind::OneHotRingDivMod(ring) => {
            emit_onehot_ring_lemmas(s, width, cid, timer, guard, counter, body, ring);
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
        let _ = writeln!(s, "theorem runCall_{cid}_affine (n done : Nat) (st : State) (hf : {fc}) :\n    {rc} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    by_cases hgp : st.x{gv} > 0\n    · rw [runCall_{cid}]; simp only [hgp, ite_true]\n      have hb := stepBody_{cid}_affine st hf hgp\n      have hf' : {fcb} := by {}\n      have hr := ih (done + 1) (stepBody_{cid} st) hf'; {}\n    · rw [runCall_{cid}]; simp only [hgp, ite_false]; {}\n", and_omega(width + 1), and_omega(nf), and_omega(width + 1), and_omega(width + 1));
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
        let _ = writeln!(s, "theorem runCall_{cid}_affine (n done : Nat) (st : State) (hf : {fc}) (hg : st.x{gv} > 0) :\n    {rc} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [hg, ite_true]\n    have hb := stepBody_{cid}_affine st hf hg\n    have hf' : {fcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", and_omega(width + 1), and_omega(nf), and_omega(width + 1));
        let post = sc_post(&format!("st.x{timer}"), "0".into());
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {fc}) (hg : st.x{gv} > 0) :\n    {post} := by\n  unfold stepCall_{cid}; split\n  · simp only [hg, ite_true]; have hr := runCall_{cid}_affine st.x{timer} 0 st hf hg; (try dsimp only); {}\n  · {}\n", and_omega(width), and_omega(width));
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
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n done : Nat) (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [hg, ite_true]\n    have hb := stepBody_{cid}_divmod st hf hg\n    have hf' : {dcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {dc}) (hg : st.x{gv} > 0) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · simp only [hg, ite_true]; have hr := runCall_{cid}_divmod st.x{timer} 0 st hf hg; (try dsimp only); {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    } else {
        let rc = rel(&format!("(runCall_{cid} n st)"), "n", false);
        let _ = writeln!(s, "theorem runCall_{cid}_divmod (n : Nat) (st : State) (hf : {dc}) :\n    {} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_divmod st hf\n    have hf' : {dcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", rc.join(" ∧ "), and_omega(rc.len()), and_omega(nd), and_omega(rc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {dc}) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_divmod st.x{timer} st hf; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_onehot_ring_lemmas(
    s: &mut String,
    width: usize,
    cid: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body: &[CompiledStep],
    ring: &OneHotRingDivModSummary,
) {
    let bops = collect_body_ops(body);
    let d = ring.ring_vars.len();
    let q = ring.quotient_var;
    let (mut fmap, mut emap) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &ring.fixed_vars {
        fmap[v] = Some(c);
    }
    for &(v, e) in &ring.extra_deltas {
        emap[v] = e;
    }
    let (rc, rcb) = (
        ring_cond("st", ring),
        ring_cond(&format!("(stepBody_{cid} st)"), ring),
    );
    let hg_arg = guard.map_or_else(String::new, |gv| format!(" (hg : st.x{gv} > 0)"));
    let st_ph = ring_phase_expr("st", ring);
    let rel = |lhs: &str, n: &str, is_call: bool| -> Vec<String> {
        let mut cl: Vec<String> = ring
            .fixed_vars
            .iter()
            .map(|&(fv, fc)| format!("{lhs}.x{fv} = {fc}"))
            .collect();
        let sum_lhs = ring
            .ring_vars
            .iter()
            .map(|&v| format!("{lhs}.x{v}"))
            .collect::<Vec<_>>()
            .join(" + ");
        cl.push(format!("{sum_lhs} = 1"));
        let lhs_ph = ring_phase_expr(lhs, ring);
        cl.push(format!(
            "{d} * {lhs}.x{q} + ({lhs_ph}) = {d} * st.x{q} + ({st_ph}) + {n}"
        ));
        for v in 0..width {
            if fmap[v].is_some() || v == q || ring.ring_vars.contains(&v) {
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
    let _ = writeln!(s, "theorem stepBody_{cid}_ring (st : State) (hf : {rc}){hg_arg} :\n    {} := by\n  unfold stepBody_{cid}", step_cl.join(" ∧ "));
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

    let nd = ring.fixed_vars.len() + 1;
    let sc_cl = rel(
        &format!("(stepCall_{cid} st)"),
        &format!("st.x{timer}"),
        true,
    );
    if let Some(gv) = guard {
        let mut rcc = vec![format!("(runCall_{cid} n done st).2 = done + n")];
        rcc.extend(rel(&format!("(runCall_{cid} n done st).1"), "n", false));
        let _ = writeln!(s, "theorem runCall_{cid}_ring (n done : Nat) (st : State) (hf : {rc}) (hg : st.x{gv} > 0) :\n    {} := by\n  induction n generalizing done st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; simp only [hg, ite_true]\n    have hb := stepBody_{cid}_ring st hf hg\n    have hf' : {rcb} := by {}\n    have hg' : (stepBody_{cid} st).x{gv} > 0 := by omega\n    have hr := ih (done + 1) (stepBody_{cid} st) hf' hg'; {}\n", rcc.join(" ∧ "), and_omega(rcc.len()), and_omega(nd), and_omega(rcc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {rc}) (hg : st.x{gv} > 0) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · simp only [hg, ite_true]; have hr := runCall_{cid}_ring st.x{timer} 0 st hf hg; (try dsimp only); {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    } else {
        let rcc = rel(&format!("(runCall_{cid} n st)"), "n", false);
        let _ = writeln!(s, "theorem runCall_{cid}_ring (n : Nat) (st : State) (hf : {rc}) :\n    {} := by\n  induction n generalizing st with\n  | zero => simp only [runCall_{cid}]; {}\n  | succ m ih =>\n    rw [runCall_{cid}]; have hb := stepBody_{cid}_ring st hf\n    have hf' : {rcb} := by {}\n    have hr := ih (stepBody_{cid} st) hf'; {}\n", rcc.join(" ∧ "), and_omega(rcc.len()), and_omega(nd), and_omega(rcc.len()));
        let _ = writeln!(s, "theorem stepCall_{cid}_summary (st : State) (hf : {rc}) :\n    {} := by\n  unfold stepCall_{cid}; split\n  · have hr := runCall_{cid}_ring st.x{timer} st hf; dsimp only; {}\n  · {}\n", sc_cl.join(" ∧ "), and_omega(sc_cl.len()), and_omega(sc_cl.len()));
    }
}
