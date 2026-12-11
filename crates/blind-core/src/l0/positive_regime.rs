//! Axiom 11 (`PositiveRegimeLock`): Exact zero-float polyhedral cone lock, `O(log t)`
//! `NatMatrix` powering, and independently verifiable `StopResult::Never` certificates for
//! ungraded exponential and alternating-branch `GeneralL0` machines (`PID 3342217` $\varphi^t$,
//! `PID 3343513` $2^t$, `PID 6686005` $(1+\sqrt{2})^t$, `PID 9451340`, `17723714`, `18011084`).

use blind_bigint::{BitBudget, Nat};
use blind_ir::{classify_l0_topology, CompactOp, L0Topology};
use serde::Serialize;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;
use crate::d0::{MaskKey, SupportGraph, SupportMatrix};
use crate::l0::cone_algebra::{
    build_full_nat_matrix, split_core_and_sinks, step_symbolic_ops, work_budget_exhausted, Cone,
    Feas, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    build_var_indices, comp_var_mask, component_for_var, cone_from_spec, cone_to_ineqs_vec,
    core_vec, resolve_ro_guards_for_state, split_connected_components, state_enters_cone,
    step_cone_single_leaf, step_lit_pos, EvalStepper, WorkBudgetReset,
};
use crate::l0::resources::{eval_l0_component, eval_nat_matrix};
use crate::literal::{exec_op_nat, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const REGIME_WORK_BUDGET: u32 = 16_000;
const MAX_DETECT_TRANSIENT: usize = 16;
const MAX_VERIFY_TRANSIENT: u64 = 64;
const MAX_REGIME_INEQS: usize = 10;
const MAX_PULLBACK_ROUNDS: usize = 6;
const DETECT_BIT_HEADROOM: u64 = 512;

/// Independently verifiable `PositiveRegimeLock` certificate proving that after
/// `transient_steps` literal passes (`x[stop_var] > 0` throughout), the state enters a
/// self-invariant polyhedral cone `C` of return period `period in {1, 2}` on which every pass
/// executes a single fixed linear branch with `x[stop_var] > 0` forever.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PositiveRegimeCert {
    pub stop_var: usize,
    pub transient_steps: u64,
    pub core_vars: Vec<usize>,
    pub zero_mask: u8,
    pub pos_mask: u8,
    pub ineqs: Vec<(Vec<i64>, bool)>,
    pub period: u8,
}

fn step_cone_period(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    cone: &Cone,
    period: usize,
) -> Option<(PassOut, Option<PassOut>)> {
    let l1 = step_cone_single_leaf(ops, width, core_vars, sink_vars, cone)?;
    if period == 1 {
        return state_enters_cone(cone, &l1.core, cone).then_some((l1, None));
    }
    let k = core_vars.len();
    let (ci, si) = build_var_indices(width, core_vars, sink_vars);
    let mut out2 = Vec::new();
    step_symbolic_ops(
        ops,
        0,
        0,
        &ci,
        &si,
        l1.cone.clone(),
        l1.core.clone(),
        l1.sinks.clone(),
        &mut out2,
        2,
    )?;
    if out2.len() != 1 {
        return None;
    }
    let l2 = out2.pop().unwrap();
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    (state_enters_cone(cone, &id_core, &l2.cone) && state_enters_cone(cone, &l2.core, cone))
        .then_some((l2, Some(l1)))
}

struct TracePass {
    core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    end_state: Vec<Nat>,
    req_pos_mask: u8,
    req_ineqs: SmallVec<[(LinExpr, bool); 10]>,
}

/// Inspect nonnegativity of `e`: returns `(all_nonneg, single_positive_var)`.
fn classify_nonneg_unit(e: &LinExpr, k: usize) -> (bool, Option<usize>) {
    let (mut all_ge, mut single) = (true, None);
    let mut multi = false;
    for (i, &c) in e.c.iter().enumerate().take(k) {
        if c < 0 {
            all_ge = false;
            single = None;
            break;
        }
        if c > 0 {
            if single.is_some() {
                multi = true;
            } else {
                single = Some(i);
            }
        }
    }
    (all_ge, if all_ge && !multi { single } else { None })
}

fn push_req_ineq(
    out: &mut SmallVec<[(LinExpr, bool); 10]>,
    pos_mask: &mut u8,
    expr: LinExpr,
    strict: bool,
    k: usize,
) -> bool {
    let e = expr.normalize(k);
    if e.is_zero(k) {
        return !strict;
    }
    let (all_ge, single) = classify_nonneg_unit(&e, k);
    if all_ge && !strict {
        return true;
    }
    if strict {
        if let Some(i) = single {
            *pos_mask |= 1 << i;
            return true;
        }
    }
    if let Some(slot) = out.iter_mut().find(|(u, _)| *u == e) {
        slot.1 |= strict;
        return true;
    }
    if out.len() >= MAX_REGIME_INEQS {
        return false;
    }
    out.push((e, strict));
    true
}

fn trace_concrete_passes(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    start: &[Nat],
    zero_mask: u8,
    period: usize,
) -> Option<(TracePass, Option<SmallVec<[LinExpr; MAX_CORE_VARS]>>)> {
    let k = core_vars.len();
    let (ci, _) = build_var_indices(width, core_vars, sink_vars);
    let mut core_sym: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
        .map(|i| {
            if (zero_mask >> i) & 1 != 0 {
                LinExpr::ZERO
            } else {
                LinExpr::unit(i)
            }
        })
        .collect();
    let (mut st, mut req_pos_mask, mut req_ineqs, mut l1_core) =
        (start.to_vec(), 0u8, SmallVec::new(), None);
    for pass in 0..period {
        for op in ops {
            let mut dead = false;
            for &g in op.guard_slice() {
                let gi = ci[g as usize]?;
                if st[g as usize].is_zero() {
                    if !core_sym[gi].is_zero(k) {
                        let neg = core_sym[gi].neg(k)?;
                        if !push_req_ineq(&mut req_ineqs, &mut req_pos_mask, core_sym[gi], false, k)
                            || !push_req_ineq(&mut req_ineqs, &mut req_pos_mask, neg, false, k)
                        {
                            return None;
                        }
                    }
                    dead = true;
                    break;
                }
                if !push_req_ineq(&mut req_ineqs, &mut req_pos_mask, core_sym[gi], true, k) {
                    return None;
                }
            }
            if dead {
                continue;
            }
            let amt = if !op.is_delta() || op.sources[0] == op.sources[1] {
                let s0 = ci[op.sources[0] as usize]?;
                core::mem::replace(&mut core_sym[s0], LinExpr::ZERO)
            } else {
                let (va, vb) = (op.sources[0] as usize, op.sources[1] as usize);
                let (ca, cb) = (ci[va]?, ci[vb]?);
                let (sm, bg, strict) = if st[va] <= st[vb] {
                    (ca, cb, false)
                } else {
                    (cb, ca, true)
                };
                let diff = core_sym[bg].sub(&core_sym[sm], k)?;
                if !push_req_ineq(&mut req_ineqs, &mut req_pos_mask, diff, strict, k) {
                    return None;
                }
                let a = core::mem::replace(&mut core_sym[sm], LinExpr::ZERO);
                core_sym[bg] = diff;
                a
            };
            for &t in op.target_slice() {
                if let Some(ct) = ci[t as usize] {
                    core_sym[ct] = core_sym[ct].add(&amt, k)?;
                }
            }
            exec_op_nat(op, &mut st);
        }
        if pass == 0 && period == 2 {
            l1_core = Some(core_sym.clone());
        }
    }
    Some((
        TracePass {
            core: core_sym,
            end_state: st,
            req_pos_mask,
            req_ineqs,
        },
        l1_core,
    ))
}

fn add_cone_constraint(cone: &mut Cone, expr: LinExpr, strict: bool) -> bool {
    let k = cone.k;
    let e = expr.mask_zeros(cone.zero_mask, k).normalize(k);
    if e.is_zero(k) {
        return !strict;
    }
    let sig = cone.classify_sign(&e);
    if (strict && matches!(sig, Sign::Pos))
        || (!strict && matches!(sig, Sign::Zero | Sign::Pos | Sign::NonNeg))
    {
        return true;
    }
    let (all_ge, single) = classify_nonneg_unit(&e, k);
    if strict {
        if let Some(i) = single {
            if (cone.zero_mask >> i) & 1 != 0 {
                return false;
            }
            cone.pos_mask |= 1 << i;
            return true;
        }
    } else if all_ge {
        return true;
    }
    if let Some(slot) = cone.ineqs.iter_mut().find(|(u, _)| *u == e) {
        slot.1 |= strict;
        return true;
    }
    if cone.ineqs.len() >= MAX_REGIME_INEQS {
        return false;
    }
    if !strict && cone.ineqs.iter().any(|(u, _)| e.neg(k) == Some(*u)) {
        cone.has_eq = true;
    }
    cone.ineqs.push((e, strict));
    true
}

fn sv_positive_on_cone(
    cone: &Cone,
    core_vars: &[usize],
    sv: usize,
    s_cur: &[Nat],
    l1_opt: Option<&PassOut>,
) -> bool {
    if s_cur[sv].is_zero() {
        return false;
    }
    let Some(sv_ci) = core_vars.iter().position(|&v| v == sv) else {
        return true;
    };
    matches!(cone.classify_sign(&LinExpr::unit(sv_ci)), Sign::Pos)
        && l1_opt.is_none_or(|l1| matches!(cone.classify_sign(&l1.core[sv_ci]), Sign::Pos))
}

struct SynthesizedRegime {
    cone: Cone,
    period: usize,
    lp: PassOut,
    l1_opt: Option<PassOut>,
}

#[allow(clippy::too_many_arguments)]
fn synthesize_cone_at_state(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    start: &[Nat],
    sv_opt: Option<usize>,
    period: usize,
    seed_eq: bool,
) -> Option<SynthesizedRegime> {
    let k = core_vars.len();
    let s_core = core_vec(core_vars, start);
    let mut zm = (0..k).fold(
        0u8,
        |m, i| if s_core[i].is_zero() { m | (1 << i) } else { m },
    );
    let (tr, l1_sym) = loop {
        let (tr, l1_sym) =
            trace_concrete_passes(ops, width, core_vars, sink_vars, start, zm, period)?;
        let nzm = (0..k).fold(0u8, |m, i| {
            if ((zm >> i) & 1 != 0) && tr.end_state[core_vars[i]].is_zero() {
                m | (1 << i)
            } else {
                m
            }
        });
        if nzm == zm {
            break (tr, l1_sym);
        }
        zm = nzm;
    };
    let mut s2 = tr.end_state.clone();
    step_ops_nat(ops, &mut s2);
    if tr.end_state == start || s2 == start {
        return None;
    }
    let mut cone = Cone::from_masks(k, zm, tr.req_pos_mask & !zm);
    if let Some(sv_ci) = sv_opt.and_then(|sv| core_vars.iter().position(|&v| v == sv)) {
        if (zm >> sv_ci) & 1 != 0 {
            return None;
        }
        cone.pos_mask |= 1 << sv_ci;
        if let Some(ref l1_c) = l1_sym {
            if l1_c[sv_ci].eval_nat_sign(&s_core).0 <= 0
                || !add_cone_constraint(&mut cone, l1_c[sv_ci], true)
            {
                return None;
            }
        }
    }
    for &(e, st) in &tr.req_ineqs {
        let sgn = e.eval_nat_sign(&s_core).0;
        if (st && sgn <= 0) || (!st && sgn < 0) || !add_cone_constraint(&mut cone, e, st) {
            return None;
        }
    }
    if seed_eq {
        let mut added_eq = false;
        for i in 0..k {
            if (zm >> i) & 1 != 0 {
                continue;
            }
            for j in (i + 1)..k {
                if (zm >> j) & 1 == 0
                    && s_core[i] == s_core[j]
                    && tr.end_state[core_vars[i]] == tr.end_state[core_vars[j]]
                    && cone.ineqs.len() + 2 <= MAX_REGIME_INEQS
                {
                    if let (Some(d), Some(nd)) = (
                        LinExpr::unit(i).sub(&LinExpr::unit(j), k),
                        LinExpr::unit(j).sub(&LinExpr::unit(i), k),
                    ) {
                        let _ = add_cone_constraint(&mut cone, d, false);
                        let _ = add_cone_constraint(&mut cone, nd, false);
                        cone.has_eq = true;
                        added_eq = true;
                    }
                }
            }
        }
        if !added_eq {
            return None;
        }
    }
    // Exact backward pullback closure under `tr.core`.
    for _ in 0..MAX_PULLBACK_ROUNDS {
        if work_budget_exhausted() {
            return None;
        }
        let mut changed = false;
        for i in 0..k {
            if (cone.zero_mask >> i) & 1 != 0
                && !matches!(cone.classify_sign(&tr.core[i]), Sign::Zero)
            {
                return None;
            }
            if (cone.pos_mask >> i) & 1 != 0
                && !matches!(cone.classify_sign(&tr.core[i]), Sign::Pos)
            {
                if tr.core[i].eval_nat_sign(&s_core).0 <= 0 {
                    return None;
                }
                let prev = (cone.pos_mask, cone.ineqs.len());
                if !add_cone_constraint(&mut cone, tr.core[i], true) {
                    return None;
                }
                changed |= (cone.pos_mask, cone.ineqs.len()) != prev;
            }
        }
        for (ineq, strict) in cone.ineqs.clone() {
            let pb = ineq
                .compose(&tr.core, k)?
                .mask_zeros(cone.zero_mask, k)
                .normalize(k);
            let sig = cone.classify_sign(&pb);
            if !if strict {
                matches!(sig, Sign::Pos)
            } else {
                matches!(sig, Sign::Zero | Sign::Pos | Sign::NonNeg)
            } {
                let sgn = pb.eval_nat_sign(&s_core).0;
                if (strict && sgn <= 0) || (!strict && sgn < 0) {
                    return None;
                }
                let prev = (cone.pos_mask, cone.ineqs.len());
                if !add_cone_constraint(&mut cone, pb, strict) {
                    return None;
                }
                changed |= (cone.pos_mask, cone.ineqs.len()) != prev;
            }
        }
        if !changed {
            break;
        }
    }
    if cone.is_feasible() == Feas::Unsat || !cone.matches_nat(&s_core) {
        return None;
    }
    let (lp, l1_opt) = step_cone_period(ops, width, core_vars, sink_vars, &cone, period)?;
    if sv_opt.is_some_and(|sv| !sv_positive_on_cone(&cone, core_vars, sv, start, l1_opt.as_ref())) {
        return None;
    }
    Some(SynthesizedRegime {
        cone,
        period,
        lp,
        l1_opt,
    })
}

struct RegimeHit {
    transient: usize,
    core_vars: SmallVec<[usize; MAX_CORE_VARS]>,
    reg: SynthesizedRegime,
    stride_mat: Option<(usize, NatMatrix)>,
}

fn find_regime_lock(
    eff: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv_opt: Option<usize>,
    max_trans: usize,
    require_nat_mat: bool,
) -> Option<RegimeHit> {
    let _guard = WorkBudgetReset::new(REGIME_WORK_BUDGET);
    let (core_vars, sink_vars, _) = split_core_and_sinks(eff, width);
    if core_vars.is_empty() || core_vars.len() > MAX_CORE_VARS {
        return None;
    }
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(DETECT_BIT_HEADROOM);
    let (mut traj, mut st) = (Vec::with_capacity(max_trans + 1), initial.to_vec());
    traj.push(st.clone());
    for _ in 0..max_trans {
        step_ops_nat(eff, &mut st);
        if sv_opt.is_some_and(|sv| st[sv].is_zero()) {
            return None;
        }
        if st.iter().any(|v| v.bit_len() > bit_cap) || traj.iter().any(|p| p == &st) {
            break;
        }
        traj.push(st.clone());
    }
    for (t, s_cur) in traj.iter().enumerate() {
        for period in [1usize, 2] {
            for seed_eq in [false, true] {
                if let Some(reg) = synthesize_cone_at_state(
                    eff, width, &core_vars, &sink_vars, s_cur, sv_opt, period, seed_eq,
                ) {
                    let stride_mat = if require_nat_mat {
                        let Some(sm) = try_build_nat_stride_matrix(
                            width, &core_vars, &sink_vars, &reg.cone, reg.period, &reg.lp,
                        ) else {
                            continue;
                        };
                        Some(sm)
                    } else {
                        None
                    };
                    return Some(RegimeHit {
                        transient: t,
                        core_vars,
                        reg,
                        stride_mat,
                    });
                }
                if work_budget_exhausted() {
                    return None;
                }
            }
        }
    }
    None
}

/// Discover an independently verifiable `PositiveRegimeCert` proving `state[stop_var] > 0` forever.
#[must_use]
pub fn try_prove_never_positive_regime(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PositiveRegimeCert> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let eff =
        resolve_ro_guards_for_state(&component_for_var(ops, width, stop_var)?, width, initial);
    if eff.is_empty() || !matches!(classify_l0_topology(&eff, width), L0Topology::GeneralL0) {
        return None;
    }
    let hit = find_regime_lock(
        &eff,
        width,
        initial,
        Some(stop_var),
        MAX_DETECT_TRANSIENT,
        false,
    )?;
    let cert = PositiveRegimeCert {
        stop_var,
        transient_steps: hit.transient as u64,
        core_vars: hit.core_vars.to_vec(),
        zero_mask: hit.reg.cone.zero_mask,
        pos_mask: hit.reg.cone.pos_mask,
        ineqs: cone_to_ineqs_vec(&hit.reg.cone),
        period: hit.reg.period as u8,
    };
    verify_positive_regime_cert(ops, width, initial, &cert).then_some(cert)
}

/// Completely independent micro-verifier for `PositiveRegimeCert`.
#[must_use]
pub fn verify_positive_regime_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &PositiveRegimeCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.transient_steps > MAX_VERIFY_TRANSIENT
        || !(cert.period == 1 || cert.period == 2)
    {
        return false;
    }
    let Some(comp) = component_for_var(ops, width, sv) else {
        return false;
    };
    let eff = resolve_ro_guards_for_state(&comp, width, initial);
    if eff.is_empty() {
        return false;
    }
    let mut state = initial.to_vec();
    if !step_lit_pos(&eff, &mut state, sv, cert.transient_steps as usize) {
        return false;
    }
    let _guard = WorkBudgetReset::new(REGIME_WORK_BUDGET);
    let (core_vars, sink_vars, _) = split_core_and_sinks(&eff, width);
    if cert.core_vars.as_slice() != core_vars.as_slice() {
        return false;
    }
    let Some(cone) = cone_from_spec(core_vars.len(), cert.zero_mask, cert.pos_mask, &cert.ineqs)
    else {
        return false;
    };
    if !cone.matches_nat(&core_vec(&core_vars, &state)) {
        return false;
    }
    let Some((_, l1_opt)) = step_cone_period(
        &eff,
        width,
        &core_vars,
        &sink_vars,
        &cone,
        cert.period as usize,
    ) else {
        return false;
    };
    sv_positive_on_cone(&cone, &core_vars, sv, &state, l1_opt.as_ref())
}

fn simplify_mod_eqs(cone: &Cone, expr: LinExpr) -> LinExpr {
    let k = cone.k;
    let mut e = expr.mask_zeros(cone.zero_mask, k);
    if e.c[..k].iter().all(|&v| v >= 0) {
        return e;
    }
    for i in 0..k {
        if (cone.zero_mask >> i) & 1 != 0 {
            continue;
        }
        for j in (i + 1)..k {
            if (cone.zero_mask >> j) & 1 == 0
                && cone.exprs_equal(&LinExpr::unit(i), &LinExpr::unit(j))
            {
                let sum = e.c[i].saturating_add(e.c[j]);
                if e.c[j] < 0 && sum >= 0 {
                    (e.c[i], e.c[j]) = (sum, 0);
                } else if e.c[i] < 0 && sum >= 0 {
                    (e.c[j], e.c[i]) = (sum, 0);
                }
            }
        }
    }
    if cone.exprs_equal(&expr, &e) {
        e
    } else {
        expr.mask_zeros(cone.zero_mask, k)
    }
}

fn try_build_nat_stride_matrix(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    cone: &Cone,
    period: usize,
    lp: &PassOut,
) -> Option<(usize, NatMatrix)> {
    let k = core_vars.len();
    let mc1: Vec<LinExpr> = lp.core.iter().map(|&e| simplify_mod_eqs(cone, e)).collect();
    let ms1: Vec<LinExpr> = lp
        .sinks
        .iter()
        .map(|&e| simplify_mod_eqs(cone, e))
        .collect();
    if let Some(mat) = build_full_nat_matrix(width, core_vars, sink_vars, &mc1, &ms1) {
        return Some((period, mat));
    }
    if period == 1 {
        let mut c2 = SmallVec::<[LinExpr; MAX_CORE_VARS]>::with_capacity(k);
        for i in 0..k {
            c2.push(simplify_mod_eqs(cone, lp.core[i].compose(&lp.core, k)?));
        }
        let mut s2 = Vec::with_capacity(sink_vars.len());
        for &se in &lp.sinks {
            s2.push(simplify_mod_eqs(
                cone,
                se.add(&se.compose(&lp.core, k)?, k)?,
            ));
        }
        if let Some(mat) = build_full_nat_matrix(width, core_vars, sink_vars, &c2, &s2) {
            return Some((2, mat));
        }
    }
    None
}

fn eval_stride_nat_matrix(
    ctx: &mut EvalStepper<'_>,
    mat: &NatMatrix,
    stride: usize,
    period: usize,
    sv_pos: bool,
) -> Result<Option<EvalResult>, EvalError> {
    if ctx.rem.is_zero() {
        return Ok(Some(ctx.finish(sv_pos)));
    }
    if stride == 1 {
        let mut tail = eval_nat_matrix(
            mat,
            &ctx.state,
            &ctx.rem,
            if sv_pos { None } else { ctx.sv },
            ctx.budget,
        )?;
        if sv_pos {
            tail.first_zero = StopResult::Never;
        }
        return Ok(Some(ctx.offset_tail(tail)));
    }
    let (mut stop_at, mut never_zero) = (None, sv_pos || ctx.sv.is_none());
    if let Some(sv) = ctx.sv.filter(|_| !sv_pos) {
        // When `period == 2`, `mat = M_even` is valid only on even states (`x in cone`), NOT on
        // the odd state `st1 = stepPass(x)`; refuse to run `SupportGraph(M_even)` on `st1`.
        if period != 1 {
            return Ok(None);
        }
        let mut sg = SupportGraph::new(SupportMatrix::from_nat_matrix(mat));
        let fz_e = sg.first_zero(&MaskKey::from_state(&ctx.state), sv);
        let mut st1 = ctx.state.clone();
        step_ops_nat(ctx.ops, &mut st1);
        if st1[sv].is_zero() {
            if let Some(hit) = ctx.step_one()? {
                return Ok(Some(hit));
            }
        }
        let fz_o = sg.first_zero(&MaskKey::from_state(&st1), sv);
        let two = Nat::from_u64(2);
        let ce = match fz_e {
            StopResult::Found(k) => Some(k.mul_ref(&two)),
            StopResult::Never => None,
            StopResult::UpTo(_) => return Ok(None),
        };
        let co = match fz_o {
            StopResult::Found(k) => Some(k.mul_ref(&two).add_u64(1)),
            StopResult::Never => None,
            StopResult::UpTo(_) => return Ok(None),
        };
        stop_at = match (ce, co) {
            (Some(a), Some(b)) => Some(a.min_ref(&b).clone()),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => {
                never_zero = true;
                None
            }
        };
    }
    let run = match &stop_at {
        Some(t) if t <= &ctx.rem => t.clone(),
        _ => ctx.rem.clone(),
    };
    let (q, r) = run.div_rem_u64(2);
    if !q.is_zero() {
        let jumped = eval_nat_matrix(mat, &ctx.state, &q, None, ctx.budget)?;
        ctx.state = jumped.values;
        let sd = q.mul_ref(&Nat::from_u64(2));
        (ctx.done, ctx.rem) = (ctx.done.add_ref(&sd), ctx.rem.sub_checked(&sd).unwrap());
    }
    if r == 1 {
        if let Some(hit) = ctx.step_one()? {
            return Ok(Some(hit));
        }
    }
    if ctx.sv.is_some_and(|sv| ctx.state[sv].is_zero()) {
        return Ok(Some(EvalResult {
            values: ctx.state.clone(),
            steps: ctx.done.clone(),
            first_zero: StopResult::Found(ctx.done.clone()),
            terminated: true,
        }));
    }
    Ok(Some(ctx.finish(never_zero)))
}

fn try_eval_single_component_regime(
    comp: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if !matches!(classify_l0_topology(comp, width), L0Topology::GeneralL0) {
        return eval_l0_component(comp, width, initial, steps, stop_variable, budget, true)
            .map(Some);
    }
    let eff = resolve_ro_guards_for_state(comp, width, initial);
    if eff.is_empty() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }
    let max_t = steps
        .to_usize()
        .unwrap_or(MAX_DETECT_TRANSIENT)
        .min(MAX_DETECT_TRANSIENT);
    let found = find_regime_lock(&eff, width, initial, stop_variable, max_t, true).or_else(|| {
        stop_variable.and_then(|_| find_regime_lock(&eff, width, initial, None, max_t, true))
    });
    let Some(hit) = found else {
        return Ok(None);
    };
    let Some((stride, mat)) = hit.stride_mat else {
        return Ok(None);
    };
    let mut ctx = EvalStepper::new(&eff, initial, steps, stop_variable, budget);
    if let Some(early) = ctx.step_n(hit.transient)? {
        return Ok(Some(early));
    }
    if ctx.rem.is_zero() {
        return Ok(Some(ctx.finish(false)));
    }
    if !hit
        .reg
        .cone
        .matches_nat(&core_vec(&hit.core_vars, &ctx.state))
    {
        return Ok(None);
    }
    let sv_pos = stop_variable.is_some_and(|sv| {
        sv_positive_on_cone(
            &hit.reg.cone,
            &hit.core_vars,
            sv,
            &ctx.state,
            hit.reg.l1_opt.as_ref(),
        )
    });
    eval_stride_nat_matrix(&mut ctx, &mat, stride, hit.reg.period, sv_pos)
}

/// Evaluate a flat `GeneralL0` program in `O(log t)` via Axiom 11 (`PositiveRegimeLock`).
pub fn try_eval_positive_regime(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || steps.is_zero() {
        return Ok(None);
    }
    if stop_variable.is_some_and(|sv| sv < width && initial[sv].is_zero()) {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: StopResult::Found(Nat::ZERO),
            terminated: true,
        }));
    }
    let comps = split_connected_components(ops, width);
    if comps.len() == 1 {
        return try_eval_single_component_regime(
            &comps[0],
            width,
            initial,
            steps,
            stop_variable,
            budget,
        );
    }
    let masks: Vec<Vec<bool>> = comps.iter().map(|c| comp_var_mask(c, width)).collect();
    let sv_idx = stop_variable.and_then(|sv| masks.iter().position(|m| m[sv]));
    let mut merged = initial.to_vec();
    let (target_steps, first_zero, terminated) = if let Some(idx) = sv_idx {
        let Some(r) = try_eval_single_component_regime(
            &comps[idx],
            width,
            initial,
            steps,
            stop_variable,
            budget,
        )?
        else {
            return Ok(None);
        };
        for (v, &u) in masks[idx].iter().enumerate() {
            if u {
                merged[v] = r.values[v].clone();
            }
        }
        (r.steps, r.first_zero, r.terminated)
    } else {
        (steps.clone(), StopResult::Never, false)
    };
    if !target_steps.is_zero() {
        for (idx, comp) in comps.iter().enumerate() {
            if Some(idx) == sv_idx {
                continue;
            }
            let Some(r) = try_eval_single_component_regime(
                comp,
                width,
                initial,
                &target_steps,
                None,
                budget,
            )?
            else {
                return Ok(None);
            };
            for (v, &u) in masks[idx].iter().enumerate() {
                if u {
                    merged[v] = r.values[v].clone();
                }
            }
        }
    }
    Ok(Some(EvalResult {
        values: merged,
        steps: target_steps,
        first_zero,
        terminated,
    }))
}
