//! Axiom 9 (`GeometricSaturation`): Exact zero-float symbolic detection, `O(log)` big-int
//! evaluation, and independently verifiable `StopResult::Never` proofs for doubling- and
//! Fibonacci-to-saturation L0 machines (`PID 1741759`, `2440309`, `2292457`, `2778237`,
//! `5556865`, `3343513`, `3936416`, etc.).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use serde::Serialize;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;
use crate::d0::{MaskKey, SupportGraph, SupportMatrix};
use crate::l0::cone_algebra::{
    build_full_nat_matrix, split_core_and_sinks, step_symbolic_ops, work_budget_exhausted, Cone,
    Feas, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    apply_ro_guard_mask, build_var_indices, candidate_saturated_cones, component_for_var,
    cone_from_spec, cone_to_ineqs_vec, core_vec, eval_linexpr_signed, find_eq_pairs,
    find_hist_periodic, find_ro_guards, resolve_ro_guards_for_state, state_enters_cone,
    state_sign_masks, step_cone_single_leaf, step_lit_pos, EvalStepper, WorkBudgetReset,
};
use crate::l0::resources::eval_nat_matrix;
use crate::literal::step_ops_nat;
use crate::types::{EvalError, EvalResult, StopResult};

const GEO_WORK_BUDGET: u32 = 16_000;
const MAX_GEO_CONES: usize = 48;
const MAX_GEO_UNROLL: usize = 3;
const MAX_GEO_RO_GUARDS: usize = 4;
const MAX_GEO_VERIFY_STEPS: u64 = 4096;

/// Independently verifiable saturated terminal cone specification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SaturatedTerminalCert {
    /// Self-invariant period-`p` (`1..=2`) monotone affine drift on `cone`.
    AffineDrift {
        core_vars: Vec<usize>,
        zero_mask: u8,
        pos_mask: u8,
        ineqs: Vec<(Vec<i64>, bool)>,
        period: u8,
    },
    /// Self-invariant nonnegative `NatMatrix` on `cone` with `SupportGraph::first_zero == Never`.
    LinearMatrix {
        core_vars: Vec<usize>,
        zero_mask: u8,
        pos_mask: u8,
        ineqs: Vec<(Vec<i64>, bool)>,
    },
}

/// Complete, independently checkable `ProofAxiom::GeometricSaturation` certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GeometricNeverCert {
    pub stop_var: usize,
    pub saturation_steps: u64,
    pub terminal: SaturatedTerminalCert,
}

#[derive(Clone, Debug)]
struct AffineDriftRule {
    cone: Cone,
    period: usize,
    core_delta: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    sink_u: Vec<LinExpr>,
    sink_du: Vec<LinExpr>,
}

fn step_cone_period_single(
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

fn build_affine_drift_rule(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    cone: &Cone,
    period: usize,
) -> Option<AffineDriftRule> {
    let k = core_vars.len();
    let (lp, l1_opt) = step_cone_period_single(ops, width, core_vars, sink_vars, cone, period)?;
    let mut core_delta: SmallVec<[LinExpr; MAX_CORE_VARS]> = SmallVec::new();
    for i in 0..k {
        let d = lp.core[i]
            .sub(&LinExpr::unit(i), k)?
            .mask_zeros(cone.zero_mask, k);
        if !matches!(
            cone.classify_sign(&d),
            Sign::Zero | Sign::Pos | Sign::NonNeg
        ) || !cone.exprs_equal(&d.compose(&lp.core, k)?, &d)
        {
            return None;
        }
        core_delta.push(d);
    }
    if let Some(l1) = &l1_opt {
        for j in 0..k {
            let odd_d = l1.core[j]
                .compose(&core_delta, k)?
                .mask_zeros(cone.zero_mask, k);
            if !matches!(
                cone.classify_sign(&odd_d),
                Sign::Zero | Sign::Pos | Sign::NonNeg
            ) {
                return None;
            }
        }
    }
    let (mut sink_u, mut sink_du) = (
        Vec::with_capacity(sink_vars.len()),
        Vec::with_capacity(sink_vars.len()),
    );
    for &s_expr in &lp.sinks {
        let u = s_expr.mask_zeros(cone.zero_mask, k);
        let du = u.compose(&core_delta, k)?.mask_zeros(cone.zero_mask, k);
        if !cone.exprs_equal(&du.compose(&lp.core, k)?, &du) {
            return None;
        }
        sink_u.push(u);
        sink_du.push(du);
    }
    Some(AffineDriftRule {
        cone: cone.clone(),
        period,
        core_delta,
        sink_u,
        sink_du,
    })
}

#[derive(Clone, Debug)]
enum SatTerminal {
    AffineDrift {
        settle: usize,
        rule: Box<AffineDriftRule>,
    },
    LinearMatrix {
        settle: usize,
        cone: Box<Cone>,
        matrix: NatMatrix,
    },
    Periodic {
        settle: usize,
        period: usize,
        latched_mask: u8,
    },
}

#[allow(clippy::too_many_arguments)]
fn try_certify_saturated_state(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    child_cone: &Cone,
    st: &[LinExpr],
    settle: usize,
    build_matrices: bool,
) -> Option<SatTerminal> {
    let k = core_vars.len();
    for cand in candidate_saturated_cones(child_cone, st, k) {
        if !state_enters_cone(child_cone, st, &cand) {
            continue;
        }
        if let Some(rule) = build_affine_drift_rule(ops, width, core_vars, sink_vars, &cand, 1) {
            return Some(SatTerminal::AffineDrift {
                settle,
                rule: Box::new(rule),
            });
        }
        if let Some((l1, _)) = step_cone_period_single(ops, width, core_vars, sink_vars, &cand, 1) {
            if l1.core.iter().chain(&l1.sinks).all(|e| {
                e.mask_zeros(cand.zero_mask, k).c[..k]
                    .iter()
                    .all(|&c| c >= 0)
            }) {
                let matrix = if build_matrices {
                    let mc: Vec<_> = l1
                        .core
                        .iter()
                        .map(|e| e.mask_zeros(cand.zero_mask, k))
                        .collect();
                    let ms: Vec<_> = l1
                        .sinks
                        .iter()
                        .map(|e| e.mask_zeros(cand.zero_mask, k))
                        .collect();
                    build_full_nat_matrix(width, core_vars, sink_vars, &mc, &ms)?
                } else {
                    NatMatrix::from_dense(0, 0, Vec::new())
                };
                return Some(SatTerminal::LinearMatrix {
                    settle,
                    cone: Box::new(cand),
                    matrix,
                });
            }
        }
        if let Some(rule) = build_affine_drift_rule(ops, width, core_vars, sink_vars, &cand, 2) {
            return Some(SatTerminal::AffineDrift {
                settle,
                rule: Box::new(rule),
            });
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn certify_exit_leaf_saturated(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    ci: &[Option<usize>],
    si: &[Option<usize>],
    never_src_mask: u8,
    gl: &PassOut,
    build_matrices: bool,
) -> Option<Vec<(Cone, SatTerminal)>> {
    let k = core_vars.len();
    if let Some(term) = try_certify_saturated_state(
        ops,
        width,
        core_vars,
        sink_vars,
        &gl.cone,
        &gl.core,
        1,
        build_matrices,
    ) {
        return Some(vec![(gl.cone.clone(), term)]);
    }
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut step2 = Vec::new();
    step_symbolic_ops(
        ops,
        0,
        0,
        ci,
        si,
        gl.cone.clone(),
        gl.core.clone(),
        vec![LinExpr::ZERO; sink_vars.len()],
        &mut step2,
        6,
    )?;
    if step2.is_empty() {
        return None;
    }
    let mut res = Vec::with_capacity(step2.len());
    for o2 in step2 {
        let (_, pm) = state_sign_masks(&o2.cone, &o2.core, k);
        let lat = never_src_mask & pm;
        if o2.cone.states_equal_masked(&o2.core, &gl.core, lat) {
            res.push((
                o2.cone,
                SatTerminal::Periodic {
                    settle: 1,
                    period: 1,
                    latched_mask: lat,
                },
            ));
        } else if o2.cone.states_equal_masked(&o2.core, &id_core, lat) {
            res.push((
                o2.cone,
                SatTerminal::Periodic {
                    settle: 0,
                    period: 2,
                    latched_mask: lat,
                },
            ));
        } else {
            let term = try_certify_saturated_state(
                ops,
                width,
                core_vars,
                sink_vars,
                &o2.cone,
                &o2.core,
                2,
                build_matrices,
            )?;
            res.push((o2.cone, term));
        }
    }
    Some(res)
}

#[derive(Clone, Debug)]
struct GeoTransientRule {
    trans_cone: Cone,
    exit_ineq: LinExpr,
    dec_expr: LinExpr,
    stride: usize,
    exits: Vec<(Cone, SatTerminal)>,
}

fn check_geo_transient_leaf(gl: &PassOut, k: usize) -> Option<(LinExpr, LinExpr, usize)> {
    for i in 0..k {
        if (gl.cone.zero_mask >> i) & 1 != 0
            && !matches!(gl.cone.classify_sign(&gl.core[i]), Sign::Zero)
        {
            return None;
        }
        if (gl.cone.pos_mask >> i) & 1 != 0
            && !matches!(gl.cone.classify_sign(&gl.core[i]), Sign::Pos)
        {
            return None;
        }
    }
    let mut failing: SmallVec<[(LinExpr, bool); 4]> = SmallVec::new();
    for &(ineq, strict) in &gl.cone.ineqs {
        let s = gl.cone.classify_sign(&ineq.compose(&gl.core, k)?);
        if (strict && !matches!(s, Sign::Pos))
            || (!strict && !matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg))
        {
            failing.push((ineq, strict));
        }
    }
    if failing.len() != 1 {
        return None;
    }
    let (exit_ineq, exit_strict) = failing[0];
    let g1 = exit_ineq.compose(&gl.core, k)?;
    let dec1 = exit_ineq.sub(&g1, k)?.mask_zeros(gl.cone.zero_mask, k);
    if !dec1.is_zero(k) && matches!(gl.cone.classify_sign(&dec1), Sign::Pos | Sign::NonNeg) {
        if let Some(gap) = dec1.compose(&gl.core, k)?.sub(&dec1.add(&dec1, k)?, k) {
            if matches!(
                gl.cone.classify_sign(&gap),
                Sign::Zero | Sign::Pos | Sign::NonNeg
            ) && gl.cone.with_eq_zero(dec1).is_none_or(|c0| {
                let s0 = c0.classify_sign(&g1);
                if exit_strict {
                    matches!(s0, Sign::Pos)
                } else {
                    matches!(s0, Sign::Zero | Sign::Pos | Sign::NonNeg)
                }
            }) {
                return Some((exit_ineq, dec1, 1));
            }
        }
    }
    let mut g_both = gl.cone.clone();
    if g_both.ineqs.len() < 10 {
        g_both
            .ineqs
            .push((g1.mask_zeros(g_both.zero_mask, k).normalize(k), exit_strict));
    }
    if g_both.is_feasible() == Feas::Unsat {
        return None;
    }
    let mut core2: SmallVec<[LinExpr; MAX_CORE_VARS]> = SmallVec::with_capacity(k);
    for i in 0..k {
        core2.push(gl.core[i].compose(&gl.core, k)?);
    }
    let dec2 = exit_ineq
        .sub(&exit_ineq.compose(&core2, k)?, k)?
        .mask_zeros(g_both.zero_mask, k);
    if dec2.is_zero(k) || !matches!(g_both.classify_sign(&dec2), Sign::Pos | Sign::NonNeg) {
        return None;
    }
    let gap2 = dec2.compose(&core2, k)?.sub(&dec2.add(&dec2, k)?, k)?;
    matches!(
        g_both.classify_sign(&gap2),
        Sign::Zero | Sign::Pos | Sign::NonNeg
    )
    .then_some((exit_ineq, dec2, 2))
}

#[derive(Clone, Debug)]
enum GeoLeafKind {
    Terminal(SatTerminal),
    Transient {
        transient: usize,
        plan: Box<GeoTransientRule>,
    },
}

#[derive(Clone, Debug)]
struct GeoPlan {
    core_vars: SmallVec<[usize; MAX_CORE_VARS]>,
    sink_vars: Vec<usize>,
    leaves: Vec<(Cone, GeoLeafKind)>,
}

fn compile_geometric_component(
    ops: &[CompactOp],
    width: usize,
    build_matrices: bool,
) -> Option<GeoPlan> {
    if ops.is_empty() || width == 0 {
        return None;
    }
    let _guard = WorkBudgetReset::new(GEO_WORK_BUDGET);
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(ops, width);
    let k = core_vars.len();
    if k == 0 || k > 6 {
        return None;
    }
    let (ci, si) = build_var_indices(width, &core_vars, &sink_vars);
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut active = vec![(Cone::all(k), vec![init_core])];
    let mut certified: Vec<(Cone, GeoLeafKind)> = Vec::new();
    let mut used_geo = false;

    for t in 1..=(MAX_GEO_UNROLL + 1) {
        let mut next_active = Vec::new();
        for (cone, hist) in active {
            let mut stepped = Vec::new();
            step_symbolic_ops(
                ops,
                0,
                0,
                &ci,
                &si,
                cone,
                hist.last().unwrap().clone(),
                vec![LinExpr::ZERO; sink_vars.len()],
                &mut stepped,
                MAX_GEO_CONES
                    .saturating_sub(certified.len() + next_active.len())
                    .max(1),
            )?;
            for out in stepped {
                if work_budget_exhausted() {
                    return None;
                }
                let (zm, pm) = state_sign_masks(&out.cone, &out.core, k);
                let latched_now = never_src_mask & pm;
                if let Some((prev, latched_mask)) =
                    find_hist_periodic(&out.cone, &out.core, &hist, k, latched_now)
                {
                    certified.push((
                        out.cone,
                        GeoLeafKind::Terminal(SatTerminal::Periodic {
                            settle: prev,
                            period: t - prev,
                            latched_mask,
                        }),
                    ));
                    continue;
                }
                if t <= MAX_GEO_UNROLL {
                    if let Some(term) = try_certify_saturated_state(
                        ops,
                        width,
                        &core_vars,
                        &sink_vars,
                        &out.cone,
                        &out.core,
                        t,
                        build_matrices,
                    ) {
                        if matches!(term, SatTerminal::AffineDrift { .. }) {
                            used_geo = true;
                        }
                        certified.push((out.cone, GeoLeafKind::Terminal(term)));
                        continue;
                    }
                    let eqs = find_eq_pairs(&out.cone, &out.core, zm, k);
                    let mut found_trans = None;
                    let tries: [(u8, &[(usize, usize)]); 3] =
                        [(pm, &eqs), (pm, &[]), (latched_now, &[])];
                    for (idx, &(pm_try, eq_try)) in tries.iter().enumerate() {
                        if idx == 0 && eq_try.is_empty() {
                            continue;
                        }
                        if idx == 2 && pm_try == pm {
                            continue;
                        }
                        let g_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k)
                            .map(|i| {
                                if (zm >> i) & 1 != 0 {
                                    LinExpr::ZERO
                                } else {
                                    LinExpr::unit(i)
                                }
                            })
                            .collect();
                        let mut gen = Vec::new();
                        if step_symbolic_ops(
                            ops,
                            0,
                            0,
                            &ci,
                            &si,
                            Cone::from_masks_and_eqs(k, zm, pm_try, eq_try),
                            g_core,
                            vec![LinExpr::ZERO; sink_vars.len()],
                            &mut gen,
                            6,
                        )
                        .is_none()
                            || gen.len() < 2
                        {
                            continue;
                        }
                        let (mut exits, mut geo_leaf, mut ok) = (Vec::new(), None, true);
                        for gl in &gen {
                            if let Some(ex) = certify_exit_leaf_saturated(
                                ops,
                                width,
                                &core_vars,
                                &sink_vars,
                                &ci,
                                &si,
                                never_src_mask,
                                gl,
                                build_matrices,
                            ) {
                                exits.extend(ex);
                            } else if geo_leaf.is_none() {
                                if let Some((ei, de, st)) = check_geo_transient_leaf(gl, k) {
                                    geo_leaf = Some((gl, ei, de, st));
                                } else {
                                    ok = false;
                                    break;
                                }
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            if let Some((gl, exit_ineq, dec_expr, stride)) = geo_leaf {
                                used_geo = true;
                                found_trans = Some(GeoLeafKind::Transient {
                                    transient: t,
                                    plan: Box::new(GeoTransientRule {
                                        trans_cone: gl.cone.clone(),
                                        exit_ineq,
                                        dec_expr,
                                        stride,
                                        exits,
                                    }),
                                });
                                break;
                            }
                        }
                    }
                    if let Some(kind) = found_trans {
                        certified.push((out.cone, kind));
                        continue;
                    }
                }
                if t > MAX_GEO_UNROLL {
                    return None;
                }
                let mut h2 = hist.clone();
                h2.push(out.core);
                next_active.push((out.cone, h2));
                if certified.len() + next_active.len() > MAX_GEO_CONES || work_budget_exhausted() {
                    return None;
                }
            }
        }
        active = next_active;
        if active.is_empty() {
            return used_geo.then_some(GeoPlan {
                core_vars,
                sink_vars,
                leaves: certified,
            });
        }
    }
    None
}

/// Static exact check: is a single connected component covered by Axiom 9 (`GeometricSaturation`)
/// across all read-only guard configurations?
#[must_use]
pub fn is_geometric_component_closed(ops: &[CompactOp], width: usize) -> bool {
    let pruned = prune_dead_at_cut(ops, width);
    if pruned.is_empty() {
        return false;
    }
    let ro = find_ro_guards(&pruned, width);
    if ro.len() > MAX_GEO_RO_GUARDS {
        return false;
    }
    if ro.is_empty() {
        return compile_geometric_component(&pruned, width, false).is_some();
    }
    let mut any_geo = false;
    for mask in 0..=(1u32 << ro.len()) - 1 {
        let sub = prune_dead_at_cut(&apply_ro_guard_mask(&pruned, &ro, mask), width);
        if sub.is_empty() || !matches!(classify_l0_topology(&sub, width), L0Topology::GeneralL0) {
            continue;
        }
        if compile_geometric_component(&sub, width, false).is_some() {
            any_geo = true;
        } else {
            return false;
        }
    }
    any_geo
}

fn eval_sat_terminal(
    core_vars: &[usize],
    sink_vars: &[usize],
    term: &SatTerminal,
    ctx: &mut EvalStepper<'_>,
) -> Result<Option<EvalResult>, EvalError> {
    let settle = match term {
        SatTerminal::AffineDrift { settle, .. }
        | SatTerminal::LinearMatrix { settle, .. }
        | SatTerminal::Periodic { settle, .. } => *settle,
    };
    if let Some(hit) = ctx.step_n(settle)? {
        return Ok(Some(hit));
    }
    if ctx.rem.is_zero() {
        return Ok(Some(ctx.finish(false)));
    }

    match term {
        SatTerminal::AffineDrift { rule, .. } => {
            if !rule.cone.matches_nat(&core_vec(core_vars, &ctx.state)) {
                return Ok(None);
            }
            if let Some(hit) = ctx.step_n(rule.period)? {
                return Ok(Some(hit));
            }
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(false)));
            }
            let (q, r) = ctx.rem.div_rem_u64(rule.period as u64);
            if !q.is_zero() {
                let cx_now = core_vec(core_vars, &ctx.state);
                let q_s = SignedInt::from_nat(&q);
                let tri_s = if !sink_vars.is_empty() && q > Nat::ONE {
                    SignedInt::from_nat(&q.mul_ref(&q.sub_u64_checked(1).unwrap()).div_rem_u64(2).0)
                } else {
                    SignedInt::ZERO
                };
                for (i, &gv) in core_vars.iter().enumerate() {
                    let Some(dn) = eval_linexpr_signed(&rule.core_delta[i], &cx_now).to_nat()
                    else {
                        return Ok(None);
                    };
                    if !dn.is_zero() {
                        ctx.state[gv] = ctx.state[gv].add_ref(&q.mul_ref(&dn));
                        ctx.budget.check_value_bits(ctx.state[gv].bit_len())?;
                    }
                }
                for (si, &sv) in sink_vars.iter().enumerate() {
                    let u = eval_linexpr_signed(&rule.sink_u[si], &cx_now);
                    let du = eval_linexpr_signed(&rule.sink_du[si], &cx_now);
                    let add = q_s.mul_ref(&u).add_ref(&tri_s.mul_ref(&du));
                    let Some(ns) = SignedInt::from_nat(&ctx.state[sv]).add_ref(&add).to_nat()
                    else {
                        return Ok(None);
                    };
                    ctx.budget.check_value_bits(ns.bit_len())?;
                    ctx.state[sv] = ns;
                }
                ctx.done = ctx
                    .done
                    .add_ref(&q.mul_ref(&Nat::from_u64(rule.period as u64)));
                ctx.rem = Nat::from_u64(r);
            }
            if let Some(hit) = ctx.step_n(r as usize)? {
                return Ok(Some(hit));
            }
            Ok(Some(ctx.finish(true)))
        }
        SatTerminal::LinearMatrix { cone, matrix, .. } => {
            if !cone.matches_nat(&core_vec(core_vars, &ctx.state)) {
                return Ok(None);
            }
            let tail = eval_nat_matrix(matrix, &ctx.state, &ctx.rem, ctx.sv, ctx.budget)?;
            Ok(Some(ctx.offset_tail(tail)))
        }
        SatTerminal::Periodic {
            period,
            latched_mask,
            ..
        } => ctx.eval_periodic_tail(core_vars, sink_vars, *period, *latched_mask),
    }
}

/// Evaluate a single connected component using Axiom 9 (`GeometricSaturation`) in `O(log)` time.
pub fn try_eval_geometric(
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
    let eff = resolve_ro_guards_for_state(ops, width, initial);
    if eff.is_empty() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }
    let Some(plan) = compile_geometric_component(&eff, width, true) else {
        return Ok(None);
    };
    let cx0 = core_vec(&plan.core_vars, initial);
    let Some((_, kind)) = plan.leaves.iter().find(|(c, _)| c.matches_nat(&cx0)) else {
        return Ok(None);
    };
    let mut ctx = EvalStepper::new(&eff, initial, steps, stop_variable, budget);
    match kind {
        GeoLeafKind::Terminal(term) => {
            eval_sat_terminal(&plan.core_vars, &plan.sink_vars, term, &mut ctx)
        }
        GeoLeafKind::Transient {
            transient,
            plan: tr,
        } => {
            if let Some(hit) = ctx.step_n(*transient)? {
                return Ok(Some(hit));
            }
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(false)));
            }
            let cx = core_vec(&plan.core_vars, &ctx.state);
            if tr.trans_cone.matches_nat(&cx) {
                if tr
                    .dec_expr
                    .eval_nat_nonneg(&cx)
                    .unwrap_or(Nat::ZERO)
                    .is_zero()
                {
                    let snap = ctx.state.clone();
                    if let Some(hit) = ctx.step_one()? {
                        return Ok(Some(hit));
                    }
                    return Ok((ctx.state == snap).then(|| {
                        ctx.done = ctx.done.add_ref(&ctx.rem);
                        ctx.finish(true)
                    }));
                }
                let gap0 = tr.exit_ineq.eval_nat_nonneg(&cx).unwrap_or(Nat::ZERO);
                let max_steps = (tr.stride as u64) * (gap0.bit_len() + 6);
                let mut taken = 0u64;
                while !ctx.rem.is_zero()
                    && tr
                        .trans_cone
                        .matches_nat(&core_vec(&plan.core_vars, &ctx.state))
                {
                    if taken >= max_steps {
                        return Ok(None);
                    }
                    if let Some(hit) = ctx.step_one()? {
                        return Ok(Some(hit));
                    }
                    taken += 1;
                }
                if ctx.rem.is_zero() {
                    return Ok(Some(ctx.finish(false)));
                }
            }
            let cx_exit = core_vec(&plan.core_vars, &ctx.state);
            let Some((_, term)) = tr.exits.iter().find(|(c, _)| c.matches_nat(&cx_exit)) else {
                return Ok(None);
            };
            eval_sat_terminal(&plan.core_vars, &plan.sink_vars, term, &mut ctx)
        }
    }
}

mod certificate;
pub use certificate::{try_prove_never_geometric, verify_geometric_never_cert};
