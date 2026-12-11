//! Axiom 8 (`EuclideanDivisibility`): Exact zero-float symbolic detection, `O(1)` big-int
//! `div_rem` evaluation, and independently verifiable `StopResult::Never` proofs for
//! linear-modulus Euclidean descent & parametric-period sawtooth L0 machines.
//!
//! Soundness relies on the **Exact Convexity Lemma**: if `D` is a single symbolic pass leaf
//! on polyhedral cone `C` with constant affine step `delta(D(x)) == delta(x)` on `C` and
//! `x_0, x_{q-1} in C`, then every intermediate state `x_k = x_0 + k * delta(x_0)` (`0 <= k < q`)
//! lies in `C`, proving `T^q(x_0) = x_0 + q * delta(x_0)` and linearity of every coordinate.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use serde::Serialize;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;
use crate::l0::cone_algebra::{
    build_full_nat_matrix, split_core_and_sinks, step_symbolic_ops, work_budget_exhausted, Cone,
    LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    add_linear_accs, apply_ro_guard_mask, build_var_indices, component_for_var, cone_from_spec,
    cone_to_ineqs_vec, core_matches_masked, core_vec, eval_linexpr_signed, find_hist_periodic,
    find_ro_guards, latched_pos_mask, resolve_ro_guards_for_state, state_enters_cone,
    state_sign_masks, step_cone_single_leaf, step_lit_pos, EvalStepper, WorkBudgetReset,
};
use crate::l0::resources::eval_nat_matrix;
use crate::literal::step_ops_nat;
use crate::types::{EvalError, EvalResult, StopResult};

const EUC_WORK_BUDGET: u32 = 14_000;
const MAX_EUC_CONES: usize = 48;
const MAX_EUC_UNROLL: usize = 3;
const MAX_EUC_RO_GUARDS: usize = 4;

/// Independently verifiable linear-modulus descent cone specification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EuclideanConeSpec {
    pub core_vars: Vec<usize>,
    pub zero_mask: u8,
    pub pos_mask: u8,
    pub ineqs: Vec<(Vec<i64>, bool)>,
}

/// Terminal phase reached after exiting the Euclidean descent cone.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum EuclideanTerminalKind {
    /// Fixed point (`period = 1`) or short periodic cycle (`period in 2..=3`) after `post_steps`.
    Periodic { post_steps: u8, period: u8 },
    /// Parametric-period sawtooth cycle returning to the descent-entry core state.
    SawtoothCycle {
        post_steps_1: u8,
        post_steps_2: Option<u8>,
    },
}

/// Complete, independently checkable `ProofAxiom::EuclideanDivisibility` certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EuclideanNeverCert {
    pub stop_var: usize,
    pub transient_steps: u8,
    pub descent: EuclideanConeSpec,
    pub terminal: EuclideanTerminalKind,
    pub descent_steps: String,
}

#[derive(Clone, Debug)]
struct DescentRule {
    cone: Cone,
    core_delta: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    sink_u: Vec<LinExpr>,
    sink_du: Vec<LinExpr>,
}

impl DescentRule {
    fn from_pass_out(gl: &PassOut, k: usize) -> Option<Self> {
        let mut core_delta: SmallVec<[LinExpr; MAX_CORE_VARS]> = SmallVec::new();
        let mut any_nonzero = false;
        for i in 0..k {
            let d = gl.core[i]
                .sub(&LinExpr::unit(i), k)?
                .mask_zeros(gl.cone.zero_mask, k);
            if (gl.cone.zero_mask >> i) & 1 != 0 && !d.is_zero(k) {
                return None;
            }
            if !gl.cone.exprs_equal(&d.compose(&gl.core, k)?, &d) {
                return None;
            }
            any_nonzero |= !d.is_zero(k);
            core_delta.push(d);
        }
        if !any_nonzero {
            return None;
        }
        let dec_ineq = gl.cone.ineqs.iter().any(|&(ineq, _)| {
            ineq.compose(&core_delta, k).is_some_and(|e| {
                let em = e.mask_zeros(gl.cone.zero_mask, k);
                !em.is_zero(k) && matches!(gl.cone.classify_sign(&em), Sign::Neg | Sign::NonPos)
            })
        });
        let dec_pos = (0..k).any(|i| {
            (gl.cone.pos_mask >> i) & 1 != 0
                && !core_delta[i].is_zero(k)
                && matches!(
                    gl.cone.classify_sign(&core_delta[i]),
                    Sign::Neg | Sign::NonPos
                )
        });
        if !dec_ineq && !dec_pos {
            return None;
        }
        let (mut sink_u, mut sink_du) = (
            Vec::with_capacity(gl.sinks.len()),
            Vec::with_capacity(gl.sinks.len()),
        );
        for &s_expr in &gl.sinks {
            let u = s_expr.mask_zeros(gl.cone.zero_mask, k);
            let du = u.compose(&core_delta, k)?.mask_zeros(gl.cone.zero_mask, k);
            if !gl.cone.exprs_equal(&du.compose(&gl.core, k)?, &du) {
                return None;
            }
            sink_u.push(u);
            sink_du.push(du);
        }
        Some(Self {
            cone: gl.cone.clone(),
            core_delta,
            sink_u,
            sink_du,
        })
    }

    fn exact_exit_steps(&self, core_x: &[Nat]) -> Option<Nat> {
        if !self.cone.matches_nat(core_x) {
            return None;
        }
        let k = self.cone.k;
        let deltas: SmallVec<[SignedInt; MAX_CORE_VARS]> = self
            .core_delta
            .iter()
            .map(|e| eval_linexpr_signed(e, core_x))
            .collect();
        let mut best_q: Option<Nat> = None;
        let mut consider = |val0: &Nat, step: &SignedInt, strict: bool| {
            if !step.is_negative() {
                return;
            }
            let h = step.neg_ref().to_nat().unwrap();
            let num = if strict {
                val0.sub_u64_checked(1).unwrap_or(Nat::ZERO)
            } else {
                val0.clone()
            };
            let q = num.div_rem(&h).0.add_u64(1);
            best_q = Some(
                best_q
                    .take()
                    .map_or_else(|| q.clone(), |p| p.min_ref(&q).clone()),
            );
        };
        for (i, d) in deltas.iter().enumerate().take(k) {
            consider(&core_x[i], d, (self.cone.pos_mask >> i) & 1 != 0);
        }
        for &(ineq, strict) in &self.cone.ineqs {
            let val0 = ineq.eval_nat_nonneg(core_x)?;
            let mut step = SignedInt::ZERO;
            for (i, d) in deltas.iter().enumerate().take(k) {
                if ineq.c[i] != 0 && !d.is_zero() {
                    step = step.add_ref(&SignedInt::from_i64(ineq.c[i]).mul_ref(d));
                }
            }
            consider(&val0, &step, strict);
        }
        best_q
    }

    fn apply_steps(
        &self,
        core_vars: &[usize],
        sink_vars: &[usize],
        state: &mut [Nat],
        q: &Nat,
        budget: &BitBudget,
    ) -> Result<bool, EvalError> {
        if q.is_zero() {
            return Ok(true);
        }
        let k = core_vars.len();
        let core_x = core_vec(core_vars, state);
        if !self.cone.matches_nat(&core_x) {
            return Ok(false);
        }
        let deltas: SmallVec<[SignedInt; MAX_CORE_VARS]> = self
            .core_delta
            .iter()
            .map(|e| eval_linexpr_signed(e, &core_x))
            .collect();
        let q_m1 = q.sub_u64_checked(1).unwrap();
        let (q_m1_s, q_s) = (SignedInt::from_nat(&q_m1), SignedInt::from_nat(q));

        // Exact Convexity Lemma check: `x_{q-1} in self.cone`.
        let mut x_prev: SmallVec<[Nat; MAX_CORE_VARS]> = SmallVec::with_capacity(k);
        let mut x_end: SmallVec<[Nat; MAX_CORE_VARS]> = SmallVec::with_capacity(k);
        for i in 0..k {
            let Some(vp) = SignedInt::from_nat(&core_x[i])
                .add_ref(&q_m1_s.mul_ref(&deltas[i]))
                .to_nat()
            else {
                return Ok(false);
            };
            let Some(ve) = SignedInt::from_nat(&core_x[i])
                .add_ref(&q_s.mul_ref(&deltas[i]))
                .to_nat()
            else {
                return Ok(false);
            };
            budget.check_value_bits(ve.bit_len())?;
            x_prev.push(vp);
            x_end.push(ve);
        }
        if !self.cone.matches_nat(&x_prev) {
            return Ok(false);
        }
        let tri_s = if !sink_vars.is_empty() && !q_m1.is_zero() {
            SignedInt::from_nat(&q.mul_ref(&q_m1).div_rem_u64(2).0)
        } else {
            SignedInt::ZERO
        };
        let mut sink_end = Vec::with_capacity(sink_vars.len());
        for (si, &sv) in sink_vars.iter().enumerate() {
            let u = eval_linexpr_signed(&self.sink_u[si], &core_x);
            let du = eval_linexpr_signed(&self.sink_du[si], &core_x);
            let add = q_s.mul_ref(&u).add_ref(&tri_s.mul_ref(&du));
            let Some(sn) = SignedInt::from_nat(&state[sv]).add_ref(&add).to_nat() else {
                return Ok(false);
            };
            budget.check_value_bits(sn.bit_len())?;
            sink_end.push(sn);
        }
        for (i, &gv) in core_vars.iter().enumerate() {
            state[gv] = x_end[i].clone();
        }
        for (si, &sv) in sink_vars.iter().enumerate() {
            state[sv] = sink_end[si].clone();
        }
        Ok(true)
    }
}

#[derive(Clone, Debug)]
enum EucLeafKind {
    Periodic {
        transient: usize,
        period: usize,
        latched_mask: u8,
    },
    LinearMatrix {
        transient: usize,
        matrix: NatMatrix,
    },
    Descent {
        transient: usize,
        rule: Box<DescentRule>,
        sawtooth: bool,
    },
}

#[derive(Clone, Debug)]
struct EuclideanPlan {
    core_vars: SmallVec<[usize; MAX_CORE_VARS]>,
    sink_vars: Vec<usize>,
    never_src_mask: u8,
    leaves: Vec<(Cone, EucLeafKind)>,
}

fn is_leaf_terminal_periodic(
    ops: &[CompactOp],
    ci: &[Option<usize>],
    si: &[Option<usize>],
    k: usize,
    sink_len: usize,
    never_src_mask: u8,
    gl: &PassOut,
) -> bool {
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut cur = vec![(gl.cone.clone(), vec![id_core, gl.core.clone()])];
    for step in 1..=4 {
        let mut next = Vec::new();
        for (cone, hist) in cur {
            let st = hist.last().unwrap();
            let (_, pm) = state_sign_masks(&cone, st, k);
            if find_hist_periodic(&cone, st, &hist[..hist.len() - 1], k, never_src_mask & pm)
                .is_some()
            {
                continue;
            }
            if step == 4 {
                return false;
            }
            let mut stepped = Vec::new();
            if step_symbolic_ops(
                ops,
                0,
                0,
                ci,
                si,
                cone,
                st.clone(),
                vec![LinExpr::ZERO; sink_len],
                &mut stepped,
                8,
            )
            .is_none()
            {
                return false;
            }
            for o in stepped {
                let mut h2 = hist.clone();
                h2.push(o.core);
                next.push((o.cone, h2));
            }
            if next.len() > 12 {
                return false;
            }
        }
        cur = next;
        if cur.is_empty() {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn is_leaf_sawtooth_reset(
    ops: &[CompactOp],
    ci: &[Option<usize>],
    si: &[Option<usize>],
    k: usize,
    sink_len: usize,
    never_src_mask: u8,
    d_leaf: &PassOut,
    gl: &PassOut,
) -> bool {
    let check_reset = |cone: &Cone, r_core: &[LinExpr]| -> bool {
        let zm = d_leaf.cone.zero_mask;
        (0..k).all(|i| {
            let rm = r_core[i].mask_zeros(zm, k);
            let Some(rd) = rm.compose(&d_leaf.core, k) else {
                return false;
            };
            let Some(rr) = rm.compose(r_core, k) else {
                return false;
            };
            d_leaf.cone.exprs_equal(&rd, &rm)
                && (cone.exprs_equal(&rr, &rm) || d_leaf.cone.exprs_equal(&rr, &rm))
                && ((zm >> i) & 1 == 0 || matches!(cone.classify_sign(&r_core[i]), Sign::Zero))
        })
    };
    if check_reset(&gl.cone, &gl.core) {
        return true;
    }
    let mut step2 = Vec::new();
    if step_symbolic_ops(
        ops,
        0,
        0,
        ci,
        si,
        gl.cone.clone(),
        gl.core.clone(),
        vec![LinExpr::ZERO; sink_len],
        &mut step2,
        6,
    )
    .is_none()
    {
        return false;
    }
    !step2.is_empty()
        && step2.iter().all(|o| {
            check_reset(&o.cone, &o.core)
                || is_leaf_terminal_periodic(ops, ci, si, k, sink_len, never_src_mask, o)
        })
}

fn compile_euclidean_component(
    ops: &[CompactOp],
    width: usize,
    build_matrices: bool,
) -> Option<EuclideanPlan> {
    if ops.is_empty() || width == 0 {
        return None;
    }
    let _guard = WorkBudgetReset::new(EUC_WORK_BUDGET);
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(ops, width);
    let k = core_vars.len();
    if k == 0 || k > 6 {
        return None;
    }
    let (ci, si) = build_var_indices(width, &core_vars, &sink_vars);
    let init_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut active = vec![(Cone::all(k), vec![init_core])];
    let mut certified: Vec<(Cone, EucLeafKind)> = Vec::new();
    let mut used_descent = false;

    for t in 1..=(MAX_EUC_UNROLL + 1) {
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
                MAX_EUC_CONES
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
                        EucLeafKind::Periodic {
                            transient: prev,
                            period: t - prev,
                            latched_mask,
                        },
                    ));
                    continue;
                }
                if t <= MAX_EUC_UNROLL {
                    let mut cert_kind = None;
                    for pm_try in [pm, latched_now] {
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
                            Cone::from_masks(k, zm, pm_try),
                            g_core,
                            vec![LinExpr::ZERO; sink_vars.len()],
                            &mut gen,
                            8,
                        )
                        .is_none()
                        {
                            continue;
                        }
                        if let Some(gl) = gen.iter().find(|gl| {
                            state_enters_cone(&gl.cone, &gl.core, &gl.cone)
                                && state_enters_cone(&out.cone, &out.core, &gl.cone)
                                && gl.core.iter().chain(&gl.sinks).all(|e| {
                                    e.mask_zeros(gl.cone.zero_mask, k).c[..k]
                                        .iter()
                                        .all(|&c| c >= 0)
                                })
                        }) {
                            let matrix = if build_matrices {
                                let mc: Vec<_> = gl
                                    .core
                                    .iter()
                                    .map(|e| e.mask_zeros(gl.cone.zero_mask, k))
                                    .collect();
                                let ms: Vec<_> = gl
                                    .sinks
                                    .iter()
                                    .map(|e| e.mask_zeros(gl.cone.zero_mask, k))
                                    .collect();
                                build_full_nat_matrix(width, &core_vars, &sink_vars, &mc, &ms)?
                            } else {
                                NatMatrix::from_dense(0, 0, Vec::new())
                            };
                            cert_kind = Some(EucLeafKind::LinearMatrix {
                                transient: t,
                                matrix,
                            });
                            break;
                        }
                        let desc_cands: Vec<(usize, DescentRule)> = gen
                            .iter()
                            .enumerate()
                            .filter_map(|(i, gl)| DescentRule::from_pass_out(gl, k).map(|r| (i, r)))
                            .collect();
                        if desc_cands.len() == 1 {
                            let (di, rule) = desc_cands.into_iter().next().unwrap();
                            let d_leaf = &gen[di];
                            let mut any_saw = false;
                            let all_ok = gen.iter().enumerate().all(|(i, gl)| {
                                i == di
                                    || is_leaf_terminal_periodic(
                                        ops,
                                        &ci,
                                        &si,
                                        k,
                                        sink_vars.len(),
                                        never_src_mask,
                                        gl,
                                    )
                                    || (is_leaf_sawtooth_reset(
                                        ops,
                                        &ci,
                                        &si,
                                        k,
                                        sink_vars.len(),
                                        never_src_mask,
                                        d_leaf,
                                        gl,
                                    ) && {
                                        any_saw = true;
                                        true
                                    })
                            });
                            if all_ok {
                                used_descent = true;
                                cert_kind = Some(EucLeafKind::Descent {
                                    transient: t,
                                    rule: Box::new(rule),
                                    sawtooth: any_saw,
                                });
                                break;
                            }
                        }
                        if pm_try == latched_now {
                            break;
                        }
                    }
                    if let Some(kind) = cert_kind {
                        certified.push((out.cone, kind));
                        continue;
                    }
                }
                if t > MAX_EUC_UNROLL {
                    return None;
                }
                let mut h2 = hist.clone();
                h2.push(out.core);
                next_active.push((out.cone, h2));
                if certified.len() + next_active.len() > MAX_EUC_CONES || work_budget_exhausted() {
                    return None;
                }
            }
        }
        active = next_active;
        if active.is_empty() {
            return used_descent.then_some(EuclideanPlan {
                core_vars,
                sink_vars,
                never_src_mask,
                leaves: certified,
            });
        }
    }
    None
}

/// Static exact check: is a single connected component covered by Axiom 8 (`EuclideanDivisibility`)
/// across all read-only guard configurations?
#[must_use]
pub fn is_euclidean_component_closed(ops: &[CompactOp], width: usize) -> bool {
    let pruned = prune_dead_at_cut(ops, width);
    if pruned.is_empty() {
        return false;
    }
    let ro = find_ro_guards(&pruned, width);
    if ro.len() > MAX_EUC_RO_GUARDS {
        return false;
    }
    if ro.is_empty() {
        return compile_euclidean_component(&pruned, width, false).is_some();
    }
    let mut any_euc = false;
    for mask in 0..=(1u32 << ro.len()) - 1 {
        let sub = prune_dead_at_cut(&apply_ro_guard_mask(&pruned, &ro, mask), width);
        if sub.is_empty() || !matches!(classify_l0_topology(&sub, width), L0Topology::GeneralL0) {
            continue;
        }
        if compile_euclidean_component(&sub, width, false).is_some() {
            any_euc = true;
        } else {
            return false;
        }
    }
    any_euc
}

fn run_descent_jump(
    plan: &EuclideanPlan,
    rule: &DescentRule,
    ctx: &mut EvalStepper<'_>,
) -> Result<Option<EvalResult>, EvalError> {
    let cx = core_vec(&plan.core_vars, &ctx.state);
    if !rule.cone.matches_nat(&cx) {
        return Ok(None);
    }
    let q_exit_opt = rule.exact_exit_steps(&cx);
    let q = q_exit_opt
        .as_ref()
        .map_or_else(|| ctx.rem.clone(), |qe| qe.min_ref(&ctx.rem).clone());
    if q.is_zero() {
        return Ok(None);
    }
    if let Some(sv) = ctx.sv {
        if let Some(ci) = plan.core_vars.iter().position(|&v| v == sv) {
            let d_sv = eval_linexpr_signed(&rule.core_delta[ci], &cx);
            if d_sv.is_negative() {
                let (k_hit, rem_hit) = cx[ci].div_rem(&d_sv.neg_ref().to_nat().unwrap());
                if rem_hit.is_zero() && !k_hit.is_zero() && k_hit <= q {
                    if !rule.apply_steps(
                        &plan.core_vars,
                        &plan.sink_vars,
                        &mut ctx.state,
                        &k_hit,
                        ctx.budget,
                    )? {
                        return Ok(None);
                    }
                    ctx.done = ctx.done.add_ref(&k_hit);
                    return Ok(Some(EvalResult {
                        values: ctx.state.clone(),
                        steps: ctx.done.clone(),
                        first_zero: StopResult::Found(ctx.done.clone()),
                        terminated: true,
                    }));
                }
            }
        }
    }
    if !rule.apply_steps(
        &plan.core_vars,
        &plan.sink_vars,
        &mut ctx.state,
        &q,
        ctx.budget,
    )? {
        return Ok(None);
    }
    ctx.done = ctx.done.add_ref(&q);
    ctx.rem = ctx.rem.sub_checked(&q).unwrap();
    Ok((q_exit_opt.is_none() && ctx.rem.is_zero()).then(|| ctx.finish(true)))
}

/// Evaluate a single connected component using Axiom 8 (`EuclideanDivisibility`) in `O(1)` big-int
/// `div_rem` arithmetic.
pub fn try_eval_euclidean(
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
    let Some(plan) = compile_euclidean_component(&eff, width, true) else {
        return Ok(None);
    };
    let cx0 = core_vec(&plan.core_vars, initial);
    let Some((_, kind)) = plan.leaves.iter().find(|(c, _)| c.matches_nat(&cx0)) else {
        return Ok(None);
    };
    let mut ctx = EvalStepper::new(&eff, initial, steps, stop_variable, budget);
    let trans = match kind {
        EucLeafKind::Periodic { transient, .. }
        | EucLeafKind::LinearMatrix { transient, .. }
        | EucLeafKind::Descent { transient, .. } => *transient,
    };
    if let Some(hit) = ctx.step_n(trans)? {
        return Ok(Some(hit));
    }
    if ctx.rem.is_zero() {
        return Ok(Some(ctx.finish(false)));
    }

    match kind {
        EucLeafKind::LinearMatrix { matrix, .. } => {
            let tail = eval_nat_matrix(matrix, &ctx.state, &ctx.rem, stop_variable, budget)?;
            Ok(Some(ctx.offset_tail(tail)))
        }
        EucLeafKind::Periodic {
            period,
            latched_mask,
            ..
        } => ctx.eval_periodic_tail(&plan.core_vars, &plan.sink_vars, *period, *latched_mask),
        EucLeafKind::Descent { rule, sawtooth, .. } => {
            if let Some(res) = run_descent_jump(&plan, rule, &mut ctx)? {
                return Ok(Some(res));
            }
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(false)));
            }
            let mut history = vec![ctx.state.clone()];
            let mut saw_anchor = None;
            for _ in 0..5 {
                if ctx.rem.is_zero() {
                    return Ok(Some(ctx.finish(false)));
                }
                if let Some(hit) = ctx.step_one()? {
                    return Ok(Some(hit));
                }
                let lat = latched_pos_mask(&plan.core_vars, plan.never_src_mask, &ctx.state);
                if let Some(pi) = (0..history.len())
                    .rev()
                    .find(|&i| core_matches_masked(&plan.core_vars, &ctx.state, &history[i], lat))
                {
                    let p = history.len() - pi;
                    let (q, r) = ctx.rem.div_rem_u64(p as u64);
                    if !q.is_zero() {
                        add_linear_accs(
                            &plan.core_vars,
                            &plan.sink_vars,
                            lat,
                            &mut ctx.state,
                            &history[pi],
                            &q,
                            budget,
                        )?;
                        ctx.done = ctx.done.add_ref(&q.mul_ref(&Nat::from_u64(p as u64)));
                        ctx.rem = Nat::from_u64(r);
                    }
                    if let Some(hit) = ctx.step_n(r as usize)? {
                        return Ok(Some(hit));
                    }
                    return Ok(Some(ctx.finish(true)));
                }
                history.push(ctx.state.clone());
                if *sawtooth
                    && rule
                        .cone
                        .matches_nat(&core_vec(&plan.core_vars, &ctx.state))
                {
                    saw_anchor = Some((ctx.state.clone(), ctx.done.clone()));
                    break;
                }
            }
            if let Some((anchor_st, anchor_done)) = saw_anchor {
                if let Some(res) = run_descent_jump(&plan, rule, &mut ctx)? {
                    return Ok(Some(res));
                }
                for _ in 0..4 {
                    if ctx.rem.is_zero() {
                        return Ok(Some(ctx.finish(false)));
                    }
                    if let Some(hit) = ctx.step_one()? {
                        return Ok(Some(hit));
                    }
                    let lat = latched_pos_mask(&plan.core_vars, plan.never_src_mask, &ctx.state);
                    if core_matches_masked(&plan.core_vars, &ctx.state, &anchor_st, lat) {
                        let lap = ctx.done.sub_checked(&anchor_done).unwrap();
                        if !lap.is_zero() {
                            let (n_laps, r_rem) = ctx.rem.div_rem(&lap);
                            if !n_laps.is_zero() {
                                add_linear_accs(
                                    &plan.core_vars,
                                    &plan.sink_vars,
                                    lat,
                                    &mut ctx.state,
                                    &anchor_st,
                                    &n_laps,
                                    budget,
                                )?;
                                ctx.done = ctx.done.add_ref(&n_laps.mul_ref(&lap));
                                ctx.rem = r_rem;
                            }
                            if !ctx.rem.is_zero() {
                                if let Some(res) = run_descent_jump(&plan, rule, &mut ctx)? {
                                    return Ok(Some(res));
                                }
                                let Some(r_u64) = ctx.rem.to_u64().filter(|&r| r <= 8) else {
                                    return Ok(None);
                                };
                                if let Some(hit) = ctx.step_n(r_u64 as usize)? {
                                    return Ok(Some(hit));
                                }
                            }
                            return Ok(Some(ctx.finish(true)));
                        }
                    }
                }
            }
            Ok(None)
        }
    }
}

mod certificate;
pub use certificate::{try_prove_never_euclidean, verify_euclidean_never_cert};
