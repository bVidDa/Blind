use blind_bigint::{BitBudget, Nat};
use blind_ir::decompose::{
    post_pass1_mz_inv, resolve_unguarded_linear_pass, strip_readonly_guards,
};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use smallvec::SmallVec;

use crate::d0::{eval_dormant_d0_persistent, MaskKey, NatMatrix};
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::cone_unroll::try_eval_cone_unroll;
use crate::l0::dynamic::{try_dynamic_leap_phase, DynamicLeapOutcome};
use crate::l0::pair::try_eval_synchronized_pair;
use crate::l0::parametric_util::try_eval_parametric_l0;
use crate::l0::periodic_block::try_eval_wave18_l0;
use crate::l0::periodic_stride::try_eval_periodic_stride;
use crate::l0::positive_regime::try_eval_positive_regime;
use crate::l0::resources::{eval_l0_component, eval_nat_matrix, eval_pure_d0};
use crate::l0::returns::try_eval_finite_returns;
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const ACTIVE_PROBE_BURST: u64 = 8;
const POLY_COOLDOWN_ITERS: usize = 2;

/// Evaluate a flat L0 component using a collaborative phase-handoff loop:
///
/// 1. Dead-op pruning via monotone positivity reachability from the current state.
/// 2. Pure-D0 delegation whenever zero live deltas remain.
/// 3. Dormant-delta D0 handoff via [`GuardFlowPlan::evaluate_until_predicate`],
///    jumping across arbitrary D0 dormancy until a pass where a delta can fire.
/// 4. Active-delta dispatch: topology-specialized solvers (`ResourceLoop`,
///    `FiniteSupply`, `Nonrenewable`) or bounded active probes with polynomial
///    induction leaps for `GeneralL0`, returning control to D0 whenever deltas
///    become dormant again.
pub fn eval_l0_collaborative(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<EvalResult, EvalError> {
    if initial.len() != width {
        return Err(EvalError::InvalidInput(format!(
            "expected {width} inputs, got {}",
            initial.len()
        )));
    }
    if let Some(sv) = stop_variable {
        if sv >= width {
            return Err(EvalError::InvalidInput(format!(
                "stop_variable {sv} out of range {width}"
            )));
        }
    }
    check_state_budget(initial, budget)?;

    let mut state = initial.to_vec();
    if let Some(sv) = stop_variable {
        if state[sv].is_zero() {
            return Ok(EvalResult {
                values: state,
                steps: Nat::ZERO,
                first_zero: StopResult::Found(Nat::ZERO),
                terminated: true,
            });
        }
    }
    if steps.is_zero() {
        return Ok(EvalResult {
            values: state,
            steps: Nat::ZERO,
            first_zero: if stop_variable.is_some() {
                StopResult::UpTo(Nat::ZERO)
            } else {
                StopResult::Never
            },
            terminated: false,
        });
    }
    if let Some(t) = steps.to_u64().filter(|&t| t <= 8) {
        for step_idx in 1..=t {
            step_ops_nat(ops, &mut state);
            check_state_budget(&state, budget)?;
            if let Some(sv) = stop_variable {
                if state[sv].is_zero() {
                    let s = Nat::from_u64(step_idx);
                    return Ok(EvalResult {
                        values: state,
                        steps: s.clone(),
                        first_zero: StopResult::Found(s),
                        terminated: true,
                    });
                }
            }
        }
        return Ok(EvalResult {
            values: state,
            steps: steps.clone(),
            first_zero: if stop_variable.is_some() {
                StopResult::UpTo(steps.clone())
            } else {
                StopResult::Never
            },
            terminated: false,
        });
    }

    let mut done = Nat::ZERO;
    let mut rem = steps.clone();
    let mut current_ops: Vec<CompactOp> = prune_dead_at_cut(ops, width);
    let mut poly_cooldown: usize = 0;
    let mut tried_w18 = false;
    let mut tried_param = false;

    while !rem.is_zero() {
        // (a) Dead-op pruning and read-only guard stripping at current `state`.
        loop {
            let p1 = prune_dead_ops(&mut current_ops, &state, width);
            let (stripped, p2) = strip_readonly_guards(&current_ops, width);
            if p2 {
                current_ops = stripped;
            }
            if !p1 && !p2 {
                break;
            }
            current_ops = prune_dead_at_cut(&current_ops, width);
            poly_cooldown = 0;
            tried_w18 = false;
            tried_param = false;
        }
        if current_ops.is_empty() {
            // Remaining passes are complete no-ops, and stop_variable (if any) is nonzero.
            return Ok(EvalResult {
                values: state,
                steps: done.add_ref(&rem),
                first_zero: StopResult::Never,
                terminated: false,
            });
        }

        // (b) Pure D0 tail whenever zero deltas remain.
        if !current_ops.iter().any(CompactOp::is_delta) {
            let tail = eval_pure_d0(&current_ops, width, &state, &rem, stop_variable, budget)?;
            return Ok(combine_tail(&done, tail));
        }

        // (b2) Exact linear-pass / cross-pass guaranteed-zero pruning for passes `k >= 2`.
        if let Some(rows) = resolve_unguarded_linear_pass(&current_ops, width, &vec![false; width])
        {
            let mat = nat_matrix_from_rows(rows, width);
            let tail = eval_nat_matrix(&mat, &state, &rem, stop_variable, budget)?;
            return Ok(combine_tail(&done, tail));
        }
        let (mz_inv, tail_ops) = post_pass1_mz_inv(&current_ops, width);
        let post_linear = if tail_ops.len() == current_ops.len() {
            resolve_unguarded_linear_pass(&tail_ops, width, &mz_inv)
        } else {
            None
        };
        if tail_ops.len() < current_ops.len() || post_linear.is_some() {
            step_ops_nat(&current_ops, &mut state);
            check_state_budget(&state, budget)?;
            done = done.add_u64(1);
            rem = rem.sub_u64_checked(1).unwrap();
            if let Some(sv) = stop_variable {
                if state[sv].is_zero() {
                    return Ok(EvalResult {
                        values: state,
                        steps: done.clone(),
                        first_zero: StopResult::Found(done),
                        terminated: true,
                    });
                }
            }
            if let Some(rows) = post_linear {
                if !rem.is_zero() {
                    let mat = nat_matrix_from_rows(rows, width);
                    let tail = eval_nat_matrix(&mat, &state, &rem, stop_variable, budget)?;
                    return Ok(combine_tail(&done, tail));
                }
                break;
            }
            current_ops = tail_ops;
            poly_cooldown = 0;
            tried_w18 = false;
            tried_param = false;
            continue;
        }

        // (c) Dormant-delta D0 handoff via persistent GuardFlowPlan + jump cache.
        let entry_mask = MaskKey::from_state(&state);
        if !any_delta_can_fire_in_pass(&current_ops, width, &entry_mask) {
            let pred_res = eval_dormant_d0_persistent(
                &current_ops,
                width,
                &state,
                &rem,
                stop_variable,
                budget,
                delta_trigger_cone,
                try_extract_trigger_conjunctions,
                any_delta_can_fire_in_pass,
            )?;

            if pred_res.eval.terminated || !pred_res.triggered || pred_res.eval.steps == rem {
                return Ok(combine_tail(&done, pred_res.eval));
            }

            done = done.add_ref(&pred_res.eval.steps);
            rem = rem.sub_checked(&pred_res.eval.steps).unwrap();
            state = pred_res.eval.values;
            continue;
        }

        // (d) Active delta phase.
        match classify_l0_topology(&current_ops, width) {
            L0Topology::PureD0 => {
                let tail = eval_pure_d0(&current_ops, width, &state, &rem, stop_variable, budget)?;
                return Ok(combine_tail(&done, tail));
            }
            L0Topology::Nonrenewable
            | L0Topology::FiniteSupply { .. }
            | L0Topology::ResourceLoop { .. } => {
                let tail = eval_l0_component(
                    &current_ops,
                    width,
                    &state,
                    &rem,
                    stop_variable,
                    budget,
                    enable_dynamic,
                )?;
                return Ok(combine_tail_checked(
                    &current_ops,
                    width,
                    stop_variable,
                    budget,
                    &done,
                    tail,
                ));
            }
            L0Topology::GeneralL0 => {
                if let Some(tail) =
                    try_eval_cone_unroll(&current_ops, width, &state, &rem, stop_variable, budget)?
                {
                    return Ok(combine_tail_checked(
                        &current_ops,
                        width,
                        stop_variable,
                        budget,
                        &done,
                        tail,
                    ));
                }
                if let Some(tail) = try_eval_synchronized_pair(
                    &current_ops,
                    width,
                    &state,
                    &rem,
                    stop_variable,
                    budget,
                    enable_dynamic,
                )? {
                    return Ok(combine_tail_checked(
                        &current_ops,
                        width,
                        stop_variable,
                        budget,
                        &done,
                        tail,
                    ));
                }
                if let Some(tail) = try_eval_finite_returns(
                    &current_ops,
                    width,
                    &state,
                    &rem,
                    stop_variable,
                    budget,
                )? {
                    return Ok(combine_tail_checked(
                        &current_ops,
                        width,
                        stop_variable,
                        budget,
                        &done,
                        tail,
                    ));
                }
                if !tried_w18 {
                    tried_w18 = true;
                    if let Some(tail) = try_eval_wave18_l0(
                        &current_ops,
                        width,
                        &state,
                        &rem,
                        stop_variable,
                        budget,
                        enable_dynamic,
                    )? {
                        return Ok(combine_tail_checked(
                            &current_ops,
                            width,
                            stop_variable,
                            budget,
                            &done,
                            tail,
                        ));
                    }
                }
                if !tried_param {
                    tried_param = true;
                    if let Some(tail) = try_eval_positive_regime(
                        &current_ops,
                        width,
                        &state,
                        &rem,
                        stop_variable,
                        budget,
                    )? {
                        return Ok(combine_tail_checked(
                            &current_ops,
                            width,
                            stop_variable,
                            budget,
                            &done,
                            tail,
                        ));
                    }
                    if let Some(tail) = try_eval_parametric_l0(
                        &current_ops,
                        width,
                        &state,
                        &rem,
                        stop_variable,
                        budget,
                    )? {
                        return Ok(combine_tail_checked(
                            &current_ops,
                            width,
                            stop_variable,
                            budget,
                            &done,
                            tail,
                        ));
                    }
                    if let Some(tail) = try_eval_periodic_stride(
                        &current_ops,
                        width,
                        &state,
                        &rem,
                        stop_variable,
                        budget,
                    )? {
                        return Ok(combine_tail_checked(
                            &current_ops,
                            width,
                            stop_variable,
                            budget,
                            &done,
                            tail,
                        ));
                    }
                }
                // Step a bounded active burst, returning immediately to (a)-(c) if deltas go dormant
                // or a newly zeroed variable renders an instruction permanently dead.
                let burst_limit =
                    ACTIVE_PROBE_BURST.min(rem.to_u64().unwrap_or(ACTIVE_PROBE_BURST));
                let mut exit_early = false;
                for _ in 0..burst_limit {
                    let prev_mask = MaskKey::from_state(&state);
                    step_ops_nat(&current_ops, &mut state);
                    check_state_budget(&state, budget)?;
                    done = done.add_u64(1);
                    rem = rem.sub_u64_checked(1).unwrap();

                    if let Some(sv) = stop_variable {
                        if state[sv].is_zero() {
                            return Ok(EvalResult {
                                values: state,
                                steps: done.clone(),
                                first_zero: StopResult::Found(done),
                                terminated: true,
                            });
                        }
                    }
                    if rem.is_zero() {
                        break;
                    }
                    let m = MaskKey::from_state(&state);
                    if !any_delta_can_fire_in_pass(&current_ops, width, &m)
                        || (prev_mask
                            .words
                            .iter()
                            .zip(&m.words)
                            .any(|(&p, &c)| (p & !c) != 0)
                            && has_unreachable_ops(&current_ops, &state, width))
                    {
                        exit_early = true;
                        break;
                    }
                }

                if rem.is_zero() || exit_early {
                    continue;
                }

                if enable_dynamic {
                    if poly_cooldown == 0 {
                        match try_dynamic_leap_phase(
                            &current_ops,
                            &mut state,
                            &mut done,
                            &mut rem,
                            stop_variable,
                            budget,
                            |s| {
                                !any_delta_can_fire_in_pass(
                                    &current_ops,
                                    width,
                                    &MaskKey::from_state(s),
                                )
                            },
                        )? {
                            DynamicLeapOutcome::Terminated(res) => return Ok(res),
                            DynamicLeapOutcome::Jumped | DynamicLeapOutcome::Dormant => {
                                poly_cooldown = 0;
                            }
                            DynamicLeapOutcome::NoFit => {
                                poly_cooldown = POLY_COOLDOWN_ITERS;
                            }
                        }
                    } else {
                        poly_cooldown -= 1;
                    }
                }
            }
        }
    }

    let fz = match stop_variable {
        Some(sv) => {
            if try_prove_never_after_horizon(&current_ops, width, &state, sv, budget) {
                StopResult::Never
            } else {
                StopResult::UpTo(done.clone())
            }
        }
        None => StopResult::Never,
    };
    Ok(EvalResult {
        values: state,
        steps: done,
        first_zero: fz,
        terminated: false,
    })
}

#[inline]
fn combine_tail_checked(
    ops: &[CompactOp],
    width: usize,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    done: &Nat,
    tail: EvalResult,
) -> EvalResult {
    let mut res = combine_tail(done, tail);
    if !res.terminated {
        if let (Some(sv), StopResult::UpTo(_)) = (stop_variable, &res.first_zero) {
            if try_prove_never_after_horizon(ops, width, &res.values, sv, budget) {
                res.first_zero = StopResult::Never;
            }
        }
    }
    res
}

fn compute_reachable(ops: &[CompactOp], state: &[Nat], width: usize) -> SmallVec<[bool; 64]> {
    let mut reachable: SmallVec<[bool; 64]> = state.iter().map(|v| !v.is_zero()).collect();
    debug_assert_eq!(reachable.len(), width);

    let mut changed = true;
    while changed {
        changed = false;
        for op in ops {
            if op_is_reachable(op, &reachable) {
                for &t in op.target_slice() {
                    let ti = t as usize;
                    if !reachable[ti] {
                        reachable[ti] = true;
                        changed = true;
                    }
                }
            }
        }
    }
    reachable
}

fn has_unreachable_ops(ops: &[CompactOp], state: &[Nat], width: usize) -> bool {
    let reachable = compute_reachable(ops, state, width);
    ops.iter().any(|op| !op_is_reachable(op, &reachable))
}

/// Prune permanently dead ops using monotone positivity closure from `state`.
/// Returns `true` if at least one op was removed.
fn prune_dead_ops(ops: &mut Vec<CompactOp>, state: &[Nat], width: usize) -> bool {
    let reachable = compute_reachable(ops, state, width);
    let before = ops.len();
    ops.retain(|op| op_is_reachable(op, &reachable));
    ops.len() != before
}

#[inline]
fn op_is_reachable(op: &CompactOp, reachable: &[bool]) -> bool {
    op.guard_slice().iter().all(|&g| reachable[g as usize])
        && op.src_slice().iter().all(|&s| reachable[s as usize])
}

/// Intra-pass backward slice from delta sources/guards: returns the minimal op subsequence
/// preserving `any_delta_can_fire_in_pass(ops, width, mask)` for every entry mask.
fn delta_trigger_cone(ops: &[CompactOp], width: usize) -> Vec<CompactOp> {
    let mut needed: SmallVec<[bool; 64]> = smallvec::smallvec![false; width];
    let mut cone = Vec::new();
    for &op in ops.iter().rev() {
        let keep = op.is_delta()
            || op.target_slice().iter().any(|&t| needed[t as usize])
            || op.src_slice().iter().any(|&s| needed[s as usize]);
        if keep {
            if op.is_delta() || op.target_slice().iter().any(|&t| needed[t as usize]) {
                for &s in op.src_slice() {
                    needed[s as usize] = true;
                }
            }
            for &g in op.guard_slice() {
                needed[g as usize] = true;
            }
            cone.push(op);
        }
    }
    cone.reverse();
    cone
}

/// Extract an exact positive-DNF trigger conjunction list for `any_delta_can_fire_in_pass`
/// when `width <= 64` and `delta_cone` is either pure deltas or a simple monotone D0->delta cone
/// (`<= 4` minimal conjunctions). Returns `None` if guarded D0 clears or branching exceeds 4.
fn try_extract_trigger_conjunctions(
    delta_cone: &[CompactOp],
    width: usize,
) -> Option<SmallVec<[u64; 8]>> {
    if width > 64 {
        return None;
    }
    if delta_cone.iter().all(CompactOp::is_delta) {
        return Some(
            delta_cone
                .iter()
                .map(|d| {
                    d.guard_slice()
                        .iter()
                        .fold((1u64 << d.sources[0]) | (1u64 << d.sources[1]), |m, &g| {
                            m | (1u64 << g)
                        })
                })
                .collect(),
        );
    }
    if delta_cone.len() > 16 {
        return None;
    }
    let mut dnf: Vec<Option<SmallVec<[u64; 4]>>> = (0..width)
        .map(|v| Some(smallvec::smallvec![1u64 << v]))
        .collect();
    let mut triggers: SmallVec<[u64; 8]> = SmallVec::new();
    for op in delta_cone {
        let mut g_dnf: SmallVec<[u64; 4]> = smallvec::smallvec![0u64];
        for &g in op.guard_slice() {
            g_dnf = and_dnf(&g_dnf, dnf[g as usize].as_deref()?, 4)?;
        }
        if op.is_delta() {
            let d0 = and_dnf(&g_dnf, dnf[op.sources[0] as usize].as_deref()?, 4)?;
            let fire = and_dnf(&d0, dnf[op.sources[1] as usize].as_deref()?, 4)?;
            triggers = or_dnf(&triggers, &fire, 4)?;
        } else {
            let s = op.sources[0] as usize;
            let fire = and_dnf(&g_dnf, dnf[s].as_deref()?, 4)?;
            dnf[s] = (op.nguard == 0).then(SmallVec::new);
            for &t in op.target_slice() {
                let cur = dnf[t as usize].as_deref()?;
                dnf[t as usize] = Some(or_dnf(cur, &fire, 4)?);
            }
        }
    }
    Some(triggers)
}

fn push_minimal_conj<A: smallvec::Array<Item = u64>>(
    out: &mut SmallVec<A>,
    m: u64,
    cap: usize,
) -> bool {
    if out.iter().any(|&x| (m & x) == x) {
        return true;
    }
    out.retain(|x| (*x & m) != m);
    if out.len() >= cap {
        return false;
    }
    out.push(m);
    true
}

fn and_dnf(a: &[u64], b: &[u64], cap: usize) -> Option<SmallVec<[u64; 4]>> {
    let mut out = SmallVec::new();
    for &ca in a {
        for &cb in b {
            if !push_minimal_conj(&mut out, ca | cb, cap) {
                return None;
            }
        }
    }
    Some(out)
}

fn or_dnf<A: smallvec::Array<Item = u64>>(a: &[u64], b: &[u64], cap: usize) -> Option<SmallVec<A>> {
    let mut out = SmallVec::from_slice(a);
    for &cb in b {
        if !push_minimal_conj(&mut out, cb, cap) {
            return None;
        }
    }
    Some(out)
}

/// Exact intra-pass predicate: returns `true` iff executing `ops` sequentially from any state
/// with positivity `entry_mask` will fire at least one delta instruction during that pass.
///
/// Up to the first delta that fires, every executed op is pure D0, so intermediate positivity
/// at every cut is uniquely determined by `entry_mask`.
fn any_delta_can_fire_in_pass(ops: &[CompactOp], width: usize, entry_mask: &MaskKey) -> bool {
    if width <= 64 {
        let mut pos = entry_mask.words[0];
        for op in ops {
            if !op.guard_slice().iter().all(|&g| ((pos >> g) & 1) != 0) {
                continue;
            }
            if op.is_delta() {
                if ((pos >> op.sources[0]) & 1) != 0 && ((pos >> op.sources[1]) & 1) != 0 {
                    return true;
                }
            } else {
                let s = op.sources[0];
                let s_pos = (pos >> s) & 1;
                pos &= !(1u64 << s);
                if s_pos != 0 {
                    for &t in op.target_slice() {
                        pos |= 1u64 << t;
                    }
                }
            }
        }
        return false;
    }
    let mut pos: SmallVec<[bool; 64]> = (0..width).map(|i| entry_mask.test(i)).collect();
    for op in ops {
        let guard_ok = op.guard_slice().iter().all(|&g| pos[g as usize]);
        if op.is_delta() {
            if guard_ok && pos[op.sources[0] as usize] && pos[op.sources[1] as usize] {
                return true;
            }
        } else if guard_ok {
            let s = op.sources[0] as usize;
            let s_pos = pos[s];
            pos[s] = false;
            if s_pos {
                for &t in op.target_slice() {
                    pos[t as usize] = true;
                }
            }
        }
    }
    false
}

#[inline]
fn nat_matrix_from_rows(rows: Vec<Vec<u64>>, width: usize) -> NatMatrix {
    NatMatrix::from_dense(
        width,
        width,
        rows.into_iter().flatten().map(Nat::from_u64).collect(),
    )
}

#[inline]
fn combine_tail(done: &Nat, mut tail: EvalResult) -> EvalResult {
    tail.steps = done.add_ref(&tail.steps);
    tail.first_zero = match tail.first_zero {
        StopResult::Found(t) => StopResult::Found(done.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(done.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    tail
}

#[cfg(test)]
mod tests;
