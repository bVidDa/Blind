use blind_bigint::{BitBudget, Nat};
use blind_ir::decompose::{
    post_pass1_mz_inv, resolve_unguarded_linear_pass, strip_readonly_guards,
};
use blind_ir::{classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology};
use smallvec::SmallVec;

use crate::d0::{eval_dormant_d0_persistent, MaskKey};
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::cone_unroll::try_eval_cone_unroll;
use crate::l0::dynamic::{try_dynamic_leap_phase, DynamicLeapOutcome};
use crate::l0::pair::try_eval_synchronized_pair;
use crate::l0::parametric_util::try_eval_parametric_l0;
use crate::l0::periodic_block::try_eval_wave18_l0;
use crate::l0::periodic_stride::try_eval_periodic_stride;
use crate::l0::plan::{
    any_delta_can_fire_ops, build_delta_cone, extract_triggers, nat_matrix_from_rows,
};
#[cfg(test)]
use crate::l0::plan::{
    any_delta_can_fire_ops as any_delta_can_fire_in_pass,
    extract_triggers as try_extract_trigger_conjunctions,
};
use crate::l0::positive_regime::try_eval_positive_regime;
use crate::l0::resources::{
    combine_tail_checked, eval_l0_component, eval_nat_matrix, eval_pure_d0, offset_tail,
};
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
    eval_l0_collaborative_impl(
        ops,
        width,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
        true,
    )
}

/// Same as [`eval_l0_collaborative`], but skips the initial Wave 18 periodic-block probe on
/// the unshrunk `ops` (breaking mutual recursion from `try_eval_periodic_block_probe`).
pub(crate) fn eval_l0_collaborative_no_wave18(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<EvalResult, EvalError> {
    eval_l0_collaborative_impl(
        ops,
        width,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn eval_l0_collaborative_impl(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    allow_wave18: bool,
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
    let mut tried_cone = false;
    let mut tried_w18 = !allow_wave18;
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
            tried_cone = false;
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
            return Ok(offset_tail(&done, tail));
        }

        // (b2) Exact linear-pass / cross-pass guaranteed-zero pruning for passes `k >= 2`.
        if let Some(rows) = resolve_unguarded_linear_pass(&current_ops, width, &vec![false; width])
        {
            let mat = nat_matrix_from_rows(rows, width);
            let tail = eval_nat_matrix(&mat, &state, &rem, stop_variable, budget)?;
            return Ok(offset_tail(&done, tail));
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
                    return Ok(offset_tail(&done, tail));
                }
                break;
            }
            current_ops = tail_ops;
            poly_cooldown = 0;
            tried_cone = false;
            tried_w18 = false;
            tried_param = false;
            continue;
        }

        // (c) Dormant-delta D0 handoff via persistent GuardFlowPlan + jump cache.
        let entry_mask = MaskKey::from_state(&state);
        if !any_delta_can_fire_ops(&current_ops, width, &entry_mask) {
            let pred_res = eval_dormant_d0_persistent(
                &current_ops,
                width,
                &state,
                &rem,
                stop_variable,
                budget,
                build_delta_cone,
                extract_triggers,
                any_delta_can_fire_ops,
            )?;

            if pred_res.eval.terminated || !pred_res.triggered || pred_res.eval.steps == rem {
                return Ok(offset_tail(&done, pred_res.eval));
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
                return Ok(offset_tail(&done, tail));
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
                if !tried_cone {
                    tried_cone = true;
                    if let Some(tail) = try_eval_cone_unroll(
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
                    if !any_delta_can_fire_ops(&current_ops, width, &m)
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
                                !any_delta_can_fire_ops(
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

#[cfg(test)]
mod tests;
