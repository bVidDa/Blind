use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr, RegionItem};

use crate::types::{EvalError, EvalResult, StopResult};

/// Distribute `amount` across `targets`, moving `amount`'s `Box<BigUint>` into a `Small` target
/// whenever possible to avoid cloning heap allocations.
#[inline]
fn distribute_amount_nat(targets: &[u32], amount: Nat, state: &mut [Nat]) {
    if targets.is_empty() || amount.is_zero() {
        return;
    }
    if targets.len() == 1 {
        state[targets[0] as usize].add_assign_val(amount);
        return;
    }
    if matches!(amount, Nat::Small(_)) {
        for &d in targets {
            state[d as usize].add_assign_owned(&amount);
        }
        return;
    }
    let move_idx = targets
        .iter()
        .position(|&d| matches!(state[d as usize], Nat::Small(_)))
        .unwrap_or(targets.len() - 1);
    for (idx, &d) in targets.iter().enumerate() {
        if idx != move_idx {
            state[d as usize].add_assign_owned(&amount);
        }
    }
    state[targets[move_idx] as usize].add_assign_val(amount);
}

/// Execute one ordinary instruction on a `Nat` state slice without unnecessary `BigUint` clones.
#[inline]
pub fn exec_op_nat(op: &CompactOp, state: &mut [Nat]) {
    for &g in op.guard_slice() {
        if state[g as usize].is_zero() {
            return;
        }
    }
    if op.nsrc == 1 {
        let s = op.sources[0] as usize;
        if state[s].is_zero() {
            return;
        }
        let amount = core::mem::replace(&mut state[s], Nat::ZERO);
        distribute_amount_nat(op.target_slice(), amount, state);
    } else {
        let s0 = op.sources[0] as usize;
        let s1 = op.sources[1] as usize;
        if state[s0].is_zero() || state[s1].is_zero() {
            return;
        }
        let amount = if s0 == s1 {
            core::mem::replace(&mut state[s0], Nat::ZERO)
        } else if state[s0] <= state[s1] {
            let amt = core::mem::replace(&mut state[s0], Nat::ZERO);
            state[s1].sub_assign_ref(&amt);
            amt
        } else {
            let amt = core::mem::replace(&mut state[s1], Nat::ZERO);
            state[s0].sub_assign_ref(&amt);
            amt
        };
        distribute_amount_nat(op.target_slice(), amount, state);
    }
}

/// Fast `u64` single-pass over flat ops; returns `false` on `u64` addition overflow.
#[inline]
pub fn try_step_ops_u64(ops: &[CompactOp], state: &mut [u64]) -> bool {
    for op in ops {
        let mut active = true;
        for &g in op.guard_slice() {
            if state[g as usize] == 0 {
                active = false;
                break;
            }
        }
        if !active {
            continue;
        }
        if op.nsrc == 1 {
            let s = op.sources[0] as usize;
            let amt = state[s];
            if amt == 0 {
                continue;
            }
            state[s] = 0;
            for &d in op.target_slice() {
                let Some(sum) = state[d as usize].checked_add(amt) else {
                    return false;
                };
                state[d as usize] = sum;
            }
        } else {
            let s0 = op.sources[0] as usize;
            let s1 = op.sources[1] as usize;
            let amt = state[s0].min(state[s1]);
            if amt == 0 {
                continue;
            }
            if s0 == s1 {
                state[s0] = 0;
            } else {
                state[s0] -= amt;
                state[s1] -= amt;
            }
            for &d in op.target_slice() {
                let Some(sum) = state[d as usize].checked_add(amt) else {
                    return false;
                };
                state[d as usize] = sum;
            }
        }
    }
    true
}

/// Fast `u128` single-pass over flat ops; returns `false` on `u128` addition overflow.
#[inline]
pub fn try_step_ops_u128(ops: &[CompactOp], state: &mut [u128]) -> bool {
    for op in ops {
        let mut active = true;
        for &g in op.guard_slice() {
            if state[g as usize] == 0 {
                active = false;
                break;
            }
        }
        if !active {
            continue;
        }
        if op.nsrc == 1 {
            let s = op.sources[0] as usize;
            let amt = state[s];
            if amt == 0 {
                continue;
            }
            state[s] = 0;
            for &d in op.target_slice() {
                let Some(sum) = state[d as usize].checked_add(amt) else {
                    return false;
                };
                state[d as usize] = sum;
            }
        } else {
            let s0 = op.sources[0] as usize;
            let s1 = op.sources[1] as usize;
            let amt = state[s0].min(state[s1]);
            if amt == 0 {
                continue;
            }
            if s0 == s1 {
                state[s0] = 0;
            } else {
                state[s0] -= amt;
                state[s1] -= amt;
            }
            for &d in op.target_slice() {
                let Some(sum) = state[d as usize].checked_add(amt) else {
                    return false;
                };
                state[d as usize] = sum;
            }
        }
    }
    true
}

#[inline]
pub fn step_ops_nat(ops: &[CompactOp], state: &mut [Nat]) {
    for op in ops {
        exec_op_nat(op, state);
    }
}

/// Advance a `Nat` state up to `max_steps` using `u128` arithmetic whenever values fit in `u128`
/// and `budget` permits >= 128-bit values. Returns `(steps_taken, hit_stop_variable)`.
pub fn try_step_burst_u128(
    ops: &[CompactOp],
    state: &mut Vec<Nat>,
    max_steps: u64,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> (u64, bool) {
    if max_steps < 2
        || !budget.max_value_bits.is_none_or(|b| b >= 128)
        || !state.iter().all(|v| v.to_u128().is_some())
    {
        return (0, false);
    }
    let mut ustate: Vec<u128> = state.iter().map(|v| v.to_u128().unwrap()).collect();
    let mut backup = ustate.clone();
    let mut taken = 0u64;
    let mut hit_stop = false;
    while taken < max_steps {
        if !try_step_ops_u128(ops, &mut ustate) {
            ustate.copy_from_slice(&backup);
            break;
        }
        taken += 1;
        backup.copy_from_slice(&ustate);
        if stop_variable.is_some_and(|sv| ustate[sv] == 0) {
            hit_stop = true;
            break;
        }
    }
    if taken > 0 {
        *state = ustate.into_iter().map(Nat::from_u128).collect();
    }
    (taken, hit_stop)
}

pub fn check_state_budget(state: &[Nat], budget: &BitBudget) -> Result<(), EvalError> {
    for v in state {
        budget.check_value_bits(v.bit_len())?;
    }
    Ok(())
}

/// Explicit-stack exact pass of a `RegionIr` (never recurses on the Rust call stack).
pub fn step_region_literal(
    root: &RegionIr,
    state: &mut [Nat],
    budget: &BitBudget,
) -> Result<(), EvalError> {
    if let Some(ops) = root.flat_ops() {
        step_ops_nat(ops, state);
        return check_state_budget(state, budget);
    }

    struct Frame<'a> {
        region: &'a RegionIr,
        item_idx: usize,
        /// Maps this frame's local coordinate -> root coordinate.
        local_to_root: Vec<u32>,
        /// For active CALL frame: remaining budget, completed passes, header coords in root.
        call_info: Option<CallFrameInfo>,
    }

    struct CallFrameInfo {
        timer_root: u32,
        guard_root: Option<u32>,
        counter_root: Option<u32>,
        initial_budget: Nat,
        completed: Nat,
    }

    let id_map: Vec<u32> = (0..root.width as u32).collect();
    let mut stack = vec![Frame {
        region: root,
        item_idx: 0,
        local_to_root: id_map,
        call_info: None,
    }];

    while let Some(frame) = stack.last_mut() {
        if frame.item_idx == frame.region.items.len() {
            if let Some(info) = &mut frame.call_info {
                info.completed = info.completed.add_u64(1);
                let guard_ok = info.guard_root.is_none_or(|g| !state[g as usize].is_zero());
                if info.completed < info.initial_budget && guard_ok {
                    frame.item_idx = 0;
                    continue;
                }
                let completed = info.completed.clone();
                let timer_root = info.timer_root;
                let counter_root = info.counter_root;
                state[timer_root as usize].sub_assign_ref(&completed);
                if let Some(c) = counter_root {
                    state[c as usize].add_assign_owned(&completed);
                }
                check_state_budget(state, budget)?;
            }
            stack.pop();
            continue;
        }

        let item_idx = frame.item_idx;
        frame.item_idx += 1;
        match &frame.region.items[item_idx] {
            RegionItem::FlatBlock(ops) => {
                let map = &frame.local_to_root;
                for op in ops {
                    let mapped = op.remap(map);
                    exec_op_nat(&mapped, state);
                }
                check_state_budget(state, budget)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let timer_root = frame.local_to_root[*timer as usize];
                let guard_root = guard.map(|g| frame.local_to_root[g as usize]);
                let counter_root = counter.map(|c| frame.local_to_root[c as usize]);
                let initial_budget = state[timer_root as usize].clone();
                let guard_ok = guard_root.is_none_or(|g| !state[g as usize].is_zero());
                if initial_budget.is_zero() || !guard_ok {
                    continue;
                }
                let child_to_root: Vec<u32> = local_to_parent
                    .iter()
                    .map(|&pv| frame.local_to_root[pv as usize])
                    .collect();
                stack.push(Frame {
                    region: child,
                    item_idx: 0,
                    local_to_root: child_to_root,
                    call_info: Some(CallFrameInfo {
                        timer_root,
                        guard_root,
                        counter_root,
                        initial_budget,
                        completed: Nat::ZERO,
                    }),
                });
            }
        }
    }
    Ok(())
}

/// Exact literal evaluator with Brent cycle detection for large horizons.
pub fn eval_region_literal(
    root: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    if initial.len() != root.width {
        return Err(EvalError::InvalidInput(format!(
            "expected {} inputs, got {}",
            root.width,
            initial.len()
        )));
    }
    if let Some(sv) = stop_variable {
        if sv >= root.width {
            return Err(EvalError::InvalidInput(format!(
                "stop_variable {sv} out of range {}",
                root.width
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

    // Fast u64 -> u128 flat loop with inline Brent cycle detection before falling back to Nat.
    if let Some(ops) = root.flat_ops() {
        let budget_ge_64 = budget.max_value_bits.is_none_or(|b| b >= 64);
        let budget_ge_128 = budget.max_value_bits.is_none_or(|b| b >= 128);
        let mut done_offset = Nat::ZERO;
        let mut rem_steps = steps.clone();

        if budget_ge_64 && state.iter().all(|v| v.to_u64().is_some()) {
            let mut ustate: Vec<u64> = state.iter().map(|v| v.to_u64().unwrap()).collect();
            match eval_flat_int_brent(
                ops,
                &mut ustate,
                &done_offset,
                &rem_steps,
                stop_variable,
                try_step_ops_u64,
                Nat::from_u64,
            ) {
                FastIntOutcome::Finished(res) => return Ok(res),
                FastIntOutcome::Overflowed { steps_done } => {
                    done_offset = done_offset.add_u64(steps_done);
                    rem_steps = rem_steps.sub_u64_checked(steps_done).unwrap();
                    if budget_ge_128 {
                        let mut u128_state: Vec<u128> =
                            ustate.into_iter().map(u128::from).collect();
                        match eval_flat_int_brent(
                            ops,
                            &mut u128_state,
                            &done_offset,
                            &rem_steps,
                            stop_variable,
                            try_step_ops_u128,
                            Nat::from_u128,
                        ) {
                            FastIntOutcome::Finished(res) => return Ok(res),
                            FastIntOutcome::Overflowed { steps_done: d128 } => {
                                done_offset = done_offset.add_u64(d128);
                                rem_steps = rem_steps.sub_u64_checked(d128).unwrap();
                                state = u128_state.into_iter().map(Nat::from_u128).collect();
                            }
                        }
                    } else {
                        state = ustate.into_iter().map(Nat::from_u64).collect();
                    }
                    return eval_nat_with_brent(
                        root,
                        state,
                        &done_offset,
                        &rem_steps,
                        stop_variable,
                        budget,
                    );
                }
            }
        } else if budget_ge_128 && state.iter().all(|v| v.to_u128().is_some()) {
            let mut u128_state: Vec<u128> = state.iter().map(|v| v.to_u128().unwrap()).collect();
            match eval_flat_int_brent(
                ops,
                &mut u128_state,
                &done_offset,
                &rem_steps,
                stop_variable,
                try_step_ops_u128,
                Nat::from_u128,
            ) {
                FastIntOutcome::Finished(res) => return Ok(res),
                FastIntOutcome::Overflowed { steps_done } => {
                    done_offset = done_offset.add_u64(steps_done);
                    rem_steps = rem_steps.sub_u64_checked(steps_done).unwrap();
                    state = u128_state.into_iter().map(Nat::from_u128).collect();
                    return eval_nat_with_brent(
                        root,
                        state,
                        &done_offset,
                        &rem_steps,
                        stop_variable,
                        budget,
                    );
                }
            }
        }
    }

    eval_nat_with_brent(root, state, &Nat::ZERO, steps, stop_variable, budget)
}

enum FastIntOutcome {
    Finished(EvalResult),
    Overflowed { steps_done: u64 },
}

fn eval_flat_int_brent<T: Copy + Eq + Default>(
    ops: &[CompactOp],
    state: &mut Vec<T>,
    done_offset: &Nat,
    remaining: &Nat,
    stop_variable: Option<usize>,
    step_fn: fn(&[CompactOp], &mut [T]) -> bool,
    to_nat: fn(T) -> Nat,
) -> FastIntOutcome {
    let zero = T::default();
    let step_limit = remaining.to_u64().unwrap_or(u64::MAX);
    let enable_brent = remaining.to_u64().is_none_or(|t| t > 1024);
    let mut backup = state.clone();
    let mut tortoise = if enable_brent {
        state.clone()
    } else {
        Vec::new()
    };
    let mut power = 1u64;
    let mut lam = 0u64;
    let mut steps_done = 0u64;

    while steps_done < step_limit {
        if !step_fn(ops, state) {
            state.copy_from_slice(&backup);
            return FastIntOutcome::Overflowed { steps_done };
        }
        steps_done += 1;
        backup.copy_from_slice(state);

        if let Some(sv) = stop_variable {
            if state[sv] == zero {
                let done = done_offset.add_u64(steps_done);
                let out: Vec<Nat> = state.iter().copied().map(to_nat).collect();
                return FastIntOutcome::Finished(EvalResult {
                    values: out,
                    steps: done.clone(),
                    first_zero: StopResult::Found(done),
                    terminated: true,
                });
            }
        }

        if enable_brent {
            lam += 1;
            if state == &tortoise {
                let rem_left = remaining.sub_u64_checked(steps_done).unwrap();
                if !rem_left.is_zero() {
                    let (_, phase) = rem_left.div_rem_u64(lam);
                    for _ in 0..phase {
                        let ok = step_fn(ops, state);
                        debug_assert!(ok, "cycle trajectory cannot overflow");
                    }
                    let total_steps = done_offset.add_ref(remaining);
                    let out: Vec<Nat> = state.iter().copied().map(to_nat).collect();
                    return FastIntOutcome::Finished(EvalResult {
                        values: out,
                        steps: total_steps,
                        first_zero: StopResult::Never,
                        terminated: false,
                    });
                }
            }

            if lam == power {
                tortoise.copy_from_slice(state);
                power = power.saturating_mul(2);
                lam = 0;
            }
        }
    }

    if remaining.to_u64().is_none() {
        return FastIntOutcome::Overflowed { steps_done };
    }
    let total_steps = done_offset.add_u64(steps_done);
    let out: Vec<Nat> = state.iter().copied().map(to_nat).collect();
    FastIntOutcome::Finished(EvalResult {
        values: out,
        steps: total_steps.clone(),
        first_zero: if stop_variable.is_some() {
            StopResult::UpTo(total_steps)
        } else {
            StopResult::Never
        },
        terminated: false,
    })
}

fn eval_nat_with_brent(
    root: &RegionIr,
    mut state: Vec<Nat>,
    done_offset: &Nat,
    remaining: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let mut done = done_offset.clone();
    let mut rem = remaining.clone();

    // Brent's cycle detection over exact state vectors.
    let mut power = 1u64;
    let mut lam = 0u64;
    let mut tortoise = state.clone();

    while !rem.is_zero() {
        step_region_literal(root, &mut state, budget)?;
        done = done.add_u64(1);
        rem = rem.sub_u64_checked(1).unwrap();
        lam += 1;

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

        if state == tortoise && !rem.is_zero() {
            // Exact state cycle of length `lam` where stop_variable remained positive!
            let (_, phase) = rem.div_rem_u64(lam);
            if stop_variable.is_some() {
                // Advance only `phase` steps to land on the exact final state at total horizon.
                for _ in 0..phase {
                    step_region_literal(root, &mut state, budget)?;
                }
                let total_steps = done.add_ref(&rem);
                return Ok(EvalResult {
                    values: state,
                    steps: total_steps,
                    first_zero: StopResult::Never,
                    terminated: false,
                });
            }
            rem = Nat::from_u64(phase);
            done = done_offset.add_ref(remaining).sub_checked(&rem).unwrap();
            while !rem.is_zero() {
                step_region_literal(root, &mut state, budget)?;
                done = done.add_u64(1);
                rem = rem.sub_u64_checked(1).unwrap();
            }
            break;
        }

        if lam == power {
            tortoise.clone_from(&state);
            power = power.saturating_mul(2);
            lam = 0;
        }
    }

    Ok(EvalResult {
        values: state,
        steps: done.clone(),
        first_zero: if stop_variable.is_some() {
            StopResult::UpTo(done)
        } else {
            StopResult::Never
        },
        terminated: false,
    })
}
