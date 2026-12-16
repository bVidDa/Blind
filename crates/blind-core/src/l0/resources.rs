#[path = "res_fast.rs"]
pub mod res_fast;
#[path = "resources_solve.rs"]
mod resources_solve;

use resources_solve::try_eval_reservoir_semigroup;
pub(crate) use resources_solve::{eval_doubling_jump, m_mat_dot, row_mul_mat_acc};

use blind_bigint::{BitBudget, Nat};
use blind_ir::{classify_l0_topology, CompactOp, L0Topology};

use crate::d0::{GuardFlowPlan, MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::l0::bounds::try_eval_produced_reservoir;
use crate::l0::pair::try_eval_synchronized_pair;
use crate::literal::{check_state_budget, eval_region_literal};
use crate::types::{EvalError, EvalResult, StopResult};

#[inline]
pub(crate) fn mk_res(
    values: Vec<Nat>,
    steps: Nat,
    first_zero: StopResult,
    terminated: bool,
) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    }
}

pub(crate) fn offset_tail(done: &Nat, mut tail: EvalResult) -> EvalResult {
    tail.steps = done.add_ref(&tail.steps);
    tail.first_zero = match tail.first_zero {
        StopResult::Found(t) => StopResult::Found(done.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(done.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    tail
}

#[inline]
pub(crate) fn combine_tail_checked(
    ops: &[CompactOp],
    width: usize,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    done: &Nat,
    tail: EvalResult,
) -> EvalResult {
    let mut res = offset_tail(done, tail);
    if !res.terminated {
        if let (Some(sv), StopResult::UpTo(_)) = (stop_variable, &res.first_zero) {
            if crate::l0::bounds::try_prove_never_after_horizon(ops, width, &res.values, sv, budget)
            {
                res.first_zero = StopResult::Never;
            }
        }
    }
    res
}

#[inline]
pub(crate) fn unfinished_res(values: Vec<Nat>, steps: Nat, sv: Option<usize>) -> EvalResult {
    let fz = sv.map_or(StopResult::Never, |_| StopResult::UpTo(steps.clone()));
    mk_res(values, steps, fz, false)
}

#[inline]
pub(crate) fn stopped_res(values: Vec<Nat>, done: Nat) -> EvalResult {
    mk_res(values, done.clone(), StopResult::Found(done), true)
}

fn eval_general_fallback(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<EvalResult, EvalError> {
    if steps.to_u64().is_none_or(|t| t > 8) {
        if let Some(res) = crate::l0::periodic_stride::try_eval_periodic_stride(
            ops,
            width,
            initial,
            steps,
            stop_variable,
            budget,
        )? {
            return Ok(res);
        }
        if let Some(res) = crate::l0::modular_epoch::try_eval_modular_epoch(
            ops,
            width,
            initial,
            steps,
            stop_variable,
            budget,
        )? {
            return Ok(res);
        }
    }
    if enable_dynamic {
        crate::l0::dynamic::eval_l0_dynamic(ops, width, initial, steps, stop_variable, budget)
    } else {
        let region = blind_ir::region_from_flat_ops(ops.to_vec(), width);
        eval_region_literal(&region, initial, steps, stop_variable, budget)
    }
}

/// Evaluate a flat L0 component using its structural topology classification.
pub fn eval_l0_component(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<EvalResult, EvalError> {
    check_state_budget(initial, budget)?;
    if let Some(sv) = stop_variable {
        if initial[sv].is_zero() {
            return Ok(stopped_res(initial.to_vec(), Nat::ZERO));
        }
    }
    if steps.is_zero() {
        return Ok(unfinished_res(initial.to_vec(), Nat::ZERO, stop_variable));
    }

    let (pos0, (stripped, guard_changed)) = (
        reachable_from_state(ops, initial),
        blind_ir::decompose::strip_readonly_guards(ops, width),
    );
    let mut reduced: Option<Vec<CompactOp>> = None;
    if ops.iter().any(|op| !op_can_fire(op, &pos0)) {
        reduced = Some(blind_ir::prune_dead_at_cut(
            &ops.iter()
                .copied()
                .filter(|op| op_can_fire(op, &pos0))
                .collect::<Vec<_>>(),
            width,
        ));
    } else if guard_changed {
        reduced = Some(blind_ir::prune_dead_at_cut(&stripped, width));
    }
    if let Some(pruned) = reduced {
        if pruned.is_empty() {
            return Ok(mk_res(
                initial.to_vec(),
                steps.clone(),
                StopResult::Never,
                false,
            ));
        }
        return eval_l0_component(
            &pruned,
            width,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
        );
    }

    eval_classified_component(
        ops,
        width,
        initial,
        steps,
        stop_variable,
        budget,
        enable_dynamic,
        &classify_l0_topology(ops, width),
    )
}

/// Caller has checked budget, STOP, positive horizon and reachability after
/// pruning and stripping read-only guards. The topology describes these ops.
#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_classified_component(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
    topology: &L0Topology,
) -> Result<EvalResult, EvalError> {
    match topology {
        L0Topology::PureD0 => eval_pure_d0(ops, width, initial, steps, stop_variable, budget),
        L0Topology::Nonrenewable | L0Topology::FiniteSupply { .. } => eval_finite_supply(
            ops,
            width,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
        ),
        L0Topology::ResourceLoop { finite_sources, .. } => eval_resource_loop(
            ops,
            width,
            finite_sources,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
        ),
        L0Topology::GeneralL0 => eval_general_fallback(
            ops,
            width,
            initial,
            steps,
            stop_variable,
            budget,
            enable_dynamic,
        ),
    }
}

pub fn eval_pure_d0(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    if ops.iter().any(|op| op.nguard > 0) {
        return GuardFlowPlan::new(ops.to_vec(), width).evaluate(
            initial,
            steps,
            stop_variable,
            budget,
        );
    }
    eval_nat_matrix(
        &NatMatrix::from_d0_ops(ops, width),
        initial,
        steps,
        stop_variable,
        budget,
    )
}

pub(crate) fn eval_nat_matrix(
    mat: &NatMatrix,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let mut sgraph = SupportGraph::new(SupportMatrix::from_nat_matrix(mat));
    if let Some(sv) = stop_variable {
        match sgraph.first_zero(&MaskKey::from_state(initial), sv) {
            StopResult::Found(t) if &t <= steps => {
                return Ok(stopped_res(mat.apply_power(initial, &t, budget)?, t))
            }
            known => {
                return Ok(mk_res(
                    mat.apply_power(initial, steps, budget)?,
                    steps.clone(),
                    known,
                    false,
                ))
            }
        }
    }
    Ok(mk_res(
        mat.apply_power(initial, steps, budget)?,
        steps.clone(),
        StopResult::Never,
        false,
    ))
}

#[inline]
pub(crate) fn op_can_fire(op: &CompactOp, pos: &[bool]) -> bool {
    op.src_slice().iter().all(|&s| pos[s as usize])
        && op.guard_slice().iter().all(|&g| pos[g as usize])
}

/// Exact monotone positivity closure over `ops` starting from `{v : state[v] > 0}`.
pub(crate) fn reachable_from_state(ops: &[CompactOp], state: &[Nat]) -> Vec<bool> {
    let mut pos: Vec<bool> = state.iter().map(|v| !v.is_zero()).collect();
    while ops.iter().fold(false, |mut ch, op| {
        if op_can_fire(op, &pos) {
            for &t in op.target_slice() {
                if !core::mem::replace(&mut pos[t as usize], true) {
                    ch = true;
                }
            }
        }
        ch
    }) {}
    pos
}

fn eval_finite_supply(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<EvalResult, EvalError> {
    let mut live_ops: Vec<CompactOp> = ops.to_vec();
    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());

    let pos0 = reachable_from_state(&live_ops, &state);
    live_ops.retain(|op| !op.is_delta() || op_can_fire(op, &pos0));
    if !live_ops.iter().any(|op| op.is_delta()) {
        return if live_ops.is_empty() {
            Ok(mk_res(state, steps.clone(), StopResult::Never, false))
        } else {
            eval_pure_d0(&live_ops, width, &state, &rem, stop_variable, budget)
        };
    }

    let mut stalled = 0usize;
    while !rem.is_zero() && stalled < width + 8 {
        let mut any_delta = false;
        for op in &live_ops {
            if op.is_delta()
                && op
                    .guard_slice()
                    .iter()
                    .all(|&g| !state[g as usize].is_zero())
                && !state[op.sources[0] as usize].is_zero()
                && !state[op.sources[1] as usize].is_zero()
            {
                any_delta = true;
            }
            crate::literal::exec_op_nat(op, &mut state);
        }
        check_state_budget(&state, budget)?;
        done = done.add_u64(1);
        rem = rem.sub_u64_checked(1).unwrap();
        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(stopped_res(state, done));
        }
        let pos = reachable_from_state(&live_ops, &state);
        live_ops.retain(|op| !op.is_delta() || op_can_fire(op, &pos));
        if !live_ops.iter().any(|op| op.is_delta()) {
            if rem.is_zero() {
                break;
            }
            if live_ops.is_empty() {
                return Ok(mk_res(state, steps.clone(), StopResult::Never, false));
            }
            let tail = eval_pure_d0(&live_ops, width, &state, &rem, stop_variable, budget)?;
            return Ok(offset_tail(&done, tail));
        }
        stalled = if any_delta { 0 } else { stalled + 1 };
    }
    if rem.is_zero() {
        return Ok(unfinished_res(state, done, stop_variable));
    }
    let tail = eval_general_fallback(
        &live_ops,
        width,
        &state,
        &rem,
        stop_variable,
        budget,
        enable_dynamic,
    )?;
    Ok(offset_tail(&done, tail))
}

/// Evaluate a `ResourceLoop` component using the `(M, B)` debit-operator semigroup
/// when pure reservoirs pay an unguarded or guard-invariant linear loop, falling back
/// cleanly to `eval_l0_dynamic` for general/multi-phase cases.
#[allow(clippy::too_many_arguments)]
fn eval_resource_loop(
    ops: &[CompactOp],
    w: usize,
    finite_sources: &[u32],
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    b: &BitBudget,
    dyn_en: bool,
) -> Result<EvalResult, EvalError> {
    if let Some(res) = try_eval_short_u64_loop(ops, w, init, steps, sv, b)? {
        return Ok(res);
    }
    if !finite_sources.is_empty() {
        if w <= 64 {
            let mut is_res = vec![false; w];
            for &f in finite_sources {
                is_res[f as usize] = true;
            }
            let pure = ops.iter().all(|op| {
                !op.target_slice().iter().any(|&t| is_res[t as usize])
                    && !(op.nsrc == 1 && is_res[op.sources[0] as usize])
            });
            if pure {
                let rvars: Vec<usize> = finite_sources.iter().map(|&f| f as usize).collect();
                if let Some(res) =
                    try_eval_reservoir_semigroup(ops, w, &rvars, init, steps, sv, b, dyn_en)?
                {
                    return Ok(res);
                }
            }
        }
        if let Some(res) = res_fast::try_eval_guarded_reservoir(
            ops,
            w,
            finite_sources,
            init,
            steps,
            sv,
            b,
            dyn_en,
        )? {
            return Ok(res);
        }
    }
    if let Some(res) = try_eval_produced_reservoir(ops, w, init, steps, sv, b)? {
        return Ok(res);
    }
    if let Some(res) = try_eval_synchronized_pair(ops, w, init, steps, sv, b, dyn_en)? {
        return Ok(res);
    }
    if let Some(res) = crate::l0::scc_dag::try_eval_scc_dag_raw(ops, w, init, steps, sv, b, dyn_en)?
    {
        return Ok(res);
    }
    eval_general_fallback(ops, w, init, steps, sv, b, dyn_en)
}

fn try_eval_short_u64_loop(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let Some(t) = steps
        .to_u64()
        .filter(|&t| t <= 256 || (width > 16 && t <= 1024))
    else {
        return Ok(None);
    };
    if budget.max_value_bits.is_some_and(|b| b < 64) {
        return Ok(None);
    }
    let Some(mut buf) = initial
        .iter()
        .map(Nat::to_u64)
        .collect::<Option<Vec<u64>>>()
    else {
        return Ok(None);
    };
    for step_idx in 1..=t {
        if !crate::literal::try_step_ops_u64(ops, &mut buf) {
            return Ok(None);
        }
        if stop_variable.is_some_and(|sv| buf[sv] == 0) {
            let vals: Vec<Nat> = buf.into_iter().map(Nat::from_u64).collect();
            check_state_budget(&vals, budget)?;
            return Ok(Some(stopped_res(vals, Nat::from_u64(step_idx))));
        }
    }
    let vals: Vec<Nat> = buf.into_iter().map(Nat::from_u64).collect();
    check_state_budget(&vals, budget)?;
    Ok(Some(unfinished_res(vals, steps.clone(), stop_variable)))
}
