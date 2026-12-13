pub mod call_split;
pub mod clocks;
pub mod compositional_prove;
pub mod hier_prove;
pub mod hoist_eval;
pub mod inductive;
pub mod l1_flatten;
pub mod l1_reduce;
pub mod lift;
pub mod macro_lower;
pub mod multiloc_prove;
pub mod partial_auto;
pub mod path_expr;
pub mod siblings;
pub mod stop;
pub mod summary;

pub use compositional_prove::{
    census_depth1_frontier, try_prove_compositional_hier, verify_hier_its_cert, AffineDrainSummary,
    CallSummaryEntry, CallSummaryKind, DeadCallReason, Depth1CensusSummary, DivModSummary,
    HierItsSummaryCert, SingleStepMode,
};
pub use hier_prove::{
    prove_never_region_certificate, region_has_reachable_consumer, region_ops_count,
    region_support_closure, verify_proof_region_certificate,
};
pub use l1_flatten::{flatten_l1_to_l0, FlattenedL1};
pub use l1_reduce::{emit_lean4_l1_reduce, reduce_l1_to_l0, L1ReduceRegime, L1Reduction};
pub use multiloc_prove::{
    lower_l1_to_multiloc_its, try_prove_hier_multiloc, verify_hier_multiloc_cert, HierMultiLocCert,
    LoweredHierMultiLoc,
};

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_ir::{
    decompose_region, lower_tree, region_from_flat_ops, CompactOp, RegionDecomposition, RegionIr,
    RegionItem,
};
use smallvec::SmallVec;

use crate::hierarchy::lift::{collect_item_vars, compute_written_vars, has_no_duplicates};
use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// Evaluate any `RegionIr` (L0 or arbitrary multi-level hierarchy) using component
/// decomposition, write-only sink isolation, L0 solvers, child summaries, and multi-level induction.
pub fn eval_region_with_pool(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<EvalResult, EvalError> {
    let budget = pool.config().bit_budget;
    if initial.len() != region.width {
        return Err(EvalError::InvalidInput(format!(
            "expected {} inputs, got {}",
            region.width,
            initial.len()
        )));
    }
    if let Some(sv) = stop_variable {
        if sv >= region.width {
            return Err(EvalError::InvalidInput(format!(
                "stop_variable {sv} out of range {}",
                region.width
            )));
        }
    }
    check_state_budget(initial, &budget)?;
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(zero_found(initial));
    }
    if steps.is_zero() {
        return Ok(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO)),
            terminated: false,
        });
    }
    if let Some(ops) = region.flat_ops() {
        let short = steps.to_u64().is_some_and(|t| t <= 8);
        // Keep the small-region solver and its reusable plans for long runs.
        if region.width <= 4 && !short {
            return eval_flat_cached(pool, region, ops, initial, steps, stop_variable);
        }
        // Avoid repeated steps and rebuilding a decomposition when no target
        // feeds a source or guard. Each firing clears at least one source,
        // and a zero that blocked a firing cannot be replenished either.
        if stop_variable.is_none() && ops.len() <= 2 {
            let reads = region.ports.reads();
            if ops
                .iter()
                .all(|op| op.nsrc > 0 && op.target_slice().iter().all(|t| !reads.contains(t)))
            {
                let mut values = initial.to_vec();
                step_ops_nat(ops, &mut values);
                check_state_budget(&values, &budget)?;
                return Ok(EvalResult {
                    values,
                    steps: steps.clone(),
                    first_zero: StopResult::Never,
                    terminated: false,
                });
            }
        }
        if short {
            return eval_flat_cached(pool, region, ops, initial, steps, stop_variable);
        }
    }
    if region.has_calls && stop_variable.is_none() {
        if let Some(t) = steps.to_u64().filter(|&t| t <= 8) {
            let mut state = initial.to_vec();
            for _ in 0..t {
                step_region_with_pool(pool, region, &mut state)?;
            }
            return Ok(EvalResult {
                values: state,
                steps: steps.clone(),
                first_zero: StopResult::Never,
                terminated: false,
            });
        }
    }
    let res = if let Some(r) = hoist_eval::run(pool, region, initial, steps, stop_variable)? {
        Ok(r)
    } else if region.flat_ops().is_some_and(|ops| ops.len() <= 2) {
        let decomp = decompose_region(region);
        if decomp.parts.len() <= 1 && decomp.write_only_sinks.is_empty() {
            eval_single_component(pool, region, initial, steps, stop_variable)
        } else {
            pool.register_canonical_decomp(&region.ir_hash, &decomp);
            eval_decomposed::<false>(pool, &decomp, initial, steps, stop_variable, &budget)
        }
    } else if let Some(decomp) = pool.get_or_decompose(region) {
        eval_decomposed::<false>(pool, &decomp, initial, steps, stop_variable, &budget)
    } else {
        eval_single_component(pool, region, initial, steps, stop_variable)
    };
    stop::finish_with_stop_guards(pool, region, initial, steps, stop_variable, res)
}

#[inline]
fn zero_found(initial: &[Nat]) -> EvalResult {
    EvalResult {
        values: initial.to_vec(),
        steps: Nat::ZERO,
        first_zero: StopResult::Found(Nat::ZERO),
        terminated: true,
    }
}

fn build_part_in(part: &blind_ir::ComponentPart, initial: &[Nat]) -> Vec<Nat> {
    let mut sub_in: Vec<Nat> = part
        .local_to_parent
        .iter()
        .map(|&pv| initial[pv as usize].clone())
        .collect();
    for &lsink in &part.additive_local_sinks {
        sub_in[lsink as usize] = Nat::ZERO;
    }
    sub_in
}

pub(crate) fn eval_decomposed<const RESIDUAL: bool>(
    pool: &mut Pool,
    decomp: &RegionDecomposition,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let mut actual_steps = steps.clone();
    let mut stop_result =
        stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(steps.clone()));
    let mut terminated = false;
    let mut part_values: Vec<Vec<Nat>> = vec![Vec::new(); decomp.parts.len()];
    let mut stop_owner: Option<usize> = None;

    if let Some(sv) = stop_variable {
        let sv_u32 = sv as u32;
        if decomp.untouched_vars.contains(&sv_u32) || decomp.write_only_sinks.contains(&sv_u32) {
            stop_result = StopResult::Never;
        } else {
            for (pi, part) in decomp.parts.iter().enumerate() {
                if let Some(local_sv) = part.local_to_parent.iter().position(|&p| p == sv_u32) {
                    stop_owner = Some(pi);
                    let sub_in = build_part_in(part, initial);
                    let res =
                        eval_single_component(pool, &part.region, &sub_in, steps, Some(local_sv))?;
                    actual_steps = res.steps.clone();
                    stop_result = res.first_zero.clone();
                    terminated = res.terminated;
                    if actual_steps.is_zero() {
                        return Ok(zero_found(initial));
                    }
                    part_values[pi] = res.values;
                    break;
                }
            }
        }
    }

    for (pi, part) in decomp.parts.iter().enumerate() {
        if stop_owner != Some(pi) {
            let sub_in = build_part_in(part, initial);
            if RESIDUAL {
                if let Some(values) = crate::pool::l0_cache::route_sibling(
                    &part.region,
                    &sub_in,
                    &actual_steps,
                    budget,
                ) {
                    part_values[pi] = values?;
                    continue;
                }
            }
            part_values[pi] =
                eval_single_component(pool, &part.region, &sub_in, &actual_steps, None)?.values;
        }
    }

    let mut out = initial.to_vec();
    for (values, part) in part_values.into_iter().zip(&decomp.parts) {
        for (lv, (val, &pv)) in values
            .into_iter()
            .zip(part.local_to_parent.iter())
            .enumerate()
        {
            if part.additive_local_sinks.contains(&(lv as u32)) {
                out[pv as usize].add_assign_owned(&val);
                budget.check_value_bits(out[pv as usize].bit_len())?;
            } else if !decomp.untouched_vars.contains(&pv) {
                out[pv as usize] = val;
            }
        }
    }

    check_state_budget(&out, budget)?;
    Ok(EvalResult {
        values: out,
        steps: actual_steps,
        first_zero: stop_result,
        terminated,
    })
}

fn eval_flat_short_unstopped(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    t: u64,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    if width <= 64 && budget.max_value_bits.is_none_or(|b| b >= 64) {
        if let Some(mut buf) = initial
            .iter()
            .map(Nat::to_u64)
            .collect::<Option<SmallVec<[u64; 16]>>>()
        {
            if (0..t).all(|_| try_step_ops_u64(ops, &mut buf)) {
                return Ok(EvalResult {
                    values: buf.into_iter().map(Nat::from_u64).collect(),
                    steps: Nat::from_u64(t),
                    first_zero: StopResult::Never,
                    terminated: false,
                });
            }
        }
    }
    let mut state = initial.to_vec();
    for _ in 0..t {
        step_ops_nat(ops, &mut state);
        check_state_budget(&state, budget)?;
    }
    Ok(EvalResult {
        values: state,
        steps: Nat::from_u64(t),
        first_zero: StopResult::Never,
        terminated: false,
    })
}

fn eval_flat_cached(
    pool: &mut Pool,
    region: &RegionIr,
    ops: &[blind_ir::CompactOp],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<EvalResult, EvalError> {
    let budget = pool.config().bit_budget;
    if stop_variable.is_none() {
        if let Some(t) = steps.to_u64().filter(|&t| t <= 8) {
            return eval_flat_short_unstopped(ops, region.width, initial, t, &budget);
        }
    }
    let (h, w) = (region.ir_hash, region.width);
    if !region.has_deltas && region.has_guards {
        return pool.eval_guard_flow(h, ops, w, initial, steps, stop_variable);
    }
    if !region.has_deltas && !region.has_guards {
        return pool.eval_pure_d0_cached(h, ops, w, initial, steps, stop_variable);
    }
    pool.eval_l0_cached(region, ops, initial, steps, stop_variable)
}

fn eval_single_component(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<EvalResult, EvalError> {
    let budget = pool.config().bit_budget;
    if let Some(ops) = region.flat_ops() {
        return eval_flat_cached(pool, region, ops, initial, steps, stop_variable);
    }
    if region.has_calls && steps.to_u64().is_none_or(|t| t >= 4) {
        if pool.has_flat_lower_plan(region.ir_hash) {
            if let Some(res) = macro_lower::try_eval_macro_lowered(
                pool,
                region,
                initial,
                steps,
                stop_variable,
                &budget,
                true,
            )? {
                return Ok(res);
            }
        }
        if let Some(res) =
            clocks::try_eval_payment_calendar(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
        if let Some(res) =
            inductive::feedback::early_split(pool, region, initial, steps, stop_variable, &budget)?
        {
            return Ok(res);
        }
        if let Some(res) = try_eval_autonomous_calls(pool, region, initial, steps, stop_variable)? {
            return Ok(res);
        }
        if let Some(res) =
            partial_auto::try_eval_partial_autonomous(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
        if let Some(res) =
            siblings::try_eval_coupled_siblings(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
        if let Some(res) =
            lift::try_eval_l1_resource_loop(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
        if let Some(res) = macro_lower::try_eval_macro_lowered(
            pool,
            region,
            initial,
            steps,
            stop_variable,
            &budget,
            true,
        )? {
            return Ok(res);
        }
        if let Some(res) = partial_auto::try_eval_finite_prefix_controller(
            pool,
            region,
            initial,
            steps,
            stop_variable,
        )? {
            return Ok(res);
        }
        if let Some(res) =
            path_expr::try_eval_path_expr(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
    }
    if pool.config().enable_hierarchy_induction && steps.to_u64().is_none_or(|t| t >= 12) {
        return inductive::eval_region_inductive(
            pool,
            region,
            initial,
            steps,
            stop_variable,
            &budget,
        );
    }

    // For short root horizons (especially T = 1 used by .xd and REPL), execute each root pass
    // via `step_region_with_pool` so inner CALLs still use full D0/L0/inductive acceleration!
    let mut state = initial.to_vec();
    let mut done = Nat::ZERO;
    let mut rem = steps.clone();
    while !rem.is_zero() {
        step_region_with_pool(pool, region, &mut state)?;
        check_state_budget(&state, &budget)?;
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

#[inline]
pub(crate) fn eval_call_fast(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    passes: &Nat,
    guard_local: Option<usize>,
) -> Result<EvalResult, EvalError> {
    if let Some(ops) = child.flat_ops() {
        if !child.has_deltas && !child.has_guards {
            pool.warm_child_summary(child);
        } else if child.has_deltas && guard_local.is_none() && child.width <= 16 {
            // A tiny flat child can finish in fewer operations than building
            // and checking a delta plan. Bound total work, not just passes.
            // Reuse the checked inline buffer and its exact Nat replay.
            if let Some(t @ 9..=32) = passes.to_u64() {
                let budget = pool.config().bit_budget;
                // Each transfer can at most double the largest coordinate.
                let cells = child.width * child.width;
                if ops.len() <= 64 / t as usize
                    && budget.check_value_bits(128).is_ok()
                    && budget.max_matrix_cells >= cells
                    && budget.max_matrix_bits >= cells as u64 * 128
                    && sub_in.iter().all(|v| v.to_u64().is_some())
                {
                    return eval_flat_short_unstopped(ops, child.width, sub_in, t, &budget);
                }
            }
        }
        return eval_flat_cached(pool, child, ops, sub_in, passes, guard_local);
    }
    if let Some(res) =
        partial_auto::try_eval_idempotent_call(pool, child, sub_in, passes, guard_local)?
    {
        return Ok(res);
    }
    eval_region_with_pool(pool, child, sub_in, passes, guard_local)
}

/// Execute ONE pass of `region` using `Pool` caches & child summaries for nested `CALL`s.
pub fn step_region_with_pool(
    pool: &mut Pool,
    region: &RegionIr,
    state: &mut [Nat],
) -> Result<(), EvalError> {
    let budget = pool.config().bit_budget;
    if let Some(ops) = region.flat_ops() {
        step_ops_nat(ops, state);
        return check_state_budget(state, &budget);
    }

    let mut sub_in: SmallVec<[Nat; 16]> = SmallVec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                step_ops_nat(ops, state);
                check_state_budget(state, &budget)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let b = state[*timer as usize].clone();
                if b.is_zero() {
                    continue;
                }
                if let Some(gv) = *guard {
                    if state[gv as usize].is_zero() {
                        continue;
                    }
                }
                let guard_local =
                    guard.and_then(|gv| local_to_parent.iter().position(|&pv| pv == gv));
                sub_in.clear();
                sub_in.extend(local_to_parent.iter().map(|&pv| state[pv as usize].clone()));

                let completed = if let (Some(ops), Some(bt)) =
                    (child.flat_ops(), b.to_u64().filter(|&t| t <= 8))
                {
                    let mut done = 0u64;
                    for _ in 0..bt {
                        step_ops_nat(ops, &mut sub_in);
                        done += 1;
                        check_state_budget(&sub_in, &budget)?;
                        if guard_local.is_some_and(|gl| sub_in[gl].is_zero()) {
                            break;
                        }
                    }
                    for (val, &pv) in sub_in.iter().zip(local_to_parent.iter()) {
                        state[pv as usize] = val.clone();
                    }
                    Nat::from_u64(done)
                } else {
                    let child_res = eval_call_fast(pool, child, &sub_in, &b, guard_local)?;
                    for (val, &pv) in child_res.values.into_iter().zip(local_to_parent.iter()) {
                        state[pv as usize] = val;
                    }
                    child_res.steps
                };
                state[*timer as usize].sub_assign_ref(&completed);
                if let Some(cv) = *counter {
                    state[cv as usize].add_assign_owned(&completed);
                }
                check_state_budget(state, &budget)?;
            }
        }
    }
    Ok(())
}

pub(crate) use summary::quotient::eval_pure_d0_tree_const_timer;

struct StrippedCall<'a>(&'a RegionIr, &'a [u32], usize);

pub(crate) struct DriverBuilder {
    pub(crate) p2l: Vec<Option<u32>>,
    pub(crate) slot_to_parent: Vec<Option<u32>>,
    pub(crate) reused_counter_slots: Vec<bool>,
    pub(crate) init: Vec<Nat>,
}

impl DriverBuilder {
    pub(crate) fn new(width: usize) -> Self {
        Self {
            p2l: vec![None; width],
            slot_to_parent: Vec::new(),
            reused_counter_slots: Vec::new(),
            init: Vec::new(),
        }
    }
    fn push_slot(&mut self, parent: Option<u32>, zero_init: bool, val: Nat) -> u32 {
        let lv = self.slot_to_parent.len() as u32;
        self.slot_to_parent.push(parent);
        self.reused_counter_slots.push(zero_init);
        self.init.push(val);
        lv
    }
    pub(crate) fn intern(&mut self, pv: u32, initial: &[Nat], zero_init: bool) -> u32 {
        if let Some(lv) = self.p2l[pv as usize] {
            return lv;
        }
        let val = if zero_init {
            Nat::ZERO
        } else {
            initial[pv as usize].clone()
        };
        let lv = self.push_slot(Some(pv), zero_init, val);
        self.p2l[pv as usize] = Some(lv);
        lv
    }
    pub(crate) fn alloc_shadow(&mut self) -> u32 {
        self.push_slot(None, false, Nat::ZERO)
    }
}

pub(crate) fn region_to_nodes_intern(
    region: &RegionIr,
    map_var: &mut dyn FnMut(u32) -> u32,
) -> Vec<Node> {
    let mut out = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let mut m = |sl: &[u32]| {
                    sl.iter()
                        .map(|&v| map_var(v))
                        .collect::<SmallVec<[u32; 2]>>()
                };
                for op in ops {
                    out.push(Node::Ordinary(Row::new(
                        m(op.src_slice()),
                        m(op.guard_slice()),
                        m(op.target_slice()),
                    )));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tv = map_var(*timer);
                let mut ov = |o: Option<u32>| {
                    o.map(&mut *map_var)
                        .into_iter()
                        .collect::<SmallVec<[u32; 2]>>()
                };
                let header = Row::new(smallvec::smallvec![tv], ov(*guard), ov(*counter));
                let body =
                    region_to_nodes_intern(child, &mut |lv| map_var(local_to_parent[lv as usize]));
                out.push(Node::Call { header, body });
            }
        }
    }
    out
}

pub(crate) fn remap_sorted_op(op: &CompactOp, b: &mut DriverBuilder, init: &[Nat]) -> CompactOp {
    let mut ms = |sl: &[u32]| {
        let mut v: SmallVec<[u32; 2]> = sl.iter().map(|&x| b.intern(x, init, false)).collect();
        if v.len() == 2 && v[0] > v[1] {
            v.swap(0, 1);
        }
        v
    };
    let (s, g, t) = (
        ms(op.src_slice()),
        ms(op.guard_slice()),
        ms(op.target_slice()),
    );
    CompactOp::from_slices(&s, &g, &t)
}

fn mark_producers(region: &RegionIr, map: &dyn Fn(u32) -> u32, prod: &mut [bool]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => ops
                .iter()
                .flat_map(|op| op.target_slice())
                .for_each(|&t| prod[map(t) as usize] = true),
            RegionItem::CallNode {
                counter,
                child,
                local_to_parent,
                ..
            } => {
                if let Some(cv) = *counter {
                    prod[map(cv) as usize] = true;
                }
                mark_producers(child, &|lv| map(local_to_parent[lv as usize]), prod);
            }
        }
    }
}

/// Collapse autonomous unguarded `CallNode`s whose body variables are disjoint from the rest
/// of `region` into payment accumulators in a simpler `parent_driver`, then evaluate each
/// stripped child ONCE for its exact `total_payments`.
fn try_eval_autonomous_calls(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    let written = compute_written_vars(region);
    let mut has_producer = vec![false; region.width];
    mark_producers(region, &|v| v, &mut has_producer);
    let item_vars: Vec<Vec<bool>> = region
        .items
        .iter()
        .map(|it| collect_item_vars(it, region.width))
        .collect();

    let n_items = region.items.len();
    let (mut is_dead_call, mut guard_always_true, mut is_autonomous) = (
        vec![false; n_items],
        vec![false; n_items],
        vec![false; n_items],
    );
    let (mut any_dead_call, mut any_live_calls, mut any_autonomous, mut remaining_has_calls) =
        (false, false, false, false);
    let mut stop_in_auto: Option<(usize, usize)> = None;

    for (idx, item) in region.items.iter().enumerate() {
        if let RegionItem::CallNode {
            guard: Some(gv), ..
        } = item
        {
            if !has_producer[*gv as usize] && initial[*gv as usize].is_zero() {
                is_dead_call[idx] = true;
                any_dead_call = true;
            } else if !written[*gv as usize] {
                guard_always_true[idx] = true;
            }
        }
    }
    let exclusive = |idx: usize, v: u32| {
        (0..n_items).all(|j| j == idx || is_dead_call[j] || !item_vars[j][v as usize])
    };
    for (idx, item) in region.items.iter().enumerate() {
        let RegionItem::CallNode {
            timer,
            guard,
            counter,
            local_to_parent,
            ..
        } = item
        else {
            continue;
        };
        if is_dead_call[idx] {
            continue;
        }
        any_live_calls = true;
        let sv_pos =
            stop_variable.and_then(|sv| local_to_parent.iter().position(|&p| p == sv as u32));
        let base_ok = (guard.is_none() || guard_always_true[idx])
            && !local_to_parent.contains(timer)
            && counter.is_none_or(|c| !local_to_parent.contains(&c) && c != *timer)
            && has_no_duplicates(local_to_parent)
            && local_to_parent
                .iter()
                .all(|&pv| !written[pv as usize] || exclusive(idx, pv));
        if base_ok && (sv_pos.is_none() || stop_in_auto.is_none()) {
            if let Some(child_sv) = sv_pos {
                stop_in_auto = Some((idx, child_sv));
            }
            is_autonomous[idx] = true;
            any_autonomous = true;
        } else {
            remaining_has_calls = true;
        }
    }

    if any_dead_call && !any_live_calls {
        let mut flat_ops = Vec::new();
        for it in &region.items {
            if let RegionItem::FlatBlock(ops) = it {
                flat_ops.extend_from_slice(ops);
            }
        }
        if flat_ops.is_empty() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: steps.clone(),
                first_zero: StopResult::Never,
                terminated: false,
            }));
        }
        let r = region_from_flat_ops(flat_ops, region.width);
        return Ok(Some(eval_region_with_pool(
            pool,
            &r,
            initial,
            steps,
            stop_variable,
        )?));
    }

    if !any_autonomous && !any_dead_call {
        return Ok(None);
    }

    let mut builder = DriverBuilder::new(region.width);
    let mut stripped_calls: Vec<StrippedCall<'_>> = Vec::new();
    let (mut any_counter_none_shadow, mut flat_ops, mut tree_nodes) =
        (false, Vec::new(), Vec::new());

    let push_ord = |tn: &mut Vec<Node>,
                    fo: &mut Vec<CompactOp>,
                    s: &[u32],
                    g: &[u32],
                    mut t: SmallVec<[u32; 2]>| {
        if remaining_has_calls {
            tn.push(Node::Ordinary(Row::new(s, g, t)));
        } else {
            if t.len() == 2 && t[0] > t[1] {
                t.swap(0, 1);
            }
            fo.push(CompactOp::from_slices(s, g, &t));
        }
    };

    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let m = remap_sorted_op(op, &mut builder, initial);
                    push_ord(
                        &mut tree_nodes,
                        &mut flat_ops,
                        m.src_slice(),
                        m.guard_slice(),
                        m.target_slice().into(),
                    );
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } if !is_dead_call[idx] => {
                if is_autonomous[idx] {
                    let t_slot = builder.intern(*timer, initial, false);
                    let mut targets: SmallVec<[u32; 2]> = SmallVec::new();
                    let acc_local = if let Some(cv) = *counter {
                        if exclusive(idx, cv) && stop_variable != Some(cv as usize) {
                            let c_slot = builder.intern(cv, initial, true);
                            targets.push(c_slot);
                            c_slot as usize
                        } else {
                            let (c_slot, sh) =
                                (builder.intern(cv, initial, false), builder.alloc_shadow());
                            targets.extend([c_slot, sh]);
                            sh as usize
                        }
                    } else {
                        any_counter_none_shadow = true;
                        let sh = builder.alloc_shadow();
                        targets.push(sh);
                        sh as usize
                    };
                    push_ord(&mut tree_nodes, &mut flat_ops, &[t_slot], &[], targets);
                    if let Some((si, csv)) = stop_in_auto {
                        if si == idx {
                            stop_in_auto = Some((stripped_calls.len(), csv));
                        }
                    }
                    stripped_calls.push(StrippedCall(child, local_to_parent, acc_local));
                } else {
                    let tv = builder.intern(*timer, initial, false);
                    let mut oi = |o: Option<u32>| -> SmallVec<[u32; 2]> {
                        o.map(|x| builder.intern(x, initial, false))
                            .into_iter()
                            .collect()
                    };
                    let (gv, cv) = (oi(guard.filter(|_| !guard_always_true[idx])), oi(*counter));
                    let body = region_to_nodes_intern(child, &mut |lv| {
                        builder.intern(local_to_parent[lv as usize], initial, false)
                    });
                    tree_nodes.push(Node::Call {
                        header: Row::new(smallvec::smallvec![tv], gv, cv),
                        body,
                    });
                }
            }
            RegionItem::CallNode { .. } => {}
        }
    }

    let (driver_region, local_sv, driver_order) = if remaining_has_calls {
        let Ok(ir) = lower_tree(&tree_nodes) else {
            return Ok(None);
        };
        if ir.width != builder.slot_to_parent.len() {
            return Ok(None);
        }
        let mut ord = Vec::with_capacity(ir.width);
        stop::collect_node_order(
            &tree_nodes,
            &Default::default(),
            &mut Default::default(),
            &mut ord,
        );
        if ord.len() != ir.width {
            return Ok(None);
        }
        let lsv = if stop_in_auto.is_none() {
            stop_variable
                .and_then(|sv| builder.p2l[sv])
                .and_then(|bs| ord.iter().position(|&x| x == bs))
        } else {
            None
        };
        (ir, lsv, Some(ord))
    } else {
        let lsv = stop_in_auto
            .is_none()
            .then(|| stop_variable.map(|sv| builder.intern(sv as u32, initial, false) as usize))
            .flatten();
        (
            region_from_flat_ops(flat_ops, builder.slot_to_parent.len()),
            lsv,
            None,
        )
    };
    let driver_init: Vec<Nat> = driver_order.as_ref().map_or_else(
        || builder.init.clone(),
        |ord| {
            ord.iter()
                .map(|&s| builder.init[s as usize].clone())
                .collect()
        },
    );
    let slot_to_driver = |bs: usize| {
        driver_order.as_ref().map_or(bs, |ord| {
            ord.iter().position(|&x| x as usize == bs).unwrap()
        })
    };
    let sub_in =
        |l2p: &[u32]| -> Vec<Nat> { l2p.iter().map(|&pv| initial[pv as usize].clone()).collect() };

    let (eff_steps, child_stop_override) = if let Some((sc_idx, child_sv)) = stop_in_auto {
        let StrippedCall(ch, l2p, acc) = stripped_calls[sc_idx];
        let clock = clocks::ClockQuery {
            driver_region: &driver_region,
            driver_init: &driver_init,
            paid_slot: slot_to_driver(acc),
        };
        match clocks::resolve_autonomous_child_stop(
            pool,
            &clock,
            ch,
            &sub_in(l2p),
            child_sv,
            steps,
        )? {
            Some(StopResult::Found(t)) => (t.clone(), Some((StopResult::Found(t), true))),
            Some(StopResult::Never) => (steps.clone(), Some((StopResult::Never, false))),
            Some(StopResult::UpTo(h)) => (steps.clone(), Some((StopResult::UpTo(h), false))),
            None => return Ok(None),
        }
    } else {
        (steps.clone(), None)
    };

    let driver_res =
        match eval_region_with_pool(pool, &driver_region, &driver_init, &eff_steps, local_sv) {
            Ok(res) => res,
            Err(EvalError::Budget(_)) if any_counter_none_shadow => return Ok(None),
            Err(e) => return Err(e),
        };

    let budget = pool.config().bit_budget;
    let mut out = initial.to_vec();
    for (di, val) in driver_res.values.iter().enumerate() {
        let slot = driver_order.as_ref().map_or(di, |ord| ord[di] as usize);
        if let Some(pv) = builder.slot_to_parent[slot] {
            if builder.reused_counter_slots[slot] {
                out[pv as usize].add_assign_owned(val);
                budget.check_value_bits(out[pv as usize].bit_len())?;
            } else {
                out[pv as usize] = val.clone();
            }
        }
    }
    for StrippedCall(ch, l2p, acc) in stripped_calls {
        let total_payments = &driver_res.values[slot_to_driver(acc)];
        if total_payments.is_zero() {
            continue;
        }
        let child_res = eval_call_fast(pool, ch, &sub_in(l2p), total_payments, None)?;
        for (li, &pv) in l2p.iter().enumerate() {
            out[pv as usize] = child_res.values[li].clone();
        }
        check_state_budget(&out, &budget)?;
    }

    let (first_zero, terminated) = if let Some(ov) = child_stop_override {
        ov
    } else if stop_variable.is_some() && local_sv.is_none() {
        (StopResult::Never, false)
    } else {
        (driver_res.first_zero, driver_res.terminated)
    };
    Ok(Some(EvalResult {
        values: out,
        steps: driver_res.steps,
        first_zero,
        terminated,
    }))
}
