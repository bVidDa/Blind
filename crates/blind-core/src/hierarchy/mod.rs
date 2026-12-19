pub mod call_split;
pub mod clock_query;
pub mod clocks;
pub mod compositional_prove;
pub mod countdown_timer;
pub mod dag_split;
mod eval_pass;
pub mod hier_prove;
pub mod hier_slice;
pub mod hoist_eval;
pub mod inductive;
pub mod l1_atlas;
pub mod l1_flatten;
pub mod l1_reduce;
pub mod l1h1_d0;
pub mod l1h1_d0_decidable_lean4;
pub mod l2_alg_loops;
pub mod lift;
pub mod lift_semigroup;
pub mod macro_lower;
pub mod multiloc_prove;
pub mod partial_auto;
pub mod path_expr;
pub mod region_summary;
pub mod siblings;
pub mod stop;
pub mod summary;

pub use compositional_prove::{
    census_depth1_frontier, try_prove_compositional_hier, verify_hier_its_cert, AffineDrainSummary,
    CallSummaryEntry, CallSummaryKind, DeadCallReason, Depth1CensusSummary, DivModSummary,
    HierItsSummaryCert, SingleStepMode,
};
pub use countdown_timer::{is_countdown_timer_closed_l0, try_eval_countdown_timer_closed_l0};
pub use hier_prove::{
    prove_never_region_certificate, region_has_reachable_consumer, region_ops_count,
    region_support_closure, verify_proof_region_certificate,
};
pub use l1_atlas::build_l1_phase_atlas;
pub use l1_flatten::{flatten_l1_to_l0, FlattenedL1};
pub use l1_reduce::{
    emit_lean4_call_peel, emit_lean4_l1_reduce, emit_lean4_level_reduce, peel_call_pass1,
    reduce_l1_to_l0, reduce_level_bottom_up, CallPeelReduction, L1ReduceRegime, L1Reduction,
    LevelReduction,
};
pub use l2_alg_loops::{
    analyze_l2_alg_plan, try_eval_l2_alg_loop, try_step_l2_call_item, L2AlgKind, L2AlgPlan,
};
pub use multiloc_prove::{
    lower_l1_to_multiloc_its, try_prove_hier_multiloc, verify_hier_multiloc_cert, HierMultiLocCert,
    LoweredHierMultiLoc,
};

use blind_bigint::{BitBudget, Nat};
use blind_ir::{decompose_region, CompactOp, RegionDecomposition, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};
pub(crate) use eval_pass::{region_to_nodes_intern, remap_sorted_op, DriverBuilder};

/// Zero-heap stack check: returns `true` iff a flat delta region with `width <= 4` splits
/// into `>= 2` disjoint weakly-connected components over its written variables.
#[inline]
fn has_disjoint_wcc_small(ops: &[CompactOp], width: usize) -> bool {
    if !(2..=4).contains(&width) || ops.len() < 2 {
        return false;
    }
    let mut written = 0u8;
    for op in ops {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            if (v as usize) < width {
                written |= 1u8 << v;
            }
        }
    }
    if written.count_ones() < 2 {
        return false;
    }
    let mut parent = [0u8, 1, 2, 3];
    let find = |p: &mut [u8; 4], mut x: u8| -> u8 {
        while p[x as usize] != x {
            p[x as usize] = p[p[x as usize] as usize];
            x = p[x as usize];
        }
        x
    };
    for op in ops {
        let mut first: Option<u8> = None;
        for &v in op
            .src_slice()
            .iter()
            .chain(op.target_slice())
            .chain(op.guard_slice())
        {
            let vu = v as usize;
            if vu < width && ((written >> vu) & 1) != 0 {
                let vb = vu as u8;
                if let Some(f) = first {
                    let (ra, rb) = (find(&mut parent, f), find(&mut parent, vb));
                    if ra != rb {
                        parent[rb as usize] = ra;
                    }
                } else {
                    first = Some(vb);
                }
            }
        }
    }
    let mut root_mask = 0u8;
    for v in 0..width {
        if ((written >> v) & 1) != 0 {
            root_mask |= 1u8 << find(&mut parent, v as u8);
        }
    }
    root_mask.count_ones() >= 2
}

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
        // Keep the small-region solver and its reusable plans for long runs,
        // except when a small delta region splits into >= 2 disjoint WCCs.
        if region.width <= 4
            && !short
            && !(region.has_deltas && has_disjoint_wcc_small(ops, region.width))
        {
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
    } else if region.flat_ops().is_some_and(|ops| ops.len() <= 4) {
        if pool.is_singleton_decomp(&region.ir_hash) {
            eval_single_component(pool, region, initial, steps, stop_variable)
        } else {
            let decomp = decompose_region(region);
            if decomp.parts.len() <= 1 && decomp.write_only_sinks.is_empty() {
                pool.mark_singleton_decomp(&region.ir_hash);
                eval_single_component(pool, region, initial, steps, stop_variable)
            } else {
                pool.register_canonical_decomp(&region.ir_hash, &decomp);
                eval_decomposed::<false>(pool, &decomp, initial, steps, stop_variable, &budget)
            }
        }
    } else if let Some(decomp) = pool.get_or_decompose(region) {
        eval_decomposed::<false>(pool, &decomp, initial, steps, stop_variable, &budget)
    } else if let Some(r) =
        dag_split::try_eval_dag_split(pool, region, initial, steps, stop_variable)?
    {
        Ok(r)
    } else {
        eval_single_component(pool, region, initial, steps, stop_variable)
    };
    stop::finish_with_stop_guards(pool, region, initial, steps, stop_variable, res)
}

/// Evaluate a decomposed component part WITHOUT re-entering `get_or_decompose`
/// (write-only sinks return `Some(decomp)` with `parts.len() == 1`, which would recurse forever).
fn eval_component_part(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<EvalResult, EvalError> {
    if let Some(r) = hoist_eval::run(pool, region, initial, steps, stop_variable)? {
        return Ok(r);
    }
    if let Some(r) = dag_split::try_eval_dag_split(pool, region, initial, steps, stop_variable)? {
        return Ok(r);
    }
    eval_single_component(pool, region, initial, steps, stop_variable)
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
                        eval_component_part(pool, &part.region, &sub_in, steps, Some(local_sv))?;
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
                eval_component_part(pool, &part.region, &sub_in, &actual_steps, None)?.values;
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
    if region.has_calls && !steps.is_zero() {
        if let Some(res) =
            l2_alg_loops::try_eval_l2_alg_loop(pool, region, initial, steps, stop_variable)?
        {
            return Ok(res);
        }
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
        if let Some(res) = l1h1_d0::try_eval_l1h1_d0(pool, region, initial, steps, stop_variable)? {
            return Ok(res);
        }
        if let Some(res) =
            inductive::feedback::early_split(pool, region, initial, steps, stop_variable, &budget)?
        {
            return Ok(res);
        }
        if let Some(res) =
            eval_pass::try_eval_autonomous_calls(pool, region, initial, steps, stop_variable)?
        {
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
        if let Some(res) = countdown_timer::try_eval_countdown_timer_closed_l0(
            pool,
            region,
            initial,
            steps,
            stop_variable,
        )? {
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

fn eval_idempotent_tree(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    passes: &Nat,
    guard_local: Option<usize>,
    k: usize,
) -> Result<EvalResult, EvalError> {
    let budget = pool.config().bit_budget;
    let mut st = sub_in.to_vec();
    let cap = (k as u64).min(passes.to_u64().unwrap_or(k as u64));
    for t in 1..=cap {
        step_region_with_pool(pool, child, &mut st)?;
        check_state_budget(&st, &budget)?;
        if guard_local.is_some_and(|gl| st[gl].is_zero()) {
            let done = Nat::from_u64(t);
            return Ok(EvalResult {
                values: st,
                steps: done.clone(),
                first_zero: StopResult::Found(done),
                terminated: true,
            });
        }
    }
    let first_zero = if guard_local.is_some() && passes < &Nat::from_u64(k as u64) {
        StopResult::UpTo(passes.clone())
    } else {
        StopResult::Never
    };
    Ok(EvalResult {
        values: st,
        steps: passes.clone(),
        first_zero,
        terminated: false,
    })
}

fn replay_guard_before_budget(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    passes: &Nat,
    gl: usize,
) -> Result<Option<EvalResult>, EvalError> {
    let budget = pool.config().bit_budget;
    let mut st = sub_in.to_vec();
    let cap = passes.to_u64().map_or(1024, |p| p.min(1024));
    for t in 1..=cap {
        step_region_with_pool(pool, child, &mut st)?;
        check_state_budget(&st, &budget)?;
        if st[gl].is_zero() {
            let done = Nat::from_u64(t);
            return Ok(Some(EvalResult {
                values: st,
                steps: done.clone(),
                first_zero: StopResult::Found(done),
                terminated: true,
            }));
        }
    }
    Ok(None)
}

#[inline]
pub(crate) fn eval_call_fast(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    passes: &Nat,
    guard_local: Option<usize>,
) -> Result<EvalResult, EvalError> {
    if guard_local.is_some_and(|gl| sub_in[gl].is_zero()) {
        return Ok(zero_found(sub_in));
    }
    if passes.is_zero() {
        return Ok(EvalResult {
            values: sub_in.to_vec(),
            steps: Nat::ZERO,
            first_zero: guard_local.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO)),
            terminated: false,
        });
    }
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
        let res = eval_flat_cached(pool, child, ops, sub_in, passes, guard_local);
        if let (Err(EvalError::Budget(_)), Some(gl)) = (&res, guard_local) {
            if let Some(early) = replay_guard_before_budget(pool, child, sub_in, passes, gl)? {
                return Ok(early);
            }
        }
        return res;
    }

    let summary = region_summary::get_or_build_region_summary(pool, child);
    let mut eff_passes = passes.clone();
    let mut eff_guard = guard_local;
    let mut known_stop: Option<StopResult> = None;

    // Enforce strict STOP-before-Budget using `guard_safe_min_k` and summary support metadata.
    if let Some(gl) = guard_local {
        if !child.ports.consumes().contains(&(gl as u32)) {
            eff_guard = None;
            known_stop = Some(StopResult::Never);
        } else if !summary.is_guard_local_safe(child, gl, passes) {
            if let Some(sh) = summary.support.flat_support_hash {
                if gl < 64 && ((summary.support.d0_exact_mask >> gl) & 1) != 0 {
                    if let Some(mut sg) = pool.get_support(&sh).cloned() {
                        let mask = sub_in
                            .iter()
                            .enumerate()
                            .take(64)
                            .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i));
                        match sg.first_zero(&crate::d0::MaskKey::from_u64(mask), gl) {
                            StopResult::Never => {
                                eff_guard = None;
                                known_stop = Some(StopResult::Never);
                            }
                            StopResult::Found(z) if &z <= passes => {
                                eff_passes = z.clone();
                                eff_guard = None;
                                known_stop = Some(StopResult::Found(z));
                            }
                            StopResult::Found(_) => {
                                eff_guard = None;
                                known_stop = Some(StopResult::UpTo(passes.clone()));
                            }
                            StopResult::UpTo(_) => {}
                        }
                    }
                }
            } else if let Some(orb) = region_summary::build_support_orbit(pool, child, sub_in, gl) {
                if let Some(z_idx) = orb.zeros.iter().position(|&z| z) {
                    let z = Nat::from_u64(z_idx as u64);
                    if &z <= passes {
                        eff_passes = z.clone();
                        eff_guard = None;
                        known_stop = Some(StopResult::Found(z));
                    } else {
                        eff_guard = None;
                        known_stop = Some(StopResult::UpTo(passes.clone()));
                    }
                } else {
                    eff_guard = None;
                    known_stop = Some(StopResult::Never);
                }
            } else if passes.to_u64().is_none_or(|p| p > 8) {
                if let Some(sr) = stop::first_support_zero(pool, child, sub_in, passes, gl) {
                    match sr {
                        StopResult::Never => {
                            eff_guard = None;
                            known_stop = Some(StopResult::Never);
                        }
                        StopResult::Found(z) if &z <= passes => {
                            eff_passes = z.clone();
                            eff_guard = None;
                            known_stop = Some(StopResult::Found(z));
                        }
                        StopResult::Found(_) => {
                            eff_guard = None;
                            known_stop = Some(StopResult::UpTo(passes.clone()));
                        }
                        StopResult::UpTo(_) => {}
                    }
                }
            }
        }
    }
    // Dispatch on bottom-up `ChildEvalPlan`.
    let raw_res = match &summary.child_eval_plan {
        region_summary::ChildEvalPlan::Idempotent { k, .. } => {
            eval_idempotent_tree(pool, child, sub_in, &eff_passes, eff_guard, *k)
        }
        region_summary::ChildEvalPlan::L2Alg => {
            if let Some(res) =
                l2_alg_loops::try_eval_l2_alg_loop(pool, child, sub_in, &eff_passes, eff_guard)?
            {
                Ok(res)
            } else {
                eval_region_with_pool(pool, child, sub_in, &eff_passes, eff_guard)
            }
        }
        region_summary::ChildEvalPlan::L1H1D0(plan) => {
            let budget = pool.config().bit_budget;
            if let Some(res) = l1h1_d0::outer_exec::try_eval_l1h1_d0_with_plan(
                plan,
                sub_in,
                &eff_passes,
                eff_guard,
                &budget,
            )? {
                Ok(res)
            } else {
                eval_region_with_pool(pool, child, sub_in, &eff_passes, eff_guard)
            }
        }
        region_summary::ChildEvalPlan::CountdownClosed => {
            if let Some(res) = countdown_timer::try_eval_countdown_timer_closed_l0(
                pool,
                child,
                sub_in,
                &eff_passes,
                eff_guard,
            )? {
                Ok(res)
            } else {
                eval_region_with_pool(pool, child, sub_in, &eff_passes, eff_guard)
            }
        }
        _ => {
            if let Some(res) =
                l2_alg_loops::try_eval_l2_alg_loop(pool, child, sub_in, &eff_passes, eff_guard)?
            {
                Ok(res)
            } else if let Some(res) =
                l1h1_d0::try_eval_l1h1_d0(pool, child, sub_in, &eff_passes, eff_guard)?
            {
                Ok(res)
            } else if let Some(res) =
                partial_auto::try_eval_idempotent_call(pool, child, sub_in, &eff_passes, eff_guard)?
            {
                Ok(res)
            } else {
                eval_region_with_pool(pool, child, sub_in, &eff_passes, eff_guard)
            }
        }
    };

    let mut res = match raw_res {
        Ok(r) => r,
        Err(EvalError::Budget(e)) => {
            if let Some(gl) = eff_guard {
                if let Some(early) =
                    replay_guard_before_budget(pool, child, sub_in, &eff_passes, gl)?
                {
                    return Ok(early);
                }
            }
            return Err(EvalError::Budget(e));
        }
        Err(e) => return Err(e),
    };
    if let Some(ks) = known_stop {
        res.terminated = matches!(ks, StopResult::Found(_));
        res.first_zero = ks;
    }
    Ok(res)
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
                if child.has_calls
                    && l2_alg_loops::try_step_l2_call_item(
                        pool,
                        *timer,
                        *guard,
                        *counter,
                        child,
                        local_to_parent,
                        state,
                    )?
                {
                    continue;
                }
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
