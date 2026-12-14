//! Safe executor for cross-level `L1`/`L2`/`L3` hoisted and Mazurkiewicz-fused `RegionIr` plans.
//!
//! Zero floats, `wasm32`-clean, preserving exact `STOP` and `BitBudget` semantics.

use std::sync::Arc;

use blind_bigint::Nat;
use blind_ir::{
    analyze_hoist_plan, verify_hoist_soundness, HoistPlan, HoistedBlock, LevelTimerLaw, RegionIr,
    RegionItem, TripLaw,
};

use crate::hierarchy::{eval_call_fast, eval_region_with_pool};
use crate::literal::check_state_budget;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// Entry hook from `eval_region_with_pool`: gated to `region.depth >= 1 && steps > 8`,
/// using `Pool`'s in-memory `hoist_plans` cache so warm calls pay O(1) lookup overhead
/// and never preempt already macro-lowerable regions with shadow-tracked plans.
pub(crate) fn run(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if region.depth < 1
        || !region.has_calls
        || steps.to_u64().is_some_and(|t| t <= 8)
        || initial.len() != region.width
        || stop_var.is_some_and(|sv| sv >= region.width || initial[sv].is_zero())
    {
        return Ok(None);
    }
    let cached = if let Some(entry) = pool.hoist_plans.get(&region.ir_hash) {
        entry.clone()
    } else {
        let computed = if crate::hierarchy::macro_lower::is_macro_lowerable(region)
            || crate::hierarchy::l2_alg_loops::has_l2_alg_plan(region)
        {
            None
        } else {
            let plan = analyze_hoist_plan(region);
            if plan.transformed && verify_hoist_soundness(region, &plan) {
                Some(Arc::new(plan))
            } else {
                None
            }
        };
        pool.hoist_plans.insert(region.ir_hash, computed.clone());
        computed
    };
    let Some(plan) = cached else {
        return Ok(None);
    };
    eval_with_plan(pool, region, &plan, initial, steps, stop_var)
}

/// Evaluate `region` by applying a verified `HoistPlan` (cross-boundary sibling fusion
/// and loop-invariant disjoint child hoisting). Returns `Ok(None)` cleanly whenever no
/// transform applies or when a fallback preserves exact `STOP`/`BitBudget` semantics.
pub fn eval_hoisted_hierarchy(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || steps.is_zero() || initial.len() != region.width {
        return Ok(None);
    }
    if stop_var.is_some_and(|sv| sv >= region.width || initial[sv].is_zero()) {
        return Ok(None);
    }

    let plan = analyze_hoist_plan(region);
    if !plan.transformed || !verify_hoist_soundness(region, &plan) {
        return Ok(None);
    }
    eval_with_plan(pool, region, &plan, initial, steps, stop_var)
}

fn eval_with_plan(
    pool: &mut Pool,
    region: &RegionIr,
    plan: &HoistPlan,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if plan.hoisted.is_empty() {
        if plan.residual_region.ir_hash == region.ir_hash {
            return Ok(None);
        }
        return Ok(Some(eval_region_with_pool(
            pool,
            &plan.residual_region,
            initial,
            steps,
            stop_var,
        )?));
    }

    let budget = pool.config().bit_budget;
    let has_shadow = plan.residual_width > region.width;
    let mut res_init = initial.to_vec();
    res_init.resize(plan.residual_width, Nat::ZERO);

    let hb_stop_owner = stop_var.and_then(|sv| {
        plan.hoisted.iter().enumerate().find_map(|(hi, hb)| {
            hb.local_to_root
                .iter()
                .position(|&rv| rv as usize == sv)
                .map(|lsv| (hi, lsv))
        })
    });

    if let Some((hi, lsv)) = hb_stop_owner {
        let Some((actual_steps, first_zero, terminated, cached_vals)) =
            resolve_hoisted_stop(pool, &plan.hoisted[hi], initial, steps, lsv)?
        else {
            return Ok(None);
        };
        let res_eval = match eval_region_with_pool(
            pool,
            &plan.residual_region,
            &res_init,
            &actual_steps,
            None,
        ) {
            Ok(r) => r,
            Err(EvalError::Budget(_)) if has_shadow => return Ok(None),
            Err(e) => return Err(e),
        };
        let mut out = res_eval.values[..region.width].to_vec();
        for (idx, hb) in plan.hoisted.iter().enumerate() {
            let vals = if idx == hi {
                if let Some(cv) = cached_vals.clone() {
                    cv
                } else {
                    eval_one_hoisted(pool, hb, initial, &actual_steps, &res_eval.values)?
                }
            } else {
                eval_one_hoisted(pool, hb, initial, &actual_steps, &res_eval.values)?
            };
            scatter_values(&mut out, &hb.local_to_root, &vals);
        }
        check_state_budget(&out, &budget)?;
        return Ok(Some(EvalResult {
            values: out,
            steps: actual_steps,
            first_zero,
            terminated,
        }));
    }

    // `stop_var` is either None or owned by `residual_region` (or untouched).
    let res_eval =
        match eval_region_with_pool(pool, &plan.residual_region, &res_init, steps, stop_var) {
            Ok(r) => r,
            Err(EvalError::Budget(_)) if has_shadow => return Ok(None),
            Err(e) => return Err(e),
        };
    let actual_steps = res_eval.steps.clone();
    let mut out = res_eval.values[..region.width].to_vec();
    for hb in &plan.hoisted {
        let vals = eval_one_hoisted(pool, hb, initial, &actual_steps, &res_eval.values)?;
        scatter_values(&mut out, &hb.local_to_root, &vals);
    }
    check_state_budget(&out, &budget)?;
    Ok(Some(EvalResult {
        values: out,
        steps: actual_steps,
        first_zero: res_eval.first_zero,
        terminated: res_eval.terminated,
    }))
}

fn gather_inputs(l2r: &[u32], initial: &[Nat]) -> Vec<Nat> {
    l2r.iter().map(|&rv| initial[rv as usize].clone()).collect()
}

fn scatter_values(out: &mut [Nat], l2r: &[u32], vals: &[Nat]) {
    for (&rv, val) in l2r.iter().zip(vals.iter()) {
        out[rv as usize] = val.clone();
    }
}

fn eval_one_hoisted(
    pool: &mut Pool,
    hb: &HoistedBlock,
    initial: &[Nat],
    actual_steps: &Nat,
    residual_values: &[Nat],
) -> Result<Vec<Nat>, EvalError> {
    let sub_in = gather_inputs(&hb.local_to_root, initial);
    let trips = match &hb.trip_law {
        TripLaw::StaticChain(laws) => eval_static_chain(laws, actual_steps, initial),
        TripLaw::ShadowTracked { acc_var } => residual_values[*acc_var as usize].clone(),
    };
    if trips.is_zero() {
        return Ok(sub_in);
    }
    Ok(eval_call_fast(pool, &hb.region, &sub_in, &trips, None)?.values)
}

/// Exact closed-form total trip count for a `StaticChain` over `outer_steps` passes.
fn eval_static_chain(laws: &[LevelTimerLaw], outer_steps: &Nat, init: &[Nat]) -> Nat {
    let mut cur = outer_steps.clone();
    for law in laws {
        if cur.is_zero() {
            return Nat::ZERO;
        }
        cur = match *law {
            LevelTimerLaw::OneShot { timer_root } => init[timer_root as usize].clone(),
            LevelTimerLaw::ReloadBefore {
                timer_root,
                counter_root,
            } => cur.mul_ref(&init[timer_root as usize].add_ref(&init[counter_root as usize])),
            LevelTimerLaw::ReloadAfter {
                timer_root,
                counter_root,
            } => {
                let t = &init[timer_root as usize];
                let c = &init[counter_root as usize];
                if c.is_zero() {
                    cur.mul_ref(t)
                } else {
                    let km1 = cur.sub_u64_checked(1).unwrap();
                    cur.mul_ref(t).add_ref(&km1.mul_ref(c))
                }
            }
        };
    }
    cur
}

/// Constant per-outer-pass trip rate `B` whenever every outer pass executes the hoisted
/// block exactly `B` times (`total_trips(k) == k * B`).
fn constant_step_rate(laws: &[LevelTimerLaw], init: &[Nat]) -> Option<Nat> {
    let mut rate = Nat::ONE;
    for law in laws {
        let factor = match *law {
            LevelTimerLaw::ReloadAfter {
                timer_root,
                counter_root,
            } => {
                if !init[counter_root as usize].is_zero() {
                    return None;
                }
                init[timer_root as usize].clone()
            }
            LevelTimerLaw::ReloadBefore {
                timer_root,
                counter_root,
            } => init[timer_root as usize].add_ref(&init[counter_root as usize]),
            LevelTimerLaw::OneShot { .. } => return None,
        };
        rate = rate.mul_ref(&factor);
    }
    Some(rate)
}

fn var_targeted_anywhere(region: &RegionIr, v: u32) -> bool {
    region.items.iter().any(|it| match it {
        RegionItem::FlatBlock(ops) => ops.iter().any(|o| o.target_slice().contains(&v)),
        RegionItem::CallNode {
            counter,
            child,
            local_to_parent: l2p,
            ..
        } => {
            *counter == Some(v)
                || l2p
                    .iter()
                    .enumerate()
                    .any(|(li, &pv)| pv == v && var_targeted_anywhere(child, li as u32))
        }
    })
}

type HoistStopOutcome = (Nat, StopResult, bool, Option<Vec<Nat>>);

fn resolve_hoisted_stop(
    pool: &mut Pool,
    hb: &HoistedBlock,
    initial: &[Nat],
    steps: &Nat,
    local_sv: usize,
) -> Result<Option<HoistStopOutcome>, EvalError> {
    let sub_in = gather_inputs(&hb.local_to_root, initial);
    if !hb.region.ports.consumes().contains(&(local_sv as u32)) {
        return Ok(Some((steps.clone(), StopResult::Never, false, None)));
    }
    let TripLaw::StaticChain(laws) = &hb.trip_law else {
        return Ok(None);
    };
    if let Some(rate) = constant_step_rate(laws, initial) {
        if rate.is_zero() {
            return Ok(Some((
                steps.clone(),
                StopResult::Never,
                false,
                Some(sub_in),
            )));
        }
        let total = steps.mul_ref(&rate);
        let probe = eval_call_fast(pool, &hb.region, &sub_in, &total, Some(local_sv))?;
        return match probe.first_zero {
            StopResult::Never => Ok(Some((
                steps.clone(),
                StopResult::Never,
                false,
                Some(probe.values),
            ))),
            StopResult::UpTo(u) if u == total => Ok(Some((
                steps.clone(),
                StopResult::UpTo(steps.clone()),
                false,
                Some(probe.values),
            ))),
            StopResult::Found(d) if !d.is_zero() => {
                let (q, rem) = d.div_rem(&rate);
                if rem.is_zero() {
                    Ok(Some((
                        q.clone(),
                        StopResult::Found(q),
                        true,
                        Some(probe.values),
                    )))
                } else if !var_targeted_anywhere(&hb.region, local_sv as u32) {
                    let k = q.add_u64(1);
                    let full = eval_call_fast(pool, &hb.region, &sub_in, &k.mul_ref(&rate), None)?;
                    Ok(Some((
                        k.clone(),
                        StopResult::Found(k),
                        true,
                        Some(full.values),
                    )))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        };
    }
    if let [LevelTimerLaw::OneShot { timer_root }] = laws.as_slice() {
        let b = &initial[*timer_root as usize];
        if b.is_zero() {
            return Ok(Some((
                steps.clone(),
                StopResult::Never,
                false,
                Some(sub_in),
            )));
        }
        let after1 = eval_call_fast(pool, &hb.region, &sub_in, b, None)?;
        if after1.values[local_sv].is_zero() {
            return Ok(Some((
                Nat::ONE,
                StopResult::Found(Nat::ONE),
                true,
                Some(after1.values),
            )));
        }
        return Ok(Some((
            steps.clone(),
            StopResult::Never,
            false,
            Some(after1.values),
        )));
    }
    Ok(None)
}
