//! Exact WCC-combined and hierarchical `Past Age` engine (`compute_past_age_region`),
//! with `ExactFinite(a) × Unknown` depth-capped existential witness verification,
//! exact full-width primordial witness assembly, and `PID 775` / `PID 131` GoE-predecessor rule.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::FxHashSet;

use crate::ir::{CompactOp, RegionIr};
use crate::past::age::{compute_past_age_direct, AgeKind, AgeResult, SPINE_INV_MAX_PREDS};
use crate::past::concrete::{step_ops_nat, InDegreeKind};
use crate::past::hier_past::{
    inv_region_concrete_direct_budgeted, step_region_bounded, CALL_MAX_NODES,
    MAX_PAST_NESTING_DEPTH, STEP_REGION_MAX_INNER_STEPS,
};
use crate::past::region_constraints::{
    all_region_predecessors_guaranteed_goe, try_certify_region_backward_ray, RegionImageConstraints,
};
use crate::past::wcc_past::{
    lift_state, partition_region_static_wccs, partition_units_to_wccs, project_state,
    specialize_flat_read_only_guards, specialize_read_only_guards_region, AtomicUnit, WccComponent,
};

const MAX_CYCLE_PROBE: u64 = 16;
const MAX_K_WITNESS_DEPTH: u64 = 256;
const MAX_FWD_STEP_WITNESS: u64 = 4_096;

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lcm_u64(a: u64, b: u64) -> Option<u64> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    (a / gcd_u64(a, b)).checked_mul(b)
}

fn step_region_once(ir: &RegionIr, state: &mut [Nat]) -> bool {
    if let Some(ops) = ir.flat_ops() {
        let next = step_ops_nat(ops, state);
        state.clone_from_slice(&next);
        true
    } else {
        let mut steps = STEP_REGION_MAX_INNER_STEPS;
        step_region_bounded(ir, state, &mut steps)
    }
}

fn detect_short_forward_cycle(ir: &RegionIr, y: &[Nat]) -> Option<u64> {
    let mut cur = y.to_vec();
    for p in 1..=MAX_CYCLE_PROBE {
        if !step_region_once(ir, &mut cur) {
            return None;
        }
        if cur == y {
            return Some(p);
        }
    }
    None
}

enum KStepCheck {
    Reachable(Vec<Nat>),
    ExactShorter { age: Nat, primordial: Vec<Nat> },
    Unknown,
}

fn has_k_step_predecessor(ir: &RegionIr, y: &[Nat], k: &Nat, max_steps: usize) -> KStepCheck {
    if k.is_zero() {
        return KStepCheck::Reachable(y.to_vec());
    }
    if let Some(p) = detect_short_forward_cycle(ir, y) {
        let (_, rem_nat) = k.div_rem(&Nat::from_u64(p));
        let rem = rem_nat.to_u64().unwrap_or(0);
        let fwd = (p - rem) % p;
        let mut cur = y.to_vec();
        for _ in 0..fwd {
            if !step_region_once(ir, &mut cur) {
                return KStepCheck::Unknown;
            }
        }
        return KStepCheck::Reachable(cur);
    }

    let Some(k_u64) = k.to_u64().filter(|&v| v <= MAX_K_WITNESS_DEPTH) else {
        return KStepCheck::Unknown;
    };

    let mut visited: FxHashSet<Vec<Nat>> = FxHashSet::default();
    visited.insert(y.to_vec());
    let mut frontier = vec![y.to_vec()];
    let (mut budget, mut exhaustive) = (max_steps.max(64), true);
    let mut last_goe: Option<(u64, Vec<Nat>)> = None;

    for d in 0..k_u64 {
        let mut next_frontier = Vec::new();
        for u in &frontier {
            if budget == 0 {
                exhaustive = false;
                break;
            }
            budget -= 1;
            let mut cb = CALL_MAX_NODES;
            let info = inv_region_concrete_direct_budgeted(ir, u, 32, 0, &mut cb).info;
            match info.kind {
                InDegreeKind::GardenOfEden => last_goe = Some((d, u.clone())),
                InDegreeKind::Unknown | InDegreeKind::InfiniteRay | InDegreeKind::Finite => {
                    if info.kind != InDegreeKind::Finite || info.truncated {
                        exhaustive = false;
                    }
                    for p in info.predecessors {
                        if d + 1 == k_u64 {
                            return KStepCheck::Reachable(p);
                        }
                        if visited.insert(p.clone()) {
                            next_frontier.push(p);
                        }
                    }
                }
            }
        }
        if next_frontier.is_empty() {
            if exhaustive {
                if let Some((b, prim)) = last_goe {
                    return KStepCheck::ExactShorter {
                        age: Nat::from_u64(b),
                        primordial: prim,
                    };
                }
            }
            return KStepCheck::Unknown;
        }
        frontier = next_frontier;
    }
    frontier
        .into_iter()
        .next()
        .map_or(KStepCheck::Unknown, KStepCheck::Reachable)
}

fn find_k_step_witness(
    ir: &RegionIr,
    y: &[Nat],
    comp_res: &AgeResult,
    target_k: &Nat,
    cached: Option<Vec<Nat>>,
    max_steps: usize,
) -> Option<Vec<Nat>> {
    if target_k.is_zero() {
        return Some(y.to_vec());
    }
    if cached.is_some() {
        return cached;
    }
    if comp_res.kind == AgeKind::ExactFinite {
        if let (Some(ac), Some(prim)) = (&comp_res.age, &comp_res.primordial) {
            if ac == target_k {
                return Some(prim.clone());
            }
            if let Some(d_u64) = ac
                .sub_checked(target_k)
                .and_then(|d| d.to_u64())
                .filter(|&v| v <= MAX_FWD_STEP_WITNESS)
            {
                let mut cur = prim.clone();
                let mut ok = true;
                for _ in 0..d_u64 {
                    if !step_region_once(ir, &mut cur) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Some(cur);
                }
            }
        }
    }
    match has_k_step_predecessor(ir, y, target_k, max_steps) {
        KStepCheck::Reachable(w) => Some(w),
        _ => None,
    }
}

fn combine_wcc_age(
    y: &[Nat],
    comps: &[WccComponent],
    max_steps: usize,
    mut eval_comp: impl FnMut(&WccComponent, &[Nat], usize) -> AgeResult,
) -> AgeResult {
    if comps.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    if comps.len() == 1 {
        let c = &comps[0];
        let mut res = eval_comp(c, &project_state(y, &c.orig_vars), max_steps);
        if let Some(p) = res.primordial.take() {
            res.primordial = Some(lift_state(y, &c.orig_vars, &p));
        }
        return res;
    }

    let k = comps.len();
    let y_proj: Vec<Vec<Nat>> = comps
        .iter()
        .map(|c| project_state(y, &c.orig_vars))
        .collect();

    for (c, yc) in comps.iter().zip(y_proj.iter()) {
        if RegionImageConstraints::analyze(&c.region).is_guaranteed_goe_state(yc) {
            return AgeResult::goe(y);
        }
    }

    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|&i| {
        (
            comps[i].region.depth,
            comps[i].orig_vars.len(),
            comps[i].orig_vars[0],
        )
    });

    let mut results: Vec<Option<AgeResult>> = (0..k).map(|_| None).collect();
    for &idx in &order {
        let r = eval_comp(&comps[idx], &y_proj[idx], max_steps);
        if r.kind == AgeKind::GardenOfEden {
            return AgeResult::goe(y);
        }
        results[idx] = Some(r);
    }

    let mut results: Vec<AgeResult> = results.into_iter().map(Option::unwrap).collect();
    let total_accel = results
        .iter()
        .fold(Nat::ZERO, |acc, r| acc.add_ref(&r.accelerated_steps));
    let total_spine: u64 = results
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.spine_steps));

    let mut min_finite: Option<(usize, Nat)> = None;
    for (i, r) in results.iter().enumerate() {
        if r.kind == AgeKind::ExactFinite {
            if let Some(a) = &r.age {
                if min_finite.as_ref().is_none_or(|(_, ba)| a < ba) {
                    min_finite = Some((i, a.clone()));
                }
            }
        }
    }

    let Some((mut min_idx, mut min_age)) = min_finite else {
        if results.iter().any(|r| r.kind == AgeKind::Unknown) {
            return AgeResult::terminal(AgeKind::Unknown, None, total_accel, total_spine);
        }
        if results.iter().any(|r| r.kind == AgeKind::InfiniteRay) {
            return AgeResult::terminal(AgeKind::InfiniteRay, None, total_accel, total_spine);
        }
        let period = results
            .iter()
            .try_fold(1u64, |acc, r| lcm_u64(acc, r.cycle_period?));
        return AgeResult::terminal(AgeKind::InfiniteCycle, period, total_accel, total_spine);
    };

    let mut cached_witnesses: Vec<Option<(Nat, Vec<Nat>)>> = vec![None; k];
    for i in 0..k {
        if results[i].kind != AgeKind::Unknown {
            continue;
        }
        match has_k_step_predecessor(&comps[i].region, &y_proj[i], &min_age, max_steps) {
            KStepCheck::Reachable(w) => cached_witnesses[i] = Some((min_age.clone(), w)),
            KStepCheck::ExactShorter { age, primordial } => {
                results[i] = AgeResult::finite(age.clone(), Some(primordial), Nat::ZERO, 0);
                if age < min_age {
                    (min_age, min_idx) = (age, i);
                }
            }
            KStepCheck::Unknown => {
                return AgeResult::terminal(AgeKind::Unknown, None, total_accel, total_spine);
            }
        }
    }

    let Some(prim_min) = results[min_idx].primordial.as_ref() else {
        return AgeResult::terminal(AgeKind::Unknown, None, total_accel, total_spine);
    };
    let mut full_prim = y.to_vec();
    for (&ov, val) in comps[min_idx].orig_vars.iter().zip(prim_min.iter()) {
        full_prim[ov as usize] = val.clone();
    }
    for i in 0..k {
        if i == min_idx {
            continue;
        }
        let cached = cached_witnesses[i]
            .take()
            .and_then(|(dk, w)| (dk == min_age).then_some(w));
        let Some(xi) = find_k_step_witness(
            &comps[i].region,
            &y_proj[i],
            &results[i],
            &min_age,
            cached,
            max_steps,
        ) else {
            return AgeResult::terminal(AgeKind::Unknown, None, total_accel, total_spine);
        };
        for (&ov, val) in comps[i].orig_vars.iter().zip(xi.iter()) {
            full_prim[ov as usize] = val.clone();
        }
    }

    AgeResult::finite(min_age, Some(full_prim), total_accel, total_spine)
}

pub(crate) fn compute_past_age_flat_wcc(
    ops: &[CompactOp],
    width: usize,
    y: &[Nat],
    max_steps: usize,
) -> AgeResult {
    assert_eq!(y.len(), width, "state length must equal program width");
    if ops.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    let spec_ops = specialize_flat_read_only_guards(ops, width, y);
    let active_ops = spec_ops.as_deref().unwrap_or(ops);
    let units: Vec<AtomicUnit> = active_ops
        .iter()
        .copied()
        .filter(|o| o.nsrc > 0)
        .map(AtomicUnit::Op)
        .collect();
    let comps = partition_units_to_wccs(width, units);
    if spec_ops.is_none() && comps.len() == 1 && comps[0].orig_vars.len() == width {
        return compute_past_age_direct(ops, width, y, max_steps);
    }
    combine_wcc_age(y, &comps, max_steps, |c, yc, ms| {
        let flat = c.region.flat_ops().unwrap_or(&[]);
        compute_past_age_direct(flat, c.region.width, yc, ms)
    })
}

fn compute_past_age_region_direct(ir: &RegionIr, y: &[Nat], max_steps: usize) -> AgeResult {
    if let Some(ops) = ir.flat_ops() {
        return compute_past_age_direct(ops, ir.width, y, max_steps);
    }
    if ir.items.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    if ir.depth > MAX_PAST_NESTING_DEPTH {
        return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0);
    }

    let constraints = RegionImageConstraints::analyze(ir);
    if constraints.is_guaranteed_goe_state(y) {
        return AgeResult::goe(y);
    }
    if let Some(p) = detect_short_forward_cycle(ir, y) {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(p), Nat::ZERO, 1);
    }

    let mut cb = CALL_MAX_NODES;
    let first = inv_region_concrete_direct_budgeted(ir, y, SPINE_INV_MAX_PREDS, 0, &mut cb).info;
    match (first.kind, first.truncated) {
        (InDegreeKind::GardenOfEden, _) => return AgeResult::goe(y),
        (InDegreeKind::InfiniteRay, _) | (InDegreeKind::Finite, true) => {
            if first.predecessors.iter().any(|p| p.as_slice() == y) {
                return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
            }
            if all_region_predecessors_guaranteed_goe(ir, &constraints, y) {
                if let Some(p) = first.predecessors.first().cloned() {
                    return AgeResult::finite(Nat::ONE, Some(p), Nat::ZERO, 1);
                }
            }
            if try_certify_region_backward_ray(ir, y, &first.predecessors) {
                return AgeResult::terminal(AgeKind::InfiniteRay, None, Nat::ZERO, 1);
            }
            return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0);
        }
        (InDegreeKind::Unknown, _) => {
            return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0)
        }
        (InDegreeKind::Finite, false) => {}
    }

    let mut visited: FxHashSet<Vec<Nat>> = FxHashSet::default();
    visited.insert(y.to_vec());
    let mut frontier: Vec<Vec<Nat>> = first.predecessors;
    if frontier.iter().any(|p| p.as_slice() == y) {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    let (mut depth, mut spine_steps, mut budget) = (1u64, 1u64, max_steps.max(1));
    let mut best_leaf: Option<(u64, Vec<Nat>)> = frontier.first().cloned().map(|p| (1u64, p));

    while !frontier.is_empty() {
        let mut next_frontier = Vec::new();
        for u in &frontier {
            if budget == 0 {
                return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps);
            }
            budget -= 1;
            if constraints.is_guaranteed_goe_state(u) {
                if best_leaf.as_ref().is_none_or(|(bd, _)| depth >= *bd) {
                    best_leaf = Some((depth, u.clone()));
                }
                continue;
            }
            if let Some(p) = detect_short_forward_cycle(ir, u) {
                return AgeResult::terminal(
                    AgeKind::InfiniteCycle,
                    Some(p),
                    Nat::ZERO,
                    spine_steps,
                );
            }
            let mut cb = CALL_MAX_NODES;
            let info =
                inv_region_concrete_direct_budgeted(ir, u, SPINE_INV_MAX_PREDS, 0, &mut cb).info;
            match (info.kind, info.truncated) {
                (InDegreeKind::GardenOfEden, _) => {
                    if best_leaf.as_ref().is_none_or(|(bd, _)| depth >= *bd) {
                        best_leaf = Some((depth, u.clone()));
                    }
                }
                (InDegreeKind::InfiniteRay, _) | (InDegreeKind::Finite, true) => {
                    if info
                        .predecessors
                        .iter()
                        .any(|p| p.as_slice() == u.as_slice() || visited.contains(p))
                    {
                        return AgeResult::terminal(
                            AgeKind::InfiniteCycle,
                            Some(depth + 1),
                            Nat::ZERO,
                            spine_steps,
                        );
                    }
                    if all_region_predecessors_guaranteed_goe(ir, &constraints, u) {
                        if let Some(p) = info.predecessors.first().cloned() {
                            best_leaf = Some((depth + 1, p));
                            continue;
                        }
                    }
                    if try_certify_region_backward_ray(ir, u, &info.predecessors) {
                        return AgeResult::terminal(
                            AgeKind::InfiniteRay,
                            None,
                            Nat::ZERO,
                            spine_steps,
                        );
                    }
                    return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps);
                }
                (InDegreeKind::Unknown, _) => {
                    return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps);
                }
                (InDegreeKind::Finite, false) => {
                    for p in info.predecessors {
                        if !visited.insert(p.clone()) {
                            return AgeResult::terminal(
                                AgeKind::InfiniteCycle,
                                Some(depth + 1),
                                Nat::ZERO,
                                spine_steps,
                            );
                        }
                        next_frontier.push(p);
                    }
                }
            }
        }
        if next_frontier.is_empty() {
            let (fd, fp) = best_leaf.unwrap_or((depth, y.to_vec()));
            return AgeResult::finite(Nat::from_u64(fd), Some(fp), Nat::ZERO, spine_steps);
        }
        depth += 1;
        spine_steps += 1;
        if best_leaf.as_ref().is_none_or(|(bd, _)| depth >= *bd) {
            best_leaf = next_frontier.first().cloned().map(|p| (depth, p));
        }
        frontier = next_frontier;
    }
    let (fd, fp) = best_leaf.unwrap_or((depth, y.to_vec()));
    AgeResult::finite(Nat::from_u64(fd), Some(fp), Nat::ZERO, spine_steps)
}

/// Compute the exact backward age of concrete state `y` under any `RegionIr` (`depth <= 4`).
#[must_use]
pub fn compute_past_age_region(ir: &RegionIr, y: &[Nat], max_steps: usize) -> AgeResult {
    assert_eq!(y.len(), ir.width, "state length must equal region width");
    if let Some(ops) = ir.flat_ops() {
        return compute_past_age_flat_wcc(ops, ir.width, y, max_steps);
    }
    if ir.items.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    if ir.depth > MAX_PAST_NESTING_DEPTH {
        return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0);
    }

    let spec = specialize_read_only_guards_region(ir, y);
    let active_ir = spec.as_deref().unwrap_or(ir);
    let comps = partition_region_static_wccs(active_ir);
    if spec.is_none() && comps.len() == 1 && comps[0].orig_vars.len() == ir.width {
        return compute_past_age_region_direct(ir, y, max_steps);
    }
    combine_wcc_age(y, &comps, max_steps, |c, yc, ms| {
        compute_past_age_region_direct(&c.region, yc, ms)
    })
}
