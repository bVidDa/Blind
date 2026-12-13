//! Hierarchical backward pre-image engine (`inv_region_concrete`) for `RegionIr`.
//!
//! Extends flat `inv_prog_concrete` to nested `CALL` regions up to
//! [`MAX_PAST_NESTING_DEPTH`] (`depth = 1..=4`) under exact TIPL `CALL` semantics,
//! soundly returning `InDegreeKind::Unknown` whenever `depth > 4` or shared node
//! budgets are exceeded.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::FxHashSet;

use crate::ir::{RegionIr, RegionItem};
use crate::past::concrete::{
    inv_prog_concrete, is_conservative_ops, step_ops_nat_in_place, InDegreeKind, PastCellInfo,
};
use crate::past::hier_past_call::{add_scaled, inv_call_node, push_unique, try_extract_flat_ray};

/// Maximum `CALL` nesting depth supported by [`inv_region_concrete`].
pub const MAX_PAST_NESTING_DEPTH: usize = 4;

pub(crate) const CALL_MAX_DEPTH: u64 = 64;
pub(crate) const CALL_MAX_NODES: usize = 512;
pub(crate) const CALL_MAX_CYCLE_CHECK: usize = 64;
pub(crate) const STEP_REGION_MAX_INNER_STEPS: usize = 256;
const ITEM_COMPOSE_MAX_INTERMEDIATE: usize = 256;

/// Returns `true` iff `ir` contains any pure sink op or any `CallNode` without a counter target.
pub(crate) fn region_has_sink_op(ir: &RegionIr) -> bool {
    ir.items.iter().any(|item| match item {
        RegionItem::FlatBlock(ops) => !is_conservative_ops(ops),
        RegionItem::CallNode { counter, child, .. } => {
            counter.is_none() || region_has_sink_op(child)
        }
    })
}

pub(crate) fn unknown_info(has_sink_op: bool, predecessors: Vec<Vec<Nat>>) -> PastCellInfo {
    PastCellInfo {
        kind: InDegreeKind::Unknown,
        exact_count: None,
        truncated: true,
        predecessors,
        has_sink_op,
    }
}

/// Optional ray certificate describing an infinite family `base + m * dir` (`m >= start_m`)
/// of valid predecessors of a single `RegionItem` or `RegionIr`.
#[derive(Debug, Clone)]
pub(crate) struct RayWitness {
    pub base: Vec<Nat>,
    pub dir: Vec<Nat>,
    pub start_m: u64,
}

#[derive(Debug, Clone)]
pub(crate) struct ItemInvResult {
    pub info: PastCellInfo,
    pub ray: Option<RayWitness>,
}

/// Returns `true` iff variable `var` is read or written by any item in `items`.
fn items_mention_var(items: &[RegionItem], var: u32) -> bool {
    for item in items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op.src_slice().contains(&var)
                        || op.guard_slice().contains(&var)
                        || op.target_slice().contains(&var)
                    {
                        return true;
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                local_to_parent,
                ..
            } => {
                if *timer == var
                    || *guard == Some(var)
                    || *counter == Some(var)
                    || local_to_parent.contains(&var)
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns `true` iff local variable `local_var` is written by `ir`.
pub(crate) fn region_writes_var(ir: &RegionIr, local_var: u32) -> bool {
    ir.ports.writes().contains(&local_var)
}

/// Bounded exact forward step of any `RegionIr` for fast cycle/fixed-point detection.
/// Returns `false` if any `CALL` timer does not fit in `u64` or inner step budget is exhausted.
pub(crate) fn step_region_bounded(
    ir: &RegionIr,
    state: &mut [Nat],
    steps_left: &mut usize,
) -> bool {
    if let Some(ops) = ir.flat_ops() {
        step_ops_nat_in_place(ops, state);
        return true;
    }
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => step_ops_nat_in_place(ops, state),
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let t = *timer as usize;
                let g_opt = guard.map(|v| v as usize);
                let c_opt = counter.map(|v| v as usize);
                let Some(budget) = state[t].to_u64() else {
                    return false;
                };
                if budget == 0 || g_opt.is_some_and(|g| state[g].is_zero()) {
                    continue;
                }
                let mut completed = 0u64;
                let mut local = vec![Nat::ZERO; child.width];
                while completed < budget && g_opt.is_none_or(|g| !state[g].is_zero()) {
                    if *steps_left == 0 {
                        return false;
                    }
                    *steps_left -= 1;
                    for (i, &pv) in local_to_parent.iter().enumerate() {
                        local[i] = state[pv as usize].clone();
                    }
                    if !step_region_bounded(child, &mut local, steps_left) {
                        return false;
                    }
                    for (i, &pv) in local_to_parent.iter().enumerate() {
                        state[pv as usize] = local[i].clone();
                    }
                    completed += 1;
                }
                let comp_nat = Nat::from_u64(completed);
                let Some(rem_t) = state[t].sub_checked(&comp_nat) else {
                    return false;
                };
                state[t] = rem_t;
                if let Some(c) = c_opt {
                    state[c].add_assign_ref(&comp_nat);
                }
            }
        }
    }
    true
}

fn inv_single_item(
    item: &RegionItem,
    parent_width: usize,
    y: &[Nat],
    max_preds: usize,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    match item {
        RegionItem::FlatBlock(ops) => {
            let info = inv_prog_concrete(ops, parent_width, y, max_preds);
            let ray = if info.kind == InDegreeKind::InfiniteRay {
                try_extract_flat_ray(ops, parent_width, y, &info.predecessors, None).map(
                    |(base, dir)| RayWitness {
                        base,
                        dir,
                        start_m: 0,
                    },
                )
            } else {
                None
            };
            ItemInvResult { info, ray }
        }
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => inv_call_node(
            *timer,
            *guard,
            *counter,
            child,
            local_to_parent,
            parent_width,
            y,
            max_preds,
            depth,
            budget,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn probe_prefix_samples(
    prefix: &[RegionItem],
    idx: usize,
    width: usize,
    samples: &[Vec<Nat>],
    max_preds: usize,
    has_sink_op: bool,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    let mut preds = Vec::with_capacity(max_preds.min(16));
    let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
    for z in samples.iter().take(16) {
        if *budget == 0 {
            break;
        }
        let need = max_preds.saturating_sub(preds.len()).max(1);
        let sub = inv_items_rec(prefix, idx - 1, width, z, need, has_sink_op, depth, budget);
        for p in sub.info.predecessors {
            if preds.len() < max_preds {
                push_unique(&mut preds, &mut seen, p);
            }
        }
        if sub.info.kind == InDegreeKind::InfiniteRay {
            return ItemInvResult {
                info: PastCellInfo {
                    kind: InDegreeKind::InfiniteRay,
                    exact_count: None,
                    truncated: true,
                    predecessors: preds,
                    has_sink_op,
                },
                ray: sub.ray,
            };
        }
    }
    ItemInvResult {
        info: unknown_info(has_sink_op, preds),
        ray: None,
    }
}

/// Invert `items[0..=idx]` backwards at target state `y` under shared nesting/node budgets.
#[allow(clippy::too_many_arguments)]
fn inv_items_rec(
    items: &[RegionItem],
    idx: usize,
    width: usize,
    y: &[Nat],
    max_preds: usize,
    has_sink_op: bool,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    if idx == 0 {
        let mut res = inv_single_item(&items[0], width, y, max_preds, depth, budget);
        res.info.has_sink_op = has_sink_op;
        return res;
    }

    if *budget == 0 {
        return ItemInvResult {
            info: unknown_info(has_sink_op, Vec::new()),
            ray: None,
        };
    }

    let suffix_res = inv_single_item(
        &items[idx],
        width,
        y,
        ITEM_COMPOSE_MAX_INTERMEDIATE,
        depth,
        budget,
    );
    let prefix = &items[..idx];

    match suffix_res.info.kind {
        InDegreeKind::GardenOfEden => ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::GardenOfEden,
                exact_count: Some(0),
                truncated: false,
                predecessors: Vec::new(),
                has_sink_op,
            },
            ray: None,
        },
        InDegreeKind::Finite if !suffix_res.info.truncated => {
            let mut preds = Vec::with_capacity(max_preds.min(16));
            let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
            let mut exact_count: Option<u64> = Some(0);
            let mut truncated = false;
            let mut saw_unknown = false;

            for z in &suffix_res.info.predecessors {
                if *budget == 0 {
                    saw_unknown = true;
                    break;
                }
                let need = max_preds.saturating_sub(preds.len()).max(1);
                let sub =
                    inv_items_rec(prefix, idx - 1, width, z, need, has_sink_op, depth, budget);
                match sub.info.kind {
                    InDegreeKind::GardenOfEden => {}
                    InDegreeKind::InfiniteRay => {
                        for p in sub.info.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            }
                        }
                        return ItemInvResult {
                            info: PastCellInfo {
                                kind: InDegreeKind::InfiniteRay,
                                exact_count: None,
                                truncated: true,
                                predecessors: preds,
                                has_sink_op,
                            },
                            ray: sub.ray,
                        };
                    }
                    InDegreeKind::Unknown => {
                        saw_unknown = true;
                        for p in sub.info.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            }
                        }
                    }
                    InDegreeKind::Finite => {
                        exact_count = match (exact_count, sub.info.exact_count) {
                            (Some(a), Some(b)) => a.checked_add(b),
                            _ => None,
                        };
                        truncated |= sub.info.truncated;
                        for p in sub.info.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            } else {
                                truncated = true;
                            }
                        }
                    }
                }
            }

            if saw_unknown {
                return ItemInvResult {
                    info: unknown_info(has_sink_op, preds),
                    ray: None,
                };
            }
            let kind = if exact_count == Some(0) && preds.is_empty() && !truncated {
                InDegreeKind::GardenOfEden
            } else {
                InDegreeKind::Finite
            };
            ItemInvResult {
                info: PastCellInfo {
                    kind,
                    exact_count,
                    truncated,
                    predecessors: preds,
                    has_sink_op,
                },
                ray: None,
            }
        }
        InDegreeKind::InfiniteRay => {
            if let Some(ray) = &suffix_res.ray {
                let ray_independent = ray
                    .dir
                    .iter()
                    .enumerate()
                    .all(|(v, dv)| dv.is_zero() || !items_mention_var(prefix, v as u32));
                if ray_independent {
                    let probe_z = add_scaled(&ray.base, &ray.dir, ray.start_m);
                    let sub = inv_items_rec(
                        prefix,
                        idx - 1,
                        width,
                        &probe_z,
                        1,
                        has_sink_op,
                        depth,
                        budget,
                    );
                    if let Some(x0) = sub.info.predecessors.first() {
                        let mut preds = Vec::with_capacity(max_preds.min(16));
                        let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
                        for m in 0..max_preds as u64 {
                            push_unique(&mut preds, &mut seen, add_scaled(x0, &ray.dir, m));
                        }
                        return ItemInvResult {
                            info: PastCellInfo {
                                kind: InDegreeKind::InfiniteRay,
                                exact_count: None,
                                truncated: true,
                                predecessors: preds,
                                has_sink_op,
                            },
                            ray: Some(RayWitness {
                                base: x0.clone(),
                                dir: ray.dir.clone(),
                                start_m: 0,
                            }),
                        };
                    }
                }
            }
            probe_prefix_samples(
                prefix,
                idx,
                width,
                &suffix_res.info.predecessors,
                max_preds,
                has_sink_op,
                depth,
                budget,
            )
        }
        InDegreeKind::Finite | InDegreeKind::Unknown => probe_prefix_samples(
            prefix,
            idx,
            width,
            &suffix_res.info.predecessors,
            max_preds,
            has_sink_op,
            depth,
            budget,
        ),
    }
}

pub(crate) fn inv_region_concrete_budgeted(
    ir: &RegionIr,
    y: &[Nat],
    max_preds: usize,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    assert_eq!(y.len(), ir.width, "state length must equal region width");

    if let Some(ops) = ir.flat_ops() {
        let info = inv_prog_concrete(ops, ir.width, y, max_preds);
        let ray = if info.kind == InDegreeKind::InfiniteRay {
            try_extract_flat_ray(ops, ir.width, y, &info.predecessors, None).map(|(base, dir)| {
                RayWitness {
                    base,
                    dir,
                    start_m: 0,
                }
            })
        } else {
            None
        };
        return ItemInvResult { info, ray };
    }

    let has_sink_op = region_has_sink_op(ir);
    if ir.items.is_empty() {
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::Finite,
                exact_count: Some(1),
                truncated: max_preds == 0,
                predecessors: if max_preds > 0 {
                    vec![y.to_vec()]
                } else {
                    Vec::new()
                },
                has_sink_op: false,
            },
            ray: None,
        };
    }

    if depth >= MAX_PAST_NESTING_DEPTH || depth + ir.depth > MAX_PAST_NESTING_DEPTH {
        return ItemInvResult {
            info: unknown_info(has_sink_op, Vec::new()),
            ray: None,
        };
    }

    inv_items_rec(
        &ir.items,
        ir.items.len() - 1,
        ir.width,
        y,
        max_preds,
        has_sink_op,
        depth,
        budget,
    )
}

/// Exact 1-pass concrete backward pre-image `R^{-1}(y)` for any `RegionIr`.
///
/// - Flat regions (`ir.flat_ops()`) delegate directly to [`inv_prog_concrete`].
/// - Nested `CALL` regions (`ir.depth <= MAX_PAST_NESTING_DEPTH`, i.e. `depth = 1..=4`) invert
///   exact TIPL `CALL` semantics recursively under a shared node budget (`512` nodes).
/// - Deeper regions (`ir.depth > 4`) or budget-exceeded searches soundly return
///   [`InDegreeKind::Unknown`] (never falsely reporting `GardenOfEden` or `Finite`).
#[must_use]
pub fn inv_region_concrete(ir: &RegionIr, y: &[Nat], max_preds: usize) -> PastCellInfo {
    let mut budget = CALL_MAX_NODES;
    inv_region_concrete_budgeted(ir, y, max_preds, 0, &mut budget).info
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_tree;
    use blind_codec::{decode, Limits, Node, Row};
    use std::sync::Arc;

    fn nats(xs: &[u64]) -> Vec<Nat> {
        xs.iter().copied().map(Nat::from_u64).collect()
    }

    fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
        Row {
            sources: s.into(),
            guards: g.into(),
            targets: t.into(),
        }
    }

    fn verify_preds_forward(ir: &RegionIr, y: &[Nat], info: &PastCellInfo) {
        for p in &info.predecessors {
            let mut st = p.clone();
            let mut steps = 1024;
            assert!(step_region_bounded(ir, &mut st, &mut steps));
            assert_eq!(st, y, "forward mismatch for predecessor {p:?}");
        }
    }

    #[test]
    fn canonical_depth2_pids_415_to_418_exact_past() {
        let limits = Limits::default();

        // CAN PID 415: depth 2, width 3, at [0,0,0] -> InfiniteRay
        let ir415 = lower_tree(&decode(&Nat::from_u64(415), &limits, None).unwrap()).unwrap();
        assert_eq!(ir415.depth, 2);
        let r415 = inv_region_concrete(&ir415, &nats(&[0, 0, 0]), 6);
        assert_eq!(r415.kind, InDegreeKind::InfiniteRay);
        assert!(r415.predecessors.len() >= 2);
        verify_preds_forward(&ir415, &nats(&[0, 0, 0]), &r415);

        // CAN PID 416: depth 2
        let ir416 = lower_tree(&decode(&Nat::from_u64(416), &limits, None).unwrap()).unwrap();
        assert_eq!(ir416.depth, 2);
        let z416 = vec![Nat::ZERO; ir416.width];
        let r416 = inv_region_concrete(&ir416, &z416, 6);
        assert_ne!(r416.kind, InDegreeKind::Unknown);
        verify_preds_forward(&ir416, &z416, &r416);

        // CAN PID 417: depth 2, width 4, at [0,0,0,0] -> Finite(1)
        let ir417 = lower_tree(&decode(&Nat::from_u64(417), &limits, None).unwrap()).unwrap();
        assert_eq!(ir417.depth, 2);
        let r417 = inv_region_concrete(&ir417, &nats(&[0, 0, 0, 0]), 6);
        assert_eq!(r417.kind, InDegreeKind::Finite);
        assert_eq!(r417.exact_count, Some(1));
        verify_preds_forward(&ir417, &nats(&[0, 0, 0, 0]), &r417);

        // CAN PID 418: depth 2, width 5, at [0,0,0,0,0] -> Finite(1)
        let ir418 = lower_tree(&decode(&Nat::from_u64(418), &limits, None).unwrap()).unwrap();
        assert_eq!(ir418.depth, 2);
        let r418 = inv_region_concrete(&ir418, &nats(&[0, 0, 0, 0, 0]), 6);
        assert_eq!(r418.kind, InDegreeKind::Finite);
        assert_eq!(r418.exact_count, Some(1));
        verify_preds_forward(&ir418, &nats(&[0, 0, 0, 0, 0]), &r418);
    }

    #[test]
    fn nested_call_depth3_depth4_exact_and_depth5_unknown() {
        let mk_nested = |depth: usize| -> Arc<RegionIr> {
            let mut body = vec![Node::Ordinary(mk_row(&[depth as u32], &[], &[]))];
            for d in (0..depth).rev() {
                body = vec![Node::Call {
                    header: mk_row(&[d as u32], &[], &[]),
                    body,
                }];
            }
            lower_tree(&body).unwrap()
        };

        for d in 2..=4 {
            let ir = mk_nested(d);
            assert_eq!(ir.depth, d);
            let z = vec![Nat::ZERO; d + 1];
            let res = inv_region_concrete(&ir, &z, 6);
            assert_eq!(res.kind, InDegreeKind::InfiniteRay, "depth {d} at zero");
            verify_preds_forward(&ir, &z, &res);

            let mut goe = vec![Nat::ZERO; d + 1];
            goe[0] = Nat::ONE;
            let res_goe = inv_region_concrete(&ir, &goe, 6);
            assert_eq!(res_goe.kind, InDegreeKind::GardenOfEden, "depth {d} GoE");
        }

        let ir5 = mk_nested(5);
        assert_eq!(ir5.depth, 5);
        let res5 = inv_region_concrete(&ir5, &vec![Nat::ZERO; 6], 6);
        assert_eq!(res5.kind, InDegreeKind::Unknown);
        assert_eq!(res5.exact_count, None);
    }
}
