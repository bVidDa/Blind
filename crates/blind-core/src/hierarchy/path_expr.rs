//! Algebraic path-expression bottom-up peeling for hybrid-WCC and nested `CallNode` hierarchies (L7a).
//!
//! Empirical analysis of `GeneralHierarchical` residuals in 32-bit (99% `depth = 1`, hybrid
//! `GuardFlowD0 (+) IdempotentL0` call bodies) and 64-bit (44% `depth = 2..4` nested `CALL`
//! chains) shows that peeling **private `k`-state-idempotent WCCs** bottom-up collapses
//! empty-body `CALL(timer | guard | counter)[]` into exact flat ops `(timer | guard | counter)`
//! and exposes the coupled `PureD0` / `GuardFlowD0` / `AutonomousCalls` core directly to `Pool`.

use std::sync::Arc;

use blind_bigint::Nat;
use blind_ir::{prune_dead_at_cut, CompactOp, Hasher128, PortSignature, RegionIr, RegionItem};

use crate::hierarchy::call_split::{certify_state_idempotent_bound, split_flat_call_wccs};
use crate::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use crate::hierarchy::macro_lower::is_macro_lowerable;
use crate::hierarchy::partial_auto::{
    is_finite_prefix_controller_region, is_idempotent_call_region, is_partial_auto_extractable,
};
use crate::hierarchy::step_region_with_pool;
use crate::literal::step_ops_nat;
use crate::pool::hier_aux::DISPATCH_NO_PATH_EXPR;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// A single private `k`-state-idempotent WCC peeled from a `CallNode` body.
#[derive(Clone, Debug)]
pub struct PeeledWcc {
    /// Parent-coordinate variables belonging exclusively to this WCC.
    pub parent_vars: Vec<u32>,
    /// Exact state-idempotence bound `k in 1..=3` (`F^{k+1}(x) = F^k(x)`).
    pub k_bound: u8,
    /// Guard/timer header variables (in parent coords) of the enclosing call chain
    /// that must be simultaneously positive for this WCC to execute a body step.
    pub chain_timers: Vec<u32>,
    pub chain_guards: Vec<u32>,
    /// Original ops of the peeled WCC in parent coordinates.
    pub parent_ops: Vec<CompactOp>,
}

/// Result of bottom-up hybrid-WCC peeling on a hierarchical `RegionIr`.
#[derive(Clone, Debug)]
pub struct PathExprPlan {
    pub core_region: RegionIr,
    pub peeled_wccs: Vec<PeeledWcc>,
    /// Mask of parent variables belonging to any peeled WCC (`width <= 128`).
    pub peeled_var_mask: u128,
}

fn mark_op_vars(op: &CompactOp, map: &[u32], counts: &mut [u32]) {
    for &v in op
        .src_slice()
        .iter()
        .chain(op.guard_slice())
        .chain(op.target_slice())
    {
        let pv = map[v as usize] as usize;
        if pv < counts.len() {
            counts[pv] = counts[pv].saturating_add(1);
        }
    }
}

/// Count how many distinct top-level / nested sites reference each parent variable
/// outside the interior of each `CallNode`. Specifically, records for every parent variable
/// whether it is referenced in any flat op or any `CallNode` header across the tree.
fn collect_var_occurrence_sites(
    region: &RegionIr,
    map: &[u32],
    header_or_flat_mask: &mut [bool],
    call_body_owner: &mut [Option<usize>],
    call_id_counter: &mut usize,
) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &v in op
                        .src_slice()
                        .iter()
                        .chain(op.guard_slice())
                        .chain(op.target_slice())
                    {
                        header_or_flat_mask[map[v as usize] as usize] = true;
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                header_or_flat_mask[map[*timer as usize] as usize] = true;
                if let Some(g) = *guard {
                    header_or_flat_mask[map[g as usize] as usize] = true;
                }
                if let Some(c) = *counter {
                    header_or_flat_mask[map[c as usize] as usize] = true;
                }
                let cid = *call_id_counter;
                *call_id_counter += 1;
                let cmap: Vec<u32> = local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                if let Some(ops) = child.flat_ops() {
                    for op in ops {
                        for &v in op
                            .src_slice()
                            .iter()
                            .chain(op.guard_slice())
                            .chain(op.target_slice())
                        {
                            let pv = cmap[v as usize] as usize;
                            match call_body_owner[pv] {
                                None => call_body_owner[pv] = Some(cid),
                                Some(prev) if prev != cid => {
                                    // Shared across two distinct CallNode bodies -> not private!
                                    header_or_flat_mask[pv] = true;
                                }
                                Some(_) => {}
                            }
                        }
                    }
                } else {
                    collect_var_occurrence_sites(
                        child,
                        &cmap,
                        header_or_flat_mask,
                        call_body_owner,
                        call_id_counter,
                    );
                }
            }
        }
    }
}

fn rebuild_region(width: usize, items: Vec<RegionItem>) -> RegionIr {
    let mut coalesced: Vec<RegionItem> = Vec::with_capacity(items.len());
    for it in items {
        match it {
            RegionItem::FlatBlock(ops) if ops.is_empty() => {}
            RegionItem::FlatBlock(ops) => {
                if let Some(RegionItem::FlatBlock(prev)) = coalesced.last_mut() {
                    prev.extend(ops);
                } else {
                    coalesced.push(RegionItem::FlatBlock(ops));
                }
            }
            other => coalesced.push(other),
        }
    }
    let has_calls = coalesced
        .iter()
        .any(|it| matches!(it, RegionItem::CallNode { .. }));
    let depth = coalesced
        .iter()
        .map(|it| match it {
            RegionItem::FlatBlock(_) => 0,
            RegionItem::CallNode { child, .. } => child.depth + 1,
        })
        .max()
        .unwrap_or(0);
    let mut has_deltas = false;
    let mut has_guards = false;
    let ports = PortSignature::from_items(width, &coalesced);
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-ir-peel-v1");
    h.write_u64(width as u64);
    h.write_u64(depth as u64);
    h.write_u64(coalesced.len() as u64);
    for it in &coalesced {
        match it {
            RegionItem::FlatBlock(ops) => {
                h.write_u8(1);
                h.write_u64(ops.len() as u64);
                for op in ops {
                    has_deltas |= op.is_delta();
                    has_guards |= op.nguard > 0;
                    h.write_u8(op.nsrc);
                    h.write_u8(op.nguard);
                    h.write_u8(op.ntarget);
                    for &v in op.src_slice() {
                        h.write_u32(v);
                    }
                    for &v in op.guard_slice() {
                        h.write_u32(v);
                    }
                    for &v in op.target_slice() {
                        h.write_u32(v);
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                has_deltas |= child.has_deltas;
                has_guards |= child.has_guards || guard.is_some();
                h.write_u8(2);
                h.write_u32(*timer);
                h.write_u32(guard.unwrap_or(u32::MAX));
                h.write_u32(counter.unwrap_or(u32::MAX));
                h.write_bytes(&child.ir_hash.0);
                h.write_u64(local_to_parent.len() as u64);
                for &v in local_to_parent {
                    h.write_u32(v);
                }
            }
        }
    }
    let ir_hash = h.finish();
    RegionIr {
        width,
        depth,
        has_deltas,
        has_guards,
        has_calls,
        ports,
        items: coalesced,
        ir_hash,
    }
}

fn remap_op_to_parent(op: &CompactOp, map: &[u32]) -> CompactOp {
    let mut s = [0u32; 2];
    let mut g = [0u32; 2];
    let mut t = [0u32; 2];
    for (i, &v) in op.src_slice().iter().enumerate() {
        s[i] = map[v as usize];
    }
    for (i, &v) in op.guard_slice().iter().enumerate() {
        g[i] = map[v as usize];
    }
    for (i, &v) in op.target_slice().iter().enumerate() {
        t[i] = map[v as usize];
    }
    CompactOp {
        sources: s,
        guards: g,
        targets: t,
        nsrc: op.nsrc,
        nguard: op.nguard,
        ntarget: op.ntarget,
    }
}

fn compact_child_and_l2p(child: &RegionIr, old_l2p: &[u32]) -> (RegionIr, Vec<u32>) {
    let mut old_to_new: Vec<Option<u32>> = vec![None; child.width];
    let mut new_l2p: Vec<u32> = Vec::new();
    let intern = |lv: u32, old_to_new: &mut [Option<u32>], new_l2p: &mut Vec<u32>| -> u32 {
        if let Some(nv) = old_to_new[lv as usize] {
            nv
        } else {
            let nv = new_l2p.len() as u32;
            old_to_new[lv as usize] = Some(nv);
            new_l2p.push(old_l2p[lv as usize]);
            nv
        }
    };
    let mut items = Vec::with_capacity(child.items.len());
    for it in &child.items {
        match it {
            RegionItem::FlatBlock(ops) => {
                let mut nops = Vec::with_capacity(ops.len());
                for op in ops {
                    let mut s = [0u32; 2];
                    let mut g = [0u32; 2];
                    let mut t = [0u32; 2];
                    for (i, &v) in op.src_slice().iter().enumerate() {
                        s[i] = intern(v, &mut old_to_new, &mut new_l2p);
                    }
                    for (i, &v) in op.guard_slice().iter().enumerate() {
                        g[i] = intern(v, &mut old_to_new, &mut new_l2p);
                    }
                    for (i, &v) in op.target_slice().iter().enumerate() {
                        t[i] = intern(v, &mut old_to_new, &mut new_l2p);
                    }
                    nops.push(CompactOp {
                        sources: s,
                        guards: g,
                        targets: t,
                        nsrc: op.nsrc,
                        nguard: op.nguard,
                        ntarget: op.ntarget,
                    });
                }
                items.push(RegionItem::FlatBlock(nops));
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child: gc,
                local_to_parent: gl2p,
            } => {
                let nt = intern(*timer, &mut old_to_new, &mut new_l2p);
                let ng = guard.map(|v| intern(v, &mut old_to_new, &mut new_l2p));
                let nc = counter.map(|v| intern(v, &mut old_to_new, &mut new_l2p));
                let ngl2p: Vec<u32> = gl2p
                    .iter()
                    .map(|&v| intern(v, &mut old_to_new, &mut new_l2p))
                    .collect();
                items.push(RegionItem::CallNode {
                    timer: nt,
                    guard: ng,
                    counter: nc,
                    child: Arc::clone(gc),
                    local_to_parent: ngl2p,
                });
            }
        }
    }
    (rebuild_region(new_l2p.len(), items), new_l2p)
}

#[allow(clippy::too_many_arguments)]
fn peel_recursive(
    region: &RegionIr,
    map: &[u32],
    header_or_flat_mask: &[bool],
    chain_timers: &mut Vec<u32>,
    chain_guards: &mut Vec<u32>,
    peeled: &mut Vec<PeeledWcc>,
) -> (RegionIr, bool) {
    let mut changed = false;
    let mut new_items = Vec::with_capacity(region.items.len());
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => new_items.push(RegionItem::FlatBlock(ops.clone())),
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let p_timer = map[*timer as usize];
                let p_guard = guard.map(|g| map[g as usize]);
                chain_timers.push(p_timer);
                if let Some(pg) = p_guard {
                    chain_guards.push(pg);
                }
                let cmap: Vec<u32> = local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                let (cur_child, child_changed) = if child.has_calls {
                    peel_recursive(
                        child,
                        &cmap,
                        header_or_flat_mask,
                        chain_timers,
                        chain_guards,
                        peeled,
                    )
                } else {
                    ((**child).clone(), false)
                };
                if child_changed {
                    changed = true;
                }

                // If the (possibly simplified) child is flat, split into WCCs and peel private
                // k-state-idempotent WCCs.
                if let Some(flat_ops) = cur_child.flat_ops() {
                    let pruned = prune_dead_at_cut(flat_ops, cur_child.width);
                    let (wccs, _) = split_flat_call_wccs(&pruned, cur_child.width, None);
                    let mut kept_ops: Vec<CompactOp> = Vec::new();
                    let mut peeled_here = false;
                    for wcc_ops in wccs {
                        let mut pvars: Vec<u32> = Vec::new();
                        let mut lvars: Vec<u32> = Vec::new();
                        let mut private = true;
                        for op in &wcc_ops {
                            for &lv in op
                                .src_slice()
                                .iter()
                                .chain(op.guard_slice())
                                .chain(op.target_slice())
                            {
                                let pv = cmap[lv as usize];
                                if header_or_flat_mask[pv as usize] {
                                    private = false;
                                    break;
                                }
                                if !pvars.contains(&pv) {
                                    pvars.push(pv);
                                }
                                if !lvars.contains(&lv) {
                                    lvars.push(lv);
                                }
                            }
                            if !private {
                                break;
                            }
                        }
                        if private && !pvars.is_empty() && lvars.len() <= 10 {
                            lvars.sort_unstable();
                            let compact_ops: Vec<CompactOp> = wcc_ops
                                .iter()
                                .map(|op| {
                                    let idx = |v: u32| lvars.binary_search(&v).unwrap() as u32;
                                    let mut s = [0u32; 2];
                                    let mut g = [0u32; 2];
                                    let mut t = [0u32; 2];
                                    for (i, &v) in op.src_slice().iter().enumerate() {
                                        s[i] = idx(v);
                                    }
                                    for (i, &v) in op.guard_slice().iter().enumerate() {
                                        g[i] = idx(v);
                                    }
                                    for (i, &v) in op.target_slice().iter().enumerate() {
                                        t[i] = idx(v);
                                    }
                                    CompactOp {
                                        sources: s,
                                        guards: g,
                                        targets: t,
                                        nsrc: op.nsrc,
                                        nguard: op.nguard,
                                        ntarget: op.ntarget,
                                    }
                                })
                                .collect();
                            let compact_vars: Vec<u32> = (0..lvars.len() as u32).collect();
                            let wsink = vec![false; lvars.len()];
                            if let Some(mb) = certify_state_idempotent_bound(
                                &compact_ops,
                                &compact_vars,
                                &wsink,
                                None,
                                usize::MAX,
                            ) {
                                if mb.full && mb.passes <= 3 {
                                    let pops: Vec<CompactOp> = wcc_ops
                                        .iter()
                                        .map(|op| remap_op_to_parent(op, &cmap))
                                        .collect();
                                    pvars.sort_unstable();
                                    peeled.push(PeeledWcc {
                                        parent_vars: pvars,
                                        k_bound: mb.passes as u8,
                                        chain_timers: chain_timers.clone(),
                                        chain_guards: chain_guards.clone(),
                                        parent_ops: pops,
                                    });
                                    peeled_here = true;
                                    changed = true;
                                    continue;
                                }
                            }
                        }
                        kept_ops.extend(wcc_ops);
                    }

                    if kept_ops.is_empty() {
                        // Exact identity: CALL(timer | guard | counter)[] == (timer | guard | counter)!
                        let g_slice: &[u32] = match guard {
                            Some(g) => std::slice::from_ref(g),
                            None => &[],
                        };
                        let t_slice: &[u32] = match counter {
                            Some(c) => std::slice::from_ref(c),
                            None => &[],
                        };
                        new_items.push(RegionItem::FlatBlock(vec![CompactOp::from_slices(
                            &[*timer],
                            g_slice,
                            t_slice,
                        )]));
                        changed = true;
                    } else if peeled_here || child_changed {
                        let raw_child =
                            rebuild_region(cur_child.width, vec![RegionItem::FlatBlock(kept_ops)]);
                        let (next_child, next_l2p) =
                            compact_child_and_l2p(&raw_child, local_to_parent);
                        new_items.push(RegionItem::CallNode {
                            timer: *timer,
                            guard: *guard,
                            counter: *counter,
                            child: Arc::new(next_child),
                            local_to_parent: next_l2p,
                        });
                    } else {
                        new_items.push(item.clone());
                    }
                } else if child_changed {
                    let (next_child, next_l2p) = compact_child_and_l2p(&cur_child, local_to_parent);
                    new_items.push(RegionItem::CallNode {
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        child: Arc::new(next_child),
                        local_to_parent: next_l2p,
                    });
                } else {
                    new_items.push(item.clone());
                }

                chain_timers.pop();
                if p_guard.is_some() {
                    chain_guards.pop();
                }
            }
        }
    }
    let out = if changed {
        rebuild_region(region.width, new_items)
    } else {
        region.clone()
    };
    (out, changed)
}

/// Attempt bottom-up hybrid-WCC peeling on `region`.
#[must_use]
pub fn peel_hybrid_wcc_region(region: &RegionIr) -> Option<PathExprPlan> {
    if !region.has_calls || region.width == 0 || region.width > 128 {
        return None;
    }
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let mut header_or_flat = vec![false; region.width];
    let mut call_body_owner = vec![None; region.width];
    let mut cid_counter = 0usize;
    collect_var_occurrence_sites(
        region,
        &id_map,
        &mut header_or_flat,
        &mut call_body_owner,
        &mut cid_counter,
    );
    let mut timers = Vec::new();
    let mut guards = Vec::new();
    let mut peeled = Vec::new();
    let (core_region, changed) = peel_recursive(
        region,
        &id_map,
        &header_or_flat,
        &mut timers,
        &mut guards,
        &mut peeled,
    );
    if !changed || peeled.is_empty() {
        return None;
    }
    let mut mask = 0u128;
    for wcc in &peeled {
        for &v in &wcc.parent_vars {
            mask |= 1u128 << v;
        }
    }
    let _ = mark_op_vars;
    Some(PathExprPlan {
        core_region,
        peeled_wccs: peeled,
        peeled_var_mask: mask,
    })
}

/// Fast static classifier predicate: `true` iff bottom-up hybrid-WCC peeling strictly resolves
/// `region` into flat L0/D0 or a covered hierarchical sub-engine!
#[must_use]
pub fn is_path_expr_peelable(region: &RegionIr) -> bool {
    let Some(plan) = peel_hybrid_wcc_region(region) else {
        return false;
    };
    let core = &plan.core_region;
    if !core.has_calls {
        return true;
    }
    classify_hierarchy_kind(core) != HierarchyClass::GeneralHierarchical
        || is_macro_lowerable(core)
        || is_partial_auto_extractable(core)
        || is_idempotent_call_region(core)
        || is_finite_prefix_controller_region(core)
}

/// Evaluate `region` via bottom-up hybrid-WCC path-expression peeling when all peeled private
/// `k`-idempotent WCCs either saturate within `<= 4` probe passes or are provably dead.
pub fn try_eval_path_expr(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || region.width == 0 || region.width > 128 {
        return Ok(None);
    }
    if steps.to_u64().is_some_and(|t| t <= 4)
        || (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_PATH_EXPR) != 0
    {
        return Ok(None);
    }
    let Some(plan) = peel_hybrid_wcc_region(region) else {
        pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_PATH_EXPR);
        return Ok(None);
    };
    if let Some(sv) = stop_variable {
        if ((plan.peeled_var_mask >> sv) & 1) != 0 {
            return Ok(None);
        }
    }

    // Run up to 4 literal passes via `step_region_with_pool` while checking whether every
    // peeled WCC has already converged to its `k`-idempotent fixed point (by verifying
    // `F_wcc(cur) == cur` — an exact algebraic fixed-point check on the peeled WCC!).
    let mut state = initial.to_vec();
    let probe_limit = steps.to_u64().map_or(4, |t| t.min(4));
    let mut done = 0u64;
    let mut all_saturated = false;
    for s in 1..=probe_limit {
        step_region_with_pool(pool, region, &mut state)?;
        done = s;
        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(Some(EvalResult {
                values: state,
                steps: Nat::from_u64(done),
                first_zero: StopResult::Found(Nat::from_u64(done)),
                terminated: true,
            }));
        }
        // Check if every peeled WCC is ALREADY at a fixed point of one more application of its ops!
        // Because each peeled WCC is disjoint from the rest of the program, once `F_wcc(state) == state`,
        // ANY future number `b >= 0` of executions of that WCC leaves its variables 100% unchanged!
        let mut sat = true;
        for wcc in &plan.peeled_wccs {
            let mut test = state.clone();
            step_ops_nat(&wcc.parent_ops, &mut test);
            if wcc
                .parent_vars
                .iter()
                .any(|&v| test[v as usize] != state[v as usize])
            {
                sat = false;
                break;
            }
        }
        if sat {
            all_saturated = true;
            break;
        }
    }

    if !all_saturated {
        // Also check if every unsaturated WCC has a strictly read-only zero timer or guard
        // in `core_region` (so its call chain can NEVER fire!).
        let mut provably_dead = true;
        for wcc in &plan.peeled_wccs {
            let mut test = state.clone();
            step_ops_nat(&wcc.parent_ops, &mut test);
            let already_fp = wcc
                .parent_vars
                .iter()
                .all(|&v| test[v as usize] == state[v as usize]);
            if already_fp {
                continue;
            }
            let dead_guard = wcc
                .chain_timers
                .iter()
                .chain(wcc.chain_guards.iter())
                .any(|&v| {
                    state[v as usize].is_zero() && !plan.core_region.ports.writes().contains(&v)
                });
            if !dead_guard {
                provably_dead = false;
                break;
            }
        }
        if !provably_dead {
            return Ok(None);
        }
    }

    let rem = steps.sub_u64_checked(done).unwrap_or(Nat::ZERO);
    if rem.is_zero() {
        return Ok(Some(EvalResult {
            values: state,
            steps: Nat::from_u64(done),
            first_zero: if stop_variable.is_some() {
                StopResult::UpTo(Nat::from_u64(done))
            } else {
                StopResult::Never
            },
            terminated: false,
        }));
    }

    // All peeled WCCs are provably frozen for the remaining `rem` steps: evaluate `core_region`!
    let core_res = pool.evaluate(&plan.core_region, &state, &rem, stop_variable)?;
    let mut out = core_res.values;
    for wcc in &plan.peeled_wccs {
        for &v in &wcc.parent_vars {
            out[v as usize] = state[v as usize].clone();
        }
    }
    let total_steps = core_res.steps.add_u64(done);
    let fz = match core_res.first_zero {
        StopResult::Found(t) => StopResult::Found(t.add_u64(done)),
        StopResult::UpTo(t) => StopResult::UpTo(t.add_u64(done)),
        StopResult::Never => StopResult::Never,
    };
    Ok(Some(EvalResult {
        values: out,
        steps: total_steps,
        first_zero: fz,
        terminated: core_res.terminated,
    }))
}
