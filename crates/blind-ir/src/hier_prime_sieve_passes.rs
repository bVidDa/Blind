use std::sync::Arc;

use smallvec::SmallVec;

use crate::ir::{CompactOp, RegionIr, RegionItem};
use crate::mazurkiewicz::build_region_from_items;
use crate::prime_sieve::{drop_targets_matching, map_and_sort_op};

use super::prime_normalize_region;

const MAX_CLAUSE_RANK: usize = 4;

#[derive(Clone)]
pub(super) enum HierUnit {
    Op(CompactOp),
    Call {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        child: Arc<RegionIr>,
        child_hash: [u8; 16],
        local_to_parent: Vec<u32>,
    },
}

impl HierUnit {
    pub(super) fn to_region_item(&self) -> RegionItem {
        match self {
            Self::Op(op) => RegionItem::FlatBlock(vec![*op]),
            Self::Call {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
                ..
            } => RegionItem::CallNode {
                timer: *timer,
                guard: *guard,
                counter: *counter,
                child: Arc::clone(child),
                local_to_parent: local_to_parent.clone(),
            },
        }
    }
}

type SmallClause = SmallVec<[u32; MAX_CLAUSE_RANK]>;

fn make_clause(vars: &[u32]) -> Option<SmallClause> {
    let mut cl = SmallClause::new();
    for &v in vars {
        if !cl.contains(&v) {
            if cl.len() == MAX_CLAUSE_RANK {
                return None;
            }
            cl.push(v);
        }
    }
    cl.sort_unstable();
    Some(cl)
}

#[inline]
fn clause_subset_of(cl: &[u32], req: &[u32]) -> bool {
    cl.iter().all(|v| req.contains(v))
}

fn collapse_empty_call(timer: u32, guard: Option<u32>, counter: Option<u32>) -> CompactOp {
    let g_sl: &[u32] = guard.as_slice();
    let c_sl: &[u32] = counter.as_slice();
    map_and_sort_op(&CompactOp::from_slices(&[timer], g_sl, c_sl), |v| v)
}

fn may_write_under_zeros(ir: &RegionIr, z_ind: &[bool], written: &mut [bool]) {
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op.nsrc == 0 {
                        continue;
                    }
                    let dead = op.src_slice().iter().any(|&s| z_ind[s as usize])
                        || op.guard_slice().iter().any(|&g| z_ind[g as usize]);
                    if !dead {
                        for &t in op.target_slice() {
                            written[t as usize] = true;
                        }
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
                if z_ind[*timer as usize] || guard.is_some_and(|g| z_ind[g as usize]) {
                    continue;
                }
                if let Some(c) = counter {
                    written[*c as usize] = true;
                }
                for lv in child.ports.writes() {
                    written[local_to_parent[lv as usize] as usize] = true;
                }
            }
        }
    }
}

/// Compute the greatest inductive subset `Z_ind ⊆ { lv : parent_zeros[l2p[lv]] }`
/// preserved by 1 pass of `child`.
fn greatest_inductive_zero_subset(
    child: &RegionIr,
    local_to_parent: &[u32],
    parent_zeros: &[bool],
) -> Vec<bool> {
    let mut z_ind: Vec<bool> = local_to_parent
        .iter()
        .map(|&pv| parent_zeros.get(pv as usize).copied().unwrap_or(false))
        .collect();
    let mut written = vec![false; child.width];
    loop {
        written.fill(false);
        may_write_under_zeros(child, &z_ind, &mut written);
        let mut changed = false;
        for lv in 0..child.width {
            if z_ind[lv] && written[lv] {
                z_ind[lv] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    z_ind
}

fn prune_region_under_inductive_zeros(ir: &RegionIr, z_ind: &[bool]) -> (Arc<RegionIr>, usize) {
    let mut new_items: Vec<RegionItem> = Vec::with_capacity(ir.items.len());
    let mut removed = 0usize;
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let mut kept = Vec::with_capacity(ops.len());
                for &op in ops {
                    let dead = op.nsrc == 0
                        || op.src_slice().iter().any(|&s| z_ind[s as usize])
                        || op.guard_slice().iter().any(|&g| z_ind[g as usize]);
                    if dead {
                        removed += 1;
                    } else {
                        kept.push(op);
                    }
                }
                if !kept.is_empty() {
                    if let Some(RegionItem::FlatBlock(prev)) = new_items.last_mut() {
                        prev.extend(kept);
                    } else {
                        new_items.push(RegionItem::FlatBlock(kept));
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
                if z_ind[*timer as usize] || guard.is_some_and(|g| z_ind[g as usize]) {
                    removed += 1;
                    continue;
                }
                let sub_z = greatest_inductive_zero_subset(child, local_to_parent, z_ind);
                let (new_child, sub_rem) = if sub_z.iter().any(|&b| b) {
                    prune_region_under_inductive_zeros(child, &sub_z)
                } else {
                    (Arc::clone(child), 0)
                };
                removed += sub_rem;
                if new_child.items.is_empty() {
                    removed += 1;
                    let flat = collapse_empty_call(*timer, *guard, *counter);
                    if let Some(RegionItem::FlatBlock(prev)) = new_items.last_mut() {
                        prev.push(flat);
                    } else {
                        new_items.push(RegionItem::FlatBlock(vec![flat]));
                    }
                } else {
                    new_items.push(RegionItem::CallNode {
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        child: new_child,
                        local_to_parent: local_to_parent.clone(),
                    });
                }
            }
        }
    }
    (build_region_from_items(ir.width, new_items), removed)
}

pub(super) fn explode_items(items: &[RegionItem]) -> Vec<HierUnit> {
    let mut units = Vec::new();
    for item in items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    units.push(HierUnit::Op(map_and_sort_op(&op, |v| v)));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => units.push(HierUnit::Call {
                timer: *timer,
                guard: *guard,
                counter: *counter,
                child: Arc::clone(child),
                child_hash: [0u8; 16],
                local_to_parent: local_to_parent.clone(),
            }),
        }
    }
    units
}

pub(super) fn coalesce_units(units: &[HierUnit]) -> Vec<RegionItem> {
    let mut items: Vec<RegionItem> = Vec::with_capacity(units.len());
    for u in units {
        match u {
            HierUnit::Op(op) => {
                if let Some(RegionItem::FlatBlock(prev)) = items.last_mut() {
                    prev.push(*op);
                } else {
                    items.push(RegionItem::FlatBlock(vec![*op]));
                }
            }
            HierUnit::Call { .. } => items.push(u.to_region_item()),
        }
    }
    items
}

pub(super) fn normalize_children_pass(units: &mut [HierUnit]) -> (usize, usize) {
    let (mut rem_ops, mut rem_tgts) = (0usize, 0usize);
    for u in units.iter_mut() {
        let HierUnit::Call {
            timer,
            guard,
            counter,
            child,
            child_hash,
            local_to_parent,
        } = u
        else {
            continue;
        };
        let cnf = prime_normalize_region(child);
        rem_ops += cnf.removed_dead_ops;
        rem_tgts += cnf.removed_dead_targets;
        let new_l2p: Vec<u32> = cnf
            .canonical_to_orig
            .iter()
            .map(|&c| local_to_parent[c as usize])
            .collect();
        if cnf.region.items.is_empty() {
            rem_ops += 1;
            *u = HierUnit::Op(collapse_empty_call(*timer, *guard, *counter));
        } else {
            *child = cnf.region;
            *child_hash = cnf.strict_hash;
            *local_to_parent = new_l2p;
        }
    }
    (rem_ops, rem_tgts)
}

pub(super) fn forward_cross_level_pass(units: &mut Vec<HierUnit>, eff_width: usize) -> usize {
    let mut zeros = vec![false; eff_width];
    let mut clauses: Vec<SmallClause> = Vec::new();
    let mut out = Vec::with_capacity(units.len());
    let mut removed = 0usize;

    for unit in units.drain(..) {
        match unit {
            HierUnit::Op(op) => {
                if op.nsrc == 0 {
                    removed += 1;
                    continue;
                }
                let mut req_buf: SmallVec<[u32; 4]> = SmallVec::new();
                req_buf.extend_from_slice(op.src_slice());
                req_buf.extend_from_slice(op.guard_slice());
                if req_buf.iter().any(|&v| zeros[v as usize])
                    || clauses.iter().any(|c| clause_subset_of(c, &req_buf))
                {
                    removed += 1;
                    continue;
                }
                let ts = op.target_slice();
                for &t in ts {
                    zeros[t as usize] = false;
                }
                if !ts.is_empty() {
                    clauses.retain(|c| !c.iter().any(|v| ts.contains(v)));
                }
                if op.nguard == 0 && op.nsrc == 1 && !ts.contains(&op.sources[0]) {
                    let s0 = op.sources[0];
                    zeros[s0 as usize] = true;
                    clauses.retain(|c| !c.contains(&s0));
                } else if let Some(r) = make_clause(&req_buf) {
                    if !r.is_empty()
                        && !r.iter().any(|v| ts.contains(v))
                        && !clauses.iter().any(|c| clause_subset_of(c, &r))
                    {
                        clauses.retain(|c| !clause_subset_of(&r, c));
                        clauses.push(r);
                    }
                }
                out.push(HierUnit::Op(op));
            }
            HierUnit::Call {
                timer,
                guard,
                counter,
                mut child,
                mut child_hash,
                mut local_to_parent,
            } => {
                let mut req_buf: SmallVec<[u32; 2]> = SmallVec::new();
                req_buf.push(timer);
                if let Some(g) = guard {
                    req_buf.push(g);
                }
                if req_buf.iter().any(|&v| zeros[v as usize])
                    || clauses.iter().any(|c| clause_subset_of(c, &req_buf))
                {
                    removed += 1;
                    continue;
                }
                let z_ind = greatest_inductive_zero_subset(&child, &local_to_parent, &zeros);
                if z_ind.iter().any(|&b| b) {
                    let (pruned_child, p_rem) = prune_region_under_inductive_zeros(&child, &z_ind);
                    if p_rem > 0 {
                        removed += p_rem;
                        let cnf = prime_normalize_region(&pruned_child);
                        removed += cnf.removed_dead_ops;
                        local_to_parent = cnf
                            .canonical_to_orig
                            .iter()
                            .map(|&c| local_to_parent[c as usize])
                            .collect();
                        if cnf.region.items.is_empty() {
                            removed += 1;
                            out.push(HierUnit::Op(collapse_empty_call(timer, guard, counter)));
                            if let Some(c) = counter {
                                zeros[c as usize] = false;
                                clauses.retain(|cl| !cl.contains(&c));
                            }
                            if guard.is_none() {
                                zeros[timer as usize] = true;
                                clauses.retain(|cl| !cl.contains(&timer));
                            } else if let Some(cl) = make_clause(&req_buf) {
                                clauses.retain(|c| !clause_subset_of(&cl, c));
                                clauses.push(cl);
                            }
                            continue;
                        }
                        child = cnf.region;
                        child_hash = cnf.strict_hash;
                    }
                }
                let z_after = greatest_inductive_zero_subset(&child, &local_to_parent, &zeros);
                if let Some(c) = counter {
                    zeros[c as usize] = false;
                    clauses.retain(|cl| !cl.contains(&c));
                }
                let mut child_writes_timer = false;
                for (li, &pv) in local_to_parent.iter().enumerate() {
                    if child.ports.writes().contains(&(li as u32)) {
                        if pv == timer {
                            child_writes_timer = true;
                        }
                        if !z_after[li] {
                            zeros[pv as usize] = false;
                            clauses.retain(|cl| !cl.contains(&pv));
                        }
                    }
                }
                if !child_writes_timer {
                    match guard {
                        None => {
                            zeros[timer as usize] = true;
                            clauses.retain(|cl| !cl.contains(&timer));
                        }
                        Some(_) => {
                            if let Some(cl) = make_clause(&req_buf) {
                                if !clauses.iter().any(|c| clause_subset_of(c, &cl)) {
                                    clauses.retain(|c| !clause_subset_of(&cl, c));
                                    clauses.push(cl);
                                }
                            }
                        }
                    }
                }
                out.push(HierUnit::Call {
                    timer,
                    guard,
                    counter,
                    child,
                    child_hash,
                    local_to_parent,
                });
            }
        }
    }
    *units = out;
    removed
}

pub(super) fn backward_dead_targets_and_counters(
    units: &mut [HierUnit],
    eff_width: usize,
) -> usize {
    let mut dead = vec![false; eff_width];
    let mut removed = 0usize;
    for unit in units.iter_mut().rev() {
        match unit {
            HierUnit::Op(op) => {
                if op.ntarget > 0 {
                    removed += drop_targets_matching(op, |t| dead[t as usize]);
                }
                if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 {
                    dead[op.sources[0] as usize] = true;
                } else {
                    for &v in op.src_slice().iter().chain(op.guard_slice()) {
                        dead[v as usize] = false;
                    }
                }
            }
            HierUnit::Call {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
                ..
            } => {
                if let Some(c) = *counter {
                    if dead[c as usize] {
                        *counter = None;
                        removed += 1;
                    }
                }
                dead[*timer as usize] = false;
                if let Some(g) = *guard {
                    dead[g as usize] = false;
                }
                for lv in child.ports.reads() {
                    dead[local_to_parent[lv as usize] as usize] = false;
                }
            }
        }
    }
    removed
}
