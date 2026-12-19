mod certify;
mod emit;

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{
    lower_tree, prune_dead_at_cut, region_from_flat_ops, CompactOp, RegionIr, RegionItem,
};
use smallvec::SmallVec;

pub use self::certify::certify_flat_callee_bound;
pub(crate) use self::certify::certify_flat_callee_bound_priv_pub;
use self::certify::{certify_flat_callee_bound_priv, certify_single_pruned};
pub(crate) use self::emit::{emit_gated, emit_k1_unguarded_prefix, emit_macro_pub, ops_use_ge};
use self::emit::{emit_macro, events_to_nodes, mask_of, mask_opt, op_mask};
use crate::hierarchy::call_split::{is_macro_lowerable_depth1, try_partial_wcc_split};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

pub(super) const MAX_MACRO_PASSES: usize = 6;
const MAX_EVENTS: usize = 256;
const MAX_EMITTED: usize = 512;
const MAX_PRIVATE: usize = 48;
pub(super) const MAX_CLAUSES: usize = 32;

/// Certified exact upper bound on effective body passes of a `CallNode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroBound {
    pub passes: usize,
    pub full: bool,
}

/// Flat macro-lowered callee representation carrying private 4-slot scratch coordinates
/// (`one = 1, b1 = 0, flag = 0, scratch = 0`).
#[derive(Clone, Debug)]
pub struct LoweredChildWithScratch {
    pub flat_region: Arc<RegionIr>,
    pub mapping: Vec<u32>,
    pub orig_width: usize,
}

impl LoweredChildWithScratch {
    /// Lift an original callee state `init[0..orig_width]` into the lowered flat state space.
    #[must_use]
    pub fn map_initial(&self, init: &[Nat]) -> Vec<Nat> {
        self.mapping
            .iter()
            .map(|&v| {
                let vi = v as usize;
                if vi < self.orig_width {
                    init[vi].clone()
                } else if (vi - self.orig_width).is_multiple_of(4) {
                    Nat::ONE
                } else {
                    Nat::ZERO
                }
            })
            .collect()
    }

    /// Project a lowered flat state back onto original callee coordinates.
    #[must_use]
    pub fn project_state(&self, flat_vals: &[Nat], orig_init: &[Nat]) -> Vec<Nat> {
        let mut out = orig_init.to_vec();
        for (li, &v) in self.mapping.iter().enumerate() {
            if (v as usize) < self.orig_width {
                out[v as usize] = flat_vals[li].clone();
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Event {
    Flat(CompactOp),
    CallBegin {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
    },
    CallEnd,
}

struct Frame {
    call: Option<(u32, Option<u32>, Option<u32>)>,
    events: Vec<Event>,
    flat: bool,
    touched: u128,
    must_zero: u128,
}

impl Frame {
    fn new(call: Option<(u32, Option<u32>, Option<u32>)>) -> Self {
        Self {
            call,
            events: Vec::new(),
            flat: true,
            touched: 0,
            must_zero: 0,
        }
    }
}

#[inline]
fn propagate_mz_op(mz: &mut u128, op: &CompactOp) {
    let req = mask_of(op.src_slice()) | mask_of(op.guard_slice());
    if (*mz & req) != 0 {
        return;
    }
    *mz &= !mask_of(op.target_slice());
    if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
        let s = op.sources[0];
        if !op.target_slice().contains(&s) {
            *mz |= 1u128 << s;
        }
    }
}

fn flatten_region(region: &RegionIr, map: &[u32], out: &mut Vec<Event>) -> bool {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if out.len() + ops.len() > MAX_EVENTS {
                    return false;
                }
                out.extend(ops.iter().map(|op| Event::Flat(op.remap(map))));
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if out.len() + 2 > MAX_EVENTS {
                    return false;
                }
                out.push(Event::CallBegin {
                    timer: map[*timer as usize],
                    guard: guard.map(|g| map[g as usize]),
                    counter: counter.map(|c| map[c as usize]),
                });
                let cmap: Vec<u32> = local_to_parent.iter().map(|&p| map[p as usize]).collect();
                if !flatten_region(child, &cmap, out) || out.len() >= MAX_EVENTS {
                    return false;
                }
                out.push(Event::CallEnd);
            }
        }
    }
    true
}

fn lower_events(width: usize, events: &[Event], require_flat: bool) -> Option<Frame> {
    let (mut stack, mut changed, mut next_priv) = (vec![Frame::new(None)], false, width as u32);
    for &ev in events {
        match ev {
            Event::Flat(op) => {
                let f = stack.last_mut().unwrap();
                f.events.push(Event::Flat(op));
                f.touched |= op_mask(&op);
                propagate_mz_op(&mut f.must_zero, &op);
            }
            Event::CallBegin {
                timer,
                guard,
                counter,
            } => stack.push(Frame::new(Some((timer, guard, counter)))),
            Event::CallEnd => {
                let child = stack.pop().unwrap();
                let (timer, guard, counter) = child.call.unwrap();
                let parent = stack.last_mut().unwrap();
                let call_dead = ((parent.must_zero >> timer) & 1) != 0
                    || guard.is_some_and(|g| ((parent.must_zero >> g) & 1) != 0);
                if call_dead {
                    changed = true;
                    continue;
                }
                let wire_ok = ((child.touched >> timer) & 1) == 0
                    && counter.is_none_or(|c| c != timer && ((child.touched >> c) & 1) == 0)
                    && guard.is_none_or(|g| g != timer && counter != Some(g));
                if child.flat && wire_ok && (next_priv as usize) <= 128 {
                    let rows: Vec<CompactOp> = child
                        .events
                        .iter()
                        .filter_map(|e| match e {
                            Event::Flat(op) => Some(*op),
                            _ => None,
                        })
                        .collect();
                    if let Some((pruned, mb)) =
                        certify_flat_callee_bound_priv(&rows, next_priv as usize, guard, width)
                    {
                        let base = next_priv;
                        let mops = emit_macro(timer, guard, counter, &pruned, mb, base);
                        let new_priv = if ops_use_ge(&mops, base) {
                            base + 4
                        } else {
                            base
                        };
                        if parent.events.len() + mops.len() <= MAX_EMITTED
                            && (new_priv as usize) <= width + MAX_PRIVATE
                            && (new_priv as usize) <= 128
                        {
                            next_priv = new_priv;
                            for op in &mops {
                                parent.touched |= op_mask(op);
                                propagate_mz_op(&mut parent.must_zero, op);
                            }
                            parent.events.extend(mops.into_iter().map(Event::Flat));
                            changed = true;
                            continue;
                        }
                    } else if !require_flat {
                        let pruned = prune_dead_at_cut(&rows, next_priv as usize);
                        let wlim = (width + MAX_PRIVATE).min(128);
                        if let Some(sp) = try_partial_wcc_split(
                            timer,
                            guard,
                            counter,
                            &pruned,
                            next_priv,
                            wlim,
                            |wcc, wg| certify_single_pruned(wcc, wg, width),
                        ) {
                            let added = sp.prefix_flat.len()
                                + sp.suffix_flat.len()
                                + sp.calls.iter().map(|c| c.3.len() + 2).sum::<usize>();
                            if parent.events.len() + added <= MAX_EMITTED {
                                next_priv = sp.next_priv;
                                for op in sp.prefix_flat {
                                    parent.touched |= op_mask(&op);
                                    propagate_mz_op(&mut parent.must_zero, &op);
                                    parent.events.push(Event::Flat(op));
                                }
                                for (ct, cg, cc, body) in sp.calls {
                                    let mut cm = (1u128 << ct) | mask_opt(cg) | mask_opt(cc);
                                    parent.events.push(Event::CallBegin {
                                        timer: ct,
                                        guard: cg,
                                        counter: cc,
                                    });
                                    for op in body {
                                        cm |= op_mask(&op);
                                        parent.events.push(Event::Flat(op));
                                    }
                                    parent.touched |= cm;
                                    parent.must_zero &= !cm;
                                    parent.events.push(Event::CallEnd);
                                    parent.flat = false;
                                }
                                for op in sp.suffix_flat {
                                    parent.touched |= op_mask(&op);
                                    propagate_mz_op(&mut parent.must_zero, &op);
                                    parent.events.push(Event::Flat(op));
                                }
                                changed = true;
                                continue;
                            }
                        }
                    }
                }
                if require_flat {
                    return None;
                }
                let cm = child.touched | (1u128 << timer) | mask_opt(guard) | mask_opt(counter);
                parent.touched |= cm;
                parent.must_zero &= !cm;
                parent.events.push(Event::CallBegin {
                    timer,
                    guard,
                    counter,
                });
                parent.events.extend(child.events);
                parent.events.push(Event::CallEnd);
                parent.flat = false;
            }
        }
    }
    let root = stack.into_iter().next().unwrap();
    (changed && root.events.len() <= MAX_EMITTED && (!require_flat || root.flat)).then_some(root)
}

fn compile_macro_lowered(
    width: usize,
    events: &[Event],
) -> Option<(Arc<RegionIr>, Vec<u32>, bool)> {
    let root = lower_events(width, events, false)?;
    let mut used = Vec::new();
    for &ev in &root.events {
        match ev {
            Event::Flat(op) => used.extend(
                op.src_slice()
                    .iter()
                    .chain(op.guard_slice())
                    .chain(op.target_slice())
                    .copied(),
            ),
            Event::CallBegin {
                timer,
                guard,
                counter,
            } => {
                used.push(timer);
                used.extend(guard);
                used.extend(counter);
            }
            Event::CallEnd => {}
        }
    }
    used.sort_unstable();
    used.dedup();
    if used.is_empty() || used.iter().filter(|&&v| v as usize >= width).count() > MAX_PRIVATE {
        return None;
    }
    let mut lmap = vec![0u32; used.last().copied().unwrap_or(0) as usize + 1];
    used.iter()
        .enumerate()
        .for_each(|(ni, &ov)| lmap[ov as usize] = ni as u32);
    let remapped: Vec<Event> = root
        .events
        .iter()
        .map(|&ev| match ev {
            Event::Flat(op) => Event::Flat(op.remap(&lmap)),
            Event::CallBegin {
                timer,
                guard,
                counter,
            } => Event::CallBegin {
                timer: lmap[timer as usize],
                guard: guard.map(|g| lmap[g as usize]),
                counter: counter.map(|c| lmap[c as usize]),
            },
            Event::CallEnd => Event::CallEnd,
        })
        .collect();
    if root.flat {
        let flat: Vec<CompactOp> = remapped
            .into_iter()
            .filter_map(|e| match e {
                Event::Flat(op) => Some(op),
                _ => None,
            })
            .collect();
        let final_ops = prune_dead_at_cut(&flat, used.len());
        return Some((region_from_flat_ops(final_ops, used.len()), used, true));
    }
    let mut idx = 0;
    let nodes = events_to_nodes(&remapped, &mut idx);
    let ir = lower_tree(&nodes).ok()?;
    let mut ord = Vec::with_capacity(ir.width);
    crate::hierarchy::stop::collect_node_order(
        &nodes,
        &Default::default(),
        &mut Default::default(),
        &mut ord,
    );
    (ir.width == used.len() && ord.len() == ir.width).then(|| {
        (
            ir,
            ord.into_iter().map(|s| used[s as usize]).collect(),
            false,
        )
    })
}

#[inline]
fn priv_mask(width: usize) -> u128 {
    if width >= 128 {
        0
    } else {
        !((1u128 << width) - 1)
    }
}

/// Static structural predicate (used by census): returns `true` iff every `CallNode` in `region`
/// lowers bottom-up into flat L0 via prefix `must_zero`, dead-op/dead-sink pruning, and pass bounds.
#[must_use]
pub fn is_macro_lowerable(region: &RegionIr) -> bool {
    if !region.has_calls || region.width == 0 || region.width > 128 {
        return false;
    }
    if region.depth == 1 && is_macro_lowerable_depth1(region, MAX_EMITTED, MAX_PRIVATE) {
        return true;
    }
    let id_map: SmallVec<[u32; 32]> = (0..region.width as u32).collect();
    let mut events = Vec::new();
    flatten_region(region, &id_map, &mut events)
        && lower_events(region.width, &events, true).is_some_and(|r| {
            (r.touched & priv_mask(region.width)).count_ones() as usize <= MAX_PRIVATE
        })
}

/// Try to macro-lower an `L2+` `child` region into flat ops over its own `0..child.width`
/// coordinates (requiring zero private variables so it drops cleanly into `clocks`,
/// `feedback_split`, `siblings`, and `lift`).
#[must_use]
pub fn try_macro_lower_child_flat_direct(child: &RegionIr) -> Option<Vec<CompactOp>> {
    if let Some(ops) = child.flat_ops() {
        return Some(ops.to_vec());
    }
    if !child.has_calls || child.width == 0 || child.width > 128 {
        return None;
    }
    let id_map: SmallVec<[u32; 32]> = (0..child.width as u32).collect();
    let mut events = Vec::new();
    if !flatten_region(child, &id_map, &mut events) {
        return None;
    }
    let root = lower_events(child.width, &events, true)?;
    if (root.touched & priv_mask(child.width)) != 0 {
        return None;
    }
    let flat: Vec<CompactOp> = root
        .events
        .into_iter()
        .filter_map(|e| match e {
            Event::Flat(op) => Some(op),
            _ => None,
        })
        .collect();
    Some(prune_dead_at_cut(&flat, child.width))
}

/// Try to macro-lower any hierarchical `child` region into flat L0 allowing private 4-slot scratch
/// coordinates, gated by `budget.check_value_bits(1).is_ok()` when scratch is used.
#[must_use]
pub fn try_macro_lower_child_with_scratch(
    child: &RegionIr,
    budget: &BitBudget,
) -> Option<LoweredChildWithScratch> {
    if !child.has_calls || child.width == 0 || child.width > 128 {
        return None;
    }
    let id_map: SmallVec<[u32; 32]> = (0..child.width as u32).collect();
    let mut events = Vec::new();
    if !flatten_region(child, &id_map, &mut events) {
        return None;
    }
    let (flat_region, mapping, is_flat) = compile_macro_lowered(child.width, &events)?;
    if !is_flat {
        return None;
    }
    let has_priv = mapping.iter().any(|&v| v as usize >= child.width);
    if has_priv && budget.check_value_bits(1).is_err() {
        return None;
    }
    Some(LoweredChildWithScratch {
        flat_region,
        mapping,
        orig_width: child.width,
    })
}

/// Lower bounded multi-op & nested `CallNode`s in `region` into flat L0 (or a strictly simpler
/// `RegionIr`) using prefix `must_zero`, dead-op/dead-sink pre-pruning, WCC splitting, and
/// symbolic `k`-idempotence, then evaluate directly through `pool.evaluate`.
pub fn try_eval_macro_lowered(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    require_flat: bool,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls
        || region.width == 0
        || region.width > 128
        || steps.to_u64().is_some_and(|t| t < 8)
    {
        return Ok(None);
    }
    if stop_variable.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: StopResult::Found(Nat::ZERO),
            terminated: true,
        }));
    }
    let Some((ir, mapping, is_flat)) =
        pool.get_or_build_lower_plan(region.ir_hash, u64::MAX, || {
            let id_map: Vec<u32> = (0..region.width as u32).collect();
            let mut events = Vec::new();
            flatten_region(region, &id_map, &mut events)
                .then(|| compile_macro_lowered(region.width, &events))
                .flatten()
        })
    else {
        return Ok(None);
    };
    if require_flat && !is_flat {
        return Ok(None);
    }
    let has_priv = mapping.iter().any(|&v| v as usize >= region.width);
    if has_priv && budget.check_value_bits(1).is_err() {
        return Ok(None);
    }
    let local_sv = stop_variable.and_then(|sv| mapping.iter().position(|&v| v as usize == sv));
    let local_init: Vec<Nat> = mapping
        .iter()
        .map(|&v| {
            let vi = v as usize;
            if vi < region.width {
                initial[vi].clone()
            } else if (vi - region.width).is_multiple_of(4) {
                Nat::ONE
            } else {
                Nat::ZERO
            }
        })
        .collect();
    let sub_res = pool.evaluate(&ir, &local_init, steps, local_sv)?;
    let mut out = initial.to_vec();
    for (li, &v) in mapping.iter().enumerate() {
        if (v as usize) < region.width {
            out[v as usize] = sub_res.values[li].clone();
        }
    }
    let fz = if stop_variable.is_some() && local_sv.is_none() {
        StopResult::Never
    } else if !sub_res.terminated && matches!(sub_res.first_zero, StopResult::Found(_)) {
        StopResult::UpTo(sub_res.steps.clone())
    } else {
        sub_res.first_zero
    };
    Ok(Some(EvalResult {
        values: out,
        steps: sub_res.steps,
        first_zero: fz,
        terminated: sub_res.terminated,
    }))
}
