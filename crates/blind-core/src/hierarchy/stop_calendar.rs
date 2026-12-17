use blind_bigint::Nat;
use blind_codec::{Node, Row};
use blind_ir::{lower_tree, RegionIr, RegionItem};
use rustc_hash::FxHashSet;
use smallvec::{smallvec, SmallVec};
use std::collections::BTreeSet;

use super::{
    DateSlice, MAX_CACHED_SUPPORT_EDGES, MAX_SLICE_EVENTS, MAX_SUPPORT_BOUND, MAX_SUPPORT_OPS,
    MAX_SUPPORT_WORK,
};
use crate::pool::Pool;
use crate::types::StopResult;

#[derive(Clone)]
enum FlatEvent {
    Op(
        SmallVec<[u32; 2]>,
        SmallVec<[u32; 2]>,
        SmallVec<[u32; 2]>,
        Option<usize>,
    ),
    CallStart(u32, Option<u32>, Option<u32>, Option<usize>),
    CallEnd,
}

fn flatten_events(
    region: &RegionIr,
    map: &[u32],
    parent: Option<usize>,
    out: &mut Vec<FlatEvent>,
) -> bool {
    for item in &region.items {
        if out.len() >= MAX_SLICE_EVENTS {
            return false;
        }
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if out.len() >= MAX_SLICE_EVENTS {
                        return false;
                    }
                    out.push(FlatEvent::Op(
                        op.src_slice().iter().map(|&v| map[v as usize]).collect(),
                        op.guard_slice().iter().map(|&v| map[v as usize]).collect(),
                        op.target_slice().iter().map(|&v| map[v as usize]).collect(),
                        parent,
                    ));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let start_pc = out.len();
                out.push(FlatEvent::CallStart(
                    map[*timer as usize],
                    guard.map(|g| map[g as usize]),
                    counter.map(|c| map[c as usize]),
                    parent,
                ));
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&lv| map[lv as usize]).collect();
                if !flatten_events(child, &sub_map, Some(start_pc), out)
                    || out.len() >= MAX_SLICE_EVENTS
                {
                    return false;
                }
                out.push(FlatEvent::CallEnd);
            }
        }
    }
    true
}

fn push_unique_vars(
    vars: impl Iterator<Item = u32>,
    blocked: &BTreeSet<u32>,
    seen: &mut FxHashSet<u32>,
    order: &mut Vec<u32>,
) {
    for v in vars {
        if !blocked.contains(&v) && seen.insert(v) {
            order.push(v);
        }
    }
}

pub(crate) fn collect_node_order(
    nodes: &[Node],
    blocked: &BTreeSet<u32>,
    seen: &mut FxHashSet<u32>,
    order: &mut Vec<u32>,
) {
    for node in nodes {
        match node {
            Node::Ordinary(r) => push_unique_vars(
                r.sources.iter().chain(&r.guards).chain(&r.targets).copied(),
                blocked,
                seen,
                order,
            ),
            Node::Call { header: h, body } => {
                push_unique_vars(
                    h.sources.iter().chain(&h.guards).chain(&h.targets).copied(),
                    blocked,
                    seen,
                    order,
                );
                let mut cb = blocked.clone();
                cb.extend(h.sources.iter().chain(&h.targets).copied());
                collect_node_order(body, &cb, seen, order);
            }
        }
    }
}

/// Backward call-tree `stop` slicing: collapse child calls whose body cannot affect
/// live transitive dependencies of `stop_var`, preserving timer drain & counter updates.
#[must_use]
pub fn compute_date_slice(region: &RegionIr, stop_var: usize) -> Option<DateSlice> {
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let mut events = Vec::new();
    if !flatten_events(region, &id_map, None, &mut events) {
        return None;
    }

    let mut writers = vec![Vec::new(); region.width];
    for (pc, ev) in events.iter().enumerate() {
        match ev {
            FlatEvent::Op(src, _, tgt, _) => src
                .iter()
                .chain(tgt.iter())
                .for_each(|&v| writers[v as usize].push(pc)),
            FlatEvent::CallStart(t, _, c, _) => {
                writers[*t as usize].push(pc);
                if let Some(cv) = *c {
                    writers[cv as usize].push(pc);
                }
            }
            FlatEvent::CallEnd => {}
        }
    }

    let (mut live, mut pending, mut keep) = (
        vec![false; region.width],
        vec![stop_var],
        vec![false; events.len()],
    );
    live[stop_var] = true;
    let mark = |u: u32, live: &mut [bool], pending: &mut Vec<usize>| {
        if !live[u as usize] {
            live[u as usize] = true;
            pending.push(u as usize);
        }
    };
    while let Some(v) = pending.pop() {
        for &start_pc in &writers[v] {
            let mut cur = Some(start_pc);
            while let Some(pc) = cur {
                if keep[pc] {
                    break;
                }
                keep[pc] = true;
                match &events[pc] {
                    FlatEvent::Op(src, grd, _, parent) => {
                        src.iter()
                            .chain(grd.iter())
                            .for_each(|&u| mark(u, &mut live, &mut pending));
                        cur = *parent;
                    }
                    FlatEvent::CallStart(t, g, _, parent) => {
                        core::iter::once(*t)
                            .chain(*g)
                            .for_each(|u| mark(u, &mut live, &mut pending));
                        cur = *parent;
                    }
                    FlatEvent::CallEnd => unreachable!(),
                }
            }
        }
    }
    if live.iter().filter(|&&b| b).count() >= region.width
        && events
            .iter()
            .enumerate()
            .all(|(i, ev)| matches!(ev, FlatEvent::CallEnd) || keep[i])
    {
        return None;
    }

    type Frame = (Row, Vec<Node>);
    let (mut root_nodes, mut stack): (Vec<Node>, Vec<Option<Frame>>) = (Vec::new(), Vec::new());
    let push_node = |stack: &mut [Option<Frame>], roots: &mut Vec<Node>, node: Node| {
        if let Some(p) = stack.iter_mut().rev().find_map(|s| s.as_mut()) {
            p.1.push(node);
        } else {
            roots.push(node);
        }
    };
    for (pc, ev) in events.iter().enumerate() {
        match ev {
            FlatEvent::CallEnd => {
                if let Some((h, b)) = stack.pop().flatten() {
                    let n = if b.is_empty() {
                        Node::Ordinary(h)
                    } else {
                        Node::Call { header: h, body: b }
                    };
                    push_node(&mut stack, &mut root_nodes, n);
                }
            }
            FlatEvent::CallStart(t, g, c, _) if keep[pc] => {
                let tgts: SmallVec<[u32; 2]> =
                    c.filter(|&cv| live[cv as usize]).into_iter().collect();
                let grds: SmallVec<[u32; 2]> = (*g).into_iter().collect();
                stack.push(Some((Row::new(smallvec![*t], grds, tgts), Vec::new())));
            }
            FlatEvent::CallStart(..) => stack.push(None),
            FlatEvent::Op(src, grd, tgt, _) if keep[pc] => {
                let tgts: SmallVec<[u32; 2]> =
                    tgt.iter().copied().filter(|&v| live[v as usize]).collect();
                push_node(
                    &mut stack,
                    &mut root_nodes,
                    Node::Ordinary(Row::new(src.clone(), grd.clone(), tgts)),
                );
            }
            FlatEvent::Op(..) => {}
        }
    }
    if root_nodes.is_empty() {
        return Some(DateSlice::ConstantNever);
    }
    let (mut seen_vars, mut mapping) = (FxHashSet::default(), Vec::new());
    collect_node_order(&root_nodes, &BTreeSet::new(), &mut seen_vars, &mut mapping);
    let sliced_stop = mapping.iter().position(|&v| v == stop_var as u32)?;
    let sliced_ir = lower_tree(&root_nodes).ok()?;
    (sliced_ir.width == mapping.len()).then_some(DateSlice::Projected {
        sliced_ir,
        mapping,
        sliced_stop,
    })
}

enum SupportStep {
    Op(u64, u64, u64),
    Call {
        timer: u32,
        guard: u64,
        counter: u64,
        child: Vec<SupportStep>,
        l2p: Vec<u32>,
    },
}

fn compile_support_code(region: &RegionIr, count: &mut usize) -> Option<Vec<SupportStep>> {
    let mut out = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    *count += 1;
                    if *count > MAX_SUPPORT_OPS {
                        return None;
                    }
                    let sm = slice_mask(op.src_slice());
                    out.push(SupportStep::Op(
                        sm,
                        sm | slice_mask(op.guard_slice()),
                        slice_mask(op.target_slice()),
                    ));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                *count += 1;
                if *count > MAX_SUPPORT_OPS {
                    return None;
                }
                out.push(SupportStep::Call {
                    timer: *timer,
                    guard: guard.map_or(0, |g| 1u64 << g),
                    counter: counter.map_or(0, |c| 1u64 << c),
                    child: compile_support_code(child, count)?,
                    l2p: local_to_parent.clone(),
                });
            }
        }
    }
    Some(out)
}

#[inline]
fn slice_mask(vars: &[u32]) -> u64 {
    vars.iter().fold(0u64, |m, &v| m | (1u64 << v))
}

fn step_support_code(steps: &[SupportStep], mut mask: u64, work: &mut i32) -> Option<u64> {
    for step in steps {
        *work -= 1;
        if *work < 0 {
            return None;
        }
        match step {
            SupportStep::Op(src, need, tgt) => {
                if (mask & *need) == *need {
                    mask = (mask & !*src) | *tgt;
                }
            }
            SupportStep::Call {
                timer,
                guard,
                counter,
                child,
                l2p,
            } => {
                let tbit = 1u64 << *timer;
                let need = tbit | *guard;
                if (mask & need) != need {
                    continue;
                }
                let cmask = l2p
                    .iter()
                    .enumerate()
                    .fold(0u64, |m, (li, &pv)| m | (((mask >> pv) & 1) << li));
                let reached = step_support_code(child, cmask, work)?;
                let mut pr = mask;
                for (li, &pv) in l2p.iter().enumerate() {
                    if (reached >> li) & 1 != 0 {
                        pr |= 1u64 << pv;
                    } else {
                        pr &= !(1u64 << pv);
                    }
                }
                if (pr & *guard) != *guard
                    || (reached != cmask && step_support_code(child, reached, work)? != reached)
                {
                    return None;
                }
                mask = (pr & !tbit) | *counter;
            }
        }
    }
    Some(mask)
}

/// Multi-level `u64` support-mask stepping (`depth <= 8, width <= 64`), aborting cleanly to
/// full evaluation on ambiguous partial payments or periodic child supports.
pub fn first_support_zero(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_var: usize,
) -> Option<StopResult> {
    if region.width > 64 || region.depth > 8 || steps < &Nat::from_u64(2) {
        return None;
    }
    let summary = crate::hierarchy::region_summary::get_or_build_region_summary(pool, region);
    let mut mask =
        initial.iter().enumerate().fold(
            0u64,
            |m, (i, v)| if v.is_zero() { m } else { m | (1u64 << i) },
        );
    if stop_var < 64 && ((summary.support.d0_exact_mask >> stop_var) & 1) != 0 {
        if let Some(sh) = summary.support.flat_support_hash {
            if let Some(mut sg) = pool.get_support(&sh).cloned() {
                match sg.first_zero(&crate::d0::MaskKey::from_u64(mask), stop_var) {
                    StopResult::Never => return Some(StopResult::Never),
                    StopResult::Found(z) if &z <= steps => return Some(StopResult::Found(z)),
                    StopResult::Found(_) => return Some(StopResult::UpTo(steps.clone())),
                    StopResult::UpTo(_) => {}
                }
            }
        }
    }
    if !summary.is_pure_d0_tree {
        return None;
    }
    let code = compile_support_code(region, &mut 0)?;
    let stop_bit = 1u64 << stop_var;
    let mut seen = FxHashSet::default();
    seen.insert(mask);
    let mut work = MAX_SUPPORT_WORK;
    let bound = steps
        .to_u64()
        .map_or(MAX_SUPPORT_BOUND, |s| s.min(MAX_SUPPORT_BOUND));

    for elapsed in 1..=bound {
        if let Some((next_mask, cost)) = pool.lookup_hier_support_edge(region.ir_hash, mask) {
            work -= cost;
            if work < 0 {
                return None;
            }
            mask = next_mask;
        } else {
            let before = work;
            let next_mask = step_support_code(&code, mask, &mut work)?;
            pool.insert_hier_support_edge(
                region.ir_hash,
                mask,
                next_mask,
                before - work,
                MAX_CACHED_SUPPORT_EDGES,
            );
            mask = next_mask;
        }
        if (mask & stop_bit) == 0 {
            return Some(StopResult::Found(Nat::from_u64(elapsed)));
        }
        if !seen.insert(mask) {
            return Some(StopResult::Never);
        }
    }
    None
}
