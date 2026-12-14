use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_PASSES: usize = 4;
const MAX_EVENTS: usize = 256;
const MAX_EMITTED: usize = 512;
const MAX_PRIVATE: usize = 48;

#[derive(Clone, Copy, Debug)]
enum Event {
    Flat(CompactOp),
    CallBegin {
        id: usize,
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
    },
    CallEnd,
}

#[derive(Clone, Copy, Debug)]
struct Atom {
    sources: u128,
    guards: u128,
    targets: u128,
    resets: u128,
}

struct Frame {
    call: Option<(usize, u32, Option<u32>, Option<u32>)>,
    events: Vec<Event>,
    atoms: Vec<Atom>,
    sources: u128,
    guards: u128,
    targets: u128,
    flat: bool,
    original_flat: bool,
}

impl Frame {
    fn new(call: Option<(usize, u32, Option<u32>, Option<u32>)>) -> Self {
        Self {
            call,
            events: Vec::new(),
            atoms: Vec::new(),
            sources: 0,
            guards: 0,
            targets: 0,
            flat: true,
            original_flat: true,
        }
    }

    fn push_atom(&mut self, sources: u128, guards: u128, targets: u128, resets: u128) {
        self.sources |= sources;
        self.guards |= guards;
        self.targets |= targets;
        self.atoms.push(Atom {
            sources,
            guards,
            targets,
            resets,
        });
    }
}

#[inline]
fn mask_of(slice: &[u32]) -> u128 {
    slice.iter().fold(0u128, |m, &v| m | (1u128 << v))
}

#[inline]
fn mask_opt(v: Option<u32>) -> u128 {
    v.map_or(0, |x| 1u128 << x)
}

#[inline]
fn pair_or_one(a: u32, b: Option<u32>) -> SmallVec<[u32; 2]> {
    let mut v = smallvec::smallvec![a];
    if let Some(x) = b.filter(|&x| x != a) {
        v.push(x);
        v.sort_unstable();
    }
    v
}

struct BitsIter(u128);
impl Iterator for BitsIter {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let tz = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(tz)
    }
}

fn flatten_region(
    region: &RegionIr,
    map: &[u32],
    out: &mut Vec<Event>,
    next_id: &mut usize,
) -> bool {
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
                let id = *next_id;
                *next_id += 1;
                out.push(Event::CallBegin {
                    id,
                    timer: map[*timer as usize],
                    guard: guard.map(|g| map[g as usize]),
                    counter: counter.map(|c| map[c as usize]),
                });
                let child_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                if !flatten_region(child, &child_map, out, next_id) || out.len() >= MAX_EVENTS {
                    return false;
                }
                out.push(Event::CallEnd);
            }
        }
    }
    true
}

fn timer_bounds(events: &[Event], width: usize, initial: &[Nat]) -> FxHashSet<usize> {
    let mut targets: Vec<Vec<usize>> = vec![Vec::new(); width];
    for (pc, ev) in events.iter().enumerate() {
        match *ev {
            Event::Flat(op) => op
                .target_slice()
                .iter()
                .for_each(|&t| targets[t as usize].push(pc)),
            Event::CallBegin {
                counter: Some(c), ..
            } => targets[c as usize].push(pc),
            _ => {}
        }
    }
    let mut bounded = FxHashSet::default();
    for (pc, ev) in events.iter().enumerate() {
        let Event::CallBegin {
            id, timer, counter, ..
        } = *ev
        else {
            continue;
        };
        let ok =
            if targets[timer as usize].is_empty() {
                true
            } else if let Some(c) = counter {
                targets[timer as usize].iter().chain(targets[c as usize].iter()).all(|&i| {
                i == pc
                    || matches!(events[i], Event::Flat(op) if op.nsrc == 1 && op.ntarget == 1
                        && ((op.sources[0] == timer && op.targets[0] == c)
                            || (op.sources[0] == c && op.targets[0] == timer)))
            })
            } else {
                false
            };
        if ok {
            let budget = counter.map_or_else(
                || initial[timer as usize].clone(),
                |c| initial[timer as usize].add_ref(&initial[c as usize]),
            );
            if budget.to_u64().is_some_and(|v| v <= MAX_PASSES as u64) {
                bounded.insert(id);
            }
        }
    }
    bounded
}

fn firing_bound(atoms: &[Atom]) -> Option<usize> {
    if atoms.len() == 1 {
        return Some(1);
    }
    let (mut written, mut read) = (0u128, 0u128);
    let mut producers: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (i, a) in atoms.iter().enumerate() {
        written |= a.sources | a.targets;
        read |= a.sources | a.guards;
        for v in BitsIter(a.targets) {
            producers.entry(v).or_default().push(i);
        }
    }
    let mutable = written & read;
    let mut parent: Vec<usize> = (0..atoms.len()).collect();
    fn find(p: &mut [usize], mut i: usize) -> usize {
        while p[i] != i {
            p[i] = p[p[i]];
            i = p[i];
        }
        i
    }
    let mut first: FxHashMap<usize, usize> = FxHashMap::default();
    let mut links = vec![Vec::new(); atoms.len()];
    let mut remaining = Vec::with_capacity(atoms.len());
    let mut seen_earlier = Vec::new();
    for (i, a) in atoms.iter().enumerate() {
        for v in BitsIter(mutable & (a.sources | a.guards | a.targets)) {
            let fst = *first.entry(v).or_insert(i);
            let (ri, rf) = (find(&mut parent, i), find(&mut parent, fst));
            if ri != rf {
                parent[ri] = rf;
            }
        }
        seen_earlier.clear();
        for v in BitsIter(a.resets) {
            if let Some(ps) = producers.get(&v) {
                for &p in ps {
                    if p != i && !seen_earlier.contains(&p) {
                        seen_earlier.push(p);
                    }
                }
            }
        }
        remaining.push(seen_earlier.len());
        seen_earlier.iter().for_each(|&p| links[p].push(i));
    }
    let mut counts = vec![1usize; atoms.len()];
    let mut queue: Vec<usize> = (0..atoms.len()).filter(|&i| remaining[i] == 0).collect();
    let mut totals: FxHashMap<usize, usize> = FxHashMap::default();
    let mut idx = 0;
    while idx < queue.len() {
        let i = queue[idx];
        idx += 1;
        let grp = find(&mut parent, i);
        let total = totals.get(&grp).copied().unwrap_or(0) + counts[i];
        if total > MAX_PASSES {
            return None;
        }
        totals.insert(grp, total);
        for &j in &links[i] {
            counts[j] += counts[i];
            remaining[j] -= 1;
            if remaining[j] == 0 {
                queue.push(j);
            }
        }
    }
    (queue.len() == atoms.len()).then(|| totals.values().copied().max().unwrap_or(0))
}

fn symbolic_bound(rows: &[CompactOp], guard: Option<u32>) -> Option<(usize, bool)> {
    if rows.len() > 32 || rows.iter().any(CompactOp::is_delta) {
        return None;
    }
    let mut coords: Vec<u32> = rows
        .iter()
        .flat_map(|op| {
            op.src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
                .copied()
        })
        .collect();
    coords.sort_unstable();
    coords.dedup();
    let width = coords.len();
    let conditional = rows.iter().any(|op| op.nguard > 0);
    if width > if conditional { 5 } else { 12 } {
        return None;
    }
    if width == 0 {
        return Some((0, true));
    }
    let li = |v: u32| coords.binary_search(&v).unwrap();
    let observe = guard.and_then(|g| coords.binary_search(&g).ok());
    type FaceRow = (usize, SmallVec<[usize; 2]>, SmallVec<[usize; 2]>);
    let code: Vec<FaceRow> = rows
        .iter()
        .map(|op| {
            (
                li(op.sources[0]),
                op.guard_slice().iter().map(|&g| li(g)).collect(),
                op.target_slice().iter().map(|&t| li(t)).collect(),
            )
        })
        .collect();
    let all_mask = (1usize << width) - 1;
    let face_range = if conditional {
        0..=all_mask
    } else {
        all_mask..=all_mask
    };
    let (mut bound, mut full) = (0usize, true);

    for mask in face_range {
        if observe.is_some_and(|obs| (mask >> obs) & 1 == 0) {
            continue;
        }
        let mut state = [[0u128; 12]; 12];
        for (i, row) in state.iter_mut().enumerate().take(width) {
            if (mask >> i) & 1 != 0 {
                row[i] = 1;
            }
        }
        let mut converged = false;
        for elapsed in 1..=(MAX_PASSES + 1) {
            let before = state;
            for (s, gs, ts) in &code {
                if state[*s][..width].iter().all(|&x| x == 0)
                    || gs
                        .iter()
                        .any(|&g| state[g][..width].iter().all(|&x| x == 0))
                {
                    continue;
                }
                let amt = state[*s];
                state[*s] = [0u128; 12];
                for &t in ts {
                    for (dst, &src) in state[t][..width].iter_mut().zip(&amt[..width]) {
                        *dst = dst.checked_add(src)?;
                    }
                }
            }
            if let Some(obs) = observe {
                if state[obs][..width].iter().all(|&x| x == 0) {
                    if elapsed > MAX_PASSES {
                        return None;
                    }
                    bound = bound.max(elapsed);
                    full = false;
                    converged = true;
                    break;
                }
            }
            if before[..width] == state[..width] {
                bound = bound.max(elapsed - 1);
                if !conditional && observe.is_some_and(|obs| state[obs][obs] == 0) {
                    full = false;
                }
                converged = true;
                break;
            }
        }
        if !converged {
            return None;
        }
    }
    if !conditional && full {
        if let Some(obs) = observe {
            let mut state = [0u128; 12];
            state[obs] = 1;
            for _ in 0..bound {
                for (s, _, ts) in &code {
                    let amt = core::mem::take(&mut state[*s]);
                    for &t in ts {
                        state[t] = state[t].checked_add(amt)?;
                    }
                }
                if state[obs] == 0 {
                    full = false;
                    break;
                }
            }
        }
    }
    Some((bound, full))
}

fn body_bound(frame: &Frame, guard: Option<u32>) -> Option<(usize, bool)> {
    let full = guard.is_none_or(|g| (frame.sources & (1u128 << g)) == 0);
    if frame.atoms.len() == 1 {
        return Some((1, full));
    }
    if frame.original_flat {
        let rows: Vec<CompactOp> = frame
            .events
            .iter()
            .filter_map(|ev| match ev {
                Event::Flat(op) => Some(*op),
                _ => None,
            })
            .collect();
        if !full {
            if let Some(g) = guard {
                if (frame.targets & (1u128 << g)) == 0
                    && rows
                        .iter()
                        .any(|op| !op.is_delta() && op.sources[0] == g && op.nguard == 0)
                {
                    return Some((1, false));
                }
            }
        }
        if let Some(sym) = symbolic_bound(&rows, if full { None } else { guard }) {
            return Some(sym);
        }
    }
    firing_bound(&frame.atoms).map(|b| (b, full))
}

fn emit_gated(rows: &[CompactOp], flag: u32, scratch: u32, out: &mut Vec<CompactOp>) {
    for &op in rows {
        if op.nguard < 2 {
            let gs = pair_or_one(flag, op.guard_slice().first().copied());
            out.push(CompactOp::from_slices(
                op.src_slice(),
                &gs,
                op.target_slice(),
            ));
        } else {
            out.push(CompactOp::from_slices(
                &[flag],
                op.guard_slice(),
                &[scratch],
            ));
            out.push(CompactOp::from_slices(
                op.src_slice(),
                &[scratch],
                op.target_slice(),
            ));
            out.push(CompactOp::from_slices(&[scratch], &[], &[flag]));
        }
    }
}

struct MacroCall {
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
}

fn emit_macro(
    call: MacroCall,
    rows: &[CompactOp],
    passes: usize,
    full: bool,
    direct: bool,
    base: u32,
) -> Vec<CompactOp> {
    let MacroCall {
        timer,
        guard,
        counter,
    } = call;
    let g_sl: SmallVec<[u32; 1]> = guard.into_iter().collect();
    let c_sl: SmallVec<[u32; 1]> = counter.into_iter().collect();
    let header = CompactOp::from_slices(&[timer], &g_sl, &c_sl);
    if passes == 0 {
        return vec![header];
    }
    if passes == 1 && full {
        let gates = (1u128 << timer) | mask_opt(guard);
        let can_direct = direct
            && rows.iter().all(|op| {
                (gates & (mask_of(op.src_slice()) | mask_of(op.target_slice()))) == 0
                    && (gates | mask_of(op.guard_slice())).count_ones() <= 2
            });
        if can_direct {
            let mut out: Vec<CompactOp> = rows
                .iter()
                .map(|op| {
                    let gs: SmallVec<[u32; 2]> = BitsIter(gates | mask_of(op.guard_slice()))
                        .map(|v| v as u32)
                        .collect();
                    CompactOp::from_slices(op.src_slice(), &gs, op.target_slice())
                })
                .collect();
            out.push(header);
            return out;
        }
        let (unit, flag, scratch) = (base, base + 2, base + 3);
        let mut out = Vec::with_capacity(rows.len() * 3 + 3);
        out.push(CompactOp::from_slices(
            &[unit],
            &pair_or_one(timer, guard),
            &[flag],
        ));
        emit_gated(rows, flag, scratch, &mut out);
        out.push(CompactOp::from_slices(&[flag], &[], &[unit]));
        out.push(header);
        return out;
    }
    let (unit, back, flag, scratch) = (base, base + 1, base + 2, base + 3);
    let mut micro = Vec::with_capacity(rows.len() * 3 + 3);
    let mut debit_src = [timer, unit];
    debit_src.sort_unstable();
    micro.push(CompactOp::from_slices(&debit_src, &g_sl, &[back, flag]));
    micro.push(CompactOp::from_slices(&[back], &[], &[unit]));
    emit_gated(rows, flag, scratch, &mut micro);
    micro.push(CompactOp::from_slices(&[flag], &[], &c_sl));
    let mut out = Vec::with_capacity(micro.len() * passes + 1);
    for _ in 0..passes {
        out.extend_from_slice(&micro);
    }
    out.push(header);
    out
}

fn events_to_nodes(events: &[Event], idx: &mut usize) -> Vec<Node> {
    let mut nodes = Vec::new();
    let sv = |sl: &[u32]| sl.iter().copied().collect::<SmallVec<[u32; 2]>>();
    let opt = |v: Option<u32>| v.into_iter().collect::<SmallVec<[u32; 2]>>();
    while *idx < events.len() {
        match events[*idx] {
            Event::Flat(op) => {
                *idx += 1;
                nodes.push(Node::Ordinary(Row::new(
                    sv(op.src_slice()),
                    sv(op.guard_slice()),
                    sv(op.target_slice()),
                )));
            }
            Event::CallBegin {
                timer,
                guard,
                counter,
                ..
            } => {
                *idx += 1;
                let body = events_to_nodes(events, idx);
                nodes.push(Node::Call {
                    header: Row::new(smallvec::smallvec![timer], opt(guard), opt(counter)),
                    body,
                });
            }
            Event::CallEnd => {
                *idx += 1;
                break;
            }
        }
    }
    nodes
}

fn compile_lowered(
    width: usize,
    events: &[Event],
    bounded: &FxHashSet<usize>,
) -> Option<(Arc<RegionIr>, Vec<u32>, bool)> {
    let mut stack = vec![Frame::new(None)];
    let mut changed = false;

    for &ev in events {
        match ev {
            Event::Flat(op) => {
                let f = stack.last_mut().unwrap();
                let s = mask_of(op.src_slice());
                f.events.push(Event::Flat(op));
                f.push_atom(s, mask_of(op.guard_slice()), mask_of(op.target_slice()), s);
            }
            Event::CallBegin {
                id,
                timer,
                guard,
                counter,
            } => {
                stack.push(Frame::new(Some((id, timer, guard, counter))));
            }
            Event::CallEnd => {
                let child = stack.pop().unwrap();
                let (id, timer, guard, counter) = child.call.unwrap();
                let parent = stack.last_mut().unwrap();
                let g_mask = mask_opt(guard);
                parent.push_atom(
                    (1u128 << timer) | child.sources,
                    g_mask | child.guards,
                    mask_opt(counter) | child.targets,
                    (1u128 << timer) | (g_mask & child.sources),
                );
                parent.original_flat = false;
                if child.flat {
                    let bound = body_bound(&child, guard)
                        .or_else(|| bounded.contains(&id).then_some((MAX_PASSES, false)));
                    if let Some((limit, full)) = bound {
                        let rows: Vec<CompactOp> = child
                            .events
                            .iter()
                            .filter_map(|e| match e {
                                Event::Flat(op) => Some(*op),
                                _ => None,
                            })
                            .collect();
                        let direct = guard.is_none_or(|g| (child.sources & (1u128 << g)) == 0);
                        let macro_ops = emit_macro(
                            MacroCall {
                                timer,
                                guard,
                                counter,
                            },
                            &rows,
                            limit,
                            full,
                            direct,
                            width as u32 + 4 * id as u32,
                        );
                        if parent.events.len() + macro_ops.len() <= MAX_EMITTED {
                            parent.events.extend(macro_ops.into_iter().map(Event::Flat));
                            changed = true;
                            continue;
                        }
                    }
                }
                parent.events.push(Event::CallBegin {
                    id,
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

    let root = &stack[0];
    if !changed || root.events.len() > MAX_EMITTED {
        return None;
    }
    let mut used_vars = Vec::new();
    for &ev in &root.events {
        match ev {
            Event::Flat(op) => used_vars.extend(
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
                ..
            } => {
                used_vars.push(timer);
                used_vars.extend(guard);
                used_vars.extend(counter);
            }
            Event::CallEnd => {}
        }
    }
    used_vars.sort_unstable();
    used_vars.dedup();
    if used_vars.iter().filter(|&&v| v as usize >= width).count() > MAX_PRIVATE {
        return None;
    }
    let max_var = used_vars.last().copied().unwrap_or(0) as usize + 1;
    let mut lmap = vec![0u32; max_var];
    for (new_i, &old_v) in used_vars.iter().enumerate() {
        lmap[old_v as usize] = new_i as u32;
    }
    let remapped: Vec<Event> = root
        .events
        .iter()
        .map(|&ev| match ev {
            Event::Flat(op) => op.remap(&lmap).into_flat_event(),
            Event::CallBegin {
                id,
                timer,
                guard,
                counter,
            } => Event::CallBegin {
                id,
                timer: lmap[timer as usize],
                guard: guard.map(|g| lmap[g as usize]),
                counter: counter.map(|c| lmap[c as usize]),
            },
            Event::CallEnd => Event::CallEnd,
        })
        .collect();
    if root.flat {
        let flat_ops: Vec<CompactOp> = remapped
            .into_iter()
            .filter_map(|e| match e {
                Event::Flat(op) => Some(op),
                _ => None,
            })
            .collect();
        Some((
            region_from_flat_ops(flat_ops, used_vars.len()),
            used_vars,
            true,
        ))
    } else {
        let mut idx = 0;
        let nodes = events_to_nodes(&remapped, &mut idx);
        let ir = lower_tree(&nodes).ok()?;
        let (mut seen_vars, mut order) = (FxHashSet::default(), Vec::new());
        crate::hierarchy::stop::collect_node_order(
            &nodes,
            &std::collections::BTreeSet::new(),
            &mut seen_vars,
            &mut order,
        );
        if ir.width != order.len() {
            return None;
        }
        let final_vars: Vec<u32> = order.into_iter().map(|i| used_vars[i as usize]).collect();
        Some((ir, final_vars, false))
    }
}

trait IntoFlatEvent {
    fn into_flat_event(self) -> Event;
}
impl IntoFlatEvent for CompactOp {
    fn into_flat_event(self) -> Event {
        Event::Flat(self)
    }
}

/// Lower bounded-pass (`<= 4` passes) or bounded-timer (`<= 4`) calls inside `region` to flat L0 ops
/// (or a simpler `RegionIr`) and evaluate via L0 / inductive engines.
pub fn try_eval_lowered(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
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
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let (mut events, mut next_id) = (Vec::new(), 0usize);
    if !flatten_region(region, &id_map, &mut events, &mut next_id) {
        return Ok(None);
    }
    let bounded = timer_bounds(&events, region.width, initial);
    let lowered = if next_id <= 63 {
        let bm = bounded.iter().fold(0u64, |m, &id| m | (1u64 << id));
        pool.get_or_build_lower_plan(region.ir_hash, bm, || {
            compile_lowered(region.width, &events, &bounded)
        })
    } else {
        compile_lowered(region.width, &events, &bounded)
    };
    let Some((ir, mapping, is_flat)) = lowered else {
        return crate::hierarchy::macro_lower::try_eval_macro_lowered(
            pool,
            region,
            initial,
            steps,
            stop_variable,
            budget,
            false,
        );
    };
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
    let sub_res = if is_flat {
        pool.evaluate(&ir, &local_init, steps, local_sv)?
    } else {
        super::eval_region_inductive_inner(pool, &ir, &local_init, steps, local_sv, budget)?
    };
    let mut out = initial.to_vec();
    for (li, &v) in mapping.iter().enumerate() {
        if (v as usize) < region.width {
            out[v as usize] = sub_res.values[li].clone();
        }
    }
    let fz = if stop_variable.is_some() && local_sv.is_none() {
        StopResult::Never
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::literal::eval_region_literal;
    use blind_codec::{encode, Limits, Node, Row};
    use smallvec::smallvec;

    fn r(s: &[u32], g: &[u32], t: &[u32]) -> Node {
        Node::Ordinary(Row::new(
            SmallVec::from_slice(s),
            SmallVec::from_slice(g),
            SmallVec::from_slice(t),
        ))
    }
    fn cl(t: u32, g: &[u32], c: &[u32], body: Vec<Node>) -> Node {
        Node::Call {
            header: Row::new(
                smallvec![t],
                SmallVec::from_slice(g),
                SmallVec::from_slice(c),
            ),
            body,
        }
    }
    fn build_ir(nodes: &[Node]) -> (Arc<RegionIr>, Vec<u32>) {
        let (pid, order) = encode(nodes, &Limits::default()).unwrap();
        (
            Pool::default()
                .analyze(&pid, &Limits::default(), None)
                .unwrap(),
            order,
        )
    }
    fn check_parity(nodes: &[Node], orig_init: &[u64], horizons: &[u64]) {
        let (ir, order) = build_ir(nodes);
        let init: Vec<Nat> = order
            .iter()
            .map(|&o| Nat::from_u64(orig_init[o as usize]))
            .collect();
        let mut pool = Pool::default();
        let budget = pool.config().bit_budget;
        for &h in horizons {
            for sv in [None, Some(0), Some(init.len() - 1)] {
                let tn = Nat::from_u64(h);
                let fast = try_eval_lowered(&mut pool, &ir, &init, &tn, sv, &budget)
                    .unwrap()
                    .expect("lowered");
                let lit = eval_region_literal(&ir, &init, &tn, sv, &budget).unwrap();
                assert_eq!(
                    (fast.values, fast.steps, fast.terminated),
                    (lit.values, lit.steps, lit.terminated)
                );
                if lit.terminated {
                    assert_eq!(fast.first_zero, lit.first_zero);
                }
            }
        }
    }

    #[test]
    fn bounded_calls_gated_four_quota_cut_nested_and_2p72() {
        let gated = vec![
            cl(0, &[1], &[2], vec![r(&[3], &[4, 5], &[6, 7])]),
            r(&[6], &[], &[3]),
            r(&[7], &[], &[8]),
            r(&[8], &[], &[7]),
            r(&[2], &[], &[9]),
            r(&[9], &[], &[0]),
            r(&[10], &[], &[0, 11]),
            r(&[11], &[], &[10]),
        ];
        check_parity(&gated, &[3, 1, 0, 2, 1, 1, 0, 5, 0, 0, 1, 0], &[8, 25, 73]);
        let four = vec![
            cl(
                0,
                &[],
                &[1],
                vec![
                    r(&[6], &[], &[7]),
                    r(&[5], &[], &[6]),
                    r(&[4], &[], &[5]),
                    r(&[3], &[], &[4]),
                ],
            ),
            r(&[1], &[], &[2]),
            r(&[2], &[], &[0]),
            r(&[8], &[], &[3, 9]),
            r(&[9], &[], &[8]),
            r(&[7], &[], &[10]),
            r(&[10], &[], &[7]),
        ];
        check_parity(&four, &[4, 0, 0, 1, 0, 0, 0, 5, 1, 0, 0], &[8, 31, 64]);
        let quota = vec![
            cl(
                0,
                &[],
                &[1],
                vec![r(&[2], &[], &[3, 4]), r(&[3], &[], &[2])],
            ),
            r(&[1], &[], &[0]),
            r(&[4], &[], &[5]),
            r(&[5], &[], &[4]),
        ];
        check_parity(&quota, &[3, 0, 2, 0, 5, 0], &[8, 20, 64]);
        let (ir_q, ord_q) = build_ir(&quota);
        let init_q: Vec<Nat> = ord_q
            .iter()
            .map(|&o| Nat::from_u64([3, 0, 2, 0, 5, 0][o as usize]))
            .collect();
        let mut pool = Pool::default();
        let budget = pool.config().bit_budget;
        let r72 = try_eval_lowered(
            &mut pool,
            &ir_q,
            &init_q,
            &Nat::from_u128(1u128 << 72),
            None,
            &budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            r72.values[ord_q.iter().position(|&o| o == 4).unwrap()],
            Nat::from_u128(5 + 6 * (1u128 << 72))
        );
        let cut = vec![
            cl(0, &[2], &[1], vec![r(&[2, 3], &[], &[4, 5])]),
            r(&[5], &[], &[2, 3]),
            r(&[4, 6], &[], &[7, 8]),
            r(&[8], &[], &[6]),
            r(&[7], &[], &[9]),
            r(&[9], &[], &[7]),
        ];
        check_parity(&cut, &[11, 0, 1, 1, 0, 0, 1, 3, 0, 0], &[8, 25, 64]);
        let nested = vec![
            cl(
                0,
                &[],
                &[1],
                vec![cl(2, &[3], &[4], vec![r(&[3, 5], &[], &[6, 7])])],
            ),
            r(&[7], &[], &[3, 5]),
            r(&[4], &[], &[2]),
            r(&[1], &[], &[8]),
            r(&[8], &[], &[0]),
            r(&[6], &[], &[9]),
            r(&[9], &[], &[6]),
        ];
        check_parity(&nested, &[5, 0, 3, 1, 0, 1, 3, 0, 0, 0], &[8, 25, 64]);
    }
}
