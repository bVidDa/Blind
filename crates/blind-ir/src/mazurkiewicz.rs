//! Shared Mazurkiewicz commutation and op-level sliding across `CallNode`s over `RegionIr`.
//! Zero-float, `wasm32`-clean, supports arbitrary region widths (`width <= 128` fast bitmask path
//! and `PortSignature` / direct-slice fallback for `width > 128`).

use core::cmp::Ordering;
use std::sync::Arc;

use crate::hash::Hasher128;
use crate::ir::{CompactOp, PortIds, PortSignature, RegionIr, RegionItem};

/// 128-variable bitmask triple `[reads, consumes, writes]` for fast Mazurkiewicz checks.
pub type Ports128 = [u128; 3];

#[inline]
fn mask_bits(vars: impl Iterator<Item = u32>, map: Option<&[u32]>) -> u128 {
    vars.fold(0u128, |m, v| {
        let coord = map.map_or(v, |p| p[v as usize]);
        debug_assert!(coord < 128, "Ports128 requires coord < 128, got {coord}");
        m | (1u128 << coord)
    })
}

/// Bitmask port summary `[reads, consumes, writes]` of a single ordinary op (`width <= 128`).
#[inline]
#[must_use]
pub fn op_ports(op: &CompactOp) -> Ports128 {
    let s = mask_bits(op.src_slice().iter().copied(), None);
    let g = mask_bits(op.guard_slice().iter().copied(), None);
    let t = mask_bits(op.target_slice().iter().copied(), None);
    [s | g, s, s | t]
}

/// Bitmask port summary `[reads, consumes, writes]` of a `RegionItem` (`width <= 128`).
#[must_use]
pub fn item_ports(item: &RegionItem) -> Ports128 {
    match item {
        RegionItem::FlatBlock(ops) => ops.iter().fold([0; 3], |a, o| {
            let b = op_ports(o);
            [a[0] | b[0], a[1] | b[1], a[2] | b[2]]
        }),
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => {
            debug_assert!(*timer < 128);
            let tb = 1u128 << *timer;
            let gb = guard.map_or(0, |x| {
                debug_assert!(x < 128);
                1u128 << x
            });
            let cb = counter.map_or(0, |x| {
                debug_assert!(x < 128);
                1u128 << x
            });
            [
                tb | gb | mask_bits(child.ports.reads(), Some(local_to_parent)),
                tb | mask_bits(child.ports.consumes(), Some(local_to_parent)),
                tb | cb | mask_bits(child.ports.writes(), Some(local_to_parent)),
            ]
        }
    }
}

/// Exact Mazurkiewicz commutation: `(W_a ∩ R_b)==0 && (W_b ∩ R_a)==0 && (C_a ∩ C_b)==0`.
#[inline]
#[must_use]
pub const fn ports_commute(a: Ports128, b: Ports128) -> bool {
    (a[2] & b[0]) == 0 && (b[2] & a[0]) == 0 && (a[1] & b[1]) == 0
}

#[inline]
fn sorted_disjoint(mut a: PortIds<'_>, mut b: PortIds<'_>) -> bool {
    let (mut va, mut vb) = (a.next(), b.next());
    while let (Some(x), Some(y)) = (va, vb) {
        match x.cmp(&y) {
            Ordering::Equal => return false,
            Ordering::Less => va = a.next(),
            Ordering::Greater => vb = b.next(),
        }
    }
    true
}

/// Exact width-agnostic Mazurkiewicz commutation between two `CompactOp`s.
#[inline]
fn ops_commute_general(a: &CompactOp, b: &CompactOp) -> bool {
    let a_reads = |v: u32| a.src_slice().contains(&v) || a.guard_slice().contains(&v);
    let b_reads = |v: u32| b.src_slice().contains(&v) || b.guard_slice().contains(&v);
    let a_writes_disjoint_b_reads = a
        .src_slice()
        .iter()
        .chain(a.target_slice())
        .all(|&v| !b_reads(v));
    let b_writes_disjoint_a_reads = b
        .src_slice()
        .iter()
        .chain(b.target_slice())
        .all(|&v| !a_reads(v));
    let consumes_disjoint = a.src_slice().iter().all(|v| !b.src_slice().contains(v));
    a_writes_disjoint_b_reads && b_writes_disjoint_a_reads && consumes_disjoint
}

/// Exact Mazurkiewicz commutation between two `RegionItem`s for arbitrary `width`.
#[must_use]
pub fn items_commute_general(width: usize, a: &RegionItem, b: &RegionItem) -> bool {
    if width <= 128 {
        return ports_commute(item_ports(a), item_ports(b));
    }
    let pa = PortSignature::from_items(width, core::slice::from_ref(a));
    let pb = PortSignature::from_items(width, core::slice::from_ref(b));
    sorted_disjoint(pa.writes(), pb.reads())
        && sorted_disjoint(pb.writes(), pa.reads())
        && sorted_disjoint(pa.consumes(), pb.consumes())
}

/// Exact Mazurkiewicz commutation between a single `CompactOp` and a `RegionItem` for arbitrary `width`.
#[must_use]
pub fn op_commutes_with_item(width: usize, op: &CompactOp, item: &RegionItem) -> bool {
    if width <= 128 {
        return ports_commute(op_ports(op), item_ports(item));
    }
    match item {
        RegionItem::FlatBlock(ops) => ops.iter().all(|o| ops_commute_general(op, o)),
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => {
            let op_reads = |v: u32| op.src_slice().contains(&v) || op.guard_slice().contains(&v);
            let op_writes = |v: u32| op.src_slice().contains(&v) || op.target_slice().contains(&v);
            let op_consumes = |v: u32| op.src_slice().contains(&v);
            if op_writes(*timer) || op_reads(*timer) || op_consumes(*timer) {
                return false;
            }
            if guard.is_some_and(&op_writes) || counter.is_some_and(&op_reads) {
                return false;
            }
            child
                .ports
                .reads()
                .all(|v| !op_writes(local_to_parent[v as usize]))
                && child
                    .ports
                    .writes()
                    .all(|v| !op_reads(local_to_parent[v as usize]))
                && child
                    .ports
                    .consumes()
                    .all(|v| !op_consumes(local_to_parent[v as usize]))
        }
    }
}

/// Construct a canonical `RegionIr` from `(width, items)` matching `lower.rs` hashing and ports.
#[must_use]
pub fn build_region_from_items(width: usize, mut items: Vec<RegionItem>) -> Arc<RegionIr> {
    let depth = items
        .iter()
        .filter_map(|it| match it {
            RegionItem::CallNode { child, .. } => Some(child.depth + 1),
            RegionItem::FlatBlock(_) => None,
        })
        .max()
        .unwrap_or(0);
    let (mut has_deltas, mut has_guards, mut has_calls) = (false, false, false);
    let mut h = Hasher128::new();
    h.write_u64(width as u64);
    h.write_u64(depth as u64);
    h.write_u64(items.len() as u64);
    for item in &mut items {
        match item {
            RegionItem::FlatBlock(ops) => {
                ops.shrink_to_fit();
                h.write_u8(0);
                h.write_u64(ops.len() as u64);
                for op in ops.iter() {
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
                local_to_parent.shrink_to_fit();
                has_calls = true;
                has_deltas |= child.has_deltas;
                has_guards |= guard.is_some() || child.has_guards;
                h.write_u8(1);
                h.write_u32(*timer);
                h.write_u8(u8::from(guard.is_some()));
                if let Some(g) = guard {
                    h.write_u32(*g);
                }
                h.write_u8(u8::from(counter.is_some()));
                if let Some(c) = counter {
                    h.write_u32(*c);
                }
                h.write_bytes(&child.ir_hash.0);
                h.write_u64(local_to_parent.len() as u64);
                for &p in local_to_parent.iter() {
                    h.write_u32(p);
                }
            }
        }
    }
    items.shrink_to_fit();
    let ports = PortSignature::from_items(width, &items);
    Arc::new(RegionIr {
        ir_hash: h.finish(),
        width,
        depth,
        has_deltas,
        has_guards,
        has_calls,
        items,
        ports,
    })
}

fn coalesce_flat_blocks(items: &mut Vec<RegionItem>) -> bool {
    let orig_len = items.len();
    let mut out: Vec<RegionItem> = Vec::with_capacity(orig_len);
    for item in items.drain(..) {
        match item {
            RegionItem::FlatBlock(ops) if ops.is_empty() => {}
            RegionItem::FlatBlock(mut ops) => {
                if let Some(RegionItem::FlatBlock(prev)) = out.last_mut() {
                    prev.append(&mut ops);
                } else {
                    out.push(RegionItem::FlatBlock(ops));
                }
            }
            call => out.push(call),
        }
    }
    let changed = out.len() != orig_len;
    *items = out;
    changed
}

fn slide_ops_left(width: usize, items: &mut [RegionItem]) -> bool {
    let mut moved = false;
    for i in 1..items.len() {
        if !matches!(items[i], RegionItem::FlatBlock(_)) {
            continue;
        }
        let ops = match &mut items[i] {
            RegionItem::FlatBlock(v) => core::mem::take(v),
            RegionItem::CallNode { .. } => unreachable!(),
        };
        let mut kept = Vec::with_capacity(ops.len());
        for op in ops {
            let mut target = None;
            if kept.iter().all(|prev| ops_commute_general(&op, prev)) {
                for j in (0..i).rev() {
                    if matches!(items[j], RegionItem::FlatBlock(_)) {
                        target = Some(j);
                    }
                    if !op_commutes_with_item(width, &op, &items[j]) {
                        break;
                    }
                }
            }
            if let Some(dst_idx) = target {
                if let RegionItem::FlatBlock(dst) = &mut items[dst_idx] {
                    dst.push(op);
                }
                moved = true;
            } else {
                kept.push(op);
            }
        }
        items[i] = RegionItem::FlatBlock(kept);
    }
    moved
}

fn slide_whole_blocks_right(width: usize, items: &mut Vec<RegionItem>) -> bool {
    for i in 0..items.len() {
        if !matches!(items[i], RegionItem::FlatBlock(_)) {
            continue;
        }
        let mut target = None;
        for j in (i + 1)..items.len() {
            if matches!(items[j], RegionItem::FlatBlock(_)) {
                target = Some(j);
                break;
            }
            if !items_commute_general(width, &items[i], &items[j]) {
                break;
            }
        }
        if let Some(j) = target {
            if let RegionItem::FlatBlock(mut left) = items.remove(i) {
                if let RegionItem::FlatBlock(right) = &mut items[j - 1] {
                    left.append(right);
                    *right = left;
                }
            }
            return true;
        }
    }
    false
}

/// Op-level Mazurkiewicz sliding across `CallNode`s + coalescing adjacent `FlatBlock`s.
/// Returns `Some(simplified)` iff any op moved, block merged, or nested child changed.
#[must_use]
pub fn slide_ops_mazurkiewicz(region: &RegionIr) -> Option<Arc<RegionIr>> {
    let mut changed = false;
    let mut items: Vec<RegionItem> = region
        .items
        .iter()
        .map(|it| match it {
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let next_child = if let Some(nc) = slide_ops_mazurkiewicz(child) {
                    changed = true;
                    nc
                } else {
                    Arc::clone(child)
                };
                RegionItem::CallNode {
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    child: next_child,
                    local_to_parent: local_to_parent.clone(),
                }
            }
            RegionItem::FlatBlock(ops) => RegionItem::FlatBlock(ops.clone()),
        })
        .collect();

    loop {
        let mut progress = coalesce_flat_blocks(&mut items);
        if slide_ops_left(region.width, &mut items) {
            progress = true;
            coalesce_flat_blocks(&mut items);
        }
        if slide_whole_blocks_right(region.width, &mut items) {
            progress = true;
            coalesce_flat_blocks(&mut items);
        }
        if !progress {
            break;
        }
        changed = true;
    }

    changed.then(|| build_region_from_items(region.width, items))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lower_tree, region_from_flat_ops};
    use blind_bigint::Nat;
    use blind_codec::{decode, Limits};

    fn eval_region_u64(region: &RegionIr, state: &mut [u64]) {
        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops {
                        let ok = op.guard_slice().iter().all(|&g| state[g as usize] > 0)
                            && op.src_slice().iter().all(|&s| state[s as usize] > 0);
                        if !ok {
                            continue;
                        }
                        let amt = op
                            .src_slice()
                            .iter()
                            .map(|&s| state[s as usize])
                            .min()
                            .unwrap_or(0);
                        for &s in op.src_slice() {
                            state[s as usize] -= amt;
                        }
                        for &t in op.target_slice() {
                            state[t as usize] += amt;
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
                    if guard.is_some_and(|g| state[g as usize] == 0) {
                        continue;
                    }
                    let trips = state[*timer as usize];
                    state[*timer as usize] = 0;
                    if let Some(c) = counter {
                        state[*c as usize] += trips;
                    }
                    let mut sub = vec![0u64; child.width];
                    for (li, &pi) in local_to_parent.iter().enumerate() {
                        sub[li] = state[pi as usize];
                    }
                    for _ in 0..trips {
                        eval_region_u64(child, &mut sub);
                    }
                    for (li, &pi) in local_to_parent.iter().enumerate() {
                        state[pi as usize] = sub[li];
                    }
                }
            }
        }
    }

    #[test]
    fn partial_op_slide_and_right_coalesce_preserve_semantics() {
        // Call uses timer=0, counter=1, child touches parent var 2 -> 3.
        let child = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1])], 2);
        let call = RegionItem::CallNode {
            timer: 0,
            guard: None,
            counter: Some(1),
            child: Arc::clone(&child),
            local_to_parent: vec![2, 3],
        };
        let op_pre = CompactOp::from_slices(&[2], &[], &[3]);
        let op_indep = CompactOp::from_slices(&[4], &[], &[5]);
        let op_dep = CompactOp::from_slices(&[1], &[], &[2]);

        // Case 1: partial op-level slide across CallNode (op_indep slides left, op_dep stays).
        let r1 = build_region_from_items(
            6,
            vec![
                RegionItem::FlatBlock(vec![op_pre]),
                call.clone(),
                RegionItem::FlatBlock(vec![op_indep, op_dep]),
            ],
        );
        let s1 = slide_ops_mazurkiewicz(&r1).expect("op_indep should slide left across CallNode");
        assert!(slide_ops_mazurkiewicz(&s1).is_none());
        assert_eq!(s1.items.len(), 3);
        assert!(matches!(&s1.items[0], RegionItem::FlatBlock(v) if v == &[op_pre, op_indep]));
        assert!(matches!(&s1.items[2], RegionItem::FlatBlock(v) if v == &[op_dep]));
        for init in [[2, 1, 3, 0, 5, 1], [0, 4, 2, 1, 3, 2], [3, 2, 0, 5, 1, 0]] {
            let (mut a, mut b) = (init, init);
            eval_region_u64(&r1, &mut a);
            eval_region_u64(&s1, &mut b);
            assert_eq!(a, b);
        }

        // Case 2: whole prefix FlatBlock slides right into suffix, eliminating a FlatBlock.
        let r2 = build_region_from_items(
            6,
            vec![
                RegionItem::FlatBlock(vec![op_indep]),
                call,
                RegionItem::FlatBlock(vec![op_dep]),
            ],
        );
        let s2 = slide_ops_mazurkiewicz(&r2).expect("prefix FlatBlock should slide right");
        assert!(slide_ops_mazurkiewicz(&s2).is_none());
        assert_eq!(s2.items.len(), 2);
        assert!(matches!(&s2.items[1], RegionItem::FlatBlock(v) if v == &[op_indep, op_dep]));
        let (mut a, mut b) = ([2, 3, 1, 0, 4, 2], [2, 3, 1, 0, 4, 2]);
        eval_region_u64(&r2, &mut a);
        eval_region_u64(&s2, &mut b);
        assert_eq!(a, b);
    }

    #[test]
    fn build_region_hash_matches_lower_and_l1_corpus_equiv() {
        let lim = Limits::l1();
        let mut slid = 0usize;
        for pid in (1u64..=256).chain(10_000_000u64..10_002_048) {
            let tree = decode(&Nat::from_u64(pid), &lim, None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            let rebuilt = build_region_from_items(ir.width, ir.items.clone());
            assert_eq!(rebuilt.ir_hash, ir.ir_hash);
            assert_eq!(rebuilt.ports, ir.ports);
            if let Some(opt) = slide_ops_mazurkiewicz(&ir) {
                slid += 1;
                assert!(slide_ops_mazurkiewicz(&opt).is_none());
                let mut a = vec![2u64; ir.width];
                let mut b = a.clone();
                eval_region_u64(&ir, &mut a);
                eval_region_u64(&opt, &mut b);
                assert_eq!(a, b, "semantic mismatch on L1 PID {pid}");
            }
        }
        assert!(slid > 0);
    }

    #[test]
    fn width_over_128_commutation_and_sliding_safe() {
        let width = 160usize;
        let child = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1])], 2);
        let call = RegionItem::CallNode {
            timer: 130,
            guard: Some(131),
            counter: Some(132),
            child,
            local_to_parent: vec![133, 134],
        };
        let op_indep = CompactOp::from_slices(&[140], &[141], &[142]);
        let op_dep = CompactOp::from_slices(&[132], &[], &[145]);
        assert!(op_commutes_with_item(width, &op_indep, &call));
        assert!(!op_commutes_with_item(width, &op_dep, &call));
        assert!(items_commute_general(
            width,
            &RegionItem::FlatBlock(vec![op_indep]),
            &call
        ));
        assert!(!items_commute_general(
            width,
            &RegionItem::FlatBlock(vec![op_dep]),
            &call
        ));

        let reg = build_region_from_items(
            width,
            vec![
                RegionItem::FlatBlock(vec![CompactOp::from_slices(&[133], &[], &[135])]),
                call,
                RegionItem::FlatBlock(vec![op_indep, op_dep]),
            ],
        );
        let slid = slide_ops_mazurkiewicz(&reg).expect("wide op_indep should slide left");
        assert!(slide_ops_mazurkiewicz(&slid).is_none());
        let mut a = vec![2u64; width];
        let mut b = a.clone();
        eval_region_u64(&reg, &mut a);
        eval_region_u64(&slid, &mut b);
        assert_eq!(a, b);
    }
}
