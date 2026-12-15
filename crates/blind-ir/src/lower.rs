use blind_codec::{CodecError, Node, Row};
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::hash::{Hasher128, IrHash};
use crate::ir::{CompactOp, PortSignature, RegionIr, RegionItem};

fn sort_pair(slice: &[u32]) -> [u32; 2] {
    let mut arr = [0u32; 2];
    for (i, &v) in slice.iter().enumerate() {
        arr[i] = v;
    }
    if slice.len() == 2 && arr[0] > arr[1] {
        arr.swap(0, 1);
    }
    arr
}

fn canonical_op(row: &Row) -> CompactOp {
    let s = sort_pair(&row.sources);
    let g = sort_pair(&row.guards);
    let t = sort_pair(&row.targets);
    CompactOp {
        sources: s,
        guards: g,
        targets: t,
        nsrc: row.sources.len() as u8,
        nguard: row.guards.len() as u8,
        ntarget: row.targets.len() as u8,
    }
}

// Each word tracks reads, consumes and writes for 64 consecutive variables.
// The inline instantiation keeps this triple in registers.
fn collect_ports<const INLINE: bool>(words: &mut [[u64; 3]], items: &[RegionItem]) {
    let mut mark = |v: u32, read: bool, consume: bool, write: bool| {
        let i = if INLINE { 0 } else { (v >> 6) as usize };
        let [r, c, w] = &mut words[i];
        let bit = 1u64 << (v & 63);
        if read {
            *r |= bit;
        }
        if consume {
            *c |= bit;
        }
        if write {
            *w |= bit;
        }
    };
    for item in items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &v in op.src_slice() {
                        mark(v, true, true, true);
                    }
                    for &v in op.guard_slice() {
                        mark(v, true, false, false);
                    }
                    for &v in op.target_slice() {
                        mark(v, false, false, true);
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
                mark(*timer, true, true, true);
                if let Some(g) = *guard {
                    mark(g, true, false, false);
                }
                if let Some(c) = *counter {
                    mark(c, false, false, true);
                }
                for v in child.ports.reads() {
                    mark(local_to_parent[v as usize], true, false, false);
                }
                for v in child.ports.consumes() {
                    mark(local_to_parent[v as usize], false, true, false);
                }
                for v in child.ports.writes() {
                    mark(local_to_parent[v as usize], false, false, true);
                }
            }
        }
    }
}

impl PortSignature {
    /// Summarize normalized operations and remap nested CALL ports to parent coordinates.
    #[must_use]
    pub fn from_items(width: usize, items: &[RegionItem]) -> Self {
        if width <= 64 {
            let mut word = [[0; 3]];
            collect_ports::<true>(&mut word, items);
            let [[r, c, w]] = word;
            return Self::from_masks(r, c, w, w & !r);
        }
        let mut words = vec![[0; 3]; width.div_ceil(64)];
        collect_ports::<false>(&mut words, items);
        Self::from_wide_words(&words)
    }

    pub(crate) fn from_wide_words(words: &[[u64; 3]]) -> Self {
        // Count before allocating. A wide region can be very sparse.
        let mut sizes = [0usize; 4];
        for &[r, c, w] in words {
            for (size, mask) in sizes.iter_mut().zip([r, c, w, w & !r]) {
                *size += mask.count_ones() as usize;
            }
        }
        let [r, c, w, o] = sizes;
        let mut ids = Vec::with_capacity(r + c + w + o);
        for set in 0..4 {
            for (i, &[reads, consumes, writes]) in words.iter().enumerate() {
                let mut mask = [reads, consumes, writes, writes & !reads][set];
                while mask != 0 {
                    ids.push((i as u32) * 64 + mask.trailing_zeros());
                    mask &= mask - 1;
                }
            }
        }
        Self::packed([0; 4], ids, [r, r + c, r + c + w])
    }
}

fn hash_region(width: usize, depth: usize, items: &[RegionItem]) -> IrHash {
    let mut h = Hasher128::new();
    h.write_u64(width as u64);
    h.write_u64(depth as u64);
    h.write_u64(items.len() as u64);
    for item in items {
        match item {
            RegionItem::FlatBlock(ops) => {
                h.write_u8(0);
                h.write_u64(ops.len() as u64);
                for op in ops {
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
                for &p in local_to_parent {
                    h.write_u32(p);
                }
            }
        }
    }
    h.finish()
}

fn record_parent_var(
    v: u32,
    blocked: &BTreeSet<u32>,
    parent_map: &mut FxHashMap<u32, u32>,
    local_to_parent: &mut Vec<u32>,
) -> Result<(), CodecError> {
    if blocked.contains(&v) {
        return Err(CodecError::InvalidTree(
            "ancestor controls are inaccessible".to_string(),
        ));
    }
    if let std::collections::hash_map::Entry::Vacant(e) = parent_map.entry(v) {
        let idx = local_to_parent.len() as u32;
        e.insert(idx);
        local_to_parent.push(v);
    }
    Ok(())
}

fn collect_parent_vars_in_order(
    nodes: &[Node],
    blocked: &BTreeSet<u32>,
    parent_map: &mut FxHashMap<u32, u32>,
    local_to_parent: &mut Vec<u32>,
) -> Result<(), CodecError> {
    for node in nodes {
        match node {
            Node::Ordinary(row) => {
                row.validate_disjoint()?;
                for &v in row
                    .sources
                    .iter()
                    .chain(row.guards.iter())
                    .chain(row.targets.iter())
                {
                    record_parent_var(v, blocked, parent_map, local_to_parent)?;
                }
            }
            Node::Call { header, body } => {
                header.validate_disjoint()?;
                for &v in header
                    .sources
                    .iter()
                    .chain(header.guards.iter())
                    .chain(header.targets.iter())
                {
                    record_parent_var(v, blocked, parent_map, local_to_parent)?;
                }
                let mut child_blocked = blocked.clone();
                for &v in header.sources.iter().chain(header.targets.iter()) {
                    child_blocked.insert(v);
                }
                collect_parent_vars_in_order(body, &child_blocked, parent_map, local_to_parent)?;
            }
        }
    }
    Ok(())
}

fn remap_nodes_to_local(nodes: &[Node], map: &FxHashMap<u32, u32>) -> Vec<Node> {
    nodes
        .iter()
        .map(|node| match node {
            Node::Ordinary(row) => Node::Ordinary(Row {
                sources: row.sources.iter().map(|v| map[v]).collect(),
                guards: row.guards.iter().map(|v| map[v]).collect(),
                targets: row.targets.iter().map(|v| map[v]).collect(),
            }),
            Node::Call { header, body } => Node::Call {
                header: Row {
                    sources: header.sources.iter().map(|v| map[v]).collect(),
                    guards: header.guards.iter().map(|v| map[v]).collect(),
                    targets: header.targets.iter().map(|v| map[v]).collect(),
                },
                body: remap_nodes_to_local(body, map),
            },
        })
        .collect()
}

fn lower_normalized(nodes: &[Node]) -> Result<Arc<RegionIr>, CodecError> {
    if nodes.is_empty() {
        return Err(CodecError::InvalidTree("empty body".to_string()));
    }
    let mut max_var: u32 = 0;
    let is_flat_only = nodes.iter().all(|n| matches!(n, Node::Ordinary(_)));
    let mut items: Vec<RegionItem> = Vec::with_capacity(1);
    let mut current_flat: Vec<CompactOp> = if is_flat_only {
        Vec::with_capacity(nodes.len())
    } else {
        Vec::new()
    };
    let mut has_deltas = false;
    let mut has_guards = false;
    let mut has_calls = false;
    let mut max_child_depth = 0usize;

    for node in nodes {
        match node {
            Node::Ordinary(row) => {
                row.validate_disjoint()?;
                let op = canonical_op(row);
                for &v in op
                    .src_slice()
                    .iter()
                    .chain(op.guard_slice())
                    .chain(op.target_slice())
                {
                    max_var = max_var.max(v + 1);
                }
                has_deltas |= op.is_delta();
                has_guards |= op.nguard > 0;
                current_flat.push(op);
            }
            Node::Call { header, body } => {
                header.validate_disjoint()?;
                if !current_flat.is_empty() {
                    current_flat.shrink_to_fit();
                    items.push(RegionItem::FlatBlock(core::mem::take(&mut current_flat)));
                }
                has_calls = true;
                let timer = header.sources[0];
                let guard = header.guards.first().copied();
                let counter = header.targets.first().copied();
                max_var = max_var.max(timer + 1);
                if let Some(g) = guard {
                    has_guards = true;
                    max_var = max_var.max(g + 1);
                }
                if let Some(c) = counter {
                    max_var = max_var.max(c + 1);
                }

                // Collect parent-visible coordinates touched inside child body in first-appearance order,
                // then lower child body into its own local 0..child_width space!
                let mut blocked = BTreeSet::new();
                blocked.insert(timer);
                if let Some(c) = counter {
                    blocked.insert(c);
                }
                let mut local_map = FxHashMap::default();
                let mut local_to_parent = Vec::new();
                collect_parent_vars_in_order(body, &blocked, &mut local_map, &mut local_to_parent)?;
                for &pv in &local_to_parent {
                    max_var = max_var.max(pv + 1);
                }
                let local_body = remap_nodes_to_local(body, &local_map);
                let child = lower_normalized(&local_body)?;
                has_deltas |= child.has_deltas;
                has_guards |= child.has_guards;
                max_child_depth = max_child_depth.max(child.depth + 1);
                local_to_parent.shrink_to_fit();

                items.push(RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                });
            }
        }
    }
    if !current_flat.is_empty() {
        current_flat.shrink_to_fit();
        items.push(RegionItem::FlatBlock(current_flat));
    }
    items.shrink_to_fit();

    let width = max_var as usize;
    let depth = max_child_depth;
    let ports = PortSignature::from_items(width, &items);
    let ir_hash = hash_region(width, depth, &items);
    Ok(Arc::new(RegionIr {
        ir_hash,
        width,
        depth,
        has_deltas,
        has_guards,
        has_calls,
        items,
        ports,
    }))
}

/// Zero-allocation fast check whether `nodes` already uses canonical `0..width` variable labels
/// (`width <= 64`) with valid disjoint roles and no blocked ancestor-control accesses.
fn check_canonical_identity_u64(nodes: &[Node], blocked: u64, next_var: &mut u32) -> Option<bool> {
    for node in nodes {
        match node {
            Node::Ordinary(row) => {
                let mut row_mask = 0u64;
                for &v in row
                    .sources
                    .iter()
                    .chain(row.guards.iter())
                    .chain(row.targets.iter())
                {
                    if v >= 64 {
                        return None;
                    }
                    let bit = 1u64 << v;
                    if (row_mask & bit) != 0 || (blocked & bit) != 0 {
                        return None;
                    }
                    row_mask |= bit;
                    if v > *next_var {
                        return Some(false);
                    }
                    if v == *next_var {
                        *next_var += 1;
                    }
                }
            }
            Node::Call { header, body } => {
                let mut row_mask = 0u64;
                let mut child_blocked = blocked;
                for &v in header
                    .sources
                    .iter()
                    .chain(header.guards.iter())
                    .chain(header.targets.iter())
                {
                    if v >= 64 {
                        return None;
                    }
                    let bit = 1u64 << v;
                    if (row_mask & bit) != 0 || (blocked & bit) != 0 {
                        return None;
                    }
                    row_mask |= bit;
                    if v > *next_var {
                        return Some(false);
                    }
                    if v == *next_var {
                        *next_var += 1;
                    }
                }
                for &v in header.sources.iter().chain(header.targets.iter()) {
                    child_blocked |= 1u64 << v;
                }
                if !check_canonical_identity_u64(body, child_blocked, next_var)? {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

/// Lower a decoded AST into a canonical `RegionIr`.
pub fn lower_tree(nodes: &[Node]) -> Result<Arc<RegionIr>, CodecError> {
    let mut next_var = 0u32;
    if check_canonical_identity_u64(nodes, 0, &mut next_var) == Some(true) {
        return lower_normalized(nodes);
    }
    let mut map = FxHashMap::default();
    let mut order = Vec::new();
    collect_parent_vars_in_order(nodes, &BTreeSet::new(), &mut map, &mut order)?;
    let is_identity = order.iter().enumerate().all(|(i, &v)| v as usize == i);
    if is_identity {
        lower_normalized(nodes)
    } else {
        let normalized = remap_nodes_to_local(nodes, &map);
        lower_normalized(&normalized)
    }
}

/// Wrap a normalized flat instruction slice into a canonical `RegionIr`.
#[must_use]
pub fn region_from_flat_ops(mut ops: Vec<CompactOp>, width: usize) -> Arc<RegionIr> {
    ops.shrink_to_fit();
    let has_deltas = ops.iter().any(CompactOp::is_delta);
    let has_guards = ops.iter().any(|op| op.nguard > 0);
    let items = vec![RegionItem::FlatBlock(ops)];
    let ports = PortSignature::from_items(width, &items);
    let ir_hash = hash_region(width, 0, &items);
    Arc::new(RegionIr {
        ir_hash,
        width,
        depth: 0,
        has_deltas,
        has_guards,
        has_calls: false,
        items,
        ports,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_codec::{decode, Limits};

    fn assert_zero_slack(ir: &RegionIr) {
        assert_eq!(ir.items.capacity(), ir.items.len());
        for item in &ir.items {
            match item {
                RegionItem::FlatBlock(ops) => assert_eq!(ops.capacity(), ops.len()),
                RegionItem::CallNode {
                    child,
                    local_to_parent,
                    ..
                } => {
                    assert_eq!(local_to_parent.capacity(), local_to_parent.len());
                    assert_zero_slack(child);
                }
            }
        }
    }

    #[test]
    fn lowered_and_flat_regions_have_zero_vec_slack() {
        for pid in [1u64, 1771, 7_900_273, 10_000_007] {
            let nodes =
                decode(&blind_bigint::Nat::from_u64(pid), &Limits::default(), None).unwrap();
            let ir = lower_tree(&nodes).unwrap();
            assert_zero_slack(&ir);
        }
        let mut ops = Vec::with_capacity(64);
        ops.push(CompactOp::from_slices(&[0], &[], &[1]));
        ops.push(CompactOp::from_slices(&[1], &[], &[2]));
        let flat = region_from_flat_ops(ops, 3);
        assert_zero_slack(&flat);
    }
}
