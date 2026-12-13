use std::sync::Arc;

#[path = "decompose_split.rs"]
mod decompose_split;
pub use decompose_split::{
    classify_l0_topology, find_synchronized_pair, has_finite_prefix_to_covered,
    is_parametric_guard_covered, resolve_unguarded_linear_pass, strip_readonly_guards,
};

use crate::ir::{CompactOp, RegionIr, RegionItem};
use crate::lower::region_from_flat_ops;

/// Classification of an L0 component following the author's clean structural partition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResourceLoopKind {
    /// Type A: removing deltas leaves an acyclic D0 background; the delta itself closes the loop.
    DeltaClosed,
    /// Type B: the non-finite delta source already sits in or downstream of an ordinary D0 cycle.
    AutonomousD0,
    /// Both Type A and Type B feedback patterns appear in the same component.
    Mixed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum L0Topology {
    PureD0,
    Nonrenewable,
    FiniteSupply {
        finite_vars: Vec<u32>,
    },
    ResourceLoop {
        kind: ResourceLoopKind,
        finite_sources: Vec<u32>,
    },
    GeneralL0,
}

/// Union-Find component extracted from a `RegionIr`.
#[derive(Debug, Clone)]
pub struct ComponentPart {
    pub region: Arc<RegionIr>,
    /// Local variable `0..region.width` -> parent/root variable coordinate.
    pub local_to_parent: Vec<u32>,
    /// Subset of local coordinates that are shared additive write-only sinks in parent.
    pub additive_local_sinks: Vec<u32>,
}

/// Full structural decomposition of a `RegionIr`.
#[derive(Debug, Clone)]
pub struct RegionDecomposition {
    pub parts: Vec<ComponentPart>,
    /// Variables in root that are never written anywhere.
    pub untouched_vars: Vec<u32>,
    /// Variables in root that are written (targets/counters) and never read/consumed.
    pub write_only_sinks: Vec<u32>,
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

/// Partition a `RegionIr` into independent components, separating read-only guards
/// and shared additive write-only sinks (`writes & !reads`).
#[must_use]
pub fn decompose_region(region: &RegionIr) -> RegionDecomposition {
    let w = region.width;
    let mut is_write_only = vec![false; w];
    for v in region.ports.write_only() {
        is_write_only[v as usize] = true;
    }
    let mut is_written = vec![false; w];
    for v in region.ports.writes() {
        is_written[v as usize] = true;
    }

    let mut untouched_vars = Vec::new();
    for (v, &wr) in is_written.iter().enumerate() {
        if !wr {
            untouched_vars.push(v as u32);
        }
    }

    // Flatten items into execution units: each ordinary op is one unit, each CallNode is one unit.
    enum Unit<'a> {
        Op(CompactOp),
        Call(&'a RegionItem),
    }

    let mut units: Vec<Unit<'_>> = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    units.push(Unit::Op(op));
                }
            }
            RegionItem::CallNode { .. } => units.push(Unit::Call(item)),
        }
    }

    let mut uf = UnionFind::new(units.len());
    // Track all units that touch each mutable non-write-only variable.
    let mut var_owner: Vec<Option<usize>> = vec![None; w];
    let mut unit_vars: Vec<Vec<u32>> = Vec::with_capacity(units.len());

    for (uid, unit) in units.iter().enumerate() {
        let mut touched = Vec::new();
        match unit {
            Unit::Op(op) => {
                for &v in op.src_slice() {
                    touched.push(v);
                }
                for &v in op.guard_slice() {
                    if is_written[v as usize] {
                        touched.push(v);
                    }
                }
                for &v in op.target_slice() {
                    if !is_write_only[v as usize] {
                        touched.push(v);
                    }
                }
            }
            Unit::Call(RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            }) => {
                touched.push(*timer);
                if let Some(g) = *guard {
                    if is_written[g as usize] {
                        touched.push(g);
                    }
                }
                if let Some(c) = *counter {
                    if !is_write_only[c as usize] {
                        touched.push(c);
                    }
                }
                for lv in child.ports.writes() {
                    let pv = local_to_parent[lv as usize];
                    if !is_write_only[pv as usize] {
                        touched.push(pv);
                    }
                }
                for lv in child.ports.reads() {
                    let pv = local_to_parent[lv as usize];
                    if is_written[pv as usize] {
                        touched.push(pv);
                    }
                }
            }
            Unit::Call(_) => unreachable!(),
        }

        for &v in &touched {
            if let Some(prev) = var_owner[v as usize] {
                uf.union(prev, uid);
            } else {
                var_owner[v as usize] = Some(uid);
            }
        }
        unit_vars.push(touched);
    }

    // Group units by root component preserving original execution order.
    let mut group_order: Vec<usize> = Vec::new();
    let mut root_to_group: Vec<Option<usize>> = vec![None; units.len()];
    let mut grouped_units: Vec<Vec<usize>> = Vec::new();

    for uid in 0..units.len() {
        let root = uf.find(uid);
        let gid = match root_to_group[root] {
            Some(g) => g,
            None => {
                let g = group_order.len();
                group_order.push(root);
                root_to_group[root] = Some(g);
                grouped_units.push(Vec::new());
                g
            }
        };
        grouped_units[gid].push(uid);
    }

    let mut parts = Vec::with_capacity(grouped_units.len());
    for group in grouped_units {
        let mut p2l: Vec<Option<u32>> = vec![None; w];
        let mut l2p: Vec<u32> = Vec::new();
        fn intern_var(p2l: &mut [Option<u32>], l2p: &mut Vec<u32>, pv: u32) -> u32 {
            if let Some(lv) = p2l[pv as usize] {
                lv
            } else {
                let lv = l2p.len() as u32;
                p2l[pv as usize] = Some(lv);
                l2p.push(pv);
                lv
            }
        }

        let mut nodes_out: Vec<blind_codec::Node> = Vec::new();
        let mut flat_ops_out: Vec<CompactOp> = Vec::new();
        let mut only_flat = true;

        for &uid in &group {
            match &units[uid] {
                Unit::Op(op) => {
                    let mut intern_slice = |sl: &[u32]| -> smallvec::SmallVec<[u32; 2]> {
                        sl.iter()
                            .map(|&v| intern_var(&mut p2l, &mut l2p, v))
                            .collect()
                    };
                    let (s, g, t) = (
                        intern_slice(op.src_slice()),
                        intern_slice(op.guard_slice()),
                        intern_slice(op.target_slice()),
                    );
                    if only_flat {
                        flat_ops_out.push(CompactOp::from_slices(&s, &g, &t));
                    }
                    nodes_out.push(blind_codec::Node::Ordinary(blind_codec::Row::new(s, g, t)));
                }
                Unit::Call(RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                }) => {
                    only_flat = false;
                    let mut hdr_s = smallvec::SmallVec::<[u32; 2]>::new();
                    let mut hdr_g = smallvec::SmallVec::<[u32; 2]>::new();
                    let mut hdr_t = smallvec::SmallVec::<[u32; 2]>::new();
                    hdr_s.push(intern_var(&mut p2l, &mut l2p, *timer));
                    if let Some(gv) = *guard {
                        hdr_g.push(intern_var(&mut p2l, &mut l2p, gv));
                    }
                    if let Some(cv) = *counter {
                        hdr_t.push(intern_var(&mut p2l, &mut l2p, cv));
                    }
                    let body_nodes = region_to_nodes(child, &mut |lv| {
                        intern_var(&mut p2l, &mut l2p, local_to_parent[lv as usize])
                    });
                    nodes_out.push(blind_codec::Node::Call {
                        header: blind_codec::Row::new(hdr_s, hdr_g, hdr_t),
                        body: body_nodes,
                    });
                }
                Unit::Call(_) => unreachable!(),
            }
        }

        let part_region = if only_flat {
            region_from_flat_ops(flat_ops_out, l2p.len())
        } else {
            // `intern_var` ran in exact AST traversal order (header then body),
            // matching `lower_tree`'s `collect_parent_vars_in_order` even when
            // `local_to_parent` was compacted/reordered (e.g. by `hier_hoist`).
            crate::lower::lower_tree(&nodes_out).expect("valid lowered component")
        };
        let additive_local_sinks: Vec<u32> = l2p
            .iter()
            .enumerate()
            .filter_map(|(lv, &pv)| is_write_only[pv as usize].then_some(lv as u32))
            .collect();

        parts.push(ComponentPart {
            region: part_region,
            local_to_parent: l2p,
            additive_local_sinks,
        });
    }

    RegionDecomposition {
        parts,
        untouched_vars,
        write_only_sinks: region.ports.write_only().collect(),
    }
}

fn region_to_nodes(
    region: &RegionIr,
    map_var: &mut dyn FnMut(u32) -> u32,
) -> Vec<blind_codec::Node> {
    let mut out = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let mut map_s = |sl: &[u32]| -> smallvec::SmallVec<[u32; 2]> {
                        sl.iter().map(|&v| map_var(v)).collect()
                    };
                    let (s, g, t) = (
                        map_s(op.src_slice()),
                        map_s(op.guard_slice()),
                        map_s(op.target_slice()),
                    );
                    out.push(blind_codec::Node::Ordinary(blind_codec::Row::new(s, g, t)));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let mut s = smallvec::SmallVec::<[u32; 2]>::new();
                s.push(map_var(*timer));
                let mut g = smallvec::SmallVec::<[u32; 2]>::new();
                if let Some(gv) = *guard {
                    g.push(map_var(gv));
                }
                let mut t = smallvec::SmallVec::<[u32; 2]>::new();
                if let Some(cv) = *counter {
                    t.push(map_var(cv));
                }
                let body = region_to_nodes(child, &mut |lv| map_var(local_to_parent[lv as usize]));
                out.push(blind_codec::Node::Call {
                    header: blind_codec::Row::new(s, g, t),
                    body,
                });
            }
        }
    }
    out
}

#[inline]
fn slice_bitmask(slice: &[u32]) -> u64 {
    slice.iter().fold(0u64, |m, &v| m | (1u64 << v))
}

fn clear_le_col(le: &mut [u64], mz: &[bool], col: usize) {
    for (u, row) in le.iter_mut().enumerate() {
        if u != col && !mz[u] {
            *row &= !(1u64 << col);
        }
    }
}

fn mark_var_zero(
    v: usize,
    unguarded: bool,
    guards: &[u32],
    mz: &mut [bool],
    cond_mz: &mut [smallvec::SmallVec<[u64; 4]>],
    le: &mut [u64],
) {
    if unguarded {
        mz[v] = true;
        if !le.is_empty() {
            cond_mz[v].clear();
            le[v] = !0u64;
            clear_le_col(le, mz, v);
        }
    } else if !le.is_empty() {
        let gm = slice_bitmask(guards);
        if cond_mz[v].len() < 4 && !cond_mz[v].contains(&gm) {
            cond_mz[v].push(gm);
        }
    }
}

fn simulate_pass_must_zero(ops: &[CompactOp], mz_entry: &[bool]) -> (Vec<bool>, Vec<CompactOp>) {
    let width = mz_entry.len();
    let track = width <= 64;
    let mut mz = mz_entry.to_vec();
    let mut cond_mz = vec![smallvec::SmallVec::<[u64; 4]>::new(); if track { width } else { 0 }];
    let mut le: Vec<u64> = if track {
        (0..width)
            .map(|u| if mz[u] { !0u64 } else { 1u64 << u })
            .collect()
    } else {
        Vec::new()
    };
    let mut out = Vec::with_capacity(ops.len());
    for &op in ops {
        let (gs, ss, ts) = (op.guard_slice(), op.src_slice(), op.target_slice());
        let req = if track {
            slice_bitmask(ss) | slice_bitmask(gs)
        } else {
            0
        };
        if gs.iter().chain(ss).any(|&r| {
            mz[r as usize] || (track && cond_mz[r as usize].iter().any(|&gm| (gm & req) == gm))
        }) {
            continue;
        }
        out.push(op);
        let tgt_mask = if track { slice_bitmask(ts) } else { 0 };
        if !op.is_delta() && op.nsrc == 1 {
            let s = op.sources[0] as usize;
            mark_var_zero(s, op.nguard == 0, gs, &mut mz, &mut cond_mz, &mut le);
            if track && op.nguard > 0 {
                clear_le_col(&mut le, &mz, s);
            }
        } else if op.is_delta() && track {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let (a_le_b, b_le_a) = (((le[a] >> b) & 1) != 0, ((le[b] >> a) & 1) != 0);
            if a_le_b {
                mark_var_zero(a, op.nguard == 0, gs, &mut mz, &mut cond_mz, &mut le);
            }
            if b_le_a {
                mark_var_zero(b, op.nguard == 0, gs, &mut mz, &mut cond_mz, &mut le);
            }
            clear_le_col(&mut le, &mz, a);
            clear_le_col(&mut le, &mz, b);
        }
        for &t in ts {
            mz[t as usize] = false;
            if track {
                le[t as usize] &= tgt_mask | (1u64 << t);
                cond_mz[t as usize].clear();
            }
        }
        if track && tgt_mask != 0 {
            cond_mz
                .iter_mut()
                .for_each(|r| r.retain(|gm| (*gm & tgt_mask) == 0));
        }
    }
    (mz, out)
}

/// Static intra-pass dead-op elimination using exact sequential `must_zero` tracking.
///
/// An unguarded D0 instruction `(s || T)` unconditionally empties `s` into `T` on every pass.
/// Any subsequent instruction in the pass reading `s` as a source or guard (before `s` is written
/// again) is permanently dead on all inputs across all passes.
#[must_use]
pub fn prune_dead_at_cut(ops: &[CompactOp], width: usize) -> Vec<CompactOp> {
    simulate_pass_must_zero(ops, &vec![false; width]).1
}

/// Compute the greatest inductive post-Pass-1 guaranteed-zero set `mz_inv` and surviving ops.
#[must_use]
pub fn post_pass1_mz_inv(ops: &[CompactOp], width: usize) -> (Vec<bool>, Vec<CompactOp>) {
    let (mut mz_inv, ops_p1) = simulate_pass_must_zero(ops, &vec![false; width]);
    loop {
        let (mz_out, surviving) = simulate_pass_must_zero(&ops_p1, &mz_inv);
        let mut shrunk = false;
        for v in 0..width {
            if mz_inv[v] && !mz_out[v] {
                mz_inv[v] = false;
                shrunk = true;
            }
        }
        if !shrunk {
            return (mz_inv, surviving);
        }
    }
}

/// Cross-pass guaranteed-zero pruning for passes `k >= 2`.
///
/// Simulates Pass 1 from an unconstrained entry state to obtain the guaranteed-zero set at the end
/// of Pass 1, then computes the greatest inductive invariant `mz_inv` preserved across every
/// subsequent pass `k >= 2`. Returns `Some(surviving_ops)` whenever strictly fewer ops survive.
#[must_use]
pub fn prune_post_pass1(ops: &[CompactOp], width: usize) -> Option<Vec<CompactOp>> {
    let (_, surviving) = post_pass1_mz_inv(ops, width);
    (surviving.len() < ops.len()).then_some(surviving)
}
