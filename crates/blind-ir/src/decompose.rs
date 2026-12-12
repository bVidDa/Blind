use rustc_hash::FxHashSet;
use std::sync::Arc;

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

/// Compute Tarjan SCCs on a directed adjacency list `0..n`.
/// Returns `(scc_id_of_node, sccs_in_topological_reverse_order, has_self_loop)`.
fn tarjan_scc(adj: &[Vec<usize>]) -> (Vec<usize>, Vec<Vec<usize>>) {
    struct State<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap());
            }
        }

        if st.lowlink[v] == st.indices[v].unwrap() {
            let mut scc = Vec::new();
            loop {
                let w = st.stack.pop().unwrap();
                st.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            st.sccs.push(scc);
        }
    }

    let n = adj.len();
    let mut st = State {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    let mut node_to_scc = vec![0usize; n];
    for (sid, scc) in st.sccs.iter().enumerate() {
        for &v in scc {
            node_to_scc[v] = sid;
        }
    }
    (node_to_scc, st.sccs)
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

fn is_synchronized_pair(ops: &[CompactOp], u: u32, v: u32) -> bool {
    ops.iter().all(|op| {
        let tgt = op.target_slice();
        if tgt.contains(&u) != tgt.contains(&v) {
            return false;
        }
        if !op.is_delta() {
            let s = op.sources[0];
            s != u && s != v
        } else {
            let s0 = op.sources[0];
            let s1 = op.sources[1];
            (s0 == u && s1 == v)
                || (s0 == v && s1 == u)
                || (s0 != u && s0 != v && s1 != u && s1 != v)
        }
    })
}

/// Find a distinct variable pair `(u, v)` (`u < v`) appearing as the two sources of at least one
/// delta whose difference `state[u] - state[v]` is invariant across every cut of every pass.
#[must_use]
pub fn find_synchronized_pair(ops: &[CompactOp], width: usize) -> Option<(u32, u32)> {
    let mut seen: Vec<(u32, u32)> = Vec::new();
    for op in ops {
        if !op.is_delta() {
            continue;
        }
        let s0 = op.sources[0];
        let s1 = op.sources[1];
        if s0 == s1 || (s0 as usize) >= width || (s1 as usize) >= width {
            continue;
        }
        let pair = if s0 < s1 { (s0, s1) } else { (s1, s0) };
        if !seen.contains(&pair) {
            seen.push(pair);
        }
    }
    seen.into_iter()
        .find(|&(u, v)| is_synchronized_pair(ops, u, v))
}

fn try_resource_loop_from_finite(
    deltas: &[&CompactOp],
    is_finite: &[bool],
    d0_adj: &[Vec<usize>],
    d0_preds: &[Vec<usize>],
    width: usize,
) -> Option<L0Topology> {
    let mut finite_sources_set = FxHashSet::default();
    let mut other_sources = Vec::new();
    for d in deltas {
        let (s0, s1) = (d.sources[0], d.sources[1]);
        if !is_finite[s0 as usize] && !is_finite[s1 as usize] {
            return None;
        }
        for s in [s0, s1] {
            if is_finite[s as usize] {
                finite_sources_set.insert(s);
            } else {
                other_sources.push(s as usize);
            }
        }
    }
    let (_d0_scc_id, d0_sccs) = tarjan_scc(d0_adj);
    let mut reaches_d0_cycle = vec![false; width];
    for scc in d0_sccs.iter().rev() {
        let cyclic = scc.len() > 1 || d0_adj[scc[0]].contains(&scc[0]);
        for &v in scc {
            if cyclic || d0_preds[v].iter().any(|&p| reaches_d0_cycle[p]) {
                reaches_d0_cycle[v] = true;
            }
        }
    }
    let any_b = other_sources.iter().any(|&s| reaches_d0_cycle[s]);
    let any_a = other_sources.iter().any(|&s| !reaches_d0_cycle[s]);
    let kind = match (any_a, any_b) {
        (false, true) => ResourceLoopKind::AutonomousD0,
        (true, true) => ResourceLoopKind::Mixed,
        _ => ResourceLoopKind::DeltaClosed,
    };
    let mut finite_sources: Vec<u32> = finite_sources_set.into_iter().collect();
    finite_sources.sort_unstable();
    Some(L0Topology::ResourceLoop {
        kind,
        finite_sources,
    })
}

struct FlowAnalysis {
    d0_adj: Vec<Vec<usize>>,
    d0_preds: Vec<Vec<usize>>,
    writers_of: Vec<Vec<usize>>,
    is_strict_dag_finite: Vec<bool>,
}

fn all_writers_are_finite(ops: &[CompactOp], writer_indices: &[usize], is_finite: &[bool]) -> bool {
    writer_indices.iter().all(|&op_idx| {
        let op = &ops[op_idx];
        if op.is_delta() {
            is_finite[op.sources[0] as usize] || is_finite[op.sources[1] as usize]
        } else {
            op.nsrc == 1 && is_finite[op.sources[0] as usize]
        }
    })
}

fn analyze_flow(ops: &[CompactOp], width: usize) -> FlowAnalysis {
    let mut full_adj = vec![Vec::new(); width];
    let mut d0_adj = vec![Vec::new(); width];
    let mut d0_preds = vec![Vec::new(); width];
    let mut writers_of = vec![Vec::new(); width];
    for (op_idx, op) in ops.iter().enumerate() {
        for &t in op.target_slice() {
            writers_of[t as usize].push(op_idx);
        }
        for &s in op.src_slice() {
            for &t in op.target_slice() {
                full_adj[s as usize].push(t as usize);
                if !op.is_delta() {
                    d0_adj[s as usize].push(t as usize);
                    d0_preds[t as usize].push(s as usize);
                }
            }
        }
    }
    // Tarjan outputs SCCs in reverse topological order; `.rev()` visits in topological order.
    let (_full_scc_id, full_sccs) = tarjan_scc(&full_adj);
    let mut is_strict_dag_finite = vec![false; width];
    for scc in full_sccs.iter().rev() {
        if scc.len() == 1
            && !full_adj[scc[0]].contains(&scc[0])
            && all_writers_are_finite(ops, &writers_of[scc[0]], &is_strict_dag_finite)
        {
            is_strict_dag_finite[scc[0]] = true;
        }
    }
    FlowAnalysis {
        d0_adj,
        d0_preds,
        writers_of,
        is_strict_dag_finite,
    }
}

/// Classify a flat L0 component according to the author's topology map:
/// `PureD0` -> `Nonrenewable` -> `FiniteSupply` -> `ResourceLoop (Type A / Type B / Mixed)` -> `GeneralL0`.
#[must_use]
pub fn classify_l0_topology(ops: &[CompactOp], width: usize) -> L0Topology {
    let pruned_ops = prune_dead_at_cut(ops, width);
    let ops = &pruned_ops;
    let deltas: Vec<&CompactOp> = ops.iter().filter(|op| op.is_delta()).collect();
    if deltas.is_empty() {
        return L0Topology::PureD0;
    }
    let mut is_target = vec![false; width];
    for op in ops {
        for &t in op.target_slice() {
            is_target[t as usize] = true;
        }
    }
    if deltas
        .iter()
        .all(|d| d.src_slice().iter().all(|&s| !is_target[s as usize]))
    {
        return L0Topology::Nonrenewable;
    }
    let flow = analyze_flow(ops, width);
    if deltas.iter().all(|d| {
        d.src_slice()
            .iter()
            .all(|&s| flow.is_strict_dag_finite[s as usize])
    }) {
        let finite_vars = flow
            .is_strict_dag_finite
            .iter()
            .enumerate()
            .filter_map(|(i, &f)| f.then_some(i as u32))
            .collect();
        return L0Topology::FiniteSupply { finite_vars };
    }
    if let Some(topo) = try_resource_loop_from_finite(
        &deltas,
        &flow.is_strict_dag_finite,
        &flow.d0_adj,
        &flow.d0_preds,
        width,
    ) {
        return topo;
    }
    // Extended reservoir finite-cut fixed point seeded from `is_strict_dag_finite`.
    let mut is_reservoir_finite = flow.is_strict_dag_finite;
    loop {
        let mut changed = false;
        for v in 0..width {
            if !is_reservoir_finite[v]
                && all_writers_are_finite(ops, &flow.writers_of[v], &is_reservoir_finite)
            {
                is_reservoir_finite[v] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    try_resource_loop_from_finite(
        &deltas,
        &is_reservoir_finite,
        &flow.d0_adj,
        &flow.d0_preds,
        width,
    )
    .unwrap_or(L0Topology::GeneralL0)
}

fn remap_pair_coords(slice: &[u32], u: u32, v: u32) -> smallvec::SmallVec<[u32; 2]> {
    let mut out = smallvec::SmallVec::<[u32; 2]>::new();
    for &x in slice {
        let y = if x == v { u } else { x };
        if !out.contains(&y) {
            out.push(y);
        }
    }
    out.sort_unstable();
    out
}

fn is_covered_by_topology_or_pair(ops: &[CompactOp], width: usize) -> bool {
    let mut cur = prune_dead_at_cut(ops, width);
    loop {
        if !matches!(classify_l0_topology(&cur, width), L0Topology::GeneralL0) {
            return true;
        }
        let Some((u, v)) = find_synchronized_pair(&cur, width) else {
            return false;
        };
        let mut next = Vec::with_capacity(cur.len());
        for &op in &cur {
            let g = remap_pair_coords(op.guard_slice(), u, v);
            let t = remap_pair_coords(op.target_slice(), u, v);
            let pair_d = op.is_delta()
                && (op.sources[0] == u || op.sources[1] == u)
                && (op.sources[0] == v || op.sources[1] == v);
            let s = if pair_d { &[u][..] } else { op.src_slice() };
            if s.iter().any(|x| g.contains(x) || t.contains(x)) || g.iter().any(|x| t.contains(x)) {
                return false;
            }
            next.push(CompactOp::from_slices(s, &g, &t));
        }
        cur = prune_dead_at_cut(&next, width);
    }
}

/// Strip read-only guard variables (never appearing as sources or targets) after dead-op pruning.
#[must_use]
pub fn strip_readonly_guards(ops: &[CompactOp], width: usize) -> (Vec<CompactOp>, bool) {
    let mut mutable = vec![false; width];
    for op in ops {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            mutable[v as usize] = true;
        }
    }
    let mut changed = false;
    let out = ops
        .iter()
        .map(|&op| {
            if !op.guard_slice().iter().any(|&g| !mutable[g as usize]) {
                return op;
            }
            changed = true;
            let k: smallvec::SmallVec<[u32; 4]> = op
                .guard_slice()
                .iter()
                .copied()
                .filter(|&g| mutable[g as usize])
                .collect();
            CompactOp::from_slices(op.src_slice(), &k, op.target_slice())
        })
        .collect();
    (out, changed)
}

/// Resolve an unguarded pass to an exact linear `u64` matrix `M` (`state' = M * state`) when
/// every delta `(a, b)` satisfies `L[a] <= L[b]` or `L[b] <= L[a]` componentwise under `mz_entry`.
#[must_use]
pub fn resolve_unguarded_linear_pass(
    ops: &[CompactOp],
    width: usize,
    mz_entry: &[bool],
) -> Option<Vec<Vec<u64>>> {
    if width == 0 || width > 32 || mz_entry.len() != width || ops.iter().any(|op| op.nguard > 0) {
        return None;
    }
    let mut rows: Vec<Vec<u64>> = (0..width)
        .map(|i| {
            let mut r = vec![0u64; width];
            r[i] = u64::from(!mz_entry[i]);
            r
        })
        .collect();
    for op in ops {
        let lo_row = if !op.is_delta() {
            if op.nsrc != 1 {
                return None;
            }
            std::mem::replace(&mut rows[op.sources[0] as usize], vec![0u64; width])
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            let (lo, hi) = if (0..width).all(|j| rows[a][j] <= rows[b][j]) {
                (a, b)
            } else if (0..width).all(|j| rows[b][j] <= rows[a][j]) {
                (b, a)
            } else {
                return None;
            };
            let r = std::mem::replace(&mut rows[lo], vec![0u64; width]);
            for (h, &l) in rows[hi].iter_mut().zip(&r) {
                *h -= l;
            }
            r
        };
        for &t in op.target_slice() {
            for (d, &s) in rows[t as usize].iter_mut().zip(&lo_row) {
                *d = d.checked_add(s)?;
            }
        }
    }
    (0..width)
        .all(|i| !mz_entry[i] || rows[i].iter().all(|&c| c == 0))
        .then_some(rows)
}

fn is_directly_covered(ops: &[CompactOp], width: usize) -> bool {
    if is_covered_by_topology_or_pair(ops, width)
        || resolve_unguarded_linear_pass(ops, width, &vec![false; width]).is_some()
    {
        return true;
    }
    let (mz_inv, tail) = post_pass1_mz_inv(ops, width);
    is_covered_by_topology_or_pair(&tail, width)
        || resolve_unguarded_linear_pass(&tail, width, &mz_inv).is_some()
}

fn has_finite_prefix_core(ops: &[CompactOp], width: usize) -> bool {
    let mut cur = prune_dead_at_cut(ops, width);
    loop {
        if is_directly_covered(&cur, width) {
            return true;
        }
        if let Some(tail) = prune_post_pass1(&cur, width) {
            cur = tail;
            continue;
        }
        let is_fin = analyze_flow(&cur, width).is_strict_dag_finite;
        let before = cur.len();
        cur.retain(|op| {
            !(op.is_delta() && (is_fin[op.sources[0] as usize] || is_fin[op.sources[1] as usize]))
        });
        if cur.len() == before {
            return false;
        }
        cur = prune_dead_at_cut(&cur, width);
    }
}

/// Returns `true` when case-splitting on read-only guard parameters yields a covered component.
#[must_use]
pub fn is_parametric_guard_covered(ops: &[CompactOp], width: usize) -> bool {
    let pruned = prune_dead_at_cut(ops, width);
    let mut mutable = vec![false; width];
    for op in &pruned {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            mutable[v as usize] = true;
        }
    }
    let mut groups: Vec<(Vec<usize>, Vec<u32>)> = Vec::new();
    for v in (0..width as u32).filter(|&v| !mutable[v as usize]) {
        let sig: Vec<usize> = pruned
            .iter()
            .enumerate()
            .filter_map(|(i, o)| o.guard_slice().contains(&v).then_some(i))
            .collect();
        if !sig.is_empty() {
            if let Some((_, vs)) = groups.iter_mut().find(|(s, _)| *s == sig) {
                vs.push(v);
            } else {
                groups.push((sig, vec![v]));
            }
        }
    }
    if groups.is_empty() || groups.len() > 6 {
        return has_finite_prefix_core(&pruned, width);
    }
    (0..(1usize << groups.len())).all(|mask| {
        let (mut drop, mut strip) = (vec![false; width], vec![false; width]);
        for (gi, (_, vs)) in groups.iter().enumerate() {
            let f = if ((mask >> gi) & 1) == 0 {
                &mut drop
            } else {
                &mut strip
            };
            for &g in vs {
                f[g as usize] = true;
            }
        }
        let branch: Vec<CompactOp> = pruned
            .iter()
            .filter_map(|&op| {
                if op.guard_slice().iter().any(|&g| drop[g as usize]) {
                    return None;
                }
                let k: smallvec::SmallVec<[u32; 4]> = op
                    .guard_slice()
                    .iter()
                    .copied()
                    .filter(|&g| !strip[g as usize])
                    .collect();
                Some(CompactOp::from_slices(
                    op.src_slice(),
                    &k,
                    op.target_slice(),
                ))
            })
            .collect();
        has_finite_prefix_core(&branch, width)
    })
}

/// Returns `true` when iteratively stripping deltas with `strict_dag_finite` sources (and
/// cross-pass / parametric read-only guard splitting) yields a covered component.
#[must_use]
pub fn has_finite_prefix_to_covered(ops: &[CompactOp], width: usize) -> bool {
    is_parametric_guard_covered(ops, width)
}
