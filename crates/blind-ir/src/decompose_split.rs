use rustc_hash::FxHashSet;

use super::{post_pass1_mz_inv, prune_dead_at_cut, prune_post_pass1, L0Topology, ResourceLoopKind};
use crate::ir::CompactOp;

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
