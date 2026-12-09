use blind_ir::CompactOp;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::BTreeMap;

use crate::d0::leaf_matrix::{
    collect_topo_reachable, emit_col_binary_doubling, matrix_scratch_needs, LeafMatrix, LeafNode,
};
use crate::d0::matrix::{MatrixHash, NatMatrix};
use crate::d0::synthesis::{
    encode_synthesis, finalize_ops_with_clear_and_pad, make_d0_op, raw_matrix_candidates,
    synthesize_matrix, MatrixSynthesis,
};
use crate::types::EvalError;
use blind_bigint::SignedInt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct CondId(usize);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CondKind {
    Const(bool),
    Var(u32),
    Not(CondId),
    And(CondId, CondId),
    Or(CondId, CondId),
}

struct CondPool {
    nodes: Vec<CondKind>,
    intern: FxHashMap<CondKind, CondId>,
}

impl CondPool {
    const YES: CondId = CondId(0);
    const NO: CondId = CondId(1);

    fn new() -> Self {
        let mut intern = FxHashMap::default();
        intern.insert(CondKind::Const(true), Self::YES);
        intern.insert(CondKind::Const(false), Self::NO);
        Self {
            nodes: vec![CondKind::Const(true), CondKind::Const(false)],
            intern,
        }
    }

    fn mk(&mut self, kind: CondKind) -> CondId {
        if let Some(&id) = self.intern.get(&kind) {
            return id;
        }
        let id = CondId(self.nodes.len());
        self.nodes.push(kind.clone());
        self.intern.insert(kind, id);
        id
    }

    fn var(&mut self, idx: u32) -> CondId {
        self.mk(CondKind::Var(idx))
    }

    fn negate(&mut self, a: CondId) -> CondId {
        match self.nodes[a.0] {
            CondKind::Const(v) => {
                if v {
                    Self::NO
                } else {
                    Self::YES
                }
            }
            CondKind::Not(inner) => inner,
            _ => self.mk(CondKind::Not(a)),
        }
    }

    fn join(&mut self, is_and: bool, a: CondId, b: CondId) -> CondId {
        if a == b {
            return a;
        }
        let absorbing = if is_and { Self::NO } else { Self::YES };
        if a == absorbing || b == absorbing {
            return absorbing;
        }
        if matches!(self.nodes[a.0], CondKind::Const(_)) {
            return b;
        }
        if matches!(self.nodes[b.0], CondKind::Const(_)) {
            return a;
        }
        if matches!(self.nodes[a.0], CondKind::Not(x) if x == b)
            || matches!(self.nodes[b.0], CondKind::Not(x) if x == a)
        {
            return absorbing;
        }
        let (lo, hi) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        let kind = if is_and {
            CondKind::And(lo, hi)
        } else {
            CondKind::Or(lo, hi)
        };
        self.mk(kind)
    }

    fn ite_leaf(&mut self, var: u32, cz: CondId, cp: CondId) -> CondId {
        if cp == cz {
            return cp;
        }
        let v = self.var(var);
        let nv = self.negate(v);
        match (cp, cz) {
            (Self::YES, Self::NO) => v,
            (Self::NO, Self::YES) => nv,
            (Self::YES, _) => self.join(false, v, cz),
            (_, Self::YES) => self.join(false, nv, cp),
            (Self::NO, _) => self.join(true, nv, cz),
            (_, Self::NO) => self.join(true, v, cp),
            _ => {
                let p_term = self.join(true, v, cp);
                let z_term = self.join(true, nv, cz);
                self.join(false, p_term, z_term)
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Layer {
    leaf: usize,
    test: CondId,
}

fn priority_levels(choices: &[Layer], pool: &mut CondPool) -> Vec<Layer> {
    let mut seen: FxHashSet<CondId> = FxHashSet::default();
    let mut levels: Vec<Layer> = Vec::new();
    for &ch in choices {
        if ch.test == CondPool::NO || seen.contains(&ch.test) {
            continue;
        }
        if let Some(last) = levels.last_mut() {
            if last.leaf == ch.leaf {
                last.test = pool.join(false, last.test, ch.test);
            } else {
                levels.push(ch);
            }
        } else {
            levels.push(ch);
        }
        if levels.last().unwrap().test == CondPool::YES {
            break;
        }
        seen.insert(ch.test);
    }
    levels
}

fn substitute_var(
    node: CondId,
    diff_var: u32,
    pool: &mut CondPool,
    cache: &mut FxHashMap<CondId, CondId>,
) -> CondId {
    if let Some(&res) = cache.get(&node) {
        return res;
    }
    let res = match pool.nodes[node.0].clone() {
        CondKind::Const(_) => node,
        CondKind::Var(idx) => {
            if idx == diff_var {
                CondPool::YES
            } else {
                node
            }
        }
        CondKind::Not(a) => {
            let sa = substitute_var(a, diff_var, pool, cache);
            pool.negate(sa)
        }
        CondKind::And(a, b) => {
            let sa = substitute_var(a, diff_var, pool, cache);
            let sb = substitute_var(b, diff_var, pool, cache);
            pool.join(true, sa, sb)
        }
        CondKind::Or(a, b) => {
            let sa = substitute_var(a, diff_var, pool, cache);
            let sb = substitute_var(b, diff_var, pool, cache);
            pool.join(false, sa, sb)
        }
    };
    cache.insert(node, res);
    res
}

fn implied_for_every_column(
    test: CondId,
    truth: bool,
    different: &FxHashSet<u32>,
    pool: &CondPool,
) -> bool {
    let mut todo = vec![(test, truth)];
    let mut found = FxHashSet::default();
    while let Some((a, want)) = todo.pop() {
        match pool.nodes[a.0] {
            CondKind::Const(v) if v == want => return true,
            CondKind::Var(idx) if want && different.contains(&idx) => {
                found.insert(idx);
                if found.len() == different.len() {
                    return true;
                }
            }
            CondKind::Not(inner) => todo.push((inner, !want)),
            CondKind::Or(x, y) if want => {
                todo.push((x, true));
                todo.push((y, true));
            }
            CondKind::And(x, y) if !want => {
                todo.push((x, false));
                todo.push((y, false));
            }
            _ => {}
        }
    }
    false
}

fn simplify_matrix_conditions(
    levels: &[Layer],
    leaves: &[&NatMatrix],
    width: usize,
    pool: &mut CondPool,
) -> Vec<Layer> {
    if levels.len() < 2 {
        return levels.to_vec();
    }
    let first = leaves[levels[0].leaf];
    let mut different: FxHashSet<u32> = FxHashSet::default();
    for lvl in &levels[1..] {
        let mat = leaves[lvl.leaf];
        for r in 0..width {
            for c in 0..width {
                if mat.get(r, c) != first.get(r, c) {
                    different.insert(c as u32);
                }
            }
        }
    }
    let mut cache = FxHashMap::default();
    let choices: Vec<Layer> = levels
        .iter()
        .map(|&lvl| {
            let test = if different.len() == 1 {
                let dv = *different.iter().next().unwrap();
                substitute_var(lvl.test, dv, pool, &mut cache)
            } else if implied_for_every_column(lvl.test, true, &different, pool) {
                CondPool::YES
            } else if implied_for_every_column(lvl.test, false, &different, pool) {
                CondPool::NO
            } else {
                lvl.test
            };
            Layer {
                leaf: lvl.leaf,
                test,
            }
        })
        .collect();
    priority_levels(&choices, pool)
}

fn direct_guards(node: CondId, pool: &CondPool) -> Option<Vec<u32>> {
    let mut todo = vec![node];
    let mut vars = Vec::new();
    while let Some(id) = todo.pop() {
        match pool.nodes[id.0] {
            CondKind::Var(idx) => {
                if !vars.contains(&idx) {
                    vars.push(idx);
                }
            }
            CondKind::And(a, b) => {
                todo.push(b);
                todo.push(a);
            }
            _ => return None,
        }
    }
    Some(vars)
}

fn guard_directly(rows: &[CompactOp], vars: &[u32]) -> Option<Vec<CompactOp>> {
    let mut written: FxHashSet<u32> = FxHashSet::default();
    let mut result = Vec::with_capacity(rows.len());
    for op in rows {
        if vars.iter().any(|v| written.contains(v)) {
            return None;
        }
        let mut req: SmallVec<[u32; 4]> = SmallVec::from_slice(op.guard_slice());
        for &v in vars {
            if !op.src_slice().contains(&v) && !req.contains(&v) {
                req.push(v);
            }
        }
        if req.len() > 2 || req.iter().any(|v| op.target_slice().contains(v)) {
            return None;
        }
        result.push(make_d0_op(op.sources[0], &req, op.target_slice()));
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            written.insert(v);
        }
    }
    Some(result)
}

fn route_program(
    levels: &[Layer],
    branches: &[usize],
    bodies: &FxHashMap<usize, Vec<CompactOp>>,
    pool: &CondPool,
    n: usize,
    (prefix, suffix): (usize, usize),
    seed: &[u32],
) -> Vec<CompactOp> {
    let mut max_body_aux = n as u32;
    for body in bodies.values() {
        for op in body {
            for &v in op
                .src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
            {
                max_body_aux = max_body_aux.max(v + 1);
            }
        }
    }
    let mut serial = max_body_aux;
    let mut fresh = || -> u32 {
        let v = serial;
        serial += 1;
        v
    };
    let pending = fresh();
    let scratch = fresh();
    let mut flags: FxHashMap<usize, u32> = FxHashMap::default();
    for &key in branches {
        if bodies[&key].len() > prefix + suffix {
            flags.insert(key, fresh());
        }
    }

    let mut rows = Vec::new();
    let move_op = |rows: &mut Vec<CompactOp>, src: u32, guard: Option<u32>, dst: Option<u32>| {
        if Some(src) == dst {
            return;
        }
        let g: SmallVec<[u32; 1]> = guard.into_iter().collect();
        let t: SmallVec<[u32; 1]> = dst.into_iter().collect();
        rows.push(make_d0_op(src, &g, &t));
    };

    for &i in seed {
        rows.push(make_d0_op(i, &[], &[pending, scratch]));
        move_op(&mut rows, scratch, None, Some(i));
    }

    for (idx, layer) in levels.iter().enumerate() {
        let is_last = idx + 1 == levels.len();
        let yes = flags.get(&layer.leaf).copied();
        let no = if is_last { None } else { Some(pending) };
        let mut todo = vec![(layer.test, pending, yes, no)];
        while let Some((node, token, good, bad)) = todo.pop() {
            match pool.nodes[node.0] {
                CondKind::Const(v) => {
                    let target = if good == bad || v { good } else { bad };
                    move_op(&mut rows, token, None, target);
                }
                _ if good == bad => {
                    move_op(&mut rows, token, None, good);
                }
                CondKind::Not(a) => todo.push((a, token, bad, good)),
                CondKind::Var(var) => {
                    if good == Some(token) {
                        move_op(&mut rows, token, Some(var), Some(scratch));
                        move_op(&mut rows, token, None, bad);
                        move_op(&mut rows, scratch, None, good);
                    } else {
                        move_op(&mut rows, token, Some(var), good);
                        move_op(&mut rows, token, None, bad);
                    }
                }
                CondKind::And(a, b) => {
                    let midway = fresh();
                    todo.push((b, midway, good, bad));
                    todo.push((a, token, Some(midway), bad));
                }
                CondKind::Or(a, b) => {
                    let midway = fresh();
                    todo.push((b, midway, good, bad));
                    todo.push((a, token, good, Some(midway)));
                }
            }
        }
    }

    let first = &bodies[&branches[0]];
    for op in &first[..prefix] {
        rows.push(*op);
    }
    for &key in branches {
        let Some(&flag) = flags.get(&key) else {
            continue;
        };
        let body = &bodies[&key];
        for op in &body[prefix..body.len() - suffix] {
            let mut g = SmallVec::<[u32; 2]>::from_slice(op.guard_slice());
            g.push(flag);
            rows.push(make_d0_op(op.sources[0], &g, op.target_slice()));
        }
        move_op(&mut rows, flag, None, None);
    }
    for op in &first[first.len() - suffix..] {
        rows.push(*op);
    }
    rows
}

fn conditional_bodies(
    levels: &[Layer],
    bodies: &FxHashMap<usize, Vec<CompactOp>>,
    pool: &CondPool,
    active: &[u32],
    width: usize,
) -> Vec<Vec<CompactOp>> {
    let mut branches = Vec::new();
    for l in levels {
        if !branches.contains(&l.leaf) {
            branches.push(l.leaf);
        }
    }
    if branches.len() == 1 {
        return vec![bodies[&branches[0]].clone()];
    }
    let mut out = Vec::new();
    if levels.len() == 2 {
        let (top, base) = (levels[0], levels[1]);
        let mut cond = top.test;
        let mut rows_opt = Some(&bodies[&top.leaf]);
        if bodies[&top.leaf].is_empty() {
            if let CondKind::Not(inner) = pool.nodes[cond.0] {
                cond = inner;
                rows_opt = Some(&bodies[&base.leaf]);
            } else {
                rows_opt = None;
            }
        } else if !bodies[&base.leaf].is_empty() {
            rows_opt = None;
        }
        if let Some(rows) = rows_opt {
            if let Some(vars) = direct_guards(cond, pool) {
                if let Some(direct) = guard_directly(rows, &vars) {
                    out.push(direct);
                }
            }
        }
    }
    out.push(route_program(
        levels,
        branches.as_slice(),
        bodies,
        pool,
        width,
        (0, 0),
        active,
    ));
    let first = &bodies[&branches[0]];
    let shortest = branches.iter().map(|k| bodies[k].len()).min().unwrap_or(0);
    let mut prefix = 0usize;
    while prefix < shortest && branches.iter().all(|k| bodies[k][prefix] == first[prefix]) {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < shortest - prefix
        && branches
            .iter()
            .all(|k| bodies[k][bodies[k].len() - 1 - suffix] == first[first.len() - 1 - suffix])
    {
        suffix += 1;
    }
    if prefix > 0 || suffix > 0 {
        let all_inputs: Vec<u32> = (0..width as u32).collect();
        out.push(route_program(
            levels,
            branches.as_slice(),
            bodies,
            pool,
            width,
            (prefix, suffix),
            &all_inputs,
        ));
    }
    out
}

fn extract_layers_from_bdd<'a>(
    lm: &'a LeafMatrix,
    topo: &[usize],
    pool: &mut CondPool,
) -> Option<(Vec<&'a NatMatrix>, Vec<Layer>)> {
    if topo.len() > 64 {
        return None;
    }
    let mut leaf_idx_by_hash: FxHashMap<MatrixHash, Vec<usize>> = FxHashMap::default();
    let mut leaves: Vec<&'a NatMatrix> = Vec::new();
    let mut node_leaf_conds: Vec<BTreeMap<usize, CondId>> = vec![BTreeMap::new(); lm.nodes.len()];

    for &idx in topo.iter().rev() {
        match &lm.nodes[idx] {
            LeafNode::Leaf { mat_hash, mat } => {
                let lid = leaf_idx_by_hash
                    .get(mat_hash)
                    .and_then(|bucket| bucket.iter().copied().find(|&id| leaves[id] == mat))
                    .unwrap_or_else(|| {
                        let id = leaves.len();
                        leaves.push(mat);
                        leaf_idx_by_hash.entry(*mat_hash).or_default().push(id);
                        id
                    });
                if leaves.len() > 16 {
                    return None;
                }
                node_leaf_conds[idx].insert(lid, CondPool::YES);
            }
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                let mut lids: Vec<usize> = node_leaf_conds[*if_zero]
                    .keys()
                    .chain(node_leaf_conds[*if_pos].keys())
                    .copied()
                    .collect();
                lids.sort_unstable();
                lids.dedup();
                for lid in lids {
                    let cz = node_leaf_conds[*if_zero]
                        .get(&lid)
                        .copied()
                        .unwrap_or(CondPool::NO);
                    let cp = node_leaf_conds[*if_pos]
                        .get(&lid)
                        .copied()
                        .unwrap_or(CondPool::NO);
                    let c = pool.ite_leaf(*var, cz, cp);
                    if c != CondPool::NO {
                        node_leaf_conds[idx].insert(lid, c);
                    }
                }
            }
        }
    }

    let root_map = &node_leaf_conds[lm.root];
    let default_lid = leaves
        .iter()
        .position(|m| m.is_identity())
        .or_else(|| {
            let zero_mat = lm.eval_u64_mask(0);
            leaves.iter().position(|&m| m == zero_mat)
        })
        .unwrap_or(0);
    let mut raw_layers: Vec<Layer> = root_map
        .iter()
        .filter(|(&lid, _)| lid != default_lid)
        .map(|(&lid, &test)| Layer { leaf: lid, test })
        .collect();
    raw_layers.push(Layer {
        leaf: default_lid,
        test: CondPool::YES,
    });
    Some((leaves, raw_layers))
}

fn try_layered_synthesis(
    lm: &LeafMatrix,
    topo: &[usize],
    max_ops: Option<usize>,
) -> Option<MatrixSynthesis> {
    let mut pool = CondPool::new();
    let (leaves, raw_layers) = extract_layers_from_bdd(lm, topo, &mut pool)?;
    let n = lm.width;

    // For 2-leaf BDDs, try both default-leaf choices if neither is identity (or when one is).
    let mut orderings = vec![raw_layers.clone()];
    if leaves.len() == 2 && raw_layers.len() == 2 {
        let other_default = raw_layers[0].leaf;
        let first_default = raw_layers[1].leaf;
        let mut alt = Vec::new();
        let neg = pool.negate(raw_layers[0].test);
        alt.push(Layer {
            leaf: first_default,
            test: neg,
        });
        alt.push(Layer {
            leaf: other_default,
            test: CondPool::YES,
        });
        orderings.push(alt);
    }

    let mut best: Option<MatrixSynthesis> = None;
    let update_best = |best: &mut Option<MatrixSynthesis>, syn: MatrixSynthesis| {
        let better = best
            .as_ref()
            .is_none_or(|b| syn.pid < b.pid || (syn.pid == b.pid && syn.ops.len() < b.ops.len()));
        if better {
            *best = Some(syn);
        }
    };

    for ord in orderings {
        let levels =
            simplify_matrix_conditions(&priority_levels(&ord, &mut pool), &leaves, n, &mut pool);
        let mut keys = Vec::new();
        for l in &levels {
            if !keys.contains(&l.leaf) {
                keys.push(l.leaf);
            }
        }
        if keys.len() == 1 {
            if let Ok(syn) = synthesize_matrix(leaves[keys[0]], max_ops) {
                update_best(&mut best, syn);
            }
            continue;
        }

        let active: Vec<u32> = (0..n as u32)
            .filter(|&j| {
                keys.iter().any(|&k| {
                    let m = leaves[k];
                    (0..n).any(|i| {
                        let diag = if i == j as usize {
                            &blind_bigint::Nat::ONE
                        } else {
                            &blind_bigint::Nat::ZERO
                        };
                        m.get(i, j as usize) != diag
                    })
                })
            })
            .collect();

        let alts: Vec<Vec<Vec<CompactOp>>> = keys
            .iter()
            .map(|&k| {
                let data: Vec<SignedInt> = leaves[k].data.iter().map(SignedInt::from_nat).collect();
                let mut cands = raw_matrix_candidates(n, &data, true);
                cands.truncate(3);
                cands
            })
            .collect();

        let mut seen_sel: FxHashSet<Vec<usize>> = FxHashSet::default();
        let mut emit_sel = |sel: &[usize], best_ref: &mut Option<MatrixSynthesis>| {
            if !seen_sel.insert(sel.to_vec()) {
                return;
            }
            let mut bodies: FxHashMap<usize, Vec<CompactOp>> = FxHashMap::default();
            for (i, &k) in keys.iter().enumerate() {
                bodies.insert(k, alts[i][sel[i]].clone());
            }
            for cand in conditional_bodies(&levels, &bodies, &pool, &active, n) {
                let (ops, width) = finalize_ops_with_clear_and_pad(&cand, n);
                if max_ops.is_some_and(|lim| ops.len() > lim) {
                    continue;
                }
                if let Ok(syn) = encode_synthesis(ops, n, width, max_ops) {
                    update_best(best_ref, syn);
                }
            }
        };

        let mut idxs = vec![0usize; keys.len()];
        emit_sel(&idxs, &mut best);
        let max_alts = alts.iter().map(Vec::len).max().unwrap_or(1);
        for alt_i in 1..max_alts {
            let mut together = vec![0usize; keys.len()];
            for i in 0..keys.len() {
                if alt_i < alts[i].len() {
                    together[i] = alt_i;
                    let mut single = vec![0usize; keys.len()];
                    single[i] = alt_i;
                    emit_sel(&single, &mut best);
                }
            }
            emit_sel(&together, &mut best);
        }
        let prod: usize = alts
            .iter()
            .map(Vec::len)
            .fold(1usize, |a, b| a.saturating_mul(b));
        if prod <= 27 && prod > 1 {
            loop {
                emit_sel(&idxs, &mut best);
                let mut i = 0;
                while i < idxs.len() {
                    idxs[i] += 1;
                    if idxs[i] < alts[i].len() {
                        break;
                    }
                    idxs[i] = 0;
                    i += 1;
                }
                if i == idxs.len() {
                    break;
                }
            }
        }
    }
    best
}

fn synthesize_leaf_matrix_bdd(
    lm: &LeafMatrix,
    topo: &[usize],
    max_ops: Option<usize>,
) -> Result<MatrixSynthesis, EvalError> {
    let n = lm.width;
    let mut has_branch_var = vec![false; n];
    let mut leaf_mats = Vec::new();
    for &idx in topo {
        match &lm.nodes[idx] {
            LeafNode::Branch { var, .. } => has_branch_var[*var as usize] = true,
            LeafNode::Leaf { mat, .. } => leaf_mats.push(mat),
        }
    }

    let (need_doubling, need_fan) = matrix_scratch_needs(&leaf_mats);
    let mut next_aux = n as u32;
    let mut cond_var = vec![None; n];
    for (v, slot) in cond_var.iter_mut().enumerate() {
        if has_branch_var[v] {
            *slot = Some(next_aux);
            next_aux += 1;
        }
    }
    let mut node_bank = vec![None; lm.nodes.len()];
    for &idx in topo {
        node_bank[idx] = Some(next_aux);
        next_aux += n as u32;
    }
    let alloc = |flag: bool, cur: &mut u32| -> Option<u32> {
        flag.then(|| {
            let v = *cur;
            *cur += 1;
            v
        })
    };
    let s0 = alloc(need_doubling, &mut next_aux);
    let s1 = alloc(need_doubling, &mut next_aux);
    let fan = alloc(need_fan, &mut next_aux);
    let total_width = next_aux as usize;

    let mut ops = Vec::new();
    for a in (n as u32)..next_aux {
        ops.push(make_d0_op(a, &[], &[]));
    }
    let root_bank = node_bank[lm.root].unwrap();
    for (k, cond_opt) in cond_var.iter().enumerate() {
        let dst = root_bank + k as u32;
        match cond_opt {
            Some(c) => ops.push(make_d0_op(k as u32, &[], &[*c, dst])),
            None => ops.push(make_d0_op(k as u32, &[], &[dst])),
        }
    }
    for &idx in topo {
        let src_bank = node_bank[idx].unwrap();
        match &lm.nodes[idx] {
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                let cond = cond_var[*var as usize].unwrap();
                let (pos_bank, zero_bank) =
                    (node_bank[*if_pos].unwrap(), node_bank[*if_zero].unwrap());
                for k in 0..n as u32 {
                    ops.push(make_d0_op(src_bank + k, &[cond], &[pos_bank + k]));
                    ops.push(make_d0_op(src_bank + k, &[], &[zero_bank + k]));
                }
            }
            LeafNode::Leaf { mat, .. } => {
                for c in 0..n {
                    emit_col_binary_doubling(&mut ops, src_bank + c as u32, mat, c, 0, s0, s1, fan);
                }
            }
        }
    }
    for cond in cond_var.iter().flatten() {
        ops.push(make_d0_op(*cond, &[], &[]));
    }
    encode_synthesis(ops, n, total_width, max_ops)
}

use crate::d0::leaf_synth_opt::{synthesize_leaf_matrix_bdd_compact, try_peel_guarded_d0};

/// Inverse synthesis: produce a canonical guarded D0 program + PID realizing `lm` on `0..lm.width`.
pub(crate) fn synthesize_leaf_matrix_impl(
    lm: &LeafMatrix,
    max_ops: Option<usize>,
) -> Result<MatrixSynthesis, EvalError> {
    let topo = collect_topo_reachable(lm)?;
    if let LeafNode::Leaf { mat, .. } = &lm.nodes[lm.root] {
        return synthesize_matrix(mat, max_ops);
    }
    let mut best: Option<MatrixSynthesis> = None;
    let consider = |best: &mut Option<MatrixSynthesis>, cand: MatrixSynthesis| {
        let better = best.as_ref().is_none_or(|b| {
            (cand.ops.len(), cand.auxiliaries, &cand.pid) < (b.ops.len(), b.auxiliaries, &b.pid)
        });
        if better {
            *best = Some(cand);
        }
    };
    if let Some(peeled) = try_peel_guarded_d0(lm, max_ops) {
        consider(&mut best, peeled);
    }
    if let Some(layered) = try_layered_synthesis(lm, &topo, max_ops) {
        consider(&mut best, layered);
    }
    if best.as_ref().is_none_or(|b| b.ops.len() > 8) {
        if let Ok(compact) = synthesize_leaf_matrix_bdd_compact(lm, &topo, max_ops) {
            consider(&mut best, compact);
        }
    }
    if let Some(winner) = best {
        Ok(winner)
    } else {
        synthesize_leaf_matrix_bdd(lm, &topo, max_ops)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::d0::leaf_matrix::{compile_leaf_matrix, parse_leaf_matrix};
    use crate::literal::eval_region_literal;
    use blind_bigint::{BitBudget, Nat};
    use blind_codec::{decode, Limits};
    use blind_ir::lower_tree;

    fn verify_leaf(lm: &LeafMatrix, syn: &MatrixSynthesis) {
        let n = lm.width;
        let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
        assert_eq!(ir.width, syn.width);
        let budget = BitBudget::default();
        for mask in 0..(1usize << n) {
            let bits: Vec<bool> = (0..n).map(|k| ((mask >> k) & 1) != 0).collect();
            let x: Vec<Nat> = (0..n)
                .map(|k| {
                    if bits[k] {
                        Nat::from_u64(2 + k as u64)
                    } else {
                        Nat::ZERO
                    }
                })
                .collect();
            let expected = lm.eval_mask(&bits).mul_vec(&x, &budget).unwrap();
            let mut state = vec![Nat::from_u64(53); syn.width];
            for k in 0..n {
                state[syn.indexmap[k] as usize] = x[k].clone();
            }
            let res = eval_region_literal(&ir, &state, &Nat::ONE, None, &budget).unwrap();
            for k in 0..n {
                assert_eq!(
                    res.values[syn.indexmap[k] as usize], expected[k],
                    "mask={mask} k={k}"
                );
            }
            for (v, val) in res.values.iter().enumerate() {
                if !syn.indexmap.contains(&(v as u32)) {
                    assert!(val.is_zero(), "aux {v} nonzero");
                }
            }
        }
    }

    #[test]
    fn guard_directly_zero_aux_and_subspace_simplification() {
        // 2x2 conditional clear: guardDirectly uses 0 auxiliaries and 1 op
        let lm_clear =
            parse_leaf_matrix("lm(width=2) { if v0 ? [[1,0],[0,0]] : [[1,0],[0,1]] }").unwrap();
        let syn_clear = synthesize_leaf_matrix_impl(&lm_clear, None).unwrap();
        assert_eq!(syn_clear.auxiliaries, 0);
        assert_eq!(syn_clear.ops.len(), 1);
        verify_leaf(&lm_clear, &syn_clear);

        // 3x3 swap of (0,1) guarded by v2: guardDirectly uses 1 aux ($m0) and 0 routing flags
        let lm_swap = parse_leaf_matrix(
            "lm(width=3) { if v2 ? [[0,1,0],[1,0,0],[0,0,1]] : [[1,0,0],[0,1,0],[0,0,1]] }",
        )
        .unwrap();
        let syn_swap = synthesize_leaf_matrix_impl(&lm_swap, None).unwrap();
        assert_eq!(syn_swap.auxiliaries, 1);
        verify_leaf(&lm_swap, &syn_swap);

        // Subspace simplification: matrices only differ on column 0, and guard is v0!
        // When v0 == 0 both matrices agree, so guard disappears completely (0 guards!).
        let lm_sub =
            parse_leaf_matrix("lm(width=2) { if v0 ? [[0,0],[0,1]] : [[1,0],[0,1]] }").unwrap();
        let syn_sub = synthesize_leaf_matrix_impl(&lm_sub, None).unwrap();
        assert!(syn_sub.ops.iter().all(|op| op.guard_slice().is_empty()));
        verify_leaf(&lm_sub, &syn_sub);
    }

    #[test]
    fn leaf_matrix_1x1_to_5x5_and_prefix_hoisting_parity() {
        // 1x1 leaf
        let lm1 = parse_leaf_matrix("lm(width=1) { if v0 ? [[3]] : [[1]] }").unwrap();
        verify_leaf(&lm1, &synthesize_leaf_matrix_impl(&lm1, None).unwrap());

        // 4x4 with shared prefix/suffix across branches
        let lm4 = parse_leaf_matrix(
            "lm(width=4) { if v0 ? [[0,1,0,0],[1,0,0,0],[0,0,2,0],[0,0,0,1]] : [[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,1]] }",
        )
        .unwrap();
        verify_leaf(&lm4, &synthesize_leaf_matrix_impl(&lm4, None).unwrap());

        // 5x5 guarded compiled program roundtrip
        let ops5 = vec![
            CompactOp::from_slices(&[0], &[1], &[2]),
            CompactOp::from_slices(&[2], &[3, 4], &[0, 1]),
            CompactOp::from_slices(&[4], &[0], &[3]),
        ];
        let lm5 = compile_leaf_matrix(&ops5, 5, 10).unwrap();
        verify_leaf(&lm5, &synthesize_leaf_matrix_impl(&lm5, None).unwrap());
    }
}
