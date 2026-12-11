//! OPT-10: Structural Guarded-Op Peeling & Liveness-Recycling Sub-DAG ROBDD Synthesis.
//!
//! 1. **Forward Guarded-Op Peeling (`try_peel_guarded_d0`)**: Algebraic column-identity peeling
//!    over partial mask specifications (`width <= 8`), recovering exact short guarded D0 programs.
//! 2. **Liveness-Recycling Sub-DAG BDD Synthesis (`synthesize_leaf_matrix_bdd_compact`)**:
//!    Skips identity-passthrough columns and recycles dead node register banks in topological order.
//!
//! Every candidate is self-verified against `lm` for **EXACT 128-bit `LeafMatrixHash`** equality
//! and dirty-auxiliary safety before acceptance.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};

use crate::d0::leaf_matrix::{
    compile_leaf_matrix, emit_col_binary_doubling, matrix_scratch_needs, BddBuilder, LeafMatrix,
    LeafNode,
};
use crate::d0::matrix::NatMatrix;
use crate::d0::synthesis::{
    encode_synthesis, finalize_ops_with_clear_and_pad, make_d0_op, raw_matrix_candidates,
    MatrixSynthesis,
};
use crate::types::EvalError;

const MAX_PEEL_WIDTH: usize = 8;
const MAX_PEEL_DEPTH: usize = 10;
const PEEL_BEAM_WIDTH: usize = 12;

fn aux_dirty_safe(ops: &[CompactOp], n: usize, width: usize) -> bool {
    let mut cleared = vec![false; width];
    cleared[..n].fill(true);
    for op in ops {
        let s = op.sources[0] as usize;
        if s >= n && !cleared[s] {
            if op.nguard == 0 && op.ntarget == 0 {
                cleared[s] = true;
                continue;
            }
            return false;
        }
        if op
            .guard_slice()
            .iter()
            .chain(op.target_slice())
            .any(|&v| (v as usize) >= n && !cleared[v as usize])
        {
            return false;
        }
    }
    cleared[n..width].iter().all(|&c| c)
}

/// Verify that `ops` over `width >= lm.width` is dirty-aux safe AND its canonical `LeafMatrix`
/// restricted to principal variables `0..lm.width` has **EXACT 128-bit `LeafMatrixHash`** == `lm.hash`.
#[must_use]
pub fn verify_leaf_candidate_exact(lm: &LeafMatrix, ops: &[CompactOp], width: usize) -> bool {
    let n = lm.width;
    if n == 0 || width < n || ops.is_empty() || ops.iter().any(CompactOp::is_delta) {
        return false;
    }
    let in_bounds = ops.iter().all(|op| {
        op.src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
            .all(|&v| (v as usize) < width)
    });
    if !in_bounds {
        return false;
    }
    if width == n {
        return compile_leaf_matrix(ops, width, 12).is_some_and(|c| c.hash == lm.hash);
    }
    if !aux_dirty_safe(ops, n, width) {
        return false;
    }

    let mut rel = vec![false; width];
    for node in &lm.nodes {
        if let LeafNode::Branch { var, .. } = *node {
            if (var as usize) < n {
                rel[var as usize] = true;
            }
        }
    }
    for op in ops.iter().rev() {
        if op.target_slice().iter().any(|&t| rel[t as usize]) {
            for &s in op.src_slice() {
                rel[s as usize] = true;
            }
        }
        for &g in op.guard_slice() {
            rel[g as usize] = true;
        }
    }
    let relevant: Vec<u32> = (0..n).filter(|&i| rel[i]).map(|i| i as u32).collect();
    if relevant.len() > 10 {
        return false;
    }

    let mut builder = BddBuilder::new(n);
    let (r, total_masks, words) = (
        relevant.len(),
        1usize << relevant.len(),
        ops.len().div_ceil(64).max(1),
    );
    let mut sig_cache: FxHashMap<Vec<u64>, Option<usize>> = FxHashMap::default();
    let (mut layer, mut pos, mut active) = (
        Vec::with_capacity(total_masks),
        vec![false; width],
        Vec::with_capacity(ops.len()),
    );

    for mask in 0..total_masks {
        pos.fill(false);
        for (i, &var) in relevant.iter().enumerate() {
            pos[var as usize] = ((mask >> (r - 1 - i)) & 1) != 0;
        }
        let mut sig = vec![0u64; words];
        active.clear();
        for (idx, op) in ops.iter().enumerate() {
            if op.guard_slice().iter().all(|&g| pos[g as usize]) {
                sig[idx / 64] |= 1u64 << (idx % 64);
                if core::mem::replace(&mut pos[op.sources[0] as usize], false) {
                    for &d in op.target_slice() {
                        pos[d as usize] = true;
                    }
                }
                active.push(CompactOp::from_slices(
                    op.src_slice(),
                    &[],
                    op.target_slice(),
                ));
            }
        }
        let leaf_opt = if let Some(&cached) = sig_cache.get(&sig) {
            cached
        } else {
            // `aux_dirty_safe` already proved every aux `>= n` is cleared before use, so only
            // columns `0..n` can ever be non-zero; sparse row tracking skips inactive banks in O(1).
            let mut rows: Vec<Option<Vec<Nat>>> = vec![None; width];
            for (v, slot) in rows.iter_mut().enumerate().take(n) {
                let mut r = vec![Nat::ZERO; n];
                r[v] = Nat::ONE;
                *slot = Some(r);
            }
            for op in &active {
                if let Some(src_row) = rows[op.sources[0] as usize].take() {
                    for &t in op.target_slice() {
                        match &mut rows[t as usize] {
                            None => rows[t as usize] = Some(src_row.clone()),
                            Some(dst) => {
                                for (d, v) in dst.iter_mut().zip(&src_row) {
                                    if !v.is_zero() {
                                        d.add_assign_ref(v);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let aux_clean = rows[n..]
                .iter()
                .all(|r| r.as_ref().is_none_or(|v| v.iter().all(Nat::is_zero)));
            let res = aux_clean.then(|| {
                let mut proj_data = Vec::with_capacity(n * n);
                for row_opt in rows.into_iter().take(n) {
                    if let Some(r) = row_opt {
                        proj_data.extend(r);
                    } else {
                        proj_data.extend(core::iter::repeat_n(Nat::ZERO, n));
                    }
                }
                builder.mk_leaf(NatMatrix::from_dense(n, n, proj_data))
            });
            sig_cache.insert(sig, res);
            res
        };
        let Some(leaf_id) = leaf_opt else {
            return false;
        };
        layer.push(leaf_id);
    }

    for &var in relevant.iter().rev() {
        layer = (0..layer.len() / 2)
            .map(|k| builder.mk_branch(var, layer[2 * k], layer[2 * k + 1]))
            .collect();
    }
    builder.canonicalize(layer[0]).hash == lm.hash
}

// ---------------------------------------------------------------------------
// Algorithm A: Forward Algebraic Guarded-Op Peeling
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct ColId(u32);

struct ColPool {
    n: usize,
    cols: Vec<Vec<Nat>>,
    intern: FxHashMap<Vec<Nat>, ColId>,
    add_cache: FxHashMap<(ColId, ColId), ColId>,
    sub_cache: FxHashMap<(ColId, ColId), Option<ColId>>,
    zero_id: ColId,
    id_cols: [ColId; MAX_PEEL_WIDTH],
}

impl ColPool {
    fn new(n: usize) -> Self {
        let mut pool = Self {
            n,
            cols: Vec::new(),
            intern: FxHashMap::default(),
            add_cache: FxHashMap::default(),
            sub_cache: FxHashMap::default(),
            zero_id: ColId(0),
            id_cols: [ColId(0); MAX_PEEL_WIDTH],
        };
        pool.zero_id = pool.intern_vec(vec![Nat::ZERO; n]);
        for c in 0..n {
            let mut v = vec![Nat::ZERO; n];
            v[c] = Nat::ONE;
            pool.id_cols[c] = pool.intern_vec(v);
        }
        pool
    }

    fn intern_vec(&mut self, v: Vec<Nat>) -> ColId {
        if let Some(&id) = self.intern.get(&v) {
            return id;
        }
        let id = ColId(self.cols.len() as u32);
        self.cols.push(v.clone());
        self.intern.insert(v, id);
        id
    }

    fn add(&mut self, a: ColId, b: ColId) -> ColId {
        if a == self.zero_id {
            return b;
        }
        if b == self.zero_id {
            return a;
        }
        let key = if a <= b { (a, b) } else { (b, a) };
        if let Some(&res) = self.add_cache.get(&key) {
            return res;
        }
        let sum = (0..self.n)
            .map(|i| self.cols[a.0 as usize][i].add_ref(&self.cols[b.0 as usize][i]))
            .collect();
        let res = self.intern_vec(sum);
        self.add_cache.insert(key, res);
        res
    }

    fn sub(&mut self, a: ColId, b: ColId) -> Option<ColId> {
        if b == self.zero_id {
            return Some(a);
        }
        if a == b {
            return Some(self.zero_id);
        }
        if let Some(&res) = self.sub_cache.get(&(a, b)) {
            return res;
        }
        let mut diff = Vec::with_capacity(self.n);
        for i in 0..self.n {
            let Some(d) = self.cols[a.0 as usize][i].sub_checked(&self.cols[b.0 as usize][i])
            else {
                self.sub_cache.insert((a, b), None);
                return None;
            };
            diff.push(d);
        }
        let res = Some(self.intern_vec(diff));
        self.sub_cache.insert((a, b), res);
        res
    }
}

#[derive(Clone, PartialEq, Eq)]
struct PartialSpec {
    n: usize,
    reachable: Vec<bool>,
    known: Vec<u16>,
    cols: Vec<[ColId; MAX_PEEL_WIDTH]>,
}

impl PartialSpec {
    fn from_leaf_matrix(lm: &LeafMatrix, pool: &mut ColPool) -> Self {
        let (n, num_masks) = (lm.width, 1usize << lm.width);
        let cols = (0..num_masks)
            .map(|q| {
                let mat = lm.eval_u64_mask(q as u64);
                let mut arr = [pool.zero_id; MAX_PEEL_WIDTH];
                for (c, slot) in arr.iter_mut().enumerate().take(n) {
                    *slot = pool.intern_vec((0..n).map(|r| mat.get(r, c).clone()).collect());
                }
                arr
            })
            .collect();
        Self {
            n,
            reachable: vec![true; num_masks],
            known: vec![(1u16 << n) - 1; num_masks],
            cols,
        }
    }

    fn fingerprint(&self) -> u64 {
        let mut h = rustc_hash::FxHasher::default();
        self.reachable.hash(&mut h);
        self.known.hash(&mut h);
        for (q, &reach) in self.reachable.iter().enumerate() {
            if reach {
                let km = self.known[q];
                for (c, cid) in self.cols[q].iter().enumerate().take(self.n) {
                    if ((km >> c) & 1) != 0 {
                        cid.hash(&mut h);
                    }
                }
            }
        }
        h.finish()
    }

    fn is_identity(&self, pool: &ColPool) -> bool {
        self.reachable.iter().enumerate().all(|(q, &reach)| {
            !reach
                || (0..self.n)
                    .all(|c| ((self.known[q] >> c) & 1) == 0 || self.cols[q][c] == pool.id_cols[c])
        })
    }

    fn single_compatible_matrix(&self, pool: &ColPool) -> Option<NatMatrix> {
        let mut chosen = [None::<ColId>; MAX_PEEL_WIDTH];
        for (q, &reach) in self.reachable.iter().enumerate() {
            if !reach {
                continue;
            }
            for (c, slot) in chosen.iter_mut().enumerate().take(self.n) {
                if ((self.known[q] >> c) & 1) != 0 {
                    let cid = self.cols[q][c];
                    if slot.is_some_and(|prev| prev != cid) {
                        return None;
                    }
                    *slot = Some(cid);
                }
            }
        }
        let mut data = vec![Nat::ZERO; self.n * self.n];
        for (c, slot) in chosen.iter().enumerate().take(self.n) {
            let cid = slot.unwrap_or(pool.id_cols[c]);
            for (r, val) in pool.cols[cid.0 as usize].iter().enumerate().take(self.n) {
                data[r * self.n + c] = val.clone();
            }
        }
        Some(NatMatrix::from_dense(self.n, self.n, data))
    }

    fn score(&self, pool: &ColPool) -> (u8, usize, usize, usize) {
        let single_flag = u8::from(self.single_compatible_matrix(pool).is_none());
        let (mut non_id_pairs, mut reach_cnt) = (0usize, 0usize);
        let mut distinct: FxHashSet<SmallVec<[(u8, ColId); 8]>> = FxHashSet::default();
        for (q, &reach) in self.reachable.iter().enumerate() {
            if !reach {
                continue;
            }
            reach_cnt += 1;
            let mut pat = SmallVec::<[(u8, ColId); 8]>::new();
            for c in 0..self.n {
                if ((self.known[q] >> c) & 1) != 0 && self.cols[q][c] != pool.id_cols[c] {
                    non_id_pairs += 1;
                    pat.push((c as u8, self.cols[q][c]));
                }
            }
            if !pat.is_empty() {
                distinct.insert(pat);
            }
        }
        (single_flag, distinct.len(), non_id_pairs, reach_cnt)
    }
}

fn merge_col(
    known: &mut [u16],
    cols: &mut [[ColId; MAX_PEEL_WIDTH]],
    q: usize,
    c: usize,
    val: ColId,
) -> bool {
    if ((known[q] >> c) & 1) != 0 {
        cols[q][c] == val
    } else {
        known[q] |= 1u16 << c;
        cols[q][c] = val;
        true
    }
}

fn apply_peel_op(
    spec: &PartialSpec,
    s: usize,
    guards: &[u32],
    targets: &[u32],
    pool: &mut ColPool,
) -> Option<PartialSpec> {
    let (n, num_masks) = (spec.n, spec.reachable.len());
    let (mut next_reach, mut next_known, mut next_cols) = (
        vec![false; num_masks],
        vec![0u16; num_masks],
        vec![[pool.zero_id; MAX_PEEL_WIDTH]; num_masks],
    );
    let g_mask: usize = guards.iter().fold(0, |m, &g| m | (1usize << g));
    let t_mask: usize = targets.iter().fold(0, |m, &t| m | (1usize << t));
    let mut any_fired = false;

    for q in 0..num_masks {
        if !spec.reachable[q] {
            continue;
        }
        let km = spec.known[q];
        if (q & g_mask) != g_mask {
            next_reach[q] = true;
            for (c, &cid) in spec.cols[q].iter().enumerate().take(n) {
                if ((km >> c) & 1) != 0 && !merge_col(&mut next_known, &mut next_cols, q, c, cid) {
                    return None;
                }
            }
            continue;
        }
        any_fired = true;
        let q_next = if ((q >> s) & 1) != 0 {
            (q & !(1usize << s)) | t_mask
        } else {
            q
        };
        next_reach[q_next] = true;
        for (c, &cid) in spec.cols[q].iter().enumerate().take(n) {
            if c != s
                && ((km >> c) & 1) != 0
                && !merge_col(&mut next_known, &mut next_cols, q_next, c, cid)
            {
                return None;
            }
        }
        if ((km >> s) & 1) != 0 {
            let cs = spec.cols[q][s];
            match targets.len() {
                0 if cs != pool.zero_id => return None,
                1 if !merge_col(
                    &mut next_known,
                    &mut next_cols,
                    q_next,
                    targets[0] as usize,
                    cs,
                ) =>
                {
                    return None;
                }
                _ => {}
            }
        }
    }
    if !any_fired {
        return None;
    }

    if targets.len() == 2 {
        let (t0, t1) = (targets[0] as usize, targets[1] as usize);
        for q in 0..num_masks {
            if !spec.reachable[q] || (q & g_mask) != g_mask || ((spec.known[q] >> s) & 1) == 0 {
                continue;
            }
            let q_next = if ((q >> s) & 1) != 0 {
                (q & !(1usize << s)) | t_mask
            } else {
                q
            };
            let cs = spec.cols[q][s];
            let k0 = ((next_known[q_next] >> t0) & 1) != 0;
            let k1 = ((next_known[q_next] >> t1) & 1) != 0;
            match (k0, k1) {
                (true, true) if pool.add(next_cols[q_next][t0], next_cols[q_next][t1]) != cs => {
                    return None;
                }
                (true, false) => {
                    let diff = pool.sub(cs, next_cols[q_next][t0])?;
                    if !merge_col(&mut next_known, &mut next_cols, q_next, t1, diff) {
                        return None;
                    }
                }
                (false, true) => {
                    let diff = pool.sub(cs, next_cols[q_next][t1])?;
                    if !merge_col(&mut next_known, &mut next_cols, q_next, t0, diff) {
                        return None;
                    }
                }
                (false, false) => return None,
                _ => {}
            }
        }
    }

    let next = PartialSpec {
        n,
        reachable: next_reach,
        known: next_known,
        cols: next_cols,
    };
    (next != *spec).then_some(next)
}

fn try_zero_aux_dead_pad(
    lm: &LeafMatrix,
    ops: &[CompactOp],
    final_spec: &PartialSpec,
) -> Option<Vec<CompactOp>> {
    let n = lm.width;
    let mut touched = vec![false; n];
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            if (v as usize) < n {
                touched[v as usize] = true;
            }
        }
    }
    let untouched: Vec<u32> = (0..n).filter(|&i| !touched[i]).map(|i| i as u32).collect();
    if untouched.is_empty() || untouched.len() > 2 || n < 3 {
        return None;
    }
    for g1 in 0..n as u32 {
        if untouched.contains(&g1) {
            continue;
        }
        for g2 in (g1 + 1)..n as u32 {
            if untouched.contains(&g2) {
                continue;
            }
            let pair_mask = (1usize << g1) | (1usize << g2);
            if final_spec
                .reachable
                .iter()
                .enumerate()
                .any(|(q, &r)| r && (q & pair_mask) == pair_mask)
            {
                continue;
            }
            for s in 0..n as u32 {
                if s != g1 && s != g2 && !untouched.contains(&s) {
                    let mut cand = ops.to_vec();
                    cand.push(make_d0_op(s, &[g1, g2], &untouched));
                    if verify_leaf_candidate_exact(lm, &cand, n) {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

fn consider_candidate(
    lm: &LeafMatrix,
    cand_ops: &[CompactOp],
    final_spec: Option<&PartialSpec>,
    max_ops: Option<usize>,
    best: &mut Option<MatrixSynthesis>,
) {
    let n = lm.width;
    let mut try_emit = |ops: Vec<CompactOp>, width: usize| {
        if max_ops.is_some_and(|lim| ops.len() > lim)
            || best
                .as_ref()
                .is_some_and(|b| (ops.len(), width - n) > (b.ops.len(), b.auxiliaries))
            || !verify_leaf_candidate_exact(lm, &ops, width)
        {
            return;
        }
        if let Ok(syn) = encode_synthesis(ops, n, width, max_ops) {
            if best.as_ref().is_none_or(|b| {
                (syn.ops.len(), syn.auxiliaries, &syn.pid) < (b.ops.len(), b.auxiliaries, &b.pid)
            }) {
                *best = Some(syn);
            }
        }
    };

    let (mut max_var, mut touched) = (0u32, vec![false; n]);
    for op in cand_ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            max_var = max_var.max(v);
            if (v as usize) < n {
                touched[v as usize] = true;
            }
        }
    }
    if (max_var as usize) < n && !cand_ops.is_empty() {
        if touched.iter().all(|&t| t) {
            try_emit(cand_ops.to_vec(), n);
        } else if let Some(padded) =
            final_spec.and_then(|sp| try_zero_aux_dead_pad(lm, cand_ops, sp))
        {
            try_emit(padded, n);
        }
    }
    let (fin_ops, fin_w) = finalize_ops_with_clear_and_pad(cand_ops, n);
    try_emit(fin_ops, fin_w);
}

fn try_single_matrix_suffix(
    lm: &LeafMatrix,
    prefix_ops: &[CompactOp],
    spec: &PartialSpec,
    pool: &ColPool,
    max_ops: Option<usize>,
    best: &mut Option<MatrixSynthesis>,
) {
    let Some(mat) = spec.single_compatible_matrix(pool) else {
        return;
    };
    if mat.is_identity() {
        consider_candidate(lm, prefix_ops, Some(spec), max_ops, best);
    } else {
        let data: Vec<SignedInt> = mat.data.iter().map(SignedInt::from_nat).collect();
        for tail in raw_matrix_candidates(lm.width, &data, true)
            .into_iter()
            .take(2)
        {
            let mut combined = prefix_ops.to_vec();
            combined.extend(tail);
            consider_candidate(lm, &combined, None, max_ops, best);
        }
    }
}

/// Forward algebraic guarded-op peeling over partial mask specifications (`width <= 8`).
pub(crate) fn try_peel_guarded_d0(
    lm: &LeafMatrix,
    max_ops: Option<usize>,
) -> Option<MatrixSynthesis> {
    let n = lm.width;
    if !(2..=MAX_PEEL_WIDTH).contains(&n) {
        return None;
    }
    let mut pool = ColPool::new(n);
    let root_spec = PartialSpec::from_leaf_matrix(lm, &mut pool);
    let mut best: Option<MatrixSynthesis> = None;

    let mut guard_sets: Vec<Vec<SmallVec<[u32; 2]>>> = vec![Vec::new(); n];
    for (s, gvec) in guard_sets.iter_mut().enumerate().take(n) {
        gvec.push(SmallVec::new());
        for g1 in 0..n as u32 {
            if g1 as usize == s {
                continue;
            }
            gvec.push(SmallVec::from_slice(&[g1]));
            for g2 in (g1 + 1)..n as u32 {
                if g2 as usize != s {
                    gvec.push(SmallVec::from_slice(&[g1, g2]));
                }
            }
        }
    }

    let mut beam: Vec<(Vec<CompactOp>, PartialSpec)> = vec![(Vec::new(), root_spec)];
    let mut visited: FxHashSet<u64> = FxHashSet::default();
    visited.insert(beam[0].1.fingerprint());
    let depth_limit = max_ops.map_or(MAX_PEEL_DEPTH, |m| m.min(MAX_PEEL_DEPTH));

    for depth in 0..depth_limit {
        if best
            .as_ref()
            .is_some_and(|b| b.auxiliaries == 0 && b.ops.len() <= depth + 1)
        {
            break;
        }
        type BeamEntry = ((u8, usize, usize, usize), Vec<CompactOp>, PartialSpec);
        let mut next_beam: Vec<BeamEntry> = Vec::new();

        for (prefix_ops, spec) in &beam {
            if !prefix_ops.is_empty() {
                try_single_matrix_suffix(lm, prefix_ops, spec, &pool, max_ops, &mut best);
            }
            for (s, gsets) in guard_sets.iter().enumerate().take(n) {
                for guards in gsets {
                    let g_mask: usize = guards.iter().fold(0, |m, &g| m | (1usize << g));
                    let Some(qw) = (0..spec.reachable.len()).find(|&q| {
                        spec.reachable[q]
                            && (q & g_mask) == g_mask
                            && ((spec.known[q] >> s) & 1) != 0
                    }) else {
                        continue;
                    };
                    let (cs, kmw) = (spec.cols[qw][s], spec.known[qw]);
                    let mut cand_targets: SmallVec<[SmallVec<[u32; 2]>; 16]> = SmallVec::new();
                    if cs == pool.zero_id {
                        cand_targets.push(SmallVec::new());
                    }
                    for t0 in 0..n as u32 {
                        let t0u = t0 as usize;
                        if t0u == s || ((g_mask >> t0u) & 1) != 0 {
                            continue;
                        }
                        let k0 = ((kmw >> t0u) & 1) != 0;
                        if !k0 || spec.cols[qw][t0u] == cs {
                            cand_targets.push(SmallVec::from_slice(&[t0]));
                        }
                        for t1 in (t0 + 1)..n as u32 {
                            let t1u = t1 as usize;
                            if t1u == s || ((g_mask >> t1u) & 1) != 0 {
                                continue;
                            }
                            let k1 = ((kmw >> t1u) & 1) != 0;
                            let ok = match (k0, k1) {
                                (true, true) => {
                                    pool.add(spec.cols[qw][t0u], spec.cols[qw][t1u]) == cs
                                }
                                (true, false) => pool.sub(cs, spec.cols[qw][t0u]).is_some(),
                                (false, true) => pool.sub(cs, spec.cols[qw][t1u]).is_some(),
                                (false, false) => false,
                            };
                            if ok {
                                cand_targets.push(SmallVec::from_slice(&[t0, t1]));
                            }
                        }
                    }

                    for tgts in &cand_targets {
                        let Some(next_spec) = apply_peel_op(spec, s, guards, tgts, &mut pool)
                        else {
                            continue;
                        };
                        let mut next_ops = prefix_ops.clone();
                        next_ops.push(make_d0_op(s as u32, guards, tgts));
                        if next_spec.is_identity(&pool) {
                            consider_candidate(lm, &next_ops, Some(&next_spec), max_ops, &mut best);
                            continue;
                        }
                        if visited.insert(next_spec.fingerprint()) {
                            let sc = next_spec.score(&pool);
                            next_beam.push((sc, next_ops, next_spec));
                        }
                    }
                }
            }
        }
        if next_beam.is_empty() {
            break;
        }
        next_beam.sort_by_key(|(sc, ops, _)| (*sc, ops.len()));
        next_beam.truncate(PEEL_BEAM_WIDTH);
        beam = next_beam
            .into_iter()
            .map(|(_, ops, sp)| (ops, sp))
            .collect();
    }

    for (prefix_ops, spec) in &beam {
        try_single_matrix_suffix(lm, prefix_ops, spec, &pool, max_ops, &mut best);
    }
    best
}

// ---------------------------------------------------------------------------
// Algorithm B: Liveness-Recycling Sub-DAG ROBDD Synthesis
// ---------------------------------------------------------------------------

/// Compact sub-DAG ROBDD synthesis skipping pure-identity columns and recycling dead node banks.
pub(crate) fn synthesize_leaf_matrix_bdd_compact(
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

    let passthrough: Vec<bool> = (0..n)
        .map(|c| {
            leaf_mats.iter().all(|mat| {
                (0..n).all(|r| mat.get(r, c) == if r == c { &Nat::ONE } else { &Nat::ZERO })
            })
        })
        .collect();
    let routed_vars: Vec<usize> = (0..n).filter(|&c| !passthrough[c]).collect();
    if routed_vars.is_empty() {
        return Err(EvalError::InvalidInput("all columns are identity".into()));
    }
    let bank_size = routed_vars.len() as u32;
    let (need_doubling, need_fan) = matrix_scratch_needs(&leaf_mats);

    let mut cond_var = vec![None; n];
    let mut next_aux = n as u32;
    for (v, slot) in cond_var.iter_mut().enumerate() {
        if has_branch_var[v] {
            let row_untouched = passthrough[v]
                && leaf_mats
                    .iter()
                    .all(|mat| (0..n).all(|c| c == v || mat.get(v, c).is_zero()));
            *slot = Some(if row_untouched {
                v as u32
            } else {
                let a = next_aux;
                next_aux += 1;
                a
            });
        }
    }

    let mut bank_pool: Vec<u32> = Vec::new();
    let alloc_bank = |pool: &mut Vec<u32>, cur: &mut u32| -> u32 {
        pool.pop().unwrap_or_else(|| {
            let base = *cur;
            *cur += bank_size;
            base
        })
    };

    let mut node_bank: Vec<Option<u32>> = vec![None; lm.nodes.len()];
    let root_bank = alloc_bank(&mut bank_pool, &mut next_aux);
    node_bank[lm.root] = Some(root_bank);

    let mut body_ops = Vec::new();
    for (k, &cv) in cond_var.iter().enumerate().take(n) {
        let routed_pos = routed_vars.iter().position(|&rv| rv == k);
        let aux_cond = cv.filter(|&c| (c as usize) >= n);
        match (routed_pos, aux_cond) {
            (Some(rp), Some(c)) => {
                body_ops.push(make_d0_op(k as u32, &[], &[c, root_bank + rp as u32]));
            }
            (Some(rp), None) => {
                body_ops.push(make_d0_op(k as u32, &[], &[root_bank + rp as u32]));
            }
            (None, Some(c)) => {
                let tmp = next_aux;
                next_aux += 1;
                body_ops.push(make_d0_op(k as u32, &[], &[c, tmp]));
                body_ops.push(make_d0_op(tmp, &[], &[k as u32]));
            }
            (None, None) => {}
        }
    }

    let mut take_opt = |flag: bool| -> Option<u32> {
        flag.then(|| {
            let v = next_aux;
            next_aux += 1;
            v
        })
    };
    let (s0, s1, fan) = (
        take_opt(need_doubling),
        take_opt(need_doubling),
        take_opt(need_fan),
    );

    for &idx in topo {
        let src_bank = node_bank[idx].expect("topological order guarantees bank allocated");
        match &lm.nodes[idx] {
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                let cond = cond_var[*var as usize].unwrap();
                let pos_bank = *node_bank[*if_pos]
                    .get_or_insert_with(|| alloc_bank(&mut bank_pool, &mut next_aux));
                let zero_bank = *node_bank[*if_zero]
                    .get_or_insert_with(|| alloc_bank(&mut bank_pool, &mut next_aux));
                for rp in 0..bank_size {
                    body_ops.push(make_d0_op(src_bank + rp, &[cond], &[pos_bank + rp]));
                    body_ops.push(make_d0_op(src_bank + rp, &[], &[zero_bank + rp]));
                }
            }
            LeafNode::Leaf { mat, .. } => {
                for (rp, &c) in routed_vars.iter().enumerate() {
                    emit_col_binary_doubling(
                        &mut body_ops,
                        src_bank + rp as u32,
                        mat,
                        c,
                        0,
                        s0,
                        s1,
                        fan,
                    );
                }
            }
        }
        bank_pool.push(src_bank);
    }

    for c in cond_var.iter().flatten().copied() {
        if (c as usize) >= n {
            body_ops.push(make_d0_op(c, &[], &[]));
        }
    }

    let (ops, total_width) = finalize_ops_with_clear_and_pad(&body_ops, n);
    if !verify_leaf_candidate_exact(lm, &ops, total_width) {
        return Err(EvalError::InvalidInput(
            "compact BDD synthesis failed exact LeafMatrixHash verification".into(),
        ));
    }
    encode_synthesis(ops, n, total_width, max_ops)
}
