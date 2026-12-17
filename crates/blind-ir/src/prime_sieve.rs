//! Exact Prime PID Sieve & Rewrite Algebra for flat L0 programs.
//!
//! Strictly separates three equivalence levels:
//! - **Level 1 (`StrictNormalForm`)**: Exact semantic equivalence on ALL `N^W`
//!   (`apply`, `evaluate`, `STOP`): fixpoint of Pass-1 rank-<=4 non-coexistence dead-op
//!   elimination + backward dead-target elimination + canonical Mazurkiewicz trace order
//!   + canonical alpha-renaming.
//! - **Level 2 (`PrimeFactorization`)**: Disjoint-variable connected-component factorization
//!   `P = P_1 (x) ... (x) P_k`, passive write-only sinks, and explicit static bifurcation
//!   `(branch_if_zero, branch_if_pos)` for read-only constant guards (never discarded).
//! - **Level 3 (`AsymptoticConjugacy`)**: Cyclic-rotation conjugacy invariant.
//!   **Asymptotic-only: NEVER valid for direct `STOP` or single-pass `apply`!**

#[path = "prime_sieve_batch.rs"]
mod prime_sieve_batch;
pub use prime_sieve_batch::{
    asymptotic_conjugacy_l0, classify_prime_sieve_l0, irreducible_prime_hash_l0, prime_factorize_l0,
};

use serde::Serialize;

use crate::hash::Hasher128;
use crate::ir::CompactOp;

const MAX_CLAUSE_RANK: usize = 4;
const MAX_ROTATION_OPS: usize = 64;

const EMPTY_COMPACT_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

/// Coarse Level 2 prime-sieve classification without allocating factor payloads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum PrimeSieveClass {
    StrictReducible,
    Composite,
    PassiveSink,
    ConstGuard,
    IrreduciblePrime,
}

/// Level 1: Exact `N^W`-equivalent canonical normal form (`apply`, `evaluate`, `STOP`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StrictNormalForm {
    pub ops: Vec<CompactOp>,
    pub original_width: usize,
    pub active_width: usize,
    pub canonical_to_orig: Vec<u32>,
    pub strict_hash: [u8; 16],
    pub removed_dead_ops: usize,
    pub removed_dead_targets: usize,
    pub commuted_swaps: usize,
    pub fixpoint_iters: usize,
}

impl StrictNormalForm {
    #[must_use]
    pub const fn is_strictly_reduced(&self) -> bool {
        self.removed_dead_ops > 0 || self.removed_dead_targets > 0
    }
}

/// One disjoint-variable connected-component factor in a Level 2 `PrimeFactorization`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PrimeFactor {
    pub normal_form: StrictNormalForm,
    pub orig_vars: Vec<u32>,
}

/// Explicit static bifurcation for a read-only constant guard variable (never written).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConstGuardBranch {
    pub guard_var: u32,
    pub branch_if_zero: StrictNormalForm,
    pub branch_if_pos: StrictNormalForm,
    pub core_if_zero: StrictNormalForm,
    pub core_if_pos: StrictNormalForm,
}

/// Level 2: Connected-component factorization, passive sinks, and const-guard bifurcations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PrimeFactorization {
    pub strict: StrictNormalForm,
    pub factors: Vec<PrimeFactor>,
    pub passive_sinks: Vec<u32>,
    pub const_guards: Vec<ConstGuardBranch>,
    pub core_without_sinks: Option<StrictNormalForm>,
    pub is_irreducible_prime: bool,
}

/// Level 3: Asymptotic-only cyclic-rotation conjugacy invariant.
///
/// # Soundness Warning
/// **NEVER valid for direct `STOP` or single-pass `apply` equivalence!**
/// Rotating a pass shifts the inter-pass observation cut where `STOP` is checked
/// (e.g., PID 1861 gives `StopResult::Never` while conjugate PID 2083 gives `Found(1)`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AsymptoticConjugacy {
    pub asymptotic_min_rotation_hash: Option<[u8; 16]>,
    pub best_rotation: usize,
    pub rotations_checked: usize,
}

#[inline]
fn map_role(xs: &[u32], f: &mut impl FnMut(u32) -> u32) -> [u32; 2] {
    let mut out = [0u32; 2];
    for (i, &v) in xs.iter().take(2).enumerate() {
        out[i] = f(v);
    }
    if xs.len() >= 2 && out[0] > out[1] {
        out.swap(0, 1);
    }
    out
}

#[inline]
pub(crate) fn map_and_sort_op(op: &CompactOp, mut f: impl FnMut(u32) -> u32) -> CompactOp {
    let (ns, ng, nt) = (op.nsrc.min(2), op.nguard.min(2), op.ntarget.min(2));
    CompactOp {
        sources: map_role(&op.sources[..ns as usize], &mut f),
        guards: map_role(&op.guards[..ng as usize], &mut f),
        targets: map_role(&op.targets[..nt as usize], &mut f),
        nsrc: ns,
        nguard: ng,
        ntarget: nt,
    }
}

#[inline]
fn all_op_vars(op: &CompactOp) -> impl Iterator<Item = u32> + '_ {
    op.src_slice()
        .iter()
        .chain(op.guard_slice())
        .chain(op.target_slice())
        .copied()
}

#[inline]
fn slice_mask64(xs: &[u32]) -> u64 {
    xs.iter().fold(0u64, |m, &v| m | (1u64 << v))
}

#[inline]
fn op_masks64(op: &CompactOp) -> (u64, u64, u64) {
    let s = slice_mask64(op.src_slice());
    (
        s | slice_mask64(op.guard_slice()),
        s | slice_mask64(op.target_slice()),
        s,
    )
}

/// Exact Mazurkiewicz commutation predicate on two flat L0 instructions.
///
/// With `R = S u G`, `W = S u T`, `C = S`, two ops commute on all `N^W` iff
/// `(W1 n R2) == 0 && (W2 n R1) == 0 && (C1 n C2) == 0` (shared targets commute).
#[must_use]
pub fn ops_commute(a: &CompactOp, b: &CompactOp) -> bool {
    let disj = |xs: &[u32], ys: &[u32]| xs.iter().all(|x| !ys.contains(x));
    let (sa, ga, ta) = (a.src_slice(), a.guard_slice(), a.target_slice());
    let (sb, gb, tb) = (b.src_slice(), b.guard_slice(), b.target_slice());
    disj(sa, sb)
        && disj(sa, gb)
        && disj(ta, sb)
        && disj(ta, gb)
        && disj(sb, ga)
        && disj(tb, sa)
        && disj(tb, ga)
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct SmallClause {
    vars: [u32; MAX_CLAUSE_RANK],
    len: u8,
}

impl SmallClause {
    fn from_req(s: &[u32], g: &[u32]) -> Option<Self> {
        let (mut vars, mut len) = ([0u32; MAX_CLAUSE_RANK], 0usize);
        for &v in s.iter().chain(g) {
            if !vars[..len].contains(&v) {
                if len == MAX_CLAUSE_RANK {
                    return None;
                }
                (vars[len], len) = (v, len + 1);
            }
        }
        vars[..len].sort_unstable();
        Some(Self {
            vars,
            len: len as u8,
        })
    }
    fn sl(&self) -> &[u32] {
        &self.vars[..self.len as usize]
    }
    fn subset_of(&self, other: &Self) -> bool {
        self.sl()
            .iter()
            .all(|v| other.sl().binary_search(v).is_ok())
    }
    fn intersects(&self, ys: &[u32]) -> bool {
        self.sl().iter().any(|v| ys.contains(v))
    }
}

#[inline]
fn retain_u64(xs: &mut [u64], len: &mut usize, pred: impl Fn(u64) -> bool) {
    let mut w = 0usize;
    for i in 0..*len {
        let v = xs[i];
        if pred(v) {
            xs[w] = v;
            w += 1;
        }
    }
    *len = w;
}

/// Forward Pass-1 rank-<=4 non-coexistence dead-op elimination (`width <= 64`, caller-owned clause buffer).
fn forward_pass1_u64_buf(ops: &mut [CompactOp], len: &mut usize, clauses: &mut [u64]) -> usize {
    let (mut zeros, mut n_clauses, mut w, mut removed) = (0u64, 0usize, 0usize, 0usize);
    for i in 0..*len {
        let op = ops[i];
        if op.nsrc == 0 {
            removed += 1;
            continue;
        }
        let (s, g, t) = (
            slice_mask64(op.src_slice()),
            slice_mask64(op.guard_slice()),
            slice_mask64(op.target_slice()),
        );
        let req = s | g;
        if (zeros & req) != 0 || clauses[..n_clauses].iter().any(|&c| (req & c) == c) {
            removed += 1;
            continue;
        }
        (ops[w], w) = (op, w + 1);
        if t != 0 {
            zeros &= !t;
            retain_u64(clauses, &mut n_clauses, |c| (c & t) == 0);
        }
        if (req & t) == 0 && req != 0 && req.count_ones() <= MAX_CLAUSE_RANK as u32 {
            if req.count_ones() == 1 {
                zeros |= req;
                retain_u64(clauses, &mut n_clauses, |c| (c & req) == 0);
            } else if (zeros & req) == 0 && !clauses[..n_clauses].iter().any(|&c| (req & c) == c) {
                retain_u64(clauses, &mut n_clauses, |c| (c & req) != req);
                clauses[n_clauses] = req;
                n_clauses += 1;
            }
        }
    }
    *len = w;
    removed
}

/// Forward Pass-1 rank-<=4 non-coexistence dead-op elimination (`width <= 64` bitmask path).
fn forward_pass1_u64(ops: &mut Vec<CompactOp>) -> usize {
    let mut len = ops.len();
    let mut clauses = vec![0u64; len];
    let removed = forward_pass1_u64_buf(ops, &mut len, &mut clauses);
    ops.truncate(len);
    removed
}

/// Forward Pass-1 rank-<=4 non-coexistence dead-op elimination (arbitrary width).
fn forward_pass1_wide(ops: &mut Vec<CompactOp>) -> usize {
    let (mut clauses, mut w, mut removed) = (Vec::<SmallClause>::with_capacity(ops.len()), 0, 0);
    for i in 0..ops.len() {
        let op = ops[i];
        if op.nsrc == 0 {
            removed += 1;
            continue;
        }
        let ts = op.target_slice();
        let req = SmallClause::from_req(op.src_slice(), op.guard_slice());
        if let Some(r) = req {
            if clauses.iter().any(|c| c.subset_of(&r)) {
                removed += 1;
                continue;
            }
        }
        (ops[w], w) = (op, w + 1);
        if !ts.is_empty() {
            clauses.retain(|c| !c.intersects(ts));
        }
        if let Some(r) = req {
            if r.len > 0 && !r.intersects(ts) && !clauses.iter().any(|c| c.subset_of(&r)) {
                clauses.retain(|c| !r.subset_of(c));
                clauses.push(r);
            }
        }
    }
    ops.truncate(w);
    removed
}

#[inline]
pub(crate) fn drop_targets_matching(op: &mut CompactOp, pred: impl Fn(u32) -> bool) -> usize {
    let (mut kept, mut nkept, mut dropped) = ([0u32; 2], 0usize, 0usize);
    for &t in op.target_slice() {
        if pred(t) {
            dropped += 1;
        } else {
            (kept[nkept], nkept) = (t, nkept + 1);
        }
    }
    if dropped > 0 {
        (op.targets, op.ntarget) = (kept, nkept as u8);
    }
    dropped
}

/// Stack-only backward dead-target elimination for `width <= 64`.
fn backward_dead_targets_u64(ops: &mut [CompactOp]) -> usize {
    let (mut removed, mut dead) = (0usize, 0u64);
    for op in ops.iter_mut().rev() {
        if dead != 0 && op.ntarget != 0 {
            removed += drop_targets_matching(op, |t| ((dead >> t) & 1) != 0);
        }
        if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 {
            dead |= 1u64 << op.sources[0];
        } else {
            dead &= !(slice_mask64(op.src_slice()) | slice_mask64(op.guard_slice()));
        }
    }
    removed
}

/// Backward dead-target elimination: ONLY unguarded unary wipes `((v,), (), ())` mark `v` dead.
fn backward_dead_targets(ops: &mut [CompactOp], eff_width: usize) -> usize {
    if eff_width <= 64 {
        return backward_dead_targets_u64(ops);
    }
    let mut removed = 0usize;
    let mut dead_words = vec![0u64; eff_width.div_ceil(64).max(1)];
    for op in ops.iter_mut().rev() {
        removed +=
            drop_targets_matching(op, |t| ((dead_words[t as usize / 64] >> (t % 64)) & 1) != 0);
        if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 {
            let v = op.sources[0] as usize;
            dead_words[v / 64] |= 1u64 << (v % 64);
        } else {
            for &v in op.src_slice().iter().chain(op.guard_slice()) {
                dead_words[v as usize / 64] &= !(1u64 << (v % 64));
            }
        }
    }
    removed
}

pub(crate) type OpLexKey = (u8, u8, u8, [u32; 2], [u32; 2], [u32; 2]);

#[inline]
pub(crate) const fn op_key(op: &CompactOp) -> OpLexKey {
    (
        op.nsrc, op.nguard, op.ntarget, op.sources, op.guards, op.targets,
    )
}

#[inline]
pub(crate) fn tentative_op_key(
    op: &CompactOp,
    lookup: impl Fn(u32) -> Option<u32>,
    mut cur_next: u32,
) -> OpLexKey {
    let (mut fresh, mut n_fresh) = ([(0u32, 0u32); 6], 0usize);
    let mapped = map_and_sort_op(op, |v| {
        if let Some(c) = lookup(v) {
            return c;
        }
        if let Some(&(_, cv)) = fresh[..n_fresh].iter().find(|&&(ov, _)| ov == v) {
            return cv;
        }
        let cv = cur_next;
        cur_next += 1;
        (fresh[n_fresh], n_fresh) = ((v, cv), n_fresh + 1);
        cv
    });
    op_key(&mapped)
}

#[inline]
pub(crate) fn hash_op(h: &mut Hasher128, op: &CompactOp) {
    h.write_u8(op.nsrc);
    h.write_u8(op.nguard);
    h.write_u8(op.ntarget);
    for v in all_op_vars(op) {
        h.write_u32(v);
    }
}

fn hash_strict_form(active_width: usize, ops: &[CompactOp]) -> [u8; 16] {
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-prime-strict-v1");
    h.write_u64(active_width as u64);
    h.write_u64(ops.len() as u64);
    for op in ops {
        hash_op(&mut h, op);
    }
    h.finish().0
}

fn build_mazurkiewicz_dag(ops: &[CompactOp], eff_width: usize) -> (Vec<Vec<usize>>, Vec<usize>) {
    let n = ops.len();
    let (mut adj, mut in_deg) = (vec![Vec::new(); n], vec![0usize; n]);
    let masks: Option<Vec<(u64, u64, u64)>> =
        (eff_width <= 64).then(|| ops.iter().map(op_masks64).collect());
    for i in 0..n {
        for j in (i + 1)..n {
            let commutes = match &masks {
                Some(m) => {
                    (m[i].1 & m[j].0) == 0 && (m[j].1 & m[i].0) == 0 && (m[i].2 & m[j].2) == 0
                }
                None => ops_commute(&ops[i], &ops[j]),
            };
            if !commutes {
                adj[i].push(j);
                in_deg[j] += 1;
            }
        }
    }
    (adj, in_deg)
}

/// Canonical Mazurkiewicz trace topological order + incremental alpha-renaming.
fn mazurkiewicz_canonicalize(
    ops: &[CompactOp],
    eff_width: usize,
) -> (Vec<CompactOp>, Vec<u32>, usize) {
    let n = ops.len();
    if n == 0 {
        return (Vec::new(), Vec::new(), 0);
    }
    let (adj, mut in_deg) = build_mazurkiewicz_dag(ops, eff_width);
    let mut desc_count: Vec<u32> = adj.iter().map(|a| a.len() as u32).collect();
    if n <= 64 {
        let mut reach = vec![0u64; n];
        for i in (0..n).rev() {
            let m = adj[i].iter().fold(0u64, |a, &v| a | (1u64 << v) | reach[v]);
            (reach[i], desc_count[i]) = (m, m.count_ones());
        }
    }

    let mut ready: Vec<usize> = (0..n).filter(|&i| in_deg[i] == 0).collect();
    let mut orig_to_canon: Vec<Option<u32>> = vec![None; eff_width];
    let mut canonical_to_orig: Vec<u32> = Vec::with_capacity(eff_width.min(n * 4));
    let (mut out_ops, mut order) = (Vec::with_capacity(n), Vec::with_capacity(n));

    while !ready.is_empty() {
        let next_canon = canonical_to_orig.len() as u32;
        let best_pos = (0..ready.len())
            .min_by_key(|&pos| {
                let u = ready[pos];
                (
                    tentative_op_key(&ops[u], |v| orig_to_canon[v as usize], next_canon),
                    adj[u].len(),
                    desc_count[u],
                    op_key(&ops[u]),
                )
            })
            .unwrap_or(0);
        let u = ready.swap_remove(best_pos);
        order.push(u);
        out_ops.push(map_and_sort_op(&ops[u], |v| {
            *orig_to_canon[v as usize].get_or_insert_with(|| {
                canonical_to_orig.push(v);
                (canonical_to_orig.len() - 1) as u32
            })
        }));
        for &v in &adj[u] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                ready.push(v);
            }
        }
    }

    let swaps = order
        .iter()
        .enumerate()
        .map(|(a, &oa)| order[(a + 1)..].iter().filter(|&&ob| oa > ob).count())
        .sum();
    (out_ops, canonical_to_orig, swaps)
}

/// Level 1: Compute the exact `N^W`-equivalent canonical normal form of a flat L0 program.
#[must_use]
pub fn prime_normalize_l0(ops: &[CompactOp], width: usize) -> StrictNormalForm {
    let mut cur: Vec<CompactOp> = ops.iter().map(|o| map_and_sort_op(o, |v| v)).collect();
    let eff_width = cur
        .iter()
        .flat_map(all_op_vars)
        .fold(width, |acc, v| acc.max(v as usize + 1));
    let (mut removed_dead_ops, mut removed_dead_targets, mut fixpoint_iters) = (0, 0, 0);
    loop {
        fixpoint_iters += 1;
        let d_ops = if eff_width <= 64 {
            forward_pass1_u64(&mut cur)
        } else {
            forward_pass1_wide(&mut cur)
        };
        let d_targets = backward_dead_targets(&mut cur, eff_width);
        removed_dead_ops += d_ops;
        removed_dead_targets += d_targets;
        if d_ops == 0 && d_targets == 0 {
            break;
        }
    }

    let (canon_ops, canonical_to_orig, commuted_swaps) = mazurkiewicz_canonicalize(&cur, eff_width);
    let active_width = canonical_to_orig.len();
    let strict_hash = hash_strict_form(active_width, &canon_ops);

    StrictNormalForm {
        ops: canon_ops,
        original_width: width,
        active_width,
        canonical_to_orig,
        strict_hash,
        removed_dead_ops,
        removed_dead_targets,
        commuted_swaps,
        fixpoint_iters,
    }
}
