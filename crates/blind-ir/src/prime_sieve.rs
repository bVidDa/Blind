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

use serde::Serialize;

use crate::hash::Hasher128;
use crate::ir::CompactOp;

const MAX_CLAUSE_RANK: usize = 4;
const MAX_ROTATION_OPS: usize = 64;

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
fn map_and_sort_op(op: &CompactOp, mut f: impl FnMut(u32) -> u32) -> CompactOp {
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

/// Forward Pass-1 rank-<=4 non-coexistence dead-op elimination (`width <= 64` bitmask path).
fn forward_pass1_u64(ops: &mut Vec<CompactOp>) -> usize {
    let (mut zeros, mut clauses, mut w, mut removed) = (0u64, Vec::with_capacity(ops.len()), 0, 0);
    for i in 0..ops.len() {
        let op = ops[i];
        if op.nsrc == 0 {
            removed += 1;
            continue;
        }
        let s = slice_mask64(op.src_slice());
        let g = slice_mask64(op.guard_slice());
        let t = slice_mask64(op.target_slice());
        let req = s | g;
        if (zeros & req) != 0 || clauses.iter().any(|&c| (req & c) == c) {
            removed += 1;
            continue;
        }
        (ops[w], w) = (op, w + 1);
        if t != 0 {
            zeros &= !t;
            clauses.retain(|&c| (c & t) == 0);
        }
        if (req & t) == 0 && req != 0 && req.count_ones() <= MAX_CLAUSE_RANK as u32 {
            if req.count_ones() == 1 {
                zeros |= req;
                clauses.retain(|&c| (c & req) == 0);
            } else if (zeros & req) == 0 && !clauses.iter().any(|&c| (req & c) == c) {
                clauses.retain(|&c| (c & req) != req);
                clauses.push(req);
            }
        }
    }
    ops.truncate(w);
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
fn drop_targets_matching(op: &mut CompactOp, pred: impl Fn(u32) -> bool) -> usize {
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

/// Backward dead-target elimination: ONLY unguarded unary wipes `((v,), (), ())` mark `v` dead.
fn backward_dead_targets(ops: &mut [CompactOp], eff_width: usize) -> usize {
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

type OpLexKey = (u8, u8, u8, [u32; 2], [u32; 2], [u32; 2]);

#[inline]
const fn op_key(op: &CompactOp) -> OpLexKey {
    (
        op.nsrc, op.nguard, op.ntarget, op.sources, op.guards, op.targets,
    )
}

fn tentative_op_key(op: &CompactOp, orig_to_canon: &[Option<u32>], mut cur_next: u32) -> OpLexKey {
    let (mut fresh, mut n_fresh) = ([(0u32, 0u32); 6], 0usize);
    let mapped = map_and_sort_op(op, |v| {
        if let Some(c) = orig_to_canon[v as usize] {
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

fn hash_strict_form(active_width: usize, ops: &[CompactOp]) -> [u8; 16] {
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-prime-strict-v1");
    h.write_u64(active_width as u64);
    h.write_u64(ops.len() as u64);
    for op in ops {
        h.write_u8(op.nsrc);
        h.write_u8(op.nguard);
        h.write_u8(op.ntarget);
        for v in all_op_vars(op) {
            h.write_u32(v);
        }
    }
    h.finish().0
}

fn build_mazurkiewicz_dag(ops: &[CompactOp], eff_width: usize) -> (Vec<Vec<usize>>, Vec<usize>) {
    let n = ops.len();
    let (mut adj, mut in_deg) = (vec![Vec::new(); n], vec![0usize; n]);
    let masks: Option<Vec<(u64, u64, u64)>> = (eff_width <= 64).then(|| {
        ops.iter()
            .map(|o| {
                let s = slice_mask64(o.src_slice());
                (
                    s | slice_mask64(o.guard_slice()),
                    s | slice_mask64(o.target_slice()),
                    s,
                )
            })
            .collect()
    });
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
                    tentative_op_key(&ops[u], &orig_to_canon, next_canon),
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
    let measure = |xs: &[CompactOp]| {
        (
            xs.len(),
            xs.iter().map(|o| o.ntarget as usize).sum::<usize>(),
        )
    };

    loop {
        let before = measure(&cur);
        fixpoint_iters += 1;
        removed_dead_ops += if eff_width <= 64 {
            forward_pass1_u64(&mut cur)
        } else {
            forward_pass1_wide(&mut cur)
        };
        removed_dead_targets += backward_dead_targets(&mut cur, eff_width);
        let after = measure(&cur);
        debug_assert!(after <= before, "fixpoint measure must not increase");
        if after == before {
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

fn remap_origins(mut nf: StrictNormalForm, parent_orig: &[u32]) -> StrictNormalForm {
    for v in &mut nf.canonical_to_orig {
        *v = parent_orig[*v as usize];
    }
    nf
}

fn classify_rw(ops: &[CompactOp], width: usize) -> (Vec<bool>, Vec<bool>) {
    let (mut is_read, mut is_written) = (vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice() {
            (is_read[v as usize], is_written[v as usize]) = (true, true);
        }
        for &v in op.guard_slice() {
            is_read[v as usize] = true;
        }
        for &v in op.target_slice() {
            is_written[v as usize] = true;
        }
    }
    (is_read, is_written)
}

fn strip_write_only_sinks(nf: &StrictNormalForm) -> StrictNormalForm {
    let (is_read, is_written) = classify_rw(&nf.ops, nf.active_width);
    let stripped: Vec<CompactOp> = nf
        .ops
        .iter()
        .map(|&op| {
            let mut copy = op;
            drop_targets_matching(&mut copy, |t| {
                is_written[t as usize] && !is_read[t as usize]
            });
            copy
        })
        .collect();
    remap_origins(
        prime_normalize_l0(&stripped, nf.active_width),
        &nf.canonical_to_orig,
    )
}

fn build_const_guard_branch(
    strict: &StrictNormalForm,
    orig_g: u32,
    canon_g: u32,
) -> ConstGuardBranch {
    let aw = strict.active_width;
    let ops_zero: Vec<CompactOp> = strict
        .ops
        .iter()
        .copied()
        .filter(|op| !op.guard_slice().contains(&canon_g))
        .collect();
    let ops_pos: Vec<CompactOp> = strict
        .ops
        .iter()
        .map(|&op| {
            let (mut kept, mut nk) = ([0u32; 2], 0usize);
            for &g in op.guard_slice().iter().filter(|&&g| g != canon_g) {
                (kept[nk], nk) = (g, nk + 1);
            }
            CompactOp {
                guards: kept,
                nguard: nk as u8,
                ..op
            }
        })
        .collect();
    let branch_if_zero =
        remap_origins(prime_normalize_l0(&ops_zero, aw), &strict.canonical_to_orig);
    let branch_if_pos = remap_origins(prime_normalize_l0(&ops_pos, aw), &strict.canonical_to_orig);
    let core_if_zero = strip_write_only_sinks(&branch_if_zero);
    let core_if_pos = strip_write_only_sinks(&branch_if_pos);
    ConstGuardBranch {
        guard_var: orig_g,
        branch_if_zero,
        branch_if_pos,
        core_if_zero,
        core_if_pos,
    }
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn component_parents(strict: &StrictNormalForm) -> Vec<usize> {
    let (m, aw) = (strict.ops.len(), strict.active_width);
    let (mut parent, mut var_owner) = ((0..m).collect::<Vec<_>>(), vec![None::<usize>; aw]);
    for (idx, op) in strict.ops.iter().enumerate() {
        for v in all_op_vars(op) {
            if let Some(prev) = var_owner[v as usize] {
                let (ra, rb) = (uf_find(&mut parent, prev), uf_find(&mut parent, idx));
                if ra != rb {
                    parent[rb] = ra;
                }
            } else {
                var_owner[v as usize] = Some(idx);
            }
        }
    }
    parent
}

fn extract_factors(strict: &StrictNormalForm) -> Vec<PrimeFactor> {
    let (m, aw) = (strict.ops.len(), strict.active_width);
    let mut parent = component_parents(strict);
    let (mut root_to_group, mut groups) = (vec![None; m], Vec::<Vec<CompactOp>>::new());
    for (idx, &op) in strict.ops.iter().enumerate() {
        let r = uf_find(&mut parent, idx);
        let gid = *root_to_group[r].get_or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[gid].push(op);
    }
    let mut factors: Vec<PrimeFactor> = if groups.len() == 1 {
        vec![PrimeFactor {
            orig_vars: strict.canonical_to_orig.clone(),
            normal_form: strict.clone(),
        }]
    } else {
        groups
            .into_iter()
            .map(|comp_ops| {
                let nf = prime_normalize_l0(&comp_ops, aw);
                let orig_vars = nf
                    .canonical_to_orig
                    .iter()
                    .map(|&c| strict.canonical_to_orig[c as usize])
                    .collect();
                PrimeFactor {
                    normal_form: nf,
                    orig_vars,
                }
            })
            .collect()
    };
    factors.sort_by(|a, b| {
        let key = |f: &PrimeFactor| {
            (
                f.normal_form.active_width,
                f.normal_form.ops.len(),
                f.normal_form.strict_hash,
            )
        };
        key(a)
            .cmp(&key(b))
            .then_with(|| a.orig_vars.cmp(&b.orig_vars))
    });
    factors
}

fn prime_candidate(strict: &StrictNormalForm) -> bool {
    !strict.ops.is_empty() && strict.active_width != 0 && !strict.is_strictly_reduced()
}

/// Return the strict hash iff [`prime_factorize_l0`] would report an irreducible prime.
/// Atlas scans need neither the factor payloads nor the two branches of each static guard.
#[must_use]
pub fn irreducible_prime_hash_l0(ops: &[CompactOp], width: usize) -> Option<[u8; 16]> {
    let strict = prime_normalize_l0(ops, width);
    if !prime_candidate(&strict) {
        return None;
    }
    // A write-only sink or read-only guard is exactly a mismatch between these sets.
    let (is_read, is_written) = classify_rw(&strict.ops, strict.active_width);
    if is_read != is_written {
        return None;
    }
    // Each connected component has one self-parent, even before path compression.
    let parent = component_parents(&strict);
    let roots = parent.iter().enumerate().filter(|(i, p)| *i == **p).count();
    (roots == 1).then_some(strict.strict_hash)
}

/// Level 2: Compute connected-component factorization, passive sinks, and const-guard branches.
#[must_use]
pub fn prime_factorize_l0(ops: &[CompactOp], width: usize) -> PrimeFactorization {
    let strict = prime_normalize_l0(ops, width);
    let aw = strict.active_width;
    if strict.ops.is_empty() || aw == 0 {
        return PrimeFactorization {
            strict,
            factors: Vec::new(),
            passive_sinks: Vec::new(),
            const_guards: Vec::new(),
            core_without_sinks: None,
            is_irreducible_prime: false,
        };
    }

    let (is_read, is_written) = classify_rw(&strict.ops, aw);
    let (mut passive_sinks, mut guard_pairs) = (Vec::new(), Vec::new());
    for v in 0..aw {
        if is_written[v] && !is_read[v] {
            passive_sinks.push(strict.canonical_to_orig[v]);
        } else if is_read[v] && !is_written[v] {
            guard_pairs.push((strict.canonical_to_orig[v], v as u32));
        }
    }
    passive_sinks.sort_unstable();
    guard_pairs.sort_unstable();

    let const_guards = guard_pairs
        .into_iter()
        .map(|(orig_g, canon_g)| build_const_guard_branch(&strict, orig_g, canon_g))
        .collect::<Vec<_>>();
    let core_without_sinks = (!passive_sinks.is_empty()).then(|| strip_write_only_sinks(&strict));
    let factors = extract_factors(&strict);
    let is_irreducible_prime = !strict.ops.is_empty()
        && !strict.is_strictly_reduced()
        && factors.len() == 1
        && passive_sinks.is_empty()
        && const_guards.is_empty();

    PrimeFactorization {
        strict,
        factors,
        passive_sinks,
        const_guards,
        core_without_sinks,
        is_irreducible_prime,
    }
}

/// Level 3: Compute the asymptotic-only cyclic conjugacy invariant across pass rotations.
///
/// **NEVER valid for direct `STOP` or single-pass `apply` equivalence.**
#[must_use]
pub fn asymptotic_conjugacy_l0(ops: &[CompactOp], width: usize) -> AsymptoticConjugacy {
    let strict = prime_normalize_l0(ops, width);
    let n = strict.ops.len();
    if n == 0 || n > MAX_ROTATION_OPS {
        return AsymptoticConjugacy {
            asymptotic_min_rotation_hash: None,
            best_rotation: 0,
            rotations_checked: 0,
        };
    }

    let mut best_key = (strict.active_width, strict.ops.len(), strict.strict_hash);
    let mut best_rot = 0usize;
    let mut rotated = Vec::with_capacity(n);
    for r in 1..n {
        rotated.clear();
        rotated.extend_from_slice(&strict.ops[r..]);
        rotated.extend_from_slice(&strict.ops[..r]);
        let nf = prime_normalize_l0(&rotated, strict.active_width);
        let key = (nf.active_width, nf.ops.len(), nf.strict_hash);
        if key < best_key {
            (best_key, best_rot) = (key, r);
        }
    }

    AsymptoticConjugacy {
        asymptotic_min_rotation_hash: Some(best_key.2),
        best_rotation: best_rot,
        rotations_checked: n,
    }
}
