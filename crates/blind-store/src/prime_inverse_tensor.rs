//! Mazurkiewicz trace canonicalization, direct prime lookup, and disjoint tensor-product
//! recombination (`P1 (x) P2 ...`) split out of [`crate::prime_inverse`].

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_ir::{ops_commute, prime_normalize_l0, CompactOp};
use smallvec::SmallVec;

use crate::prime_atlas::{prime_atlas_probes, PrimeAtlas};
use crate::prime_inverse::{
    generate_permutations, matches_subset, remap_ops, DecodedPrime, InversePrimeResult,
    OutputSlice, SearchCtx, MAX_ENUM_SUBSET_VARS, MAX_PERM_WIDTH,
};

const MAX_MAZURKIEWICZ_BRANCHES: usize = 64;

pub(crate) fn compact_to_node(op: &CompactOp) -> Node {
    let s: SmallVec<[u32; 2]> = op.src_slice().iter().copied().collect();
    let g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
    let t: SmallVec<[u32; 2]> = op.target_slice().iter().copied().collect();
    Node::Ordinary(Row::new(s, g, t))
}

fn is_identity_label_order(label_order: &[u32]) -> bool {
    label_order
        .iter()
        .enumerate()
        .all(|(i, &v)| v as usize == i)
}

fn op_introduces_consecutive(
    op: &CompactOp,
    seen_mask: u64,
    mut next_var: u32,
) -> Option<(u64, u32)> {
    let mut mask = seen_mask;
    for &v in op
        .src_slice()
        .iter()
        .chain(op.guard_slice())
        .chain(op.target_slice())
    {
        if v >= 64 {
            return None;
        }
        let bit = 1u64 << v;
        if (mask & bit) == 0 {
            if v != next_var {
                return None;
            }
            mask |= bit;
            next_var += 1;
        }
    }
    Some((mask, next_var))
}

struct MazurkiewiczState<'a> {
    ops: &'a [CompactOp],
    adj: Vec<Vec<usize>>,
    in_deg: Vec<usize>,
    used: Vec<bool>,
    chosen: Vec<CompactOp>,
    limits: Limits,
    branches_left: usize,
    best: Option<Nat>,
}

impl<'a> MazurkiewiczState<'a> {
    fn dfs(&mut self, seen_mask: u64, next_var: u32) {
        if self.branches_left == 0 {
            return;
        }
        if self.chosen.len() == self.ops.len() {
            let nodes: Vec<Node> = self.chosen.iter().map(compact_to_node).collect();
            if let Ok((pid, order)) = encode(&nodes, &self.limits) {
                if is_identity_label_order(&order) && self.best.as_ref().is_none_or(|b| pid < *b) {
                    self.best = Some(pid);
                }
            }
            return;
        }
        for i in 0..self.ops.len() {
            if self.used[i] || self.in_deg[i] != 0 {
                continue;
            }
            let Some((next_mask, next_v)) =
                op_introduces_consecutive(&self.ops[i], seen_mask, next_var)
            else {
                continue;
            };
            if self.branches_left == 0 {
                break;
            }
            self.branches_left -= 1;
            self.used[i] = true;
            self.chosen.push(self.ops[i]);
            for k in 0..self.adj[i].len() {
                let nxt = self.adj[i][k];
                self.in_deg[nxt] -= 1;
            }
            self.dfs(next_mask, next_v);
            for k in 0..self.adj[i].len() {
                let nxt = self.adj[i][k];
                self.in_deg[nxt] += 1;
            }
            self.chosen.pop();
            self.used[i] = false;
        }
    }
}

/// Encode `ops` into the minimal valid TIPL PID whose canonical variable order is `0, 1, ...`.
pub(crate) fn encode_ops_exact_order(ops: &[CompactOp], limits: &Limits) -> Option<Nat> {
    if ops.is_empty() {
        return None;
    }
    let mut best: Option<Nat> = None;
    let mut consider = |candidate: &[CompactOp]| {
        let nodes: Vec<Node> = candidate.iter().map(compact_to_node).collect();
        if let Ok((pid, order)) = encode(&nodes, limits) {
            if is_identity_label_order(&order) && best.as_ref().is_none_or(|b| pid < *b) {
                best = Some(pid);
            }
        }
    };

    consider(ops);
    let max_v = ops
        .iter()
        .flat_map(|o| {
            o.src_slice()
                .iter()
                .chain(o.guard_slice())
                .chain(o.target_slice())
        })
        .copied()
        .max()
        .map_or(0, |v| v as usize + 1);
    let nf = prime_normalize_l0(ops, max_v);
    if !nf.ops.is_empty() && is_identity_label_order(&nf.canonical_to_orig) {
        consider(&nf.ops);
    }
    if best.is_some() || ops.len() <= 1 || max_v > 64 {
        return best;
    }

    let n = ops.len();
    let mut adj = vec![Vec::new(); n];
    let mut in_deg = vec![0usize; n];
    for i in 0..n {
        for j in (i + 1)..n {
            if !ops_commute(&ops[i], &ops[j]) {
                adj[i].push(j);
                in_deg[j] += 1;
            }
        }
    }
    let mut st = MazurkiewiczState {
        ops,
        adj,
        in_deg,
        used: vec![false; n],
        chosen: Vec::with_capacity(n),
        limits: *limits,
        branches_left: MAX_MAZURKIEWICZ_BRANCHES,
        best,
    };
    st.dfs(0, 0);
    st.best
}

fn ops_match_subset_pairs<O: OutputSlice>(
    ops: &[CompactOp],
    subset: &[u32],
    pairs: &[(Vec<u64>, O)],
) -> bool {
    pairs
        .iter()
        .all(|(inp, exp)| matches_subset(ops, subset, inp, exp))
}

pub(crate) fn try_fast_probe_lookup(
    atlas: &PrimeAtlas,
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    let canon = prime_atlas_probes(ctx.width);
    let mut probe_outs = Vec::with_capacity(4);
    for c_in in &canon {
        let out = ctx
            .pairs
            .iter()
            .find(|(inp, _)| inp == c_in)
            .map(|(_, o)| o.clone())?;
        probe_outs.push(out);
    }
    for entry in atlas.find_by_probes(&probe_outs) {
        ctx.candidates_checked += 1;
        let pid_nat = Nat::from_u128(entry.pid);
        if ctx.verify_pid_literal(&pid_nat) {
            return Some(InversePrimeResult::success(
                Some(pid_nat.to_decimal_string()),
                "SinglePrime",
                vec![entry.pid.to_string()],
                ctx.pairs.len(),
                ctx.candidates_checked,
            ));
        }
    }
    None
}

pub(crate) fn try_single_prime_on_vars<O: OutputSlice>(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    let k = target_vars.len();
    if k == 0 || k > MAX_PERM_WIDTH {
        return None;
    }
    let mut candidates = primes.iter().filter(|p| p.width == k).peekable();
    candidates.peek()?;
    let mut perms = Vec::new();
    generate_permutations(target_vars, &mut perms);
    for p in candidates {
        for perm in &perms {
            ctx.candidates_checked += 1;
            // Every proposed set includes all observed changes. Defer allocation
            // of remapped code until its local projection matches all examples.
            if !ops_match_subset_pairs(&p.ops, perm, ctx.pairs) {
                continue;
            }
            let mapped = remap_ops(&p.ops, perm);
            if let Some(pid_nat) = encode_ops_exact_order(&mapped, &ctx.limits) {
                if ctx.verify_pid_literal(&pid_nat) {
                    return Some(InversePrimeResult::success(
                        Some(pid_nat.to_decimal_string()),
                        "SinglePrime",
                        vec![p.pid.to_string()],
                        ctx.pairs.len(),
                        ctx.candidates_checked,
                    ));
                }
            }
        }
    }
    None
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn detect_perturbation_groups<O: OutputSlice>(pairs: &[(Vec<u64>, O)], width: usize) -> Vec<usize> {
    let mut parent: Vec<usize> = (0..width).collect();
    for a in 0..pairs.len() {
        for b in (a + 1)..pairs.len() {
            let mut diff_var = None;
            let mut multi = false;
            for v in 0..width {
                if pairs[a].0[v] != pairs[b].0[v] {
                    if diff_var.is_some() {
                        multi = true;
                        break;
                    }
                    diff_var = Some(v);
                }
            }
            if !multi {
                if let Some(i) = diff_var {
                    for j in 0..width {
                        if let (Some(va), Some(vb)) =
                            (pairs[a].1.known_val(j), pairs[b].1.known_val(j))
                        {
                            if va != vb {
                                let (ra, rb) = (uf_find(&mut parent, i), uf_find(&mut parent, j));
                                if ra != rb {
                                    parent[rb] = ra;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for i in 0..width {
        parent[i] = uf_find(&mut parent, i);
    }
    parent
}

struct MatchedComponent {
    mask: u32,
    min_var: u32,
    factor_pid: u128,
    ops: Vec<CompactOp>,
}

fn match_component_subset<O: OutputSlice>(
    primes: &[DecodedPrime],
    subset: &[u32],
    ctx: &mut SearchCtx<'_, O>,
) -> Option<(u128, Vec<CompactOp>)> {
    let k = subset.len();
    if k == 0 || k > MAX_PERM_WIDTH {
        return None;
    }
    let mut perms = Vec::new();
    generate_permutations(subset, &mut perms);
    for p in primes.iter().filter(|p| p.width == k) {
        for perm in &perms {
            ctx.candidates_checked += 1;
            if ops_match_subset_pairs(&p.ops, perm, ctx.pairs) {
                return Some((p.pid, remap_ops(&p.ops, perm)));
            }
        }
    }
    None
}

pub(crate) fn try_tensor_product<O: OutputSlice>(
    primes: &[DecodedPrime],
    active_vars: &[u32],
    required_mask: u32,
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    let n = active_vars.len();
    if !(2..=MAX_ENUM_SUBSET_VARS).contains(&n) {
        return None;
    }
    let max_prime_w = primes.iter().map(|p| p.width).max().unwrap_or(0);
    if max_prime_w == 0 {
        return None;
    }
    let groups = detect_perturbation_groups(ctx.pairs, ctx.width);
    let full_mask: u32 = (1u32 << n) - 1;
    let mut comp_by_first: Vec<Vec<MatchedComponent>> = (0..n).map(|_| Vec::new()).collect();

    for mask in 1u32..full_mask {
        let k = mask.count_ones() as usize;
        if k > max_prime_w || k > MAX_PERM_WIDTH {
            continue;
        }
        let respects = (0..n).all(|i| {
            ((mask >> i) & 1) == 0
                || (0..n).all(|j| {
                    ((mask >> j) & 1) != 0
                        || groups[active_vars[i] as usize] != groups[active_vars[j] as usize]
                })
        });
        if !respects {
            continue;
        }
        let subset: Vec<u32> = (0..n)
            .filter(|&i| ((mask >> i) & 1) != 0)
            .map(|i| active_vars[i])
            .collect();
        if let Some((factor_pid, ops)) = match_component_subset(primes, &subset, ctx) {
            comp_by_first[mask.trailing_zeros() as usize].push(MatchedComponent {
                mask,
                min_var: subset[0],
                factor_pid,
                ops,
            });
        }
    }

    struct TensorDfs<'a, 'b, 'c, O> {
        full_mask: u32,
        required_mask: u32,
        comps: &'a [Vec<MatchedComponent>],
        chosen: Vec<&'a MatchedComponent>,
        ctx: &'b mut SearchCtx<'c, O>,
        best: Option<(usize, Nat, Vec<u128>)>,
    }

    impl<O: OutputSlice> TensorDfs<'_, '_, '_, O> {
        fn run(&mut self, covered: u32, skipped: u32) {
            if (covered & self.required_mask) == self.required_mask && self.chosen.len() >= 2 {
                if self
                    .best
                    .as_ref()
                    .is_none_or(|(bk, _, _)| self.chosen.len() <= *bk)
                {
                    let mut ordered = self.chosen.clone();
                    ordered.sort_by_key(|c| c.min_var);
                    let mut all_ops = Vec::new();
                    let mut factors = Vec::with_capacity(ordered.len());
                    for c in &ordered {
                        all_ops.extend_from_slice(&c.ops);
                        factors.push(c.factor_pid);
                    }
                    if let Some(pid_nat) = encode_ops_exact_order(&all_ops, &self.ctx.limits) {
                        let better = self.best.as_ref().is_none_or(|(bk, bp, _)| {
                            ordered.len() < *bk || (ordered.len() == *bk && pid_nat < *bp)
                        });
                        if better && self.ctx.verify_pid_literal(&pid_nat) {
                            self.best = Some((ordered.len(), pid_nat, factors));
                        }
                    }
                }
                if covered == self.full_mask {
                    return;
                }
            }
            if self
                .best
                .as_ref()
                .is_some_and(|(bk, _, _)| self.chosen.len() >= *bk)
            {
                return;
            }
            let rem = !(covered | skipped) & self.full_mask;
            if rem == 0 {
                return;
            }
            let first = rem.trailing_zeros() as usize;
            for comp in &self.comps[first] {
                if ((covered | skipped) & comp.mask) == 0 {
                    self.chosen.push(comp);
                    self.run(covered | comp.mask, skipped);
                    self.chosen.pop();
                }
            }
            if ((self.required_mask >> first) & 1) == 0 {
                self.run(covered, skipped | (1u32 << first));
            }
        }
    }

    let mut dfs = TensorDfs {
        full_mask,
        required_mask,
        comps: &comp_by_first,
        chosen: Vec::new(),
        ctx,
        best: None,
    };
    dfs.run(0, 0);
    dfs.best.map(|(_, pid_nat, factors)| {
        InversePrimeResult::success(
            Some(pid_nat.to_decimal_string()),
            "TensorProduct",
            factors.into_iter().map(|p| p.to_string()).collect(),
            ctx.pairs.len(),
            ctx.candidates_checked,
        )
    })
}
