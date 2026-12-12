//! Wave 58: Compositional Inverse Program Synthesis over [`PrimeAtlas`].
//!
//! Given exact I/O pairs `(x_i, y_i)` in `N^W`:
//! 1. **Identity check**: detects exact identity `x_i == y_i`.
//! 2. **Component splitting & passive-variable detection**: separates unchanged/identity
//!    variables and partitions coupled variable subsets into disjoint components.
//! 3. **Direct Prime Lookup**: O(1) canonical probe fingerprint lookup + permutation-aware
//!    single-prime matching against `PrimeAtlas`.
//! 4. **Tensor Product Recombination (`P1 (x) P2 ...`)**: partitions active variables into
//!    disjoint prime-explained components and recombines them into a single minimal valid TIPL PID.
//! 5. **2-Step Compositional Search (`P2 o P1`)**: searches compatible prime pairs from the atlas
//!    via intermediate-state deduplication, static zero/untouched filtering, and exact integer
//!    beam ranking (strictly zero-float), composing `P1` then `P2` into a minimal valid TIPL PID.
//! 6. **Mandatory 100% Literal Verification**: NEVER returns a PID without literally decoding and
//!    executing it through `blind-core` (`Pool::analyze` + `Pool::evaluate`) on ALL I/O pairs.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::Pool;
use blind_ir::{lower_tree, ops_commute, prime_normalize_l0, CompactOp};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::prime_atlas::{parse_limits_kind, prime_atlas_probes, step_ops_exact_u64, PrimeAtlas};

const MAX_ENUM_SUBSET_VARS: usize = 8;
const MAX_PERM_WIDTH: usize = 5;
const MAX_MAZURKIEWICZ_BRANCHES: usize = 64;
const MAX_BEAM_P1: usize = 512;
const MAX_EMBEDDINGS_PER_WIDTH: usize = 2048;

/// Result returned by [`inverse_search_primes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InversePrimeResult {
    pub found: bool,
    pub pid: Option<String>,
    pub kind: String,
    pub factor_pids: Vec<String>,
    pub verified_pairs: usize,
    pub candidates_checked: usize,
}

impl InversePrimeResult {
    fn not_found(candidates_checked: usize) -> Self {
        Self {
            found: false,
            pid: None,
            kind: "None".to_string(),
            factor_pids: Vec::new(),
            verified_pairs: 0,
            candidates_checked,
        }
    }

    fn success(
        pid: Option<String>,
        kind: &str,
        factor_pids: Vec<String>,
        verified_pairs: usize,
        candidates_checked: usize,
    ) -> Self {
        Self {
            found: true,
            pid,
            kind: kind.to_string(),
            factor_pids,
            verified_pairs,
            candidates_checked,
        }
    }
}

struct DecodedPrime {
    pid: u128,
    width: usize,
    ops: Vec<CompactOp>,
}

struct EmbeddedPrime {
    pid: u128,
    ops: Vec<CompactOp>,
    touched_mask: u64,
    always_zero_mask: u64,
    is_natural_order: bool,
}

struct SearchCtx<'a> {
    pool: Pool,
    limits: Limits,
    pairs: &'a [(Vec<u64>, Vec<u64>)],
    width: usize,
    candidates_checked: usize,
}

impl<'a> SearchCtx<'a> {
    fn new(limits: Limits, pairs: &'a [(Vec<u64>, Vec<u64>)], width: usize) -> Self {
        Self {
            pool: Pool::default(),
            limits,
            pairs,
            width,
            candidates_checked: 0,
        }
    }

    /// Mandatory 100% literal execution verification through `blind-core` on ALL I/O pairs.
    fn verify_pid_literal(&mut self, pid: &Nat) -> bool {
        let Ok(ir) = self.pool.analyze(pid, &self.limits, None) else {
            return false;
        };
        let w = ir.width;
        if w == 0 {
            return false;
        }
        let one = Nat::ONE;
        for (inp, exp) in self.pairs {
            if w > inp.len() || inp.len() != exp.len() || inp[w..] != exp[w..] {
                return false;
            }
            let init_nat: Vec<Nat> = inp[..w].iter().copied().map(Nat::from_u64).collect();
            let Ok(res) = self.pool.evaluate(&ir, &init_nat, &one, None) else {
                return false;
            };
            if res.values.len() != w
                || res
                    .values
                    .iter()
                    .zip(exp[..w].iter())
                    .any(|(got, &want)| got.to_u64() != Some(want))
            {
                return false;
            }
        }
        true
    }
}

fn decode_atlas_primes(atlas: &PrimeAtlas, limits: &Limits) -> Vec<DecodedPrime> {
    atlas
        .entries()
        .iter()
        .filter_map(|e| {
            let nodes = decode(&Nat::from_u128(e.pid), limits, None).ok()?;
            let ir = lower_tree(&nodes).ok()?;
            let ops = ir.flat_ops()?.to_vec();
            Some(DecodedPrime {
                pid: e.pid,
                width: ir.width,
                ops,
            })
        })
        .collect()
}

#[inline]
fn remap_role(xs: &[u32], map: &[u32]) -> [u32; 2] {
    let mut out = [0u32; 2];
    for (i, &v) in xs.iter().take(2).enumerate() {
        out[i] = map[v as usize];
    }
    if xs.len() >= 2 && out[0] > out[1] {
        out.swap(0, 1);
    }
    out
}

#[inline]
fn remap_ops(ops: &[CompactOp], map: &[u32]) -> Vec<CompactOp> {
    ops.iter()
        .map(|op| CompactOp {
            sources: remap_role(op.src_slice(), map),
            guards: remap_role(op.guard_slice(), map),
            targets: remap_role(op.target_slice(), map),
            nsrc: op.nsrc,
            nguard: op.nguard,
            ntarget: op.ntarget,
        })
        .collect()
}

fn compact_to_node(op: &CompactOp) -> Node {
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
fn encode_ops_exact_order(ops: &[CompactOp], limits: &Limits) -> Option<Nat> {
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

fn ops_match_all_pairs(ops: &[CompactOp], pairs: &[(Vec<u64>, Vec<u64>)]) -> bool {
    pairs
        .iter()
        .all(|(inp, exp)| step_ops_exact_u64(ops, inp).as_deref() == Some(exp.as_slice()))
}

fn ops_match_subset_pairs(
    ops: &[CompactOp],
    subset: &[u32],
    pairs: &[(Vec<u64>, Vec<u64>)],
) -> bool {
    let mut sub_in = vec![0u64; subset.len()];
    for (inp, exp) in pairs {
        for (i, &v) in subset.iter().enumerate() {
            sub_in[i] = inp[v as usize];
        }
        let Some(got) = step_ops_exact_u64(ops, &sub_in) else {
            return false;
        };
        if subset
            .iter()
            .enumerate()
            .any(|(i, &v)| got[i] != exp[v as usize])
        {
            return false;
        }
    }
    true
}

fn generate_permutations(items: &[u32], out: &mut Vec<Vec<u32>>) {
    let mut cur = items.to_vec();
    fn rec(k: usize, cur: &mut [u32], out: &mut Vec<Vec<u32>>) {
        if k == cur.len() {
            out.push(cur.to_vec());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            rec(k + 1, cur, out);
            cur.swap(k, i);
        }
    }
    rec(0, &mut cur, out);
}

fn generate_injective_embeddings(vars: &[u32], k: usize, limit: usize) -> Vec<(Vec<u32>, bool)> {
    let mut out = Vec::new();
    if k == 0 || k > vars.len() {
        return out;
    }
    let mut comb = Vec::with_capacity(k);
    fn combs(
        vars: &[u32],
        start: usize,
        k: usize,
        comb: &mut Vec<u32>,
        out: &mut Vec<(Vec<u32>, bool)>,
        limit: usize,
    ) {
        if out.len() >= limit {
            return;
        }
        if comb.len() == k {
            out.push((comb.clone(), true));
            return;
        }
        for i in start..vars.len() {
            if vars.len() - i < k - comb.len() {
                break;
            }
            comb.push(vars[i]);
            combs(vars, i + 1, k, comb, out, limit);
            comb.pop();
        }
    }
    combs(vars, 0, k, &mut comb, &mut out, limit);

    if (2..=MAX_PERM_WIDTH).contains(&k) && out.len() < limit {
        let bases: Vec<Vec<u32>> = out.iter().map(|(c, _)| c.clone()).collect();
        for c in bases {
            let mut perms = Vec::new();
            generate_permutations(&c, &mut perms);
            for p in perms.into_iter().skip(1) {
                if out.len() >= limit {
                    return out;
                }
                out.push((p, false));
            }
        }
    }
    out
}

fn try_fast_probe_lookup(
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

fn try_single_prime_on_vars(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    let k = target_vars.len();
    if k == 0 || k > MAX_PERM_WIDTH {
        return None;
    }
    let mut perms = Vec::new();
    generate_permutations(target_vars, &mut perms);
    for p in primes.iter().filter(|p| p.width == k) {
        for perm in &perms {
            ctx.candidates_checked += 1;
            let mapped = remap_ops(&p.ops, perm);
            if !ops_match_all_pairs(&mapped, ctx.pairs) {
                continue;
            }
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

fn detect_perturbation_groups(pairs: &[(Vec<u64>, Vec<u64>)], width: usize) -> Vec<usize> {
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
                        if pairs[a].1[j] != pairs[b].1[j] {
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

fn match_component_subset(
    primes: &[DecodedPrime],
    subset: &[u32],
    ctx: &mut SearchCtx<'_>,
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

fn try_tensor_product(
    primes: &[DecodedPrime],
    active_vars: &[u32],
    ctx: &mut SearchCtx<'_>,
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

    let mut chosen: Vec<&MatchedComponent> = Vec::new();
    let mut best: Option<(usize, Nat, Vec<u128>)> = None;

    fn dfs<'a>(
        covered: u32,
        full_mask: u32,
        comps: &'a [Vec<MatchedComponent>],
        chosen: &mut Vec<&'a MatchedComponent>,
        ctx: &mut SearchCtx<'_>,
        best: &mut Option<(usize, Nat, Vec<u128>)>,
    ) {
        if covered == full_mask {
            if chosen.len() < 2 || best.as_ref().is_some_and(|(bk, _, _)| chosen.len() > *bk) {
                return;
            }
            let mut ordered = chosen.clone();
            ordered.sort_by_key(|c| c.min_var);
            let mut all_ops = Vec::new();
            let mut factors = Vec::with_capacity(ordered.len());
            for c in &ordered {
                all_ops.extend_from_slice(&c.ops);
                factors.push(c.factor_pid);
            }
            if let Some(pid_nat) = encode_ops_exact_order(&all_ops, &ctx.limits) {
                let better = best.as_ref().is_none_or(|(bk, bp, _)| {
                    ordered.len() < *bk || (ordered.len() == *bk && pid_nat < *bp)
                });
                if better && ctx.verify_pid_literal(&pid_nat) {
                    *best = Some((ordered.len(), pid_nat, factors));
                }
            }
            return;
        }
        if best.as_ref().is_some_and(|(bk, _, _)| chosen.len() >= *bk) {
            return;
        }
        let first = (!covered & full_mask).trailing_zeros() as usize;
        for comp in &comps[first] {
            if (covered & comp.mask) == 0 {
                chosen.push(comp);
                dfs(covered | comp.mask, full_mask, comps, chosen, ctx, best);
                chosen.pop();
            }
        }
    }

    dfs(0, full_mask, &comp_by_first, &mut chosen, ctx, &mut best);
    best.map(|(_, pid_nat, factors)| {
        InversePrimeResult::success(
            Some(pid_nat.to_decimal_string()),
            "TensorProduct",
            factors.into_iter().map(|p| p.to_string()).collect(),
            ctx.pairs.len(),
            ctx.candidates_checked,
        )
    })
}

fn compute_always_zero_mask(ops: &[CompactOp]) -> u64 {
    let mut z = 0u64;
    for op in ops {
        if op.nsrc == 1 && op.nguard == 0 {
            let s = op.sources[0];
            if s < 64 && !op.target_slice().contains(&s) {
                z |= 1u64 << s;
            }
        }
        for &t in op.target_slice() {
            if t < 64 {
                z &= !(1u64 << t);
            }
        }
    }
    z
}

fn compute_touched_mask(ops: &[CompactOp]) -> u64 {
    let mut m = 0u64;
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            if v < 64 {
                m |= 1u64 << v;
            }
        }
    }
    m
}

fn build_embedded_primes(primes: &[DecodedPrime], target_vars: &[u32]) -> Vec<EmbeddedPrime> {
    let max_w = target_vars.len().min(MAX_PERM_WIDTH);
    let mut emb_by_w: Vec<Vec<(Vec<u32>, bool)>> = vec![Vec::new(); max_w + 1];
    for (k, slot) in emb_by_w.iter_mut().enumerate().skip(1) {
        *slot = generate_injective_embeddings(target_vars, k, MAX_EMBEDDINGS_PER_WIDTH);
    }
    let mut out = Vec::new();
    for p in primes {
        if p.width == 0 || p.width > max_w {
            continue;
        }
        for (emb, is_nat) in &emb_by_w[p.width] {
            let ops = remap_ops(&p.ops, emb);
            out.push(EmbeddedPrime {
                pid: p.pid,
                touched_mask: compute_touched_mask(&ops),
                always_zero_mask: compute_always_zero_mask(&ops),
                ops,
                is_natural_order: *is_nat,
            });
        }
    }
    out
}

fn score_intermediate_exact(mids: &[Vec<u64>], pairs: &[(Vec<u64>, Vec<u64>)]) -> (usize, u128) {
    let (mut matched, mut l1) = (0usize, 0u128);
    for (mid, (_, exp)) in mids.iter().zip(pairs.iter()) {
        for (&m, &y) in mid.iter().zip(exp.iter()) {
            if m == y {
                matched += 1;
            } else {
                l1 = l1.saturating_add(u128::from(m.abs_diff(y)));
            }
        }
    }
    (matched, l1)
}

fn try_composition_2(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    if target_vars.is_empty() || ctx.width > 64 {
        return None;
    }
    let embedded = build_embedded_primes(primes, target_vars);
    let mut out_nz_mask = 0u64;
    for (_, exp) in ctx.pairs {
        for (v, &val) in exp.iter().enumerate() {
            if val > 0 {
                out_nz_mask |= 1u64 << v;
            }
        }
    }
    let p2_cands: Vec<&EmbeddedPrime> = embedded
        .iter()
        .filter(|ep| (ep.always_zero_mask & out_nz_mask) == 0)
        .collect();
    if p2_cands.is_empty() {
        return None;
    }

    let mut unique_p1: FxHashMap<Vec<Vec<u64>>, usize> = FxHashMap::default();
    let mut p1_pool: Vec<(usize, Vec<Vec<u64>>, usize, u128)> = Vec::new();
    for (idx, ep1) in embedded.iter().enumerate() {
        let mut mids = Vec::with_capacity(ctx.pairs.len());
        let (mut all_noop, mut impossible) = (true, false);
        for (inp, exp) in ctx.pairs {
            let Some(m) = step_ops_exact_u64(&ep1.ops, inp) else {
                impossible = true;
                break;
            };
            if m != *inp {
                all_noop = false;
            }
            if m.iter().all(|&v| v == 0) && exp.iter().any(|&v| v != 0) {
                impossible = true;
                break;
            }
            mids.push(m);
        }
        if impossible || all_noop {
            continue;
        }
        if let Some(&slot) = unique_p1.get(&mids) {
            if ep1.pid < embedded[p1_pool[slot].0].pid {
                p1_pool[slot].0 = idx;
            }
        } else {
            let (matched, l1) = score_intermediate_exact(&mids, ctx.pairs);
            unique_p1.insert(mids.clone(), p1_pool.len());
            p1_pool.push((idx, mids, matched, l1));
        }
    }

    p1_pool.sort_by(|a, b| {
        b.2.cmp(&a.2)
            .then_with(|| a.3.cmp(&b.3))
            .then_with(|| {
                embedded[b.0]
                    .is_natural_order
                    .cmp(&embedded[a.0].is_natural_order)
            })
            .then_with(|| embedded[a.0].pid.cmp(&embedded[b.0].pid))
    });
    p1_pool.truncate(MAX_BEAM_P1);

    let full_mask = if ctx.width == 64 {
        u64::MAX
    } else {
        (1u64 << ctx.width) - 1
    };

    for (p1_idx, mids, _, _) in &p1_pool {
        let ep1 = &embedded[*p1_idx];
        let diff0: u64 = mids[0].iter().zip(ctx.pairs[0].1.iter()).enumerate().fold(
            0u64,
            |acc, (v, (&m, &y))| {
                if m != y {
                    acc | (1u64 << v)
                } else {
                    acc
                }
            },
        );
        for ep2 in &p2_cands {
            if (diff0 & !ep2.touched_mask & full_mask) != 0 {
                continue;
            }
            ctx.candidates_checked += 1;
            if step_ops_exact_u64(&ep2.ops, &mids[0]).as_deref() != Some(ctx.pairs[0].1.as_slice())
            {
                continue;
            }
            let rest_ok = mids
                .iter()
                .zip(ctx.pairs.iter())
                .skip(1)
                .all(|(m, (_, y))| {
                    step_ops_exact_u64(&ep2.ops, m).as_deref() == Some(y.as_slice())
                });
            if !rest_ok {
                continue;
            }
            let mut composed = Vec::with_capacity(ep1.ops.len() + ep2.ops.len());
            composed.extend_from_slice(&ep1.ops);
            composed.extend_from_slice(&ep2.ops);
            if let Some(pid_nat) = encode_ops_exact_order(&composed, &ctx.limits) {
                if ctx.verify_pid_literal(&pid_nat) {
                    return Some(InversePrimeResult::success(
                        Some(pid_nat.to_decimal_string()),
                        "Composition2",
                        vec![ep1.pid.to_string(), ep2.pid.to_string()],
                        ctx.pairs.len(),
                        ctx.candidates_checked,
                    ));
                }
            }
        }
    }
    None
}

/// Compositional Inverse Program Synthesis over [`PrimeAtlas`].
///
/// Recovers a minimal valid TIPL PID matching ALL `(input, output)` pairs via:
/// - Identity detection,
/// - Direct Prime lookup (canonical probes + permutation-aware search),
/// - Disjoint component splitting & tensor product recombination (`P1 (x) P2`),
/// - 2-step sequential composition (`P2 o P1`) when `max_compose_depth >= 2`.
///
/// Every returned PID is 100% literally verified through `blind-core` on ALL provided pairs.
#[must_use]
pub fn inverse_search_primes(
    atlas: &PrimeAtlas,
    pairs: &[(Vec<u64>, Vec<u64>)],
    max_compose_depth: usize,
) -> InversePrimeResult {
    if pairs.is_empty() {
        return InversePrimeResult::not_found(0);
    }
    let width = pairs[0].0.len();
    if width == 0
        || pairs
            .iter()
            .any(|(inp, out)| inp.len() != width || out.len() != width)
    {
        return InversePrimeResult::not_found(0);
    }
    if pairs.iter().all(|(inp, out)| inp == out) {
        return InversePrimeResult::success(None, "Identity", Vec::new(), pairs.len(), 0);
    }

    let (_, limits) = parse_limits_kind(atlas.limits_kind());
    let mut ctx = SearchCtx::new(limits, pairs, width);

    if let Some(res) = try_fast_probe_lookup(atlas, &mut ctx) {
        return res;
    }
    let primes = decode_atlas_primes(atlas, &limits);
    if primes.is_empty() {
        return InversePrimeResult::not_found(ctx.candidates_checked);
    }

    let active_vars: Vec<u32> = (0..width)
        .filter(|&v| pairs.iter().any(|(inp, out)| inp[v] != out[v]))
        .map(|v| v as u32)
        .collect();
    let all_vars: Vec<u32> = (0..width).map(|v| v as u32).collect();

    if let Some(res) = try_single_prime_on_vars(&primes, &active_vars, &mut ctx) {
        return res;
    }
    if active_vars.len() < width {
        if let Some(res) = try_single_prime_on_vars(&primes, &all_vars, &mut ctx) {
            return res;
        }
    }
    if let Some(res) = try_tensor_product(&primes, &active_vars, &mut ctx) {
        return res;
    }
    if max_compose_depth >= 2 {
        if let Some(res) = try_composition_2(&primes, &active_vars, &mut ctx) {
            return res;
        }
        if active_vars.len() < width {
            if let Some(res) = try_composition_2(&primes, &all_vars, &mut ctx) {
                return res;
            }
        }
    }

    InversePrimeResult::not_found(ctx.candidates_checked)
}
