//! Wave 58 / Wave 64A: Compositional Inverse Program Synthesis over [`PrimeAtlas`].
//!
//! Given exact I/O pairs `(x_i, y_i)` in `N^W`:
//! 1. **Identity check**: detects exact identity `x_i == y_i`.
//! 2. **Component splitting & passive-variable detection**: separates unchanged/identity
//!    variables and partitions coupled variable subsets into disjoint components.
//! 3. **Direct Prime Lookup**: O(1) canonical probe fingerprint lookup + permutation-aware
//!    single-prime matching against `PrimeAtlas`.
//! 4. **Tensor Product Recombination (`P1 (x) P2 ...`)**: partitions active variables into
//!    disjoint prime-explained components and recombines them into a single minimal valid TIPL PID.
//! 5. **Meet-in-the-Middle Compositional Search (`P2 o P1` and `P3 o P2 o P1`)**: uses exact
//!    backward pre-images `inv_prog_concrete` with `O(1)` Garden-of-Eden pruning in
//!    `prime_inverse_mitm` to synthesize depth-2 and depth-3 compositions.
//! 6. **Mandatory 100% Literal Verification**: NEVER returns a PID without literally decoding and
//!    executing it through `blind-core` (`Pool::analyze` + `Pool::evaluate`) on ALL I/O pairs.

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_core::Pool;
use blind_ir::{ops_commute, prime_normalize_l0, CompactOp};
use smallvec::SmallVec;

use crate::prime_atlas::{parse_limits_kind, prime_atlas_probes, FlatDecoder, PrimeAtlas};
use crate::prime_inverse_d3::try_composition_3_mitm;
use crate::prime_inverse_mitm::try_composition_2_mitm;

const MAX_ENUM_SUBSET_VARS: usize = 8;
pub(crate) const MAX_PERM_WIDTH: usize = 5;
const MAX_MAZURKIEWICZ_BRANCHES: usize = 64;
pub(crate) const MAX_EMBEDDINGS_PER_WIDTH: usize = 2048;

/// Input/output observation pair where `None` output coordinates act as wildcards (unobserved).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartialIoPair {
    pub input: Vec<u64>,
    pub output: Vec<Option<u64>>,
}

/// Result returned by [`inverse_search_primes`] and [`inverse_search_primes_partial`].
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

    pub(crate) fn success(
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

pub(crate) struct DecodedPrime {
    pub(crate) pid: u128,
    pub(crate) width: usize,
    pub(crate) ops: Vec<CompactOp>,
}

pub(crate) trait OutputSlice: PartialEq {
    fn len(&self) -> usize;
    fn is_exact() -> bool;
    fn known_val(&self, idx: usize) -> Option<u64>;

    #[inline]
    fn matches_val(&self, idx: usize, val: u64) -> bool {
        self.known_val(idx).is_none_or(|b| b == val)
    }
    #[inline]
    fn differs_from(&self, idx: usize, inp: u64) -> bool {
        self.known_val(idx).is_some_and(|b| b != inp)
    }
    #[inline]
    fn all_match(&self, got: &[u64]) -> bool {
        got.iter().enumerate().all(|(i, &g)| self.matches_val(i, g))
    }
    #[inline]
    fn all_known(&self) -> bool {
        Self::is_exact() || (0..self.len()).all(|i| self.known_val(i).is_some())
    }
    #[inline]
    fn any_nonzero(&self) -> bool {
        (0..self.len()).any(|i| self.known_val(i).is_some_and(|x| x != 0))
    }
    #[inline]
    fn nonzero_mask(&self) -> u64 {
        (0..self.len().min(64)).fold(0u64, |m, i| {
            m | (u64::from(self.known_val(i).is_some_and(|x| x > 0)) << i)
        })
    }
}

impl OutputSlice for Vec<u64> {
    #[inline]
    fn len(&self) -> usize {
        Vec::len(self)
    }
    #[inline]
    fn is_exact() -> bool {
        true
    }
    #[inline]
    fn known_val(&self, idx: usize) -> Option<u64> {
        Some(self[idx])
    }
}

impl OutputSlice for Vec<Option<u64>> {
    #[inline]
    fn len(&self) -> usize {
        Vec::len(self)
    }
    #[inline]
    fn is_exact() -> bool {
        false
    }
    #[inline]
    fn known_val(&self, idx: usize) -> Option<u64> {
        self[idx]
    }
}

pub(crate) struct SearchCtx<'a, O = Vec<u64>> {
    pool: Pool,
    pub(crate) limits: Limits,
    pub(crate) pairs: &'a [(Vec<u64>, O)],
    pub(crate) width: usize,
    pub(crate) candidates_checked: usize,
}

impl<'a, O: OutputSlice> SearchCtx<'a, O> {
    fn new(limits: Limits, pairs: &'a [(Vec<u64>, O)], width: usize) -> Self {
        Self {
            pool: Pool::default(),
            limits,
            pairs,
            width,
            candidates_checked: 0,
        }
    }

    /// Mandatory 100% literal execution verification through `blind-core` on ALL I/O pairs
    /// across every specified output coordinate.
    pub(crate) fn verify_pid_literal(&mut self, pid: &Nat) -> bool {
        let Ok(ir) = self.pool.analyze(pid, &self.limits, None) else {
            return false;
        };
        let w = ir.width;
        if w == 0 {
            return false;
        }
        let one = Nat::ONE;
        for (inp, exp) in self.pairs {
            if w > inp.len()
                || inp.len() != exp.len()
                || inp[w..]
                    .iter()
                    .enumerate()
                    .any(|(off, &x)| !exp.matches_val(w + off, x))
            {
                return false;
            }
            let init_nat: Vec<Nat> = inp[..w].iter().copied().map(Nat::from_u64).collect();
            let Ok(res) = self.pool.evaluate(&ir, &init_nat, &one, None) else {
                return false;
            };
            if res.values.len() != w
                || res.values.iter().enumerate().any(|(i, got)| {
                    exp.known_val(i)
                        .is_some_and(|want| got.to_u64() != Some(want))
                })
            {
                return false;
            }
        }
        true
    }
}

fn decode_atlas_primes(atlas: &PrimeAtlas, limits: &Limits) -> Vec<DecodedPrime> {
    let mut decoder = FlatDecoder::new();
    let is_l0 = atlas.limits_kind() == "l0";
    atlas
        .entries()
        .iter()
        .filter_map(|e| {
            let (ops, width) = decoder.decode(e.pid, is_l0, limits)?;
            // Wider programs are only eligible for exact probe lookup.
            (width <= MAX_PERM_WIDTH).then(|| DecodedPrime {
                pid: e.pid,
                width,
                ops: ops.to_vec(),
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
pub(crate) fn remap_ops(ops: &[CompactOp], map: &[u32]) -> Vec<CompactOp> {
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

/// Check the final step in local coordinates. Only observed results must fit u64.
#[inline]
pub(crate) fn matches_subset<O: OutputSlice>(
    ops: &[CompactOp],
    subset: &[u32],
    inp: &[u64],
    exp: &O,
) -> bool {
    let mut buf = [0; MAX_PERM_WIDTH];
    let got = &mut buf[..subset.len()];
    for (x, &v) in got.iter_mut().zip(subset) {
        *x = inp[v as usize];
    }
    if try_step_ops_u64(ops, got) {
        return subset
            .iter()
            .zip(got.iter())
            .all(|(&v, &x)| exp.matches_val(v as usize, x));
    }
    // The failed pass may have changed the buffer. Restart from the original input.
    let mut wide: SmallVec<[Nat; MAX_PERM_WIDTH]> = subset
        .iter()
        .map(|&v| Nat::from_u64(inp[v as usize]))
        .collect();
    step_ops_nat(ops, &mut wide);
    subset.iter().zip(wide.iter()).all(|(&v, x)| {
        exp.known_val(v as usize)
            .is_none_or(|want| x.to_u64() == Some(want))
    })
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

pub(crate) fn generate_permutations(items: &[u32], out: &mut Vec<Vec<u32>>) {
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

fn try_single_prime_on_vars<O: OutputSlice>(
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

fn try_tensor_product<O: OutputSlice>(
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

fn run_search_stages<O: OutputSlice>(
    primes: &[DecodedPrime],
    changed_vars: &[u32],
    active_or_hidden: &[u32],
    max_compose_depth: usize,
    ctx: &mut SearchCtx<'_, O>,
) -> InversePrimeResult {
    let all_vars: Vec<u32> = (0..ctx.width).map(|v| v as u32).collect();
    let mut var_sets: SmallVec<[&[u32]; 3]> = SmallVec::new();
    var_sets.push(changed_vars);
    if active_or_hidden.len() > changed_vars.len() {
        var_sets.push(active_or_hidden);
    }
    if all_vars.len() > active_or_hidden.len() {
        var_sets.push(&all_vars);
    }

    for &vars in &var_sets {
        if let Some(res) = try_single_prime_on_vars(primes, vars, ctx) {
            return res;
        }
    }
    if changed_vars.len() >= 2 && changed_vars.len() <= MAX_ENUM_SUBSET_VARS {
        let full_mask = (1u32 << changed_vars.len()) - 1;
        if let Some(res) = try_tensor_product(primes, changed_vars, full_mask, ctx) {
            return res;
        }
    }
    if active_or_hidden.len() > changed_vars.len()
        && active_or_hidden.len() >= 2
        && active_or_hidden.len() <= MAX_ENUM_SUBSET_VARS
    {
        let mut req_mask = 0u32;
        for (i, &v) in active_or_hidden.iter().enumerate() {
            if changed_vars.contains(&v) {
                req_mask |= 1u32 << i;
            }
        }
        if let Some(res) = try_tensor_product(primes, active_or_hidden, req_mask, ctx) {
            return res;
        }
    }
    if max_compose_depth >= 2 {
        for &vars in &var_sets {
            if let Some(res) = try_composition_2_mitm(primes, vars, ctx) {
                return res;
            }
        }
    }
    if max_compose_depth >= 3 {
        for &vars in &var_sets {
            if let Some(res) = try_composition_3_mitm(primes, vars, ctx) {
                return res;
            }
        }
    }
    // A wildcard can be either a scratch register or an untouched suffix.
    // Keep existing witnesses first. A canonical width-k PID acts on 0..k,
    // so only missing prefixes covering every observed change need testing.
    if !O::is_exact() {
        let min_width = changed_vars.last().map_or(1, |&v| v as usize + 1);
        for k in min_width..=MAX_PERM_WIDTH.min(ctx.width - 1) {
            let prefix = &all_vars[..k];
            if !var_sets.contains(&prefix) {
                if let Some(res) = try_single_prime_on_vars(primes, prefix, ctx) {
                    return res;
                }
            }
        }
    }
    InversePrimeResult::not_found(ctx.candidates_checked)
}

fn validated_width<O: OutputSlice>(pairs: &[(Vec<u64>, O)]) -> Option<usize> {
    let width = pairs.first()?.0.len();
    if width == 0
        || pairs
            .iter()
            .any(|(inp, out)| inp.len() != width || out.len() != width)
    {
        return None;
    }
    Some(width)
}

fn inverse_search_primes_with_cache(
    atlas: &PrimeAtlas,
    pairs: &[(Vec<u64>, Vec<u64>)],
    max_compose_depth: usize,
    decoded_cache: &mut Option<Vec<DecodedPrime>>,
) -> InversePrimeResult {
    let Some(width) = validated_width(pairs) else {
        return InversePrimeResult::not_found(0);
    };
    if pairs.iter().all(|(inp, out)| inp == out) {
        return InversePrimeResult::success(None, "Identity", Vec::new(), pairs.len(), 0);
    }

    let (_, limits) = parse_limits_kind(atlas.limits_kind());
    let mut ctx = SearchCtx::new(limits, pairs, width);

    if let Some(res) = try_fast_probe_lookup(atlas, &mut ctx) {
        return res;
    }
    let primes = decoded_cache.get_or_insert_with(|| decode_atlas_primes(atlas, &limits));
    if primes.is_empty() {
        return InversePrimeResult::not_found(ctx.candidates_checked);
    }

    let active_vars: Vec<u32> = (0..width)
        .filter(|&v| pairs.iter().any(|(inp, out)| inp[v] != out[v]))
        .map(|v| v as u32)
        .collect();
    run_search_stages(
        primes,
        &active_vars,
        &active_vars,
        max_compose_depth,
        &mut ctx,
    )
}

/// Compositional Inverse Program Synthesis over [`PrimeAtlas`].
///
/// Recovers a minimal valid TIPL PID matching ALL `(input, output)` pairs via:
/// - Identity detection,
/// - Direct Prime lookup (canonical probes + permutation-aware search),
/// - Disjoint component splitting & tensor product recombination (`P1 (x) P2`),
/// - Meet-in-the-Middle 2-step sequential composition (`P2 o P1`) when `max_compose_depth >= 2`,
/// - Meet-in-the-Middle 3-step sequential composition (`P3 o P2 o P1`) when `max_compose_depth >= 3`.
///
/// Every returned PID is 100% literally verified through `blind-core` on ALL provided pairs.
#[must_use]
pub fn inverse_search_primes(
    atlas: &PrimeAtlas,
    pairs: &[(Vec<u64>, Vec<u64>)],
    max_compose_depth: usize,
) -> InversePrimeResult {
    let mut decoded_cache = None;
    inverse_search_primes_with_cache(atlas, pairs, max_compose_depth, &mut decoded_cache)
}

/// Run an ordered batch of independent compositional inverse queries against one shared [`PrimeAtlas`],
/// reusing lazily decoded prime operations across queries without sharing verification state.
#[must_use]
pub fn inverse_search_primes_batch(
    atlas: &PrimeAtlas,
    queries: &[Vec<(Vec<u64>, Vec<u64>)>],
    max_compose_depth: usize,
) -> Vec<InversePrimeResult> {
    let mut decoded_cache = None;
    queries
        .iter()
        .map(|pairs| {
            inverse_search_primes_with_cache(atlas, pairs, max_compose_depth, &mut decoded_cache)
        })
        .collect()
}

fn inverse_search_primes_partial_with_cache(
    atlas: &PrimeAtlas,
    pairs: &[(Vec<u64>, Vec<Option<u64>>)],
    max_compose_depth: usize,
    decoded_cache: &mut Option<Vec<DecodedPrime>>,
) -> InversePrimeResult {
    let Some(width) = validated_width(pairs) else {
        return InversePrimeResult::not_found(0);
    };
    // Fast path: when every output coordinate is `Some(v)`, delegate directly to exact search.
    if pairs.iter().all(|(_, out)| out.iter().all(Option::is_some)) {
        let exact_pairs: Vec<(Vec<u64>, Vec<u64>)> = pairs
            .iter()
            .map(|(inp, out)| (inp.clone(), out.iter().map(|v| v.unwrap()).collect()))
            .collect();
        return inverse_search_primes_with_cache(
            atlas,
            &exact_pairs,
            max_compose_depth,
            decoded_cache,
        );
    }
    if pairs.iter().all(|(inp, out)| out.all_match(inp)) {
        return InversePrimeResult::success(None, "Identity", Vec::new(), pairs.len(), 0);
    }

    let (_, limits) = parse_limits_kind(atlas.limits_kind());
    let mut ctx = SearchCtx::new(limits, pairs, width);
    let primes = decoded_cache.get_or_insert_with(|| decode_atlas_primes(atlas, &limits));
    if primes.is_empty() {
        return InversePrimeResult::not_found(ctx.candidates_checked);
    }

    let changed_vars: Vec<u32> = (0..width)
        .filter(|&v| pairs.iter().any(|(inp, out)| out.differs_from(v, inp[v])))
        .map(|v| v as u32)
        .collect();
    let active_or_hidden: Vec<u32> = (0..width)
        .filter(|&v| pairs.iter().any(|(inp, out)| out[v] != Some(inp[v])))
        .map(|v| v as u32)
        .collect();
    run_search_stages(
        primes,
        &changed_vars,
        &active_or_hidden,
        max_compose_depth,
        &mut ctx,
    )
}

/// Partial-observation / wildcard compositional inverse synthesis over [`PrimeAtlas`].
///
/// Output coordinates set to `None` act as wildcards (e.g. hidden scratch registers). When every
/// output coordinate is `Some(v)`, delegates directly to the exact full-vector fast path.
/// Every returned PID is literally verified through `blind-core` across ALL pairs on every
/// specified `Some(v)` output coordinate.
#[must_use]
pub fn inverse_search_primes_partial(
    atlas: &PrimeAtlas,
    pairs: &[(Vec<u64>, Vec<Option<u64>>)],
    max_compose_depth: usize,
) -> InversePrimeResult {
    let mut decoded_cache = None;
    inverse_search_primes_partial_with_cache(atlas, pairs, max_compose_depth, &mut decoded_cache)
}

/// Run an ordered batch of independent partial-observation inverse queries against one shared
/// [`PrimeAtlas`], reusing lazily decoded prime operations across queries.
#[must_use]
#[allow(clippy::type_complexity)]
pub fn inverse_search_primes_partial_batch(
    atlas: &PrimeAtlas,
    queries: &[Vec<(Vec<u64>, Vec<Option<u64>>)>],
    max_compose_depth: usize,
) -> Vec<InversePrimeResult> {
    let mut decoded_cache = None;
    queries
        .iter()
        .map(|pairs| {
            inverse_search_primes_partial_with_cache(
                atlas,
                pairs,
                max_compose_depth,
                &mut decoded_cache,
            )
        })
        .collect()
}
