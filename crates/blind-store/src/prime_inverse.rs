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
use blind_codec::Limits;
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_core::Pool;
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::prime_atlas::{parse_limits_kind, FlatDecoder, PrimeAtlas};
use crate::prime_inverse_d3::try_composition_3_mitm;
use crate::prime_inverse_mitm::try_composition_2_mitm;
pub(crate) use crate::prime_inverse_tensor::encode_ops_exact_order;
use crate::prime_inverse_tensor::{
    try_fast_probe_lookup, try_single_prime_on_vars, try_tensor_product,
};

pub(crate) const MAX_ENUM_SUBSET_VARS: usize = 8;
pub(crate) const MAX_PERM_WIDTH: usize = 5;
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

pub(crate) fn decode_atlas_primes(atlas: &PrimeAtlas, limits: &Limits) -> Vec<DecodedPrime> {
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
