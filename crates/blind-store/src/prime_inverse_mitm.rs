//! Wave 64A / Wave 66: Shared Meet-in-the-Middle (MITM) Index & Depth-2 Synthesis (`P2 o P1`),
//! supporting both exact full-vector and partial/wildcard (`Option<u64>`) observations.
//!
//! Zero-churn design:
//! - [`ForwardIndex`] stores all state vectors in ONE flat contiguous `data: Vec<u64>` buffer
//!   (`stride = width`), indexed by `FxHashMap<u64, SmallVec<[u32; 2]>>` with zero `Vec<u64>`
//!   heap copies per state, `u32` IDs in `by_coord`, and inline `SmallVec<[T; 4]>` member buckets.
//! - All inner stepping loops use `step_ops_exact_u64_into` + stack `SmallVec<[u64; 8]>` scratch
//!   buffers for zero heap allocations on the `u64` fast path.
//! - [`BackwardAction`] separates pre-image computation (`inv_prog_concrete` + Garden-of-Eden
//!   pruning) from index probing so Depth-3 can lazily cache Tier-0 plans and reuse them in Tier-1.

use blind_bigint::Nat;
use blind_ir::past::{has_concrete_predecessor, inv_prog_concrete, InDegreeKind};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::prime_atlas::step_ops_exact_u64_into;
use crate::prime_inverse::{
    encode_ops_exact_order, generate_permutations, remap_ops, DecodedPrime, InversePrimeResult,
    OutputSlice, SearchCtx, MAX_EMBEDDINGS_PER_WIDTH, MAX_PERM_WIDTH,
};

pub(crate) const MITM_PREDS_CAP: usize = 64;

pub(crate) struct PrimeEmb {
    pub(crate) prime_idx: usize,
    pub(crate) emb: SmallVec<[u32; MAX_PERM_WIDTH]>,
    pub(crate) is_natural_order: bool,
    pub(crate) full_always_zero: u64,
    pub(crate) full_modified: u64,
}

#[inline]
pub(crate) fn hash_u64_slice(slice: &[u64]) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut h = (slice.len() as u64).wrapping_mul(K);
    for &v in slice {
        h = (h.rotate_left(5) ^ v).wrapping_mul(K);
    }
    h ^ (h >> 32)
}

/// Zero-churn flat forward state index: ONE contiguous `data: Vec<u64>` buffer (`stride = width`),
/// hash table `FxHashMap<u64, SmallVec<[u32; 2]>>` verifying exact slice equality against `data`,
/// `u32` IDs in `by_coord`, and inline `SmallVec<[T; 4]>` member lists.
pub(crate) struct ForwardIndex<T> {
    stride: usize,
    num_states: usize,
    data: Vec<u64>,
    table: FxHashMap<u64, SmallVec<[u32; 2]>>,
    pub(crate) members: Vec<SmallVec<[T; 4]>>,
    pub(crate) by_coord: Vec<FxHashMap<u64, Vec<u32>>>,
}

impl<T> ForwardIndex<T> {
    pub(crate) fn with_capacity(width: usize, est_states: usize) -> Self {
        Self {
            stride: width,
            num_states: 0,
            data: Vec::with_capacity(est_states.saturating_mul(width)),
            table: FxHashMap::with_capacity_and_hasher(est_states, Default::default()),
            members: Vec::with_capacity(est_states),
            by_coord: (0..width).map(|_| FxHashMap::default()).collect(),
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.num_states == 0
    }

    #[inline]
    pub(crate) fn num_states(&self) -> usize {
        self.num_states
    }

    #[inline]
    pub(crate) fn state(&self, id: usize) -> &[u64] {
        let s = id * self.stride;
        &self.data[s..s + self.stride]
    }

    #[inline]
    pub(crate) fn lookup_with_hash(&self, h: u64, state: &[u64]) -> Option<u32> {
        debug_assert_eq!(state.len(), self.stride);
        let bucket = self.table.get(&h)?;
        bucket
            .iter()
            .copied()
            .find(|&id| self.state(id as usize) == state)
    }

    #[inline]
    pub(crate) fn lookup(&self, state: &[u64]) -> Option<u32> {
        self.lookup_with_hash(hash_u64_slice(state), state)
    }

    #[inline]
    pub(crate) fn insert_new_with_hash(&mut self, h: u64, state: &[u64]) -> u32 {
        debug_assert_eq!(state.len(), self.stride);
        let id = self.num_states as u32;
        self.num_states += 1;
        self.data.extend_from_slice(state);
        for (v, &val) in state.iter().enumerate() {
            self.by_coord[v].entry(val).or_default().push(id);
        }
        self.table.entry(h).or_default().push(id);
        self.members.push(SmallVec::new());
        id
    }

    #[inline]
    pub(crate) fn insert_state(&mut self, state: &[u64]) -> u32 {
        let h = hash_u64_slice(state);
        if let Some(id) = self.lookup_with_hash(h, state) {
            return id;
        }
        self.insert_new_with_hash(h, state)
    }

    /// Intersect `by_coord` buckets for every specified `(coord, value)` constraint, iterating
    /// the smallest bucket first and verifying exact equality on all remaining constraints.
    pub(crate) fn for_each_matching_coords<R>(
        &self,
        req_coords: &[(usize, u64)],
        mut f: impl FnMut(u32) -> Option<R>,
    ) -> Option<R> {
        if req_coords.is_empty() {
            for id in 0..self.num_states {
                if let Some(res) = f(id as u32) {
                    return Some(res);
                }
            }
            return None;
        }
        let mut best_pos = 0usize;
        let mut best_bucket: Option<&[u32]> = None;
        for (pos, &(c, val)) in req_coords.iter().enumerate() {
            let bucket = self.by_coord[c].get(&val)?;
            if best_bucket.is_none_or(|b| bucket.len() < b.len()) {
                best_bucket = Some(bucket.as_slice());
                best_pos = pos;
            }
        }
        let bucket = best_bucket?;
        for &id in bucket {
            let st = self.state(id as usize);
            let mut ok = true;
            for (pos, &(c, val)) in req_coords.iter().enumerate() {
                if pos != best_pos && st[c] != val {
                    ok = false;
                    break;
                }
            }
            if ok {
                if let Some(res) = f(id) {
                    return Some(res);
                }
            }
        }
        None
    }
}

pub(crate) struct MitmEnv<'a> {
    pub(crate) primes: &'a [DecodedPrime],
    pub(crate) embs: &'a [PrimeEmb],
    pub(crate) primary_idx: usize,
    pub(crate) secondary_idx: Option<usize>,
    pub(crate) out_nz_mask: u64,
}

#[derive(Clone, Copy)]
pub(crate) enum BackwardAction {
    Pruned,
    FiniteFull {
        pred_start: u32,
        pred_len: u16,
    },
    FinitePartial {
        pred_start: u32,
        pred_len: u16,
    },
    Fallback {
        pred_start: u32,
        pred_len: u16,
        all_emb_known: bool,
    },
}

fn compute_local_always_zero_mask(ops: &[CompactOp]) -> u64 {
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

fn compute_local_modified_mask(ops: &[CompactOp]) -> u64 {
    let mut m = 0u64;
    for op in ops {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            if v < 64 {
                m |= 1u64 << v;
            }
        }
    }
    m
}

#[inline]
fn remap_mask(local_mask: u64, emb: &[u32]) -> u64 {
    let mut full = 0u64;
    for (i, &v) in emb.iter().enumerate() {
        if ((local_mask >> i) & 1) != 0 && v < 64 {
            full |= 1u64 << v;
        }
    }
    full
}

fn generate_injective_embeddings(vars: &[u32], k: usize, limit: usize) -> Vec<(Vec<u32>, bool)> {
    let mut out = Vec::new();
    if k == 0 || k > vars.len() {
        return out;
    }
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
    let mut comb = Vec::with_capacity(k);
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

pub(crate) fn build_prime_embeddings(
    primes: &[DecodedPrime],
    target_vars: &[u32],
) -> Vec<PrimeEmb> {
    let max_w = target_vars.len().min(MAX_PERM_WIDTH);
    let mut emb_by_w: Vec<Vec<(Vec<u32>, bool)>> = vec![Vec::new(); max_w + 1];
    for (k, slot) in emb_by_w.iter_mut().enumerate().skip(1) {
        *slot = generate_injective_embeddings(target_vars, k, MAX_EMBEDDINGS_PER_WIDTH);
    }

    let mut out = Vec::new();
    for (prime_idx, p) in primes.iter().enumerate() {
        if p.width == 0 || p.width > max_w {
            continue;
        }
        let local_az = compute_local_always_zero_mask(&p.ops);
        let local_mod = compute_local_modified_mask(&p.ops);
        for (emb, is_nat) in &emb_by_w[p.width] {
            let mut sv: SmallVec<[u32; MAX_PERM_WIDTH]> = SmallVec::with_capacity(emb.len());
            sv.extend_from_slice(emb);
            out.push(PrimeEmb {
                prime_idx,
                full_always_zero: remap_mask(local_az, &sv),
                full_modified: remap_mask(local_mod, &sv),
                emb: sv,
                is_natural_order: *is_nat,
            });
        }
    }

    out.sort_by(|a, b| {
        b.is_natural_order
            .cmp(&a.is_natural_order)
            .then_with(|| primes[a.prime_idx].pid.cmp(&primes[b.prime_idx].pid))
            .then_with(|| a.emb.cmp(&b.emb))
    });
    out
}

fn out_stats<O: OutputSlice>(y: &O) -> (usize, usize, u128) {
    let (mut known, mut nz, mut sum) = (0usize, 0usize, 0u128);
    for i in 0..y.len() {
        if let Some(v) = y.known_val(i) {
            known += 1;
            if v > 0 {
                nz += 1;
            }
            sum += u128::from(v);
        }
    }
    (known, nz, sum)
}

/// Select the primary probe pair (maximizing known & non-zero outputs and minimizing coordinate
/// sum for maximum Garden-of-Eden pruning and compact finite pre-images) plus an optional
/// secondary pair prioritizing a distinct output zero-mask.
pub(crate) fn select_probe_order<O: OutputSlice>(
    pairs: &[(Vec<u64>, O)],
) -> (usize, Option<usize>) {
    let mut order: Vec<usize> = (0..pairs.len()).collect();
    order.sort_by(|&a, &b| {
        let (xa, ya) = &pairs[a];
        let (xb, yb) = &pairs[b];
        let (known_a, nz_a, sum_a) = out_stats(ya);
        let (known_b, nz_b, sum_b) = out_stats(yb);
        let ch_a = !ya.all_match(xa);
        let ch_b = !yb.all_match(xb);
        known_b
            .cmp(&known_a)
            .then_with(|| ch_b.cmp(&ch_a))
            .then_with(|| nz_b.cmp(&nz_a))
            .then_with(|| sum_a.cmp(&sum_b))
            .then_with(|| a.cmp(&b))
    });
    let primary = order[0];
    let p_mask = pairs[primary].1.nonzero_mask();
    let secondary = order
        .iter()
        .copied()
        .skip(1)
        .filter(|&i| !(pairs[i].0 == pairs[primary].0 && pairs[i].1 == pairs[primary].1))
        .min_by_key(|&i| {
            let m = pairs[i].1.nonzero_mask();
            let (known, _, _) = out_stats(&pairs[i].1);
            (
                usize::from(m == p_mask),
                std::cmp::Reverse(known),
                std::cmp::Reverse((m ^ p_mask).count_ones()),
                i,
            )
        });
    (primary, secondary)
}

#[inline]
pub(crate) fn step_embedded(
    ops: &[CompactOp],
    emb: &[u32],
    full_in: &[u64],
    out: &mut SmallVec<[u64; 8]>,
) -> bool {
    let mut sub_in: SmallVec<[u64; 8]> = SmallVec::with_capacity(emb.len());
    for &v in emb {
        sub_in.push(full_in[v as usize]);
    }
    let mut sub_out: SmallVec<[u64; 8]> = SmallVec::new();
    if !step_ops_exact_u64_into(ops, &sub_in, &mut sub_out) {
        return false;
    }
    out.clear();
    out.extend_from_slice(full_in);
    for (i, &v) in emb.iter().enumerate() {
        out[v as usize] = sub_out[i];
    }
    true
}

#[inline]
pub(crate) fn matches_embedded<O: OutputSlice>(
    ops: &[CompactOp],
    emb: &[u32],
    full_mod_mask: u64,
    full_in: &[u64],
    full_exp: &O,
) -> bool {
    for (v, &a) in full_in.iter().enumerate() {
        if ((full_mod_mask >> v) & 1) == 0 && !full_exp.matches_val(v, a) {
            return false;
        }
    }
    let mut sub_in: SmallVec<[u64; 8]> = SmallVec::with_capacity(emb.len());
    for &v in emb {
        sub_in.push(full_in[v as usize]);
    }
    let mut sub_out: SmallVec<[u64; 8]> = SmallVec::new();
    if !step_ops_exact_u64_into(ops, &sub_in, &mut sub_out) {
        return false;
    }
    emb.iter()
        .enumerate()
        .all(|(i, &v)| full_exp.matches_val(v as usize, sub_out[i]))
}

#[inline]
fn extract_sub_nat<O: OutputSlice>(
    full: &O,
    emb: &[u32],
    buf: &mut SmallVec<[Nat; MAX_PERM_WIDTH]>,
) -> bool {
    buf.clear();
    for &v in emb {
        let Some(val) = full.known_val(v as usize) else {
            return false;
        };
        buf.push(Nat::from_u64(val));
    }
    true
}

#[inline]
fn lift_pred_full<O: OutputSlice>(
    pred_sub: &[Nat],
    emb: &[u32],
    base_y: &O,
    width: usize,
    out: &mut SmallVec<[u64; 8]>,
) -> bool {
    out.clear();
    for v in 0..width {
        let Some(val) = base_y.known_val(v) else {
            return false;
        };
        out.push(val);
    }
    for (i, &v) in emb.iter().enumerate() {
        let Some(val) = pred_sub[i].to_u64() else {
            return false;
        };
        out[v as usize] = val;
    }
    true
}

#[inline]
fn extract_pred_sub_u64(pred_sub: &[Nat], out: &mut SmallVec<[u64; 8]>) -> bool {
    out.clear();
    for n in pred_sub {
        let Some(val) = n.to_u64() else {
            return false;
        };
        out.push(val);
    }
    true
}

pub(crate) fn compute_out_nz_mask<O: OutputSlice>(pairs: &[(Vec<u64>, O)]) -> u64 {
    let mut mask = 0u64;
    for (_, exp) in pairs {
        mask |= exp.nonzero_mask();
    }
    mask
}

fn is_noop_on_all_pairs<O: OutputSlice>(
    ops: &[CompactOp],
    emb: &[u32],
    pairs: &[(Vec<u64>, O)],
) -> bool {
    let mut sub_in: SmallVec<[u64; 8]> = SmallVec::with_capacity(emb.len());
    let mut sub_out: SmallVec<[u64; 8]> = SmallVec::new();
    for (inp, _) in pairs {
        sub_in.clear();
        for &v in emb {
            sub_in.push(inp[v as usize]);
        }
        if !step_ops_exact_u64_into(ops, &sub_in, &mut sub_out) {
            return false;
        }
        if sub_out.as_slice() != sub_in.as_slice() {
            return false;
        }
    }
    true
}

fn other_pairs_all_have_predecessor<O: OutputSlice>(
    ops: &[CompactOp],
    width: usize,
    emb: &[u32],
    pairs: &[(Vec<u64>, O)],
    primary_idx: usize,
    sub_buf: &mut SmallVec<[Nat; MAX_PERM_WIDTH]>,
) -> bool {
    for (j, (_, exp)) in pairs.iter().enumerate() {
        if j == primary_idx {
            continue;
        }
        if !extract_sub_nat(exp, emb, sub_buf) {
            continue;
        }
        if !has_concrete_predecessor(ops, width, sub_buf) {
            return false;
        }
    }
    true
}

fn smallest_unmodified_bucket<'a, O: OutputSlice>(
    full_mod_mask: u64,
    width: usize,
    y_primary: &O,
    by_coord: &'a [FxHashMap<u64, Vec<u32>>],
) -> Option<Option<&'a [u32]>> {
    let mut best: Option<&'a [u32]> = None;
    let mut saw_unmodified = false;
    for (u, coord_map) in by_coord.iter().enumerate().take(width) {
        if ((full_mod_mask >> u) & 1) != 0 {
            continue;
        }
        let Some(val) = y_primary.known_val(u) else {
            continue;
        };
        saw_unmodified = true;
        let Some(bucket) = coord_map.get(&val) else {
            return Some(None);
        };
        if best.is_none_or(|b| bucket.len() < b.len()) {
            best = Some(bucket.as_slice());
        }
    }
    if saw_unmodified {
        Some(best)
    } else {
        None
    }
}

/// Compute the backward pre-image plan for one outer embedding `pe_out`, appending any `u64`
/// predecessor coordinates to `pred_data`.
pub(crate) fn compute_backward_action<O: OutputSlice>(
    env: &MitmEnv<'_>,
    pe_out: &PrimeEmb,
    ctx: &SearchCtx<'_, O>,
    y_sub_buf: &mut SmallVec<[Nat; MAX_PERM_WIDTH]>,
    z_buf: &mut SmallVec<[u64; 8]>,
    pred_data: &mut Vec<u64>,
) -> BackwardAction {
    if (pe_out.full_always_zero & env.out_nz_mask) != 0 {
        return BackwardAction::Pruned;
    }
    let y_primary = &ctx.pairs[env.primary_idx].1;
    let all_y_known = O::is_exact() || y_primary.all_known();
    let p_out = &env.primes[pe_out.prime_idx];

    if !extract_sub_nat(y_primary, &pe_out.emb, y_sub_buf) {
        if !other_pairs_all_have_predecessor(
            &p_out.ops,
            p_out.width,
            &pe_out.emb,
            ctx.pairs,
            env.primary_idx,
            y_sub_buf,
        ) {
            return BackwardAction::Pruned;
        }
        return BackwardAction::Fallback {
            pred_start: 0,
            pred_len: 0,
            all_emb_known: false,
        };
    }

    let inv = inv_prog_concrete(&p_out.ops, p_out.width, y_sub_buf, MITM_PREDS_CAP);
    if inv.kind == InDegreeKind::GardenOfEden {
        return BackwardAction::Pruned;
    }

    let finite_complete = inv.kind == InDegreeKind::Finite && !inv.truncated;
    if !finite_complete
        && !other_pairs_all_have_predecessor(
            &p_out.ops,
            p_out.width,
            &pe_out.emb,
            ctx.pairs,
            env.primary_idx,
            y_sub_buf,
        )
    {
        return BackwardAction::Pruned;
    }

    let pred_start = pred_data.len() as u32;
    let mut pred_len = 0u16;
    if all_y_known {
        for pred_sub in &inv.predecessors {
            if lift_pred_full(pred_sub, &pe_out.emb, y_primary, ctx.width, z_buf) {
                pred_data.extend_from_slice(z_buf);
                pred_len = pred_len.saturating_add(1);
            }
        }
    } else {
        for pred_sub in &inv.predecessors {
            if extract_pred_sub_u64(pred_sub, z_buf) {
                pred_data.extend_from_slice(z_buf);
                pred_len = pred_len.saturating_add(1);
            }
        }
    }

    if finite_complete {
        if pred_len == 0 {
            BackwardAction::Pruned
        } else if all_y_known {
            BackwardAction::FiniteFull {
                pred_start,
                pred_len,
            }
        } else {
            BackwardAction::FinitePartial {
                pred_start,
                pred_len,
            }
        }
    } else {
        BackwardAction::Fallback {
            pred_start,
            pred_len,
            all_emb_known: true,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn probe_partial_preds<T, O, F>(
    index: &ForwardIndex<T>,
    pe_out: &PrimeEmb,
    y_primary: &O,
    width: usize,
    pred_data: &[u64],
    pred_start: u32,
    pred_len: u16,
    ctx: &mut SearchCtx<'_, O>,
    on_hit: &mut F,
) -> Option<InversePrimeResult>
where
    O: OutputSlice,
    F: FnMut(&[T], &PrimeEmb, &mut SearchCtx<'_, O>) -> Option<InversePrimeResult>,
{
    let emb_len = pe_out.emb.len();
    let mut emb_mask = 0u64;
    for &v in &pe_out.emb {
        emb_mask |= 1u64 << v;
    }
    let mut base_coords: SmallVec<[(usize, u64); 8]> = SmallVec::new();
    for u in 0..width {
        if ((emb_mask >> u) & 1) == 0 {
            if let Some(val) = y_primary.known_val(u) {
                base_coords.push((u, val));
            }
        }
    }
    let mut req: SmallVec<[(usize, u64); 8]> = SmallVec::with_capacity(base_coords.len() + emb_len);
    for k in 0..usize::from(pred_len) {
        let s = pred_start as usize + k * emb_len;
        req.clear();
        req.extend_from_slice(&base_coords);
        for (i, &v) in pe_out.emb.iter().enumerate() {
            req.push((v as usize, pred_data[s + i]));
        }
        if let Some(res) = index.for_each_matching_coords(&req, |state_id| {
            on_hit(&index.members[state_id as usize], pe_out, ctx)
        }) {
            return Some(res);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn probe_full_preds<T, O, F>(
    index: &ForwardIndex<T>,
    pe_out: &PrimeEmb,
    width: usize,
    pred_data: &[u64],
    pred_start: u32,
    pred_len: u16,
    ctx: &mut SearchCtx<'_, O>,
    on_hit: &mut F,
) -> Option<InversePrimeResult>
where
    O: OutputSlice,
    F: FnMut(&[T], &PrimeEmb, &mut SearchCtx<'_, O>) -> Option<InversePrimeResult>,
{
    for k in 0..usize::from(pred_len) {
        let s = pred_start as usize + k * width;
        if let Some(state_id) = index.lookup(&pred_data[s..s + width]) {
            if let Some(res) = on_hit(&index.members[state_id as usize], pe_out, ctx) {
                return Some(res);
            }
        }
    }
    None
}

/// Probe `index` using a precomputed [`BackwardAction`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn probe_backward_action<T, O, F>(
    env: &MitmEnv<'_>,
    pe_out: &PrimeEmb,
    action: BackwardAction,
    pred_data: &[u64],
    index: &ForwardIndex<T>,
    fallback_cap: usize,
    partial_fallback_cap: usize,
    ctx: &mut SearchCtx<'_, O>,
    on_hit: &mut F,
) -> Option<InversePrimeResult>
where
    O: OutputSlice,
    F: FnMut(&[T], &PrimeEmb, &mut SearchCtx<'_, O>) -> Option<InversePrimeResult>,
{
    let y_primary = &ctx.pairs[env.primary_idx].1;
    let width = ctx.width;
    match action {
        BackwardAction::Pruned => None,
        BackwardAction::FiniteFull {
            pred_start,
            pred_len,
        } => probe_full_preds(
            index, pe_out, width, pred_data, pred_start, pred_len, ctx, on_hit,
        ),
        BackwardAction::FinitePartial {
            pred_start,
            pred_len,
        } => probe_partial_preds(
            index, pe_out, y_primary, width, pred_data, pred_start, pred_len, ctx, on_hit,
        ),
        BackwardAction::Fallback {
            pred_start,
            pred_len,
            all_emb_known,
        } => {
            let all_y_known = O::is_exact() || y_primary.all_known();
            if pred_len > 0 {
                if all_y_known {
                    if let Some(res) = probe_full_preds(
                        index, pe_out, width, pred_data, pred_start, pred_len, ctx, on_hit,
                    ) {
                        return Some(res);
                    }
                } else if all_emb_known {
                    if let Some(res) = probe_partial_preds(
                        index, pe_out, y_primary, width, pred_data, pred_start, pred_len, ctx,
                        on_hit,
                    ) {
                        return Some(res);
                    }
                }
            }

            let p_out = &env.primes[pe_out.prime_idx];
            let cap = if all_emb_known {
                fallback_cap
            } else {
                partial_fallback_cap
            };
            let mut try_state = |state_id: usize, ctx: &mut SearchCtx<'_, O>| {
                if matches_embedded(
                    &p_out.ops,
                    &pe_out.emb,
                    pe_out.full_modified,
                    index.state(state_id),
                    y_primary,
                ) {
                    on_hit(&index.members[state_id], pe_out, ctx)
                } else {
                    None
                }
            };
            match smallest_unmodified_bucket(
                pe_out.full_modified,
                width,
                y_primary,
                &index.by_coord,
            ) {
                Some(None) => None,
                Some(Some(bucket)) => bucket
                    .iter()
                    .take(cap)
                    .find_map(|&sid| try_state(sid as usize, ctx)),
                None => (0..index.num_states().min(cap)).find_map(|sid| try_state(sid, ctx)),
            }
        }
    }
}

fn verify_and_build_composition_2<O: OutputSlice>(
    primes: &[DecodedPrime],
    pe1: &PrimeEmb,
    pe2: &PrimeEmb,
    primary_idx: usize,
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    let p1 = &primes[pe1.prime_idx];
    let p2 = &primes[pe2.prime_idx];
    ctx.candidates_checked += 1;

    let mut mid: SmallVec<[u64; 8]> = SmallVec::with_capacity(ctx.width);
    for (j, (inp, exp)) in ctx.pairs.iter().enumerate() {
        if j == primary_idx {
            continue;
        }
        if !step_embedded(&p1.ops, &pe1.emb, inp, &mut mid)
            || !matches_embedded(&p2.ops, &pe2.emb, pe2.full_modified, &mid, exp)
        {
            return None;
        }
    }

    let ops1 = remap_ops(&p1.ops, &pe1.emb);
    let ops2 = remap_ops(&p2.ops, &pe2.emb);
    let mut composed = Vec::with_capacity(ops1.len() + ops2.len());
    composed.extend_from_slice(&ops1);
    composed.extend_from_slice(&ops2);

    let pid_nat = encode_ops_exact_order(&composed, &ctx.limits)?;
    if ctx.verify_pid_literal(&pid_nat) {
        return Some(InversePrimeResult::success(
            Some(pid_nat.to_decimal_string()),
            "Composition2",
            vec![p1.pid.to_string(), p2.pid.to_string()],
            ctx.pairs.len(),
            ctx.candidates_checked,
        ));
    }
    None
}

/// Depth-2 Meet-in-the-Middle compositional inverse synthesis (`P2 o P1`).
pub(crate) fn try_composition_2_mitm<O: OutputSlice>(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    if target_vars.is_empty() || ctx.width > 64 {
        return None;
    }
    let embs = build_prime_embeddings(primes, target_vars);
    if embs.is_empty() {
        return None;
    }

    let (primary_idx, secondary_idx) = select_probe_order(ctx.pairs);
    let (x_primary, y_primary) = &ctx.pairs[primary_idx];
    let y_primary_nonzero = y_primary.any_nonzero();

    let mut index: ForwardIndex<u32> = ForwardIndex::with_capacity(ctx.width, embs.len().min(2048));
    let mut step_buf: SmallVec<[u64; 8]> = SmallVec::with_capacity(ctx.width);
    for (emb_idx, pe1) in embs.iter().enumerate() {
        let p1 = &primes[pe1.prime_idx];
        if !step_embedded(&p1.ops, &pe1.emb, x_primary, &mut step_buf) {
            continue;
        }
        if y_primary_nonzero && step_buf.iter().all(|&v| v == 0) {
            continue;
        }
        if step_buf.as_slice() == x_primary.as_slice()
            && is_noop_on_all_pairs(&p1.ops, &pe1.emb, ctx.pairs)
        {
            continue;
        }
        let id = index.insert_state(&step_buf);
        index.members[id as usize].push(emb_idx as u32);
    }
    if index.is_empty() {
        return None;
    }

    let env = MitmEnv {
        primes,
        embs: &embs,
        primary_idx,
        secondary_idx,
        out_nz_mask: compute_out_nz_mask(ctx.pairs),
    };

    let mut y_sub_buf: SmallVec<[Nat; MAX_PERM_WIDTH]> = SmallVec::new();
    let mut z_buf: SmallVec<[u64; 8]> = SmallVec::with_capacity(ctx.width);
    let mut pred_data: Vec<u64> = Vec::with_capacity(MITM_PREDS_CAP * ctx.width);
    let mut on_hit = |members: &[u32], pe2: &PrimeEmb, ctx: &mut SearchCtx<'_, O>| {
        for &emb1_idx in members {
            if let Some(res) = verify_and_build_composition_2(
                primes,
                &embs[emb1_idx as usize],
                pe2,
                primary_idx,
                ctx,
            ) {
                return Some(res);
            }
        }
        None
    };

    for pe_out in env.embs {
        pred_data.clear();
        let action = compute_backward_action(
            &env,
            pe_out,
            ctx,
            &mut y_sub_buf,
            &mut z_buf,
            &mut pred_data,
        );
        if let Some(res) = probe_backward_action(
            &env,
            pe_out,
            action,
            &pred_data,
            &index,
            usize::MAX,
            usize::MAX,
            ctx,
            &mut on_hit,
        ) {
            return Some(res);
        }
    }
    None
}
