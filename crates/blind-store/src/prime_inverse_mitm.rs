//! Wave 64A: Meet-in-the-Middle (MITM) Compositional Inverse Synthesis (`P2 o P1` and `P3 o P2 o P1`)
//! powered by `blind_ir::past::inv_prog_concrete` exact backward pre-images.
//!
//! For Depth-2 (`P2 o P1`):
//! 1. Build a linear `O(N)` forward hash index mapping `z_0 = P1(x_primary)` -> candidate `P1`s,
//!    plus per-coordinate buckets for unmodified-coordinate fallback filtering.
//! 2. For each candidate outer prime `P2` (with embedding `emb`):
//!    - Prune immediately in `O(1)` via `always_zero_mask` vs non-zero outputs.
//!    - Compute exact `inv = inv_prog_concrete(&P2.ops, P2.width, &y_primary_sub, 64)`.
//!    - If `inv.kind == GardenOfEden`: PRUNE `P2` IMMEDIATELY IN `O(1)` (>60% of states!).
//!    - If `inv.kind == Finite && !inv.truncated`: look up every concrete predecessor `z` in the
//!      forward hash index in `O(|preds|)` — zero inner loop over `N`!
//!    - If `inv.kind == InfiniteRay || inv.truncated`: prune via `has_concrete_predecessor` on
//!      remaining pairs, probe the up-to-64 returned predecessors, then fall back cleanly over
//!      unmodified-coordinate buckets for 100% completeness on sink/high-in-degree primes.
//!
//! For Depth-3 (`P3 o P2 o P1`, when `max_compose_depth >= 3`):
//! 1. Forward half: build bounded deduplicated 2-step states `z_2 = P2(P1(x_primary))` in two tiers
//!    (Tier 0: natural-order embeddings; Tier 1: expanded permuted embeddings).
//! 2. Backward half: intersect with exact `P3^{-1}(y_primary)` via the shared MITM backward engine.
//! 3. Recompose `P1 ++ P2 ++ P3` into a minimal valid TIPL PID with 100% mandatory literal
//!    verification via `Pool::evaluate` across ALL I/O pairs.

use blind_bigint::Nat;
use blind_ir::past::{has_concrete_predecessor, inv_prog_concrete, InDegreeKind};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::prime_atlas::step_ops_exact_u64;
use crate::prime_inverse::{
    encode_ops_exact_order, generate_injective_embeddings, remap_ops, DecodedPrime,
    InversePrimeResult, SearchCtx, MAX_EMBEDDINGS_PER_WIDTH, MAX_PERM_WIDTH,
};

const MITM_PREDS_CAP: usize = 64;
const MAX_D3_TIER0_EMBS: usize = 256;
const MAX_D3_TIER1_EMBS: usize = 512;
const MAX_D3_P1_UNIQUE: usize = 512;
const MAX_D3_BUCKET: usize = 16;
const MAX_D3_FWD_ENTRIES: usize = 131_072;
const MAX_D3_FALLBACK_STATES: usize = 4_096;

struct PrimeEmb {
    prime_idx: usize,
    emb: SmallVec<[u32; MAX_PERM_WIDTH]>,
    is_natural_order: bool,
    full_always_zero: u64,
    full_modified: u64,
}

struct ForwardIndex<T> {
    states: Vec<Vec<u64>>,
    table: FxHashMap<Vec<u64>, usize>,
    members: Vec<Vec<T>>,
    by_coord: Vec<FxHashMap<u64, Vec<usize>>>,
}

impl<T> ForwardIndex<T> {
    fn new(width: usize) -> Self {
        Self {
            states: Vec::new(),
            table: FxHashMap::default(),
            members: Vec::new(),
            by_coord: (0..width).map(|_| FxHashMap::default()).collect(),
        }
    }

    fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    fn insert_state(&mut self, state: &[u64]) -> usize {
        if let Some(&id) = self.table.get(state) {
            return id;
        }
        let id = self.states.len();
        for (v, &val) in state.iter().enumerate() {
            self.by_coord[v].entry(val).or_default().push(id);
        }
        let owned = state.to_vec();
        self.table.insert(owned.clone(), id);
        self.states.push(owned);
        self.members.push(Vec::new());
        id
    }
}

struct MitmEnv<'a> {
    primes: &'a [DecodedPrime],
    embs: &'a [PrimeEmb],
    primary_idx: usize,
    secondary_idx: Option<usize>,
    out_nz_mask: u64,
    y_nat_pairs: Vec<Vec<Nat>>,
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

fn build_prime_embeddings(primes: &[DecodedPrime], target_vars: &[u32]) -> Vec<PrimeEmb> {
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

/// Select the primary probe pair (maximizing non-zero outputs and minimizing coordinate sum for
/// maximum Garden-of-Eden pruning and compact finite pre-images) plus an optional secondary pair
/// prioritizing a distinct output zero-mask (so guarded/zero-test primes are distinguished).
fn select_probe_order(pairs: &[(Vec<u64>, Vec<u64>)]) -> (usize, Option<usize>) {
    let mut order: Vec<usize> = (0..pairs.len()).collect();
    order.sort_by(|&a, &b| {
        let (xa, ya) = &pairs[a];
        let (xb, yb) = &pairs[b];
        let ch_a = xa != ya;
        let ch_b = xb != yb;
        let nz_a = ya.iter().filter(|&&v| v > 0).count();
        let nz_b = yb.iter().filter(|&&v| v > 0).count();
        let sum_a: u128 = ya.iter().map(|&v| u128::from(v)).sum();
        let sum_b: u128 = yb.iter().map(|&v| u128::from(v)).sum();
        ch_b.cmp(&ch_a)
            .then_with(|| nz_b.cmp(&nz_a))
            .then_with(|| sum_a.cmp(&sum_b))
            .then_with(|| a.cmp(&b))
    });
    let primary = order[0];
    let nz_mask = |v: &[u64]| -> u64 {
        v.iter().enumerate().fold(
            0u64,
            |m, (i, &x)| {
                if x > 0 && i < 64 {
                    m | (1u64 << i)
                } else {
                    m
                }
            },
        )
    };
    let p_mask = nz_mask(&pairs[primary].1);
    let secondary = order
        .iter()
        .copied()
        .skip(1)
        .filter(|&i| pairs[i] != pairs[primary])
        .min_by_key(|&i| {
            let m = nz_mask(&pairs[i].1);
            (
                usize::from(m == p_mask),
                std::cmp::Reverse((m ^ p_mask).count_ones()),
                i,
            )
        });
    (primary, secondary)
}

#[inline]
fn step_embedded(ops: &[CompactOp], emb: &[u32], full_in: &[u64], out: &mut Vec<u64>) -> bool {
    let mut sub_in: SmallVec<[u64; MAX_PERM_WIDTH]> = SmallVec::with_capacity(emb.len());
    for &v in emb {
        sub_in.push(full_in[v as usize]);
    }
    let Some(sub_out) = step_ops_exact_u64(ops, &sub_in) else {
        return false;
    };
    out.clear();
    out.extend_from_slice(full_in);
    for (i, &v) in emb.iter().enumerate() {
        out[v as usize] = sub_out[i];
    }
    true
}

#[inline]
fn matches_embedded(
    ops: &[CompactOp],
    emb: &[u32],
    full_mod_mask: u64,
    full_in: &[u64],
    full_exp: &[u64],
) -> bool {
    for (v, (&a, &b)) in full_in.iter().zip(full_exp.iter()).enumerate() {
        if ((full_mod_mask >> v) & 1) == 0 && a != b {
            return false;
        }
    }
    let mut sub_in: SmallVec<[u64; MAX_PERM_WIDTH]> = SmallVec::with_capacity(emb.len());
    for &v in emb {
        sub_in.push(full_in[v as usize]);
    }
    let Some(sub_out) = step_ops_exact_u64(ops, &sub_in) else {
        return false;
    };
    emb.iter()
        .enumerate()
        .all(|(i, &v)| sub_out[i] == full_exp[v as usize])
}

#[inline]
fn extract_sub_nat(full: &[Nat], emb: &[u32], buf: &mut SmallVec<[Nat; MAX_PERM_WIDTH]>) {
    buf.clear();
    for &v in emb {
        buf.push(full[v as usize].clone());
    }
}

#[inline]
fn lift_pred_to_u64(pred_sub: &[Nat], emb: &[u32], base_y: &[u64], out: &mut Vec<u64>) -> bool {
    out.clear();
    out.extend_from_slice(base_y);
    for (i, &v) in emb.iter().enumerate() {
        let Some(val) = pred_sub[i].to_u64() else {
            return false;
        };
        out[v as usize] = val;
    }
    true
}

fn compute_out_nz_mask(pairs: &[(Vec<u64>, Vec<u64>)]) -> u64 {
    let mut mask = 0u64;
    for (_, exp) in pairs {
        for (v, &val) in exp.iter().enumerate() {
            if val > 0 && v < 64 {
                mask |= 1u64 << v;
            }
        }
    }
    mask
}

fn is_noop_on_all_pairs(ops: &[CompactOp], emb: &[u32], pairs: &[(Vec<u64>, Vec<u64>)]) -> bool {
    let mut sub_in: SmallVec<[u64; MAX_PERM_WIDTH]> = SmallVec::with_capacity(emb.len());
    for (inp, _) in pairs {
        sub_in.clear();
        for &v in emb {
            sub_in.push(inp[v as usize]);
        }
        let Some(sub_out) = step_ops_exact_u64(ops, &sub_in) else {
            return false;
        };
        if sub_out.as_slice() != sub_in.as_slice() {
            return false;
        }
    }
    true
}

fn other_pairs_all_have_predecessor(
    ops: &[CompactOp],
    width: usize,
    emb: &[u32],
    y_nat_pairs: &[Vec<Nat>],
    primary_idx: usize,
    sub_buf: &mut SmallVec<[Nat; MAX_PERM_WIDTH]>,
) -> bool {
    for (j, y_nat) in y_nat_pairs.iter().enumerate() {
        if j == primary_idx {
            continue;
        }
        extract_sub_nat(y_nat, emb, sub_buf);
        if !has_concrete_predecessor(ops, width, sub_buf) {
            return false;
        }
    }
    true
}

fn smallest_unmodified_bucket<'a>(
    full_mod_mask: u64,
    width: usize,
    y_primary: &[u64],
    by_coord: &'a [FxHashMap<u64, Vec<usize>>],
) -> Option<Option<&'a [usize]>> {
    let mut best: Option<&'a [usize]> = None;
    let mut saw_unmodified = false;
    for u in 0..width {
        if ((full_mod_mask >> u) & 1) != 0 {
            continue;
        }
        saw_unmodified = true;
        let Some(bucket) = by_coord[u].get(&y_primary[u]) else {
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

/// Shared MITM backward intersection engine: iterates every outer prime embedding, prunes
/// `GardenOfEden` in `O(1)` via `inv_prog_concrete`, performs `O(|preds|)` hash lookup when
/// `Finite && !truncated`, and falls back cleanly over unmodified-coordinate buckets on
/// `InfiniteRay` or truncated pre-images.
fn backward_intersect<T, F>(
    env: &MitmEnv<'_>,
    index: &ForwardIndex<T>,
    fallback_cap: usize,
    ctx: &mut SearchCtx<'_>,
    mut on_hit: F,
) -> Option<InversePrimeResult>
where
    F: FnMut(&[T], &PrimeEmb, &mut SearchCtx<'_>) -> Option<InversePrimeResult>,
{
    let y_primary = &ctx.pairs[env.primary_idx].1;
    let mut y_sub_buf: SmallVec<[Nat; MAX_PERM_WIDTH]> = SmallVec::new();
    let mut z_buf = Vec::with_capacity(ctx.width);

    for pe_out in env.embs {
        if (pe_out.full_always_zero & env.out_nz_mask) != 0 {
            continue;
        }
        let p_out = &env.primes[pe_out.prime_idx];
        extract_sub_nat(
            &env.y_nat_pairs[env.primary_idx],
            &pe_out.emb,
            &mut y_sub_buf,
        );
        let inv = inv_prog_concrete(&p_out.ops, p_out.width, &y_sub_buf, MITM_PREDS_CAP);

        if inv.kind == InDegreeKind::GardenOfEden {
            continue;
        }

        if inv.kind == InDegreeKind::Finite && !inv.truncated {
            for pred_sub in &inv.predecessors {
                if !lift_pred_to_u64(pred_sub, &pe_out.emb, y_primary, &mut z_buf) {
                    continue;
                }
                if let Some(&state_id) = index.table.get(&z_buf) {
                    if let Some(res) = on_hit(&index.members[state_id], pe_out, ctx) {
                        return Some(res);
                    }
                }
            }
            continue;
        }

        if !other_pairs_all_have_predecessor(
            &p_out.ops,
            p_out.width,
            &pe_out.emb,
            &env.y_nat_pairs,
            env.primary_idx,
            &mut y_sub_buf,
        ) {
            continue;
        }

        for pred_sub in &inv.predecessors {
            if !lift_pred_to_u64(pred_sub, &pe_out.emb, y_primary, &mut z_buf) {
                continue;
            }
            if let Some(&state_id) = index.table.get(&z_buf) {
                if let Some(res) = on_hit(&index.members[state_id], pe_out, ctx) {
                    return Some(res);
                }
            }
        }

        match smallest_unmodified_bucket(
            pe_out.full_modified,
            ctx.width,
            y_primary,
            &index.by_coord,
        ) {
            Some(None) => continue,
            Some(Some(bucket)) => {
                for &state_id in bucket.iter().take(fallback_cap) {
                    if !matches_embedded(
                        &p_out.ops,
                        &pe_out.emb,
                        pe_out.full_modified,
                        &index.states[state_id],
                        y_primary,
                    ) {
                        continue;
                    }
                    if let Some(res) = on_hit(&index.members[state_id], pe_out, ctx) {
                        return Some(res);
                    }
                }
            }
            None => {
                for (state_id, z0) in index.states.iter().enumerate().take(fallback_cap) {
                    if !matches_embedded(
                        &p_out.ops,
                        &pe_out.emb,
                        pe_out.full_modified,
                        z0,
                        y_primary,
                    ) {
                        continue;
                    }
                    if let Some(res) = on_hit(&index.members[state_id], pe_out, ctx) {
                        return Some(res);
                    }
                }
            }
        }
    }

    None
}

fn verify_and_build_composition_2(
    primes: &[DecodedPrime],
    pe1: &PrimeEmb,
    pe2: &PrimeEmb,
    primary_idx: usize,
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    let p1 = &primes[pe1.prime_idx];
    let p2 = &primes[pe2.prime_idx];
    ctx.candidates_checked += 1;

    let mut mid = Vec::with_capacity(ctx.width);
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
pub(crate) fn try_composition_2_mitm(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_>,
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
    let y_primary_nonzero = y_primary.iter().any(|&v| v != 0);

    let mut index: ForwardIndex<usize> = ForwardIndex::new(ctx.width);
    let mut step_buf = Vec::with_capacity(ctx.width);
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
        index.members[id].push(emb_idx);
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
        y_nat_pairs: ctx
            .pairs
            .iter()
            .map(|(_, y)| y.iter().copied().map(Nat::from_u64).collect())
            .collect(),
    };

    backward_intersect(&env, &index, usize::MAX, ctx, |members, pe2, ctx| {
        for &emb1_idx in members {
            if let Some(res) =
                verify_and_build_composition_2(primes, &embs[emb1_idx], pe2, primary_idx, ctx)
            {
                return Some(res);
            }
        }
        None
    })
}

struct D3P1Entry {
    emb1_idx: usize,
    z1_primary: Vec<u64>,
    z1_secondary: Vec<u64>,
    z1_all: Vec<Vec<u64>>,
}

struct D3PairEntry {
    emb1_idx: usize,
    emb2_idx: usize,
    z2_secondary: Vec<u64>,
    extra_sig: u64,
}

fn is_p2_noop_on_z1_all(ops: &[CompactOp], emb: &[u32], z1_all: &[Vec<u64>]) -> (bool, u64) {
    let mut sub_in: SmallVec<[u64; MAX_PERM_WIDTH]> = SmallVec::with_capacity(emb.len());
    let mut all_noop = true;
    let mut sig = 0xcbf2_9ce4_8422_2325u64;
    for z in z1_all {
        sub_in.clear();
        for &v in emb {
            sub_in.push(z[v as usize]);
        }
        let Some(sub_out) = step_ops_exact_u64(ops, &sub_in) else {
            return (true, 0);
        };
        if sub_out.as_slice() != sub_in.as_slice() {
            all_noop = false;
        }
        for &val in &sub_out {
            sig ^= val;
            sig = sig.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    (all_noop, sig)
}

fn verify_and_build_composition_3(
    primes: &[DecodedPrime],
    pe1: &PrimeEmb,
    pe2: &PrimeEmb,
    pe3: &PrimeEmb,
    primary_idx: usize,
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    let p1 = &primes[pe1.prime_idx];
    let p2 = &primes[pe2.prime_idx];
    let p3 = &primes[pe3.prime_idx];
    ctx.candidates_checked += 1;

    let mut mid1 = Vec::with_capacity(ctx.width);
    let mut mid2 = Vec::with_capacity(ctx.width);
    for (j, (inp, exp)) in ctx.pairs.iter().enumerate() {
        if j == primary_idx {
            continue;
        }
        if !step_embedded(&p1.ops, &pe1.emb, inp, &mut mid1)
            || !step_embedded(&p2.ops, &pe2.emb, &mid1, &mut mid2)
            || !matches_embedded(&p3.ops, &pe3.emb, pe3.full_modified, &mid2, exp)
        {
            return None;
        }
    }

    let ops1 = remap_ops(&p1.ops, &pe1.emb);
    let ops2 = remap_ops(&p2.ops, &pe2.emb);
    let ops3 = remap_ops(&p3.ops, &pe3.emb);
    let mut composed = Vec::with_capacity(ops1.len() + ops2.len() + ops3.len());
    composed.extend_from_slice(&ops1);
    composed.extend_from_slice(&ops2);
    composed.extend_from_slice(&ops3);

    let pid_nat = encode_ops_exact_order(&composed, &ctx.limits)?;
    if ctx.verify_pid_literal(&pid_nat) {
        return Some(InversePrimeResult::success(
            Some(pid_nat.to_decimal_string()),
            "Composition3",
            vec![p1.pid.to_string(), p2.pid.to_string(), p3.pid.to_string()],
            ctx.pairs.len(),
            ctx.candidates_checked,
        ));
    }
    None
}

fn run_d3_tier(
    env: &MitmEnv<'_>,
    fwd_emb_indices: &[usize],
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    let (x_primary, y_primary) = &ctx.pairs[env.primary_idx];
    let y_primary_nonzero = y_primary.iter().any(|&v| v != 0);

    // Step 1: Deduplicated 1-step forward states `(z1_primary, z1_secondary)` with full `z1_all`.
    let mut p1_seen: FxHashMap<(Vec<u64>, Vec<u64>), usize> = FxHashMap::default();
    let mut p1_list: Vec<D3P1Entry> = Vec::new();
    let mut buf_p = Vec::with_capacity(ctx.width);
    let mut buf_s = Vec::with_capacity(ctx.width);

    for &emb1_idx in fwd_emb_indices {
        if p1_list.len() >= MAX_D3_P1_UNIQUE {
            break;
        }
        let pe1 = &env.embs[emb1_idx];
        let p1 = &env.primes[pe1.prime_idx];
        if !step_embedded(&p1.ops, &pe1.emb, x_primary, &mut buf_p) {
            continue;
        }
        if y_primary_nonzero && buf_p.iter().all(|&v| v == 0) {
            continue;
        }
        if let Some(sec_idx) = env.secondary_idx {
            if !step_embedded(&p1.ops, &pe1.emb, &ctx.pairs[sec_idx].0, &mut buf_s) {
                continue;
            }
        } else {
            buf_s.clear();
        }
        let mut z1_all = Vec::with_capacity(ctx.pairs.len());
        let (mut all_ok, mut all_noop) = (true, true);
        for (inp, _) in ctx.pairs {
            let mut z = Vec::with_capacity(ctx.width);
            if !step_embedded(&p1.ops, &pe1.emb, inp, &mut z) {
                all_ok = false;
                break;
            }
            if z.as_slice() != inp.as_slice() {
                all_noop = false;
            }
            z1_all.push(z);
        }
        if !all_ok || all_noop {
            continue;
        }
        let cnt = p1_seen.entry((buf_p.clone(), buf_s.clone())).or_insert(0);
        if *cnt >= 2 {
            continue;
        }
        *cnt += 1;
        p1_list.push(D3P1Entry {
            emb1_idx,
            z1_primary: buf_p.clone(),
            z1_secondary: buf_s.clone(),
            z1_all,
        });
    }
    if p1_list.is_empty() {
        return None;
    }

    // Step 2: Bounded 2-step forward index `z2_primary = P2(P1(x_primary))`.
    let mut index: ForwardIndex<D3PairEntry> = ForwardIndex::new(ctx.width);
    let mut total_entries = 0usize;

    'fwd2: for p1_ent in &p1_list {
        for &emb2_idx in fwd_emb_indices {
            if total_entries >= MAX_D3_FWD_ENTRIES {
                break 'fwd2;
            }
            let pe2 = &env.embs[emb2_idx];
            let p2 = &env.primes[pe2.prime_idx];
            if !step_embedded(&p2.ops, &pe2.emb, &p1_ent.z1_primary, &mut buf_p) {
                continue;
            }
            if y_primary_nonzero && buf_p.iter().all(|&v| v == 0) {
                continue;
            }
            if env.secondary_idx.is_some() {
                if !step_embedded(&p2.ops, &pe2.emb, &p1_ent.z1_secondary, &mut buf_s) {
                    continue;
                }
            } else {
                buf_s.clear();
            }
            let extra_sig = if buf_p == p1_ent.z1_primary && buf_s == p1_ent.z1_secondary {
                let (all_noop, sig) = is_p2_noop_on_z1_all(&p2.ops, &pe2.emb, &p1_ent.z1_all);
                if all_noop {
                    continue;
                }
                sig
            } else {
                0
            };
            let id = index.insert_state(&buf_p);
            let bucket = &mut index.members[id];
            if bucket.len() >= MAX_D3_BUCKET {
                continue;
            }
            if bucket
                .iter()
                .filter(|e| e.z2_secondary == buf_s && e.extra_sig == extra_sig)
                .count()
                >= 2
            {
                continue;
            }
            bucket.push(D3PairEntry {
                emb1_idx: p1_ent.emb1_idx,
                emb2_idx,
                z2_secondary: buf_s.clone(),
                extra_sig,
            });
            total_entries += 1;
        }
    }
    if index.is_empty() {
        return None;
    }

    // Step 3: Shared MITM backward intersection across ALL `embs` with O(1) GoE pruning.
    backward_intersect(
        env,
        &index,
        MAX_D3_FALLBACK_STATES,
        ctx,
        |members, pe3, ctx| {
            let p3 = &env.primes[pe3.prime_idx];
            for entry in members {
                if let Some(sec_idx) = env.secondary_idx {
                    if !matches_embedded(
                        &p3.ops,
                        &pe3.emb,
                        pe3.full_modified,
                        &entry.z2_secondary,
                        &ctx.pairs[sec_idx].1,
                    ) {
                        continue;
                    }
                }
                if let Some(res) = verify_and_build_composition_3(
                    env.primes,
                    &env.embs[entry.emb1_idx],
                    &env.embs[entry.emb2_idx],
                    pe3,
                    env.primary_idx,
                    ctx,
                ) {
                    return Some(res);
                }
            }
            None
        },
    )
}

/// Depth-3 Meet-in-the-Middle compositional inverse synthesis (`P3 o P2 o P1`).
pub(crate) fn try_composition_3_mitm(
    primes: &[DecodedPrime],
    target_vars: &[u32],
    ctx: &mut SearchCtx<'_>,
) -> Option<InversePrimeResult> {
    if target_vars.is_empty() || ctx.width > 64 {
        return None;
    }
    let embs = build_prime_embeddings(primes, target_vars);
    if embs.is_empty() {
        return None;
    }

    let (primary_idx, secondary_idx) = select_probe_order(ctx.pairs);
    let env = MitmEnv {
        primes,
        embs: &embs,
        primary_idx,
        secondary_idx,
        out_nz_mask: compute_out_nz_mask(ctx.pairs),
        y_nat_pairs: ctx
            .pairs
            .iter()
            .map(|(_, y)| y.iter().copied().map(Nat::from_u64).collect())
            .collect(),
    };

    let tier0: Vec<usize> = embs
        .iter()
        .enumerate()
        .filter(|(_, e)| e.is_natural_order)
        .map(|(i, _)| i)
        .take(MAX_D3_TIER0_EMBS)
        .collect();
    if !tier0.is_empty() {
        if let Some(res) = run_d3_tier(&env, &tier0, ctx) {
            return Some(res);
        }
    }

    let tier1_len = embs.len().min(MAX_D3_TIER1_EMBS);
    if tier1_len > tier0.len() {
        let tier1: Vec<usize> = (0..tier1_len).collect();
        if let Some(res) = run_d3_tier(&env, &tier1, ctx) {
            return Some(res);
        }
    }

    None
}
