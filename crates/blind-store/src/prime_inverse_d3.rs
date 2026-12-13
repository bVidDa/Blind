//! Wave 66: Incremental Depth-3 Meet-in-the-Middle Compositional Inverse Synthesis (`P3 o P2 o P1`).
//!
//! Eliminates Tier 0 -> Tier 1 full-rebuild churn and per-entry heap allocations:
//! - Reuses `p1_list`, `p1_seen`, flat `p1_all_data`, `ForwardIndex<D3PairEntry>`, and flat
//!   `sec_data: Vec<u64>` across Tier 0 and Tier 1, expanding only the Tier-1 delta
//!   (`old_p1 x new_p2` + `new_p1 x all_p2`).
//! - Lazily caches `BackwardAction` + flat `pred_data: Vec<u64>` during Tier 0 and reuses them
//!   in Tier 1 with zero `inv_prog_concrete` / `Nat` recomputation, skipping Tier-0 entries that
//!   were already tested.
//! - Uses `step_ops_exact_u64_into` + stack `SmallVec<[u64; 8]>` scratch buffers everywhere.

use blind_bigint::Nat;
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::prime_atlas::step_ops_exact_u64_into;
use crate::prime_inverse::{
    encode_ops_exact_order, remap_ops, DecodedPrime, InversePrimeResult, OutputSlice, SearchCtx,
    MAX_PERM_WIDTH,
};
use crate::prime_inverse_mitm::{
    build_prime_embeddings, compute_backward_action, compute_out_nz_mask, hash_u64_slice,
    matches_embedded, probe_backward_action, select_probe_order, step_embedded, BackwardAction,
    ForwardIndex, MitmEnv, PrimeEmb,
};

const MAX_D3_TIER0_EMBS: usize = 256;
const MAX_D3_TIER1_EMBS: usize = 512;
const MAX_D3_P1_UNIQUE: usize = 512;
const MAX_D3_BUCKET: usize = 16;
const MAX_D3_FWD_ENTRIES: usize = 131_072;
const MAX_D3_FALLBACK_STATES: usize = 4_096;
const MAX_D3_PARTIAL_FALLBACK_STATES: usize = 32_768;

struct D3P1Entry {
    emb1_idx: u32,
    z1_primary: SmallVec<[u64; 8]>,
    z1_secondary: SmallVec<[u64; 8]>,
    z1_all_start: u32,
}

#[derive(Clone, Copy)]
struct D3PairEntry {
    emb1_idx: u32,
    emb2_idx: u32,
    sec_idx: u32,
    tier: u8,
    extra_sig: u64,
}

struct D3ForwardState {
    width: usize,
    n_pairs: usize,
    has_secondary: bool,
    y_primary_nonzero: bool,
    p1_seen: FxHashMap<u64, SmallVec<[(u32, u8); 2]>>,
    p1_list: Vec<D3P1Entry>,
    p1_all_data: Vec<u64>,
    index: ForwardIndex<D3PairEntry>,
    sec_data: Vec<u64>,
    total_entries: usize,
}

#[inline]
fn hash_p1_pair(a: &[u64], b: &[u64]) -> u64 {
    let ha = hash_u64_slice(a);
    let hb = hash_u64_slice(b);
    ha.rotate_left(17) ^ hb.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn is_p2_noop_on_z1_all(
    ops: &[CompactOp],
    emb: &[u32],
    z1_all_flat: &[u64],
    width: usize,
    n_pairs: usize,
) -> (bool, u64) {
    let mut sub_in: SmallVec<[u64; 8]> = SmallVec::with_capacity(emb.len());
    let mut sub_out: SmallVec<[u64; 8]> = SmallVec::new();
    let mut all_noop = true;
    let mut sig = 0xcbf2_9ce4_8422_2325u64;
    for p in 0..n_pairs {
        let z = &z1_all_flat[p * width..(p + 1) * width];
        sub_in.clear();
        for &v in emb {
            sub_in.push(z[v as usize]);
        }
        if !step_ops_exact_u64_into(ops, &sub_in, &mut sub_out) {
            return (true, 0);
        }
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

impl D3ForwardState {
    fn new(width: usize, n_pairs: usize, has_secondary: bool, y_primary_nonzero: bool) -> Self {
        Self {
            width,
            n_pairs,
            has_secondary,
            y_primary_nonzero,
            p1_seen: FxHashMap::with_capacity_and_hasher(256, Default::default()),
            p1_list: Vec::with_capacity(256),
            p1_all_data: Vec::with_capacity(256 * n_pairs * width),
            index: ForwardIndex::with_capacity(width, 4_096),
            sec_data: Vec::with_capacity(if has_secondary { 4_096 * width } else { 0 }),
            total_entries: 0,
        }
    }

    fn append_p1_range<O: OutputSlice>(
        &mut self,
        env: &MitmEnv<'_>,
        emb_range: std::ops::Range<usize>,
        ctx: &SearchCtx<'_, O>,
    ) {
        let x_primary = &ctx.pairs[env.primary_idx].0;
        let mut buf_p: SmallVec<[u64; 8]> = SmallVec::with_capacity(self.width);
        let mut buf_s: SmallVec<[u64; 8]> = SmallVec::with_capacity(self.width);
        let mut z_tmp: SmallVec<[u64; 8]> = SmallVec::with_capacity(self.width);
        let mut z1_all_tmp: Vec<u64> = Vec::with_capacity(self.n_pairs * self.width);

        for emb1_idx in emb_range {
            if self.p1_list.len() >= MAX_D3_P1_UNIQUE {
                break;
            }
            let pe1 = &env.embs[emb1_idx];
            let p1 = &env.primes[pe1.prime_idx];
            if !step_embedded(&p1.ops, &pe1.emb, x_primary, &mut buf_p) {
                continue;
            }
            if self.y_primary_nonzero && buf_p.iter().all(|&v| v == 0) {
                continue;
            }
            if let Some(sec_idx) = env.secondary_idx {
                if !step_embedded(&p1.ops, &pe1.emb, &ctx.pairs[sec_idx].0, &mut buf_s) {
                    continue;
                }
            } else {
                buf_s.clear();
            }

            let h = hash_p1_pair(&buf_p, &buf_s);
            if let Some(bucket) = self.p1_seen.get(&h) {
                if bucket.iter().any(|&(idx, cnt)| {
                    cnt >= 2
                        && self.p1_list[idx as usize].z1_primary == buf_p
                        && self.p1_list[idx as usize].z1_secondary == buf_s
                }) {
                    continue;
                }
            }

            z1_all_tmp.clear();
            let (mut all_ok, mut all_noop) = (true, true);
            for (inp, _) in ctx.pairs {
                if !step_embedded(&p1.ops, &pe1.emb, inp, &mut z_tmp) {
                    all_ok = false;
                    break;
                }
                if z_tmp.as_slice() != inp.as_slice() {
                    all_noop = false;
                }
                z1_all_tmp.extend_from_slice(&z_tmp);
            }
            if !all_ok || all_noop {
                continue;
            }

            let p1_idx = self.p1_list.len() as u32;
            let entry = self.p1_seen.entry(h).or_default();
            if let Some((_, cnt)) = entry.iter_mut().find(|&&mut (idx, _)| {
                self.p1_list[idx as usize].z1_primary == buf_p
                    && self.p1_list[idx as usize].z1_secondary == buf_s
            }) {
                *cnt += 1;
            } else {
                entry.push((p1_idx, 1));
            }

            let z1_all_start = self.p1_all_data.len() as u32;
            self.p1_all_data.extend_from_slice(&z1_all_tmp);
            self.p1_list.push(D3P1Entry {
                emb1_idx: emb1_idx as u32,
                z1_primary: buf_p.clone(),
                z1_secondary: buf_s.clone(),
                z1_all_start,
            });
        }
    }

    fn expand_pairs(
        &mut self,
        env: &MitmEnv<'_>,
        p1_range: std::ops::Range<usize>,
        p2_range: std::ops::Range<usize>,
        tier: u8,
    ) {
        if p1_range.is_empty() || p2_range.is_empty() || self.total_entries >= MAX_D3_FWD_ENTRIES {
            return;
        }
        let width = self.width;
        let n_pairs = self.n_pairs;
        let all_stride = n_pairs * width;
        let mut buf_p: SmallVec<[u64; 8]> = SmallVec::with_capacity(width);
        let mut buf_s: SmallVec<[u64; 8]> = SmallVec::with_capacity(width);

        'fwd2: for p1_i in p1_range {
            let emb1_idx = self.p1_list[p1_i].emb1_idx;
            let z1_all_start = self.p1_list[p1_i].z1_all_start as usize;
            for emb2_idx in p2_range.clone() {
                if self.total_entries >= MAX_D3_FWD_ENTRIES {
                    break 'fwd2;
                }
                let pe2 = &env.embs[emb2_idx];
                let p2 = &env.primes[pe2.prime_idx];
                let p1_ent = &self.p1_list[p1_i];
                if !step_embedded(&p2.ops, &pe2.emb, &p1_ent.z1_primary, &mut buf_p) {
                    continue;
                }
                if self.y_primary_nonzero && buf_p.iter().all(|&v| v == 0) {
                    continue;
                }
                let h = hash_u64_slice(&buf_p);
                let existing_id = self.index.lookup_with_hash(h, &buf_p);
                if let Some(id) = existing_id {
                    if self.index.members[id as usize].len() >= MAX_D3_BUCKET {
                        continue;
                    }
                }
                if self.has_secondary {
                    if !step_embedded(&p2.ops, &pe2.emb, &p1_ent.z1_secondary, &mut buf_s) {
                        continue;
                    }
                } else {
                    buf_s.clear();
                }
                let extra_sig = if buf_p == p1_ent.z1_primary && buf_s == p1_ent.z1_secondary {
                    let z1_all_flat = &self.p1_all_data[z1_all_start..z1_all_start + all_stride];
                    let (all_noop, sig) =
                        is_p2_noop_on_z1_all(&p2.ops, &pe2.emb, z1_all_flat, width, n_pairs);
                    if all_noop {
                        continue;
                    }
                    sig
                } else {
                    0
                };

                let id = match existing_id {
                    Some(id) => id as usize,
                    None => self.index.insert_new_with_hash(h, &buf_p) as usize,
                };
                let bucket = &mut self.index.members[id];
                if self.has_secondary {
                    let dup_count = bucket
                        .iter()
                        .filter(|e| {
                            e.extra_sig == extra_sig && {
                                let off = e.sec_idx as usize * width;
                                &self.sec_data[off..off + width] == buf_s.as_slice()
                            }
                        })
                        .count();
                    if dup_count >= 2 {
                        continue;
                    }
                    let sec_idx = (self.sec_data.len() / width) as u32;
                    self.sec_data.extend_from_slice(&buf_s);
                    bucket.push(D3PairEntry {
                        emb1_idx,
                        emb2_idx: emb2_idx as u32,
                        sec_idx,
                        tier,
                        extra_sig,
                    });
                } else {
                    if bucket.iter().filter(|e| e.extra_sig == extra_sig).count() >= 2 {
                        continue;
                    }
                    bucket.push(D3PairEntry {
                        emb1_idx,
                        emb2_idx: emb2_idx as u32,
                        sec_idx: 0,
                        tier,
                        extra_sig,
                    });
                }
                self.total_entries += 1;
            }
        }
    }
}

fn verify_and_build_composition_3<O: OutputSlice>(
    primes: &[DecodedPrime],
    pe1: &PrimeEmb,
    pe2: &PrimeEmb,
    pe3: &PrimeEmb,
    primary_idx: usize,
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    let p1 = &primes[pe1.prime_idx];
    let p2 = &primes[pe2.prime_idx];
    let p3 = &primes[pe3.prime_idx];
    ctx.candidates_checked += 1;

    let mut mid1: SmallVec<[u64; 8]> = SmallVec::with_capacity(ctx.width);
    let mut mid2: SmallVec<[u64; 8]> = SmallVec::with_capacity(ctx.width);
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

fn run_d3_backward<O: OutputSlice>(
    env: &MitmEnv<'_>,
    state: &D3ForwardState,
    min_tier: u8,
    cached_actions: &mut Vec<BackwardAction>,
    pred_data: &mut Vec<u64>,
    ctx: &mut SearchCtx<'_, O>,
) -> Option<InversePrimeResult> {
    let width = state.width;
    let sec_data = &state.sec_data;
    let mut on_hit = |members: &[D3PairEntry], pe3: &PrimeEmb, ctx: &mut SearchCtx<'_, O>| {
        let p3 = &env.primes[pe3.prime_idx];
        for entry in members {
            if entry.tier < min_tier {
                continue;
            }
            if let Some(sec_idx) = env.secondary_idx {
                let off = entry.sec_idx as usize * width;
                if !matches_embedded(
                    &p3.ops,
                    &pe3.emb,
                    pe3.full_modified,
                    &sec_data[off..off + width],
                    &ctx.pairs[sec_idx].1,
                ) {
                    continue;
                }
            }
            if let Some(res) = verify_and_build_composition_3(
                env.primes,
                &env.embs[entry.emb1_idx as usize],
                &env.embs[entry.emb2_idx as usize],
                pe3,
                env.primary_idx,
                ctx,
            ) {
                return Some(res);
            }
        }
        None
    };

    if cached_actions.is_empty() {
        cached_actions.reserve(env.embs.len());
        let mut y_sub_buf: SmallVec<[Nat; MAX_PERM_WIDTH]> = SmallVec::new();
        let mut z_buf: SmallVec<[u64; 8]> = SmallVec::with_capacity(width);
        for pe_out in env.embs {
            let action =
                compute_backward_action(env, pe_out, ctx, &mut y_sub_buf, &mut z_buf, pred_data);
            cached_actions.push(action);
            if let Some(res) = probe_backward_action(
                env,
                pe_out,
                action,
                pred_data,
                &state.index,
                MAX_D3_FALLBACK_STATES,
                MAX_D3_PARTIAL_FALLBACK_STATES,
                ctx,
                &mut on_hit,
            ) {
                return Some(res);
            }
        }
    } else {
        for (pe_out, &action) in env.embs.iter().zip(cached_actions.iter()) {
            if let Some(res) = probe_backward_action(
                env,
                pe_out,
                action,
                pred_data,
                &state.index,
                MAX_D3_FALLBACK_STATES,
                MAX_D3_PARTIAL_FALLBACK_STATES,
                ctx,
                &mut on_hit,
            ) {
                return Some(res);
            }
        }
    }
    None
}

/// Depth-3 Meet-in-the-Middle compositional inverse synthesis (`P3 o P2 o P1`).
pub(crate) fn try_composition_3_mitm<O: OutputSlice>(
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
    let y_primary_nonzero = ctx.pairs[primary_idx].1.any_nonzero();
    let env = MitmEnv {
        primes,
        embs: &embs,
        primary_idx,
        secondary_idx,
        out_nz_mask: compute_out_nz_mask(ctx.pairs),
    };

    // `embs` is sorted with all `is_natural_order == true` items first.
    let nat_count = embs.iter().take_while(|e| e.is_natural_order).count();
    let tier0_len = nat_count.min(MAX_D3_TIER0_EMBS);
    let tier1_len = embs.len().min(MAX_D3_TIER1_EMBS);

    let mut state = D3ForwardState::new(
        ctx.width,
        ctx.pairs.len(),
        secondary_idx.is_some(),
        y_primary_nonzero,
    );
    let mut cached_actions: Vec<BackwardAction> = Vec::new();
    let mut pred_data: Vec<u64> = Vec::new();

    if tier0_len > 0 {
        state.append_p1_range(&env, 0..tier0_len, ctx);
        let p1_len = state.p1_list.len();
        if p1_len > 0 {
            state.expand_pairs(&env, 0..p1_len, 0..tier0_len, 0);
            if !state.index.is_empty() {
                if let Some(res) =
                    run_d3_backward(&env, &state, 0, &mut cached_actions, &mut pred_data, ctx)
                {
                    return Some(res);
                }
            }
        }
    }

    if tier1_len > tier0_len {
        let old_p1_len = state.p1_list.len();
        let old_entries = state.total_entries;
        state.append_p1_range(&env, tier0_len..tier1_len, ctx);
        let new_p1_len = state.p1_list.len();
        if new_p1_len > 0 {
            // Incremental delta: `old_p1 x new_p2` + `new_p1 x all_p2`.
            state.expand_pairs(&env, 0..old_p1_len, tier0_len..tier1_len, 1);
            state.expand_pairs(&env, old_p1_len..new_p1_len, 0..tier1_len, 1);
            if state.total_entries > old_entries && !state.index.is_empty() {
                if let Some(res) =
                    run_d3_backward(&env, &state, 1, &mut cached_actions, &mut pred_data, ctx)
                {
                    return Some(res);
                }
            }
        }
    }

    None
}
