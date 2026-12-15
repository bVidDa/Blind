//! Wide `u128` `GF(2)` LNS Parity Engine (`cols 49..=128`: XZL, Peel+Paar, Multi-Cone LNS).

mod commute;
mod paar;
mod rewrite43;

use rustc_hash::{FxHashMap, FxHashSet};

use super::gf2_lns_par::{accept_wide, is_better_wide, par_eval_indexed};
use super::gf2_opt::Gf2SynthOptions;
use super::gf2_rewrite_v3::{
    global_pair_cancel_wide, neutral_basis_kick_wide, optimize_gf2_wide_v3,
    transpose_gf2_guided_wide, DescBitset, Gf2RewriteV3Options,
};
use super::gf2_struct::seed_structured_gf2;
use super::gf2_wide::{compact_gf2_circuit_wide, Gf2CircuitWide, Gf2OutputWide, Gf2XorOpWide};
use super::gf2_window_sat::window_sat_reduce_wide;
use super::gf2_xor::SplitMix64;

pub(crate) use commute::xzl_commute_search_wide;
pub(crate) use paar::twosided_peel_bp_wide;
pub(crate) use rewrite43::wide_4_to_3_pass;

fn parse_matrix_u128(matrix: &[Vec<u8>]) -> (usize, Vec<u128>) {
    let cols = matrix.first().map_or(0, Vec::len);
    let masks = matrix
        .iter()
        .map(|row| {
            row.iter().enumerate().fold(
                0u128,
                |m, (c, &b)| if b == 1 { m | (1u128 << c) } else { m },
            )
        })
        .collect();
    (cols, masks)
}

fn finalize_wide(
    rows: usize,
    cols: usize,
    row_masks: &[u128],
    ops: Vec<Gf2XorOpWide>,
) -> Gf2CircuitWide {
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    for j in 0..cols {
        mask_to_reg.insert(1u128 << j, j);
    }
    for op in &ops {
        mask_to_reg.entry(op.mask).or_insert(op.dst);
    }
    let output_map = row_masks
        .iter()
        .map(|&target_mask| Gf2OutputWide {
            target_mask,
            reg: if target_mask == 0 {
                None
            } else {
                mask_to_reg.get(&target_mask).copied()
            },
        })
        .collect();
    let xor_count = ops.len();
    compact_gf2_circuit_wide(&Gf2CircuitWide {
        rows,
        cols,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

/// Absorbs all targets in `rem` that are 0 or 1 XOR gate away from `basis` (obeying `max_depth`).
fn mitm_absorb_wide(
    basis: &mut Vec<u128>,
    depths: &mut Vec<usize>,
    in_basis: &mut FxHashMap<u128, usize>,
    rem: &mut Vec<u128>,
    ops: &mut Vec<Gf2XorOpWide>,
    max_depth: Option<usize>,
) {
    loop {
        let mut prog = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if let Some(&r) = in_basis.get(&t) {
                if max_depth.is_none_or(|md| depths[r] <= md) {
                    rem.swap_remove(i);
                    prog = true;
                    continue;
                }
            }
            let mut best_pair: Option<(usize, usize, usize)> = None;
            for (u, &bu) in basis.iter().enumerate() {
                if max_depth.is_some_and(|md| depths[u] >= md) {
                    continue;
                }
                if let Some(&v) = in_basis.get(&(t ^ bu)) {
                    if u < v && max_depth.is_none_or(|md| depths[v] < md) {
                        let nd = 1 + depths[u].max(depths[v]);
                        if max_depth.is_none_or(|md| nd <= md)
                            && best_pair.is_none_or(|bp| nd < bp.2)
                        {
                            best_pair = Some((u, v, nd));
                            if max_depth.is_none() {
                                break;
                            }
                        }
                    }
                }
            }
            if let Some((u, v, nd)) = best_pair {
                let dst = basis.len();
                ops.push(Gf2XorOpWide {
                    dst,
                    lhs: u,
                    rhs: v,
                    mask: t,
                });
                basis.push(t);
                depths.push(nd);
                in_basis.entry(t).or_insert(dst);
                rem.swap_remove(i);
                prog = true;
            } else {
                i += 1;
            }
        }
        if !prog {
            break;
        }
    }
}

/// Finds a 1-gate pair `(u, v)` producing `z = basis[u] ^ basis[v]` within `depth_cap`.
fn find_wide_pair(
    basis: &[u128],
    depths: &[usize],
    in_basis: &FxHashMap<u128, usize>,
    z: u128,
    depth_cap: Option<usize>,
) -> Option<(usize, usize, usize)> {
    for (u, &bu) in basis.iter().enumerate() {
        if depth_cap.is_some_and(|dc| depths[u] >= dc) {
            continue;
        }
        if let Some(&v) = in_basis.get(&(z ^ bu)) {
            if u < v {
                let nd = 1 + depths[u].max(depths[v]);
                if depth_cap.is_none_or(|dc| nd <= dc) {
                    return Some((u, v, nd));
                }
            }
        }
    }
    None
}

/// Re-synthesizes remaining wide `u128` targets from a kept prefix using:
/// 1. Exact 0/1-gate MITM absorption (`mitm_absorb_wide`),
/// 2. Frequency-weighted shared-temp discovery (`z = t ^ b` shared by `>= 2` targets),
/// 3. Exact 2-gate MITM completion (`t = (u ^ v) ^ a`) or greedy min-weight XOR reduction.
#[allow(clippy::too_many_arguments)]
fn resynth_wide_from_prefix(
    best: &Gf2CircuitWide,
    row_masks: &[u128],
    targets: &[u128],
    rem: &[bool],
    max_depth: Option<usize>,
    seed: u64,
) -> Option<Gf2CircuitWide> {
    let (n, k) = (best.cols, best.ops.len());
    let total = n + k;
    let removed_cnt = rem[n..].iter().filter(|&&b| b).count();
    if removed_cnt < 2 || removed_cnt > (k * 2) / 3 {
        return None;
    }
    let mut remap: Vec<usize> = (0..total).collect();
    let mut basis: Vec<u128> = (0..n).map(|j| 1u128 << j).collect();
    let mut depths: Vec<usize> = vec![0usize; n];
    let mut in_basis: FxHashMap<u128, usize> =
        basis.iter().enumerate().map(|(j, &m)| (m, j)).collect();
    let mut ops: Vec<Gf2XorOpWide> = Vec::with_capacity(k);

    for op in &best.ops {
        if rem[op.dst] {
            continue;
        }
        let (a, b) = (remap[op.lhs], remap[op.rhs]);
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        let dst = basis.len();
        let nd = 1 + depths[lhs].max(depths[rhs]);
        ops.push(Gf2XorOpWide {
            dst,
            lhs,
            rhs,
            mask: op.mask,
        });
        basis.push(op.mask);
        depths.push(nd);
        in_basis.entry(op.mask).or_insert(dst);
        remap[op.dst] = dst;
    }

    let mut rem_targets: Vec<u128> = targets
        .iter()
        .copied()
        .filter(|t| !in_basis.contains_key(t))
        .collect();
    let budget = best.xor_count;
    let mut rng = SplitMix64::new(seed);
    let temp_cap = max_depth.map(|md| md.saturating_sub(1));

    while !rem_targets.is_empty() {
        mitm_absorb_wide(
            &mut basis,
            &mut depths,
            &mut in_basis,
            &mut rem_targets,
            &mut ops,
            max_depth,
        );
        if rem_targets.is_empty() {
            break;
        }
        if ops.len() + rem_targets.len() >= budget {
            return None;
        }

        // Strategy 1: Frequency-weighted shared-temp discovery (`z = t ^ b` shared across targets).
        let mut freq: FxHashMap<u128, u32> = FxHashMap::default();
        if rem_targets.len() <= 24 {
            for &t in &rem_targets {
                for (u, &bu) in basis.iter().enumerate() {
                    if max_depth.is_some_and(|md| depths[u] >= md) {
                        continue;
                    }
                    let z = t ^ bu;
                    if z != 0 && !in_basis.contains_key(&z) {
                        *freq.entry(z).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut shared: Vec<(u32, u128)> = freq
            .into_iter()
            .filter(|&(_, cnt)| cnt >= 2)
            .map(|(z, cnt)| (cnt, z))
            .collect();
        shared.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let mut picked: Option<(usize, usize, u128, usize)> = None;
        for &(_, z) in shared.iter().take(64) {
            if let Some((u, v, nd)) = find_wide_pair(&basis, &depths, &in_basis, z, temp_cap) {
                picked = Some((u, v, z, nd));
                break;
            }
        }

        // Strategy 2: If no shared temp is 1-XOR away, pick a 2-gate completion for a target
        // (preferring the target with fewest remaining 1s / randomized tie-break).
        if picked.is_none() {
            let t_idx = (rng.next_u64() as usize) % rem_targets.len();
            let t = rem_targets[t_idx];
            let mut best_2: Option<(u32, usize, usize, u128, usize)> = None;
            for (a, &ba) in basis.iter().enumerate() {
                if max_depth.is_some_and(|md| depths[a] >= md) {
                    continue;
                }
                let z = t ^ ba;
                if let Some((u, v, nd)) = find_wide_pair(&basis, &depths, &in_basis, z, temp_cap) {
                    if u != a && v != a {
                        let w = z.count_ones();
                        if best_2.is_none_or(|b2| w < b2.0) {
                            best_2 = Some((w, u, v, z, nd));
                            break;
                        }
                    }
                }
            }
            if let Some((_, u, v, z, nd)) = best_2 {
                picked = Some((u, v, z, nd));
            }
        }

        // Strategy 3: Greedy min-residual reduction against `basis` (adds best reducing pair).
        if picked.is_none() {
            let mut best_step: Option<(u32, usize, usize, u128, usize)> = None;
            let sample_t = rem_targets.len().min(6);
            for &t in rem_targets.iter().take(sample_t) {
                let mut cur_m = t;
                let mut best_b = None;
                let mut best_w = cur_m.count_ones();
                for (u, &bu) in basis.iter().enumerate() {
                    if max_depth.is_some_and(|md| depths[u] >= md) {
                        continue;
                    }
                    let w = (cur_m ^ bu).count_ones();
                    if w < best_w {
                        best_w = w;
                        best_b = Some(u);
                    }
                }
                if let Some(u) = best_b {
                    cur_m ^= basis[u];
                    for (v, &bv) in basis.iter().enumerate() {
                        if v == u || max_depth.is_some_and(|md| depths[v] >= md) {
                            continue;
                        }
                        let nw = (cur_m ^ bv).count_ones();
                        let z = basis[u] ^ bv;
                        let nd = 1 + depths[u].max(depths[v]);
                        if z != 0
                            && !in_basis.contains_key(&z)
                            && temp_cap.is_none_or(|dc| nd <= dc)
                            && best_step.is_none_or(|bs| nw < bs.0)
                        {
                            let (lhs, rhs) = if u < v { (u, v) } else { (v, u) };
                            best_step = Some((nw, lhs, rhs, z, nd));
                        }
                    }
                }
            }
            if let Some((_, u, v, z, nd)) = best_step {
                picked = Some((u, v, z, nd));
            }
        }

        let (u, v, z, nd) = picked?;
        let dst = basis.len();
        ops.push(Gf2XorOpWide {
            dst,
            lhs: u,
            rhs: v,
            mask: z,
        });
        basis.push(z);
        depths.push(nd);
        in_basis.entry(z).or_insert(dst);
    }

    if ops.len() >= best.xor_count {
        return None;
    }
    let raw = finalize_wide(best.rows, n, row_masks, ops);
    if max_depth.is_some_and(|md| raw.max_depth() > md) {
        return None;
    }
    let cand = global_pair_cancel_wide(&raw, max_depth);
    (cand.xor_count < best.xor_count && max_depth.is_none_or(|md| cand.max_depth() <= md))
        .then_some(cand)
}

/// Deterministic parallel Multi-Cone & Output-Subset Rip-Up LNS in `u128` (`cols <= 128`).
pub(crate) fn multi_cone_lns_wide(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
    seed: u64,
    num_probes: usize,
    parallel: bool,
) -> Gf2CircuitWide {
    if circuit.cols == 0 || circuit.xor_count <= 8 || circuit.rows > 128 {
        return circuit.clone();
    }
    let row_masks: Vec<u128> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let mut tset = FxHashSet::default();
    let mut targets = Vec::new();
    for &m in &row_masks {
        if m != 0 && m.count_ones() > 1 && tset.insert(m) {
            targets.push(m);
        }
    }
    targets.sort_unstable();
    if targets.is_empty() {
        return circuit.clone();
    }

    let mut best = circuit.clone();
    let mut rng = SplitMix64::new(seed);
    let mut remaining = num_probes;

    while remaining > 0 {
        let (n, k) = (best.cols, best.ops.len());
        let total = n + k;
        let op_pairs: Vec<(usize, usize)> = best.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);

        // Pre-filter gates whose transitive cone size is in `2..=28` (so probes never waste work
        // ripping 1-gate leaves or 200-gate roots!).
        let valid_gates: Vec<usize> = (0..k)
            .filter(|&g| {
                let cnt = (n..total).filter(|&v| desc.is_desc(v, n + g)).count();
                (2..=28).contains(&cnt)
            })
            .collect();
        let out_regs: Vec<usize> = best
            .output_map
            .iter()
            .filter_map(|o| o.reg.filter(|&r| r >= n))
            .collect();

        let batch = remaining.min(24);
        let mut tasks: Vec<(Vec<bool>, u64)> = Vec::with_capacity(batch);
        for ti in 0..batch {
            let pseed = rng.next_u64();
            let mut rem = vec![false; total];
            match ti % 4 {
                0 if !valid_gates.is_empty() => {
                    let g = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g) {
                            *slot = true;
                        }
                    }
                }
                1 if valid_gates.len() >= 2 => {
                    let g1 = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    let g2 = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g1) || desc.is_desc(v, n + g2) {
                            *slot = true;
                        }
                    }
                }
                2 if valid_gates.len() >= 3 => {
                    let g1 = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    let g2 = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    let g3 = valid_gates[(rng.next_u64() as usize) % valid_gates.len()];
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g1)
                            || desc.is_desc(v, n + g2)
                            || desc.is_desc(v, n + g3)
                        {
                            *slot = true;
                        }
                    }
                }
                _ => {
                    if !out_regs.is_empty() {
                        let drop_n = 2 + (ti % 5);
                        let keep_cnt = out_regs.len().saturating_sub(drop_n).max(1);
                        let mut keep_out = vec![false; total];
                        let offset = (rng.next_u64() as usize) % out_regs.len();
                        for s in 0..keep_cnt {
                            keep_out[out_regs[(offset + s) % out_regs.len()]] = true;
                        }
                        for op in best.ops.iter().rev() {
                            if keep_out[op.dst] {
                                keep_out[op.lhs] = true;
                                keep_out[op.rhs] = true;
                            }
                        }
                        for v in n..total {
                            if !keep_out[v] {
                                rem[v] = true;
                            }
                        }
                    }
                }
            }
            tasks.push((rem, pseed));
        }
        remaining -= batch;

        let res = par_eval_indexed(tasks.len(), parallel && tasks.len() >= 2, |ti| {
            let (ref rem, pseed) = tasks[ti];
            resynth_wide_from_prefix(&best, &row_masks, &targets, rem, max_depth, pseed)
        });
        let mut improved: Option<Gf2CircuitWide> = None;
        for c in res.into_iter().flatten() {
            if c.xor_count < best.xor_count
                && max_depth.is_none_or(|md| c.max_depth() <= md)
                && improved.as_ref().is_none_or(|b| is_better_wide(&c, b))
            {
                improved = Some(c);
            }
        }
        if let Some(next_b) = improved {
            best = next_b;
        }
    }
    best
}

/// Wide `u128` v3 synthesis booster (`cols 49..=128`, e.g. Whirlpool 64x64 & Khazad 64x64):
/// combines 6-dual `xzl_commute_search_wide`, `twosided_peel_bp_wide` beam, and parallel
/// `optimize_gf2_wide_v3` + `multi_cone_lns_wide` on the diverse top-K pool.
pub(crate) fn synthesize_wide_v3_boost(
    matrix: &[Vec<u8>],
    base_wide: Gf2CircuitWide,
    opts: Gf2SynthOptions,
) -> Gf2CircuitWide {
    let rows = matrix.len();
    let (cols, row_masks) = parse_matrix_u128(matrix);
    let mut pool: Vec<Gf2CircuitWide> = vec![base_wide];
    // Inject verified algebraic structural seeds (GF(2^8) Horner, input-xtime, Hadamard-Karatsuba).
    pool.extend(seed_structured_gf2(matrix, opts));

    let fast_budget = opts.num_trials < 12;
    if opts.max_depth.is_none() && rows == cols && (49..=128).contains(&cols) {
        let xzl_trials = if fast_budget {
            opts.num_trials.max(2)
        } else if cols <= 64 {
            opts.num_trials.clamp(24, 64)
        } else {
            opts.num_trials.clamp(4, 12)
        };
        pool.extend(xzl_commute_search_wide(
            cols,
            &row_masks,
            xzl_trials,
            opts.seed,
            opts.parallel,
        ));
        if cols <= 80 {
            let peel_trials = if fast_budget {
                opts.num_trials.max(2)
            } else {
                opts.num_trials.clamp(24, 64)
            };
            let max_p = if fast_budget { 2 } else { 10 };
            pool.extend(twosided_peel_bp_wide(
                cols,
                &row_masks,
                peel_trials,
                max_p,
                opts.seed ^ 0x6464_BEEF_1234_5678,
                opts.parallel,
            ));
        }
    }
    // Keep best unique seeds deterministically so structured seeds are never truncated away.
    let mut indexed_pool: Vec<(usize, Gf2CircuitWide)> = pool.into_iter().enumerate().collect();
    indexed_pool.sort_by_key(|(idx, c)| (c.xor_count, c.max_depth(), *idx));
    let tiny_budget = opts.num_trials <= 4;
    let keep_n = if tiny_budget {
        2
    } else if fast_budget {
        3
    } else {
        6
    };
    let pool: Vec<Gf2CircuitWide> = indexed_pool
        .into_iter()
        .take(keep_n)
        .map(|(_, c)| c)
        .collect();

    let opt_pool = par_eval_indexed(pool.len(), opts.parallel && pool.len() >= 2, |pi| {
        let p0 = wide_4_to_3_pass(&pool[pi], opts.max_depth);
        optimize_gf2_wide_v3(
            &p0,
            Gf2RewriteV3Options {
                max_depth: opts.max_depth,
                seed: opts
                    .seed
                    .wrapping_add(((pi + 1) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                parallel: false,
                max_rounds: if tiny_budget {
                    1
                } else if fast_budget {
                    if cols <= 64 {
                        3
                    } else {
                        1
                    }
                } else {
                    3
                },
                ripup_probes: if tiny_budget {
                    8
                } else if fast_budget {
                    if cols <= 64 {
                        24
                    } else {
                        8
                    }
                } else if cols <= 80 {
                    48
                } else {
                    24
                },
            },
        )
    });
    let mut best: Option<Gf2CircuitWide> = None;
    let mut best_n = usize::MAX;
    for c in opt_pool {
        accept_wide(c, opts.max_depth, &mut best, &mut best_n);
    }
    let mut winner = wide_4_to_3_pass(&best.expect("wide pool non-empty"), opts.max_depth);
    let sat_w = window_sat_reduce_wide(&winner, opts.max_depth, opts.parallel);
    if opts.max_depth.is_none_or(|md| sat_w.max_depth() <= md) && is_better_wide(&sat_w, &winner) {
        winner = wide_4_to_3_pass(&sat_w, opts.max_depth);
    }
    if opts.try_transpose
        && rows <= 128
        && cols <= 128
        && opts.max_depth.is_none()
        && (!fast_budget || (cols <= 64 && !tiny_budget))
    {
        let outer_rounds = if fast_budget { 2 } else { 4 };
        let lns_probes = if fast_budget { 16 } else { 96 };
        for r in 0..outer_rounds {
            let before = winner.xor_count;
            let rseed = opts.seed ^ (0xA5A5_1234u64.wrapping_mul((r + 1) as u64));
            if !fast_budget {
                let p_lns = wide_4_to_3_pass(
                    &multi_cone_lns_wide(&winner, None, rseed, lns_probes, opts.parallel),
                    None,
                );
                if is_better_wide(&p_lns, &winner) {
                    winner = p_lns;
                }
            }
            // Parallel neutral basis kicks + algebraic 4->3 + fast window MITM + guided Tellegen ping-pong!
            let n_kicks = if fast_budget { 4 } else { 8 };
            let kicks = par_eval_indexed(n_kicks, opts.parallel, |ki| {
                let kseed = rseed ^ (0xBF58_476D_1CE4_E5B9u64.wrapping_mul((ki + 1) as u64));
                let kicked = neutral_basis_kick_wide(&winner, kseed, 4 + (ki % 5));
                let mut opt = wide_4_to_3_pass(&kicked, None);
                if cols <= 64 {
                    opt = optimize_gf2_wide_v3(
                        &opt,
                        Gf2RewriteV3Options {
                            max_depth: None,
                            seed: kseed ^ 0x3333,
                            parallel: false,
                            max_rounds: 1,
                            ripup_probes: 0,
                        },
                    );
                } else if ki < 4 {
                    opt = wide_4_to_3_pass(
                        &multi_cone_lns_wide(&opt, None, kseed ^ 0x3333, 24, false),
                        None,
                    );
                }
                let mut dual = wide_4_to_3_pass(&transpose_gf2_guided_wide(&opt, ki as u64), None);
                if cols <= 64 {
                    dual = optimize_gf2_wide_v3(
                        &dual,
                        Gf2RewriteV3Options {
                            max_depth: None,
                            seed: kseed ^ 0x7777,
                            parallel: false,
                            max_rounds: 1,
                            ripup_probes: 0,
                        },
                    );
                }
                let back = wide_4_to_3_pass(&transpose_gf2_guided_wide(&dual, 0), None);
                if is_better_wide(&back, &opt) {
                    back
                } else {
                    opt
                }
            });
            for c in kicks {
                if is_better_wide(&c, &winner) {
                    winner = c;
                }
            }
            if !fast_budget {
                let dual = wide_4_to_3_pass(&transpose_gf2_guided_wide(&winner, r as u64), None);
                let d_lns = wide_4_to_3_pass(
                    &multi_cone_lns_wide(&dual, None, rseed ^ 0xDEAD, lns_probes, opts.parallel),
                    None,
                );
                let back = wide_4_to_3_pass(&transpose_gf2_guided_wide(&d_lns, 0), None);
                if is_better_wide(&back, &winner) {
                    winner = back;
                }
            }
            if winner.xor_count == before {
                break;
            }
        }
    }
    let sat_final = window_sat_reduce_wide(&winner, opts.max_depth, opts.parallel);
    if opts.max_depth.is_none_or(|md| sat_final.max_depth() <= md)
        && is_better_wide(&sat_final, &winner)
    {
        winner = wide_4_to_3_pass(&sat_final, opts.max_depth);
    }
    winner
}
