//! Wave 51 `GF(2)` XOR Circuit Record Hunter (`cols <= 64`).
//!
//! Combines four orthogonal, zero-float, exact-verified optimization engines:
//! 1. **Exact DAG Transposition Duality** ([`transpose_gf2_circuit`], Tellegen's Theorem).
//! 2. **Xiang–Zeng–Lin (CRYPTO 2020) 4-Dual Lookahead + Beam Cancellation** ([`xzl_synthesize`]).
//! 3. **Exact Kraft-Inequality Depth-Bounded Boyar-Peralta** ([`run_bp_depth_bounded`]).
//! 4. **Multi-Start Parallel RNBP / Tan-Peyrin A1 & A2 + Local Post-Optimization**
//!    ([`optimize_gf2_circuit`]: compaction, fanout-1/2 rewriting, transposition ping-pong,
//!    exact MITM cone reduction, and bidirectional Cone-Deletion LNS).

use std::sync::atomic::{AtomicUsize, Ordering};

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use super::gf2_depth::run_paar_bp_trial;
use super::gf2_lns_par::{accept_circuit, optimize_gf2_circuit_par, par_eval_indexed};
use super::gf2_xor::{
    exact_gf2_idfs, finalize_gf2_circuit, parse_matrix, run_bp_general,
    run_bp_incremental_64_capped,
};
use super::gf2_xzl::{
    build_circuit_from_xzl, extract_unique_targets, finish_peeled_with_bp, invert_gf2_matrix,
    run_peel_bp_trial, run_xzl_beam, run_xzl_raw, transpose_row_masks, xzl_algorithm2_improve,
};
use super::{Gf2Circuit, Gf2Output, Gf2XorOp};

pub use super::gf2_depth::run_bp_depth_bounded;
pub use super::gf2_rewrite_v3::{
    optimize_gf2_circuit_v3, optimize_gf2_wide_v3, synthesize_gf2_v3, Gf2RewriteV3Options,
};
pub use super::gf2_xzl::xzl_synthesize;

/// Configuration options for [`super::synthesize_gf2_xor_v2`] and [`synthesize_gf2_xor_opt`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Gf2SynthOptions {
    pub exact_limit: Option<usize>,
    pub max_depth: Option<usize>,
    pub num_trials: usize,
    pub try_transpose: bool,
    pub local_opt: bool,
    pub seed: u64,
    pub parallel: bool,
}

impl Default for Gf2SynthOptions {
    fn default() -> Self {
        Self {
            exact_limit: None,
            max_depth: None,
            num_trials: 48,
            try_transpose: true,
            local_opt: true,
            seed: 0x1234_5678_9ABC_DEF0,
            parallel: true,
        }
    }
}

impl Gf2SynthOptions {
    /// A depth-d circuit of two-input XORs can depend on at most 2^d inputs per output.
    /// Check the binary matrix before entering the narrow or wide synthesis kernels.
    pub fn validate_depth(&self, matrix: &[Vec<u8>]) -> Result<(), String> {
        let Some(depth) = self.max_depth.filter(|&d| d < usize::BITS as usize) else {
            return Ok(());
        };
        let cap = 1usize << depth;
        for (r, row) in matrix.iter().enumerate() {
            if row.len() > cap {
                let weight = row.iter().filter(|&&b| b == 1).count();
                if weight > cap {
                    return Err(format!(
                        "row {r} has weight {weight} > 2^{depth}: impossible within max_depth={depth}"
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Transposes a binary matrix `M` (`rows x cols`) into `M^T` (`cols x rows`).
pub fn transpose_matrix(matrix: &[Vec<u8>]) -> Vec<Vec<u8>> {
    if matrix.is_empty() {
        return Vec::new();
    }
    let (rows, cols) = (matrix.len(), matrix[0].len());
    let mut out = vec![vec![0u8; rows]; cols];
    for (r, row) in matrix.iter().enumerate() {
        for (c, &bit) in row.iter().enumerate() {
            out[c][r] = bit;
        }
    }
    out
}

/// Exact DAG Transposition Duality (Tellegen's Theorem) over `GF(2)`.
pub fn transpose_gf2_circuit(circuit: &Gf2Circuit) -> Gf2Circuit {
    let (m, n) = (circuit.rows, circuit.cols);
    assert!(
        m <= 64 && n <= 64,
        "transpose_gf2_circuit requires rows, cols <= 64"
    );

    let total_nodes = n + circuit.ops.len();
    let mut incoming: Vec<Vec<usize>> = vec![Vec::new(); total_nodes];
    for (r, out) in circuit.output_map.iter().enumerate() {
        if let Some(reg) = out.reg {
            incoming[reg].push(r);
        }
    }

    let mut trans_regs: Vec<u64> = Vec::with_capacity(m + circuit.ops.len() + 8);
    let mut trans_depth: Vec<usize> = Vec::with_capacity(m + circuit.ops.len() + 8);
    let mut mask_to_reg: FxHashMap<u64, usize> = FxHashMap::default();
    for r in 0..m {
        let mask = 1u64 << r;
        trans_regs.push(mask);
        trans_depth.push(0);
        mask_to_reg.insert(mask, r);
    }

    let mut trans_ops: Vec<Gf2XorOp> = Vec::with_capacity(circuit.ops.len());
    let mut out_regs: Vec<Option<usize>> = vec![None; n];

    for v in (0..total_nodes).rev() {
        let mut sorted = std::mem::take(&mut incoming[v]);
        sorted.sort_unstable();
        let mut terms: Vec<usize> = Vec::with_capacity(sorted.len());
        let mut i = 0;
        while i < sorted.len() {
            if i + 1 < sorted.len() && sorted[i] == sorted[i + 1] {
                i += 2;
            } else {
                terms.push(sorted[i]);
                i += 1;
            }
        }

        while terms.len() >= 2 {
            let pop_min = |ts: &mut Vec<usize>, depths: &[usize]| {
                let mut best = 0;
                for k in 1..ts.len() {
                    if (depths[ts[k]], ts[k]) < (depths[ts[best]], ts[best]) {
                        best = k;
                    }
                }
                ts.swap_remove(best)
            };
            let a = pop_min(&mut terms, &trans_depth);
            let b = pop_min(&mut terms, &trans_depth);
            let mask = trans_regs[a] ^ trans_regs[b];
            if mask == 0 {
                continue;
            }
            if let Some(&existing) = mask_to_reg.get(&mask) {
                terms.push(existing);
            } else {
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = trans_regs.len();
                trans_ops.push(Gf2XorOp {
                    dst,
                    lhs,
                    rhs,
                    mask,
                });
                trans_regs.push(mask);
                trans_depth.push(1 + trans_depth[lhs].max(trans_depth[rhs]));
                mask_to_reg.insert(mask, dst);
                terms.push(dst);
            }
        }

        let adj_reg = terms.pop();
        if v >= n {
            if let Some(r_adj) = adj_reg {
                let op = circuit.ops[v - n];
                incoming[op.lhs].push(r_adj);
                incoming[op.rhs].push(r_adj);
            }
        } else {
            out_regs[v] = adj_reg;
        }
    }

    let output_map = out_regs
        .iter()
        .enumerate()
        .map(|(j, &reg)| {
            let mut target_mask = 0u64;
            for (r, out) in circuit.output_map.iter().enumerate() {
                if ((out.target_mask >> j) & 1) == 1 {
                    target_mask |= 1u64 << r;
                }
            }
            Gf2Output {
                target_mask,
                reg: if target_mask == 0 { None } else { reg },
            }
        })
        .collect();

    let xor_count = trans_ops.len();
    compact_gf2_circuit(&Gf2Circuit {
        rows: n,
        cols: m,
        ops: trans_ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

/// Eliminates duplicate-mask, zero-mask, and dead (unreachable) gates in topological order.
pub fn compact_gf2_circuit(circuit: &Gf2Circuit) -> Gf2Circuit {
    let n = circuit.cols;
    let total = n + circuit.ops.len();
    let mut mask_to_reg: FxHashMap<u64, usize> = FxHashMap::default();
    let mut remap: Vec<Option<usize>> = vec![None; total];
    let mut dedup_regs: Vec<u64> = Vec::with_capacity(total);
    let mut dedup_ops: Vec<Gf2XorOp> = Vec::with_capacity(circuit.ops.len());

    for (j, slot) in remap.iter_mut().enumerate().take(n) {
        let m = 1u64 << j;
        mask_to_reg.insert(m, j);
        *slot = Some(j);
        dedup_regs.push(m);
    }

    for op in &circuit.ops {
        remap[op.dst] = match (remap[op.lhs], remap[op.rhs]) {
            (None, None) => None,
            (Some(r), None) | (None, Some(r)) => Some(r),
            (Some(ra), Some(rb)) if ra == rb => None,
            (Some(ra), Some(rb)) => {
                let mask = dedup_regs[ra] ^ dedup_regs[rb];
                if mask == 0 {
                    None
                } else if let Some(&existing) = mask_to_reg.get(&mask) {
                    Some(existing)
                } else {
                    let (lhs, rhs) = if ra < rb { (ra, rb) } else { (rb, ra) };
                    let dst = dedup_regs.len();
                    dedup_ops.push(Gf2XorOp {
                        dst,
                        lhs,
                        rhs,
                        mask,
                    });
                    dedup_regs.push(mask);
                    mask_to_reg.insert(mask, dst);
                    Some(dst)
                }
            }
        };
    }

    let mapped_outs: Vec<Option<usize>> = circuit
        .output_map
        .iter()
        .map(|o| o.reg.and_then(|r| remap[r]))
        .collect();

    let d_total = n + dedup_ops.len();
    let mut live = vec![false; d_total];
    for &opt_r in &mapped_outs {
        if let Some(r) = opt_r {
            live[r] = true;
        }
    }
    for op in dedup_ops.iter().rev() {
        if live[op.dst] {
            live[op.lhs] = true;
            live[op.rhs] = true;
        }
    }

    let mut final_map: Vec<usize> = (0..d_total).collect();
    let mut new_ops = Vec::with_capacity(dedup_ops.len());
    let mut next_reg = n;
    for op in &dedup_ops {
        if !live[op.dst] {
            continue;
        }
        let (a, b) = (final_map[op.lhs], final_map[op.rhs]);
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        new_ops.push(Gf2XorOp {
            dst: next_reg,
            lhs,
            rhs,
            mask: op.mask,
        });
        final_map[op.dst] = next_reg;
        next_reg += 1;
    }

    let output_map = circuit
        .output_map
        .iter()
        .zip(&mapped_outs)
        .map(|(o, &mr)| Gf2Output {
            target_mask: o.target_mask,
            reg: if o.target_mask == 0 {
                None
            } else {
                mr.map(|r| final_map[r])
            },
        })
        .collect();

    let xor_count = new_ops.len();
    Gf2Circuit {
        rows: circuit.rows,
        cols: circuit.cols,
        ops: new_ops,
        output_map,
        xor_count,
        proved_optimal: circuit.proved_optimal,
    }
}

fn find_alt_pair(
    regs: &[u64],
    depths: &[usize],
    mask_pos: &FxHashMap<u64, usize>,
    limit: usize,
    forbidden: usize,
    target: u64,
    max_depth: Option<usize>,
) -> Option<(usize, usize)> {
    for (u, &ru) in regs.iter().enumerate().take(limit) {
        if u == forbidden {
            continue;
        }
        if let Some(&v) = mask_pos.get(&(ru ^ target)) {
            if v < limit
                && v != forbidden
                && v != u
                && max_depth.is_none_or(|md| depths[u].max(depths[v]) < md)
            {
                return Some(if u < v { (u, v) } else { (v, u) });
            }
        }
    }
    None
}

/// Local 2-for-1 and 3-for-2 gate rewriting pass (fanout-1 and fanout-2 elimination).
pub fn local_rewrite_gf2_circuit(circuit: &Gf2Circuit, max_depth: Option<usize>) -> Gf2Circuit {
    let mut cur = compact_gf2_circuit(circuit);
    let n = cur.cols;
    loop {
        let total = n + cur.ops.len();
        let mut regs = Vec::with_capacity(total);
        let mut depths = Vec::with_capacity(total);
        let mut mask_pos: FxHashMap<u64, usize> = FxHashMap::default();
        for j in 0..n {
            let m = 1u64 << j;
            regs.push(m);
            depths.push(0);
            mask_pos.insert(m, j);
        }
        for op in &cur.ops {
            depths.push(1 + depths[op.lhs].max(depths[op.rhs]));
            regs.push(op.mask);
            mask_pos.entry(op.mask).or_insert(op.dst);
        }
        let mut is_out = vec![false; total];
        for o in &cur.output_map {
            if let Some(r) = o.reg {
                is_out[r] = true;
            }
        }
        let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); total];
        for (idx, op) in cur.ops.iter().enumerate() {
            consumers[op.lhs].push(idx);
            consumers[op.rhs].push(idx);
        }

        let mut improved = false;
        for g_idx in 0..cur.ops.len() {
            let g_reg = n + g_idx;
            if is_out[g_reg] {
                continue;
            }
            let uses = &consumers[g_reg];
            if uses.len() == 1 {
                let h = uses[0];
                let old = cur.ops[h];
                if let Some((u, v)) = find_alt_pair(
                    &regs, &depths, &mask_pos, old.dst, g_reg, old.mask, max_depth,
                ) {
                    cur.ops[h].lhs = u;
                    cur.ops[h].rhs = v;
                    let cand = compact_gf2_circuit(&cur);
                    if max_depth.is_none_or(|md| cand.max_depth() <= md)
                        && cand.xor_count < cur.xor_count
                    {
                        cur = cand;
                        improved = true;
                        break;
                    }
                    cur.ops[h] = old;
                }
            } else if uses.len() == 2 {
                let (h1, h2) = (uses[0], uses[1]);
                let (op1, op2) = (cur.ops[h1], cur.ops[h2]);
                if let (Some((u1, v1)), Some((u2, v2))) = (
                    find_alt_pair(
                        &regs, &depths, &mask_pos, op1.dst, g_reg, op1.mask, max_depth,
                    ),
                    find_alt_pair(
                        &regs, &depths, &mask_pos, op2.dst, g_reg, op2.mask, max_depth,
                    ),
                ) {
                    cur.ops[h1].lhs = u1;
                    cur.ops[h1].rhs = v1;
                    cur.ops[h2].lhs = u2;
                    cur.ops[h2].rhs = v2;
                    let cand = compact_gf2_circuit(&cur);
                    if max_depth.is_none_or(|md| cand.max_depth() <= md)
                        && cand.xor_count < cur.xor_count
                    {
                        cur = cand;
                        improved = true;
                        break;
                    }
                    cur.ops[h1] = op1;
                    cur.ops[h2] = op2;
                }
            }
        }
        if !improved {
            break;
        }
    }
    cur
}

/// Full local post-optimization pipeline: compaction, fanout-1/2 rewriting,
/// transposition ping-pong, exact MITM cone reduction, and bidirectional Cone-Deletion LNS.
pub fn optimize_gf2_circuit(
    circuit: &Gf2Circuit,
    max_depth: Option<usize>,
    seed: u64,
) -> Gf2Circuit {
    optimize_gf2_circuit_par(circuit, max_depth, seed, true)
}

fn xzl_synthesize_par(
    cols: usize,
    row_masks: &[u64],
    num_trials: usize,
    seed: u64,
    best_known: usize,
    parallel: bool,
) -> Option<Gf2Circuit> {
    let inv_rows = invert_gf2_matrix(cols, row_masks)?;
    let t_rows = transpose_row_masks(cols, row_masks);
    let inv_t_rows = transpose_row_masks(cols, &inv_rows);
    let mut best: Option<Gf2Circuit> = None;
    let mut cap = best_known;

    if num_trials >= 12 && cols >= 8 {
        let bw = if cols <= 32 { 48 } else { 12 };
        let orig_max_wt = row_masks.iter().map(|r| r.count_ones()).max().unwrap_or(0);
        let configs = [
            (row_masks, row_masks, false, false),
            (&t_rows[..], &t_rows[..], true, false),
            (&inv_rows[..], row_masks, false, true),
            (&inv_t_rows[..], &t_rows[..], true, true),
        ];
        let beam_cap = cap;
        let beam_res = par_eval_indexed(4, parallel && cols >= 16, |idx| {
            let (work, target, do_trans, do_inv) = configs[idx];
            let bseed = seed ^ (0xCAFE_BABE_0000_0001u64.wrapping_mul((idx + 1) as u64));
            type XzlSnap = (Vec<u64>, Vec<(usize, usize)>);
            let mut snaps: Vec<XzlSnap> = Vec::new();
            let want_snaps = !do_inv && orig_max_wt > 10 && cols <= 48;
            let snap_arg = if want_snaps { Some(&mut snaps) } else { None };
            let (mut local_best, mut local_cap) = (None, beam_cap);
            if let Some((perm, rops)) = run_xzl_beam(cols, work, bw, 4, bseed, local_cap, snap_arg)
            {
                let (r2, p2) = xzl_algorithm2_improve(cols, work, rops, perm, bseed ^ 0x5555);
                let mut c = build_circuit_from_xzl(cols, target, &[], &p2, &r2, do_inv);
                if do_trans {
                    c = transpose_gf2_circuit(&c);
                }
                accept_circuit(c, None, &mut local_best, &mut local_cap);
            }
            if want_snaps {
                for (si, (cur_rows, peeled)) in snaps.into_iter().enumerate() {
                    for &bp_m in &[3u8, 1] {
                        let sseed = bseed
                            ^ 0x3141_5926_5358_9793u64
                                .wrapping_mul((si * 4 + bp_m as usize + 1) as u64);
                        if let Some(mut c) = finish_peeled_with_bp(
                            cols, cols, work, &cur_rows, &peeled, bp_m, sseed, local_cap,
                        ) {
                            if do_trans {
                                c = transpose_gf2_circuit(&c);
                            }
                            accept_circuit(c, None, &mut local_best, &mut local_cap);
                        }
                    }
                }
            }
            local_best
        });
        for c in beam_res.into_iter().flatten() {
            accept_circuit(c, None, &mut best, &mut cap);
        }
    }

    const WAVE: usize = 32;
    let mut start = 0usize;
    while start < num_trials {
        let len = WAVE.min(num_trials - start);
        let wave_cap = cap;
        let res = par_eval_indexed(len, parallel && cols >= 16, |offset| {
            let trial = start + offset;
            let tseed = seed.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let tie_mode = (trial / 6) as u8 % 3;
            match trial % 6 {
                0 => run_xzl_raw(cols, row_masks, false, tie_mode, tseed, wave_cap).map(
                    |(c, p, r)| {
                        let (r2, p2) =
                            xzl_algorithm2_improve(cols, row_masks, r, p, tseed ^ 0x1111);
                        build_circuit_from_xzl(cols, row_masks, &c, &p2, &r2, false)
                    },
                ),
                1 => {
                    run_xzl_raw(cols, &t_rows, false, tie_mode, tseed, wave_cap).map(|(c, p, r)| {
                        let (r2, p2) = xzl_algorithm2_improve(cols, &t_rows, r, p, tseed ^ 0x2222);
                        transpose_gf2_circuit(&build_circuit_from_xzl(
                            cols, &t_rows, &c, &p2, &r2, false,
                        ))
                    })
                }
                2 => run_xzl_raw(cols, &inv_rows, false, tie_mode, tseed, wave_cap).map(
                    |(c, p, r)| {
                        let (r2, p2) =
                            xzl_algorithm2_improve(cols, &inv_rows, r, p, tseed ^ 0x3333);
                        build_circuit_from_xzl(cols, row_masks, &c, &p2, &r2, true)
                    },
                ),
                3 => run_xzl_raw(cols, &inv_t_rows, false, tie_mode, tseed, wave_cap).map(
                    |(c, p, r)| {
                        let (r2, p2) =
                            xzl_algorithm2_improve(cols, &inv_t_rows, r, p, tseed ^ 0x4444);
                        transpose_gf2_circuit(&build_circuit_from_xzl(
                            cols, &t_rows, &c, &p2, &r2, true,
                        ))
                    },
                ),
                4 => run_xzl_raw(cols, row_masks, true, tie_mode, tseed, wave_cap)
                    .map(|(c, p, r)| build_circuit_from_xzl(cols, row_masks, &c, &p, &r, false)),
                _ => run_xzl_raw(cols, &inv_rows, true, tie_mode, tseed, wave_cap)
                    .map(|(c, p, r)| build_circuit_from_xzl(cols, row_masks, &c, &p, &r, true)),
            }
        });
        for c in res.into_iter().flatten() {
            accept_circuit(c, None, &mut best, &mut cap);
        }
        start += len;
    }
    best
}

#[allow(clippy::too_many_arguments)]
fn peel_bp_search_par(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    t_rows: Option<&[u64]>,
    n_peel: usize,
    seed: u64,
    best_c: &mut Option<Gf2Circuit>,
    best_n: &mut usize,
    parallel: bool,
) {
    const SCHEDULES: [(usize, i32); 9] = [
        (8, 0),
        (7, 0),
        (6, 0),
        (5, 0),
        (8, 1),
        (7, 1),
        (6, 1),
        (7, 2),
        (24, 0),
    ];
    const WAVE: usize = 32;
    let mut start = 0usize;
    while start < n_peel {
        let len = WAVE.min(n_peel - start);
        let wave_cap = *best_n;
        let res = par_eval_indexed(len, parallel && cols >= 16, |offset| {
            let k = start + offset;
            let pair_idx = k / 2;
            let (plim, mg) = SCHEDULES[pair_idx % SCHEDULES.len()];
            let bp_m = [1u8, 2, 3, 5][(pair_idx + pair_idx / 8) % 4];
            let tseed = (seed ^ 0x7F4A_7C15_9E37_79B9)
                .wrapping_add((k as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
            if k % 2 == 1 {
                t_rows.and_then(|trm| {
                    if pair_idx.is_multiple_of(3) && mg == 0 {
                        let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                        run_paar_bp_trial(cols, rows, trm, tt, bp_m, tseed, wave_cap)
                            .map(|c| transpose_gf2_circuit(&c))
                    } else {
                        run_peel_bp_trial(cols, rows, trm, plim, mg, bp_m, tseed, wave_cap)
                            .map(|c| transpose_gf2_circuit(&c))
                    }
                })
            } else if pair_idx.is_multiple_of(3) && mg == 0 {
                let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                run_paar_bp_trial(rows, cols, row_masks, tt, bp_m, tseed, wave_cap)
            } else {
                run_peel_bp_trial(rows, cols, row_masks, plim, mg, bp_m, tseed, wave_cap)
            }
        });
        for c in res.into_iter().flatten() {
            accept_circuit(c, None, best_c, best_n);
        }
        start += len;
    }
}

#[allow(clippy::too_many_arguments)]
fn bp_search_par(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    targets: &[u64],
    t_parsed: Option<&(usize, Vec<u64>, Vec<u64>)>,
    direct_count: usize,
    trans_count: usize,
    max_depth: Option<usize>,
    seed: u64,
    best_c: &mut Option<Gf2Circuit>,
    best_n: &mut usize,
    parallel: bool,
) {
    const MODES: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 3];
    let run_one = |c_cols: usize,
                   tgs: &[u64],
                   trial: usize,
                   base_seed: u64,
                   cap: usize,
                   sc: Option<&AtomicUsize>| {
        let mode = if trial == 0 {
            0u8
        } else {
            MODES[trial % MODES.len()]
        };
        let tseed = base_seed.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            ^ 0xA5A5_5A5A_1357_2468;
        if let Some(md) = max_depth {
            run_bp_depth_bounded(c_cols, tgs, md, mode, tseed, cap)
        } else if tgs.len() <= 64 {
            run_bp_incremental_64_capped(c_cols, tgs, mode, tseed, cap, sc)
        } else {
            run_bp_general(c_cols, tgs, mode, tseed, cap)
        }
    };

    if direct_count > 0 {
        let shared_cap = AtomicUsize::new((*best_n).saturating_add(1));
        let res = par_eval_indexed(
            direct_count,
            parallel && direct_count >= 2 && cols >= 16,
            |trial| {
                let cap = shared_cap.load(Ordering::Relaxed);
                let ops = run_one(cols, targets, trial, seed, cap, Some(&shared_cap))?;
                shared_cap.fetch_min(ops.len().saturating_add(1), Ordering::Relaxed);
                Some(finalize_gf2_circuit(rows, cols, row_masks, ops, false))
            },
        );
        for c in res.into_iter().flatten() {
            accept_circuit(c, max_depth, best_c, best_n);
        }
    }

    if let Some((tc, tmasks, tt)) = t_parsed {
        let t_seed = seed ^ 0x55AA_33CC_7711_99EE;
        let wave_cap = (*best_n).saturating_add(1);
        let res = par_eval_indexed(
            trans_count,
            parallel && trans_count >= 2 && cols >= 16,
            |trial| {
                let ops = run_one(*tc, tt, trial, t_seed, wave_cap, None)?;
                let dual = finalize_gf2_circuit(cols, *tc, tmasks, ops, false);
                Some(transpose_gf2_circuit(&dual))
            },
        );
        for c in res.into_iter().flatten() {
            accept_circuit(c, max_depth, best_c, best_n);
        }
    }
}

/// Synthesizes an optimized `GF(2)` XOR Straight-Line Program for `cols <= 64`.
pub fn synthesize_gf2_xor_opt(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Gf2Circuit {
    let rows = matrix.len();
    let (cols, row_masks) = parse_matrix(matrix);
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() {
        return finalize_gf2_circuit(rows, cols, &row_masks, Vec::new(), true);
    }
    if let Some(md) = opts.max_depth {
        let cap = 1u64 << md.min(62);
        for (r, &m) in row_masks.iter().enumerate() {
            assert!(
                (m.count_ones() as u64) <= cap,
                "row {r} has weight {} > 2^{md}: impossible within max_depth={md}",
                m.count_ones()
            );
        }
    }

    let lb = targets.len();
    let mut best_circuit: Option<Gf2Circuit> = None;
    let mut best_count = usize::MAX;

    // 1. 4-dual Xiang–Zeng–Lin lookahead + Beam cancellation (M, M^T, M^{-1}, (M^{-1})^T).
    if opts.max_depth.is_none() && rows == cols && (4..=64).contains(&cols) {
        let xzl_trials = (opts.num_trials * 2).clamp(18, 96);
        if let Some(c) = xzl_synthesize_par(
            cols,
            &row_masks,
            xzl_trials,
            opts.seed,
            best_count,
            opts.parallel,
        ) {
            accept_circuit(c, opts.max_depth, &mut best_circuit, &mut best_count);
        }
    }

    // 1b. Pre-cancellation Peel + exact BP hybrid on M and M^T (Liu et al. ToSC 2022).
    if opts.max_depth.is_none() && rows >= 8 && cols >= 8 && rows <= 64 {
        let t_rows = if opts.try_transpose && rows == cols {
            Some(transpose_row_masks(cols, &row_masks))
        } else {
            None
        };
        let n_peel = if targets.iter().map(|t| t.count_ones()).max().unwrap_or(0) > 10 {
            (opts.num_trials * 2).clamp(32, 64)
        } else {
            opts.num_trials.clamp(12, 32)
        };
        peel_bp_search_par(
            rows,
            cols,
            &row_masks,
            t_rows.as_deref(),
            n_peel,
            opts.seed,
            &mut best_circuit,
            &mut best_count,
            opts.parallel,
        );
    }

    // 2. Multi-start parallel RNBP / Tan-Peyrin A1 & Target-Locked A2 on M and M^T.
    let max_wt_m = targets.iter().map(|t| t.count_ones()).max().unwrap_or(0);
    let n_trials = if opts.max_depth.is_none() && (16..=48).contains(&cols) && max_wt_m <= 8 {
        (opts.num_trials * 3).max(128)
    } else {
        opts.num_trials.max(1)
    };
    let can_transpose = opts.try_transpose && rows <= 64 && cols <= 64 && rows > 0;
    let t_parsed = if can_transpose {
        let tm = transpose_matrix(matrix);
        let (tc, tmasks) = parse_matrix(&tm);
        let tt = extract_unique_targets(&tmasks);
        let max_wt_t = tt.iter().map(|t| t.count_ones()).max().unwrap_or(0);
        if opts.max_depth.is_some() || max_wt_t <= 10 {
            Some((tc, tmasks, tt))
        } else {
            None
        }
    } else {
        None
    };
    let direct_count = if opts.max_depth.is_some() || max_wt_m <= 10 {
        n_trials
    } else {
        0
    };
    let trans_count = if t_parsed.is_some() {
        (n_trials / 2).max(1)
    } else {
        0
    };
    bp_search_par(
        rows,
        cols,
        &row_masks,
        &targets,
        t_parsed.as_ref(),
        direct_count,
        trans_count,
        opts.max_depth,
        opts.seed,
        &mut best_circuit,
        &mut best_count,
        opts.parallel,
    );

    // 3. Exact branch-and-bound for small matrices (unbounded depth).
    let mut proved_optimal = best_count == lb;
    let run_exact = opts.max_depth.is_none()
        && (opts.exact_limit.is_some() || (rows <= 8 && cols <= 8 && best_count <= 18));
    if run_exact && !proved_optimal {
        let cap = opts
            .exact_limit
            .map(|lim| lim.min(best_count.saturating_sub(1)))
            .unwrap_or_else(|| (lb + 4).min(best_count.saturating_sub(1)));
        let init_basis: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
        let init_set: FxHashSet<u64> = init_basis.iter().copied().collect();
        let mut proved_below = lb;
        for budget in lb..=cap {
            let mut nodes = 80_000usize;
            if let Some(sol) =
                exact_gf2_idfs(&init_basis, &init_set, &targets, &[], budget, &mut nodes)
            {
                let c = finalize_gf2_circuit(rows, cols, &row_masks, sol, false);
                best_count = c.xor_count;
                best_circuit = Some(c);
                proved_optimal = best_count <= proved_below;
                break;
            }
            if nodes > 0 {
                proved_below = budget + 1;
            } else {
                break;
            }
        }
        if best_count <= proved_below {
            proved_optimal = true;
        }
    }

    let mut circuit = match best_circuit {
        Some(c) => c,
        None => super::gf2_wide::synthesize_gf2_wide(matrix, opts)
            .to_gf2_circuit()
            .expect("cols <= 64 fits in Gf2Circuit"),
    };
    if opts.local_opt && !proved_optimal {
        circuit = optimize_gf2_circuit_par(&circuit, opts.max_depth, opts.seed, opts.parallel);
    }
    circuit.proved_optimal = proved_optimal || circuit.xor_count == lb;
    circuit
}
