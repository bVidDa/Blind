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

use super::gf2_depth::{cone_ripup_lns, mitm_cone_reduce, prefix_ripup_lns, run_paar_bp_trial};
use super::gf2_xor::{
    exact_gf2_idfs, finalize_gf2_circuit, parse_matrix, run_bp_general, run_bp_incremental_64,
};
use super::gf2_xzl::{extract_unique_targets, run_peel_bp_trial, transpose_row_masks};
use super::{Gf2Circuit, Gf2Output, Gf2XorOp};

pub use super::gf2_depth::run_bp_depth_bounded;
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
    let mut best = local_rewrite_gf2_circuit(circuit, max_depth);
    if best.rows <= 64 && best.cols <= 64 && best.xor_count > 0 {
        for _ in 0..3 {
            let before = best.xor_count;
            let dual = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&best), None);
            let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&dual), max_depth);
            if back.xor_count < best.xor_count && max_depth.is_none_or(|md| back.max_depth() <= md)
            {
                best = back;
            }
            if best.xor_count == before {
                break;
            }
        }
    }
    if max_depth.is_none() && best.cols >= 12 && best.rows <= 64 && best.xor_count > best.rows {
        for pass in 0..4 {
            let before = best.xor_count;
            let ps = seed ^ (0x5151_1234_ABCD_EF01u64.wrapping_mul((pass + 1) as u64));
            let m1 = mitm_cone_reduce(&best, ps ^ 0xAAAA_BBBB);
            if m1.xor_count < best.xor_count {
                best = m1;
            }
            let dual_m = transpose_gf2_circuit(&best);
            let m2 = mitm_cone_reduce(&dual_m, ps ^ 0xCCCC_DDDD);
            if m2.xor_count < dual_m.xor_count {
                let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&m2), None);
                if back.xor_count < best.xor_count {
                    best = back;
                }
            }
            let c1 = cone_ripup_lns(&best, ps, 36);
            if c1.xor_count < best.xor_count {
                best = local_rewrite_gf2_circuit(&c1, None);
            }
            let dual = transpose_gf2_circuit(&best);
            let d1 = cone_ripup_lns(&dual, ps ^ 0x9988_7766_5544_3322, 36);
            if d1.xor_count < dual.xor_count {
                let back = local_rewrite_gf2_circuit(&transpose_gf2_circuit(&d1), None);
                if back.xor_count < best.xor_count {
                    best = back;
                }
            }
            let p1 = prefix_ripup_lns(&best, ps ^ 0x1357_2468, 8);
            if p1.xor_count < best.xor_count {
                best = local_rewrite_gf2_circuit(&p1, None);
            }
            if best.xor_count == before {
                break;
            }
        }
    }
    best
}

fn run_bp_batch(
    cols: usize,
    targets: &[u64],
    max_depth: Option<usize>,
    trial_indices: &[usize],
    base_seed: u64,
    shared_cap: &AtomicUsize,
) -> Option<Vec<Gf2XorOp>> {
    let mut best_ops: Option<Vec<Gf2XorOp>> = None;
    for &trial in trial_indices {
        const MODES: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 3];
        let mode = if trial == 0 {
            0u8
        } else {
            MODES[trial % MODES.len()]
        };
        let cap = shared_cap.load(Ordering::Relaxed);
        let seed = base_seed.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            ^ 0xA5A5_5A5A_1357_2468;
        let res = if let Some(md) = max_depth {
            run_bp_depth_bounded(cols, targets, md, mode, seed, cap)
        } else if targets.len() <= 64 {
            run_bp_incremental_64(cols, targets, mode, seed, cap)
        } else {
            run_bp_general(cols, targets, mode, seed, cap)
        };
        if let Some(ops) = res {
            let len = ops.len();
            if len < shared_cap.load(Ordering::Relaxed) {
                shared_cap.fetch_min(len, Ordering::Relaxed);
                best_ops = Some(ops);
                if len == targets.len() {
                    break;
                }
            }
        }
    }
    best_ops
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
    let accept = |cand: Gf2Circuit, best_c: &mut Option<Gf2Circuit>, best_n: &mut usize| {
        if opts.max_depth.is_none_or(|md| cand.max_depth() <= md) && cand.xor_count < *best_n {
            *best_n = cand.xor_count;
            *best_c = Some(cand);
        }
    };

    // 1. 4-dual Xiang–Zeng–Lin lookahead + Beam cancellation (M, M^T, M^{-1}, (M^{-1})^T).
    if opts.max_depth.is_none() && rows == cols && (4..=64).contains(&cols) {
        let xzl_trials = (opts.num_trials * 2).clamp(18, 96);
        if let Some(c) = xzl_synthesize(cols, &row_masks, xzl_trials, opts.seed, best_count) {
            accept(c, &mut best_circuit, &mut best_count);
        }
    }

    // 1b. Pre-cancellation Peel + exact BP hybrid on M and M^T (Liu et al. ToSC 2022).
    if opts.max_depth.is_none() && rows >= 8 && cols >= 8 && rows <= 64 {
        let peel_schedules: &[(usize, i32)] = &[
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
        #[cfg(not(target_arch = "wasm32"))]
        let peel_par = opts.parallel && cols >= 16;
        #[cfg(target_arch = "wasm32")]
        let peel_par = false;

        if peel_par {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let nw = std::thread::available_parallelism()
                    .map(|p| p.get())
                    .unwrap_or(1)
                    .clamp(1, 6);
                let indices: Vec<usize> = (0..n_peel).collect();
                let mut results: Vec<Gf2Circuit> = Vec::new();
                let shared_cap = AtomicUsize::new(best_count);
                std::thread::scope(|s| {
                    let mut handles = Vec::new();
                    for ch in indices.chunks(indices.len().div_ceil(nw).max(1)) {
                        let (rm, tr, sd, sc) = (&row_masks, &t_rows, opts.seed, &shared_cap);
                        handles.push(s.spawn(move || {
                            let mut local_best: Option<Gf2Circuit> = None;
                            for &k in ch {
                                let pair_idx = k / 2;
                                let (plim, mg) = peel_schedules[pair_idx % peel_schedules.len()];
                                let bp_m = [1u8, 2, 3, 5][(pair_idx + pair_idx / 8) % 4];
                                let lcap = sc.load(Ordering::Relaxed);
                                let tseed = (sd ^ 0x7F4A_7C15_9E37_79B9)
                                    .wrapping_add((k as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                                let cand = if k % 2 == 1 {
                                    tr.as_ref().and_then(|trm| {
                                        if pair_idx % 3 == 0 && mg == 0 {
                                            let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                                            run_paar_bp_trial(
                                                cols, rows, trm, tt, bp_m, tseed, lcap,
                                            )
                                            .map(|c| transpose_gf2_circuit(&c))
                                        } else {
                                            run_peel_bp_trial(
                                                cols, rows, trm, plim, mg, bp_m, tseed, lcap,
                                            )
                                            .map(|c| transpose_gf2_circuit(&c))
                                        }
                                    })
                                } else if pair_idx % 3 == 0 && mg == 0 {
                                    let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                                    run_paar_bp_trial(rows, cols, rm, tt, bp_m, tseed, lcap)
                                } else {
                                    run_peel_bp_trial(rows, cols, rm, plim, mg, bp_m, tseed, lcap)
                                };
                                if let Some(c) = cand {
                                    if c.xor_count < sc.load(Ordering::Relaxed) {
                                        sc.fetch_min(c.xor_count, Ordering::Relaxed);
                                        local_best = Some(c);
                                    }
                                }
                            }
                            local_best
                        }));
                    }
                    for h in handles {
                        if let Ok(Some(c)) = h.join() {
                            results.push(c);
                        }
                    }
                });
                for c in results {
                    accept(c, &mut best_circuit, &mut best_count);
                }
            }
        } else {
            for k in 0..n_peel {
                let pair_idx = k / 2;
                let (plim, mg) = peel_schedules[pair_idx % peel_schedules.len()];
                let bp_m = [1u8, 2, 3, 5][(pair_idx + pair_idx / 8) % 4];
                let tseed = (opts.seed ^ 0x7F4A_7C15_9E37_79B9)
                    .wrapping_add((k as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                let cand = if k % 2 == 1 {
                    t_rows.as_ref().and_then(|trm| {
                        if pair_idx % 3 == 0 && mg == 0 {
                            let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                            run_paar_bp_trial(cols, rows, trm, tt, bp_m, tseed, best_count)
                                .map(|c| transpose_gf2_circuit(&c))
                        } else {
                            run_peel_bp_trial(cols, rows, trm, plim, mg, bp_m, tseed, best_count)
                                .map(|c| transpose_gf2_circuit(&c))
                        }
                    })
                } else if pair_idx % 3 == 0 && mg == 0 {
                    let tt = [3u32, 4, 5][(pair_idx / 3) % 3];
                    run_paar_bp_trial(rows, cols, &row_masks, tt, bp_m, tseed, best_count)
                } else {
                    run_peel_bp_trial(rows, cols, &row_masks, plim, mg, bp_m, tseed, best_count)
                };
                if let Some(c) = cand {
                    accept(c, &mut best_circuit, &mut best_count);
                }
            }
        }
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
    let direct_trials: Vec<usize> = if opts.max_depth.is_some() || max_wt_m <= 10 {
        (0..n_trials).collect()
    } else {
        Vec::new()
    };
    let trans_trials: Vec<usize> = if t_parsed.is_some() {
        (0..(n_trials / 2).max(1)).collect()
    } else {
        Vec::new()
    };

    #[cfg(not(target_arch = "wasm32"))]
    let use_parallel = opts.parallel && n_trials >= 4 && cols >= 16;
    #[cfg(target_arch = "wasm32")]
    let use_parallel = false;

    if use_parallel {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let nw = std::thread::available_parallelism()
                .map(|p| p.get())
                .unwrap_or(1)
                .clamp(1, 6);
            let mut d_res = Vec::new();
            let mut t_res = Vec::new();
            let shared_cap = AtomicUsize::new(best_count);
            std::thread::scope(|s| {
                let mut dh = Vec::new();
                for ch in direct_trials.chunks(direct_trials.len().div_ceil(nw).max(1)) {
                    let (tref, md, sd, sc) = (&targets, opts.max_depth, opts.seed, &shared_cap);
                    dh.push(s.spawn(move || run_bp_batch(cols, tref, md, ch, sd, sc)));
                }
                let mut th = Vec::new();
                if let Some((tc, _, ref tt)) = t_parsed {
                    let tw = (nw / 2).max(1);
                    for ch in trans_trials.chunks(trans_trials.len().div_ceil(tw).max(1)) {
                        let (md, sd, sc) = (
                            opts.max_depth,
                            opts.seed ^ 0x55AA_33CC_7711_99EE,
                            &shared_cap,
                        );
                        th.push(s.spawn(move || run_bp_batch(tc, tt, md, ch, sd, sc)));
                    }
                }
                for h in dh {
                    if let Ok(r) = h.join() {
                        d_res.push(r);
                    }
                }
                for h in th {
                    if let Ok(r) = h.join() {
                        t_res.push(r);
                    }
                }
            });
            for ops in d_res.into_iter().flatten() {
                accept(
                    finalize_gf2_circuit(rows, cols, &row_masks, ops, false),
                    &mut best_circuit,
                    &mut best_count,
                );
            }
            if let Some((tc, ref tmasks, _)) = t_parsed {
                for ops in t_res.into_iter().flatten() {
                    let dual = finalize_gf2_circuit(cols, tc, tmasks, ops, false);
                    accept(
                        transpose_gf2_circuit(&dual),
                        &mut best_circuit,
                        &mut best_count,
                    );
                }
            }
        }
    } else {
        let shared_cap = AtomicUsize::new(best_count);
        if let Some(ops) = run_bp_batch(
            cols,
            &targets,
            opts.max_depth,
            &direct_trials,
            opts.seed,
            &shared_cap,
        ) {
            accept(
                finalize_gf2_circuit(rows, cols, &row_masks, ops, false),
                &mut best_circuit,
                &mut best_count,
            );
        }
        if let Some((tc, ref tmasks, ref tt)) = t_parsed {
            if let Some(ops) = run_bp_batch(
                tc,
                tt,
                opts.max_depth,
                &trans_trials,
                opts.seed ^ 0x55AA_33CC_7711_99EE,
                &shared_cap,
            ) {
                let dual = finalize_gf2_circuit(cols, tc, tmasks, ops, false);
                accept(
                    transpose_gf2_circuit(&dual),
                    &mut best_circuit,
                    &mut best_count,
                );
            }
        }
    }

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
        circuit = optimize_gf2_circuit(&circuit, opts.max_depth, opts.seed);
    }
    circuit.proved_optimal = proved_optimal || circuit.xor_count == lb;
    circuit
}
