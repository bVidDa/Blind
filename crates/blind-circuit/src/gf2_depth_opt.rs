//! Depth-Bounded `GF(2)` XOR Circuit Optimizer & Slack-Aware Post-Synthesis Rewriter (`cols <= 64`).
//!
//! Deterministic (`parallel == sequential` bit-exact), zero-float, exact-verified passes:
//! 1. **ASAP / ALAP Slack Analysis** (`compute_asap_alap`) with exact per-gate deadlines.
//! 2. **Depth-Preserving Tellegen Transposition** (`rebalance::transpose_gf2_depth_aware`) & ping-pong.
//! 3. **Slack-Aware Pair Cancellation, Algebraic `4->3`, Internal-Window MITM, & Neutral Kicks.**
//! 4. **Fixed Kraft-Inequality Prefix Depth-BP** (`bp.rs`), **Column-First Depth-Peel+BP** (`peel.rs`),
//!    **Depth-Safe Rip-Up LNS & Plateau Booster** (`lns.rs`), and **Intersection CSE** (`intersect.rs`).

mod bp;
mod intersect;
mod lns;
mod mitm;
mod peel;
mod rebalance;

use rustc_hash::{FxHashMap, FxHashSet};

use super::gf2_depth::run_paar_bp_trial;
use super::gf2_lns_par::{accept_circuit, is_better_circuit, par_eval_indexed};
use super::gf2_opt::{compact_gf2_circuit, Gf2SynthOptions};
use super::gf2_rewrite_v3::{
    optimize_gf2_circuit_v3, topo_compact_wide, DescBitset, Gf2RewriteV3Options,
};
use super::gf2_xor::{finalize_gf2_circuit, parse_matrix};
use super::gf2_xzl::{extract_unique_targets, transpose_row_masks};
use super::Gf2Circuit;

use bp::run_depth_bp_from_prefix;
use intersect::{depth_4_to_3_pass, depth_intersection_bp_trial};
pub(crate) use lns::boost_unconstrained_u64;
use lns::{
    depth_plateau_boost_u64, depth_ripup_lns_u64, project_layer_prefix_to_depth, project_to_depth,
    slack_neutral_kick_u64,
};
use mitm::slack_window_mitm_u64;
use peel::depth_peel_paar_trial;
use rebalance::{rebalance_circuit_to_depth, transpose_gf2_depth_aware};

/// Computes exact `(asap, alap)` depths for every register `0..cols + ops.len()` under `max_depth`.
pub(crate) fn compute_asap_alap(
    circuit: &Gf2Circuit,
    max_depth: usize,
) -> (Vec<usize>, Vec<usize>) {
    let total = circuit.cols + circuit.ops.len();
    let mut asap = vec![0usize; total];
    for op in &circuit.ops {
        asap[op.dst] = 1 + asap[op.lhs].max(asap[op.rhs]);
    }
    let mut alap = vec![usize::MAX; total];
    for o in &circuit.output_map {
        if let Some(r) = o.reg {
            alap[r] = max_depth;
        }
    }
    for op in circuit.ops.iter().rev() {
        let d = alap[op.dst];
        if d < usize::MAX {
            let need = d.saturating_sub(1);
            alap[op.lhs] = alap[op.lhs].min(need);
            alap[op.rhs] = alap[op.rhs].min(need);
        }
    }
    for slot in &mut alap {
        if *slot == usize::MAX {
            *slot = max_depth;
        }
    }
    (asap, alap)
}

pub(super) struct DepthDag {
    pub(super) regs: Vec<u64>,
    pub(super) asap: Vec<usize>,
    pub(super) alap: Vec<usize>,
    pub(super) mask_best: FxHashMap<u64, (usize, usize)>,
    pub(super) desc: DescBitset,
    pub(super) is_out: Vec<bool>,
    pub(super) consumers: Vec<Vec<usize>>,
}

impl DepthDag {
    pub(super) fn build(circuit: &Gf2Circuit, max_depth: usize) -> Self {
        let cols = circuit.cols;
        let total = cols + circuit.ops.len();
        let (asap, alap) = compute_asap_alap(circuit, max_depth);
        let mut regs = Vec::with_capacity(total);
        let mut mask_best: FxHashMap<u64, (usize, usize)> = FxHashMap::default();
        for j in 0..cols {
            let m = 1u64 << j;
            regs.push(m);
            mask_best.insert(m, (j, 0));
        }
        for op in &circuit.ops {
            regs.push(op.mask);
            let d = asap[op.dst];
            mask_best
                .entry(op.mask)
                .and_modify(|e| {
                    if d < e.1 {
                        *e = (op.dst, d);
                    }
                })
                .or_insert((op.dst, d));
        }
        let op_pairs: Vec<(usize, usize)> = circuit.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(cols, &op_pairs);
        let mut is_out = vec![false; total];
        for o in &circuit.output_map {
            if let Some(r) = o.reg {
                is_out[r] = true;
            }
        }
        let mut consumers = vec![Vec::new(); total];
        for (idx, op) in circuit.ops.iter().enumerate() {
            consumers[op.lhs].push(idx);
            consumers[op.rhs].push(idx);
        }
        Self {
            regs,
            asap,
            alap,
            mask_best,
            desc,
            is_out,
            consumers,
        }
    }
}

pub(super) fn compact_wire_defs_u64(
    circuit: &Gf2Circuit,
    wire_defs: &[Option<(usize, usize)>],
    out_wires: &[Option<usize>],
) -> Option<Gf2Circuit> {
    let out_targets: Vec<u128> = circuit
        .output_map
        .iter()
        .map(|o| u128::from(o.target_mask))
        .collect();
    topo_compact_wide(
        circuit.rows,
        circuit.cols,
        wire_defs,
        &out_targets,
        out_wires,
        false,
    )?
    .to_gf2_circuit()
}

/// Slack-aware global pair-cancellation enforcing exact ALAP deadlines.
pub(crate) fn slack_pair_cancel_u64(circuit: &Gf2Circuit, max_depth: usize) -> Gf2Circuit {
    let mut cur = compact_gf2_circuit(circuit);
    let n = cur.cols;
    loop {
        let dag = DepthDag::build(&cur, max_depth);
        let total = n + cur.ops.len();
        let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();
        let mut improved = false;
        for g_idx in 0..cur.ops.len() {
            let g_reg = n + g_idx;
            if dag.is_out[g_reg]
                || dag.consumers[g_reg].is_empty()
                || dag.consumers[g_reg].len() > 6
            {
                continue;
            }
            let mut repls = Vec::with_capacity(dag.consumers[g_reg].len());
            let mut all_ok = true;
            for &h in &dag.consumers[g_reg] {
                let h_reg = n + h;
                let dl = dag.alap[h_reg];
                let target = cur.ops[h].mask;
                let mut best_pair: Option<(usize, usize, usize)> = None;
                for (u, &ru) in dag.regs.iter().enumerate() {
                    if u == g_reg || dag.asap[u] >= dl || dag.desc.is_desc(u, h_reg) {
                        continue;
                    }
                    if let Some(&(v, dv)) = dag.mask_best.get(&(ru ^ target)) {
                        if v != u && v != g_reg && dv < dl && !dag.desc.is_desc(v, h_reg) {
                            let d = 1 + dag.asap[u].max(dv);
                            if d <= dl && best_pair.is_none_or(|bp| d < bp.2) {
                                best_pair = Some((u, v, d));
                            }
                        }
                    }
                }
                if let Some((u, v, _)) = best_pair {
                    repls.push((h, u, v));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                continue;
            }
            let mut wire_defs: Vec<Option<(usize, usize)>> = vec![None; total];
            for (idx, op) in cur.ops.iter().enumerate() {
                wire_defs[n + idx] = Some((op.lhs, op.rhs));
            }
            for &(h, u, v) in &repls {
                wire_defs[n + h] = Some((u, v));
            }
            if let Some(cand) = compact_wire_defs_u64(&cur, &wire_defs, &out_wires) {
                if cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth {
                    cur = cand;
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }
    cur
}

/// Depth-bounded post-synthesis optimizer (`max_depth` strictly preserved at every accepted move).
pub(crate) fn optimize_gf2_depth_u64(
    circuit: &Gf2Circuit,
    max_depth: usize,
    opts: Gf2RewriteV3Options,
) -> Gf2Circuit {
    let mut best = depth_4_to_3_pass(
        &slack_window_mitm_u64(circuit, max_depth, opts.parallel),
        max_depth,
    );
    let can_transpose = best.rows <= 64 && best.cols <= 64 && best.rows > 0;
    for round in 0..opts.max_rounds {
        let before = best.xor_count;
        let rseed = opts
            .seed
            .wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        if can_transpose && best.xor_count > best.rows {
            let duals = par_eval_indexed(4, opts.parallel, |di| {
                let dseed = if di == 0 {
                    0
                } else {
                    rseed ^ (0xD1B5_4A32_D192_ED03u64.wrapping_mul(di as u64))
                };
                let dual = transpose_gf2_depth_aware(&best, dseed);
                let dd = dual.max_depth().max(max_depth);
                let d_opt = depth_4_to_3_pass(&slack_window_mitm_u64(&dual, dd, false), dd);
                let back = transpose_gf2_depth_aware(&d_opt, dseed.wrapping_add(1));
                let back_ok = if back.max_depth() <= max_depth {
                    Some(back)
                } else {
                    rebalance_circuit_to_depth(&back, max_depth, dseed ^ 0x77)
                };
                back_ok.map(|b| {
                    depth_4_to_3_pass(&slack_window_mitm_u64(&b, max_depth, false), max_depth)
                })
            });
            for c in duals.into_iter().flatten() {
                if c.max_depth() <= max_depth && is_better_circuit(&c, &best) {
                    best = c;
                }
            }
        }
        if best.xor_count > best.rows {
            let kicks = par_eval_indexed(4, opts.parallel, |ki| {
                let kseed = rseed ^ (0xBF58_476D_1CE4_E5B9u64.wrapping_mul((ki + 1) as u64));
                let kicked = slack_neutral_kick_u64(&best, max_depth, kseed, 3 + (ki % 3));
                let mut opt =
                    depth_4_to_3_pass(&slack_window_mitm_u64(&kicked, max_depth, false), max_depth);
                if can_transpose {
                    let dual = transpose_gf2_depth_aware(&opt, kseed);
                    let dd = dual.max_depth().max(max_depth);
                    let d_opt = depth_4_to_3_pass(&slack_window_mitm_u64(&dual, dd, false), dd);
                    let back = transpose_gf2_depth_aware(&d_opt, 0);
                    if back.max_depth() <= max_depth {
                        let b_opt = depth_4_to_3_pass(
                            &slack_window_mitm_u64(&back, max_depth, false),
                            max_depth,
                        );
                        if b_opt.max_depth() <= max_depth && is_better_circuit(&b_opt, &opt) {
                            opt = b_opt;
                        }
                    }
                }
                opt
            });
            for c in kicks {
                if c.max_depth() <= max_depth && is_better_circuit(&c, &best) {
                    best = c;
                }
            }
        }
        if opts.ripup_probes > 0 && best.cols >= 12 {
            let c1 = depth_ripup_lns_u64(
                &best,
                max_depth,
                rseed ^ 0x1234_ABCD,
                opts.ripup_probes,
                opts.parallel,
            );
            if c1.max_depth() <= max_depth && is_better_circuit(&c1, &best) {
                best = c1;
            }
            if can_transpose {
                let dual = transpose_gf2_depth_aware(&best, 0);
                if dual.max_depth() <= max_depth {
                    let d1 = depth_ripup_lns_u64(
                        &dual,
                        max_depth,
                        rseed ^ 0xFEDC_5678,
                        opts.ripup_probes / 2,
                        opts.parallel,
                    );
                    if d1.xor_count < dual.xor_count {
                        let back = transpose_gf2_depth_aware(&d1, 0);
                        if back.max_depth() <= max_depth {
                            let b_opt = depth_4_to_3_pass(
                                &slack_window_mitm_u64(&back, max_depth, opts.parallel),
                                max_depth,
                            );
                            if b_opt.max_depth() <= max_depth && is_better_circuit(&b_opt, &best) {
                                best = b_opt;
                            }
                        }
                    }
                }
            }
        }
        if best.xor_count == before && round >= 1 {
            break;
        }
    }
    best
}

/// Multi-start depth-bounded synthesizer + top-K parallel depth optimization (`cols <= 48`).
pub(crate) fn synthesize_depth_bounded_u64(
    matrix: &[Vec<u8>],
    opts: Gf2SynthOptions,
    max_depth: usize,
    seed_pool: &[Gf2Circuit],
) -> Option<Gf2Circuit> {
    let rows = matrix.len();
    let (cols, row_masks) = parse_matrix(matrix);
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return None;
    }
    let max_wt = targets.iter().map(|t| t.count_ones()).max().unwrap_or(0);
    let t_masks = if opts.try_transpose && rows == cols {
        Some(transpose_row_masks(cols, &row_masks))
    } else {
        None
    };
    let t_targets = t_masks.as_deref().map(extract_unique_targets);

    let fast_budget = opts.num_trials < 16;
    let n_trials = if fast_budget {
        opts.num_trials.max(4)
    } else if max_depth <= 3 {
        opts.num_trials.clamp(64, 128)
    } else {
        opts.num_trials.clamp(40, 96)
    };
    let raw_cands = par_eval_indexed(n_trials, opts.parallel && n_trials >= 2, |ti| {
        let tseed = opts
            .seed
            .wrapping_add((ti as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            ^ 0xD3B7_5000_0001;
        let use_trans = t_masks.is_some() && ti % 4 == 3;
        if max_wt > 8 {
            match ti % 8 {
                0 => {
                    let tt = [3u32, 4, 5][(ti / 8) % 3];
                    let bm = [1u8, 2, 3, 5][(ti / 8) % 4];
                    let base =
                        run_paar_bp_trial(rows, cols, &row_masks, tt, bm, tseed, usize::MAX)?;
                    let mid = if base.max_depth() > max_depth + 1 {
                        let m = rebalance_circuit_to_depth(&base, max_depth + 1, tseed ^ 11)?;
                        slack_pair_cancel_u64(&m, max_depth + 1)
                    } else {
                        base
                    };
                    rebalance_circuit_to_depth(&mid, max_depth, tseed ^ 23)
                }
                1 | 5 => {
                    let use_bp = (ti / 4) % 3 != 0;
                    if use_trans {
                        let tm = t_masks.as_deref()?;
                        let dual =
                            depth_intersection_bp_trial(cols, rows, tm, max_depth, use_bp, tseed)?;
                        let back = transpose_gf2_depth_aware(&dual, 0);
                        (back.max_depth() <= max_depth).then_some(back)
                    } else {
                        depth_intersection_bp_trial(
                            rows, cols, &row_masks, max_depth, use_bp, tseed,
                        )
                    }
                }
                _ => {
                    // Emphasize `peel_mode == 4` (col_d<=1 + row peel -> Depth-BP) and `3` (pure col peel -> Depth-BP)!
                    let pmode = [4u8, 3, 4, 3, 1, 2][(ti / 2) % 6];
                    if use_trans {
                        let tm = t_masks.as_deref()?;
                        let dual = depth_peel_paar_trial(cols, rows, tm, max_depth, pmode, tseed)?;
                        let back = transpose_gf2_depth_aware(&dual, 0);
                        (back.max_depth() <= max_depth).then_some(back)
                    } else {
                        depth_peel_paar_trial(rows, cols, &row_masks, max_depth, pmode, tseed)
                    }
                }
            }
        } else if ti % 4 == 1 {
            let use_bp = (ti / 4) % 4 != 0;
            if t_masks.is_some() && (ti / 4) % 2 == 1 {
                let tm = t_masks.as_deref()?;
                let dual = depth_intersection_bp_trial(cols, rows, tm, max_depth, use_bp, tseed)?;
                let back = transpose_gf2_depth_aware(&dual, 0);
                (back.max_depth() <= max_depth).then_some(back)
            } else {
                depth_intersection_bp_trial(rows, cols, &row_masks, max_depth, use_bp, tseed)
            }
        } else {
            let mode = [11u8, 8, 1, 9, 2, 3, 6, 11, 8, 7, 10, 4][ti % 12];
            if use_trans {
                let tm = t_masks.as_deref()?;
                let tt = t_targets.as_deref()?;
                let ops =
                    run_depth_bp_from_prefix(rows, tt, &[], max_depth, mode, tseed, usize::MAX, 8)?;
                let dual = finalize_gf2_circuit(cols, rows, tm, ops, false);
                let back = transpose_gf2_depth_aware(&dual, 0);
                if back.max_depth() <= max_depth {
                    Some(back)
                } else {
                    rebalance_circuit_to_depth(&back, max_depth, tseed ^ 19)
                }
            } else {
                let ops = run_depth_bp_from_prefix(
                    cols,
                    &targets,
                    &[],
                    max_depth,
                    mode,
                    tseed,
                    usize::MAX,
                    8,
                )?;
                let c = finalize_gf2_circuit(rows, cols, &row_masks, ops, false);
                (c.max_depth() <= max_depth).then_some(c)
            }
        }
    });

    let mut pool: Vec<(usize, u64, Gf2Circuit)> = Vec::new();
    let mut seen: FxHashSet<u64> = FxHashSet::default();
    let mut push_cand = |c: Gf2Circuit| {
        if c.max_depth() > max_depth {
            return;
        }
        let mut h = 0u64;
        for op in &c.ops {
            h ^= op.mask.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        if seen.insert(h) {
            pool.push((c.xor_count, h, c));
        }
    };
    for c in raw_cands.into_iter().flatten() {
        push_cand(c);
    }
    if !seed_pool.is_empty() {
        let n_seed = if fast_budget {
            seed_pool.len().min(2)
        } else {
            seed_pool.len().min(16)
        };
        let seed_res = par_eval_indexed(n_seed, opts.parallel && n_seed >= 2, |si| {
            let pseed = opts.seed ^ (0xFACE_0001u64.wrapping_mul((si + 1) as u64));
            let base = if !fast_budget && (max_depth >= 5 || si < 6) {
                let o = optimize_gf2_circuit_v3(
                    &seed_pool[si],
                    Gf2RewriteV3Options {
                        max_depth: None,
                        seed: pseed,
                        parallel: false,
                        max_rounds: if max_depth >= 5 { 4 } else { 3 },
                        ripup_probes: if max_depth >= 5 { 44 } else { 28 },
                    },
                );
                if (max_depth >= 5 && si < 3) || (max_depth <= 4 && si < 2) {
                    boost_unconstrained_u64(&o, pseed ^ 0x59A0_B005, false)
                } else {
                    o
                }
            } else {
                seed_pool[si].clone()
            };
            let mut out = Vec::new();
            if base.max_depth() <= max_depth {
                out.push(base.clone());
            }
            for ri in 0..3 {
                let rseed = if ri == 0 {
                    0
                } else {
                    pseed.wrapping_add(ri * 31)
                };
                if let Some(reb) = rebalance_circuit_to_depth(&base, max_depth, rseed) {
                    out.push(reb);
                }
            }
            if let Some(proj) =
                project_to_depth(&base, &row_masks, &targets, max_depth, pseed, usize::MAX)
            {
                out.push(proj);
            }
            // Retain optimal lower layers (`asap <= 1..max_depth-1`, high-fanout or all) of
            // the compact unconstrained circuit and complete upper layers with exact Depth-BP!
            if !fast_budget && max_wt <= 8 && si < 4 {
                let max_keep_d = (max_depth - 1).min(2);
                for keep_d in 1..=max_keep_d {
                    for &(min_fo, bm) in &[(1usize, 1u8), (2, 11), (2, 8)] {
                        if let Some(lp) = project_layer_prefix_to_depth(
                            &base,
                            &row_masks,
                            &targets,
                            keep_d,
                            min_fo,
                            max_depth,
                            bm,
                            pseed ^ ((keep_d as u64) * 97 + (bm as u64)),
                            usize::MAX,
                        ) {
                            out.push(lp);
                        }
                    }
                }
            }
            if let (Some(tm), Some(tt)) = (t_masks.as_deref(), t_targets.as_deref()) {
                let dual = transpose_gf2_depth_aware(&base, 0);
                if let Some(dreb) = rebalance_circuit_to_depth(&dual, max_depth, pseed ^ 13) {
                    out.push(transpose_gf2_depth_aware(&dreb, 0));
                }
                if max_wt <= 8 {
                    if let Some(dp) =
                        project_to_depth(&dual, tm, tt, max_depth, pseed ^ 7, usize::MAX)
                    {
                        out.push(transpose_gf2_depth_aware(&dp, 0));
                    }
                    if !fast_budget && si < 4 {
                        for keep_d in 1..=(max_depth - 1).min(2) {
                            if let Some(dlp) = project_layer_prefix_to_depth(
                                &dual,
                                tm,
                                tt,
                                keep_d,
                                2,
                                max_depth,
                                1,
                                pseed ^ ((keep_d as u64) * 131),
                                usize::MAX,
                            ) {
                                let back = transpose_gf2_depth_aware(&dlp, 0);
                                if back.max_depth() <= max_depth {
                                    out.push(back);
                                }
                            }
                        }
                    }
                }
            }
            out
        });
        for list in seed_res {
            for c in list {
                push_cand(c);
            }
        }
    }
    pool.sort_unstable_by_key(|t| (t.0, t.1));
    let top_k = if fast_budget {
        2
    } else if opts.num_trials >= 24 {
        10
    } else {
        4
    };
    let top: Vec<Gf2Circuit> = pool.into_iter().take(top_k).map(|t| t.2).collect();
    if top.is_empty() {
        return None;
    }
    let opt_pool = par_eval_indexed(top.len(), opts.parallel && top.len() >= 2, |pi| {
        optimize_gf2_depth_u64(
            &top[pi],
            max_depth,
            Gf2RewriteV3Options {
                max_depth: Some(max_depth),
                seed: opts
                    .seed
                    .wrapping_add(((pi + 1) as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9)),
                parallel: false,
                max_rounds: if fast_budget {
                    1
                } else if max_depth <= 3 {
                    4
                } else {
                    3
                },
                ripup_probes: if fast_budget {
                    6
                } else if cols >= 24 {
                    if max_depth <= 3 {
                        48
                    } else {
                        32
                    }
                } else {
                    16
                },
            },
        )
    });
    let mut best: Option<Gf2Circuit> = None;
    let mut best_n = usize::MAX;
    for c in opt_pool {
        accept_circuit(c, Some(max_depth), &mut best, &mut best_n);
    }
    if let Some(w) = best {
        if opts.num_trials >= 24 {
            let boosted =
                depth_plateau_boost_u64(&w, max_depth, opts.seed ^ 0xDE97_B005, opts.parallel);
            if boosted.max_depth() <= max_depth && is_better_circuit(&boosted, &w) {
                return Some(boosted);
            }
        }
        return Some(w);
    }
    None
}
