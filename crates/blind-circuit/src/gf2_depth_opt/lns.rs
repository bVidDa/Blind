//! Depth-Safe Rip-Up LNS, Depth-Preserving Plateau Booster, Depth Projection,
//! and Unconstrained Plateau-Escaping LNS (`cols <= 64`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_depth::run_bp_from_prefix;
use super::super::gf2_lns_par::{is_better_circuit, par_eval_indexed};
use super::super::gf2_opt::transpose_gf2_circuit;
use super::super::gf2_rewrite_v3::{
    global_pair_cancel_wide, optimize_gf2_circuit_v3, transpose_gf2_guided_wide, DescBitset,
    Gf2RewriteV3Options,
};
use super::super::gf2_wide::Gf2CircuitWide;
use super::super::gf2_xor::{finalize_gf2_circuit, SplitMix64};
use super::super::gf2_xzl::extract_unique_targets;
use super::super::{Gf2Circuit, Gf2XorOp};
use super::bp::run_depth_bp_from_prefix;
use super::intersect::depth_4_to_3_pass;
use super::mitm::slack_window_mitm_u64;
use super::rebalance::transpose_gf2_depth_aware;
use super::{compact_wire_defs_u64, compute_asap_alap, slack_pair_cancel_u64, DepthDag};

pub(super) fn extract_kept_ops(best: &Gf2Circuit, rem: &[bool]) -> Option<Vec<Gf2XorOp>> {
    let (n, k) = (best.cols, best.ops.len());
    let removed_cnt = rem[n..].iter().filter(|&&b| b).count();
    if removed_cnt < 2 || removed_cnt > (k * 3) / 4 {
        return None;
    }
    let mut remap: Vec<usize> = (0..(n + k)).collect();
    let mut kept = Vec::with_capacity(k - removed_cnt);
    let mut next_r = n;
    for op in &best.ops {
        if rem[op.dst] {
            continue;
        }
        let (a, b) = (remap[op.lhs], remap[op.rhs]);
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        kept.push(Gf2XorOp {
            dst: next_r,
            lhs,
            rhs,
            mask: op.mask,
        });
        remap[op.dst] = next_r;
        next_r += 1;
    }
    Some(kept)
}

fn depth_mitm_absorb(
    basis: &mut Vec<u64>,
    depths: &mut Vec<usize>,
    mask_best: &mut FxHashMap<u64, (usize, usize)>,
    rem: &mut Vec<u64>,
    ops: &mut Vec<Gf2XorOp>,
    max_depth: usize,
) {
    loop {
        let mut prog = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if mask_best.get(&t).is_some_and(|&(_, d)| d <= max_depth) {
                rem.swap_remove(i);
                prog = true;
                continue;
            }
            let mut pair = None;
            for (u, &bu) in basis.iter().enumerate() {
                if depths[u] >= max_depth {
                    continue;
                }
                if let Some(&(v, dv)) = mask_best.get(&(t ^ bu)) {
                    if u < v && dv < max_depth {
                        pair = Some((u, v, 1 + depths[u].max(dv)));
                        break;
                    }
                }
            }
            if let Some((u, v, nd)) = pair {
                let dst = basis.len();
                ops.push(Gf2XorOp {
                    dst,
                    lhs: u,
                    rhs: v,
                    mask: t,
                });
                basis.push(t);
                depths.push(nd);
                mask_best
                    .entry(t)
                    .and_modify(|e| {
                        if nd < e.1 {
                            *e = (dst, nd);
                        }
                    })
                    .or_insert((dst, nd));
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

/// Exact depth-safe 0/1-temp MITM cone reducer (depth-aware twin of `eval_mitm_cone`).
fn eval_depth_mitm_cone(
    best: &Gf2Circuit,
    row_masks: &[u64],
    targets: &[u64],
    rem: &[bool],
    max_depth: usize,
) -> Option<Gf2Circuit> {
    let kept = extract_kept_ops(best, rem)?;
    let n = best.cols;
    let removed_cnt = best.ops.len() - kept.len();
    if removed_cnt > 22 {
        return None;
    }
    let mut basis: Vec<u64> = (0..n).map(|j| 1u64 << j).collect();
    let mut depths: Vec<usize> = vec![0usize; n];
    let mut mask_best: FxHashMap<u64, (usize, usize)> =
        (0..n).map(|j| (1u64 << j, (j, 0))).collect();
    let mut ops = kept;
    for op in &ops {
        let nd = 1 + depths[op.lhs].max(depths[op.rhs]);
        basis.push(op.mask);
        depths.push(nd);
        mask_best
            .entry(op.mask)
            .and_modify(|e| {
                if nd < e.1 {
                    *e = (op.dst, nd);
                }
            })
            .or_insert((op.dst, nd));
    }
    let mut rem_t: Vec<u64> = targets
        .iter()
        .copied()
        .filter(|t| mask_best.get(t).is_none_or(|&(_, d)| d > max_depth))
        .collect();
    let budget = removed_cnt - 1;
    let before = ops.len();
    depth_mitm_absorb(
        &mut basis,
        &mut depths,
        &mut mask_best,
        &mut rem_t,
        &mut ops,
        max_depth,
    );
    let used = ops.len() - before;
    if used > budget {
        return None;
    }
    if rem_t.is_empty() {
        let raw = finalize_gf2_circuit(best.rows, n, row_masks, ops, false);
        if raw.max_depth() <= max_depth {
            let c = slack_pair_cancel_u64(&raw, max_depth);
            if c.xor_count < best.xor_count && c.max_depth() <= max_depth {
                return Some(c);
            }
        }
        return None;
    }
    let rem_b = budget - used;
    if rem_b <= rem_t.len() || rem_b > rem_t.len() + 1 {
        return None;
    }
    let mut needed = FxHashSet::default();
    for &t in &rem_t {
        for (u, &bu) in basis.iter().enumerate() {
            if depths[u] >= max_depth {
                continue;
            }
            let v = t ^ bu;
            if v != 0 && mask_best.get(&v).is_none_or(|&(_, d)| d >= max_depth) {
                needed.insert(v);
            }
        }
    }
    let mut needed_v: Vec<u64> = needed.into_iter().collect();
    needed_v.sort_unstable();
    for v in needed_v {
        let mut pair = None;
        for (u, &bu) in basis.iter().enumerate() {
            if depths[u] + 1 >= max_depth {
                continue;
            }
            if let Some(&(w, dw)) = mask_best.get(&(v ^ bu)) {
                if u < w && dw + 1 < max_depth {
                    pair = Some((u, w, 1 + depths[u].max(dw)));
                    break;
                }
            }
        }
        if let Some((u, w, nd)) = pair {
            let (mut nb, mut nds, mut nm, mut nr, mut no) = (
                basis.clone(),
                depths.clone(),
                mask_best.clone(),
                rem_t.clone(),
                ops.clone(),
            );
            let dst = nb.len();
            no.push(Gf2XorOp {
                dst,
                lhs: u,
                rhs: w,
                mask: v,
            });
            nb.push(v);
            nds.push(nd);
            nm.entry(v)
                .and_modify(|e| {
                    if nd < e.1 {
                        *e = (dst, nd);
                    }
                })
                .or_insert((dst, nd));
            depth_mitm_absorb(&mut nb, &mut nds, &mut nm, &mut nr, &mut no, max_depth);
            if nr.is_empty() && no.len() < best.xor_count {
                let raw = finalize_gf2_circuit(best.rows, n, row_masks, no, false);
                if raw.max_depth() <= max_depth {
                    let c = slack_pair_cancel_u64(&raw, max_depth);
                    if c.xor_count < best.xor_count && c.max_depth() <= max_depth {
                        return Some(c);
                    }
                }
            }
        }
    }
    None
}

fn build_ripup_mask(
    best: &Gf2Circuit,
    desc: &DescBitset,
    asap: &[usize],
    crit: &[usize],
    ti: usize,
    rng: &mut SplitMix64,
) -> Vec<bool> {
    let (n, k) = (best.cols, best.ops.len());
    let total = n + k;
    let mut rem = vec![false; total];
    match ti % 5 {
        0 => {
            let g = (rng.next_u64() as usize) % k;
            for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                if desc.is_desc(v, n + g) {
                    *slot = true;
                }
            }
        }
        1 => {
            let g1 = (rng.next_u64() as usize) % k;
            let g2 = (rng.next_u64() as usize) % k;
            for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                if desc.is_desc(v, n + g1) || desc.is_desc(v, n + g2) {
                    *slot = true;
                }
            }
        }
        2 if !crit.is_empty() => {
            let g = crit[(rng.next_u64() as usize) % crit.len()];
            for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                if desc.is_desc(v, n + g) {
                    *slot = true;
                }
            }
        }
        3 => {
            // Layer-2+3 ripup: keep ALL depth-1 gates (`asap <= 1`) and rip a subset of
            // depth >= 2 gates + their descendants to re-synthesize Layer 2/3 cleanly!
            let d2: Vec<usize> = (0..k).filter(|&g| asap[n + g] >= 2).collect();
            if d2.len() >= 4 {
                let n_pick = 2 + (ti % 5);
                for _ in 0..n_pick {
                    let g = d2[(rng.next_u64() as usize) % d2.len()];
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g) {
                            *slot = true;
                        }
                    }
                }
            }
        }
        _ => {
            let out_regs: Vec<usize> = best
                .output_map
                .iter()
                .filter_map(|o| o.reg.filter(|&r| r >= n))
                .collect();
            if !out_regs.is_empty() {
                let mut perm_outs = out_regs;
                for idx in (1..perm_outs.len()).rev() {
                    let j = (rng.next_u64() as usize) % (idx + 1);
                    perm_outs.swap(idx, j);
                }
                let drop_n = 4 + (ti % 9);
                let keep_cnt = perm_outs.len().saturating_sub(drop_n).max(1);
                let mut keep_out = vec![false; total];
                for &r in perm_outs.iter().take(keep_cnt) {
                    keep_out[r] = true;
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
    rem
}

/// Depth-safe rip-up-and-reinsert LNS (1-cone, 2-cone, critical-path cone, output-subset).
pub(crate) fn depth_ripup_lns_u64(
    circuit: &Gf2Circuit,
    max_depth: usize,
    seed: u64,
    num_probes: usize,
    parallel: bool,
) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 6 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return circuit.clone();
    }
    let mut best = circuit.clone();
    let mut rng = SplitMix64::new(seed);
    let mut remaining = num_probes;

    while remaining > 0 {
        let (n, k) = (best.cols, best.ops.len());
        let op_pairs: Vec<(usize, usize)> = best.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);
        let (asap, alap) = compute_asap_alap(&best, max_depth);
        let crit: Vec<usize> = (0..k).filter(|&g| asap[n + g] == alap[n + g]).collect();

        let max_wt = targets.iter().map(|t| t.count_ones()).max().unwrap_or(0);
        let probe_lim = if max_wt > 8 || max_depth >= 4 { 5 } else { 7 };
        let batch = remaining.min(24);
        let mut tasks: Vec<(Vec<bool>, u8, u64)> = Vec::with_capacity(batch);
        for ti in 0..batch {
            let pseed = rng.next_u64();
            let mode = [1u8, 2, 3, 6, 8, 9, 11, 10][ti % 8];
            let rem = build_ripup_mask(&best, &desc, &asap, &crit, ti, &mut rng);
            tasks.push((rem, mode, pseed));
        }
        remaining -= batch;

        let res = par_eval_indexed(tasks.len(), parallel && tasks.len() >= 2, |ti| {
            let (ref rem, mode, pseed) = tasks[ti];
            let mut local: Option<Gf2Circuit> =
                eval_depth_mitm_cone(&best, &row_masks, &targets, rem, max_depth);
            if let Some(kept) = extract_kept_ops(&best, rem) {
                if let Some(ops) = run_depth_bp_from_prefix(
                    n,
                    &targets,
                    &kept,
                    max_depth,
                    mode,
                    pseed,
                    best.xor_count + 2,
                    probe_lim,
                ) {
                    let raw = finalize_gf2_circuit(best.rows, n, &row_masks, ops, false);
                    if raw.max_depth() <= max_depth {
                        let cand = depth_4_to_3_pass(&raw, max_depth);
                        if cand.xor_count < best.xor_count
                            && cand.max_depth() <= max_depth
                            && local.as_ref().is_none_or(|b| is_better_circuit(&cand, b))
                        {
                            local = Some(cand);
                        } else if cand.xor_count == best.xor_count && cand.max_depth() <= max_depth
                        {
                            let w = slack_window_mitm_u64(&cand, max_depth, false);
                            if w.xor_count < best.xor_count
                                && w.max_depth() <= max_depth
                                && local.as_ref().is_none_or(|b| is_better_circuit(&w, b))
                            {
                                local = Some(w);
                            }
                        }
                    }
                }
            }
            local
        });
        let mut improved: Option<Gf2Circuit> = None;
        for c in res.into_iter().flatten() {
            if c.xor_count < best.xor_count
                && c.max_depth() <= max_depth
                && improved.as_ref().is_none_or(|b| is_better_circuit(&c, b))
            {
                improved = Some(c);
            }
        }
        if let Some(next_b) = improved {
            best = depth_4_to_3_pass(
                &slack_window_mitm_u64(&next_b, max_depth, parallel),
                max_depth,
            );
        }
    }
    best
}

/// Depth-preserving plateau-escaping booster: accepts equal-XOR sideways LNS re-syntheses,
/// applies algebraic `depth_4_to_3_pass` + depth-preserving Tellegen transposition + dual MITM/LNS,
/// strictly preserving `max_depth` and never regressing `best`.
pub(crate) fn depth_plateau_boost_u64(
    circuit: &Gf2Circuit,
    max_depth: usize,
    seed: u64,
    parallel: bool,
) -> Gf2Circuit {
    let mut best = depth_4_to_3_pass(circuit, max_depth);
    let (n, rows) = (best.cols, best.rows);
    if n < 12 || rows > 64 {
        return best;
    }
    let row_masks: Vec<u64> = best.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return best;
    }
    let can_trans = rows <= 64 && n <= 64;
    let mut frontier: Vec<Gf2Circuit> = vec![best.clone()];

    for round in 0..4 {
        let before = best.xor_count;
        let rseed = seed.wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut next_frontier: Vec<(u64, Gf2Circuit)> = Vec::new();
        let mut seen_h: FxHashSet<u64> = FxHashSet::default();
        let hash_c = |c: &Gf2Circuit| {
            let mut h = 0u64;
            for op in &c.ops {
                h ^= op.mask.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            }
            h
        };
        for f in &frontier {
            seen_h.insert(hash_c(f));
        }

        let max_wt = targets.iter().map(|t| t.count_ones()).max().unwrap_or(0);
        let probe_lim = if max_wt > 8 || max_depth >= 4 { 5 } else { 7 };
        let n_tasks = if max_depth <= 3 { 32usize } else { 16usize };
        let res = par_eval_indexed(n_tasks, parallel, |pi| {
            let base = &frontier[pi % frontier.len()];
            let k = base.ops.len();
            let op_pairs: Vec<(usize, usize)> = base.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
            let desc = DescBitset::build(n, &op_pairs);
            let (asap, alap) = compute_asap_alap(base, max_depth);
            let crit: Vec<usize> = (0..k).filter(|&g| asap[n + g] == alap[n + g]).collect();
            let mut rng =
                SplitMix64::new(rseed ^ (0xD1B5_4A32_D192_ED03u64.wrapping_mul((pi + 1) as u64)));
            let rem = build_ripup_mask(base, &desc, &asap, &crit, pi, &mut rng);
            let kept = extract_kept_ops(base, &rem)?;
            let mode = [1u8, 2, 3, 6, 8, 9, 11, 10][pi % 8];
            let ops = run_depth_bp_from_prefix(
                n,
                &targets,
                &kept,
                max_depth,
                mode,
                rng.next_u64(),
                best.xor_count + 2,
                probe_lim,
            )?;
            let raw = finalize_gf2_circuit(rows, n, &row_masks, ops, false);
            if raw.max_depth() > max_depth {
                return None;
            }
            let c1 = depth_4_to_3_pass(&raw, max_depth);
            if c1.xor_count < best.xor_count && c1.max_depth() <= max_depth {
                return Some(c1);
            }
            if c1.xor_count == best.xor_count && c1.max_depth() <= max_depth {
                let mut w =
                    depth_4_to_3_pass(&slack_window_mitm_u64(&c1, max_depth, false), max_depth);
                if w.xor_count < best.xor_count && w.max_depth() <= max_depth {
                    return Some(w);
                }
                if can_trans {
                    let dual = transpose_gf2_depth_aware(&w, rng.next_u64());
                    if dual.max_depth() <= max_depth {
                        let d_opt = depth_4_to_3_pass(
                            &slack_window_mitm_u64(&dual, max_depth, false),
                            max_depth,
                        );
                        let back = transpose_gf2_depth_aware(&d_opt, 0);
                        if back.max_depth() <= max_depth {
                            let b_opt = depth_4_to_3_pass(
                                &slack_window_mitm_u64(&back, max_depth, false),
                                max_depth,
                            );
                            if b_opt.max_depth() <= max_depth && b_opt.xor_count <= w.xor_count {
                                w = b_opt;
                            }
                        }
                    }
                }
                return Some(w);
            }
            None
        });

        for c in res.into_iter().flatten() {
            if c.max_depth() > max_depth {
                continue;
            }
            if is_better_circuit(&c, &best) {
                best =
                    depth_4_to_3_pass(&slack_window_mitm_u64(&c, max_depth, parallel), max_depth);
            } else if c.xor_count == best.xor_count {
                let h = hash_c(&c);
                if seen_h.insert(h) {
                    next_frontier.push((h, c));
                }
            }
        }
        if best.xor_count < before {
            frontier = vec![best.clone()];
        } else if !next_frontier.is_empty() {
            next_frontier.sort_unstable_by_key(|t| t.0);
            frontier = vec![best.clone()];
            for (_, c) in next_frontier.into_iter().take(3) {
                frontier.push(c);
            }
        } else {
            break;
        }
    }
    best
}

/// Projects an unconstrained low-XOR circuit onto `max_depth` by retaining gates feeding
/// already depth-valid outputs and completing via Depth-BP.
pub(crate) fn project_to_depth(
    circuit: &Gf2Circuit,
    row_masks: &[u64],
    targets: &[u64],
    max_depth: usize,
    seed: u64,
    cap: usize,
) -> Option<Gf2Circuit> {
    if circuit.max_depth() <= max_depth {
        return Some(circuit.clone());
    }
    let (asap, _) = compute_asap_alap(circuit, max_depth);
    let n = circuit.cols;
    let total = n + circuit.ops.len();
    let mut keep = vec![false; total];
    for o in &circuit.output_map {
        if let Some(r) = o.reg {
            if asap[r] <= max_depth {
                keep[r] = true;
            }
        }
    }
    for op in circuit.ops.iter().rev() {
        if keep[op.dst] {
            keep[op.lhs] = true;
            keep[op.rhs] = true;
        }
    }
    let mut remap = vec![usize::MAX; total];
    for (j, slot) in remap.iter_mut().enumerate().take(n) {
        *slot = j;
    }
    let mut prefix = Vec::new();
    let mut next_r = n;
    for op in &circuit.ops {
        if keep[op.dst]
            && asap[op.dst] <= max_depth
            && remap[op.lhs] != usize::MAX
            && remap[op.rhs] != usize::MAX
        {
            let (a, b) = (remap[op.lhs], remap[op.rhs]);
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            prefix.push(Gf2XorOp {
                dst: next_r,
                lhs,
                rhs,
                mask: op.mask,
            });
            remap[op.dst] = next_r;
            next_r += 1;
        }
    }
    let ops = run_depth_bp_from_prefix(n, targets, &prefix, max_depth, 1, seed, cap, 6)?;
    let c = finalize_gf2_circuit(circuit.rows, n, row_masks, ops, false);
    (c.max_depth() <= max_depth).then_some(c)
}

/// Projects an optimal unconstrained circuit onto `max_depth` by retaining ALL gates at
/// depth `<= keep_d` (or only fanout >= `min_fo` gates at depth `<= keep_d`) and completing
/// the upper layers with exact Depth-BP (e.g. keeps optimal Layer-1/2 of 91-XOR AES or
/// 96-XOR InvAES and synthesizes exact depth-3/4/5 upper layers!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn project_layer_prefix_to_depth(
    circuit: &Gf2Circuit,
    row_masks: &[u64],
    targets: &[u64],
    keep_d: usize,
    min_fo: usize,
    max_depth: usize,
    bp_mode: u8,
    seed: u64,
    cap: usize,
) -> Option<Gf2Circuit> {
    if keep_d == 0 || keep_d >= max_depth {
        return None;
    }
    let (asap, _) = compute_asap_alap(circuit, max_depth);
    let n = circuit.cols;
    let total = n + circuit.ops.len();
    let mut fo = vec![0usize; total];
    for op in &circuit.ops {
        fo[op.lhs] += 1;
        fo[op.rhs] += 1;
    }
    for o in &circuit.output_map {
        if let Some(r) = o.reg {
            fo[r] += 1;
        }
    }
    let mut keep = vec![false; total];
    for op in &circuit.ops {
        if asap[op.dst] <= keep_d && fo[op.dst] >= min_fo {
            keep[op.dst] = true;
        }
    }
    for op in circuit.ops.iter().rev() {
        if keep[op.dst] {
            keep[op.lhs] = true;
            keep[op.rhs] = true;
        }
    }
    let mut remap = vec![usize::MAX; total];
    for (j, slot) in remap.iter_mut().enumerate().take(n) {
        *slot = j;
    }
    let mut prefix = Vec::new();
    let mut next_r = n;
    for op in &circuit.ops {
        if keep[op.dst]
            && asap[op.dst] <= keep_d
            && remap[op.lhs] != usize::MAX
            && remap[op.rhs] != usize::MAX
        {
            let (a, b) = (remap[op.lhs], remap[op.rhs]);
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            prefix.push(Gf2XorOp {
                dst: next_r,
                lhs,
                rhs,
                mask: op.mask,
            });
            remap[op.dst] = next_r;
            next_r += 1;
        }
    }
    if prefix.is_empty() {
        return None;
    }
    let probe_lim = if targets.iter().map(|t| t.count_ones()).max().unwrap_or(0) > 8 {
        5
    } else {
        7
    };
    let ops = run_depth_bp_from_prefix(
        n, targets, &prefix, max_depth, bp_mode, seed, cap, probe_lim,
    )?;
    let c = finalize_gf2_circuit(circuit.rows, n, row_masks, ops, false);
    (c.max_depth() <= max_depth).then_some(c)
}

/// Unconstrained plateau-escaping booster (`cols <= 48`): allows equal-cost (+1) LNS completions
/// followed by pair-cancellation + guided Tellegen transpose to escape plateaus (e.g. AES 92 -> 91).
pub(crate) fn boost_unconstrained_u64(
    circuit: &Gf2Circuit,
    seed: u64,
    parallel: bool,
) -> Gf2Circuit {
    let mut best = circuit.clone();
    let (n, rows) = (best.cols, best.rows);
    if n < 12 || rows > 64 {
        return best;
    }
    let row_masks: Vec<u64> = best.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return best;
    }
    let can_trans = rows <= 64 && n <= 64;
    for round in 0..3 {
        let before = best.xor_count;
        let rseed = seed.wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let k = best.ops.len();
        let total = n + k;
        let op_pairs: Vec<(usize, usize)> = best.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);
        let res = par_eval_indexed(24, parallel, |pi| {
            let mut rng =
                SplitMix64::new(rseed ^ (0xD1B5_4A32_D192_ED03u64.wrapping_mul((pi + 1) as u64)));
            let mut rem = vec![false; total];
            let g1 = (rng.next_u64() as usize) % k;
            let g2 = (rng.next_u64() as usize) % k;
            for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                if desc.is_desc(v, n + g1) || (pi % 2 == 1 && desc.is_desc(v, n + g2)) {
                    *slot = true;
                }
            }
            let kept = extract_kept_ops(&best, &rem)?;
            let mode = [1u8, 2, 3, 5, 6, 7][pi % 6];
            let ops = run_bp_from_prefix(
                n,
                &targets,
                &kept,
                mode,
                rng.next_u64(),
                best.xor_count + 2,
                5,
            )?;
            let raw = finalize_gf2_circuit(rows, n, &row_masks, ops, false);
            let c1 = global_pair_cancel_wide(&Gf2CircuitWide::from_gf2_circuit(&raw), None)
                .to_gf2_circuit()?;
            if c1.xor_count < best.xor_count {
                return Some(c1);
            }
            if c1.xor_count == best.xor_count && can_trans {
                let dual = transpose_gf2_guided_wide(&Gf2CircuitWide::from_gf2_circuit(&c1), 0)
                    .to_gf2_circuit()?;
                let d_opt = optimize_gf2_circuit_v3(
                    &dual,
                    Gf2RewriteV3Options {
                        max_depth: None,
                        seed: rng.next_u64(),
                        parallel: false,
                        max_rounds: 1,
                        ripup_probes: 0,
                    },
                );
                let back = transpose_gf2_circuit(&d_opt);
                let b_opt = global_pair_cancel_wide(&Gf2CircuitWide::from_gf2_circuit(&back), None)
                    .to_gf2_circuit()?;
                if b_opt.xor_count < best.xor_count {
                    return Some(b_opt);
                }
            }
            None
        });
        for c in res.into_iter().flatten() {
            if is_better_circuit(&c, &best) {
                best = optimize_gf2_circuit_v3(
                    &c,
                    Gf2RewriteV3Options {
                        max_depth: None,
                        seed: rseed ^ 0x55AA_33CC,
                        parallel,
                        max_rounds: 2,
                        ripup_probes: 16,
                    },
                );
            }
        }
        if best.xor_count == before {
            break;
        }
    }
    best
}

/// Depth-safe neutral & critical-path depth-reducing basis kick.
pub(crate) fn slack_neutral_kick_u64(
    circuit: &Gf2Circuit,
    max_depth: usize,
    seed: u64,
    num_swaps: usize,
) -> Gf2Circuit {
    let mut cur = circuit.clone();
    let n = cur.cols;
    let mut rng = SplitMix64::new(seed);
    for step_idx in 0..num_swaps {
        let k = cur.ops.len();
        if k < 4 {
            break;
        }
        let dag = DepthDag::build(&cur, max_depth);
        let total = n + k;
        let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();
        let start = (rng.next_u64() as usize) % k;
        let prefer_reduce = step_idx == 0;
        let mut swapped = false;
        for off in 0..k {
            let h = (start + off) % k;
            let op = cur.ops[h];
            let h_reg = n + h;
            let dl = if prefer_reduce && dag.alap[h_reg] == dag.asap[h_reg] {
                dag.asap[h_reg].saturating_sub(1)
            } else {
                dag.alap[h_reg]
            };
            if dl == 0 {
                continue;
            }
            let mut alts = Vec::new();
            for (u, &ru) in dag.regs.iter().enumerate() {
                if dag.asap[u] >= dl || dag.desc.is_desc(u, h_reg) {
                    continue;
                }
                if let Some(&(v, dv)) = dag.mask_best.get(&(ru ^ op.mask)) {
                    if u < v && dv < dl && !dag.desc.is_desc(v, h_reg) && (u, v) != (op.lhs, op.rhs)
                    {
                        alts.push((u, v));
                    }
                }
            }
            if alts.is_empty() {
                continue;
            }
            let (u, v) = alts[(rng.next_u64() as usize) % alts.len()];
            let mut wire_defs: Vec<Option<(usize, usize)>> = vec![None; total];
            for (idx, o) in cur.ops.iter().enumerate() {
                wire_defs[n + idx] = Some((o.lhs, o.rhs));
            }
            wire_defs[h_reg] = Some((u, v));
            if let Some(cand) = compact_wire_defs_u64(&cur, &wire_defs, &out_wires) {
                if cand.xor_count <= cur.xor_count && cand.max_depth() <= max_depth {
                    cur = cand;
                    swapped = true;
                    break;
                }
            }
        }
        if !swapped && !prefer_reduce {
            break;
        }
    }
    cur
}
