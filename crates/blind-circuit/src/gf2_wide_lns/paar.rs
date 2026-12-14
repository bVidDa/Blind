//! Wide `u128` Two-Sided Peel + Multi-Wire Intersection CSE + MITM/Shared-Temp Finisher (`cols <= 128`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_lns_par::par_eval_indexed;
use super::super::gf2_wide::{
    compact_gf2_circuit_wide, transpose_gf2_circuit_wide, Gf2CircuitWide, Gf2OutputWide,
    Gf2XorOpWide,
};
use super::super::gf2_xor::{run_bp_incremental_64, SplitMix64};
use super::super::gf2_xzl::extract_unique_targets;
use super::commute::{commute_reduce_wide, transpose_masks_u128, window_reopt_ops_wide};

fn emit_wide_gate(
    regs: &mut Vec<u128>,
    mask_to_reg: &mut FxHashMap<u128, usize>,
    ops: &mut Vec<Gf2XorOpWide>,
    a: usize,
    b: usize,
) -> usize {
    let mask = regs[a] ^ regs[b];
    if let Some(&ex) = mask_to_reg.get(&mask) {
        ex
    } else {
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        let dst = regs.len();
        ops.push(Gf2XorOpWide {
            dst,
            lhs,
            rhs,
            mask,
        });
        regs.push(mask);
        mask_to_reg.insert(mask, dst);
        dst
    }
}

/// Multi-wire Intersection CSE + Randomized Paar CSE + exact `u128` 0/1-gate MITM & Shared-Temp
/// finisher for wide residual matrices (`cols <= 128`, e.g. Whirlpool 64x64 & Khazad 64x64).
#[allow(clippy::too_many_arguments)]
fn paar_intersection_finish_wide(
    rows: usize,
    cols: usize,
    orig_masks: &[u128],
    r_mat: &[u128],
    col_ops: &[(usize, usize)],
    row_ops: &[(usize, usize)],
    use_intersections: bool,
    slack_pair: u32,
    seed: u64,
) -> Gf2CircuitWide {
    let mut regs: Vec<u128> = (0..cols).map(|j| 1u128 << j).collect();
    let mut mask_to_reg: FxHashMap<u128, usize> =
        regs.iter().enumerate().map(|(j, &m)| (m, j)).collect();
    let mut ops: Vec<Gf2XorOpWide> = Vec::with_capacity(cols * 7);

    let mut cur_col: Vec<usize> = (0..cols).collect();
    for &(i, j) in col_ops {
        let dst = emit_wide_gate(
            &mut regs,
            &mut mask_to_reg,
            &mut ops,
            cur_col[j],
            cur_col[i],
        );
        cur_col[j] = dst;
    }

    // Fast exact Boyar-Peralta completion for sparse peeled `cols <= 64` residuals (`E_col -> BP -> E_row`!):
    // Runs on `cols` fresh basis variables (zero prefix bloat!) so Whirlpool/Khazad 64x64 get full BP cancellation!
    let res_max_w = r_mat.iter().map(|r| r.count_ones()).max().unwrap_or(0);
    if cols <= 64 && rows <= 64 && res_max_w <= 7 && res_max_w > 1 {
        let rows_u64: Vec<u64> = r_mat.iter().map(|&r| r as u64).collect();
        let tgs = extract_unique_targets(&rows_u64);
        if tgs.len() <= 64 {
            let bp_mode = [1u8, 2, 3, 5][(seed as usize) % 4];
            if let Some(bp_ops) =
                run_bp_incremental_64(cols, &tgs, bp_mode, seed ^ 0xB4B4, cols * 5)
            {
                let mut bp_map: Vec<usize> = cur_col.clone();
                let mut lmap: FxHashMap<u128, usize> =
                    (0..cols).map(|j| (1u128 << j, cur_col[j])).collect();
                for op in &bp_ops {
                    let dst = emit_wide_gate(
                        &mut regs,
                        &mut mask_to_reg,
                        &mut ops,
                        bp_map[op.lhs],
                        bp_map[op.rhs],
                    );
                    bp_map.push(dst);
                    lmap.entry(u128::from(op.mask)).or_insert(dst);
                }
                let mut row_reg: Vec<Option<usize>> = r_mat
                    .iter()
                    .map(|&m| if m == 0 { None } else { lmap.get(&m).copied() })
                    .collect();
                for &(i, j) in row_ops.iter().rev() {
                    row_reg[i] = match (row_reg[i], row_reg[j]) {
                        (a, None) => a,
                        (None, b) => b,
                        (Some(a), Some(b)) if regs[a] == regs[b] => None,
                        (Some(a), Some(b)) => {
                            Some(emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, a, b))
                        }
                    };
                }
                let output_map = orig_masks
                    .iter()
                    .enumerate()
                    .map(|(r, &target_mask)| Gf2OutputWide {
                        target_mask,
                        reg: if target_mask == 0 { None } else { row_reg[r] },
                    })
                    .collect();
                let xor_count = ops.len();
                return compact_gf2_circuit_wide(&Gf2CircuitWide {
                    rows,
                    cols,
                    ops,
                    output_map,
                    xor_count,
                    proved_optimal: false,
                });
            }
        }
    }

    let n_words = rows.div_ceil(64);
    let mut col_bits: Vec<Vec<u64>> = vec![vec![0u64; n_words]; regs.len()];
    let mut row_terms: Vec<Vec<usize>> = vec![Vec::new(); rows];
    let mut target_w: Vec<u128> = vec![0u128; rows];
    for (r, &rm) in r_mat.iter().enumerate() {
        let mut m = rm;
        while m != 0 {
            let c = m.trailing_zeros() as usize;
            m &= m - 1;
            let w = cur_col[c];
            col_bits[w][r / 64] |= 1u64 << (r % 64);
            row_terms[r].push(w);
            target_w[r] ^= regs[w];
        }
    }
    let mut rng = SplitMix64::new(seed);

    // Helper: Full-Row + Primary-Input Cancellation-Paar (`c_paar_wide`):
    // Checks BOTH primary-input cancellation (`in_bits ^ m`) AND full-row cancellation
    // (`target_w[r] ^ m`, replacing the entire row with `{dst} U bits(target_w[r] ^ m)` when strictly shorter!).
    let apply_cpaar = |dst: usize,
                       m: u128,
                       col_bits: &mut Vec<Vec<u64>>,
                       row_terms: &mut Vec<Vec<usize>>,
                       target_w: &[u128],
                       cols: usize,
                       n_words: usize| {
        if m.count_ones() < 3 {
            return;
        }
        if dst >= col_bits.len() {
            col_bits.resize(dst + 1, vec![0u64; n_words]);
        }
        for (r, ts) in row_terms.iter_mut().enumerate() {
            let (w_idx, bit) = (r / 64, 1u64 << (r % 64));
            // 1. Full-row cancellation against `target_w[r]`.
            let full_after = target_w[r] ^ m;
            if (full_after.count_ones() as usize) + 1 < ts.len() {
                for &old_t in ts.iter() {
                    col_bits[old_t][w_idx] &= !bit;
                }
                ts.clear();
                let mut ab = full_after;
                while ab != 0 {
                    let c = ab.trailing_zeros() as usize;
                    ab &= ab - 1;
                    ts.push(c);
                    col_bits[c][w_idx] |= bit;
                }
                ts.push(dst);
                col_bits[dst][w_idx] |= bit;
                continue;
            }
            // 2. Partial cancellation on remaining primary-input bits.
            let mut in_bits = 0u128;
            for &t in ts.iter() {
                if t < cols {
                    in_bits |= 1u128 << t;
                }
            }
            let cur_pc = in_bits.count_ones();
            if cur_pc < 2 {
                continue;
            }
            let after = in_bits ^ m;
            if after.count_ones() + 1 < cur_pc {
                let mut rm_b = in_bits & !after;
                while rm_b != 0 {
                    let c = rm_b.trailing_zeros() as usize;
                    rm_b &= rm_b - 1;
                    col_bits[c][w_idx] &= !bit;
                }
                let mut add_b = after & !in_bits;
                while add_b != 0 {
                    let c = add_b.trailing_zeros() as usize;
                    add_b &= add_b - 1;
                    col_bits[c][w_idx] |= bit;
                }
                ts.retain(|&t| t >= cols);
                let mut ab = after;
                while ab != 0 {
                    let c = ab.trailing_zeros() as usize;
                    ab &= ab - 1;
                    ts.push(c);
                }
                if let Some(pos) = ts.iter().position(|&t| t == dst) {
                    ts.swap_remove(pos);
                    col_bits[dst][w_idx] &= !bit;
                } else {
                    ts.push(dst);
                    col_bits[dst][w_idx] |= bit;
                }
            }
        }
    };
    let can_cpaar = col_ops.is_empty();

    // Optional Phase 0: Extract large multi-wire row-pair intersections (`|S| >= 3`) first!
    if use_intersections {
        for _ in 0..96 {
            let mut best_sav = 1u32;
            let mut best_sets: Vec<Vec<usize>> = Vec::new();
            let mut seen_s: FxHashSet<Vec<usize>> = FxHashSet::default();
            for r1 in 0..rows {
                if row_terms[r1].len() < 3 {
                    continue;
                }
                for r2 in (r1 + 1)..rows {
                    if row_terms[r2].len() < 3 {
                        continue;
                    }
                    let mut inter: Vec<usize> = row_terms[r1]
                        .iter()
                        .copied()
                        .filter(|w| row_terms[r2].contains(w))
                        .collect();
                    if inter.len() < 3 {
                        continue;
                    }
                    inter.sort_unstable();
                    if !seen_s.insert(inter.clone()) {
                        continue;
                    }
                    let mut cnt = 0u32;
                    for ts in &row_terms {
                        if ts.len() >= inter.len() && inter.iter().all(|w| ts.contains(w)) {
                            cnt += 1;
                        }
                    }
                    if cnt < 2 {
                        continue;
                    }
                    let sav = ((inter.len() as u32) - 1) * (cnt - 1);
                    if sav > best_sav {
                        best_sav = sav;
                        best_sets.clear();
                        best_sets.push(inter);
                    } else if sav == best_sav && best_sets.len() < 16 {
                        best_sets.push(inter);
                    }
                }
            }
            if best_sets.is_empty() || best_sav < 3 {
                break;
            }
            let chosen = best_sets[(rng.next_u64() as usize) % best_sets.len()].clone();
            // Build `chosen` via free-reuse + GLOBAL-FREQUENCY-AWARE pair selection
            // (prefers internal pairs `(u, v)` shared by the MOST rows in `col_bits`, and
            // immediately substitutes reusable intermediate pairs into all other matching rows!).
            let mut ts = chosen.clone();
            while ts.len() >= 2 {
                let mut free = None;
                'fscan: for p in 0..ts.len() {
                    for q in (p + 1)..ts.len() {
                        let x = regs[ts[p]] ^ regs[ts[q]];
                        if x == 0 || mask_to_reg.contains_key(&x) {
                            free = Some((p, q));
                            break 'fscan;
                        }
                    }
                }
                let (a, b) = if let Some((p, q)) = free {
                    let b = ts.swap_remove(q);
                    let a = ts.swap_remove(p);
                    (a, b)
                } else {
                    let mut best_pq: Option<(u32, usize, usize)> = None;
                    for p in 0..ts.len() {
                        let bp = &col_bits[ts[p]];
                        for q in (p + 1)..ts.len() {
                            let bq = &col_bits[ts[q]];
                            let mut c = 0u32;
                            for w in 0..n_words {
                                c += (bp[w] & bq[w]).count_ones();
                            }
                            if best_pq.is_none_or(|b| c > b.0) {
                                best_pq = Some((c, p, q));
                            }
                        }
                    }
                    let (_, p, q) = best_pq.unwrap();
                    let b = ts.swap_remove(q);
                    let a = ts.swap_remove(p);
                    (a, b)
                };
                if regs[a] == regs[b] {
                    continue;
                }
                let dst = emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, a, b);
                if dst >= col_bits.len() {
                    col_bits.resize(dst + 1, vec![0u64; n_words]);
                }
                if !ts.is_empty() {
                    for (r, rts) in row_terms.iter_mut().enumerate() {
                        if !(rts.len() >= chosen.len() && chosen.iter().all(|w| rts.contains(w)))
                            && rts.contains(&a)
                            && rts.contains(&b)
                        {
                            let (w_idx, bit) = (r / 64, 1u64 << (r % 64));
                            col_bits[a][w_idx] &= !bit;
                            col_bits[b][w_idx] &= !bit;
                            col_bits[dst][w_idx] |= bit;
                            rts.retain(|&t| t != a && t != b);
                            rts.push(dst);
                        }
                    }
                }
                ts.push(dst);
            }
            if let Some(dst) = ts.pop() {
                if dst >= col_bits.len() {
                    col_bits.resize(dst + 1, vec![0u64; n_words]);
                }
                for (r, rts) in row_terms.iter_mut().enumerate() {
                    if rts.len() >= chosen.len() && chosen.iter().all(|w| rts.contains(w)) {
                        let (w_idx, bit) = (r / 64, 1u64 << (r % 64));
                        for &cw in &chosen {
                            col_bits[cw][w_idx] &= !bit;
                        }
                        col_bits[dst][w_idx] |= bit;
                        rts.retain(|w| !chosen.contains(w));
                        rts.push(dst);
                    }
                }
                if can_cpaar {
                    apply_cpaar(
                        dst,
                        regs[dst],
                        &mut col_bits,
                        &mut row_terms,
                        &target_w,
                        cols,
                        n_words,
                    );
                }
            }
        }
    }

    let mut active_cols: Vec<usize> = (0..col_bits.len())
        .filter(|&c| col_bits[c].iter().any(|&w| w != 0))
        .collect();

    // Phase 1: Randomized Paar CSE (with optional slack `best_cnt - slack_pair`).
    loop {
        let mut max_cnt = 1u32;
        let mut top_pairs: Vec<(u32, usize, usize)> = Vec::new();
        let n_act = active_cols.len();
        for i in 0..n_act {
            let ci = active_cols[i];
            let bi = &col_bits[ci];
            for &cj in &active_cols[(i + 1)..n_act] {
                let bj = &col_bits[cj];
                let mut cnt = 0u32;
                for w in 0..n_words {
                    cnt += (bi[w] & bj[w]).count_ones();
                }
                if cnt > max_cnt {
                    max_cnt = cnt;
                    let keep = max_cnt.saturating_sub(slack_pair).max(2);
                    top_pairs.retain(|p| p.0 >= keep);
                    top_pairs.push((cnt, ci, cj));
                } else if cnt >= max_cnt.saturating_sub(slack_pair).max(2) && top_pairs.len() < 24 {
                    top_pairs.push((cnt, ci, cj));
                }
            }
        }
        if top_pairs.is_empty() {
            break;
        }
        // Prefer any pair whose XOR mask ALREADY exists in `mask_to_reg` (0-cost free reuse!),
        // otherwise randomize across top-frequency pairs.
        let free_pair = top_pairs
            .iter()
            .copied()
            .find(|&(_, a, b)| mask_to_reg.contains_key(&(regs[a] ^ regs[b])));
        let (_, a, b) =
            free_pair.unwrap_or_else(|| top_pairs[(rng.next_u64() as usize) % top_pairs.len()]);
        let dst = emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, a, b);
        if dst >= col_bits.len() {
            col_bits.resize(dst + 1, vec![0u64; n_words]);
        }
        for w in 0..n_words {
            let mut common = col_bits[a][w] & col_bits[b][w];
            while common != 0 {
                let r = w * 64 + (common.trailing_zeros() as usize);
                common &= common - 1;
                let bit = 1u64 << (r % 64);
                col_bits[a][w] &= !bit;
                col_bits[b][w] &= !bit;
                col_bits[dst][w] |= bit;
                row_terms[r].retain(|&t| t != a && t != b);
                row_terms[r].push(dst);
            }
        }
        if can_cpaar && regs[dst].count_ones() >= 3 {
            apply_cpaar(
                dst,
                regs[dst],
                &mut col_bits,
                &mut row_terms,
                &target_w,
                cols,
                n_words,
            );
            active_cols = (0..col_bits.len())
                .filter(|&c| col_bits[c].iter().any(|&w| w != 0))
                .collect();
        } else {
            if !active_cols.contains(&dst) {
                active_cols.push(dst);
            }
            active_cols.retain(|&c| col_bits[c].iter().any(|&w| w != 0));
        }
    }

    // Phase 2: Exact `u128` 0/1-gate MITM absorption + shared-temp discovery across residual rows.
    let mut row_reg: Vec<Option<usize>> = vec![None; rows];
    let mut rem_rows: Vec<usize> = Vec::new();
    for r in 0..rows {
        if target_w[r] == 0 {
            continue;
        }
        if let Some(&ex) = mask_to_reg.get(&target_w[r]) {
            row_reg[r] = Some(ex);
        } else {
            rem_rows.push(r);
        }
    }

    while !rem_rows.is_empty() {
        let mut prog = true;
        while prog {
            prog = false;
            let mut i = 0;
            while i < rem_rows.len() {
                let r = rem_rows[i];
                let t = target_w[r];
                if let Some(&ex) = mask_to_reg.get(&t) {
                    row_reg[r] = Some(ex);
                    rem_rows.swap_remove(i);
                    prog = true;
                    continue;
                }
                let mut pair = None;
                for (u, &ru) in regs.iter().enumerate() {
                    if let Some(&v) = mask_to_reg.get(&(t ^ ru)) {
                        if u < v {
                            pair = Some((u, v));
                            break;
                        }
                    }
                }
                if let Some((u, v)) = pair {
                    let dst = emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, u, v);
                    row_reg[r] = Some(dst);
                    rem_rows.swap_remove(i);
                    prog = true;
                } else {
                    i += 1;
                }
            }
        }
        if rem_rows.is_empty() {
            break;
        }
        let mut freq: FxHashMap<u128, u32> = FxHashMap::default();
        if rem_rows.len() <= 40 {
            for &r in &rem_rows {
                let t = target_w[r];
                for &ru in &regs {
                    let z = t ^ ru;
                    if z != 0 && !mask_to_reg.contains_key(&z) {
                        *freq.entry(z).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut shared: Vec<(u32, u128)> = freq
            .iter()
            .filter(|&(_, &c)| c >= 2)
            .map(|(&z, &c)| (c, z))
            .collect();
        shared.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut added_shared = false;
        for &(_, z) in shared.iter().take(48) {
            let mut pair = None;
            for (u, &ru) in regs.iter().enumerate() {
                if let Some(&v) = mask_to_reg.get(&(z ^ ru)) {
                    if u < v {
                        pair = Some((u, v));
                        break;
                    }
                }
            }
            if let Some((u, v)) = pair {
                emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, u, v);
                added_shared = true;
                break;
            }
        }
        if added_shared {
            continue;
        }
        let mut best_step: Option<(u32, usize, usize, usize)> = None;
        for &r in &rem_rows {
            let ts = &row_terms[r];
            for p in 0..ts.len() {
                for q in (p + 1)..ts.len() {
                    let (a, b) = (ts[p], ts[q]);
                    let x = regs[a] ^ regs[b];
                    if x == 0 {
                        continue;
                    }
                    let sc = freq.get(&x).copied().unwrap_or(0)
                        + u32::from(mask_to_reg.contains_key(&x)) * 100
                        + u32::from(ts.len() == 3) * 2;
                    if best_step.is_none_or(|bs| sc > bs.0) {
                        best_step = Some((sc, r, a, b));
                    }
                }
            }
        }
        if let Some((_, r, a, b)) = best_step {
            let dst = emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, a, b);
            row_terms[r].retain(|&t| t != a && t != b);
            row_terms[r].push(dst);
            if row_terms[r].len() == 1 {
                row_reg[r] = Some(row_terms[r][0]);
                rem_rows.retain(|&x| x != r);
            }
        } else {
            break;
        }
    }

    for &(i, j) in row_ops.iter().rev() {
        row_reg[i] = match (row_reg[i], row_reg[j]) {
            (a, None) => a,
            (None, b) => b,
            (Some(a), Some(b)) if regs[a] == regs[b] => None,
            (Some(a), Some(b)) => Some(emit_wide_gate(&mut regs, &mut mask_to_reg, &mut ops, a, b)),
        };
    }
    let output_map = orig_masks
        .iter()
        .enumerate()
        .map(|(r, &target_mask)| Gf2OutputWide {
            target_mask,
            reg: if target_mask == 0 { None } else { row_reg[r] },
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

/// Fast deterministic parallel Two-Sided Peel + Intersection/Paar-Cancel Pool (`cols <= 128`).
pub(crate) fn twosided_peel_bp_wide(
    n: usize,
    row_masks: &[u128],
    num_trials: usize,
    max_pool: usize,
    seed: u64,
    parallel: bool,
) -> Vec<Gf2CircuitWide> {
    if !(16..=128).contains(&n) || row_masks.len() != n {
        return Vec::new();
    }
    let t_masks = transpose_masks_u128(n, row_masks);
    let res = par_eval_indexed(num_trials, parallel && num_trials >= 2, |ti| {
        let tseed = seed.wrapping_add((ti as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut rng = SplitMix64::new(tseed);
        let do_trans = ti % 2 == 1;
        let base = if do_trans { &t_masks } else { row_masks };

        let peel_budget = match ti % 8 {
            0..=3 => 0usize,
            4 => n / 2,
            5 => n,
            6 => (n * 3) / 2,
            _ => n * 3,
        };
        let target_max_w = if ti % 8 >= 6 { 5u32 } else { 6u32 };
        let mut rows = base.to_vec();
        let mut cols_m = if peel_budget > 0 {
            transpose_masks_u128(n, &rows)
        } else {
            Vec::new()
        };
        let (mut r_ops, mut c_ops) = (Vec::new(), Vec::new());
        let mut cands: Vec<(bool, usize, usize)> = Vec::with_capacity(32);
        let mut last_m: Option<(bool, usize, usize)> = None;
        let mut stall = 0usize;

        for _ in 0..peel_budget {
            let cur_max_w = rows.iter().map(|r| r.count_ones()).max().unwrap_or(0);
            if cur_max_w <= target_max_w {
                break;
            }
            let (mut max_g, mut seen) = (i32::MIN, 0u64);
            cands.clear();
            for (is_col, arr) in [(false, &rows), (true, &cols_m)] {
                for (i, &ai) in arr.iter().enumerate() {
                    let wi = ai.count_ones() as i32;
                    if wi <= 2 {
                        continue;
                    }
                    for (j, &aj) in arr.iter().enumerate() {
                        if i == j || last_m == Some((is_col, i, j)) {
                            continue;
                        }
                        let g = wi - ((ai ^ aj).count_ones() as i32);
                        if g > max_g {
                            max_g = g;
                            seen = 1;
                            cands.clear();
                            cands.push((is_col, i, j));
                        } else if g == max_g {
                            seen += 1;
                            if cands.len() < 32 {
                                cands.push((is_col, i, j));
                            } else {
                                let slot = (rng.next_u64() % seen) as usize;
                                if slot < 32 {
                                    cands[slot] = (is_col, i, j);
                                }
                            }
                        }
                    }
                }
            }
            if max_g < 0 || (max_g == 0 && stall >= 4) || cands.is_empty() {
                break;
            }
            let (is_col, i, j) = cands[(rng.next_u64() as usize) % cands.len()];
            last_m = Some((is_col, i, j));
            stall = if max_g > 0 { 0 } else { stall + 1 };
            if is_col {
                let cj = cols_m[j];
                cols_m[i] ^= cj;
                let bit_i = 1u128 << i;
                let mut m = cj;
                while m != 0 {
                    let r = m.trailing_zeros() as usize;
                    rows[r] ^= bit_i;
                    m &= m - 1;
                }
                c_ops.push((i, j));
            } else {
                let rj = rows[j];
                rows[i] ^= rj;
                let bit_i = 1u128 << i;
                let mut m = rj;
                while m != 0 {
                    let c = m.trailing_zeros() as usize;
                    cols_m[c] ^= bit_i;
                    m &= m - 1;
                }
                r_ops.push((i, j));
            }
        }
        if r_ops.len() + c_ops.len() > 24 {
            window_reopt_ops_wide(n, &mut r_ops, tseed ^ 0x1111);
            window_reopt_ops_wide(n, &mut c_ops, tseed ^ 0x2222);
        } else {
            commute_reduce_wide(&mut r_ops);
            commute_reduce_wide(&mut c_ops);
        }
        let use_inter = ti % 4 < 2;
        let slack_p = u32::from(ti >= 8 && ti % 3 == 0);
        let mut c = paar_intersection_finish_wide(
            n,
            n,
            base,
            &rows,
            &c_ops,
            &r_ops,
            use_inter,
            slack_p,
            rng.next_u64(),
        );
        if do_trans {
            c = transpose_gf2_circuit_wide(&c);
        }
        c
    });

    let mut seen_c: FxHashSet<u64> = FxHashSet::default();
    let mut pool: Vec<(usize, usize, u64, Gf2CircuitWide)> = Vec::new();
    for c in res {
        let mut h = 0u64;
        for op in &c.ops {
            h ^= (op.mask as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
                ^ ((op.mask >> 64) as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        }
        if seen_c.insert(h) {
            pool.push((c.xor_count, c.max_depth(), h, c));
        }
    }
    pool.sort_unstable_by_key(|t| (t.0, t.1, t.2));
    pool.into_iter().take(max_pool).map(|t| t.3).collect()
}
