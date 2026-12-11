use super::*;

fn build_wide_from_xzl(
    n: usize,
    target_rows: &[u128],
    col_ops: &[(usize, usize)],
    perm_rows: &[u128],
    row_ops: &[(usize, usize)],
    invert: bool,
) -> Gf2CircuitWide {
    let mut regs: Vec<u128> = Vec::with_capacity(n + col_ops.len() + row_ops.len());
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    let mut ops: Vec<Gf2XorOpWide> = Vec::with_capacity(col_ops.len() + row_ops.len());
    for j in 0..n {
        let m = 1u128 << j;
        regs.push(m);
        mask_to_reg.insert(m, j);
    }
    let mut emit_xor = |a: usize, b: usize| -> usize {
        let mask = regs[a] ^ regs[b];
        if let Some(&existing) = mask_to_reg.get(&mask) {
            existing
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
    };

    let mut cur: Vec<usize> = (0..n).collect();
    if !invert {
        for &(i, j) in col_ops {
            let dst = emit_xor(cur[j], cur[i]);
            cur[j] = dst;
        }
        let mut perm_cur: Vec<usize> = perm_rows
            .iter()
            .map(|&m| cur[m.trailing_zeros() as usize])
            .collect();
        for &(i, j) in row_ops.iter().rev() {
            let dst = emit_xor(perm_cur[i], perm_cur[j]);
            perm_cur[i] = dst;
        }
        cur = perm_cur;
    } else {
        for &(i, j) in row_ops {
            let dst = emit_xor(cur[i], cur[j]);
            cur[i] = dst;
        }
        let mut perm_cur = vec![0usize; n];
        for (r, &m) in perm_rows.iter().enumerate() {
            perm_cur[m.trailing_zeros() as usize] = cur[r];
        }
        for &(i, j) in col_ops.iter().rev() {
            let dst = emit_xor(perm_cur[j], perm_cur[i]);
            perm_cur[j] = dst;
        }
        cur = perm_cur;
    }

    let output_map = target_rows
        .iter()
        .enumerate()
        .map(|(r, &target_mask)| Gf2OutputWide {
            target_mask,
            reg: Some(cur[r]),
        })
        .collect();
    let xor_count = ops.len();
    compact_gf2_circuit_wide(&Gf2CircuitWide {
        rows: n,
        cols: n,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

#[allow(clippy::too_many_arguments)]
fn scan_xzl_wide_side(
    arr: &[u128],
    is_col: bool,
    last_move: Option<(bool, usize, usize)>,
    rng: &mut SplitMix64,
    max_gain: &mut i32,
    seen_best: &mut u64,
    cands: &mut Vec<(bool, usize, usize, i32, bool)>,
) {
    const CAP: usize = 32;
    for (i, &ai) in arr.iter().enumerate() {
        let wi = ai.count_ones() as i32;
        if wi <= 1 {
            continue;
        }
        for (j, &aj) in arr.iter().enumerate() {
            if i == j || last_move == Some((is_col, i, j)) {
                continue;
            }
            let nw = (ai ^ aj).count_ones() as i32;
            let gain = wi - nw;
            let is_unit = nw == 1;
            if gain > *max_gain {
                *max_gain = gain;
                *seen_best = 1;
                cands.clear();
                cands.push((is_col, i, j, gain, is_unit));
            } else if gain == *max_gain {
                *seen_best += 1;
                if cands.len() < CAP {
                    cands.push((is_col, i, j, gain, is_unit));
                } else {
                    let slot = (rng.next_u64() % *seen_best) as usize;
                    if slot < CAP {
                        cands[slot] = (is_col, i, j, gain, is_unit);
                    }
                }
            }
        }
    }
}

pub(super) fn run_xzl_wide_trial(
    n: usize,
    work_rows: &[u128],
    target_rows: &[u128],
    two_sided: bool,
    invert: bool,
    seed: u64,
    best_known: usize,
) -> Option<Gf2CircuitWide> {
    let mut rows = work_rows.to_vec();
    let mut cols_m = if two_sided {
        transpose_masks_wide(n, &rows)
    } else {
        Vec::new()
    };
    let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
    let max_steps = best_known.min((total_wt as usize).saturating_add(n));
    let (mut row_ops, mut col_ops) = (Vec::new(), Vec::new());
    let mut rng = SplitMix64::new(seed);
    let mut last_move: Option<(bool, usize, usize)> = None;
    let mut stall_steps = 0usize;
    let mut cands: Vec<(bool, usize, usize, i32, bool)> = Vec::with_capacity(32);

    while total_wt > n as u32 {
        if row_ops.len() + col_ops.len() >= max_steps {
            return None;
        }
        let (mut max_gain, mut seen_best) = (i32::MIN, 0u64);
        cands.clear();
        scan_xzl_wide_side(
            &rows,
            false,
            last_move,
            &mut rng,
            &mut max_gain,
            &mut seen_best,
            &mut cands,
        );
        if two_sided {
            scan_xzl_wide_side(
                &cols_m,
                true,
                last_move,
                &mut rng,
                &mut max_gain,
                &mut seen_best,
                &mut cands,
            );
        }

        let chosen = if max_gain <= 0 && stall_steps >= 4 {
            let mut piv = None;
            for c in 0..n {
                let bit = 1u128 << c;
                let mut r_list: Vec<usize> = (0..n).filter(|&r| (rows[r] & bit) != 0).collect();
                if r_list.len() >= 2 {
                    r_list.sort_unstable_by_key(|&r| rows[r].count_ones());
                    piv = Some((false, r_list[1], r_list[0]));
                    break;
                }
            }
            piv?
        } else if cands.is_empty() {
            return None;
        } else if cands.len() == 1 {
            (cands[0].0, cands[0].1, cands[0].2)
        } else {
            let mut best_score = (i32::MIN, i32::MIN, i32::MIN);
            let mut best_choice = (cands[0].0, cands[0].1, cands[0].2);
            let mut ties = 0u64;
            for &(is_col, i, j, gain, is_unit) in &cands {
                let arr = if is_col { &cols_m } else { &rows };
                let cand_vec = arr[i] ^ arr[j];
                let cw = cand_vec.count_ones() as i32;
                let mut next_best = i32::MIN;
                let mut bonus = i32::from(is_unit) * 4;
                for (k, &ak) in arr.iter().enumerate() {
                    if k == i {
                        continue;
                    }
                    let wk = ak.count_ones() as i32;
                    let w_xor = (cand_vec ^ ak).count_ones() as i32;
                    if cw > 1 {
                        next_best = next_best.max(cw - w_xor);
                        bonus += if w_xor == 1 { 2 } else { i32::from(cw > w_xor) };
                    }
                    if wk > 1 {
                        next_best = next_best.max(wk - w_xor);
                        bonus += if w_xor == 1 { 2 } else { i32::from(wk > w_xor) };
                    }
                }
                let score = (gain + next_best.max(0), bonus, -cw);
                if score > best_score {
                    best_score = score;
                    best_choice = (is_col, i, j);
                    ties = 1;
                } else if score == best_score {
                    ties += 1;
                    if rng.next_u64().is_multiple_of(ties) {
                        best_choice = (is_col, i, j);
                    }
                }
            }
            best_choice
        };

        let (is_col, i, j) = chosen;
        let old_total = total_wt;
        if is_col {
            let old_w = cols_m[i].count_ones();
            let cj = cols_m[j];
            cols_m[i] ^= cj;
            total_wt = total_wt - old_w + cols_m[i].count_ones();
            let bit_i = 1u128 << i;
            let mut m = cj;
            while m != 0 {
                let r = m.trailing_zeros() as usize;
                rows[r] ^= bit_i;
                m &= m - 1;
            }
            col_ops.push((i, j));
        } else {
            let old_w = rows[i].count_ones();
            let rj = rows[j];
            rows[i] ^= rj;
            total_wt = total_wt - old_w + rows[i].count_ones();
            if two_sided {
                let bit_i = 1u128 << i;
                let mut m = rj;
                while m != 0 {
                    let c = m.trailing_zeros() as usize;
                    cols_m[c] ^= bit_i;
                    m &= m - 1;
                }
            }
            row_ops.push((i, j));
        }
        last_move = Some((is_col, i, j));
        stall_steps = if total_wt < old_total {
            0
        } else {
            stall_steps + 1
        };
    }
    Some(build_wide_from_xzl(
        n,
        target_rows,
        &col_ops,
        &rows,
        &row_ops,
        invert,
    ))
}
