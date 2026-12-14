//! Exact `u128` Rank-1 Conjugation (`commute_reduce_wide`) & 2-Step Lookahead Multi-Dual
//! XZL + Algorithm 2 Window Re-Synthesis (`cols <= 128`).

use rustc_hash::FxHashMap;

use super::super::gf2_lns_par::par_eval_indexed;
use super::super::gf2_wide::{
    compact_gf2_circuit_wide, transpose_gf2_circuit_wide, Gf2CircuitWide, Gf2OutputWide,
    Gf2XorOpWide,
};
use super::super::gf2_xor::SplitMix64;

pub(crate) fn transpose_masks_u128(n: usize, rows: &[u128]) -> Vec<u128> {
    let mut out = vec![0u128; n];
    for (r, &rm) in rows.iter().enumerate() {
        let mut m = rm;
        while m != 0 {
            let c = m.trailing_zeros() as usize;
            out[c] |= 1u128 << r;
            m &= m - 1;
        }
    }
    out
}

pub(crate) fn invert_gf2_u128(n: usize, row_masks: &[u128]) -> Option<Vec<u128>> {
    if row_masks.len() != n || n == 0 || n > 128 {
        return None;
    }
    let mut a = row_masks.to_vec();
    let mut inv: Vec<u128> = (0..n).map(|i| 1u128 << i).collect();
    for col in 0..n {
        let bit = 1u128 << col;
        let piv = (col..n).find(|&r| (a[r] & bit) != 0)?;
        a.swap(col, piv);
        inv.swap(col, piv);
        let (ar, ir) = (a[col], inv[col]);
        for r in 0..n {
            if r != col && (a[r] & bit) != 0 {
                a[r] ^= ar;
                inv[r] ^= ir;
            }
        }
    }
    Some(inv)
}

fn commute_reduce_pass_wide(ops: &mut Vec<(usize, usize)>) -> bool {
    let k = ops.len();
    for p in 0..k {
        let (a, b) = ops[p];
        let (mut c, mut r) = (1u128 << a, 1u128 << b);
        let mut absorbed: Vec<usize> = Vec::new();
        for q in (p + 1)..k {
            let (i, j) = ops[q];
            let (bit_i, bit_j) = (1u128 << i, 1u128 << j);
            if c == bit_i && (r & bit_j) != 0 {
                let nr = r ^ bit_j;
                let nw = nr.count_ones() as usize;
                let removed = 2 + absorbed.len();
                if nw < removed {
                    let mut next = Vec::with_capacity(k - removed + nw);
                    for (idx, &op) in ops.iter().enumerate() {
                        if idx == p || idx == q || absorbed.contains(&idx) {
                            if idx == q {
                                let mut m = nr;
                                while m != 0 {
                                    let col = m.trailing_zeros() as usize;
                                    m &= m - 1;
                                    next.push((i, col));
                                }
                            }
                            continue;
                        }
                        next.push(op);
                    }
                    *ops = next;
                    return true;
                }
                if absorbed.len() < 3 {
                    r = nr;
                    absorbed.push(q);
                    continue;
                }
            }
            if r == bit_j && (c & bit_i) != 0 {
                let nc = c ^ bit_i;
                let nw = nc.count_ones() as usize;
                let removed = 2 + absorbed.len();
                if nw < removed {
                    let mut next = Vec::with_capacity(k - removed + nw);
                    for (idx, &op) in ops.iter().enumerate() {
                        if idx == p || idx == q || absorbed.contains(&idx) {
                            if idx == q {
                                let mut m = nc;
                                while m != 0 {
                                    let row = m.trailing_zeros() as usize;
                                    m &= m - 1;
                                    next.push((row, j));
                                }
                            }
                            continue;
                        }
                        next.push(op);
                    }
                    *ops = next;
                    return true;
                }
                if absorbed.len() < 3 {
                    c = nc;
                    absorbed.push(q);
                    continue;
                }
            }
            if (c & bit_j) != 0 {
                c ^= bit_i;
            }
            if (r & bit_i) != 0 {
                r ^= bit_j;
            }
            if !absorbed.is_empty() {
                let removed = 1 + absorbed.len();
                let (cw, rw) = (c.count_ones() as usize, r.count_ones() as usize);
                if cw == 1 && rw < removed {
                    let row = c.trailing_zeros() as usize;
                    let mut next = Vec::with_capacity(k - removed + rw);
                    for (idx, &op) in ops.iter().enumerate() {
                        if idx == p || absorbed.contains(&idx) {
                            continue;
                        }
                        next.push(op);
                        if idx == q {
                            let mut m = r;
                            while m != 0 {
                                let col = m.trailing_zeros() as usize;
                                m &= m - 1;
                                next.push((row, col));
                            }
                        }
                    }
                    *ops = next;
                    return true;
                }
                if rw == 1 && cw < removed {
                    let col = r.trailing_zeros() as usize;
                    let mut next = Vec::with_capacity(k - removed + cw);
                    for (idx, &op) in ops.iter().enumerate() {
                        if idx == p || absorbed.contains(&idx) {
                            continue;
                        }
                        next.push(op);
                        if idx == q {
                            let mut m = c;
                            while m != 0 {
                                let row = m.trailing_zeros() as usize;
                                m &= m - 1;
                                next.push((row, col));
                            }
                        }
                    }
                    *ops = next;
                    return true;
                }
            }
        }
    }
    false
}

/// Iterates bidirectional exact `u128` rank-1 conjugation reduction to fixpoint.
pub(crate) fn commute_reduce_wide(ops: &mut Vec<(usize, usize)>) {
    loop {
        if commute_reduce_pass_wide(ops) {
            continue;
        }
        ops.reverse();
        let rev_hit = commute_reduce_pass_wide(ops);
        ops.reverse();
        if !rev_hit {
            break;
        }
    }
}

pub(crate) fn build_wide_from_xzl_ops(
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
    let mut emit = |a: usize, b: usize| -> usize {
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
    };
    let mut cur: Vec<usize> = (0..n).collect();
    if !invert {
        for &(i, j) in col_ops {
            let dst = emit(cur[j], cur[i]);
            cur[j] = dst;
        }
        let mut pcur: Vec<usize> = perm_rows
            .iter()
            .map(|&m| cur[m.trailing_zeros() as usize])
            .collect();
        for &(i, j) in row_ops.iter().rev() {
            let dst = emit(pcur[i], pcur[j]);
            pcur[i] = dst;
        }
        cur = pcur;
    } else {
        for &(i, j) in row_ops {
            let dst = emit(cur[i], cur[j]);
            cur[i] = dst;
        }
        let mut pcur = vec![0usize; n];
        for (r, &m) in perm_rows.iter().enumerate() {
            pcur[m.trailing_zeros() as usize] = cur[r];
        }
        for &(i, j) in col_ops.iter().rev() {
            let dst = emit(pcur[j], pcur[i]);
            pcur[j] = dst;
        }
        cur = pcur;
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

type WideReduceOut = (Vec<u128>, Vec<(usize, usize)>);
type XzlWideCfg<'a> = (&'a [u128], &'a [u128], bool, bool, bool);

fn run_xzl_row_raw_wide(
    cols: usize,
    work: &[u128],
    seed: u64,
    cap: usize,
) -> Option<WideReduceOut> {
    let mut rows = work.to_vec();
    let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
    let mut r_ops = Vec::with_capacity(cap.min(512));
    let mut rng = SplitMix64::new(seed);
    let mut last_move: Option<(usize, usize)> = None;
    let mut stall = 0usize;
    let mut cands: Vec<(usize, usize, i32, bool)> = Vec::with_capacity(24);

    while total_wt > cols as u32 {
        if r_ops.len() >= cap {
            return None;
        }
        let (mut max_g, mut seen) = (i32::MIN, 0u64);
        cands.clear();
        for (i, &ai) in rows.iter().enumerate() {
            let wi = ai.count_ones() as i32;
            if wi <= 1 {
                continue;
            }
            for (j, &aj) in rows.iter().enumerate() {
                if i == j || last_move == Some((i, j)) {
                    continue;
                }
                let nw = (ai ^ aj).count_ones() as i32;
                let g = wi - nw;
                if g > max_g {
                    max_g = g;
                    seen = 1;
                    cands.clear();
                    cands.push((i, j, g, nw == 1));
                } else if g == max_g {
                    seen += 1;
                    if cands.len() < 24 {
                        cands.push((i, j, g, nw == 1));
                    } else {
                        let slot = (rng.next_u64() % seen) as usize;
                        if slot < 24 {
                            cands[slot] = (i, j, g, nw == 1);
                        }
                    }
                }
            }
        }
        let (i, j) = if max_g <= 0 && stall >= 4 {
            let mut piv = None;
            for c in 0..cols {
                let bit = 1u128 << c;
                let mut rl: Vec<usize> = (0..cols).filter(|&r| (rows[r] & bit) != 0).collect();
                if rl.len() >= 2 {
                    rl.sort_unstable_by_key(|&r| rows[r].count_ones());
                    piv = Some((rl[1], rl[0]));
                    break;
                }
            }
            piv?
        } else if cands.is_empty() {
            return None;
        } else if cands.len() == 1 {
            (cands[0].0, cands[0].1)
        } else {
            let mut best_sc = (i32::MIN, i32::MIN, i32::MIN);
            let mut best_ch = (cands[0].0, cands[0].1);
            let mut ties = 0u64;
            for &(i, j, g, is_u) in &cands {
                let cv = rows[i] ^ rows[j];
                let cw = cv.count_ones() as i32;
                let mut nb = 0i32;
                let mut bonus = i32::from(is_u) * 4;
                for (k, &ak) in rows.iter().enumerate() {
                    if k == i {
                        continue;
                    }
                    let wk = ak.count_ones() as i32;
                    let wx = (cv ^ ak).count_ones() as i32;
                    if cw > 1 {
                        nb = nb.max(cw - wx);
                        bonus += if wx == 1 { 2 } else { i32::from(cw > wx) };
                    }
                    if wk > 1 {
                        nb = nb.max(wk - wx);
                        bonus += if wx == 1 { 2 } else { i32::from(wk > wx) };
                    }
                }
                let sc = (g + nb, bonus, -cw);
                if sc > best_sc {
                    best_sc = sc;
                    best_ch = (i, j);
                    ties = 1;
                } else if sc == best_sc {
                    ties += 1;
                    if rng.next_u64().is_multiple_of(ties) {
                        best_ch = (i, j);
                    }
                }
            }
            best_ch
        };
        let old_tot = total_wt;
        let ow = rows[i].count_ones();
        rows[i] ^= rows[j];
        total_wt = total_wt - ow + rows[i].count_ones();
        r_ops.push((i, j));
        last_move = Some((i, j));
        stall = if total_wt < old_tot { 0 } else { stall + 1 };
    }
    Some((rows, r_ops))
}

/// Sliding-window exact identity re-cancellation on any elementary-op sequence (works for BOTH
/// `row_ops` and `col_ops`, even in two-sided XZL factorizations!).
pub(crate) fn window_reopt_ops_wide(n: usize, ops: &mut Vec<(usize, usize)>, seed: u64) {
    commute_reduce_wide(ops);
    let mut rng = SplitMix64::new(seed);
    for &win_sz in &[24usize, 36] {
        let mut start = 0usize;
        while start + 10 <= ops.len() {
            let win = win_sz.min(ops.len() - start);
            let mut w_mat: Vec<u128> = (0..n).map(|i| 1u128 << i).collect();
            for &(i, j) in ops[start..(start + win)].iter().rev() {
                w_mat[i] ^= w_mat[j];
            }
            if let Some((w_perm, mut w_ops)) = run_xzl_row_raw_wide(n, &w_mat, rng.next_u64(), win)
            {
                let is_id = w_perm.iter().enumerate().all(|(i, &m)| m == (1u128 << i));
                if is_id {
                    commute_reduce_wide(&mut w_ops);
                    if w_ops.len() < win {
                        ops.splice(start..(start + win), w_ops);
                        commute_reduce_wide(ops);
                        continue;
                    }
                }
            }
            start += win_sz / 2;
        }
    }
}

/// Deterministic parallel 8-dual 2-Step Lookahead XZL + `u128` Rank-1 Conjugation +
/// Two-Sided Window Re-Cancellation (`cols <= 128`).
pub(crate) fn xzl_commute_search_wide(
    cols: usize,
    row_masks: &[u128],
    num_trials: usize,
    seed: u64,
    parallel: bool,
) -> Vec<Gf2CircuitWide> {
    if !(16..=128).contains(&cols) || row_masks.len() != cols {
        return Vec::new();
    }
    let Some(inv_rows) = invert_gf2_u128(cols, row_masks) else {
        return Vec::new();
    };
    let t_rows = transpose_masks_u128(cols, row_masks);
    let inv_t_rows = transpose_masks_u128(cols, &inv_rows);
    let configs: [XzlWideCfg<'_>; 8] = [
        (row_masks, row_masks, false, false, true),
        (&t_rows, &t_rows, true, false, true),
        (&inv_rows, row_masks, false, true, true),
        (&inv_t_rows, &t_rows, true, true, true),
        (row_masks, row_masks, false, false, false),
        (&t_rows, &t_rows, true, false, false),
        (&inv_rows, row_masks, false, true, false),
        (&inv_t_rows, &t_rows, true, true, false),
    ];
    let cap_init: usize = row_masks.iter().map(|r| r.count_ones() as usize).sum();
    let res = par_eval_indexed(num_trials, parallel && num_trials >= 2, |ti| {
        let (work, target, do_trans, do_inv, two_sided) = configs[ti % 8];
        let tie_mode = (ti / 8) % 3;
        let tseed = seed.wrapping_add((ti as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            ^ 0xC0FF_EE59_A128_0001;
        let mut rows = work.to_vec();
        let mut cols_m = if two_sided {
            transpose_masks_u128(cols, &rows)
        } else {
            Vec::new()
        };
        let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
        let cap = cap_init.min((total_wt as usize).saturating_add(cols));
        let (mut r_ops, mut c_ops) = (Vec::new(), Vec::new());
        let mut rng = SplitMix64::new(tseed);
        let mut last_move: Option<(bool, usize, usize)> = None;
        let mut stall = 0usize;
        let mut cands: Vec<(bool, usize, usize, i32, bool)> = Vec::with_capacity(32);

        while total_wt > cols as u32 {
            if r_ops.len() + c_ops.len() >= cap {
                return None;
            }
            let (mut max_g, mut seen) = (i32::MIN, 0u64);
            cands.clear();
            let sides: &[(bool, &[u128])] = if two_sided {
                &[(false, &rows), (true, &cols_m)]
            } else {
                &[(false, &rows)]
            };
            for &(is_col, arr) in sides {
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
                        let g = wi - nw;
                        if g > max_g {
                            max_g = g;
                            seen = 1;
                            cands.clear();
                            cands.push((is_col, i, j, g, nw == 1));
                        } else if g == max_g {
                            seen += 1;
                            let lim = if max_g <= 1 { 96 } else { 48 };
                            if cands.len() < lim {
                                cands.push((is_col, i, j, g, nw == 1));
                            } else {
                                let slot = (rng.next_u64() % seen) as usize;
                                if slot < lim {
                                    cands[slot] = (is_col, i, j, g, nw == 1);
                                }
                            }
                        }
                    }
                }
            }
            let (is_col, i, j) = if max_g <= 0 && stall >= 4 {
                let mut piv = None;
                for c in 0..cols {
                    let bit = 1u128 << c;
                    let mut rl: Vec<usize> = (0..cols).filter(|&r| (rows[r] & bit) != 0).collect();
                    if rl.len() >= 2 {
                        rl.sort_unstable_by_key(|&r| rows[r].count_ones());
                        piv = Some((false, rl[1], rl[0]));
                        break;
                    }
                }
                piv?
            } else if cands.is_empty() {
                return None;
            } else if cands.len() == 1 {
                (cands[0].0, cands[0].1, cands[0].2)
            } else {
                let mut best_sc = (i32::MIN, i32::MIN, i32::MIN);
                let mut best_ch = (cands[0].0, cands[0].1, cands[0].2);
                let mut ties = 0u64;
                for &(is_col, i, j, g, is_u) in &cands {
                    let arr = if is_col { &cols_m } else { &rows };
                    let cv = arr[i] ^ arr[j];
                    let cw = cv.count_ones() as i32;
                    let mut nb = 0i32;
                    let mut bonus = i32::from(is_u) * 4;
                    for (k, &ak) in arr.iter().enumerate() {
                        if k == i {
                            continue;
                        }
                        let wk = ak.count_ones() as i32;
                        let wx = (cv ^ ak).count_ones() as i32;
                        if cw > 1 {
                            nb = nb.max(cw - wx);
                            bonus += if wx == 1 { 2 } else { i32::from(cw > wx) };
                        }
                        if wk > 1 {
                            nb = nb.max(wk - wx);
                            bonus += if wx == 1 { 2 } else { i32::from(wk > wx) };
                        }
                    }
                    let sc = match tie_mode {
                        0 => (g + nb, bonus, -cw),
                        1 => (bonus, g + nb, -cw),
                        _ => (g + nb, -cw, bonus),
                    };
                    if sc > best_sc {
                        best_sc = sc;
                        best_ch = (is_col, i, j);
                        ties = 1;
                    } else if sc == best_sc {
                        ties += 1;
                        if rng.next_u64().is_multiple_of(ties) {
                            best_ch = (is_col, i, j);
                        }
                    }
                }
                best_ch
            };
            let old_tot = total_wt;
            if is_col {
                let ow = cols_m[i].count_ones();
                let cj = cols_m[j];
                cols_m[i] ^= cj;
                total_wt = total_wt - ow + cols_m[i].count_ones();
                let bit_i = 1u128 << i;
                let mut m = cj;
                while m != 0 {
                    let r = m.trailing_zeros() as usize;
                    rows[r] ^= bit_i;
                    m &= m - 1;
                }
                c_ops.push((i, j));
            } else {
                let ow = rows[i].count_ones();
                let rj = rows[j];
                rows[i] ^= rj;
                total_wt = total_wt - ow + rows[i].count_ones();
                if two_sided {
                    let bit_i = 1u128 << i;
                    let mut m = rj;
                    while m != 0 {
                        let c = m.trailing_zeros() as usize;
                        cols_m[c] ^= bit_i;
                        m &= m - 1;
                    }
                }
                r_ops.push((i, j));
            }
            last_move = Some((is_col, i, j));
            stall = if total_wt < old_tot { 0 } else { stall + 1 };
        }
        window_reopt_ops_wide(cols, &mut r_ops, tseed ^ 0x1111_2222);
        window_reopt_ops_wide(cols, &mut c_ops, tseed ^ 0x3333_4444);
        let mut c = build_wide_from_xzl_ops(cols, target, &c_ops, &rows, &r_ops, do_inv);
        if do_trans {
            c = transpose_gf2_circuit_wide(&c);
        }
        Some(c)
    });
    let mut pool: Vec<(usize, usize, u64, Gf2CircuitWide)> = Vec::new();
    let mut seen_c: rustc_hash::FxHashSet<u64> = rustc_hash::FxHashSet::default();
    for c in res.into_iter().flatten() {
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
    pool.into_iter().take(4).map(|t| t.3).collect()
}
