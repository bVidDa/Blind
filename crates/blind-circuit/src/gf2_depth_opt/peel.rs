//! Depth-bounded Two-Sided & Column-First Peel (`E_row * M * E_col`) + Kraft-feasible Depth-BP
//! / Paar CSE + Huffman tree completion (`cols <= 64`). Handles dense matrices (e.g. AES
//! InvMixColumns `d<=5`) cleanly by collapsing dense row weights before exact Depth-BP!

use rustc_hash::FxHashMap;

use super::super::gf2_opt::compact_gf2_circuit;
use super::super::gf2_xor::SplitMix64;
use super::super::{Gf2Circuit, Gf2Output, Gf2XorOp};
use super::bp::run_depth_bp_capped;

#[inline]
fn kraft_ok(mut mask: u64, col_d: &[usize], dl: usize) -> bool {
    let cap = 1u64 << dl.min(62);
    let mut sum = 0u64;
    while mask != 0 {
        let c = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        sum = sum.saturating_add(1u64 << col_d[c].min(62));
        if sum > cap {
            return false;
        }
    }
    true
}

pub(super) fn emit_depth_gate(
    regs: &mut Vec<u64>,
    depths: &mut Vec<usize>,
    mask_best: &mut FxHashMap<u64, (usize, usize)>,
    ops: &mut Vec<Gf2XorOp>,
    a: usize,
    b: usize,
) -> usize {
    let mask = regs[a] ^ regs[b];
    let nd = 1 + depths[a].max(depths[b]);
    if let Some(&(ex, ed)) = mask_best.get(&mask) {
        if ed <= nd {
            return ex;
        }
    }
    let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
    let dst = regs.len();
    ops.push(Gf2XorOp {
        dst,
        lhs,
        rhs,
        mask,
    });
    regs.push(mask);
    depths.push(nd);
    mask_best
        .entry(mask)
        .and_modify(|e| {
            if nd < e.1 {
                *e = (dst, nd);
            }
        })
        .or_insert((dst, nd));
    dst
}

/// Depth-bounded Two-Sided & Column-First Peel (`E_row * M * E_col`) + Kraft-feasible Depth-BP.
/// `peel_mode`:
/// - `0`: row-only peel + Depth-BP/Paar
/// - `1`: col-first (up to depth `max_depth - 2`) + row peel + Depth-BP/Paar
/// - `2`: combined two-sided peel + Depth-BP/Paar
/// - `3`: PURE column peel (`max_col_d in [1, 2, 3]`, keeping full `row_dl = max_depth`) -> exact Depth-BP!
pub(crate) fn depth_peel_paar_trial(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    max_depth: usize,
    peel_mode: u8,
    seed: u64,
) -> Option<Gf2Circuit> {
    if rows == 0 || cols == 0 || rows > 64 || cols > 64 {
        return None;
    }
    let mut r_mat = row_masks.to_vec();
    let mut col_d = vec![0usize; cols];
    let mut row_dl = vec![max_depth; rows];
    let mut row_ops: Vec<(usize, usize)> = Vec::new();
    let mut col_ops: Vec<(usize, usize)> = Vec::new();
    let mut rng = SplitMix64::new(seed);
    let mut cands: Vec<(bool, usize, usize, i32)> = Vec::with_capacity(64);

    // Column-first phase (`peel_mode` in `1, 3, 4`): apply high-gain depth-1..3 column peels
    // while keeping full `row_dl = max_depth`. `peel_mode == 4` caps `col_d <= 1` so subsequent
    // row peels (`row_dl: 5 -> 4`, cap 16) unlock on dense matrices like InvAES `d<=5`!
    if matches!(peel_mode, 1 | 3 | 4) && max_depth >= 3 {
        let mut cols_m = vec![0u64; cols];
        for (r, &rm) in r_mat.iter().enumerate() {
            let mut m = rm;
            while m != 0 {
                let c = m.trailing_zeros() as usize;
                m &= m - 1;
                cols_m[c] |= 1u64 << r;
            }
        }
        let max_col_d = if peel_mode == 4 {
            1
        } else if peel_mode == 3 {
            let choice = ((seed >> 4) % 3) as usize;
            (1 + choice).min(max_depth - 1)
        } else {
            (max_depth - 2).min(2)
        };
        let col_limit = if peel_mode == 3 { cols * 3 } else { cols * 2 };
        let slack_g = i32::from((seed & 1) == 1);
        for _ in 0..col_limit {
            let cur_max_w = r_mat.iter().map(|r| r.count_ones()).max().unwrap_or(0);
            if peel_mode == 3 && cur_max_w <= 6 {
                break;
            }
            let (mut max_g, mut seen) = (1i32, 0u64);
            cands.clear();
            for i in 0..cols {
                let wi = cols_m[i].count_ones() as i32;
                if wi <= 2 {
                    continue;
                }
                for j in 0..cols {
                    if i == j {
                        continue;
                    }
                    let nd_j = 1 + col_d[i].max(col_d[j]);
                    if nd_j > max_col_d {
                        continue;
                    }
                    let g = wi - ((cols_m[i] ^ cols_m[j]).count_ones() as i32);
                    if g < (max_g - slack_g).max(1) {
                        continue;
                    }
                    let old_dj = col_d[j];
                    col_d[j] = nd_j;
                    let mut ok = true;
                    let mut m = cols_m[j];
                    while m != 0 {
                        let r = m.trailing_zeros() as usize;
                        m &= m - 1;
                        if !kraft_ok(r_mat[r] ^ (1u64 << i), &col_d, row_dl[r]) {
                            ok = false;
                            break;
                        }
                    }
                    col_d[j] = old_dj;
                    if !ok {
                        continue;
                    }
                    if g > max_g {
                        max_g = g;
                        let keep = (max_g - slack_g).max(1);
                        cands.retain(|c| c.3 >= keep);
                        seen = cands.len() as u64 + 1;
                        cands.push((true, i, j, g));
                    } else {
                        seen += 1;
                        if cands.len() < 32 {
                            cands.push((true, i, j, g));
                        } else {
                            let slot = (rng.next_u64() % seen) as usize;
                            if slot < 32 {
                                cands[slot] = (true, i, j, g);
                            }
                        }
                    }
                }
            }
            if cands.is_empty() {
                break;
            }
            let (_, i, j, _) = cands[(rng.next_u64() as usize) % cands.len()];
            col_d[j] = 1 + col_d[i].max(col_d[j]);
            let cj = cols_m[j];
            cols_m[i] ^= cj;
            let bit_i = 1u64 << i;
            let mut m = cj;
            while m != 0 {
                let r = m.trailing_zeros() as usize;
                m &= m - 1;
                r_mat[r] ^= bit_i;
            }
            col_ops.push((i, j));
        }
    }

    if peel_mode != 3 {
        let allow_col_peel = peel_mode != 0 && peel_mode != 4;
        for _ in 0..(rows * 4) {
            let mut max_g = 0i32;
            let mut seen = 0u64;
            cands.clear();
            for i in 0..rows {
                let wi = r_mat[i].count_ones() as i32;
                if wi <= 1 || row_dl[i] == 0 {
                    continue;
                }
                let nd_i = row_dl[i] - 1;
                for j in 0..rows {
                    if i == j {
                        continue;
                    }
                    let x = r_mat[i] ^ r_mat[j];
                    let g = wi - (x.count_ones() as i32);
                    if g < max_g || g <= 0 {
                        continue;
                    }
                    let nd_j = row_dl[j].min(nd_i);
                    if !kraft_ok(x, &col_d, nd_i) || !kraft_ok(r_mat[j], &col_d, nd_j) {
                        continue;
                    }
                    if g > max_g {
                        max_g = g;
                        seen = 1;
                        cands.clear();
                        cands.push((false, i, j, g));
                    } else {
                        seen += 1;
                        if cands.len() < 48 {
                            cands.push((false, i, j, g));
                        } else {
                            let slot = (rng.next_u64() % seen) as usize;
                            if slot < 48 {
                                cands[slot] = (false, i, j, g);
                            }
                        }
                    }
                }
            }
            if allow_col_peel && max_depth >= 2 {
                let mut cols_m = vec![0u64; cols];
                for (r, &rm) in r_mat.iter().enumerate() {
                    let mut m = rm;
                    while m != 0 {
                        let c = m.trailing_zeros() as usize;
                        m &= m - 1;
                        cols_m[c] |= 1u64 << r;
                    }
                }
                for i in 0..cols {
                    let wi = cols_m[i].count_ones() as i32;
                    if wi <= 1 {
                        continue;
                    }
                    for j in 0..cols {
                        if i == j {
                            continue;
                        }
                        let nd_j = 1 + col_d[i].max(col_d[j]);
                        if nd_j >= max_depth {
                            continue;
                        }
                        let x = cols_m[i] ^ cols_m[j];
                        let g = wi - (x.count_ones() as i32);
                        if g < max_g || g <= 0 {
                            continue;
                        }
                        let old_dj = col_d[j];
                        col_d[j] = nd_j;
                        let mut ok = true;
                        let mut m = cols_m[j];
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            m &= m - 1;
                            if !kraft_ok(r_mat[r] ^ (1u64 << i), &col_d, row_dl[r]) {
                                ok = false;
                                break;
                            }
                        }
                        col_d[j] = old_dj;
                        if !ok {
                            continue;
                        }
                        if g > max_g {
                            max_g = g;
                            seen = 1;
                            cands.clear();
                            cands.push((true, i, j, g));
                        } else {
                            seen += 1;
                            if cands.len() < 48 {
                                cands.push((true, i, j, g));
                            } else {
                                let slot = (rng.next_u64() % seen) as usize;
                                if slot < 48 {
                                    cands[slot] = (true, i, j, g);
                                }
                            }
                        }
                    }
                }
            }
            if cands.is_empty() {
                break;
            }
            let (is_col, i, j, _) = cands[(rng.next_u64() as usize) % cands.len()];
            if is_col {
                col_d[j] = 1 + col_d[i].max(col_d[j]);
                let (bit_i, bit_j) = (1u64 << i, 1u64 << j);
                for rm in &mut r_mat {
                    if (*rm & bit_j) != 0 {
                        *rm ^= bit_i;
                    }
                }
                col_ops.push((i, j));
            } else {
                r_mat[i] ^= r_mat[j];
                let nd = row_dl[i] - 1;
                row_dl[i] = nd;
                row_dl[j] = row_dl[j].min(nd);
                row_ops.push((i, j));
            }
        }
    }

    let mut regs: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
    let mut depths: Vec<usize> = vec![0usize; cols];
    let mut mask_best: FxHashMap<u64, (usize, usize)> =
        (0..cols).map(|j| (1u64 << j, (j, 0))).collect();
    let mut ops: Vec<Gf2XorOp> = Vec::with_capacity(cols * 4);

    let mut cur_col: Vec<usize> = (0..cols).collect();
    for &(i, j) in &col_ops {
        let dst = emit_depth_gate(
            &mut regs,
            &mut depths,
            &mut mask_best,
            &mut ops,
            cur_col[j],
            cur_col[i],
        );
        cur_col[j] = dst;
    }

    // Whenever residual rows are sparse (`max_wt <= 11`), solve `r_mat` via exact per-input-depth
    // + per-row-cap Depth-BP (full GF(2) cancellation on peeled columns!).
    let res_max_w = r_mat.iter().map(|r| r.count_ones()).max().unwrap_or(0);
    if res_max_w <= 11 && res_max_w > 1 {
        let mut tgs = Vec::new();
        let mut tcaps: Vec<u64> = Vec::new();
        let mut tmap: FxHashMap<u64, usize> = FxHashMap::default();
        for (r, &m) in r_mat.iter().enumerate() {
            if m != 0 && m.count_ones() > 1 {
                let cap_r = 1u64 << row_dl[r].min(62);
                if let Some(&idx) = tmap.get(&m) {
                    tcaps[idx] = tcaps[idx].min(cap_r);
                } else {
                    tmap.insert(m, tgs.len());
                    tgs.push(m);
                    tcaps.push(cap_r);
                }
            }
        }
        if !tgs.is_empty() {
            let bp_mode = [1u8, 2, 3, 6, 8, 9][((seed as usize) / 3) % 6];
            if let Some(bp_ops) = run_depth_bp_capped(
                cols,
                &tgs,
                Some(&col_d),
                Some(&tcaps),
                &[],
                max_depth,
                bp_mode,
                rng.next_u64(),
                rows * 5,
                10,
            ) {
                let mut bp_map: Vec<usize> = cur_col.clone();
                let mut lmap: FxHashMap<u64, usize> =
                    (0..cols).map(|j| (1u64 << j, cur_col[j])).collect();
                for op in &bp_ops {
                    let dst = emit_depth_gate(
                        &mut regs,
                        &mut depths,
                        &mut mask_best,
                        &mut ops,
                        bp_map[op.lhs],
                        bp_map[op.rhs],
                    );
                    bp_map.push(dst);
                    lmap.entry(op.mask).or_insert(dst);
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
                        (Some(a), Some(b)) => Some(emit_depth_gate(
                            &mut regs,
                            &mut depths,
                            &mut mask_best,
                            &mut ops,
                            a,
                            b,
                        )),
                    };
                }
                let output_map = row_masks
                    .iter()
                    .enumerate()
                    .map(|(r, &target_mask)| Gf2Output {
                        target_mask,
                        reg: if target_mask == 0 { None } else { row_reg[r] },
                    })
                    .collect();
                let xor_count = ops.len();
                let c = compact_gf2_circuit(&Gf2Circuit {
                    rows,
                    cols,
                    ops: ops.clone(),
                    output_map,
                    xor_count,
                    proved_optimal: false,
                });
                if c.max_depth() <= max_depth {
                    return Some(c);
                }
            }
        }
    }

    let mut row_terms: Vec<Vec<usize>> = r_mat
        .iter()
        .map(|&rm| {
            let mut ts = Vec::new();
            let mut m = rm;
            while m != 0 {
                let c = m.trailing_zeros() as usize;
                m &= m - 1;
                ts.push(cur_col[c]);
            }
            ts
        })
        .collect();
    let mut term_pool: Vec<usize> = cur_col.clone();
    term_pool.sort_unstable();
    term_pool.dedup();
    for _ in 0..160 {
        let (mut best_cnt, mut best_pair, mut ties) = (1u32, None, 0u64);
        let np = term_pool.len();
        for p in 0..np {
            let u = term_pool[p];
            if depths[u] + 1 >= max_depth {
                continue;
            }
            for &v in &term_pool[(p + 1)..np] {
                let nd = 1 + depths[u].max(depths[v]);
                if nd >= max_depth {
                    continue;
                }
                let add_c = 1u64 << nd.min(62);
                let mut cnt = 0u32;
                for (r, ts) in row_terms.iter().enumerate() {
                    if ts.len() >= 2 && ts.contains(&u) && ts.contains(&v) {
                        let cap = 1u64 << row_dl[r].min(62);
                        let mut sc = add_c;
                        for &t in ts {
                            if t != u && t != v {
                                sc = sc.saturating_add(1u64 << depths[t].min(62));
                            }
                        }
                        if sc <= cap {
                            cnt += 1;
                        }
                    }
                }
                if cnt > best_cnt {
                    best_cnt = cnt;
                    best_pair = Some((u, v));
                    ties = 1;
                } else if cnt == best_cnt && cnt >= 2 {
                    ties += 1;
                    if rng.next_u64().is_multiple_of(ties) {
                        best_pair = Some((u, v));
                    }
                }
            }
        }
        let Some((u, v)) = best_pair else {
            break;
        };
        let dst = emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, u, v);
        let add_c = 1u64 << depths[dst].min(62);
        for (r, ts) in row_terms.iter_mut().enumerate() {
            if ts.contains(&u) && ts.contains(&v) {
                let cap = 1u64 << row_dl[r].min(62);
                let mut sc = add_c;
                for &t in ts.iter() {
                    if t != u && t != v {
                        sc = sc.saturating_add(1u64 << depths[t].min(62));
                    }
                }
                if sc <= cap {
                    ts.retain(|&t| t != u && t != v);
                    ts.push(dst);
                }
            }
        }
        if !term_pool.contains(&dst) {
            term_pool.push(dst);
        }
    }

    let mut row_reg: Vec<Option<usize>> = Vec::with_capacity(rows);
    for mut ts in row_terms {
        while ts.len() >= 2 {
            let mut free = None;
            'scan: for p in 0..ts.len() {
                for q in (p + 1)..ts.len() {
                    let x = regs[ts[p]] ^ regs[ts[q]];
                    let pd = 1 + depths[ts[p]].max(depths[ts[q]]);
                    if x == 0 || mask_best.get(&x).is_some_and(|&(_, ed)| ed <= pd) {
                        free = Some((p, q));
                        break 'scan;
                    }
                }
            }
            let (a, b) = if let Some((p, q)) = free {
                let b = ts.swap_remove(q);
                let a = ts.swap_remove(p);
                (a, b)
            } else {
                let pop_min = |v: &mut Vec<usize>, ds: &[usize]| {
                    let mut best = 0;
                    for k in 1..v.len() {
                        if (ds[v[k]], v[k]) < (ds[v[best]], v[best]) {
                            best = k;
                        }
                    }
                    v.swap_remove(best)
                };
                let a = pop_min(&mut ts, &depths);
                let b = pop_min(&mut ts, &depths);
                (a, b)
            };
            if regs[a] == regs[b] {
                continue;
            }
            let dst = emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, a, b);
            ts.push(dst);
        }
        row_reg.push(ts.pop());
    }
    for &(i, j) in row_ops.iter().rev() {
        row_reg[i] = match (row_reg[i], row_reg[j]) {
            (a, None) => a,
            (None, b) => b,
            (Some(a), Some(b)) if regs[a] == regs[b] => None,
            (Some(a), Some(b)) => Some(emit_depth_gate(
                &mut regs,
                &mut depths,
                &mut mask_best,
                &mut ops,
                a,
                b,
            )),
        };
    }
    let output_map = row_masks
        .iter()
        .enumerate()
        .map(|(r, &target_mask)| Gf2Output {
            target_mask,
            reg: if target_mask == 0 { None } else { row_reg[r] },
        })
        .collect();
    let xor_count = ops.len();
    let c = compact_gf2_circuit(&Gf2Circuit {
        rows,
        cols,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    });
    (c.max_depth() <= max_depth).then_some(c)
}
