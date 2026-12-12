//! Internal Xiang–Zeng–Lin (CRYPTO 2020) 4-dual cancellation, Beam Search XZL,
//! Algorithm 2 window reduction, and Peel+BP hybrid (`cols <= 64`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::gf2_opt::{compact_gf2_circuit, transpose_gf2_circuit};
use super::gf2_xor::{run_bp_general, run_bp_incremental_64, SplitMix64};
use super::{Gf2Circuit, Gf2Output, Gf2XorOp};

type XzlPairOp = (usize, usize);
type XzlCancelOut = (Vec<XzlPairOp>, Vec<u64>, Vec<XzlPairOp>);
type XzlSnap = (Vec<u64>, Vec<XzlPairOp>);

pub(crate) fn transpose_row_masks(n: usize, rows: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; n];
    for (r, &rm) in rows.iter().enumerate() {
        let mut m = rm;
        while m != 0 {
            let c = m.trailing_zeros() as usize;
            out[c] |= 1u64 << r;
            m &= m - 1;
        }
    }
    out
}

pub(crate) fn extract_unique_targets(row_masks: &[u64]) -> Vec<u64> {
    let mut set = FxHashSet::default();
    let mut targets = Vec::new();
    for &m in row_masks {
        if m != 0 && m.count_ones() > 1 && set.insert(m) {
            targets.push(m);
        }
    }
    targets.sort_unstable();
    targets
}

/// Exact `GF(2)` matrix inverse via Gauss-Jordan elimination (`n <= 64`).
pub(crate) fn invert_gf2_matrix(n: usize, row_masks: &[u64]) -> Option<Vec<u64>> {
    if row_masks.len() != n || n == 0 || n > 64 {
        return None;
    }
    let mut a = row_masks.to_vec();
    let mut inv: Vec<u64> = (0..n).map(|i| 1u64 << i).collect();
    for col in 0..n {
        let bit = 1u64 << col;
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

pub(crate) fn build_circuit_from_xzl(
    n: usize,
    target_rows: &[u64],
    col_ops: &[(usize, usize)],
    perm_rows: &[u64],
    row_ops: &[(usize, usize)],
    invert: bool,
) -> Gf2Circuit {
    let mut regs: Vec<u64> = Vec::with_capacity(n + col_ops.len() + row_ops.len());
    let mut mask_to_reg: FxHashMap<u64, usize> = FxHashMap::default();
    let mut ops: Vec<Gf2XorOp> = Vec::with_capacity(col_ops.len() + row_ops.len());
    for j in 0..n {
        let m = 1u64 << j;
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
            ops.push(Gf2XorOp {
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
        .map(|(r, &target_mask)| Gf2Output {
            target_mask,
            reg: Some(cur[r]),
        })
        .collect();
    let xor_count = ops.len();
    compact_gf2_circuit(&Gf2Circuit {
        rows: n,
        cols: n,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

#[allow(clippy::too_many_arguments)]
fn scan_xzl_side(
    arr: &[u64],
    is_col: bool,
    last_move: Option<(bool, usize, usize)>,
    rng: &mut SplitMix64,
    max_gain: &mut i32,
    seen_best: &mut u64,
    cands: &mut Vec<(bool, usize, usize, i32, bool)>,
) {
    const CAP: usize = 64;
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

pub(crate) fn run_xzl_raw(
    n: usize,
    work_rows: &[u64],
    two_sided: bool,
    tie_mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<XzlCancelOut> {
    let mut rows = work_rows.to_vec();
    let mut cols_m = if two_sided {
        transpose_row_masks(n, &rows)
    } else {
        Vec::new()
    };
    let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
    let max_steps = best_known.min((total_wt as usize).saturating_add(n));
    let mut row_ops: Vec<(usize, usize)> = Vec::with_capacity(max_steps.min(256));
    let mut col_ops: Vec<(usize, usize)> = Vec::new();
    let mut rng = SplitMix64::new(seed);
    let mut last_move: Option<(bool, usize, usize)> = None;
    let mut stall_steps = 0usize;
    let mut cands: Vec<(bool, usize, usize, i32, bool)> = Vec::with_capacity(64);

    while total_wt > n as u32 {
        if row_ops.len() + col_ops.len() >= max_steps {
            return None;
        }
        let (mut max_gain, mut seen_best) = (i32::MIN, 0u64);
        cands.clear();
        scan_xzl_side(
            &rows,
            false,
            last_move,
            &mut rng,
            &mut max_gain,
            &mut seen_best,
            &mut cands,
        );
        if two_sided {
            scan_xzl_side(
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
            let mut piv_move = None;
            for c in 0..n {
                let bit = 1u64 << c;
                let mut r_list: Vec<usize> = (0..n).filter(|&r| (rows[r] & bit) != 0).collect();
                if r_list.len() >= 2 {
                    r_list.sort_unstable_by_key(|&r| rows[r].count_ones());
                    piv_move = Some((false, r_list[1], r_list[0]));
                    break;
                }
            }
            piv_move?
        } else if cands.is_empty() {
            return None;
        } else if cands.len() == 1 {
            (cands[0].0, cands[0].1, cands[0].2)
        } else if tie_mode == 2 {
            let unit_cands: Vec<_> = cands.iter().copied().filter(|c| c.4).collect();
            let pool = if !unit_cands.is_empty() {
                &unit_cands
            } else {
                &cands
            };
            let pick = pool[(rng.next_u64() as usize) % pool.len()];
            (pick.0, pick.1, pick.2)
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
                        let g1 = cw - w_xor;
                        next_best = next_best.max(g1);
                        bonus += if w_xor == 1 { 3 } else { g1.max(0) };
                    }
                    if wk > 1 {
                        let g2 = wk - w_xor;
                        next_best = next_best.max(g2);
                        bonus += if w_xor == 1 { 3 } else { g2.max(0) };
                    }
                }
                let score = if tie_mode == 0 {
                    (gain + next_best.max(0), bonus, -cw)
                } else {
                    (gain + next_best.max(0), -cw, bonus)
                };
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
            let bit_i = 1u64 << i;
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
                let bit_i = 1u64 << i;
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
    Some((col_ops, rows, row_ops))
}

pub(crate) fn xzl_algorithm2_improve(
    n: usize,
    work_rows: &[u64],
    mut row_ops: Vec<(usize, usize)>,
    mut perm_rows: Vec<u64>,
    seed: u64,
) -> (Vec<(usize, usize)>, Vec<u64>) {
    let mut rng = SplitMix64::new(seed);
    for round in 0..16 {
        let len = row_ops.len();
        if len <= n {
            break;
        }
        let cut = ((len * (20 + (round % 5) * 14)) / 100).clamp(1, len - 2);
        let mut mid = work_rows.to_vec();
        for &(i, j) in &row_ops[..cut] {
            mid[i] ^= mid[j];
        }
        let rem_cap = len - cut;
        if let Some((_, new_perm, tail_ops)) =
            run_xzl_raw(n, &mid, false, (round % 3) as u8, rng.next_u64(), rem_cap)
        {
            if tail_ops.len() < rem_cap {
                row_ops.truncate(cut);
                row_ops.extend(tail_ops);
                perm_rows = new_perm;
            }
        }
    }
    let mut start = 0usize;
    while start + 8 <= row_ops.len() {
        let win = 16usize.min(row_ops.len() - start);
        let mut w_mat: Vec<u64> = (0..n).map(|i| 1u64 << i).collect();
        for &(i, j) in row_ops[start..(start + win)].iter().rev() {
            w_mat[i] ^= w_mat[j];
        }
        if let Some((_, w_perm, w_ops)) = run_xzl_raw(n, &w_mat, false, 0, rng.next_u64(), win) {
            let is_id = w_perm.iter().enumerate().all(|(i, &m)| m == (1u64 << i));
            if is_id && w_ops.len() < win {
                row_ops.splice(start..(start + win), w_ops);
                continue;
            }
        }
        start += 6;
    }
    (row_ops, perm_rows)
}

#[allow(clippy::type_complexity)]
pub(crate) fn run_xzl_beam(
    n: usize,
    work_rows: &[u64],
    beam_width: usize,
    branch_per_state: usize,
    seed: u64,
    best_known: usize,
    mut peel_snapshots: Option<&mut Vec<(Vec<u64>, Vec<(usize, usize)>)>>,
) -> Option<(Vec<u64>, Vec<(usize, usize)>)> {
    #[derive(Clone)]
    struct BeamNode {
        rows: Vec<u64>,
        ops: Vec<(usize, usize)>,
        total_wt: u32,
        wt_sq: u32,
    }

    let init_wt: u32 = work_rows.iter().map(|r| r.count_ones()).sum();
    let init_sq: u32 = work_rows.iter().map(|r| r.count_ones().pow(2)).sum();
    let max_steps = best_known.min((init_wt as usize).saturating_add(n));
    let mut beam = vec![BeamNode {
        rows: work_rows.to_vec(),
        ops: Vec::new(),
        total_wt: init_wt,
        wt_sq: init_sq,
    }];
    let mut rng = SplitMix64::new(seed);
    let mut snap_done = [false; 4]; // thresholds 8, 7, 6, 5

    for _ in 0..max_steps {
        for node in &beam {
            if node.total_wt == n as u32 {
                return Some((node.rows.clone(), node.ops.clone()));
            }
        }
        if let Some(ref mut snaps) = peel_snapshots {
            for (ti, &thr) in [7u32, 6].iter().enumerate() {
                if !snap_done[ti] {
                    for node in beam.iter().take(4) {
                        let mw = node.rows.iter().map(|r| r.count_ones()).max().unwrap_or(0);
                        if mw <= thr && !node.ops.is_empty() {
                            snaps.push((node.rows.clone(), node.ops.clone()));
                            snap_done[ti] = true;
                            break;
                        }
                    }
                }
            }
        }
        let mut next_cands: Vec<(u32, i32, u32, u64, BeamNode)> =
            Vec::with_capacity(beam.len() * branch_per_state);
        let mut seen_hashes: FxHashSet<u64> = FxHashSet::default();

        for node in &beam {
            let last = node.ops.last().copied();
            let (mut max_g, mut seen_g) = (i32::MIN, 0u64);
            let mut moves: Vec<(i32, i32, usize, usize)> = Vec::with_capacity(96);
            for (i, &ri) in node.rows.iter().enumerate() {
                let wi = ri.count_ones() as i32;
                if wi <= 1 {
                    continue;
                }
                for (j, &rj) in node.rows.iter().enumerate() {
                    if i == j || last == Some((i, j)) {
                        continue;
                    }
                    let nw = (ri ^ rj).count_ones() as i32;
                    let g = wi - nw;
                    if g > max_g {
                        max_g = g;
                        let keep = max_g.saturating_sub(1);
                        moves.retain(|m| m.0 >= keep);
                        seen_g = moves.len() as u64 + 1;
                        moves.push((g, -nw, i, j));
                    } else if g >= max_g.saturating_sub(1) {
                        seen_g += 1;
                        if moves.len() < 96 {
                            moves.push((g, -nw, i, j));
                        } else {
                            let slot = (rng.next_u64() % seen_g) as usize;
                            if slot < 96 {
                                moves[slot] = (g, -nw, i, j);
                            }
                        }
                    }
                }
            }
            if moves.is_empty() {
                continue;
            }
            let mut scored: Vec<(i32, i32, u64, usize, usize)> = Vec::with_capacity(moves.len());
            for &(g, neg_nw, i, j) in &moves {
                let cand = node.rows[i] ^ node.rows[j];
                let cw = -neg_nw;
                let (mut nb, mut pos_cnt) = (0i32, 0i32);
                for (k, &rk) in node.rows.iter().enumerate() {
                    if k == i {
                        continue;
                    }
                    let wk = rk.count_ones() as i32;
                    let wx = (cand ^ rk).count_ones() as i32;
                    if cw > 1 {
                        let g1 = cw - wx;
                        nb = nb.max(g1);
                        pos_cnt += g1.max(0);
                    }
                    if wk > 1 {
                        let g2 = wk - wx;
                        nb = nb.max(g2);
                        pos_cnt += g2.max(0);
                    }
                }
                scored.push((g + nb, pos_cnt + neg_nw, rng.next_u64(), i, j));
            }
            scored.sort_unstable_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            });

            let mut pushed = 0usize;
            for &(_, _, tie, i, j) in &scored {
                if pushed >= branch_per_state {
                    break;
                }
                let mut new_rows = node.rows.clone();
                let old_w = new_rows[i].count_ones();
                new_rows[i] ^= new_rows[j];
                let new_w = new_rows[i].count_ones();
                let new_wt = node.total_wt - old_w + new_w;
                let new_sq = node.wt_sq - old_w * old_w + new_w * new_w;

                let mut h = 0u64;
                for &rm in &new_rows {
                    let mut z = rm.wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    z ^= z >> 30;
                    h = h.wrapping_add(z.wrapping_mul(0xBF58_476D_1CE4_E5B9));
                }
                if !seen_hashes.insert(h) {
                    continue;
                }

                let ri_new = new_rows[i];
                let mut next_g = 0i32;
                for (k, &rk) in new_rows.iter().enumerate() {
                    if k == i {
                        continue;
                    }
                    let wx = (ri_new ^ rk).count_ones() as i32;
                    if new_w > 1 {
                        next_g = next_g.max((new_w as i32) - wx);
                    }
                    let wk = rk.count_ones() as i32;
                    if wk > 1 {
                        next_g = next_g.max(wk - wx);
                    }
                }
                let mut new_ops = node.ops.clone();
                new_ops.push((i, j));
                next_cands.push((
                    new_wt,
                    -next_g,
                    new_sq,
                    tie,
                    BeamNode {
                        rows: new_rows,
                        ops: new_ops,
                        total_wt: new_wt,
                        wt_sq: new_sq,
                    },
                ));
                pushed += 1;
            }
        }
        if next_cands.is_empty() {
            return None;
        }
        next_cands.sort_unstable_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| a.3.cmp(&b.3))
        });
        beam = next_cands
            .into_iter()
            .take(beam_width)
            .map(|t| t.4)
            .collect();
    }
    None
}

/// Multi-start 4-dual Xiang–Zeng–Lin (CRYPTO 2020) cancellation across `M`, `M^T`, `M^{-1}`, `(M^{-1})^T`.
pub fn xzl_synthesize(
    cols: usize,
    row_masks: &[u64],
    num_trials: usize,
    seed: u64,
    best_known: usize,
) -> Option<Gf2Circuit> {
    let inv_rows = invert_gf2_matrix(cols, row_masks)?;
    let t_rows = transpose_row_masks(cols, row_masks);
    let inv_t_rows = transpose_row_masks(cols, &inv_rows);

    let mut best: Option<Gf2Circuit> = None;
    let mut cap = best_known;

    if num_trials >= 12 && cols >= 8 {
        let bw = if cols <= 32 { 48 } else { 12 };
        let orig_max_wt = row_masks.iter().map(|r| r.count_ones()).max().unwrap_or(0);
        for (idx, (work, target, do_trans, do_inv)) in [
            (row_masks, row_masks, false, false),
            (&t_rows[..], &t_rows[..], true, false),
            (&inv_rows[..], row_masks, false, true),
            (&inv_t_rows[..], &t_rows[..], true, true),
        ]
        .into_iter()
        .enumerate()
        {
            let bseed = seed ^ (0xCAFE_BABE_0000_0001u64.wrapping_mul((idx + 1) as u64));
            let mut snaps: Vec<XzlSnap> = Vec::new();
            let want_snaps = !do_inv && orig_max_wt > 10 && cols <= 48;
            let snap_arg = if want_snaps { Some(&mut snaps) } else { None };
            if let Some((perm, rops)) = run_xzl_beam(cols, work, bw, 4, bseed, cap, snap_arg) {
                let (r2, p2) = xzl_algorithm2_improve(cols, work, rops, perm, bseed ^ 0x5555);
                let mut c = build_circuit_from_xzl(cols, target, &[], &p2, &r2, do_inv);
                if do_trans {
                    c = transpose_gf2_circuit(&c);
                }
                if c.xor_count < cap {
                    cap = c.xor_count;
                    best = Some(c);
                }
            }
            if want_snaps {
                for (si, (cur_rows, peeled)) in snaps.into_iter().enumerate() {
                    for &bp_m in &[3u8, 1] {
                        let sseed = bseed
                            ^ 0x3141_5926_5358_9793u64
                                .wrapping_mul((si * 4 + bp_m as usize + 1) as u64);
                        if let Some(mut c) = finish_peeled_with_bp(
                            cols, cols, work, &cur_rows, &peeled, bp_m, sseed, cap,
                        ) {
                            if do_trans {
                                c = transpose_gf2_circuit(&c);
                            }
                            if c.xor_count < cap {
                                cap = c.xor_count;
                                best = Some(c);
                            }
                        }
                    }
                }
            }
        }
    }

    for trial in 0..num_trials {
        let tseed = seed.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let tie_mode = (trial / 6) as u8 % 3;
        let cand = match trial % 6 {
            0 => run_xzl_raw(cols, row_masks, false, tie_mode, tseed, cap).map(|(c, p, r)| {
                let (r2, p2) = xzl_algorithm2_improve(cols, row_masks, r, p, tseed ^ 0x1111);
                build_circuit_from_xzl(cols, row_masks, &c, &p2, &r2, false)
            }),
            1 => run_xzl_raw(cols, &t_rows, false, tie_mode, tseed, cap).map(|(c, p, r)| {
                let (r2, p2) = xzl_algorithm2_improve(cols, &t_rows, r, p, tseed ^ 0x2222);
                transpose_gf2_circuit(&build_circuit_from_xzl(cols, &t_rows, &c, &p2, &r2, false))
            }),
            2 => run_xzl_raw(cols, &inv_rows, false, tie_mode, tseed, cap).map(|(c, p, r)| {
                let (r2, p2) = xzl_algorithm2_improve(cols, &inv_rows, r, p, tseed ^ 0x3333);
                build_circuit_from_xzl(cols, row_masks, &c, &p2, &r2, true)
            }),
            3 => run_xzl_raw(cols, &inv_t_rows, false, tie_mode, tseed, cap).map(|(c, p, r)| {
                let (r2, p2) = xzl_algorithm2_improve(cols, &inv_t_rows, r, p, tseed ^ 0x4444);
                transpose_gf2_circuit(&build_circuit_from_xzl(cols, &t_rows, &c, &p2, &r2, true))
            }),
            4 => run_xzl_raw(cols, row_masks, true, tie_mode, tseed, cap)
                .map(|(c, p, r)| build_circuit_from_xzl(cols, row_masks, &c, &p, &r, false)),
            _ => run_xzl_raw(cols, &inv_rows, true, tie_mode, tseed, cap)
                .map(|(c, p, r)| build_circuit_from_xzl(cols, row_masks, &c, &p, &r, true)),
        };
        if let Some(c) = cand {
            if c.xor_count < cap {
                cap = c.xor_count;
                best = Some(c);
            }
        }
    }
    best
}

/// Pre-cancellation Peel + exact Boyar-Peralta hybrid (Liu et al. ToSC 2022).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_peel_bp_trial(
    rows: usize,
    cols: usize,
    orig_rows: &[u64],
    peel_limit: usize,
    min_gain: i32,
    bp_mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Gf2Circuit> {
    let mut cur = orig_rows.to_vec();
    let mut peeled: Vec<(usize, usize)> = Vec::with_capacity(peel_limit + rows);
    let mut rng = SplitMix64::new(seed);
    let mut cands: Vec<(usize, usize)> = Vec::with_capacity(32);

    let use_lookahead = min_gain == 0;
    let base_min = if use_lookahead { 1 } else { min_gain };
    let (target_wt, extra_steps) = if peel_limit <= 9 {
        (peel_limit.max(4) as u32, 0usize)
    } else {
        (8u32, peel_limit)
    };
    let max_peels = extra_steps.max(rows * 3);
    for step in 0..max_peels {
        let cur_max_wt = cur.iter().map(|r| r.count_ones()).max().unwrap_or(0);
        if cur_max_wt <= target_wt && step >= extra_steps {
            break;
        }
        let mut eff_min = if cur_max_wt <= target_wt {
            base_min.max(1)
        } else {
            base_min
        };
        cands.clear();
        for attempt in 0..2 {
            let (mut max_g, mut seen) = (eff_min - 1, 0u64);
            for (i, &ri) in cur.iter().enumerate() {
                let wi = ri.count_ones() as i32;
                if wi <= 1 {
                    continue;
                }
                for (j, &rj) in cur.iter().enumerate() {
                    if i == j || rj == 0 {
                        continue;
                    }
                    let g = wi - ((ri ^ rj).count_ones() as i32);
                    if g < eff_min {
                        continue;
                    }
                    if use_lookahead {
                        if g > max_g {
                            max_g = g;
                            let keep = max_g.saturating_sub(1).max(eff_min);
                            cands.retain(|&(ci, cj)| {
                                (cur[ci].count_ones() as i32)
                                    - ((cur[ci] ^ cur[cj]).count_ones() as i32)
                                    >= keep
                            });
                            seen = cands.len() as u64 + 1;
                            cands.push((i, j));
                        } else if g >= max_g.saturating_sub(1) {
                            seen += 1;
                            if cands.len() < 32 {
                                cands.push((i, j));
                            } else if ((rng.next_u64() % seen) as usize) < 32 {
                                let slot = (rng.next_u64() % 32) as usize;
                                cands[slot] = (i, j);
                            }
                        }
                    } else if g > max_g {
                        max_g = g;
                        seen = 1;
                        cands.clear();
                        cands.push((i, j));
                    } else if g == max_g {
                        seen += 1;
                        if cands.len() < 24 {
                            cands.push((i, j));
                        } else if ((rng.next_u64() % seen) as usize) < 24 {
                            let slot = (rng.next_u64() % 24) as usize;
                            cands[slot] = (i, j);
                        }
                    }
                }
            }
            if !cands.is_empty() || eff_min <= 1 || attempt == 1 || cur_max_wt <= target_wt {
                break;
            }
            eff_min = 1;
        }
        if cands.is_empty() {
            break;
        }
        let (pi, pj) = if use_lookahead && cands.len() > 1 {
            let mut best_score = i32::MIN;
            let mut best_tie = 0u64;
            let mut chosen = cands[0];
            for &(ci, cj) in &cands {
                let nw = (cur[ci] ^ cur[cj]).count_ones() as i32;
                let g1 = (cur[ci].count_ones() as i32) - nw;
                let cand = cur[ci] ^ cur[cj];
                let mut nb = 0i32;
                for (k, &rk) in cur.iter().enumerate() {
                    if k == ci || rk == 0 {
                        continue;
                    }
                    let wx = (cand ^ rk).count_ones() as i32;
                    if nw > 1 {
                        nb = nb.max(nw - wx);
                    }
                    let wk = rk.count_ones() as i32;
                    if wk > 1 {
                        nb = nb.max(wk - wx);
                    }
                }
                let sc = (g1 + nb) * 4 - nw;
                if sc > best_score {
                    best_score = sc;
                    best_tie = 1;
                    chosen = (ci, cj);
                } else if sc == best_score {
                    best_tie += 1;
                    if rng.next_u64().is_multiple_of(best_tie) {
                        chosen = (ci, cj);
                    }
                }
            }
            chosen
        } else {
            cands[(rng.next_u64() as usize) % cands.len()]
        };
        cur[pi] ^= cur[pj];
        peeled.push((pi, pj));
    }

    if peeled.is_empty() || cur.iter().map(|r| r.count_ones()).max().unwrap_or(0) > 10 {
        return None;
    }
    finish_peeled_with_bp(
        rows,
        cols,
        orig_rows,
        &cur,
        &peeled,
        bp_mode,
        rng.next_u64(),
        best_known,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn finish_peeled_with_bp(
    rows: usize,
    cols: usize,
    orig_rows: &[u64],
    cur: &[u64],
    peeled: &[(usize, usize)],
    bp_mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Gf2Circuit> {
    let targets = extract_unique_targets(cur);
    let bp_cap = best_known.saturating_sub(peeled.len()).saturating_add(8);
    let bp_ops = if targets.is_empty() {
        Vec::new()
    } else if targets.len() <= 64 {
        run_bp_incremental_64(cols, &targets, bp_mode, seed, bp_cap)?
    } else {
        run_bp_general(cols, &targets, bp_mode, seed, bp_cap)?
    };

    let mut regs: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
    let mut mask_to_reg: FxHashMap<u64, usize> = FxHashMap::default();
    for (j, &m) in regs.iter().enumerate() {
        mask_to_reg.insert(m, j);
    }
    let mut ops = bp_ops;
    for op in &ops {
        regs.push(op.mask);
        mask_to_reg.entry(op.mask).or_insert(op.dst);
    }
    let mut row_reg: Vec<Option<usize>> = cur
        .iter()
        .map(|&m| if m == 0 { None } else { Some(mask_to_reg[&m]) })
        .collect();

    for &(i, j) in peeled.iter().rev() {
        row_reg[i] = match (row_reg[i], row_reg[j]) {
            (a, None) => a,
            (None, b) => b,
            (Some(a), Some(b)) if a == b => None,
            (Some(a), Some(b)) => {
                let mask = regs[a] ^ regs[b];
                if mask == 0 {
                    None
                } else if let Some(&ex) = mask_to_reg.get(&mask) {
                    Some(ex)
                } else {
                    let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                    let dst = regs.len();
                    ops.push(Gf2XorOp {
                        dst,
                        lhs,
                        rhs,
                        mask,
                    });
                    regs.push(mask);
                    mask_to_reg.insert(mask, dst);
                    Some(dst)
                }
            }
        };
    }
    let output_map = orig_rows
        .iter()
        .zip(&row_reg)
        .map(|(&target_mask, &reg)| Gf2Output {
            target_mask,
            reg: if target_mask == 0 { None } else { reg },
        })
        .collect();
    let xor_count = ops.len();
    Some(compact_gf2_circuit(&Gf2Circuit {
        rows,
        cols,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    }))
}
