//! Exact `GF(2)` Elementary-Operation Commutation Reducer (Xiang–Zeng–Lin ToSC 2020 Algorithm 2)
//! and Two-Sided Peel (`E_row * M * E_col`) + Boyar-Peralta Hybrid (`cols <= 64`).
//!
//! 1. **Exact Rank-1 Conjugation (`commute_reduce_u64`):**
//!    Uses `E_{i,j} (I + c r^T) E_{i,j} = I + (E_{i,j} c)(r^T E_{i,j})` in `O(1)` bitwise ops
//!    per step to detect arbitrary-distance cancellations (`-2` ops) and chain collapses.
//! 2. **Two-Sided Peel (`E_row * M * E_col`) + BP (`twosided_peel_bp_pool_u64`):**
//!    Runs a deterministic parallel two-sided beam over row AND column elementary operations,
//!    probing sparse mid-beam snapshots (`max_row_weight <= 7`) with fast incremental BP to build
//!    a diverse pool of low-XOR circuits whose 3 layers (`E_col -> BP -> E_row`) expose deep
//!    cross-layer algebraic cancellations under [`super::optimize_gf2_circuit_v3`].

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_lns_par::{accept_circuit, par_eval_indexed};
use super::super::gf2_opt::{compact_gf2_circuit, transpose_gf2_circuit};
use super::super::gf2_xor::{run_bp_incremental_64, SplitMix64};
use super::super::gf2_xzl::{
    build_circuit_from_xzl, extract_unique_targets, invert_gf2_matrix, transpose_row_masks,
};
use super::super::{Gf2Circuit, Gf2Output, Gf2XorOp};

/// Single forward sweep of exact rank-1 conjugation `(I + c r^T)` reduction on `ops`.
fn commute_reduce_pass_u64(ops: &mut Vec<(usize, usize)>) -> bool {
    let k = ops.len();
    for p in 0..k {
        let (a, b) = ops[p];
        let mut c = 1u64 << a;
        let mut r = 1u64 << b;
        let mut absorbed: Vec<usize> = Vec::new();

        for q in (p + 1)..k {
            let (i, j) = ops[q];
            let bit_i = 1u64 << i;
            let bit_j = 1u64 << j;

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
                let cw = c.count_ones() as usize;
                let rw = r.count_ones() as usize;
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

/// Iterates bidirectional exact rank-1 conjugation reduction to fixpoint.
pub(crate) fn commute_reduce_u64(ops: &mut Vec<(usize, usize)>) {
    loop {
        if commute_reduce_pass_u64(ops) {
            continue;
        }
        ops.reverse();
        let rev_hit = commute_reduce_pass_u64(ops);
        ops.reverse();
        if !rev_hit {
            break;
        }
    }
}

type TwoSidedCand = (u32, i32, u32, u64, TwoSidedNode);

#[derive(Clone)]
struct TwoSidedNode {
    rows: Vec<u64>,
    cols: Vec<u64>,
    row_ops: Vec<(usize, usize)>,
    col_ops: Vec<(usize, usize)>,
    total_wt: u32,
    wt_sq: u32,
}

fn finish_twosided_snapshot(
    n: usize,
    orig_masks: &[u64],
    node: &TwoSidedNode,
    bp_seed: u64,
    cap: usize,
) -> Option<Gf2Circuit> {
    let mut max_w = 0u32;
    let mut cnt_w8 = 0usize;
    for &r in &node.rows {
        let w = r.count_ones();
        if w > max_w {
            max_w = w;
        }
        if w >= 8 {
            cnt_w8 += 1;
        }
    }
    if max_w > 8 || cnt_w8 > 4 {
        return None;
    }
    let base_ops = node.col_ops.len() + node.row_ops.len();
    if base_ops >= cap {
        return None;
    }
    let tgs = extract_unique_targets(&node.rows);
    if tgs.len() > 64 {
        return None;
    }
    let bp_cap = cap.saturating_sub(base_ops).saturating_add(6);
    let bp_ops = if tgs.is_empty() {
        Vec::new()
    } else {
        run_bp_incremental_64(n, &tgs, 1, bp_seed, bp_cap)?
    };

    let mut regs: Vec<u64> = (0..n).map(|j| 1u64 << j).collect();
    let mut mask_to_reg: FxHashMap<u64, usize> =
        regs.iter().enumerate().map(|(j, &m)| (m, j)).collect();
    let mut ops: Vec<Gf2XorOp> = Vec::with_capacity(base_ops + bp_ops.len());
    let mut emit = |a: usize, b: usize| -> usize {
        let mask = regs[a] ^ regs[b];
        if let Some(&ex) = mask_to_reg.get(&mask) {
            ex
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
    for &(i, j) in &node.col_ops {
        let dst = emit(cur[j], cur[i]);
        cur[j] = dst;
    }

    let mut bp_map: Vec<usize> = Vec::with_capacity(n + bp_ops.len());
    bp_map.extend_from_slice(&cur);
    let mut local_mask_reg: FxHashMap<u64, usize> = (0..n).map(|j| (1u64 << j, cur[j])).collect();
    for op in &bp_ops {
        let dst = emit(bp_map[op.lhs], bp_map[op.rhs]);
        bp_map.push(dst);
        local_mask_reg.entry(op.mask).or_insert(dst);
    }

    let mut row_reg: Vec<Option<usize>> = node
        .rows
        .iter()
        .map(|&m| {
            if m == 0 {
                None
            } else {
                local_mask_reg.get(&m).copied()
            }
        })
        .collect();
    for &(i, j) in node.row_ops.iter().rev() {
        row_reg[i] = match (row_reg[i], row_reg[j]) {
            (a, None) => a,
            (None, b) => b,
            (Some(a), Some(b)) if a == b => None,
            (Some(a), Some(b)) => Some(emit(a, b)),
        };
    }

    let output_map: Vec<Gf2Output> = orig_masks
        .iter()
        .enumerate()
        .map(|(r, &target_mask)| Gf2Output {
            target_mask,
            reg: if target_mask == 0 { None } else { row_reg[r] },
        })
        .collect();
    let xor_count = ops.len();
    Some(compact_gf2_circuit(&Gf2Circuit {
        rows: n,
        cols: n,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    }))
}

/// Deterministic parallel Two-Sided Peel (`E_row * M * E_col`) + BP pool builder (`n <= 64`).
///
/// Explores a two-sided row+column XZL beam and probes sparse intermediate snapshots with fast
/// incremental Boyar-Peralta, returning up to `max_pool` distinct lowest-XOR circuits sorted
/// deterministically by `(xor_count, max_depth, hash)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn twosided_peel_bp_pool_u64(
    n: usize,
    row_masks: &[u64],
    beam_width: usize,
    branch: usize,
    max_steps: usize,
    max_pool: usize,
    seed: u64,
    parallel: bool,
) -> Vec<Gf2Circuit> {
    if !(8..=64).contains(&n) || row_masks.len() != n {
        return Vec::new();
    }
    let init_cols = transpose_row_masks(n, row_masks);
    let init_wt: u32 = row_masks.iter().map(|r| r.count_ones()).sum();
    let init_sq: u32 = row_masks.iter().map(|r| r.count_ones().pow(2)).sum::<u32>()
        + init_cols.iter().map(|c| c.count_ones().pow(2)).sum::<u32>();

    let mut beam = vec![TwoSidedNode {
        rows: row_masks.to_vec(),
        cols: init_cols,
        row_ops: Vec::new(),
        col_ops: Vec::new(),
        total_wt: init_wt,
        wt_sq: init_sq,
    }];
    let mut rng = SplitMix64::new(seed);
    let mut pool: Vec<(usize, usize, u64, Gf2Circuit)> = Vec::new();
    let mut seen_c: FxHashSet<u64> = FxHashSet::default();
    let mut best_raw = (init_wt as usize).saturating_sub(n).saturating_add(4);

    for step in 0..=max_steps {
        // Check if any beam state already reduced all the way to a permutation matrix!
        for node in &beam {
            if node.total_wt == n as u32 {
                let mut r_ops = node.row_ops.clone();
                let mut c_ops = node.col_ops.clone();
                commute_reduce_u64(&mut r_ops);
                commute_reduce_u64(&mut c_ops);
                let c = build_circuit_from_xzl(n, row_masks, &c_ops, &node.rows, &r_ops, false);
                let mut h = 0u64;
                for op in &c.ops {
                    h ^= op.mask.wrapping_mul(0x9E37_79B9_7F4A_7C15);
                }
                if seen_c.insert(h) {
                    best_raw = best_raw.min(c.xor_count);
                    pool.push((c.xor_count, c.max_depth(), h, c));
                }
            }
        }

        // Probe sparse two-sided peel snapshots with fast incremental BP.
        let stride = 4usize;
        let start_step = if n >= 24 { 12 } else { 8 };
        if step >= start_step && step % stride == 0 {
            let probe_n = 32usize.min(beam.len());
            let cap = best_raw.saturating_add(2);
            let probes = par_eval_indexed(probe_n, parallel && probe_n >= 2, |bi| {
                let pseed = seed ^ ((step as u64) * 1_000_003 + (bi as u64) * 97);
                finish_twosided_snapshot(n, row_masks, &beam[bi], pseed, cap)
            });
            for c in probes.into_iter().flatten() {
                if c.xor_count <= best_raw.saturating_add(1) {
                    let mut h = 0u64;
                    for op in &c.ops {
                        h ^= op.mask.wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    }
                    if seen_c.insert(h) {
                        if c.xor_count < best_raw {
                            best_raw = c.xor_count;
                        }
                        pool.push((c.xor_count, c.max_depth(), h, c));
                    }
                }
            }
        }

        if step == max_steps {
            break;
        }

        let step_seed = rng.next_u64();
        let expanded: Vec<Vec<TwoSidedCand>> =
            par_eval_indexed(beam.len(), parallel && beam.len() >= 2, |bi| {
                let node = &beam[bi];
                if node.total_wt == n as u32 {
                    return Vec::new();
                }
                let mut lrng = SplitMix64::new(
                    step_seed.wrapping_add((bi as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                );
                let mut max_g = i32::MIN;
                let mut seen_m = 0u64;
                const MCAP: usize = 96;
                let mut moves: Vec<(bool, usize, usize, i32, i32)> = Vec::with_capacity(MCAP);
                for (is_col, arr) in [(false, &node.rows), (true, &node.cols)] {
                    for (i, &ai) in arr.iter().enumerate() {
                        let wi = ai.count_ones() as i32;
                        if wi <= 1 {
                            continue;
                        }
                        for (j, &aj) in arr.iter().enumerate() {
                            if i == j {
                                continue;
                            }
                            let nw = (ai ^ aj).count_ones() as i32;
                            let g = wi - nw;
                            if g > max_g {
                                max_g = g;
                                let keep = max_g.saturating_sub(1);
                                moves.retain(|m| m.3 >= keep);
                                seen_m = moves.len() as u64 + 1;
                                moves.push((is_col, i, j, g, -nw));
                            } else if g >= max_g.saturating_sub(1) {
                                seen_m += 1;
                                if moves.len() < MCAP {
                                    moves.push((is_col, i, j, g, -nw));
                                } else {
                                    let slot = (lrng.next_u64() % seen_m) as usize;
                                    if slot < MCAP {
                                        moves[slot] = (is_col, i, j, g, -nw);
                                    }
                                }
                            }
                        }
                    }
                }
                let mut scored: Vec<(i32, i32, u64, bool, usize, usize)> =
                    Vec::with_capacity(moves.len());
                for &(is_col, i, j, g, neg_nw) in &moves {
                    let arr = if is_col { &node.cols } else { &node.rows };
                    let cand = arr[i] ^ arr[j];
                    let cw = -neg_nw;
                    let mut nb = 0i32;
                    let mut bonus = i32::from(cw == 1) * 4;
                    for (k, &ak) in arr.iter().enumerate() {
                        if k == i {
                            continue;
                        }
                        let wk = ak.count_ones() as i32;
                        let wx = (cand ^ ak).count_ones() as i32;
                        if cw > 1 {
                            let g1 = cw - wx;
                            if g1 > nb {
                                nb = g1;
                            }
                            if g1 > 0 {
                                bonus += g1;
                            }
                        }
                        if wk > 1 {
                            let g2 = wk - wx;
                            if g2 > nb {
                                nb = g2;
                            }
                            if g2 > 0 {
                                bonus += g2;
                            }
                        }
                    }
                    scored.push((g + nb, bonus + neg_nw, lrng.next_u64(), is_col, i, j));
                }
                scored.sort_unstable_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });
                let mut out = Vec::with_capacity(branch);
                for &(_, _, tie, is_col, i, j) in scored.iter().take(branch) {
                    let mut ch = node.clone();
                    if is_col {
                        let old_w = ch.cols[i].count_ones();
                        let cj = ch.cols[j];
                        ch.cols[i] ^= cj;
                        ch.total_wt = ch.total_wt - old_w + ch.cols[i].count_ones();
                        let bit_i = 1u64 << i;
                        let mut m = cj;
                        while m != 0 {
                            let r = m.trailing_zeros() as usize;
                            ch.rows[r] ^= bit_i;
                            m &= m - 1;
                        }
                        ch.col_ops.push((i, j));
                    } else {
                        let old_w = ch.rows[i].count_ones();
                        let rj = ch.rows[j];
                        ch.rows[i] ^= rj;
                        ch.total_wt = ch.total_wt - old_w + ch.rows[i].count_ones();
                        let bit_i = 1u64 << i;
                        let mut m = rj;
                        while m != 0 {
                            let c = m.trailing_zeros() as usize;
                            ch.cols[c] ^= bit_i;
                            m &= m - 1;
                        }
                        ch.row_ops.push((i, j));
                    }
                    ch.wt_sq = ch.rows.iter().map(|r| r.count_ones().pow(2)).sum::<u32>()
                        + ch.cols.iter().map(|c| c.count_ones().pow(2)).sum::<u32>();
                    let mut next_g = 0i32;
                    for arr in [&ch.rows, &ch.cols] {
                        for (a_idx, &ra) in arr.iter().enumerate() {
                            let wa = ra.count_ones() as i32;
                            if wa <= 1 {
                                continue;
                            }
                            for (b_idx, &rb) in arr.iter().enumerate() {
                                if a_idx == b_idx {
                                    continue;
                                }
                                let g = wa - ((ra ^ rb).count_ones() as i32);
                                if g > next_g {
                                    next_g = g;
                                }
                            }
                        }
                    }
                    out.push((ch.total_wt, -next_g, ch.wt_sq, tie, ch));
                }
                out
            });

        let mut seen_h: FxHashSet<u64> = FxHashSet::default();
        let mut flat = Vec::new();
        for list in expanded {
            for item in list {
                let mut h = 0u64;
                for &rm in &item.4.rows {
                    let mut z = rm.wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    z ^= z >> 30;
                    h = h.wrapping_add(z.wrapping_mul(0xBF58_476D_1CE4_E5B9));
                }
                if seen_h.insert(h) {
                    flat.push(item);
                }
            }
        }
        if flat.is_empty() {
            break;
        }
        flat.sort_unstable_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| a.3.cmp(&b.3))
        });
        beam = flat.into_iter().take(beam_width).map(|t| t.4).collect();
    }

    pool.sort_unstable_by_key(|t| (t.0, t.1, t.2));
    pool.into_iter().take(max_pool).map(|t| t.3).collect()
}

/// Fast deterministic parallel 4-dual XZL + Algorithm 2 Commutation Search (`n <= 64`).
pub(crate) fn xzl_commute_search_u64(
    cols: usize,
    row_masks: &[u64],
    num_trials: usize,
    seed: u64,
    parallel: bool,
) -> Option<Gf2Circuit> {
    if !(4..=64).contains(&cols) || row_masks.len() != cols {
        return None;
    }
    let inv_rows = invert_gf2_matrix(cols, row_masks)?;
    let t_rows = transpose_row_masks(cols, row_masks);
    let inv_t_rows = transpose_row_masks(cols, &inv_rows);

    let configs: [(&[u64], &[u64], bool, bool); 4] = [
        (row_masks, row_masks, false, false),
        (&t_rows, &t_rows, true, false),
        (&inv_rows, row_masks, false, true),
        (&inv_t_rows, &t_rows, true, true),
    ];

    let cap_init: usize = row_masks.iter().map(|r| r.count_ones() as usize).sum();
    let res = par_eval_indexed(num_trials, parallel && num_trials >= 4, |ti| {
        let (work, target, do_trans, do_inv) = configs[ti % 4];
        let tseed = seed.wrapping_add((ti as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            ^ 0xC0FF_EE59_A000_0001;
        let mut rows = work.to_vec();
        let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
        let cap = cap_init.min((total_wt as usize).saturating_add(cols));
        let mut ops: Vec<(usize, usize)> = Vec::with_capacity(cap.min(256));
        let mut rng = SplitMix64::new(tseed);
        let mut last_move: Option<(usize, usize)> = None;
        let mut stall = 0usize;
        let mut cands: Vec<(usize, usize, u32)> = Vec::with_capacity(64);

        while total_wt > cols as u32 {
            if ops.len() >= cap {
                return None;
            }
            let mut max_g = i32::MIN;
            let mut seen = 0u64;
            cands.clear();
            for (i, &ri) in rows.iter().enumerate() {
                let wi = ri.count_ones() as i32;
                if wi <= 1 {
                    continue;
                }
                for (j, &rj) in rows.iter().enumerate() {
                    if i == j || last_move == Some((i, j)) {
                        continue;
                    }
                    let nw = (ri ^ rj).count_ones();
                    let g = wi - (nw as i32);
                    if g > max_g {
                        max_g = g;
                        seen = 1;
                        cands.clear();
                        cands.push((i, j, nw));
                    } else if g == max_g {
                        seen += 1;
                        if cands.len() < 64 {
                            cands.push((i, j, nw));
                        } else {
                            let slot = (rng.next_u64() % seen) as usize;
                            if slot < 64 {
                                cands[slot] = (i, j, nw);
                            }
                        }
                    }
                }
            }
            let (i, j) = if max_g <= 0 && stall >= 3 {
                let mut piv = None;
                for c in 0..cols {
                    let bit = 1u64 << c;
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
            } else {
                let p = cands[(rng.next_u64() as usize) % cands.len()];
                (p.0, p.1)
            };
            let old_w = rows[i].count_ones();
            let old_tot = total_wt;
            rows[i] ^= rows[j];
            total_wt = total_wt - old_w + rows[i].count_ones();
            ops.push((i, j));
            last_move = Some((i, j));
            stall = if total_wt < old_tot { 0 } else { stall + 1 };
        }
        commute_reduce_u64(&mut ops);
        let mut c = build_circuit_from_xzl(cols, target, &[], &rows, &ops, do_inv);
        if do_trans {
            c = transpose_gf2_circuit(&c);
        }
        Some(c)
    });

    let mut best: Option<Gf2Circuit> = None;
    let mut best_n = usize::MAX;
    for c in res.into_iter().flatten() {
        accept_circuit(c, None, &mut best, &mut best_n);
    }
    best
}
