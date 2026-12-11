use super::*;

fn csd_weight(mut n: u64) -> u32 {
    let mut w = 0u32;
    while n > 0 {
        if (n & 1) == 1 {
            w += 1;
            n = if (n & 3) == 3 { (n >> 1) + 1 } else { n >> 1 };
        } else {
            n >>= 1;
        }
    }
    w
}

/// Emits a strictly-left-shift CSD chain for odd `target >= 3`, respecting `max_shift`.
fn emit_csd_target(
    basis: &mut Vec<i64>,
    basis_set: &mut FxHashSet<i64>,
    ops: &mut Vec<RawOp>,
    target: i64,
    max_shift: u32,
) {
    if basis_set.contains(&target) {
        return;
    }
    let mut digits: Vec<(u32, i8)> = Vec::new();
    let mut n = target as u64;
    let mut pos = 0u32;
    while n > 0 {
        if (n & 1) == 1 {
            if (n & 3) == 3 {
                digits.push((pos, -1));
                n = (n >> 1) + 1;
            } else {
                digits.push((pos, 1));
                n >>= 1;
            }
        } else {
            n >>= 1;
        }
        pos += 1;
    }

    let &(msb_pos, _) = digits.last().expect("positive target has CSD digits");
    let mut cur_val: i128 = 1;
    let mut cur_bit = msb_pos;

    for &(d_pos, d_sign) in digits.iter().rev().skip(1) {
        let mut gap = cur_bit - d_pos;
        while gap > max_shift {
            let (step, sh) = if max_shift == 0 {
                (1u32, 0u32)
            } else {
                let s = max_shift.min(gap - 1).max(1);
                (s, s - 1)
            };
            let next_val = cur_val << step;
            let next_i64 = next_val as i64;
            if basis_set.insert(next_i64) {
                ops.push(RawOp::new(
                    cur_val as i64,
                    sh,
                    cur_val as i64,
                    sh,
                    1,
                    next_i64,
                ));
                basis.push(next_i64);
            }
            cur_val = next_val;
            gap -= step;
        }

        let next_val = if d_sign == 1 {
            (cur_val << gap) + 1
        } else {
            (cur_val << gap) - 1
        };
        let next_i64 = next_val as i64;
        if basis_set.insert(next_i64) {
            ops.push(RawOp::new(cur_val as i64, gap, 1, 0, d_sign, next_i64));
            basis.push(next_i64);
        }
        cur_val = next_val;
        cur_bit = d_pos;
    }
    debug_assert_eq!(cur_val as i64, target);
}

fn can_pair_with_new(basis: &[i64], new_w: i64, target: i64, max_shift: u32) -> bool {
    let w = new_w as i128;
    let t = target as i128;
    let s_max = max_shift.min(MAX_SAFE_SHIFT);

    for s in 1..=s_max {
        let Some(w_sh) = checked_shl_pos(w, s) else {
            break;
        };
        if w_sh + w == t || w_sh - w == t {
            return true;
        }
        if w_sh - w > t {
            break;
        }
    }

    for &a_val in basis {
        let a = a_val as i128;
        for (x, y) in [(w, a), (a, w)] {
            for s in 1..=s_max {
                let Some(x_sh) = checked_shl_pos(x, s) else {
                    break;
                };
                if x_sh + y == t || (x_sh - y).abs() == t {
                    return true;
                }
                if x_sh > t + y {
                    break;
                }
            }
        }
    }
    false
}

/// Pure-integer Hcub-style heuristic synthesizer (strictly left-shift).
pub(super) fn synthesize_hcub(req_odds: &[i64], max_shift: u32) -> Vec<RawOp> {
    let mut basis: Vec<i64> = vec![1];
    let mut basis_set: FxHashSet<i64> = FxHashSet::default();
    basis_set.insert(1);
    let mut rem: Vec<i64> = req_odds.to_vec();
    let mut ops: Vec<RawOp> = Vec::new();

    let max_target = req_odds.iter().copied().max().unwrap_or(1);
    let cfg = SearchCfg {
        max_shift,
        val_cap: search_value_cap(max_target, max_shift),
    };
    let use_graph = max_shift >= 1 && max_target <= (1i64 << 40);

    while !rem.is_empty() {
        absorb_lshift_targets(&mut basis, &mut basis_set, &mut rem, &mut ops, max_shift);
        if rem.is_empty() {
            break;
        }

        if !use_graph || basis.len() > 40 {
            let next_t = rem.remove(0);
            emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
            continue;
        }

        let succs = gen_lshift_succs(&basis, &basis_set, cfg);
        if succs.is_empty() {
            let next_t = rem.remove(0);
            emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
            continue;
        }

        let mut bwd_hits: FxHashMap<i64, u64> = FxHashMap::default();
        for &t in &rem {
            let mut local: FxHashSet<i64> = FxHashSet::default();
            backward_1_candidates(&basis, &basis_set, t, cfg, false, &mut local);
            for w in local {
                *bwd_hits.entry(w).or_insert(0) += 1;
            }
        }

        // Phase 1: direct distance-2 candidates (w in succs ∩ backward_1).
        let mut best_cand: Option<(u64, i64, RawOp)> = None;
        for &(w, op_w) in &succs {
            if let Some(&hits) = bwd_hits.get(&w) {
                let mut sb = basis.clone();
                let mut ss = basis_set.clone();
                let mut sr = rem.clone();
                let mut so = Vec::new();
                sb.push(w);
                ss.insert(w);
                absorb_lshift_targets(&mut sb, &mut ss, &mut sr, &mut so, max_shift);
                let absorbed = (rem.len() - sr.len()) as u64;
                let mut dist2_bonus = 0u64;
                for &t in &sr {
                    let mut loc = FxHashSet::default();
                    backward_1_candidates(&sb, &ss, t, cfg, false, &mut loc);
                    if loc
                        .iter()
                        .any(|c| find_lshift_op_for_target(&sb, *c, max_shift).is_some())
                    {
                        dist2_bonus += 1;
                    }
                }
                let score = absorbed * 1_000_000 + hits * 10_000 + dist2_bonus * 1_000;
                if best_cand.is_none_or(|(bs, bw, _)| score > bs || (score == bs && w < bw)) {
                    best_cand = Some((score, w, op_w));
                }
            }
        }

        if let Some((_, w, op_w)) = best_cand {
            basis.push(w);
            basis_set.insert(w);
            ops.push(op_w);
            continue;
        }

        // Phase 2: Hcub distance-3 overlap.
        let bwd_vec: Vec<i64> = bwd_hits.keys().copied().collect();
        let mut best_d3: Option<(u64, i64, RawOp)> = None;
        for &(w, op_w) in &succs[..succs.len().min(600)] {
            let mut hits_d3 = 0u64;
            for &bw in &bwd_vec {
                if can_pair_with_new(&basis, w, bw, max_shift) {
                    hits_d3 += bwd_hits[&bw];
                }
            }
            if hits_d3 > 0 {
                let score = hits_d3 * 1_000;
                if best_d3.is_none_or(|(bs, bw, _)| score > bs || (score == bs && w < bw)) {
                    best_d3 = Some((score, w, op_w));
                }
            }
        }

        if let Some((_, w, op_w)) = best_d3 {
            basis.push(w);
            basis_set.insert(w);
            ops.push(op_w);
            continue;
        }

        // Phase 3: CSD fallback for lowest-CSD-weight remaining target.
        let best_idx = rem
            .iter()
            .enumerate()
            .min_by_key(|&(_, &t)| (csd_weight(t as u64), t))
            .map(|(i, _)| i)
            .unwrap_or(0);
        let next_t = rem.remove(best_idx);
        emit_csd_target(&mut basis, &mut basis_set, &mut ops, next_t, max_shift);
    }

    ops
}
