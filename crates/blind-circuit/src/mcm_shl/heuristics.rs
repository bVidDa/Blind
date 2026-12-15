use super::*;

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
fn synthesize_hcub(req_odds: &[i64], max_shift: u32) -> Vec<RawOp> {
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
            backward_1_candidates(&basis, &basis_set, t, cfg, false, None, &mut local);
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
                    backward_1_candidates(&sb, &ss, t, cfg, false, None, &mut loc);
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

/// Inserts `v` into sorted deduplicated `needed` if `v > 1`.
#[inline]
fn insert_needed(needed: &mut Vec<i64>, v: i64) {
    if v <= 1 {
        return;
    }
    if let Err(pos) = needed.binary_search(&v) {
        needed.insert(pos, v);
    }
}

/// Deterministic heuristic score for a backward decomposition state (lower is better).
fn score_decomp_state(needed: &[i64]) -> (usize, u32, u32) {
    let mut max_csd = 1u32;
    let mut sum_csd = 0u32;
    let mut sum_bits = 0u32;
    for &v in needed {
        let w = csd_weight(v as u64);
        if w > max_csd {
            max_csd = w;
        }
        sum_csd = sum_csd.saturating_add(w);
        sum_bits = sum_bits.saturating_add(64 - (v as u64).leading_zeros());
    }
    let lb = needed.len().max(csd_ops_lb(1, max_csd));
    (lb, sum_csd, sum_bits)
}

/// Generates strictly-smaller backward reductions for the largest target `t` in `needed`.
///
/// Every emitted `RawOp` satisfies `op.value == t`, `op.lhs_val < t`, `op.rhs_val < t`,
/// and `0 <= lhs_shift, rhs_shift <= max_shift`, guaranteeing topological validity on reversal.
fn gen_backward_reductions(t: i64, rest: &[i64], max_shift: u32, out: &mut Vec<(Vec<i64>, RawOp)>) {
    let s_max = max_shift.min(MAX_SAFE_SHIFT);
    let ti = t as i128;
    let t_bits = 64 - (t as u64).leading_zeros();

    let mut push_move = |a: i64, b: i64, op: RawOp| {
        if a < t && b < t {
            let mut next = rest.to_vec();
            insert_needed(&mut next, a);
            insert_needed(&mut next, b);
            out.push((next, op));
        }
    };

    // 1. Direct 1-op formation from `{1} U rest` (adds zero new subtargets).
    let mut avail = Vec::with_capacity(rest.len() + 1);
    avail.push(1i64);
    avail.extend_from_slice(rest);
    if let Some(op) = find_lshift_op_for_target(&avail, t, max_shift) {
        out.push((rest.to_vec(), op));
        return;
    }

    // 2. Exact `(2^s +/- 1)` factorization: `t = (u << s) +/- u`.
    for s in 1..=s_max {
        let p = 1i128 << s;
        if p - 1 > ti {
            break;
        }
        for (denom, sign, ok) in [(p + 1, 1i8, true), (p - 1, -1i8, s >= 2)] {
            if ok && ti % denom == 0 {
                let u = (ti / denom) as i64;
                if u > 1 && (u & 1) == 1 {
                    push_move(u, u, RawOp::new(u, s, u, 0, sign, t));
                }
            }
        }
    }

    // 3. Reuse `{1} U rest` via `t = (u << s) +/- a` or `t = (a << s) +/- u`.
    for &a_val in &avail {
        let a = a_val as i128;
        for (val, sign, ok) in [(ti - a, 1i8, ti > a), (ti + a, -1i8, true)] {
            if ok {
                let tz = val.trailing_zeros();
                if tz >= 1 && tz <= s_max {
                    let u = (val >> tz) as i64;
                    push_move(u, a_val, RawOp::new(u, tz, a_val, 0, sign, t));
                }
            }
        }
        let a_bits = 64 - (a_val as u64).leading_zeros();
        let s_lo = t_bits.saturating_sub(a_bits).max(1);
        for s in s_lo..=(s_lo + 1).min(s_max) {
            let Some(a_sh) = checked_shl_pos(a, s) else {
                break;
            };
            let (u, sign) = if a_sh < ti {
                ((ti - a_sh) as i64, 1i8)
            } else if a_sh > ti && a_sh - ti < ti {
                ((a_sh - ti) as i64, -1i8)
            } else {
                continue;
            };
            if (u & 1) == 1 {
                push_move(a_val, u, RawOp::new(a_val, s, u, 0, sign, t));
            }
        }
    }

    // 4. Bit-window / periodic-block split: `t = (hi_odd << s_eff) +/- lo`.
    let split_hi = t_bits.saturating_sub(1).min(s_max);
    for s in 1..=split_hi {
        let hi_add = ti >> s;
        let hi_sub = hi_add + 1;
        for (hi, lo, sign) in [
            (hi_add, ti - (hi_add << s), 1i8),
            (hi_sub, (hi_sub << s) - ti, -1i8),
        ] {
            if hi > 0 && lo > 0 && (lo & 1) == 1 {
                let tz = hi.trailing_zeros();
                let s_eff = s + tz;
                if s_eff <= s_max {
                    let hi_odd = (hi >> tz) as i64;
                    push_move(
                        hi_odd,
                        lo as i64,
                        RawOp::new(hi_odd, s_eff, lo as i64, 0, sign, t),
                    );
                }
            }
        }
    }
}

/// Top-down beam search over factorizations, unit peels, and periodic bit-block splits.
///
/// Finds short circuits for 20+ bit and periodic constants (e.g., `699051 -> 5 ops`,
/// `349525 -> 4 ops`, `11184811 -> 5 ops`, `12509 -> 4 ops`) in `< 1 ms`.
fn synthesize_decompose_beam(
    req_odds: &[i64],
    max_shift: u32,
    upper_bound: usize,
) -> Option<Vec<RawOp>> {
    const BEAM_WIDTH: usize = 48;
    const MAX_BEAM_DEPTH: usize = 14;
    const MAX_STATE_TARGETS: usize = 8;

    let max_depth = upper_bound.saturating_sub(1).min(MAX_BEAM_DEPTH);
    if max_shift == 0 || max_depth == 0 || req_odds.is_empty() || req_odds.len() > 6 {
        return None;
    }

    let mut beam: Vec<(Vec<i64>, Vec<RawOp>)> = vec![(req_odds.to_vec(), Vec::new())];
    let mut children: Vec<(Vec<i64>, RawOp)> = Vec::new();

    for depth in 0..max_depth {
        let mut next_map: FxHashMap<Vec<i64>, Vec<RawOp>> = FxHashMap::default();
        for (needed, rev_ops) in &beam {
            let Some(&t) = needed.last() else {
                let mut fwd = rev_ops.clone();
                fwd.reverse();
                return Some(fwd);
            };
            let rest = &needed[..needed.len() - 1];
            children.clear();
            gen_backward_reductions(t, rest, max_shift, &mut children);
            for (next_needed, op) in children.drain(..) {
                if next_needed.is_empty() {
                    let mut fwd = rev_ops.clone();
                    fwd.push(op);
                    fwd.reverse();
                    return Some(fwd);
                }
                if next_needed.len() > MAX_STATE_TARGETS {
                    continue;
                }
                let (lb, _, _) = score_decomp_state(&next_needed);
                if depth + 1 + lb > max_depth {
                    continue;
                }
                next_map.entry(next_needed).or_insert_with(|| {
                    let mut next_ops = rev_ops.clone();
                    next_ops.push(op);
                    next_ops
                });
            }
        }
        if next_map.is_empty() {
            break;
        }
        type RankedState = ((usize, u32, u32), Vec<i64>, Vec<RawOp>);
        let mut ranked: Vec<RankedState> = next_map
            .into_iter()
            .map(|(n, ops)| (score_decomp_state(&n), n, ops))
            .collect();
        ranked.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        ranked.truncate(BEAM_WIDTH);
        beam = ranked.into_iter().map(|(_, n, ops)| (n, ops)).collect();
    }
    None
}

/// Computes odd fundamentals linking pairs of remaining targets `(t_i, t_j)`.
fn collect_pair_diffs(rem: &[i64], max_shift: u32, cap: i64) -> FxHashMap<i64, u32> {
    let (mut diffs, s_lim) = (FxHashMap::default(), max_shift.min(4));
    for (i, &ti) in rem.iter().enumerate() {
        for &tj in &rem[i + 1..] {
            for s in 0..=s_lim {
                let a_sh = (ti as i128) << s;
                for val in [(tj as i128 - a_sh).abs(), tj as i128 + a_sh] {
                    let tz = val.trailing_zeros();
                    if val > 1 && tz <= max_shift {
                        let odd = val >> tz;
                        if odd > 1 && odd <= cap as i128 {
                            *diffs.entry(odd as i64).or_insert(0) += 1;
                        }
                    }
                }
            }
        }
    }
    diffs
}

fn score_beam_state(
    basis: &[i64],
    basis_set: &FxHashSet<i64>,
    rem: &[i64],
    cfg: SearchCfg,
) -> usize {
    let succ_set: FxHashSet<i64> = gen_lshift_succs(basis, basis_set, cfg)
        .into_iter()
        .map(|(v, _)| v)
        .collect();
    let (mut hits, mut loc) = (0usize, FxHashSet::default());
    for &t in rem {
        loc.clear();
        backward_1_candidates(basis, basis_set, t, cfg, false, None, &mut loc);
        if loc.iter().any(|w| succ_set.contains(w)) {
            hits += 1;
        }
    }
    hits
}

/// Multi-target Steiner-beam Hcub synthesizer: searches over Steiner node choices with
/// cascading `absorb_lshift_targets`, exhaustive Round-0 seeding, common target-pair
/// difference sharing, and diverse `(absorbed, dist2)` beam retention.
fn synthesize_steiner_beam(
    req_odds: &[i64],
    max_shift: u32,
    upper_bound: usize,
) -> Option<Vec<RawOp>> {
    const BEAM_ABSORB: usize = 16;
    const BEAM_DIST2: usize = 6;
    const EXTRA_NON_BWD: usize = 12;

    let lb = req_odds.len();
    if max_shift == 0 || !(2..=24).contains(&lb) || upper_bound <= lb {
        return None;
    }
    let max_target = req_odds.iter().copied().max().unwrap_or(1);
    if max_target > (1i64 << 28) {
        return None;
    }
    let cfg = SearchCfg {
        max_shift,
        val_cap: search_value_cap(max_target, max_shift),
    };

    let (mut init_b, mut init_s) = (vec![1i64], FxHashSet::default());
    init_s.insert(1i64);
    let (mut init_r, mut init_o) = (req_odds.to_vec(), Vec::new());
    absorb_lshift_targets(
        &mut init_b,
        &mut init_s,
        &mut init_r,
        &mut init_o,
        max_shift,
    );
    if init_r.is_empty() {
        return (init_o.len() < upper_bound).then_some(init_o);
    }

    let max_rounds = (upper_bound - lb - 1).min(5);
    if max_rounds == 0 {
        return None;
    }
    type BeamState = (Vec<i64>, FxHashSet<i64>, Vec<i64>, Vec<RawOp>);
    let (mut beam, mut best): (Vec<BeamState>, Option<Vec<RawOp>>) =
        (vec![(init_b, init_s, init_r, init_o)], None);

    for round in 0..max_rounds {
        let cur_best_len = best.as_ref().map_or(upper_bound, Vec::len);
        if lb + round + 1 >= cur_best_len {
            break;
        }
        let mut next_map: FxHashMap<Vec<i64>, (usize, usize, usize, BeamState)> =
            FxHashMap::default();
        for (basis, basis_set, rem, ops) in &beam {
            let succs = gen_lshift_succs(basis, basis_set, cfg);
            let (mut bwd_hits, mut loc) = (FxHashMap::default(), FxHashSet::default());
            for &t in rem {
                loc.clear();
                backward_1_candidates(basis, basis_set, t, cfg, false, None, &mut loc);
                for &w in &loc {
                    *bwd_hits.entry(w).or_insert(0u32) += 1;
                }
            }
            let pair_diffs = collect_pair_diffs(rem, max_shift, cfg.val_cap);
            let (mut cands, mut extra) = (Vec::new(), Vec::new());
            let exhaustive_round0 = round == 0 && succs.len() <= 64;
            for &(w, op_w) in &succs {
                if exhaustive_round0 || bwd_hits.contains_key(&w) {
                    cands.push((w, op_w));
                } else if let Some(&pd) = pair_diffs.get(&w) {
                    extra.push((pd as u64 * 100, w, op_w));
                }
            }
            extra.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            cands.extend(
                extra
                    .into_iter()
                    .take(EXTRA_NON_BWD)
                    .map(|(_, w, o)| (w, o)),
            );

            let mut expanded = Vec::new();
            for (w, op_w) in cands {
                let (mut nb, mut ns, mut nr, mut no) =
                    (basis.clone(), basis_set.clone(), rem.clone(), ops.clone());
                nb.push(w);
                ns.insert(w);
                no.push(op_w);
                absorb_lshift_targets(&mut nb, &mut ns, &mut nr, &mut no, max_shift);
                let limit = best.as_ref().map_or(upper_bound, Vec::len);
                if nr.is_empty() {
                    if no.len() < limit {
                        best = Some(no);
                    }
                    continue;
                }
                if no.len() + nr.len() >= limit {
                    continue;
                }
                let mut key = nb.clone();
                key.sort_unstable();
                if !next_map.contains_key(&key) {
                    let bh = (bwd_hits.get(&w).copied().unwrap_or(0)
                        + pair_diffs.get(&w).copied().unwrap_or(0))
                        as usize;
                    expanded.push((nr.len(), bh, key, (nb, ns, nr, no)));
                }
            }
            expanded.sort_unstable_by(|a, b| {
                (a.0, usize::MAX - a.1)
                    .cmp(&(b.0, usize::MAX - b.1))
                    .then_with(|| a.2.cmp(&b.2))
            });
            if !exhaustive_round0 {
                expanded.truncate(12);
            }
            for (nr_len, _, key, st) in expanded {
                if let std::collections::hash_map::Entry::Vacant(e) = next_map.entry(key) {
                    let d2 = score_beam_state(&st.0, &st.1, &st.2, cfg);
                    let no_len = st.3.len();
                    e.insert((nr_len, d2, no_len, st));
                }
            }
        }
        if best.is_some() || next_map.is_empty() {
            break;
        }
        let mut all: Vec<_> = next_map.into_iter().collect();
        all.sort_unstable_by(|a, b| {
            (a.1 .0, usize::MAX - a.1 .1, a.1 .2)
                .cmp(&(b.1 .0, usize::MAX - b.1 .1, b.1 .2))
                .then_with(|| a.0.cmp(&b.0))
        });
        let rest = if all.len() > BEAM_ABSORB {
            all.split_off(BEAM_ABSORB)
        } else {
            Vec::new()
        };
        let mut next_beam: Vec<BeamState> = all.into_iter().map(|x| x.1 .3).collect();
        let mut rest = rest;
        rest.sort_unstable_by(|a, b| {
            (usize::MAX - a.1 .1, a.1 .0, a.1 .2)
                .cmp(&(usize::MAX - b.1 .1, b.1 .0, b.1 .2))
                .then_with(|| a.0.cmp(&b.0))
        });
        next_beam.extend(rest.into_iter().take(BEAM_DIST2).map(|x| x.1 .3));
        beam = next_beam;
    }
    best
}

/// Portfolio upper-bound heuristic synthesizer (strictly left-shift, deterministic).
pub(super) fn synthesize_upper_bound(req_odds: &[i64], max_shift: u32) -> Vec<RawOp> {
    let mut best = synthesize_hcub(req_odds, max_shift);
    let lb = req_odds.len();
    if best.len() <= lb {
        return best;
    }
    let max_target = req_odds.iter().copied().max().unwrap_or(1);
    if max_shift >= 1 && max_target <= (i64::MAX / 4) && req_odds.len() <= 6 {
        if let Some(beam) = synthesize_decompose_beam(req_odds, max_shift, best.len()) {
            if beam.len() < best.len() {
                best = beam;
            }
        }
    }
    if best.len() > lb {
        if let Some(sbeam) = synthesize_steiner_beam(req_odds, max_shift, best.len()) {
            if sbeam.len() < best.len() {
                best = sbeam;
            }
        }
    }
    best
}
