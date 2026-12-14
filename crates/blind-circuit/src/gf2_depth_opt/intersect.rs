//! Depth-Bounded Multi-Wire Intersection CSE + Cancellation-Paar + Depth-Safe Algebraic `4->3`
//! Rewrite Pass (`cols <= 64`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_opt::compact_gf2_circuit;
use super::super::gf2_xor::{finalize_gf2_circuit, SplitMix64};
use super::super::gf2_xzl::extract_unique_targets;
use super::super::{Gf2Circuit, Gf2Output, Gf2XorOp};
use super::bp::run_depth_bp_capped;
use super::peel::emit_depth_gate;
use super::{compact_wire_defs_u64, slack_pair_cancel_u64, DepthDag};

#[inline]
fn ceil_log2_u64(v: u64) -> usize {
    if v <= 1 {
        0
    } else {
        (64 - (v - 1).leading_zeros()) as usize
    }
}

/// Depth-bounded Kraft-feasible Multi-Wire Intersection CSE + Cancellation-Paar + Depth-BP / MITM.
pub(crate) fn depth_intersection_bp_trial(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    max_depth: usize,
    use_bp_finish: bool,
    seed: u64,
) -> Option<Gf2Circuit> {
    if rows == 0 || cols == 0 || rows > 64 || cols > 64 || max_depth < 2 {
        return None;
    }
    let cap = 1u64 << max_depth.min(62);
    let half_cap = 1u64 << (max_depth - 1).min(62);
    if row_masks.iter().any(|&m| (m.count_ones() as u64) > cap) {
        return None;
    }

    let mut regs: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
    let mut depths: Vec<usize> = vec![0usize; cols];
    let mut mask_best: FxHashMap<u64, (usize, usize)> =
        (0..cols).map(|j| (1u64 << j, (j, 0))).collect();
    let mut ops: Vec<Gf2XorOp> = Vec::with_capacity(cols * 5);
    let mut rep: Vec<Vec<usize>> = row_masks
        .iter()
        .map(|&rm| {
            let mut ts = Vec::new();
            let mut m = rm;
            while m != 0 {
                let c = m.trailing_zeros() as usize;
                m &= m - 1;
                ts.push(c);
            }
            ts
        })
        .collect();
    let mut rng = SplitMix64::new(seed);

    let row_kraft_ok = |ts: &[usize], subset: &[usize], add_cost: u64, ds: &[usize]| -> bool {
        let mut sc = add_cost;
        for &t in ts {
            if !subset.contains(&t) {
                sc = sc.saturating_add(1u64 << ds[t].min(62));
                if sc > cap {
                    return false;
                }
            }
        }
        true
    };

    // Phase 1: Iteratively extract highest-saving Kraft-feasible subsets (pure 2-wire OR 2..=16).
    let slack = u32::from((seed & 3) == 3);
    let pure_2wire = (seed / 7).is_multiple_of(3);
    let bp_stop_terms = if max_depth >= 5 { 5 } else { 4 };
    let early_bp_ops = [24usize, 36, 48, 84][((seed >> 5) as usize) % 4];
    for _ in 0..160 {
        let max_len = rep.iter().map(Vec::len).max().unwrap_or(0);
        if max_len <= 2 || (use_bp_finish && max_len <= bp_stop_terms && ops.len() <= early_bp_ops)
        {
            break;
        }
        let mut best_sav = 0u32;
        let mut cands: Vec<(u32, i32, Vec<usize>)> = Vec::new();
        let mut seen_sets: FxHashSet<Vec<usize>> = FxHashSet::default();

        // 1a. Multi-wire row-pair intersections (`|S| >= 3`, Kraft sum <= 2^{D-1}).
        if !pure_2wire {
            for r1 in 0..rows {
                if rep[r1].len() < 3 {
                    continue;
                }
                for r2 in (r1 + 1)..rows {
                    if rep[r2].len() < 3 {
                        continue;
                    }
                    let mut inter: Vec<usize> = rep[r1]
                        .iter()
                        .copied()
                        .filter(|w| rep[r2].contains(w))
                        .collect();
                    if inter.len() < 3 {
                        continue;
                    }
                    inter.sort_unstable_by_key(|&w| (depths[w], w));
                    let mut ks: u64 = inter.iter().map(|&w| 1u64 << depths[w].min(62)).sum();
                    while inter.len() >= 3 && ks > half_cap {
                        let drop_w = inter.pop().unwrap();
                        ks -= 1u64 << depths[drop_w].min(62);
                    }
                    if inter.len() < 3 || ks > half_cap {
                        continue;
                    }
                    inter.sort_unstable();
                    if !seen_sets.insert(inter.clone()) {
                        continue;
                    }
                    let d_s = ceil_log2_u64(ks);
                    if d_s >= max_depth {
                        continue;
                    }
                    let add_c = 1u64 << d_s.min(62);
                    let mut valid_m = 0u32;
                    for ts in &rep {
                        if ts.len() >= inter.len()
                            && inter.iter().all(|w| ts.contains(w))
                            && row_kraft_ok(ts, &inter, add_c, &depths)
                        {
                            valid_m += 1;
                        }
                    }
                    if valid_m < 2 {
                        continue;
                    }
                    let sav = ((inter.len() as u32) - 1) * (valid_m - 1);
                    let waste = (add_c as i32) - (ks as i32);
                    if sav > best_sav {
                        best_sav = sav;
                        let keep = best_sav.saturating_sub(slack).max(1);
                        cands.retain(|c| c.0 >= keep);
                        cands.push((sav, -waste, inter));
                    } else if sav >= best_sav.saturating_sub(slack).max(1) && cands.len() < 32 {
                        cands.push((sav, -waste, inter));
                    }
                }
            }
        }

        // 1b. All 2-wire pairs across active wires (`|S| == 2`).
        let mut pair_cnt: FxHashMap<(usize, usize), u32> = FxHashMap::default();
        for ts in &rep {
            for p in 0..ts.len() {
                let u = ts[p];
                if depths[u] + 1 >= max_depth {
                    continue;
                }
                for &v in &ts[(p + 1)..] {
                    let nd = 1 + depths[u].max(depths[v]);
                    if nd >= max_depth {
                        continue;
                    }
                    let add_c = 1u64 << nd.min(62);
                    if row_kraft_ok(ts, &[u, v], add_c, &depths) {
                        let key = if u < v { (u, v) } else { (v, u) };
                        *pair_cnt.entry(key).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut pairs_sorted: Vec<((usize, usize), u32)> =
            pair_cnt.into_iter().filter(|&(_, c)| c >= 2).collect();
        pairs_sorted.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        for ((u, v), cnt) in pairs_sorted.into_iter().take(48) {
            let sav = cnt - 1;
            let nd = 1 + depths[u].max(depths[v]);
            let ks = (1u64 << depths[u].min(62)) + (1u64 << depths[v].min(62));
            let waste = ((1u64 << nd.min(62)) as i32) - (ks as i32);
            if sav > best_sav {
                best_sav = sav;
                let keep = best_sav.saturating_sub(slack).max(1);
                cands.retain(|c| c.0 >= keep);
                cands.push((sav, -waste, vec![u, v]));
            } else if sav >= best_sav.saturating_sub(slack).max(1) && cands.len() < 40 {
                cands.push((sav, -waste, vec![u, v]));
            }
        }

        if cands.is_empty() {
            break;
        }
        cands.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
        let top_sav = cands[0].0;
        let top_n = cands
            .iter()
            .take_while(|c| c.0 >= top_sav.saturating_sub(slack))
            .count()
            .max(1);
        let chosen = cands[(rng.next_u64() as usize) % top_n].2.clone();

        // Build `chosen` via free-reuse + GLOBAL-FREQUENCY-AWARE minimal-depth pairing
        // (prefers internal pairs `(u, v)` that are ALSO shared by other rows in `rep`!),
        // and immediately substitutes reusable intermediate pairs into Kraft-feasible rows!
        let mut ts_sub = chosen.clone();
        while ts_sub.len() >= 2 {
            let mut free = None;
            'scan: for p in 0..ts_sub.len() {
                for q in (p + 1)..ts_sub.len() {
                    let x = regs[ts_sub[p]] ^ regs[ts_sub[q]];
                    let pd = 1 + depths[ts_sub[p]].max(depths[ts_sub[q]]);
                    if x == 0 || mask_best.get(&x).is_some_and(|&(_, ed)| ed <= pd) {
                        free = Some((p, q));
                        break 'scan;
                    }
                }
            }
            let (a, b) = if let Some((p, q)) = free {
                let b = ts_sub.swap_remove(q);
                let a = ts_sub.swap_remove(p);
                (a, b)
            } else {
                // Find minimum depth pair `(p, q)` maximizing global frequency across `rep`!
                let mut best_pq: Option<(usize, u32, usize, usize)> = None;
                for p in 0..ts_sub.len() {
                    for q in (p + 1)..ts_sub.len() {
                        let (wp, wq) = (ts_sub[p], ts_sub[q]);
                        let pd = 1 + depths[wp].max(depths[wq]);
                        let mut freq = 0u32;
                        for rts in &rep {
                            if rts.contains(&wp) && rts.contains(&wq) {
                                freq += 1;
                            }
                        }
                        if best_pq.is_none_or(|bp| pd < bp.0 || (pd == bp.0 && freq > bp.1)) {
                            best_pq = Some((pd, freq, p, q));
                        }
                    }
                }
                let (_, _, p, q) = best_pq.unwrap();
                let b = ts_sub.swap_remove(q);
                let a = ts_sub.swap_remove(p);
                (a, b)
            };
            if regs[a] == regs[b] {
                continue;
            }
            let dst = emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, a, b);
            if !ts_sub.is_empty() && depths[dst] < max_depth {
                let mid_c = 1u64 << depths[dst].min(62);
                for rts in &mut rep {
                    if !(rts.len() >= chosen.len() && chosen.iter().all(|w| rts.contains(w)))
                        && rts.contains(&a)
                        && rts.contains(&b)
                        && row_kraft_ok(rts, &[a, b], mid_c, &depths)
                    {
                        rts.retain(|&t| t != a && t != b);
                        rts.push(dst);
                    }
                }
            }
            ts_sub.push(dst);
        }
        let Some(dst) = ts_sub.pop() else {
            continue;
        };
        let add_c = 1u64 << depths[dst].min(62);
        let mut replaced_any = false;
        for ts in &mut rep {
            if ts.len() >= chosen.len()
                && chosen.iter().all(|w| ts.contains(w))
                && row_kraft_ok(ts, &chosen, add_c, &depths)
            {
                ts.retain(|w| !chosen.contains(w));
                ts.push(dst);
                replaced_any = true;
            }
        }
        let m_dst = regs[dst];
        if m_dst.count_ones() >= 3 && depths[dst] < max_depth {
            for ts in &mut rep {
                let mut in_bits = 0u64;
                let mut non_in_cost = 0u64;
                for &t in ts.iter() {
                    if t < cols {
                        in_bits |= 1u64 << t;
                    } else {
                        non_in_cost = non_in_cost.saturating_add(1u64 << depths[t].min(62));
                    }
                }
                let cur_pc = in_bits.count_ones();
                if cur_pc < 2 {
                    continue;
                }
                let after = in_bits ^ m_dst;
                let new_pc = after.count_ones();
                let new_cost = non_in_cost
                    .saturating_add(u64::from(new_pc))
                    .saturating_add(add_c);
                if new_pc + 1 < cur_pc && new_cost <= cap {
                    ts.retain(|&t| t >= cols);
                    let mut ab = after;
                    while ab != 0 {
                        let c = ab.trailing_zeros() as usize;
                        ab &= ab - 1;
                        ts.push(c);
                    }
                    if let Some(pos) = ts.iter().position(|&t| t == dst) {
                        ts.swap_remove(pos);
                    } else {
                        ts.push(dst);
                    }
                    replaced_any = true;
                }
            }
        }
        if !replaced_any {
            break;
        }
    }

    if use_bp_finish && ops.len() <= 115 {
        let targets = extract_unique_targets(row_masks);
        if targets.len() <= 64 {
            let mode = [1u8, 2, 3, 6, 8, 9][((seed as usize) / 5) % 6];
            if let Some(bp_ops) = run_depth_bp_capped(
                cols,
                &targets,
                None,
                None,
                &ops,
                max_depth,
                mode,
                rng.next_u64(),
                rows * 5,
                6,
            ) {
                let c = finalize_gf2_circuit(rows, cols, row_masks, bp_ops, false);
                if c.max_depth() <= max_depth {
                    return Some(c);
                }
            }
        }
    }

    let mut row_reg: Vec<Option<usize>> = vec![None; rows];
    let mut rem_rows: Vec<usize> = Vec::new();
    for (r, &tm) in row_masks.iter().enumerate() {
        if tm == 0 {
            continue;
        }
        if let Some(&(ex, ed)) = mask_best.get(&tm) {
            if ed <= max_depth {
                row_reg[r] = Some(ex);
                continue;
            }
        }
        rem_rows.push(r);
    }

    while !rem_rows.is_empty() {
        let mut prog = true;
        while prog {
            prog = false;
            let mut i = 0;
            while i < rem_rows.len() {
                let r = rem_rows[i];
                let t = row_masks[r];
                if let Some(&(ex, ed)) = mask_best.get(&t) {
                    if ed <= max_depth {
                        row_reg[r] = Some(ex);
                        rem_rows.swap_remove(i);
                        prog = true;
                        continue;
                    }
                }
                let mut pair = None;
                for (u, &ru) in regs.iter().enumerate() {
                    if depths[u] >= max_depth {
                        continue;
                    }
                    if let Some(&(v, dv)) = mask_best.get(&(t ^ ru)) {
                        if u < v && dv < max_depth {
                            pair = Some((u, v));
                            break;
                        }
                    }
                }
                if let Some((u, v)) = pair {
                    let dst =
                        emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, u, v);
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
        let mut freq: FxHashMap<u64, u32> = FxHashMap::default();
        for &r in &rem_rows {
            let t = row_masks[r];
            for (u, &ru) in regs.iter().enumerate() {
                if depths[u] >= max_depth {
                    continue;
                }
                let z = t ^ ru;
                if z != 0 && mask_best.get(&z).is_none_or(|&(_, ed)| ed >= max_depth) {
                    *freq.entry(z).or_insert(0) += 1;
                }
            }
        }
        let mut shared: Vec<(u32, u64)> = freq
            .into_iter()
            .filter(|&(_, c)| c >= 2)
            .map(|(z, c)| (c, z))
            .collect();
        shared.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut added = false;
        for &(_, z) in shared.iter().take(32) {
            for (u, &ru) in regs.iter().enumerate() {
                if depths[u] + 1 >= max_depth {
                    continue;
                }
                if let Some(&(v, dv)) = mask_best.get(&(z ^ ru)) {
                    if u < v && dv + 1 < max_depth {
                        emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, u, v);
                        added = true;
                        break;
                    }
                }
            }
            if added {
                break;
            }
        }
        if added {
            continue;
        }
        let r = *rem_rows.iter().min_by_key(|&&r| (rep[r].len(), r)).unwrap();
        let mut ts = std::mem::take(&mut rep[r]);
        while ts.len() >= 2 {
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
            if regs[a] == regs[b] {
                continue;
            }
            let dst = emit_depth_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, a, b);
            ts.push(dst);
        }
        row_reg[r] = ts.pop();
        rem_rows.retain(|&x| x != r);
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

/// Depth-safe full-circuit algebraic `4->3`, `2->1`, and 4-leaf `3->2`/`3->1` rewrite pass
/// enforcing exact ASAP/ALAP deadlines across ALL fanout-1 chains (`cols <= 64`).
pub(crate) fn depth_4_to_3_pass(circuit: &Gf2Circuit, max_depth: usize) -> Gf2Circuit {
    let mut cur = slack_pair_cancel_u64(circuit, max_depth);
    let n = cur.cols;
    for _ in 0..40 {
        let dag = DepthDag::build(&cur, max_depth);
        let k = cur.ops.len();
        let total = n + k;
        let op_pairs: Vec<(usize, usize)> = cur.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();

        let mut chains: Vec<(usize, usize, [usize; 3])> = Vec::new();
        for g in 0..k {
            let gr = n + g;
            if !dag.is_out[gr] && dag.consumers[gr].len() == 1 {
                let h = dag.consumers[gr][0];
                let (ha, hb) = op_pairs[h];
                let s = if ha == gr { hb } else { ha };
                let (pa, pb) = op_pairs[g];
                chains.push((g, h, [pa, pb, s]));
            }
        }
        let mut improved = false;

        // 1a. Direct `2->1` reuse respecting exact ALAP deadline.
        'direct: for &(_, h, [pa, pb, s]) in &chains {
            let hr = n + h;
            let dl = dag.alap[hr];
            for (keep_leaf, x1, x2) in [(pa, pb, s), (pb, pa, s)] {
                if dag.asap[keep_leaf] >= dl {
                    continue;
                }
                let want = dag.regs[x1] ^ dag.regs[x2];
                if let Some(&(w, dw)) = dag.mask_best.get(&want) {
                    if w != keep_leaf
                        && dw < dl
                        && !dag.desc.is_desc(w, hr)
                        && !dag.desc.is_desc(keep_leaf, hr)
                    {
                        let mut wd: Vec<Option<(usize, usize)>> = vec![None; total];
                        for (idx, &(a, b)) in op_pairs.iter().enumerate() {
                            wd[n + idx] = Some((a, b));
                        }
                        wd[hr] = Some((keep_leaf, w));
                        if let Some(cand) = compact_wire_defs_u64(&cur, &wd, &out_wires) {
                            if cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth {
                                cur = slack_pair_cancel_u64(&cand, max_depth);
                                improved = true;
                                break 'direct;
                            }
                        }
                    }
                }
            }
        }
        if improved {
            continue;
        }

        // 1b. 4-leaf fanout-1 subtree `3->1` & `3->2` direct mask reuse respecting ALAP.
        'direct4: for &(g, h, [pa, pb, s]) in &chains {
            let hr = n + h;
            let dl = dag.alap[hr];
            let leaves4 = if pa >= n && !dag.is_out[pa] && dag.consumers[pa].len() == 1 {
                let (qa, qb) = op_pairs[pa - n];
                Some([qa, qb, pb, s])
            } else if pb >= n && !dag.is_out[pb] && dag.consumers[pb].len() == 1 {
                let (qa, qb) = op_pairs[pb - n];
                Some([pa, qa, qb, s])
            } else if s >= n && !dag.is_out[s] && dag.consumers[s].len() == 1 {
                let (qa, qb) = op_pairs[s - n];
                Some([pa, pb, qa, qb])
            } else {
                None
            };
            let Some([l0, l1, l2, l3]) = leaves4 else {
                continue;
            };
            for (rem, a, b, c) in [
                (l0, l1, l2, l3),
                (l1, l0, l2, l3),
                (l2, l0, l1, l3),
                (l3, l0, l1, l2),
            ] {
                if dag.asap[rem] >= dl {
                    continue;
                }
                let want = dag.regs[a] ^ dag.regs[b] ^ dag.regs[c];
                if let Some(&(w, dw)) = dag.mask_best.get(&want) {
                    if w != rem && dw < dl && !dag.desc.is_desc(w, hr) && !dag.desc.is_desc(rem, hr)
                    {
                        let mut wd: Vec<Option<(usize, usize)>> = vec![None; total];
                        for (idx, &(u, v)) in op_pairs.iter().enumerate() {
                            wd[n + idx] = Some((u, v));
                        }
                        wd[hr] = Some((w, rem));
                        if let Some(cand) = compact_wire_defs_u64(&cur, &wd, &out_wires) {
                            if cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth {
                                cur = slack_pair_cancel_u64(&cand, max_depth);
                                improved = true;
                                break 'direct4;
                            }
                        }
                    }
                }
            }
            if dl < 2 {
                continue;
            }
            for (x1, x2, r1, r2) in [
                (l0, l1, l2, l3),
                (l0, l2, l1, l3),
                (l0, l3, l1, l2),
                (l1, l2, l0, l3),
                (l1, l3, l0, l2),
                (l2, l3, l0, l1),
            ] {
                let want = dag.regs[x1] ^ dag.regs[x2];
                if let Some(&(w, dw)) = dag.mask_best.get(&want) {
                    if w == n + g
                        || w == r1
                        || w == r2
                        || dag.desc.is_desc(w, hr)
                        || dag.desc.is_desc(r1, hr)
                        || dag.desc.is_desc(r2, hr)
                    {
                        continue;
                    }
                    let (a_in, b_in) = if dag.asap[r1] <= dag.asap[r2] {
                        (r1, r2)
                    } else {
                        (r2, r1)
                    };
                    let dt = 1 + dw.max(dag.asap[a_in]);
                    if 1 + dt.max(dag.asap[b_in]) > dl {
                        continue;
                    }
                    let mut wd: Vec<Option<(usize, usize)>> = Vec::with_capacity(total + 1);
                    wd.resize(n, None);
                    for &(u, v) in &op_pairs {
                        wd.push(Some((u, v)));
                    }
                    let tmp = total;
                    wd.push(Some((w, a_in)));
                    wd[hr] = Some((tmp, b_in));
                    if let Some(cand) = compact_wire_defs_u64(&cur, &wd, &out_wires) {
                        if cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth {
                            cur = slack_pair_cancel_u64(&cand, max_depth);
                            improved = true;
                            break 'direct4;
                        }
                    }
                }
            }
        }
        if improved {
            continue;
        }

        // 2. Full-circuit ALGEBRAIC shared-mask `4->3` rewrite respecting exact ALAP deadlines!
        type ChainEntry = (usize, usize, usize, usize, usize);
        let mut mask_map: FxHashMap<u64, Vec<ChainEntry>> = FxHashMap::default();
        for &(p, h, [a, b, s]) in &chains {
            let dl_h = dag.alap[n + h];
            for (u, v, rem) in [(a, b, s), (a, s, b), (b, s, a)] {
                if dag.asap[rem] >= dl_h || 1 + dag.asap[u].max(dag.asap[v]) >= dl_h {
                    continue;
                }
                let z = dag.regs[u] ^ dag.regs[v];
                if z != 0 {
                    mask_map.entry(z).or_default().push((p, h, u, v, rem));
                }
            }
        }
        let mut keys: Vec<u64> = mask_map
            .iter()
            .filter(|&(_, v)| v.len() >= 2)
            .map(|(&k, _)| k)
            .collect();
        keys.sort_unstable();

        'shared: for z in keys {
            let list = &mask_map[&z];
            for i in 0..list.len() {
                let (p1, h1, u1, v1, rem1) = list[i];
                let (hr1, dl1) = (n + h1, dag.alap[n + h1]);
                if dag.desc.is_desc(u1, hr1) || dag.desc.is_desc(v1, hr1) {
                    continue;
                }
                for &(p2, h2, u2, v2, rem2) in &list[(i + 1)..] {
                    if h1 == h2 || p1 == p2 {
                        continue;
                    }
                    let (hr2, dl2) = (n + h2, dag.alap[n + h2]);
                    let dl_z = dl1.min(dl2).saturating_sub(1);
                    let ok1 = dag.asap[u1].max(dag.asap[v1]) < dl_z
                        && !dag.desc.is_desc(u1, hr2)
                        && !dag.desc.is_desc(v1, hr2)
                        && !dag.desc.is_desc(u1, n + p1)
                        && !dag.desc.is_desc(v1, n + p1)
                        && !dag.desc.is_desc(u1, n + p2)
                        && !dag.desc.is_desc(v1, n + p2);
                    let ok2 = dag.asap[u2].max(dag.asap[v2]) < dl_z
                        && !dag.desc.is_desc(u2, hr1)
                        && !dag.desc.is_desc(v2, hr1)
                        && !dag.desc.is_desc(u2, hr2)
                        && !dag.desc.is_desc(v2, hr2)
                        && !dag.desc.is_desc(u2, n + p1)
                        && !dag.desc.is_desc(v2, n + p1)
                        && !dag.desc.is_desc(u2, n + p2)
                        && !dag.desc.is_desc(v2, n + p2);
                    let (u, v) = if ok1 {
                        (u1, v1)
                    } else if ok2 {
                        (u2, v2)
                    } else {
                        continue;
                    };
                    let mut wd: Vec<Option<(usize, usize)>> = Vec::with_capacity(total + 1);
                    wd.resize(n, None);
                    for &(a, b) in &op_pairs {
                        wd.push(Some((a, b)));
                    }
                    let z_id = total;
                    wd.push(Some((u, v)));
                    wd[hr1] = Some((z_id, rem1));
                    wd[hr2] = Some((z_id, rem2));
                    if let Some(cand) = compact_wire_defs_u64(&cur, &wd, &out_wires) {
                        if cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth {
                            cur = slack_pair_cancel_u64(&cand, max_depth);
                            improved = true;
                            break 'shared;
                        }
                    }
                }
            }
        }
        if !improved {
            break;
        }
    }
    cur
}
