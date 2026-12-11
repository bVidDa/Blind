//! Internal exact Kraft-inequality depth-bounded Boyar-Peralta and LNS / MITM cone reducers.

use rustc_hash::{FxHashMap, FxHashSet};

use super::gf2_opt::{compact_gf2_circuit, local_rewrite_gf2_circuit};
use super::gf2_xor::{finalize_gf2_circuit, BpState, SplitMix64};
use super::gf2_xzl::extract_unique_targets;
use super::{Gf2Circuit, Gf2XorOp};

/// Exact Kraft-inequality depth-bounded Boyar-Peralta state (`sum 2^{d_i} <= 2^D`).
struct DepthBpState {
    max_depth: usize,
    cap: u64,
    basis: Vec<u64>,
    depth: Vec<usize>,
    cost: Vec<u64>,
    basis_min_cost: FxHashMap<u64, u64>,
    non_units: Vec<(u8, u64, u64)>,
    suffix_or: Vec<u64>,
    max_pc: Vec<[u8; 8]>,
    in_p12_min_cost: FxHashMap<u64, u64>,
    ops: Vec<Gf2XorOp>,
}

impl DepthBpState {
    fn new(cols: usize, max_depth: usize) -> Self {
        let cap = 1u64 << max_depth.min(62);
        let mut basis = Vec::with_capacity(cols + 128);
        let mut depth = Vec::with_capacity(cols + 128);
        let mut cost = Vec::with_capacity(cols + 128);
        let mut basis_min_cost = FxHashMap::default();
        let mut in_p12_min_cost = FxHashMap::default();
        in_p12_min_cost.insert(0, 0);

        for j in 0..cols {
            let u = 1u64 << j;
            basis.push(u);
            depth.push(0);
            cost.push(1);
            basis_min_cost.insert(u, 1);
            in_p12_min_cost.insert(u, 1);
        }
        for a in 0..cols {
            for b in (a + 1)..cols {
                in_p12_min_cost
                    .entry(basis[a] ^ basis[b])
                    .and_modify(|c| *c = (*c).min(2))
                    .or_insert(2);
            }
        }
        Self {
            max_depth,
            cap,
            basis,
            depth,
            cost,
            basis_min_cost,
            non_units: Vec::with_capacity(128),
            suffix_or: vec![0u64],
            max_pc: vec![[0, 1, 2, 3, 4, 5, 6, 7]],
            in_p12_min_cost,
            ops: Vec::with_capacity(128),
        }
    }

    fn rebuild_tables(&mut self) {
        let n = self.non_units.len();
        self.suffix_or.resize(n + 1, 0);
        self.suffix_or[n] = 0;
        for i in (0..n).rev() {
            self.suffix_or[i] = self.suffix_or[i + 1] | self.non_units[i].1;
        }
        self.max_pc.resize(n + 1, [0; 8]);
        for i in 0..=n {
            let mut row = [0u8; 8];
            let mut acc = 0u8;
            for k in 1..8 {
                let w = if i + k - 1 < n {
                    self.non_units[i + k - 1].0
                } else {
                    1
                };
                acc = acc.saturating_add(w);
                row[k] = acc;
            }
            self.max_pc[i] = row;
        }
    }

    fn add_gate(&mut self, a: usize, b: usize) {
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        let mask = self.basis[lhs] ^ self.basis[rhs];
        let d = 1 + self.depth[lhs].max(self.depth[rhs]);
        let c = 1u64 << d.min(62);
        let dst = self.basis.len();
        self.ops.push(Gf2XorOp {
            dst,
            lhs,
            rhs,
            mask,
        });

        let prev_best = self.basis_min_cost.get(&mask).copied().unwrap_or(u64::MAX);
        if c < prev_best {
            self.basis_min_cost.insert(mask, c);
        }
        self.in_p12_min_cost
            .entry(mask)
            .and_modify(|e| *e = (*e).min(c))
            .or_insert(c);

        if d < self.max_depth && mask.count_ones() > 1 && c < prev_best {
            let w = mask.count_ones() as u8;
            let ins = self.non_units.partition_point(|&(ew, _, _)| ew > w);
            self.non_units.insert(ins, (w, mask, c));
            self.rebuild_tables();
        }
        if d < self.max_depth {
            for i in 0..dst {
                let sum_c = self.cost[i].saturating_add(c);
                if sum_c <= self.cap {
                    let v = self.basis[i] ^ mask;
                    self.in_p12_min_cost
                        .entry(v)
                        .and_modify(|e| *e = (*e).min(sum_c))
                        .or_insert(sum_c);
                }
            }
        }
        self.basis.push(mask);
        self.depth.push(d);
        self.cost.push(c);
    }

    fn reachable_depth(&self, x: u64, k: usize, rem_cap: u64) -> bool {
        if x == 0 {
            return true;
        }
        let pc = x.count_ones() as usize;
        if pc <= k && (pc as u64) <= rem_cap {
            return true;
        }
        match k {
            0 => false,
            1 => self.basis_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            2 => self.in_p12_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            _ => self.reachable_depth_rec(0, x, k, rem_cap),
        }
    }

    fn reachable_depth_rec(
        &self,
        start: usize,
        mut x: u64,
        mut k: usize,
        mut rem_cap: u64,
    ) -> bool {
        let or_mask = self.suffix_or[start];
        let uncovered = (x & !or_mask).count_ones() as usize;
        if uncovered > k || (uncovered as u64) > rem_cap {
            return false;
        }
        x &= or_mask;
        k -= uncovered;
        rem_cap -= uncovered as u64;
        let pc = x.count_ones() as usize;
        if x == 0 || (pc <= k && (pc as u64) <= rem_cap) {
            return true;
        }
        match k {
            0 => return false,
            1 => return self.basis_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            2 => return self.in_p12_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            _ => {}
        }
        let n = self.non_units.len();
        if start >= n || (pc as u8) > self.max_pc[start][k.min(7)] {
            return false;
        }
        for i in start..n {
            let (w, u, cu) = self.non_units[i];
            if (pc as u8) > w.saturating_add(self.max_pc[i + 1][(k - 1).min(7)]) {
                break;
            }
            if cu <= rem_cap && self.reachable_depth_rec(i + 1, x ^ u, k - 1, rem_cap - cu) {
                return true;
            }
        }
        false
    }

    fn compute_dist(&self, target: u64, cur_ub: usize) -> usize {
        for d in 0..=cur_ub {
            if self.reachable_depth(target, d + 1, self.cap) {
                return d;
            }
        }
        cur_ub
    }
}

/// Exact depth-bounded Boyar-Peralta / RNBP synthesizer (`circuit.max_depth() <= max_depth`).
pub fn run_bp_depth_bounded(
    cols: usize,
    targets: &[u64],
    max_depth: usize,
    mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Vec<Gf2XorOp>> {
    let cap = 1u64 << max_depth.min(62);
    if targets.iter().any(|&t| (t.count_ones() as u64) > cap) {
        return None;
    }
    let mut state = DepthBpState::new(cols, max_depth);
    let mut dist: Vec<usize> = targets
        .iter()
        .map(|&t| (t.count_ones() as usize).saturating_sub(1))
        .collect();
    let mut active: Vec<usize> = (0..targets.len()).filter(|&i| dist[i] > 0).collect();
    let mut rng = SplitMix64::new(seed);

    while !active.is_empty() {
        if state.ops.len() + active.len() >= best_known {
            return None;
        }
        let mut completed: Option<(usize, usize, usize)> = None;
        let mut d1_ties = 0u64;
        for (pos, &t_idx) in active.iter().enumerate() {
            if dist[t_idx] == 1 {
                let t = targets[t_idx];
                'fp: for a in 0..state.basis.len() {
                    if state.depth[a] >= max_depth {
                        continue;
                    }
                    let want = state.basis[a] ^ t;
                    for b in (a + 1)..state.basis.len() {
                        if state.depth[b] < max_depth && state.basis[b] == want {
                            d1_ties += 1;
                            if completed.is_none()
                                || (mode != 0 && rng.next_u64().is_multiple_of(d1_ties))
                            {
                                completed = Some((pos, a, b));
                            }
                            break 'fp;
                        }
                    }
                }
            }
        }
        if let Some((pos, a, b)) = completed {
            let t_idx = active.swap_remove(pos);
            state.add_gate(a, b);
            dist[t_idx] = 0;
            for &j in &active {
                dist[j] = state.compute_dist(targets[j], dist[j]);
            }
            continue;
        }
        if state.ops.len() + active.len() + 1 >= best_known {
            return None;
        }

        let mut cand_map: FxHashMap<u64, (usize, usize, usize)> = FxHashMap::default();
        let blen = state.basis.len();
        for a in 0..blen {
            let da = state.depth[a];
            if da + 1 >= max_depth {
                continue;
            }
            let ba = state.basis[a];
            for b in (a + 1)..blen {
                let dv = 1 + da.max(state.depth[b]);
                if dv >= max_depth {
                    continue;
                }
                let v = ba ^ state.basis[b];
                let cv = 1u64 << dv.min(62);
                if v == 0 || state.basis_min_cost.get(&v).is_some_and(|&old| old <= cv) {
                    continue;
                }
                cand_map
                    .entry(v)
                    .and_modify(|e| {
                        if dv < e.2 {
                            *e = (a, b, dv);
                        }
                    })
                    .or_insert((a, b, dv));
            }
        }

        active.sort_unstable_by_key(|&idx| (dist[idx], idx));
        let n_act = active.len();
        let (mut best_delta, mut best_loss, mut best_depth) =
            (0u32, if mode == 6 { 0u64 } else { u64::MAX }, usize::MAX);
        let mut best_ab: Option<(usize, usize)> = None;
        let mut ties = 0u64;

        for (&v, &(a, b, dv)) in &cand_map {
            let rem_cap = state.cap - (1u64 << dv.min(62));
            let (mut delta, mut loss, mut pruned) = (0u32, 0u64, false);
            for (pos, &idx) in active.iter().enumerate() {
                if delta + ((n_act - pos) as u32) < best_delta {
                    pruned = true;
                    break;
                }
                let d = dist[idx];
                if state.reachable_depth(targets[idx] ^ v, d - 1, rem_cap) {
                    delta += 1;
                    loss += (2 * d - 1) as u64;
                }
            }
            if pruned || delta == 0 {
                continue;
            }
            let better = match mode {
                7 => delta > best_delta || (delta == best_delta && dv < best_depth),
                6 => {
                    delta > best_delta
                        || (delta == best_delta
                            && (loss > best_loss || (loss == best_loss && dv < best_depth)))
                }
                _ => {
                    delta > best_delta
                        || (delta == best_delta
                            && (loss < best_loss || (loss == best_loss && dv < best_depth)))
                }
            };
            let tied = delta == best_delta && dv == best_depth && (mode == 7 || loss == best_loss);
            if better {
                best_delta = delta;
                best_loss = loss;
                best_depth = dv;
                best_ab = Some((a, b));
                ties = 1;
            } else if tied {
                ties += 1;
                if mode != 0 && rng.next_u64().is_multiple_of(ties) {
                    best_ab = Some((a, b));
                }
            }
        }
        let (a, b) = best_ab?;
        state.add_gate(a, b);
        for &j in &active {
            dist[j] = state.compute_dist(targets[j], dist[j]);
        }
    }
    Some(state.ops)
}

/// Paar subexpression-prefix + exact Boyar-Peralta hybrid for dense (`max_wt > 9`) matrices.
///
/// Extracts common 2-input XOR pairs (`t = b_u ^ b_v`) across all rows with zero fill-in until
/// every target row uses `<= target_terms` basis registers, then finishes with exact BP (`A1`/`A2`).
pub(crate) fn run_paar_bp_trial(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    target_terms: u32,
    bp_mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Gf2Circuit> {
    if cols == 0 || cols > 64 || rows > 64 {
        return None;
    }
    let targets = extract_unique_targets(row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return None;
    }
    let mut rng = SplitMix64::new(seed);
    let mut basis: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
    let mut in_basis: FxHashSet<u64> = basis.iter().copied().collect();
    let mut rep: Vec<u128> = targets.iter().map(|&m| m as u128).collect();
    let mut prefix_ops: Vec<Gf2XorOp> = Vec::with_capacity(64);
    let mut best_pairs: Vec<(usize, usize)> = Vec::with_capacity(16);

    while basis.len() < 128 && prefix_ops.len() < best_known {
        let max_terms = rep.iter().map(|r| r.count_ones()).max().unwrap_or(0);
        if max_terms <= target_terms {
            break;
        }
        let n_b = basis.len();
        let mut col_rows: Vec<u64> = vec![0u64; n_b];
        for (r_idx, &rm) in rep.iter().enumerate() {
            let mut m = rm;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                col_rows[b] |= 1u64 << r_idx;
            }
        }
        let mut max_cnt = 1u32;
        best_pairs.clear();
        for u in 0..n_b {
            let cu = col_rows[u];
            if cu.count_ones() < max_cnt {
                continue;
            }
            for v in (u + 1)..n_b {
                let ov = (cu & col_rows[v]).count_ones();
                if ov < max_cnt {
                    continue;
                }
                let cand_mask = basis[u] ^ basis[v];
                if cand_mask == 0 || in_basis.contains(&cand_mask) {
                    continue;
                }
                if ov > max_cnt {
                    max_cnt = ov;
                    best_pairs.clear();
                    best_pairs.push((u, v));
                } else if best_pairs.len() < 16 {
                    best_pairs.push((u, v));
                }
            }
        }
        if best_pairs.is_empty() {
            break;
        }
        let (u, v) = best_pairs[(rng.next_u64() as usize) % best_pairs.len()];
        let dst = basis.len();
        let mask = basis[u] ^ basis[v];
        prefix_ops.push(Gf2XorOp {
            dst,
            lhs: u,
            rhs: v,
            mask,
        });
        basis.push(mask);
        in_basis.insert(mask);
        let pair_bits = (1u128 << u) | (1u128 << v);
        let dst_bit = 1u128 << dst;
        for rm in &mut rep {
            if (*rm & pair_bits) == pair_bits {
                *rm = (*rm & !pair_bits) | dst_bit;
            }
        }
    }

    let ops = run_bp_from_prefix(
        cols,
        &targets,
        &prefix_ops,
        bp_mode,
        rng.next_u64(),
        best_known,
        4,
    )?;
    Some(local_rewrite_gf2_circuit(
        &finalize_gf2_circuit(rows, cols, row_masks, ops, false),
        None,
    ))
}

pub(crate) fn run_bp_from_prefix(
    cols: usize,
    targets: &[u64],
    prefix_ops: &[Gf2XorOp],
    mode: u8,
    seed: u64,
    best_known: usize,
    max_probe: usize,
) -> Option<Vec<Gf2XorOp>> {
    if targets.len() > 64 || prefix_ops.len() >= best_known {
        return None;
    }
    let mut state = BpState::new(cols);
    for op in prefix_ops {
        state.add_gate(op.lhs, op.rhs);
    }
    let mut dist = vec![0usize; targets.len()];
    let mut active_mask = 0u64;
    for (i, &t) in targets.iter().enumerate() {
        if state.reachable(t, 1) {
            continue;
        }
        let max_d = (t.count_ones() as usize).saturating_sub(1);
        let probe_cap = max_d.min(max_probe);
        let mut found = None;
        for k in 1..=probe_cap {
            if state.reachable(t, k + 1) {
                found = Some(k);
                break;
            }
        }
        let d = found?;
        dist[i] = d;
        active_mask |= 1u64 << i;
    }
    if active_mask == 0 {
        return Some(state.ops);
    }
    if state.ops.len() + (active_mask.count_ones() as usize) >= best_known {
        return None;
    }
    for c_idx in 0..state.p2_vec.len() {
        let v = state.p2_vec[c_idx].0;
        let mut rmask = 0u64;
        let mut scan = active_mask;
        while scan != 0 {
            let i = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            if state.reduces_dist(targets[i], dist[i], v) {
                rmask |= 1u64 << i;
            }
        }
        state.p2_vec[c_idx].3 = rmask;
    }
    state.finish_incremental_64(targets, dist, active_mask, mode, seed, best_known)
}

/// Cone-Deletion Large Neighborhood Search (LNS) over 1-gate and 2-gate forward cones.
pub(crate) fn cone_ripup_lns(circuit: &Gf2Circuit, seed: u64, max_probes: usize) -> Gf2Circuit {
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
    let mut probes = 0usize;

    'outer: while probes < max_probes {
        let n = best.cols;
        let k = best.ops.len();
        let total = n + k;
        let mut candidates: Vec<(usize, u64, usize)> = Vec::with_capacity(k);
        for g_idx in 0..k {
            let mut rem = vec![false; total];
            rem[n + g_idx] = true;
            let mut cnt = 1usize;
            for op in &best.ops[(g_idx + 1)..] {
                if rem[op.lhs] || rem[op.rhs] {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if cnt >= 2 && cnt <= (k * 2) / 3 {
                let bucket = if cnt <= 18 {
                    0usize
                } else if cnt <= 36 {
                    1
                } else {
                    2
                };
                candidates.push((bucket, rng.next_u64(), g_idx));
            }
        }
        candidates.sort_unstable();

        for (_, _, g_idx) in candidates {
            if probes >= max_probes {
                break 'outer;
            }
            probes += 1;
            let mut rem = vec![false; total];
            rem[n + g_idx] = true;
            for op in &best.ops[(g_idx + 1)..] {
                if rem[op.lhs] || rem[op.rhs] {
                    rem[op.dst] = true;
                }
            }
            let removed_cnt = rem[n..].iter().filter(|&&b| b).count();
            if removed_cnt < 2 || removed_cnt > (k * 2) / 3 {
                continue;
            }
            let mut remap: Vec<usize> = (0..total).collect();
            let mut kept_ops = Vec::with_capacity(k - removed_cnt);
            let mut next_reg = n;
            for op in &best.ops {
                if rem[op.dst] {
                    continue;
                }
                let (a, b) = (remap[op.lhs], remap[op.rhs]);
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                kept_ops.push(Gf2XorOp {
                    dst: next_reg,
                    lhs,
                    rhs,
                    mask: op.mask,
                });
                remap[op.dst] = next_reg;
                next_reg += 1;
            }
            let mode = [1u8, 2, 3, 5][probes % 4];
            let max_probe = if removed_cnt <= 24 { 5 } else { 4 };
            if let Some(ops) = run_bp_from_prefix(
                n,
                &targets,
                &kept_ops,
                mode,
                rng.next_u64(),
                best.xor_count,
                max_probe,
            ) {
                if ops.len() < best.xor_count {
                    let cand = local_rewrite_gf2_circuit(
                        &finalize_gf2_circuit(best.rows, n, &row_masks, ops, false),
                        None,
                    );
                    if cand.xor_count < best.xor_count {
                        best = cand;
                        continue 'outer;
                    }
                }
            }
        }
        break;
    }
    best
}

pub(crate) fn prefix_ripup_lns(circuit: &Gf2Circuit, seed: u64, rounds: usize) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 4 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() || targets.len() > 64 {
        return circuit.clone();
    }
    let mut best = circuit.clone();
    let mut rng = SplitMix64::new(seed);
    let fracs = [30usize, 45, 60, 72];
    for r in 0..rounds {
        let cut = (best.ops.len() * fracs[r % fracs.len()]) / 100;
        if cut == 0 || cut >= best.ops.len() {
            continue;
        }
        let mode = [1u8, 2, 3, 5][r % 4];
        if let Some(ops) = run_bp_from_prefix(
            best.cols,
            &targets,
            &best.ops[..cut],
            mode,
            rng.next_u64(),
            best.xor_count,
            4,
        ) {
            if ops.len() < best.xor_count {
                let cand = compact_gf2_circuit(&finalize_gf2_circuit(
                    best.rows, best.cols, &row_masks, ops, false,
                ));
                if cand.xor_count < best.xor_count {
                    best = cand;
                }
            }
        }
    }
    best
}

/// Exact Meet-In-The-Middle Cone Reduction (`(|R|+1)-for-|R|` and `(|R|+2)-for-(|R|+1)`).
pub(crate) fn mitm_cone_reduce(circuit: &Gf2Circuit, seed: u64) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 4 || circuit.rows > 64 {
        return circuit.clone();
    }
    let row_masks: Vec<u64> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() {
        return circuit.clone();
    }
    let mut best = compact_gf2_circuit(circuit);
    let mut rng = SplitMix64::new(seed);

    let absorb = |b_vec: &mut Vec<u64>,
                  b_map: &mut FxHashMap<u64, usize>,
                  r_vec: &mut Vec<u64>,
                  ops_v: &mut Vec<Gf2XorOp>| {
        loop {
            let mut prog = false;
            let mut i = 0;
            while i < r_vec.len() {
                let t = r_vec[i];
                if b_map.contains_key(&t) {
                    r_vec.swap_remove(i);
                    prog = true;
                    continue;
                }
                let mut pair = None;
                for (u, &bu) in b_vec.iter().enumerate() {
                    if let Some(&v) = b_map.get(&(t ^ bu)) {
                        if u < v {
                            pair = Some((u, v));
                            break;
                        }
                    }
                }
                if let Some((u, v)) = pair {
                    let dst = b_vec.len();
                    ops_v.push(Gf2XorOp {
                        dst,
                        lhs: u,
                        rhs: v,
                        mask: t,
                    });
                    b_vec.push(t);
                    b_map.insert(t, dst);
                    r_vec.swap_remove(i);
                    prog = true;
                } else {
                    i += 1;
                }
            }
            if !prog {
                break;
            }
        }
    };

    'restart: loop {
        let (n, k) = (best.cols, best.ops.len());
        let total = n + k;
        let mut cones: Vec<Vec<bool>> = Vec::with_capacity(k + 32);
        for g_idx in 0..k {
            let mut rem = vec![false; total];
            rem[n + g_idx] = true;
            let mut cnt = 1usize;
            for op in &best.ops[(g_idx + 1)..] {
                if rem[op.lhs] || rem[op.rhs] {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if (2..=24).contains(&cnt) {
                cones.push(rem);
            }
        }
        for _ in 0..32 {
            if k < 4 {
                break;
            }
            let (g1, g2) = ((rng.next_u64() as usize) % k, (rng.next_u64() as usize) % k);
            if g1 == g2 {
                continue;
            }
            let mut rem = vec![false; total];
            rem[n + g1] = true;
            rem[n + g2] = true;
            let mut cnt = 2usize;
            for op in &best.ops {
                if !rem[op.dst] && (rem[op.lhs] || rem[op.rhs]) {
                    rem[op.dst] = true;
                    cnt += 1;
                }
            }
            if (3..=20).contains(&cnt) {
                cones.push(rem);
            }
        }

        for rem in cones {
            let removed_cnt = rem[n..].iter().filter(|&&b| b).count();
            let mut remap: Vec<usize> = (0..total).collect();
            let mut basis: Vec<u64> = (0..n).map(|j| 1u64 << j).collect();
            let mut in_basis: FxHashMap<u64, usize> =
                basis.iter().enumerate().map(|(j, &m)| (m, j)).collect();
            let mut kept_ops = Vec::with_capacity(k - removed_cnt + 8);
            for op in &best.ops {
                if rem[op.dst] {
                    continue;
                }
                let (a, b) = (remap[op.lhs], remap[op.rhs]);
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = basis.len();
                kept_ops.push(Gf2XorOp {
                    dst,
                    lhs,
                    rhs,
                    mask: op.mask,
                });
                basis.push(op.mask);
                in_basis.entry(op.mask).or_insert(dst);
                remap[op.dst] = dst;
            }
            let mut rem_targets: Vec<u64> = targets
                .iter()
                .copied()
                .filter(|t| !in_basis.contains_key(t))
                .collect();
            let budget = removed_cnt - 1;
            let before_abs = kept_ops.len();
            absorb(&mut basis, &mut in_basis, &mut rem_targets, &mut kept_ops);
            let used = kept_ops.len() - before_abs;
            if used > budget {
                continue;
            }
            if rem_targets.is_empty() {
                let cand = local_rewrite_gf2_circuit(
                    &finalize_gf2_circuit(best.rows, n, &row_masks, kept_ops, false),
                    None,
                );
                if cand.xor_count < best.xor_count {
                    best = cand;
                    continue 'restart;
                }
                continue;
            }
            let rem_budget = budget - used;
            if rem_budget <= rem_targets.len() || rem_budget > rem_targets.len() + 1 {
                continue;
            }
            let mut needed: FxHashSet<u64> = FxHashSet::default();
            for &t in &rem_targets {
                for &s in &basis {
                    let v = t ^ s;
                    if v != 0 && !in_basis.contains_key(&v) {
                        needed.insert(v);
                    }
                }
            }
            for v in needed {
                let mut pair = None;
                for (u, &bu) in basis.iter().enumerate() {
                    if let Some(&w) = in_basis.get(&(v ^ bu)) {
                        if u < w {
                            pair = Some((u, w));
                            break;
                        }
                    }
                }
                if let Some((u, w)) = pair {
                    let mut nb = basis.clone();
                    let mut nm = in_basis.clone();
                    let mut nr = rem_targets.clone();
                    let mut no = kept_ops.clone();
                    let dst = nb.len();
                    no.push(Gf2XorOp {
                        dst,
                        lhs: u,
                        rhs: w,
                        mask: v,
                    });
                    nb.push(v);
                    nm.insert(v, dst);
                    absorb(&mut nb, &mut nm, &mut nr, &mut no);
                    if nr.is_empty() && no.len() < best.xor_count {
                        let cand = local_rewrite_gf2_circuit(
                            &finalize_gf2_circuit(best.rows, n, &row_masks, no, false),
                            None,
                        );
                        if cand.xor_count < best.xor_count {
                            best = cand;
                            continue 'restart;
                        }
                    }
                }
            }
        }
        break;
    }
    best
}
