//! Fixed Kraft-inequality prefix Depth-BP (row weights `<= 32`), Depth-Paar+BP,
//! Depth-Safe Rip-Up LNS, and Unconstrained Plateau-Escaping LNS (`cols <= 64`).

use rustc_hash::FxHashMap;

use super::super::gf2_xor::SplitMix64;
use super::super::Gf2XorOp;

struct DepthBpPrefix {
    max_depth: usize,
    cap: u64,
    basis: Vec<u64>,
    depth: Vec<usize>,
    cost: Vec<u64>,
    basis_min_cost: FxHashMap<u64, u64>,
    non_units: Vec<(u8, u64, u64)>,
    suffix_or: Vec<u64>,
    max_pc: Vec<[u8; 32]>,
    in_p12: FxHashMap<u64, u64>,
    ops: Vec<Gf2XorOp>,
}

impl DepthBpPrefix {
    fn new(cols: usize, max_depth: usize) -> Self {
        let zero_d = vec![0usize; cols];
        Self::new_with_depths(cols, &zero_d, max_depth)
    }

    fn new_with_depths(cols: usize, init_depths: &[usize], max_depth: usize) -> Self {
        let cap = 1u64 << max_depth.min(62);
        let mut basis = Vec::with_capacity(cols + 160);
        let mut depth = Vec::with_capacity(cols + 160);
        let mut cost = Vec::with_capacity(cols + 160);
        let mut basis_min_cost = FxHashMap::default();
        let mut in_p12 = FxHashMap::default();
        in_p12.insert(0, 0);
        for (j, &dj) in init_depths.iter().enumerate().take(cols) {
            let u = 1u64 << j;
            let cj = 1u64 << dj.min(62);
            basis.push(u);
            depth.push(dj);
            cost.push(cj);
            basis_min_cost.insert(u, cj);
            in_p12.insert(u, cj);
        }
        for a in 0..cols {
            for b in (a + 1)..cols {
                let sc = cost[a].saturating_add(cost[b]);
                if sc <= cap {
                    in_p12
                        .entry(basis[a] ^ basis[b])
                        .and_modify(|c| *c = (*c).min(sc))
                        .or_insert(sc);
                }
            }
        }
        let mut init_row = [0u8; 32];
        for (k, slot) in init_row.iter_mut().enumerate().skip(1) {
            *slot = k as u8;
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
            max_pc: vec![init_row],
            in_p12,
            ops: Vec::with_capacity(160),
        }
    }

    fn rebuild_tables(&mut self) {
        let n = self.non_units.len();
        self.suffix_or.resize(n + 1, 0);
        self.suffix_or[n] = 0;
        for i in (0..n).rev() {
            self.suffix_or[i] = self.suffix_or[i + 1] | self.non_units[i].1;
        }
        self.max_pc.resize(n + 1, [0; 32]);
        for i in 0..=n {
            let mut row = [0u8; 32];
            let mut acc = 0u8;
            for (k, slot) in row.iter_mut().enumerate().skip(1) {
                let w = if i + k - 1 < n {
                    self.non_units[i + k - 1].0
                } else {
                    1
                };
                acc = acc.saturating_add(w);
                *slot = acc;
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
        let prev = self.basis_min_cost.get(&mask).copied().unwrap_or(u64::MAX);
        if c < prev {
            self.basis_min_cost.insert(mask, c);
        }
        self.in_p12
            .entry(mask)
            .and_modify(|e| *e = (*e).min(c))
            .or_insert(c);
        if d < self.max_depth && mask.count_ones() > 1 && c < prev {
            let w = mask.count_ones() as u8;
            let ins = self.non_units.partition_point(|&(ew, _, _)| ew > w);
            self.non_units.insert(ins, (w, mask, c));
            self.rebuild_tables();
        }
        if d < self.max_depth {
            for i in 0..dst {
                let sum_c = self.cost[i].saturating_add(c);
                if sum_c <= self.cap {
                    self.in_p12
                        .entry(self.basis[i] ^ mask)
                        .and_modify(|e| *e = (*e).min(sum_c))
                        .or_insert(sum_c);
                }
            }
        }
        self.basis.push(mask);
        self.depth.push(d);
        self.cost.push(c);
    }

    fn unit_cost_sum(&self, mut x: u64) -> u64 {
        let mut s = 0u64;
        while x != 0 {
            let c = x.trailing_zeros() as usize;
            x &= x - 1;
            s = s.saturating_add(self.cost[c]);
        }
        s
    }

    fn reachable(&self, x: u64, k: usize, rem_cap: u64) -> bool {
        if x == 0 {
            return true;
        }
        let pc = x.count_ones() as usize;
        if pc <= k && self.unit_cost_sum(x) <= rem_cap {
            return true;
        }
        match k {
            0 => false,
            1 => self.basis_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            2 => self.in_p12.get(&x).is_some_and(|&c| c <= rem_cap),
            _ => {
                let mut budget = 64usize;
                self.reachable_rec(0, x, k, rem_cap, &mut budget)
            }
        }
    }

    fn reachable_rec(
        &self,
        start: usize,
        mut x: u64,
        mut k: usize,
        mut rem_cap: u64,
        budget: &mut usize,
    ) -> bool {
        let or_mask = self.suffix_or[start];
        let uncov_mask = x & !or_mask;
        let uncov = uncov_mask.count_ones() as usize;
        let uncov_cost = self.unit_cost_sum(uncov_mask);
        if uncov > k || uncov_cost > rem_cap {
            return false;
        }
        x &= or_mask;
        k -= uncov;
        rem_cap -= uncov_cost;
        let pc = x.count_ones() as usize;
        if x == 0 || (pc <= k && self.unit_cost_sum(x) <= rem_cap) {
            return true;
        }
        match k {
            0 => return false,
            1 => return self.basis_min_cost.get(&x).is_some_and(|&c| c <= rem_cap),
            2 => return self.in_p12.get(&x).is_some_and(|&c| c <= rem_cap),
            _ => {}
        }
        let n = self.non_units.len();
        if start >= n || (pc as u8) > self.max_pc[start][k.min(31)] {
            return false;
        }
        if k == 3 {
            let max_p12_pc = self.max_pc[0][2];
            for &(w, u, cu) in &self.non_units[start..] {
                if (pc as u8) > w.saturating_add(max_p12_pc) {
                    break;
                }
                if cu > rem_cap {
                    continue;
                }
                let y = x ^ u;
                let rem_c = rem_cap - cu;
                let ypc = y.count_ones() as usize;
                if (ypc <= 2 && self.unit_cost_sum(y) <= rem_c)
                    || ((ypc as u8) <= max_p12_pc
                        && self.in_p12.get(&y).is_some_and(|&c2| c2 <= rem_c))
                {
                    return true;
                }
            }
            return false;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        for i in start..n {
            let (w, u, cu) = self.non_units[i];
            if (pc as u8) > w.saturating_add(self.max_pc[i + 1][(k - 1).min(31)]) {
                break;
            }
            if cu <= rem_cap && self.reachable_rec(i + 1, x ^ u, k - 1, rem_cap - cu, budget) {
                return true;
            }
        }
        false
    }
}

/// Selects target-filter bitmask for depth-bounded Tan-Peyrin A1 / Target-Locked A2 modes.
fn select_depth_filter(
    mode: u8,
    active: &[usize],
    dist: &[usize],
    locked: &mut Option<usize>,
    rng: &mut SplitMix64,
) -> Option<Vec<usize>> {
    if !matches!(mode, 2..=5) {
        return None;
    }
    if let Some(lt) = *locked {
        if !active.contains(&lt) {
            *locked = None;
        }
    }
    let find_max = matches!(mode, 4 | 5);
    let single = matches!(mode, 3 | 5);
    if single {
        let lt = locked.unwrap_or_else(|| {
            let ext = if find_max {
                active.iter().map(|&i| dist[i]).max().unwrap_or(0)
            } else {
                active.iter().map(|&i| dist[i]).min().unwrap_or(0)
            };
            let mut pick = active[0];
            let mut cnt = 0u64;
            for &i in active {
                if dist[i] == ext {
                    cnt += 1;
                    if rng.next_u64().is_multiple_of(cnt) {
                        pick = i;
                    }
                }
            }
            *locked = Some(pick);
            pick
        });
        Some(vec![lt])
    } else {
        let ext = if find_max {
            active.iter().map(|&i| dist[i]).max().unwrap_or(0)
        } else {
            active.iter().map(|&i| dist[i]).min().unwrap_or(0)
        };
        Some(active.iter().copied().filter(|&i| dist[i] == ext).collect())
    }
}

/// Runs exact Kraft-bounded depth-BP starting from `prefix_ops` (all prefix gates have `d <= max_depth`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_depth_bp_from_prefix(
    cols: usize,
    targets: &[u64],
    prefix_ops: &[Gf2XorOp],
    max_depth: usize,
    mode: u8,
    seed: u64,
    best_known: usize,
    max_probe: usize,
) -> Option<Vec<Gf2XorOp>> {
    run_depth_bp_capped(
        cols, targets, None, None, prefix_ops, max_depth, mode, seed, best_known, max_probe,
    )
}

/// Exact Kraft-bounded depth-BP with optional per-input depths `init_depths` and per-target
/// Kraft capacities `target_caps` (supporting two-sided depth-bounded peeling!) and A1/A2 modes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_depth_bp_capped(
    cols: usize,
    targets: &[u64],
    init_depths: Option<&[usize]>,
    target_caps: Option<&[u64]>,
    prefix_ops: &[Gf2XorOp],
    max_depth: usize,
    mode: u8,
    seed: u64,
    best_known: usize,
    max_probe: usize,
) -> Option<Vec<Gf2XorOp>> {
    let default_cap = 1u64 << max_depth.min(62);
    let tcap = |i: usize| target_caps.map_or(default_cap, |cs| cs[i]);
    if prefix_ops.len() >= best_known {
        return None;
    }
    let mut state = match init_depths {
        Some(ds) => DepthBpPrefix::new_with_depths(cols, ds, max_depth),
        None => DepthBpPrefix::new(cols, max_depth),
    };
    if targets
        .iter()
        .enumerate()
        .any(|(i, &t)| state.unit_cost_sum(t) > tcap(i))
    {
        return None;
    }
    for op in prefix_ops {
        if 1 + state.depth[op.lhs].max(state.depth[op.rhs]) > max_depth {
            return None;
        }
        state.add_gate(op.lhs, op.rhs);
    }
    let mut dist = vec![0usize; targets.len()];
    let mut active = Vec::new();
    for (i, &t) in targets.iter().enumerate() {
        let cap_i = tcap(i);
        if state.basis_min_cost.get(&t).is_some_and(|&c| c <= cap_i) {
            continue;
        }
        let max_d = (t.count_ones() as usize).saturating_sub(1);
        let probe_cap = if prefix_ops.is_empty() {
            max_d
        } else {
            max_d.min(max_probe)
        };
        let d = (1..=probe_cap).find(|&k| state.reachable(t, k + 1, cap_i))?;
        dist[i] = d;
        active.push(i);
    }
    let mut rng = SplitMix64::new(seed);
    let mut locked: Option<usize> = None;
    while !active.is_empty() {
        if state.ops.len() + active.len() >= best_known {
            return None;
        }
        let mut completed: Option<(usize, usize, usize, usize)> = None;
        let mut d1_ties = 0u64;
        for (pos, &t_idx) in active.iter().enumerate() {
            if dist[t_idx] == 1 {
                let t = targets[t_idx];
                let cap_i = tcap(t_idx);
                'fp: for a in 0..state.basis.len() {
                    if state.cost[a] * 2 > cap_i {
                        continue;
                    }
                    let want = state.basis[a] ^ t;
                    for b in (a + 1)..state.basis.len() {
                        if state.basis[b] == want && state.cost[a].max(state.cost[b]) * 2 <= cap_i {
                            let nd = 1 + state.depth[a].max(state.depth[b]);
                            if completed.is_none_or(|c| nd < c.3) {
                                completed = Some((pos, a, b, nd));
                                d1_ties = 1;
                            } else if completed.is_some_and(|c| nd == c.3) {
                                d1_ties += 1;
                                if mode != 0 && rng.next_u64().is_multiple_of(d1_ties) {
                                    completed = Some((pos, a, b, nd));
                                }
                            }
                            break 'fp;
                        }
                    }
                }
            }
        }
        if let Some((pos, a, b, _)) = completed {
            let t_idx = active.swap_remove(pos);
            state.add_gate(a, b);
            dist[t_idx] = 0;
            for &j in &active {
                let cap_j = tcap(j);
                dist[j] = (0..=dist[j])
                    .find(|&d| state.reachable(targets[j], d + 1, cap_j))
                    .unwrap_or(dist[j]);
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
        let filter = select_depth_filter(mode, &active, &dist, &mut locked, &mut rng);
        let n_act = active.len();
        // Standard Boyar-Peralta modes (`0, 1, 2, 3, 6, 9`) MINIMIZE `loss` (= maximize remaining
        // Euclidean norm, finishing low-dist targets first); modes `4, 5, 8, 10` MAXIMIZE `loss`;
        // mode `11` maximizes depth-2 bit-overlap synergy among hit targets (unlocks Layer-2 sharing!).
        let min_loss_mode = matches!(mode, 0 | 1 | 2 | 3 | 6 | 9);
        let mut best_delta = 0u32;
        let mut best_loss = if min_loss_mode { u64::MAX } else { 0u64 };
        let mut best_d1 = 0u32;
        let mut best_syn = 0u64;
        let mut best_depth = usize::MAX;
        let mut best_ab: Option<(usize, usize)> = None;
        let mut ties = 0u64;
        let mut pool_top2: Vec<(u32, u64, usize, usize, usize)> = Vec::new();
        let mut seen_top2 = 0u64;
        let mut hit_buf: Vec<usize> = Vec::with_capacity(active.len());
        for (&v, &(a, b, dv)) in &cand_map {
            let cv = 1u64 << dv.min(62);
            if let Some(ref flt) = filter {
                let mut hits = false;
                for &idx in flt {
                    let cap_i = tcap(idx);
                    if cv < cap_i && state.reachable(targets[idx] ^ v, dist[idx] - 1, cap_i - cv) {
                        hits = true;
                        break;
                    }
                }
                if !hits {
                    continue;
                }
            }
            let (mut delta, mut loss, mut makes_d1, mut pruned) = (0u32, 0u64, 0u32, false);
            if mode == 11 {
                hit_buf.clear();
            }
            for (pos, &idx) in active.iter().enumerate() {
                let slack_p = u32::from(mode == 7);
                if mode != 8 && delta + ((n_act - pos) as u32) + slack_p < best_delta {
                    pruned = true;
                    break;
                }
                let cap_i = tcap(idx);
                if cv >= cap_i {
                    continue;
                }
                let d = dist[idx];
                if state.reachable(targets[idx] ^ v, d - 1, cap_i - cv) {
                    delta += 1;
                    if d == 2 {
                        makes_d1 += 1;
                    }
                    if mode == 11 {
                        hit_buf.push(idx);
                    }
                    let tight_w =
                        if mode == 8 && (targets[idx].count_ones() as u64) * 4 >= cap_i * 3 {
                            2u64
                        } else {
                            1u64
                        };
                    loss += ((2 * d - 1) as u64) * tight_w;
                }
            }
            if pruned || delta == 0 {
                continue;
            }
            let syn = if mode == 11 {
                let mut s = 0u64;
                for i in 0..hit_buf.len() {
                    let ti_m = targets[hit_buf[i]] & !v;
                    for &j_idx in &hit_buf[(i + 1)..] {
                        let ov = (ti_m & targets[j_idx]).count_ones() as u64;
                        if ov >= 2 {
                            s += ov - 1;
                        }
                    }
                }
                s
            } else {
                0
            };
            if mode == 7 {
                if delta > best_delta {
                    best_delta = delta;
                    let keep = delta.saturating_sub(1).max(1);
                    pool_top2.retain(|p| p.0 >= keep);
                    seen_top2 = pool_top2.len() as u64 + 1;
                    pool_top2.push((delta, loss, dv, a, b));
                } else if delta >= best_delta.saturating_sub(1).max(1) {
                    seen_top2 += 1;
                    if pool_top2.len() < 32 {
                        pool_top2.push((delta, loss, dv, a, b));
                    } else {
                        let slot = (rng.next_u64() % seen_top2) as usize;
                        if slot < 32 {
                            pool_top2[slot] = (delta, loss, dv, a, b);
                        }
                    }
                }
                continue;
            }
            let (better, tied) = if mode == 8 {
                (
                    (loss, delta, usize::MAX - dv)
                        > (best_loss, best_delta, usize::MAX - best_depth),
                    loss == best_loss && delta == best_delta && dv == best_depth,
                )
            } else if mode == 11 {
                (
                    (delta, syn, loss, usize::MAX - dv)
                        > (best_delta, best_syn, best_loss, usize::MAX - best_depth),
                    delta == best_delta && syn == best_syn && loss == best_loss && dv == best_depth,
                )
            } else if mode == 9 {
                (
                    (delta, makes_d1, u64::MAX - loss, usize::MAX - dv)
                        > (
                            best_delta,
                            best_d1,
                            u64::MAX - best_loss,
                            usize::MAX - best_depth,
                        ),
                    delta == best_delta
                        && makes_d1 == best_d1
                        && loss == best_loss
                        && dv == best_depth,
                )
            } else if mode == 6 {
                (
                    (delta, usize::MAX - dv, u64::MAX - loss)
                        > (best_delta, usize::MAX - best_depth, u64::MAX - best_loss),
                    delta == best_delta && dv == best_depth && loss == best_loss,
                )
            } else if min_loss_mode {
                (
                    (delta, u64::MAX - loss, usize::MAX - dv)
                        > (best_delta, u64::MAX - best_loss, usize::MAX - best_depth),
                    delta == best_delta && loss == best_loss && dv == best_depth,
                )
            } else {
                (
                    (delta, loss, usize::MAX - dv)
                        > (best_delta, best_loss, usize::MAX - best_depth),
                    delta == best_delta && loss == best_loss && dv == best_depth,
                )
            };
            if better {
                best_delta = delta;
                best_loss = loss;
                best_d1 = makes_d1;
                best_syn = syn;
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
        let (a, b) = if mode == 7 && !pool_top2.is_empty() {
            let pick = pool_top2[(rng.next_u64() as usize) % pool_top2.len()];
            (pick.3, pick.4)
        } else {
            best_ab?
        };
        state.add_gate(a, b);
        for &j in &active {
            let cap_j = tcap(j);
            dist[j] = (0..=dist[j])
                .find(|&d| state.reachable(targets[j], d + 1, cap_j))
                .unwrap_or(dist[j]);
        }
    }
    Some(state.ops)
}
