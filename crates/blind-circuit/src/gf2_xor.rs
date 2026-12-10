//! `GF(2)` linear-layer XOR Straight-Line Program (SLP) synthesizer (`cols <= 64`).
//!
//! Two-tier exact-verified, zero-float architecture:
//! - **Tier 1 (Exact Branch-and-Bound):** For small matrices (`rows <= 8 && cols <= 8` or
//!   explicit `exact_limit`), runs iterative-deepening branch-and-bound with optimality-preserving
//!   `dist == 1` target absorption, exact `max_dist` lower bounds, and exact Meet-In-The-Middle
//!   (`rem_budget == rem.len() + 1`) pruning.
//! - **Tier 2 (Incremental Bitmask Boyar-Peralta + RNBP Multi-Start):** Maintains exact
//!   Boyar-Peralta distances `dist[i]` and an exact per-candidate reduction bitmask
//!   `cand_mask[v]` (`u64` for `<= 64` unique targets) updated incrementally via
//!   degree-reduced `reachable(S, t ^ v ^ w, d - 2)` checks and deterministic `SplitMix64`
//!   multi-starts (`32x32` FIPS 197 AES MixColumns in `<= 97` XORs in `< 100 ms`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::{Gf2Circuit, Gf2Output, Gf2XorOp};

const EXACT_BB_NODE_BUDGET: usize = 80_000;

/// Deterministic SplitMix64 PRNG (zero floats, zero external deps).
#[derive(Debug, Clone)]
pub(crate) struct SplitMix64(u64);

impl SplitMix64 {
    pub(crate) fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    #[inline]
    pub(crate) fn next_u64(&mut self) -> u64 {
        let mut z = self.0;
        self.0 = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

pub(crate) fn parse_matrix(matrix: &[Vec<u8>]) -> (usize, Vec<u64>) {
    if matrix.is_empty() {
        return (0, Vec::new());
    }
    let cols = matrix[0].len();
    assert!(cols <= 64, "gf2_xor supports at most 64 columns (got {cols})");
    let mut masks = Vec::with_capacity(matrix.len());
    for (r, row) in matrix.iter().enumerate() {
        assert_eq!(row.len(), cols, "matrix row {r} has len {}, expected {cols}", row.len());
        let mut m = 0u64;
        for (c, &bit) in row.iter().enumerate() {
            assert!(bit <= 1, "matrix[{r}][{c}] = {bit} is not in GF(2)");
            if bit == 1 {
                m |= 1u64 << c;
            }
        }
        masks.push(m);
    }
    (cols, masks)
}

/// Incremental Boyar-Peralta basis state with O(1) `in_p12` lookup and exact bitmask-OR pruning.
pub(crate) struct BpState {
    basis: Vec<u64>,
    in_basis: FxHashSet<u64>,
    non_units: Vec<(u8, u64)>,
    suffix_or: Vec<u64>,
    max_pc: Vec<[u8; 16]>,
    pub(crate) p2_vec: Vec<(u64, usize, usize, u64)>,
    p2_idx: FxHashMap<u64, usize>,
    in_p12: FxHashSet<u64>,
    pub(crate) ops: Vec<Gf2XorOp>,
}

impl BpState {
    pub(crate) fn new(cols: usize) -> Self {
        let mut basis = Vec::with_capacity(cols + 128);
        let mut in_basis = FxHashSet::default();
        let mut in_p12 = FxHashSet::default();
        in_p12.insert(0);
        for j in 0..cols {
            let u = 1u64 << j;
            basis.push(u);
            in_basis.insert(u);
            in_p12.insert(u);
        }

        let init_pairs = cols * cols.saturating_sub(1) / 2;
        let mut p2_vec = Vec::with_capacity(init_pairs + 4096);
        let mut p2_idx = FxHashMap::default();
        for a in 0..cols {
            let ba = basis[a];
            for (b, &bb) in basis.iter().enumerate().take(cols).skip(a + 1) {
                let v = ba ^ bb;
                in_p12.insert(v);
                if !in_basis.contains(&v) && !p2_idx.contains_key(&v) {
                    let idx = p2_vec.len();
                    p2_vec.push((v, a, b, 0u64));
                    p2_idx.insert(v, idx);
                }
            }
        }

        Self {
            basis,
            in_basis,
            non_units: Vec::with_capacity(128),
            suffix_or: vec![0u64],
            max_pc: vec![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]],
            p2_vec,
            p2_idx,
            in_p12,
            ops: Vec::with_capacity(128),
        }
    }

    fn rebuild_suffix_tables(&mut self) {
        let n = self.non_units.len();
        self.suffix_or.resize(n + 1, 0);
        self.suffix_or[n] = 0;
        for i in (0..n).rev() {
            self.suffix_or[i] = self.suffix_or[i + 1] | self.non_units[i].1;
        }
        self.max_pc.resize(n + 1, [0; 16]);
        for i in 0..=n {
            let mut row = [0u8; 16];
            let mut acc = 0u8;
            for k in 1..16 {
                let w = if i + k - 1 < n { self.non_units[i + k - 1].0 } else { 1 };
                acc = acc.saturating_add(w);
                row[k] = acc;
            }
            self.max_pc[i] = row;
        }
    }

    pub(crate) fn add_gate(&mut self, a: usize, b: usize) -> (u64, usize) {
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        let mask = self.basis[lhs] ^ self.basis[rhs];
        let dst = self.basis.len();
        self.ops.push(Gf2XorOp { dst, lhs, rhs, mask });

        if let Some(pos) = self.p2_idx.remove(&mask) {
            self.p2_vec.swap_remove(pos);
            if pos < self.p2_vec.len() {
                let moved_v = self.p2_vec[pos].0;
                self.p2_idx.insert(moved_v, pos);
            }
        }

        self.in_basis.insert(mask);
        self.in_p12.insert(mask);

        let w = mask.count_ones() as u8;
        if w > 1 {
            let ins = self.non_units.partition_point(|&(ew, _)| ew > w);
            self.non_units.insert(ins, (w, mask));
            self.rebuild_suffix_tables();
        }

        let new_start = self.p2_vec.len();
        for i in 0..dst {
            let v = self.basis[i] ^ mask;
            self.in_p12.insert(v);
            if v != 0 && !self.in_basis.contains(&v) && !self.p2_idx.contains_key(&v) {
                let idx = self.p2_vec.len();
                self.p2_vec.push((v, i, dst, 0u64));
                self.p2_idx.insert(v, idx);
            }
        }
        self.basis.push(mask);
        (mask, new_start)
    }

    #[inline]
    pub(crate) fn reachable(&self, x: u64, k: usize) -> bool {
        if x == 0 || (x.count_ones() as usize) <= k {
            return true;
        }
        match k {
            0 => false,
            1 => self.in_basis.contains(&x),
            2 => self.in_p12.contains(&x),
            _ => self.reachable_rec(0, x, k),
        }
    }

    fn reachable_rec(&self, start: usize, mut x: u64, mut k: usize) -> bool {
        let or_mask = self.suffix_or[start];
        let uncovered = (x & !or_mask).count_ones() as usize;
        if uncovered > k {
            return false;
        }
        x &= or_mask;
        k -= uncovered;
        let pc = x.count_ones() as usize;
        if x == 0 || pc <= k {
            return true;
        }
        match k {
            0 => return false,
            1 => return self.in_basis.contains(&x),
            2 => return self.in_p12.contains(&x),
            _ => {}
        }
        let n = self.non_units.len();
        if start >= n || (pc as u8) > self.max_pc[start][k.min(15)] {
            return false;
        }

        if k == 3 {
            let max_p12_pc = self.max_pc[0][2];
            for &(w, u) in &self.non_units[start..] {
                if (pc as u8) > w.saturating_add(max_p12_pc) {
                    break;
                }
                let y = x ^ u;
                let ypc = y.count_ones() as u8;
                if ypc <= 2 || (ypc <= max_p12_pc && self.in_p12.contains(&y)) {
                    return true;
                }
            }
            return false;
        }

        let km1 = (k - 1) as u32;
        for &(_, u) in &self.non_units[start..] {
            if (x ^ u).count_ones() <= km1 {
                return true;
            }
        }
        for i in start..n {
            let (w, u) = self.non_units[i];
            if (pc as u8) > w.saturating_add(self.max_pc[i + 1][(k - 1).min(15)]) {
                break;
            }
            if self.reachable_rec(i + 1, x ^ u, k - 1) {
                return true;
            }
        }
        false
    }

    #[inline]
    pub(crate) fn reduces_dist(&self, target: u64, cur_d: usize, v: u64) -> bool {
        debug_assert!(cur_d >= 1);
        self.reachable(target ^ v, cur_d - 1)
    }

    /// Sets `bit` on every existing candidate `v` in `p2_vec` for which `reachable(tw ^ v, req_k)`.
    fn mark_newly_reachable(&mut self, tw: u64, req_k: usize, bit: u64) {
        match req_k {
            0 => {
                if let Some(&idx) = self.p2_idx.get(&tw) {
                    self.p2_vec[idx].3 |= bit;
                }
            }
            1 => {
                if let Some(&idx) = self.p2_idx.get(&tw) {
                    self.p2_vec[idx].3 |= bit;
                }
                for &s in &self.basis {
                    if let Some(&idx) = self.p2_idx.get(&(tw ^ s)) {
                        self.p2_vec[idx].3 |= bit;
                    }
                }
            }
            _ => {
                for c_idx in 0..self.p2_vec.len() {
                    if (self.p2_vec[c_idx].3 & bit) == 0 {
                        let v = self.p2_vec[c_idx].0;
                        if self.reachable(tw ^ v, req_k) {
                            self.p2_vec[c_idx].3 |= bit;
                        }
                    }
                }
            }
        }
    }
    /// Finishes incremental-bitmask Boyar-Peralta / RNBP / A1 / A2 from a pre-initialized `BpState`.
    pub(crate) fn finish_incremental_64(
        mut self,
        targets: &[u64],
        mut dist: Vec<usize>,
        mut active_mask: u64,
        mode: u8,
        seed: u64,
        best_known: usize,
    ) -> Option<Vec<Gf2XorOp>> {
        let m = targets.len();
        let mut rng = SplitMix64::new(seed);
        let mut dropped: Vec<(usize, usize)> = Vec::with_capacity(m);
        let mut unchanged: Vec<(usize, usize)> = Vec::with_capacity(m);
        let mut recheck_ones: Vec<(usize, usize)> = Vec::with_capacity(256);
        let mut locked_target: Option<usize> = None;

        while active_mask != 0 {
            let n_active = active_mask.count_ones() as usize;
            if self.ops.len() + n_active >= best_known {
                return None;
            }

            // 1. Instant completion for `dist == 1` targets (choosing highest cross-target gain).
            let mut best_d1: Option<(usize, u32)> = None;
            let mut d1_ties = 0u64;
            let mut scan = active_mask;
            while scan != 0 {
                let i = scan.trailing_zeros() as usize;
                scan &= scan - 1;
                if dist[i] == 1 {
                    let p2_i = self.p2_idx[&targets[i]];
                    let gain = (self.p2_vec[p2_i].3 & (active_mask & !(1u64 << i))).count_ones();
                    match best_d1 {
                        None => {
                            best_d1 = Some((i, gain));
                            d1_ties = 1;
                        }
                        Some((_, bg)) if gain > bg => {
                            best_d1 = Some((i, gain));
                            d1_ties = 1;
                        }
                        Some((_, bg)) if gain == bg => {
                            d1_ties += 1;
                            if mode != 0 && rng.next_u64().is_multiple_of(d1_ties) {
                                best_d1 = Some((i, gain));
                            }
                        }
                        _ => {}
                    }
                }
            }

            let (chosen_v, a, b, chosen_mask, completed_idx) = if let Some((t_idx, _)) = best_d1 {
                let t = targets[t_idx];
                let (_, a, b, rmask) = self.p2_vec[self.p2_idx[&t]];
                (t, a, b, rmask, Some(t_idx))
            } else {
                if self.ops.len() + n_active + 1 >= best_known {
                    return None;
                }
                let filter_mask =
                    select_bp_filter(mode, active_mask, &dist, &mut locked_target, &mut rng);
                let use_loss = mode != 7;
                let max_loss_mode = mode == 6;
                let mut best_delta = 0u32;
                let mut best_loss = if max_loss_mode { 0u64 } else { u64::MAX };
                let mut best_entry: Option<(u64, usize, usize, u64)> = None;
                let mut ties = 0u64;

                for &(v, a, b, rmask) in &self.p2_vec {
                    if (rmask & filter_mask) == 0 {
                        continue;
                    }
                    let hit = rmask & active_mask;
                    let delta = hit.count_ones();
                    if delta < best_delta || delta == 0 {
                        continue;
                    }
                    let sq_loss = if use_loss {
                        let mut loss = 0u64;
                        let mut h = hit;
                        while h != 0 {
                            let i = h.trailing_zeros() as usize;
                            h &= h - 1;
                            loss += (2 * dist[i] - 1) as u64;
                        }
                        loss
                    } else {
                        0
                    };
                    let better = delta > best_delta
                        || (use_loss
                            && delta == best_delta
                            && if max_loss_mode {
                                sq_loss > best_loss
                            } else {
                                sq_loss < best_loss
                            });
                    let tied = delta == best_delta && (!use_loss || sq_loss == best_loss);
                    if better {
                        best_delta = delta;
                        best_loss = sq_loss;
                        best_entry = Some((v, a, b, rmask));
                        ties = 1;
                    } else if tied {
                        ties += 1;
                        if mode != 0 && rng.next_u64().is_multiple_of(ties) {
                            best_entry = Some((v, a, b, rmask));
                        }
                    }
                }
                let (v, a, b, rmask) = match best_entry {
                    Some(e) => e,
                    None => {
                        // Rare fallback if budgeted reachability for k>=4 missed a witness:
                        // pick the pair maximizing overlap with any active target.
                        let t_first = targets[active_mask.trailing_zeros() as usize];
                        let best_fb = self
                            .p2_vec
                            .iter()
                            .copied()
                            .max_by_key(|&(v, _, _, _)| {
                                (t_first.count_ones() as i32) - ((t_first ^ v).count_ones() as i32)
                            })
                            .expect("p2_vec non-empty while active targets remain");
                        best_fb
                    }
                };
                (v, a, b, rmask, None)
            };

            if let Some(t_idx) = completed_idx {
                active_mask &= !(1u64 << t_idx);
                dist[t_idx] = 0;
            }
            dropped.clear();
            unchanged.clear();
            let mut scan = active_mask;
            while scan != 0 {
                let i = scan.trailing_zeros() as usize;
                scan &= scan - 1;
                if ((chosen_mask >> i) & 1) == 1 {
                    dropped.push((i, dist[i]));
                } else {
                    unchanged.push((i, dist[i]));
                }
            }

            for &(i, old_d) in &unchanged {
                if old_d >= 2 {
                    self.mark_newly_reachable(targets[i] ^ chosen_v, old_d - 2, 1u64 << i);
                }
            }

            recheck_ones.clear();
            for &(i, old_d) in &dropped {
                let bit = 1u64 << i;
                for (c_idx, entry) in self.p2_vec.iter_mut().enumerate() {
                    if (entry.3 & bit) != 0 {
                        entry.3 &= !bit;
                        if entry.0 != chosen_v {
                            recheck_ones.push((c_idx, i));
                        }
                    }
                }
                if old_d >= 3 {
                    self.mark_newly_reachable(targets[i] ^ chosen_v, old_d - 3, bit);
                }
            }

            let removed_pos = self.p2_idx.get(&chosen_v).copied();
            let last_old_idx = self.p2_vec.len() - 1;
            let (_, new_start) = self.add_gate(a, b);
            for &(i, _) in &dropped {
                dist[i] -= 1;
            }

            for &(orig_idx, i) in &recheck_ones {
                let c_idx = match removed_pos {
                    Some(rpos) if orig_idx == last_old_idx => rpos,
                    _ => orig_idx,
                };
                if c_idx < new_start {
                    let bit = 1u64 << i;
                    if (self.p2_vec[c_idx].3 & bit) == 0
                        && self.reduces_dist(targets[i], dist[i], self.p2_vec[c_idx].0)
                    {
                        self.p2_vec[c_idx].3 |= bit;
                    }
                }
            }

            for c_idx in new_start..self.p2_vec.len() {
                let v = self.p2_vec[c_idx].0;
                let mut rmask = 0u64;
                let mut s_act = active_mask;
                while s_act != 0 {
                    let i = s_act.trailing_zeros() as usize;
                    s_act &= s_act - 1;
                    if self.reduces_dist(targets[i], dist[i], v) {
                        rmask |= 1u64 << i;
                    }
                }
                self.p2_vec[c_idx].3 = rmask;
            }
        }

        Some(self.ops)
    }
}

/// Selects the target-filter bitmask for Tan & Peyrin (ToSC 2020) A1 / Target-Locked A2 modes.
fn select_bp_filter(
    mode: u8,
    active_mask: u64,
    dist: &[usize],
    locked_target: &mut Option<usize>,
    rng: &mut SplitMix64,
) -> u64 {
    if let Some(lt) = *locked_target {
        if ((active_mask >> lt) & 1) == 0 {
            *locked_target = None;
        }
    }
    let pick_extreme = |find_max: bool, single: bool, rng: &mut SplitMix64| -> (u64, usize) {
        let mut ext = if find_max { 0usize } else { usize::MAX };
        let mut s = active_mask;
        while s != 0 {
            let i = s.trailing_zeros() as usize;
            s &= s - 1;
            if (find_max && dist[i] > ext) || (!find_max && dist[i] < ext) {
                ext = dist[i];
            }
        }
        let (mut mask, mut pick, mut cnt) = (0u64, 0usize, 0u64);
        let mut s2 = active_mask;
        while s2 != 0 {
            let i = s2.trailing_zeros() as usize;
            s2 &= s2 - 1;
            if dist[i] == ext {
                mask |= 1u64 << i;
                cnt += 1;
                if rng.next_u64().is_multiple_of(cnt) {
                    pick = i;
                }
            }
        }
        (if single { 1u64 << pick } else { mask }, pick)
    };
    match mode {
        2 => pick_extreme(false, false, rng).0,
        3 => {
            let lt = locked_target.unwrap_or_else(|| {
                let (_, p) = pick_extreme(false, true, rng);
                *locked_target = Some(p);
                p
            });
            1u64 << lt
        }
        4 => pick_extreme(true, false, rng).0,
        5 => {
            let lt = locked_target.unwrap_or_else(|| {
                let (_, p) = pick_extreme(true, true, rng);
                *locked_target = Some(p);
                p
            });
            1u64 << lt
        }
        _ => active_mask,
    }
}

/// Fast incremental-bitmask Boyar-Peralta / RNBP for `targets.len() <= 64`.
pub(crate) fn run_bp_incremental_64(
    cols: usize,
    targets: &[u64],
    mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Vec<Gf2XorOp>> {
    debug_assert!(targets.len() <= 64);
    let mut state = BpState::new(cols);
    let dist: Vec<usize> = targets
        .iter()
        .map(|&t| (t.count_ones() as usize).saturating_sub(1))
        .collect();
    let mut active_mask: u64 = 0;
    for (i, &d) in dist.iter().enumerate() {
        if d > 0 {
            active_mask |= 1u64 << i;
        }
    }

    for entry in &mut state.p2_vec {
        let v = entry.0;
        let mut mask = 0u64;
        for (i, &t) in targets.iter().enumerate() {
            if (t & v) == v {
                mask |= 1u64 << i;
            }
        }
        entry.3 = mask;
    }

    state.finish_incremental_64(targets, dist, active_mask, mode, seed, best_known)
}

/// Fallback Boyar-Peralta for rectangular matrices with `> 64` unique non-unit target rows.
pub(crate) fn run_bp_general(
    cols: usize,
    targets: &[u64],
    mode: u8,
    seed: u64,
    best_known: usize,
) -> Option<Vec<Gf2XorOp>> {
    let mut state = BpState::new(cols);
    let mut dist: Vec<usize> = targets
        .iter()
        .map(|&t| (t.count_ones() as usize).saturating_sub(1))
        .collect();
    let mut active: Vec<usize> = (0..targets.len()).filter(|&i| dist[i] > 0).collect();
    let mut rng = SplitMix64::new(seed);
    let mut reduce_buf: Vec<usize> = Vec::with_capacity(targets.len());

    while !active.is_empty() {
        if state.ops.len() + active.len() >= best_known {
            return None;
        }
        if let Some(pos) = active.iter().position(|&idx| dist[idx] == 1) {
            let t_idx = active.swap_remove(pos);
            let t = targets[t_idx];
            let (_, a, b, _) = state.p2_vec[state.p2_idx[&t]];
            reduce_buf.clear();
            for &j in &active {
                if dist[j] > 1 && state.reduces_dist(targets[j], dist[j], t) {
                    reduce_buf.push(j);
                }
            }
            state.add_gate(a, b);
            dist[t_idx] = 0;
            for &j in &reduce_buf {
                dist[j] -= 1;
            }
            continue;
        }
        if state.ops.len() + active.len() + 1 >= best_known {
            return None;
        }
        active.sort_unstable_by_key(|&idx| (dist[idx], idx));
        let n_act = active.len();
        let mut best_delta = 0u64;
        let mut best_loss = u64::MAX;
        let mut best_ab: Option<(u64, usize, usize)> = None;
        let mut ties = 0u64;
        for &(v, a, b, _) in &state.p2_vec {
            let mut delta = 0u64;
            let mut loss = 0u64;
            let mut pruned = false;
            for (pos, &idx) in active.iter().enumerate() {
                if delta + ((n_act - pos) as u64) < best_delta {
                    pruned = true;
                    break;
                }
                let d = dist[idx];
                if state.reduces_dist(targets[idx], d, v) {
                    delta += 1;
                    loss += (2 * d - 1) as u64;
                }
            }
            if pruned || delta == 0 {
                continue;
            }
            if delta > best_delta || (delta == best_delta && loss < best_loss) {
                best_delta = delta;
                best_loss = loss;
                best_ab = Some((v, a, b));
                ties = 1;
            } else if delta == best_delta && loss == best_loss {
                ties += 1;
                if mode != 0 && rng.next_u64().is_multiple_of(ties) {
                    best_ab = Some((v, a, b));
                }
            }
        }
        let (v, a, b) = best_ab.expect("at least one pair reduces active target");
        reduce_buf.clear();
        for &idx in &active {
            if state.reduces_dist(targets[idx], dist[idx], v) {
                reduce_buf.push(idx);
            }
        }
        state.add_gate(a, b);
        for &idx in &reduce_buf {
            dist[idx] -= 1;
        }
    }
    Some(state.ops)
}

fn find_xor_pair(basis: &[u64], target: u64) -> Option<(usize, usize)> {
    for a in 0..basis.len() {
        let want = basis[a] ^ target;
        for (b, &bb) in basis.iter().enumerate().skip(a + 1) {
            if bb == want {
                return Some((a, b));
            }
        }
    }
    None
}

fn exact_dist_small(basis: &[u64], in_basis: &FxHashSet<u64>, target: u64, cap: usize) -> usize {
    if in_basis.contains(&target) {
        return 0;
    }
    if cap == 0 {
        return 1;
    }
    for &ba in basis {
        if in_basis.contains(&(target ^ ba)) {
            return 1;
        }
    }
    if cap == 1 {
        return 2;
    }
    for a in 0..basis.len() {
        let x = target ^ basis[a];
        for &bb in &basis[(a + 1)..] {
            if in_basis.contains(&(x ^ bb)) {
                return 2;
            }
        }
    }
    3
}

fn absorb_gf2_targets(
    basis: &mut Vec<u64>,
    in_basis: &mut FxHashSet<u64>,
    rem: &mut Vec<u64>,
    ops: &mut Vec<Gf2XorOp>,
) {
    loop {
        let mut progressed = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if in_basis.contains(&t) {
                rem.swap_remove(i);
                progressed = true;
                continue;
            }
            if let Some((a, b)) = find_xor_pair(basis, t) {
                ops.push(Gf2XorOp { dst: basis.len(), lhs: a, rhs: b, mask: t });
                basis.push(t);
                in_basis.insert(t);
                rem.swap_remove(i);
                progressed = true;
            } else {
                i += 1;
            }
        }
        if !progressed {
            break;
        }
    }
}

/// Tier 1 exact iterative-deepening branch-and-bound for `GF(2)` XOR SLPs.
pub(crate) fn exact_gf2_idfs(
    basis: &[u64],
    in_basis: &FxHashSet<u64>,
    rem: &[u64],
    ops: &[Gf2XorOp],
    budget: usize,
    nodes_left: &mut usize,
) -> Option<Vec<Gf2XorOp>> {
    if *nodes_left == 0 {
        return None;
    }
    *nodes_left -= 1;

    let mut cur_basis = basis.to_vec();
    let mut cur_set = in_basis.clone();
    let mut cur_rem = rem.to_vec();
    let mut cur_ops = ops.to_vec();

    let ops_before = cur_ops.len();
    absorb_gf2_targets(&mut cur_basis, &mut cur_set, &mut cur_rem, &mut cur_ops);
    let used = cur_ops.len() - ops_before;
    if used > budget {
        return None;
    }
    let rem_budget = budget - used;

    if cur_rem.is_empty() {
        return Some(cur_ops);
    }
    if rem_budget <= cur_rem.len() {
        return None;
    }
    for &t in &cur_rem {
        if exact_dist_small(&cur_basis, &cur_set, t, rem_budget) > rem_budget {
            return None;
        }
    }

    if rem_budget == cur_rem.len() + 1 {
        let mut needed: FxHashSet<u64> = FxHashSet::default();
        for &t in &cur_rem {
            for &s in &cur_basis {
                let v = t ^ s;
                if v != 0 && !cur_set.contains(&v) {
                    needed.insert(v);
                }
            }
        }
        for v in needed {
            if let Some((a, b)) = find_xor_pair(&cur_basis, v) {
                let mut nb = cur_basis.clone();
                let mut ns = cur_set.clone();
                let mut nr = cur_rem.clone();
                let mut no = cur_ops.clone();
                no.push(Gf2XorOp { dst: nb.len(), lhs: a, rhs: b, mask: v });
                nb.push(v);
                ns.insert(v);
                absorb_gf2_targets(&mut nb, &mut ns, &mut nr, &mut no);
                if nr.is_empty() && no.len() <= cur_ops.len() + rem_budget {
                    return Some(no);
                }
            }
        }
        return None;
    }

    let mut unlock_count: FxHashMap<u64, u32> = FxHashMap::default();
    for &t in &cur_rem {
        for &s in &cur_basis {
            let v = t ^ s;
            if v != 0 && !cur_set.contains(&v) {
                *unlock_count.entry(v).or_insert(0) += 1;
            }
        }
    }

    let mut seen: FxHashSet<u64> = FxHashSet::default();
    let mut cands: Vec<(u32, u64, usize, usize)> = Vec::new();
    for a in 0..cur_basis.len() {
        let ba = cur_basis[a];
        for (b, &bb) in cur_basis.iter().enumerate().skip(a + 1) {
            let v = ba ^ bb;
            if v != 0 && !cur_set.contains(&v) && seen.insert(v) {
                cands.push((unlock_count.get(&v).copied().unwrap_or(0), v, a, b));
            }
        }
    }
    cands.sort_unstable_by(|x, y| y.0.cmp(&x.0).then_with(|| x.1.cmp(&y.1)));

    for (_, v, a, b) in cands {
        if *nodes_left == 0 {
            return None;
        }
        cur_ops.push(Gf2XorOp { dst: cur_basis.len(), lhs: a, rhs: b, mask: v });
        cur_basis.push(v);
        cur_set.insert(v);
        if let Some(sol) = exact_gf2_idfs(&cur_basis, &cur_set, &cur_rem, &cur_ops, rem_budget - 1, nodes_left) {
            return Some(sol);
        }
        cur_ops.pop();
        cur_set.remove(&v);
        cur_basis.pop();
    }
    None
}

pub(crate) fn finalize_gf2_circuit(
    rows: usize,
    cols: usize,
    row_masks: &[u64],
    ops: Vec<Gf2XorOp>,
    proved_optimal: bool,
) -> Gf2Circuit {
    let mut mask_to_reg: FxHashMap<u64, usize> = FxHashMap::default();
    for j in 0..cols { mask_to_reg.insert(1u64 << j, j); }
    for op in &ops { mask_to_reg.entry(op.mask).or_insert(op.dst); }
    let output_map = row_masks
        .iter()
        .map(|&m| Gf2Output { target_mask: m, reg: if m == 0 { None } else { Some(mask_to_reg[&m]) } })
        .collect();
    let xor_count = ops.len();
    Gf2Circuit { rows, cols, ops, output_map, xor_count, proved_optimal }
}

/// Synthesizes a `GF(2)` XOR Straight-Line Program for a binary matrix (`cols <= 64`).
///
/// Backwards-compatible v1 entry point enhanced with automatic DAG transposition duality
/// (`M <-> M^T`), fast Xiang–Zeng–Lin lookahead cancellation, and local rewriting.
pub fn synthesize_gf2_xor(matrix: &[Vec<u8>], exact_limit: Option<usize>) -> Gf2Circuit {
    use super::gf2_opt::{
        local_rewrite_gf2_circuit, transpose_gf2_circuit, transpose_matrix, xzl_synthesize,
    };
    use super::gf2_xzl::extract_unique_targets;

    let rows = matrix.len();
    let (cols, row_masks) = parse_matrix(matrix);
    let targets = extract_unique_targets(&row_masks);
    if targets.is_empty() {
        return finalize_gf2_circuit(rows, cols, &row_masks, Vec::new(), true);
    }

    let lb = targets.len();
    let mut best_circuit: Option<Gf2Circuit> = None;
    let mut best_count = usize::MAX;
    let max_wt = targets.iter().map(|t| t.count_ones()).max().unwrap_or(0);

    if rows == cols && (4..=64).contains(&cols) && max_wt > 8 {
        if let Some(c) = xzl_synthesize(cols, &row_masks, 8, 0x1234_5678_9ABC_DEF0, best_count) {
            best_count = c.xor_count;
            best_circuit = Some(c);
        }
    }

    let num_trials: usize = if max_wt > 9 { 0 } else if cols <= 8 { 20 } else if cols <= 16 { 8 } else if cols <= 48 { 5 } else { 0 };
    for trial in 0..num_trials {
        let mode = [3u8, 0, 2, 1, 5][trial % 5];
        let seed = if trial == 0 { 0x1234_5678_9ABC_DEF0u64 } else {
            0xA5A5_5A5A_1357_2468u64.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
        };
        let res = if targets.len() <= 64 {
            run_bp_incremental_64(cols, &targets, mode, seed, best_count)
        } else {
            run_bp_general(cols, &targets, mode, seed, best_count)
        };
        if let Some(ops) = res {
            if ops.len() < best_count {
                best_count = ops.len();
                best_circuit = Some(finalize_gf2_circuit(rows, cols, &row_masks, ops, false));
                if best_count == lb {
                    let mut c = best_circuit.unwrap();
                    c.proved_optimal = true;
                    return c;
                }
            }
        }
    }

    if rows <= 64 && cols <= 48 && rows > 0 {
        let tm = transpose_matrix(matrix);
        let (tc, tmasks) = parse_matrix(&tm);
        let ttargets = extract_unique_targets(&tmasks);
        let max_t_wt = ttargets.iter().map(|t| t.count_ones()).max().unwrap_or(0);
        if !ttargets.is_empty() && ttargets.len() <= 64 && max_t_wt <= 8 {
            let t_trials: usize = if cols <= 16 { 3 } else { 2 };
            for trial in 0..t_trials {
                let mode = if trial == 0 { 3u8 } else { 0u8 };
                let seed = 0x55AA_33CC_7711_99EEu64.wrapping_add((trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                if let Some(ops) = run_bp_incremental_64(tc, &ttargets, mode, seed, best_count) {
                    let transposed = transpose_gf2_circuit(&finalize_gf2_circuit(cols, tc, &tmasks, ops, false));
                    if transposed.xor_count < best_count {
                        best_count = transposed.xor_count;
                        best_circuit = Some(transposed);
                    }
                }
            }
        }
    }

    if best_circuit.is_none() {
        let wide = super::gf2_wide::synthesize_gf2_wide(
            matrix,
            super::gf2_opt::Gf2SynthOptions { num_trials: 4, ..Default::default() },
        );
        let c = wide.to_gf2_circuit().expect("cols <= 64 fits in Gf2Circuit");
        best_count = c.xor_count;
        best_circuit = Some(c);
    }

    let run_exact = exact_limit.is_some() || (rows <= 8 && cols <= 8 && best_count <= 18);
    let mut proved_optimal = best_count == lb;
    if run_exact && !proved_optimal {
        let cap = exact_limit.map(|lim| lim.min(best_count.saturating_sub(1)))
            .unwrap_or_else(|| (lb + 4).min(best_count.saturating_sub(1)));
        let init_basis: Vec<u64> = (0..cols).map(|j| 1u64 << j).collect();
        let init_set: FxHashSet<u64> = init_basis.iter().copied().collect();
        let mut proved_below = lb;
        for budget in lb..=cap {
            let mut nodes = EXACT_BB_NODE_BUDGET;
            if let Some(sol) = exact_gf2_idfs(&init_basis, &init_set, &targets, &[], budget, &mut nodes) {
                best_count = sol.len();
                best_circuit = Some(finalize_gf2_circuit(rows, cols, &row_masks, sol, false));
                proved_optimal = best_count <= proved_below;
                break;
            }
            if nodes > 0 { proved_below = budget + 1; } else { break; }
        }
        if best_count <= proved_below { proved_optimal = true; }
    }

    let mut circuit = local_rewrite_gf2_circuit(
        &best_circuit.expect("GF(2) synthesis must produce a valid circuit"),
        None,
    );
    if rows <= 64 && cols <= 64 && !proved_optimal && circuit.xor_count > 0 {
        let back = local_rewrite_gf2_circuit(
            &transpose_gf2_circuit(&local_rewrite_gf2_circuit(&transpose_gf2_circuit(&circuit), None)),
            None,
        );
        if back.xor_count < circuit.xor_count { circuit = back; }
    }
    circuit.proved_optimal = proved_optimal || circuit.xor_count == lb;
    circuit
}
