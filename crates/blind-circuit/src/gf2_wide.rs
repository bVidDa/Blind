//! Wide `u128` `GF(2)` XOR Circuit Synthesizer & Exact Verifier (`cols <= 128`).
//!
//! Supports wide cryptographic diffusion layers such as **Whirlpool 64x64 MDS** and
//! **`128x128`** matrices via:
//! - [`Gf2CircuitWide`] with exact `u128` bitmasks and [`verify_gf2_circuit_wide`].
//! - [`transpose_gf2_circuit_wide`]: exact DAG transposition duality (Tellegen's Theorem) in `u128`.
//! - Fast randomized **Paar (1997)** CSE (with optional Kraft-balanced `max_depth`).
//! - Multi-start 4-dual **Xiang–Zeng–Lin (CRYPTO 2020)** lookahead cancellation in `u128`.
//! - Compaction + local fanout-1 rewriting + transposition ping-pong.

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use super::gf2_opt::{transpose_matrix, Gf2SynthOptions};
use super::gf2_xor::SplitMix64;
use super::{Gf2Circuit, Gf2Output, Gf2XorOp};

/// A single wide `GF(2)` XOR gate (`cols <= 128`): `r_dst = r_lhs ^ r_rhs` (`lhs < rhs < dst`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2XorOpWide {
    pub dst: usize,
    pub lhs: usize,
    pub rhs: usize,
    pub mask: u128,
}

/// Output mapping for one matrix row in a wide `GF(2)` XOR SLP (`cols <= 128`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2OutputWide {
    pub target_mask: u128,
    pub reg: Option<usize>,
}

/// Synthesized wide `GF(2)` linear-layer XOR circuit (`cols <= 128`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Gf2CircuitWide {
    pub rows: usize,
    pub cols: usize,
    pub ops: Vec<Gf2XorOpWide>,
    pub output_map: Vec<Gf2OutputWide>,
    pub xor_count: usize,
    pub proved_optimal: bool,
}

impl Gf2CircuitWide {
    /// Computes the exact XOR depth (longest path of XOR gates from any input to any output).
    pub fn max_depth(&self) -> usize {
        let mut depths = vec![0usize; self.cols + self.ops.len()];
        for op in &self.ops {
            depths[op.dst] = 1 + depths[op.lhs].max(depths[op.rhs]);
        }
        self.output_map
            .iter()
            .filter_map(|o| o.reg.map(|r| depths[r]))
            .max()
            .unwrap_or(0)
    }

    /// Converts a narrow `u64` [`Gf2Circuit`] (`cols <= 64`) into a [`Gf2CircuitWide`].
    pub fn from_gf2_circuit(c: &Gf2Circuit) -> Self {
        Self {
            rows: c.rows,
            cols: c.cols,
            ops: c
                .ops
                .iter()
                .map(|op| Gf2XorOpWide {
                    dst: op.dst,
                    lhs: op.lhs,
                    rhs: op.rhs,
                    mask: u128::from(op.mask),
                })
                .collect(),
            output_map: c
                .output_map
                .iter()
                .map(|o| Gf2OutputWide {
                    target_mask: u128::from(o.target_mask),
                    reg: o.reg,
                })
                .collect(),
            xor_count: c.xor_count,
            proved_optimal: c.proved_optimal,
        }
    }

    /// Converts this wide circuit to a narrow `u64` [`Gf2Circuit`] if `self.cols <= 64`.
    pub fn to_gf2_circuit(&self) -> Option<Gf2Circuit> {
        if self.cols > 64 {
            return None;
        }
        Some(Gf2Circuit {
            rows: self.rows,
            cols: self.cols,
            ops: self
                .ops
                .iter()
                .map(|op| Gf2XorOp { dst: op.dst, lhs: op.lhs, rhs: op.rhs, mask: op.mask as u64 })
                .collect(),
            output_map: self
                .output_map
                .iter()
                .map(|o| Gf2Output { target_mask: o.target_mask as u64, reg: o.reg })
                .collect(),
            xor_count: self.xor_count,
            proved_optimal: self.proved_optimal,
        })
    }
}

/// Independently simulates a [`Gf2CircuitWide`] using exact `u128` bitmasks (`cols <= 128`)
/// and verifies all structural DAG invariants and bit-exact row agreement with `matrix`.
pub fn verify_gf2_circuit_wide(
    matrix: &[Vec<u8>],
    circuit: &Gf2CircuitWide,
) -> Result<(), String> {
    if matrix.len() != circuit.rows { return Err(format!("matrix rows {} != circuit.rows {}", matrix.len(), circuit.rows)); }
    if circuit.cols > 128 { return Err(format!("circuit.cols {} exceeds maximum 128", circuit.cols)); }
    if circuit.xor_count != circuit.ops.len() { return Err(format!("xor_count mismatch: declared {}, actual {}", circuit.xor_count, circuit.ops.len())); }
    if circuit.output_map.len() != circuit.rows { return Err(format!("output_map length {} != rows {}", circuit.output_map.len(), circuit.rows)); }

    let mut target_masks = Vec::with_capacity(matrix.len());
    for (r_idx, row) in matrix.iter().enumerate() {
        if row.len() != circuit.cols { return Err(format!("matrix row[{r_idx}] len {} != circuit.cols {}", row.len(), circuit.cols)); }
        let mut mask = 0u128;
        for (c_idx, &bit) in row.iter().enumerate() {
            if bit > 1 { return Err(format!("matrix[{r_idx}][{c_idx}] = {bit} is not in GF(2) ({{0, 1}})")); }
            if bit == 1 { mask |= 1u128 << c_idx; }
        }
        target_masks.push(mask);
    }

    let mut regs: Vec<u128> = (0..circuit.cols).map(|j| 1u128 << j).collect();
    regs.reserve(circuit.ops.len());
    for (idx, op) in circuit.ops.iter().enumerate() {
        let expected_dst = circuit.cols + idx;
        if op.dst != expected_dst { return Err(format!("op[{idx}] dst={} expected {expected_dst}", op.dst)); }
        if op.lhs >= op.rhs || op.rhs >= expected_dst { return Err(format!("op[{idx}] invalid operands: lhs={}, rhs={}, dst={expected_dst}", op.lhs, op.rhs)); }
        let val = regs[op.lhs] ^ regs[op.rhs];
        if val != op.mask { return Err(format!("op[{idx}] mask mismatch: simulated 0x{val:x}, recorded 0x{:x}", op.mask)); }
        regs.push(val);
    }

    for (i, (&expected, out)) in target_masks.iter().zip(&circuit.output_map).enumerate() {
        if out.target_mask != expected { return Err(format!("output[{i}] target_mask 0x{:x} != matrix row mask 0x{expected:x}", out.target_mask)); }
        let actual = match out.reg {
            None => 0u128,
            Some(r) if r < regs.len() => regs[r],
            Some(r) => return Err(format!("output[{i}] register {r} out of range (len={})", regs.len())),
        };
        if actual != expected { return Err(format!("output[{i}] value mismatch: produced 0x{actual:x}, expected 0x{expected:x}")); }
    }
    Ok(())
}

fn parse_matrix_wide(matrix: &[Vec<u8>]) -> (usize, Vec<u128>) {
    if matrix.is_empty() {
        return (0, Vec::new());
    }
    let cols = matrix[0].len();
    assert!(cols <= 128, "gf2_wide supports at most 128 columns (got {cols})");
    let mut masks = Vec::with_capacity(matrix.len());
    for (r, row) in matrix.iter().enumerate() {
        assert_eq!(row.len(), cols, "matrix row {r} len != cols {cols}");
        let mut m = 0u128;
        for (c, &bit) in row.iter().enumerate() {
            assert!(bit <= 1, "matrix[{r}][{c}] = {bit} is not in GF(2)");
            if bit == 1 {
                m |= 1u128 << c;
            }
        }
        masks.push(m);
    }
    (cols, masks)
}

fn transpose_masks_wide(n: usize, rows: &[u128]) -> Vec<u128> {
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

fn invert_gf2_wide(n: usize, row_masks: &[u128]) -> Option<Vec<u128>> {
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

/// Eliminates duplicate masks, zero gates, and dead gates in a [`Gf2CircuitWide`].
pub fn compact_gf2_circuit_wide(circuit: &Gf2CircuitWide) -> Gf2CircuitWide {
    let n = circuit.cols;
    let total = n + circuit.ops.len();
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    let mut remap: Vec<Option<usize>> = vec![None; total];
    let mut dedup_regs: Vec<u128> = Vec::with_capacity(total);
    let mut dedup_ops: Vec<Gf2XorOpWide> = Vec::with_capacity(circuit.ops.len());

    for (j, slot) in remap.iter_mut().enumerate().take(n) {
        let m = 1u128 << j;
        mask_to_reg.insert(m, j);
        *slot = Some(j);
        dedup_regs.push(m);
    }

    for op in &circuit.ops {
        remap[op.dst] = match (remap[op.lhs], remap[op.rhs]) {
            (None, None) => None,
            (Some(r), None) | (None, Some(r)) => Some(r),
            (Some(ra), Some(rb)) if ra == rb => None,
            (Some(ra), Some(rb)) => {
                let mask = dedup_regs[ra] ^ dedup_regs[rb];
                if mask == 0 {
                    None
                } else if let Some(&existing) = mask_to_reg.get(&mask) {
                    Some(existing)
                } else {
                    let (lhs, rhs) = if ra < rb { (ra, rb) } else { (rb, ra) };
                    let dst = dedup_regs.len();
                    dedup_ops.push(Gf2XorOpWide { dst, lhs, rhs, mask });
                    dedup_regs.push(mask);
                    mask_to_reg.insert(mask, dst);
                    Some(dst)
                }
            }
        };
    }

    let mapped_outs: Vec<Option<usize>> =
        circuit.output_map.iter().map(|o| o.reg.and_then(|r| remap[r])).collect();
    let d_total = n + dedup_ops.len();
    let mut live = vec![false; d_total];
    for &opt_r in &mapped_outs {
        if let Some(r) = opt_r {
            live[r] = true;
        }
    }
    for op in dedup_ops.iter().rev() {
        if live[op.dst] {
            live[op.lhs] = true;
            live[op.rhs] = true;
        }
    }

    let mut final_map: Vec<usize> = (0..d_total).collect();
    let mut new_ops = Vec::with_capacity(dedup_ops.len());
    let mut next_reg = n;
    for op in &dedup_ops {
        if !live[op.dst] {
            continue;
        }
        let (a, b) = (final_map[op.lhs], final_map[op.rhs]);
        let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
        new_ops.push(Gf2XorOpWide { dst: next_reg, lhs, rhs, mask: op.mask });
        final_map[op.dst] = next_reg;
        next_reg += 1;
    }

    let output_map = circuit
        .output_map
        .iter()
        .zip(&mapped_outs)
        .map(|(o, &mr)| Gf2OutputWide {
            target_mask: o.target_mask,
            reg: if o.target_mask == 0 { None } else { mr.map(|r| final_map[r]) },
        })
        .collect();
    let xor_count = new_ops.len();
    Gf2CircuitWide {
        rows: circuit.rows,
        cols: circuit.cols,
        ops: new_ops,
        output_map,
        xor_count,
        proved_optimal: circuit.proved_optimal,
    }
}

/// Exact DAG Transposition Duality (Tellegen's Theorem) in `u128` (`rows <= 128, cols <= 128`).
pub fn transpose_gf2_circuit_wide(circuit: &Gf2CircuitWide) -> Gf2CircuitWide {
    let (m, n) = (circuit.rows, circuit.cols);
    assert!(m <= 128 && n <= 128, "transpose_gf2_circuit_wide requires rows, cols <= 128");

    let total_nodes = n + circuit.ops.len();
    let mut incoming: Vec<Vec<usize>> = vec![Vec::new(); total_nodes];
    for (r, out) in circuit.output_map.iter().enumerate() {
        if let Some(reg) = out.reg {
            incoming[reg].push(r);
        }
    }

    let mut trans_regs: Vec<u128> = Vec::with_capacity(m + circuit.ops.len() + 16);
    let mut trans_depth: Vec<usize> = Vec::with_capacity(m + circuit.ops.len() + 16);
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    for r in 0..m {
        let mask = 1u128 << r;
        trans_regs.push(mask);
        trans_depth.push(0);
        mask_to_reg.insert(mask, r);
    }

    let mut trans_ops: Vec<Gf2XorOpWide> = Vec::with_capacity(circuit.ops.len());
    let mut out_regs: Vec<Option<usize>> = vec![None; n];

    for v in (0..total_nodes).rev() {
        let mut sorted = std::mem::take(&mut incoming[v]);
        sorted.sort_unstable();
        let mut terms: Vec<usize> = Vec::with_capacity(sorted.len());
        let mut i = 0;
        while i < sorted.len() {
            if i + 1 < sorted.len() && sorted[i] == sorted[i + 1] {
                i += 2;
            } else {
                terms.push(sorted[i]);
                i += 1;
            }
        }
        while terms.len() >= 2 {
            let pop_min = |ts: &mut Vec<usize>, depths: &[usize]| {
                let mut best = 0;
                for k in 1..ts.len() {
                    if (depths[ts[k]], ts[k]) < (depths[ts[best]], ts[best]) {
                        best = k;
                    }
                }
                ts.swap_remove(best)
            };
            let a = pop_min(&mut terms, &trans_depth);
            let b = pop_min(&mut terms, &trans_depth);
            let mask = trans_regs[a] ^ trans_regs[b];
            if mask == 0 {
                continue;
            }
            if let Some(&existing) = mask_to_reg.get(&mask) {
                terms.push(existing);
            } else {
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = trans_regs.len();
                trans_ops.push(Gf2XorOpWide { dst, lhs, rhs, mask });
                trans_regs.push(mask);
                trans_depth.push(1 + trans_depth[lhs].max(trans_depth[rhs]));
                mask_to_reg.insert(mask, dst);
                terms.push(dst);
            }
        }
        let adj_reg = terms.pop();
        if v >= n {
            if let Some(r_adj) = adj_reg {
                let op = circuit.ops[v - n];
                incoming[op.lhs].push(r_adj);
                incoming[op.rhs].push(r_adj);
            }
        } else {
            out_regs[v] = adj_reg;
        }
    }

    let output_map = out_regs
        .iter()
        .enumerate()
        .map(|(j, &reg)| {
            let mut target_mask = 0u128;
            for (r, out) in circuit.output_map.iter().enumerate() {
                if ((out.target_mask >> j) & 1) == 1 {
                    target_mask |= 1u128 << r;
                }
            }
            Gf2OutputWide {
                target_mask,
                reg: if target_mask == 0 { None } else { reg },
            }
        })
        .collect();
    let xor_count = trans_ops.len();
    compact_gf2_circuit_wide(&Gf2CircuitWide {
        rows: n,
        cols: m,
        ops: trans_ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

/// Local fanout-1 gate elimination pass for [`Gf2CircuitWide`].
pub fn local_rewrite_gf2_circuit_wide(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
) -> Gf2CircuitWide {
    let mut cur = compact_gf2_circuit_wide(circuit);
    let n = cur.cols;
    loop {
        let total = n + cur.ops.len();
        let mut regs = Vec::with_capacity(total);
        let mut depths = Vec::with_capacity(total);
        let mut mask_pos: FxHashMap<u128, usize> = FxHashMap::default();
        for j in 0..n {
            let m = 1u128 << j;
            regs.push(m);
            depths.push(0);
            mask_pos.insert(m, j);
        }
        for op in &cur.ops {
            depths.push(1 + depths[op.lhs].max(depths[op.rhs]));
            regs.push(op.mask);
            mask_pos.entry(op.mask).or_insert(op.dst);
        }
        let mut is_out = vec![false; total];
        for o in &cur.output_map {
            if let Some(r) = o.reg {
                is_out[r] = true;
            }
        }
        let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); total];
        for (idx, op) in cur.ops.iter().enumerate() {
            consumers[op.lhs].push(idx);
            consumers[op.rhs].push(idx);
        }
        let mut improved = false;
        for g_idx in 0..cur.ops.len() {
            let g_reg = n + g_idx;
            if is_out[g_reg] || consumers[g_reg].len() != 1 {
                continue;
            }
            let h = consumers[g_reg][0];
            let old = cur.ops[h];
            let mut found = None;
            for (u, &ru) in regs.iter().enumerate().take(old.dst) {
                if u == g_reg {
                    continue;
                }
                if let Some(&v) = mask_pos.get(&(ru ^ old.mask)) {
                    if v < old.dst
                        && v != g_reg
                        && v != u
                        && max_depth.is_none_or(|md| depths[u].max(depths[v]) < md)
                    {
                        found = Some(if u < v { (u, v) } else { (v, u) });
                        break;
                    }
                }
            }
            if let Some((u, v)) = found {
                cur.ops[h].lhs = u;
                cur.ops[h].rhs = v;
                let cand = compact_gf2_circuit_wide(&cur);
                if max_depth.is_none_or(|md| cand.max_depth() <= md)
                    && cand.xor_count < cur.xor_count
                {
                    cur = cand;
                    improved = true;
                    break;
                }
                cur.ops[h] = old;
            }
        }
        if !improved {
            break;
        }
    }
    cur
}

/// Fast Paar (1997) / Randomized Paar CSE in `u128` (`cols <= 128`).
fn run_paar_wide(
    rows: usize,
    cols: usize,
    row_masks: &[u128],
    max_depth: Option<usize>,
    randomized: bool,
    seed: u64,
) -> Gf2CircuitWide {
    let mut regs: Vec<u128> = Vec::with_capacity(cols + rows * 4);
    let mut depths: Vec<usize> = Vec::with_capacity(cols + rows * 4);
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    let mut ops: Vec<Gf2XorOpWide> = Vec::new();
    for j in 0..cols {
        let m = 1u128 << j;
        regs.push(m);
        depths.push(0);
        mask_to_reg.insert(m, j);
    }

    let n_words = rows.div_ceil(64);
    let mut col_bits: Vec<Vec<u64>> = vec![vec![0u64; n_words]; cols];
    let mut row_terms: Vec<Vec<usize>> = vec![Vec::new(); rows];
    for (r, &rm) in row_masks.iter().enumerate() {
        let mut m = rm;
        while m != 0 {
            let c = m.trailing_zeros() as usize;
            col_bits[c][r / 64] |= 1u64 << (r % 64);
            row_terms[r].push(c);
            m &= m - 1;
        }
    }
    let mut active_cols: Vec<usize> = (0..cols)
        .filter(|&c| col_bits[c].iter().any(|&w| w != 0))
        .collect();
    let mut rng = SplitMix64::new(seed);

    loop {
        let (mut best_cnt, mut best_pair, mut ties) = (1u32, None, 0u64);
        let n_act = active_cols.len();
        for idx_i in 0..n_act {
            let ci = active_cols[idx_i];
            if max_depth.is_some_and(|md| depths[ci] + 1 >= md) {
                continue;
            }
            let bi = &col_bits[ci];
            for &cj in &active_cols[(idx_i + 1)..n_act] {
                if max_depth.is_some_and(|md| 1 + depths[ci].max(depths[cj]) >= md) {
                    continue;
                }
                let bj = &col_bits[cj];
                let mut cnt = 0u32;
                for w in 0..n_words {
                    cnt += (bi[w] & bj[w]).count_ones();
                }
                if cnt > best_cnt {
                    best_cnt = cnt;
                    best_pair = Some((ci, cj));
                    ties = 1;
                } else if cnt == best_cnt && cnt >= 2 && randomized {
                    ties += 1;
                    if rng.next_u64().is_multiple_of(ties) {
                        best_pair = Some((ci, cj));
                    }
                }
            }
        }
        let Some((a, b)) = best_pair else {
            break;
        };
        let new_d = 1 + depths[a].max(depths[b]);
        let mut affected: Vec<usize> = Vec::with_capacity(best_cnt as usize);
        for w in 0..n_words {
            let mut common = col_bits[a][w] & col_bits[b][w];
            while common != 0 {
                let r = w * 64 + (common.trailing_zeros() as usize);
                if let Some(md) = max_depth {
                    let cap = 1u64 << md.min(62);
                    let mut sum_cost = 1u64 << new_d.min(62);
                    for &t in &row_terms[r] {
                        if t != a && t != b {
                            sum_cost = sum_cost.saturating_add(1u64 << depths[t].min(62));
                        }
                    }
                    if sum_cost <= cap {
                        affected.push(r);
                    }
                } else {
                    affected.push(r);
                }
                common &= common - 1;
            }
        }
        if affected.len() < 2 {
            break;
        }
        let mask = regs[a] ^ regs[b];
        let dst = if let Some(&existing) = mask_to_reg.get(&mask) {
            existing
        } else {
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            let id = regs.len();
            ops.push(Gf2XorOpWide { dst: id, lhs, rhs, mask });
            regs.push(mask);
            depths.push(new_d);
            mask_to_reg.insert(mask, id);
            col_bits.push(vec![0u64; n_words]);
            id
        };
        for r in affected {
            let (w, bit) = (r / 64, 1u64 << (r % 64));
            col_bits[a][w] &= !bit;
            col_bits[b][w] &= !bit;
            col_bits[dst][w] |= bit;
            row_terms[r].retain(|&t| t != a && t != b);
            row_terms[r].push(dst);
        }
        if !active_cols.contains(&dst) {
            active_cols.push(dst);
        }
        active_cols.retain(|&c| col_bits[c].iter().any(|&w| w != 0));
    }

    let mut output_map = Vec::with_capacity(rows);
    for (r, &target_mask) in row_masks.iter().enumerate() {
        let mut terms = std::mem::take(&mut row_terms[r]);
        while terms.len() >= 2 {
            let pop_min = |ts: &mut Vec<usize>, ds: &[usize]| {
                let mut best = 0;
                for k in 1..ts.len() {
                    if (ds[ts[k]], ts[k]) < (ds[ts[best]], ts[best]) {
                        best = k;
                    }
                }
                ts.swap_remove(best)
            };
            let a = pop_min(&mut terms, &depths);
            let b = pop_min(&mut terms, &depths);
            let mask = regs[a] ^ regs[b];
            if mask == 0 {
                continue;
            }
            if let Some(&existing) = mask_to_reg.get(&mask) {
                terms.push(existing);
            } else {
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = regs.len();
                ops.push(Gf2XorOpWide { dst, lhs, rhs, mask });
                regs.push(mask);
                depths.push(1 + depths[lhs].max(depths[rhs]));
                mask_to_reg.insert(mask, dst);
                terms.push(dst);
            }
        }
        output_map.push(Gf2OutputWide {
            target_mask,
            reg: if target_mask == 0 { None } else { terms.pop() },
        });
    }
    let xor_count = ops.len();
    compact_gf2_circuit_wide(&Gf2CircuitWide {
        rows,
        cols,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}

fn build_wide_from_xzl(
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
    let mut emit_xor = |a: usize, b: usize| -> usize {
        let mask = regs[a] ^ regs[b];
        if let Some(&existing) = mask_to_reg.get(&mask) {
            existing
        } else {
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            let dst = regs.len();
            ops.push(Gf2XorOpWide { dst, lhs, rhs, mask });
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
        let mut perm_cur: Vec<usize> =
            perm_rows.iter().map(|&m| cur[m.trailing_zeros() as usize]).collect();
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
        .map(|(r, &target_mask)| Gf2OutputWide { target_mask, reg: Some(cur[r]) })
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

#[allow(clippy::too_many_arguments)]
fn scan_xzl_wide_side(
    arr: &[u128],
    is_col: bool,
    last_move: Option<(bool, usize, usize)>,
    rng: &mut SplitMix64,
    max_gain: &mut i32,
    seen_best: &mut u64,
    cands: &mut Vec<(bool, usize, usize, i32, bool)>,
) {
    const CAP: usize = 32;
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

fn run_xzl_wide_trial(
    n: usize,
    work_rows: &[u128],
    target_rows: &[u128],
    two_sided: bool,
    invert: bool,
    seed: u64,
    best_known: usize,
) -> Option<Gf2CircuitWide> {
    let mut rows = work_rows.to_vec();
    let mut cols_m = if two_sided { transpose_masks_wide(n, &rows) } else { Vec::new() };
    let mut total_wt: u32 = rows.iter().map(|r| r.count_ones()).sum();
    let max_steps = best_known.min((total_wt as usize).saturating_add(n));
    let (mut row_ops, mut col_ops) = (Vec::new(), Vec::new());
    let mut rng = SplitMix64::new(seed);
    let mut last_move: Option<(bool, usize, usize)> = None;
    let mut stall_steps = 0usize;
    let mut cands: Vec<(bool, usize, usize, i32, bool)> = Vec::with_capacity(32);

    while total_wt > n as u32 {
        if row_ops.len() + col_ops.len() >= max_steps {
            return None;
        }
        let (mut max_gain, mut seen_best) = (i32::MIN, 0u64);
        cands.clear();
        scan_xzl_wide_side(&rows, false, last_move, &mut rng, &mut max_gain, &mut seen_best, &mut cands);
        if two_sided {
            scan_xzl_wide_side(&cols_m, true, last_move, &mut rng, &mut max_gain, &mut seen_best, &mut cands);
        }

        let chosen = if max_gain <= 0 && stall_steps >= 4 {
            let mut piv = None;
            for c in 0..n {
                let bit = 1u128 << c;
                let mut r_list: Vec<usize> = (0..n).filter(|&r| (rows[r] & bit) != 0).collect();
                if r_list.len() >= 2 {
                    r_list.sort_unstable_by_key(|&r| rows[r].count_ones());
                    piv = Some((false, r_list[1], r_list[0]));
                    break;
                }
            }
            piv?
        } else if cands.is_empty() {
            return None;
        } else if cands.len() == 1 {
            (cands[0].0, cands[0].1, cands[0].2)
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
                        next_best = next_best.max(cw - w_xor);
                        bonus += if w_xor == 1 { 2 } else { i32::from(cw > w_xor) };
                    }
                    if wk > 1 {
                        next_best = next_best.max(wk - w_xor);
                        bonus += if w_xor == 1 { 2 } else { i32::from(wk > w_xor) };
                    }
                }
                let score = (gain + next_best.max(0), bonus, -cw);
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
            let bit_i = 1u128 << i;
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
                let bit_i = 1u128 << i;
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
        stall_steps = if total_wt < old_total { 0 } else { stall_steps + 1 };
    }
    Some(build_wide_from_xzl(n, target_rows, &col_ops, &rows, &row_ops, invert))
}

/// Synthesizes a wide `GF(2)` XOR circuit (`cols <= 128`, e.g., Whirlpool 64x64 and 128x128).
pub fn synthesize_gf2_wide(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Gf2CircuitWide {
    let rows = matrix.len();
    let (cols, row_masks) = parse_matrix_wide(matrix);
    if rows == 0 || cols == 0 {
        return Gf2CircuitWide {
            rows,
            cols,
            ops: Vec::new(),
            output_map: Vec::new(),
            xor_count: 0,
            proved_optimal: true,
        };
    }
    if let Some(md) = opts.max_depth {
        let cap = 1u128 << md.min(126);
        for (r, &m) in row_masks.iter().enumerate() {
            assert!(
                u128::from(m.count_ones()) <= cap,
                "row {r} has weight {} > 2^{md}: impossible within max_depth={md}",
                m.count_ones()
            );
        }
    }

    let mut best: Option<Gf2CircuitWide> = None;
    let mut best_count = usize::MAX;
    let accept = |cand: Gf2CircuitWide, best_c: &mut Option<Gf2CircuitWide>, best_n: &mut usize| {
        if opts.max_depth.is_none_or(|md| cand.max_depth() <= md) && cand.xor_count < *best_n {
            *best_n = cand.xor_count;
            *best_c = Some(cand);
        }
    };

    let paar_trials = opts.num_trials.clamp(1, 6);
    for t in 0..paar_trials {
        let tseed = opts.seed.wrapping_add((t as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        accept(run_paar_wide(rows, cols, &row_masks, opts.max_depth, t > 0, tseed), &mut best, &mut best_count);
    }
    let can_transpose = opts.try_transpose && rows <= 128 && cols <= 128;
    if can_transpose {
        let tm = transpose_matrix(matrix);
        let (tc, t_masks) = parse_matrix_wide(&tm);
        for t in 0..(paar_trials / 2).max(1) {
            let tseed = (opts.seed ^ 0x55AA_CC33_1177_99EE).wrapping_add((t as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let dual = run_paar_wide(cols, tc, &t_masks, None, t > 0, tseed);
            accept(transpose_gf2_circuit_wide(&dual), &mut best, &mut best_count);
        }
    }
    if opts.max_depth.is_none() && rows == cols {
        if let Some(inv_rows) = invert_gf2_wide(cols, &row_masks) {
            let t_rows = transpose_masks_wide(cols, &row_masks);
            let inv_t_rows = transpose_masks_wide(cols, &inv_rows);
            let xzl_trials = if cols <= 64 { opts.num_trials.clamp(6, 24) } else { opts.num_trials.clamp(2, 6) };
            for t in 0..xzl_trials {
                let tseed = (opts.seed ^ 0xBEEF_CAFE_1234_5678).wrapping_add((t as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                let cand = match t % 6 {
                    0 => run_xzl_wide_trial(cols, &row_masks, &row_masks, false, false, tseed, best_count),
                    1 => run_xzl_wide_trial(cols, &t_rows, &t_rows, false, false, tseed, best_count).map(|c| transpose_gf2_circuit_wide(&c)),
                    2 => run_xzl_wide_trial(cols, &inv_rows, &row_masks, false, true, tseed, best_count),
                    3 => run_xzl_wide_trial(cols, &inv_t_rows, &t_rows, false, true, tseed, best_count).map(|c| transpose_gf2_circuit_wide(&c)),
                    4 => run_xzl_wide_trial(cols, &row_masks, &row_masks, true, false, tseed, best_count),
                    _ => run_xzl_wide_trial(cols, &inv_rows, &row_masks, true, true, tseed, best_count),
                };
                if let Some(c) = cand { accept(c, &mut best, &mut best_count); }
            }
        }
    }

    let mut circuit = best.expect("wide GF(2) synthesis must produce a valid circuit");
    if opts.local_opt {
        circuit = local_rewrite_gf2_circuit_wide(&circuit, opts.max_depth);
        if can_transpose && circuit.xor_count > 0 {
            let dual = local_rewrite_gf2_circuit_wide(&transpose_gf2_circuit_wide(&circuit), None);
            let back = local_rewrite_gf2_circuit_wide(&transpose_gf2_circuit_wide(&dual), opts.max_depth);
            if back.xor_count < circuit.xor_count && opts.max_depth.is_none_or(|md| back.max_depth() <= md) {
                circuit = back;
            }
        }
    }
    circuit
}
