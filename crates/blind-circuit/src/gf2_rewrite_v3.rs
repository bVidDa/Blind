//! Wave 59A `GF(2)` Algebraic Post-Synthesis Circuit Rewriter & v3 Synthesizer (`cols <= 128`).
//!
//! Deterministic (`parallel == sequential` bit-for-bit), zero-float, exact-verified optimizer:
//! 1. **Global Pair-Cancellation & Basis-Swap (DAG Algebraic Cancellation):**
//!    Exact transitive descendant bitsets allow rewiring any gate to ANY non-descendant live pair,
//!    followed by iterative post-order topological sort & compaction.
//! 2. **Internal Window Rip-Up & Exact MITM Replacement (`2->1 .. 5->4`):**
//!    Rips small internal DAG windows anywhere in the circuit and solves boundary outputs via exact
//!    meet-in-the-middle lookup over all non-descendant live wires (`par_eval_indexed`).
//! 3. **Guided Tellegen Ping-Pong & Exact Rank-1 Commutation (XZL Algorithm 2):**
//!    Alternates forward rewriting, mask-reusing Tellegen DAG transposition (`C -> C^T -> C`),
//!    exact rank-1 conjugation `E (I + c r^T) E` reduction, and multi-cone / output-subset LNS.

mod commute;
mod mitm;

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use super::gf2_depth_opt::{
    boost_unconstrained_u64, optimize_gf2_depth_u64, synthesize_depth_bounded_u64,
};
use super::gf2_lns_par::{accept_circuit, is_better_circuit, is_better_wide, par_eval_indexed};
use super::gf2_opt::{compact_gf2_circuit, synthesize_gf2_xor_opt, Gf2SynthOptions};
use super::gf2_wide::{
    compact_gf2_circuit_wide, local_rewrite_gf2_circuit_wide, synthesize_gf2_wide, Gf2CircuitWide,
    Gf2OutputWide, Gf2XorOpWide,
};
use super::gf2_wide_lns::{multi_cone_lns_wide, synthesize_wide_v3_boost};
use super::gf2_xor::{parse_matrix, SplitMix64};
use super::Gf2Circuit;

use commute::{twosided_peel_bp_pool_u64, xzl_commute_search_u64};
use mitm::{multi_cone_lns_v3_u64, window_mitm_pass_u64, window_mitm_pass_wide};

/// Configuration options for Wave 59A post-synthesis GF(2) algebraic rewriting.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Gf2RewriteV3Options {
    pub max_depth: Option<usize>,
    pub seed: u64,
    pub parallel: bool,
    /// Maximum outer Tellegen ping-pong + rewrite rounds.
    pub max_rounds: usize,
    /// Number of deterministic rip-up LNS probes per round (`cols <= 64`).
    pub ripup_probes: usize,
}

impl Default for Gf2RewriteV3Options {
    fn default() -> Self {
        Self {
            max_depth: None,
            seed: 0x59A0_C1FC_0003_2026,
            parallel: true,
            max_rounds: 4,
            ripup_probes: 36,
        }
    }
}

/// Bitset matrix of transitive descendants (`desc[anc]` has bit `v` set iff `v` depends on `anc`).
pub(crate) struct DescBitset {
    words: usize,
    bits: Vec<u64>,
}

impl DescBitset {
    pub(crate) fn build(cols: usize, ops: &[(usize, usize)]) -> Self {
        let total = cols + ops.len();
        let words = total.div_ceil(64).max(1);
        let mut bits = vec![0u64; total * words];
        for v in 0..total {
            bits[v * words + (v / 64)] |= 1u64 << (v % 64);
        }
        for (idx, &(lhs, rhs)) in ops.iter().enumerate().rev() {
            let dst = cols + idx;
            let (dst_off, lhs_off, rhs_off) = (dst * words, lhs * words, rhs * words);
            for w in 0..words {
                let d = bits[dst_off + w];
                bits[lhs_off + w] |= d;
                bits[rhs_off + w] |= d;
            }
        }
        Self { words, bits }
    }

    #[inline]
    pub(crate) fn is_desc(&self, node: usize, anc: usize) -> bool {
        ((self.bits[anc * self.words + (node / 64)] >> (node % 64)) & 1) != 0
    }
}

/// Topologically sorts and compacts an arbitrary acyclic `u128` XOR wire graph.
/// Returns `None` if a cycle is detected.
pub(crate) fn topo_compact_wide(
    rows: usize,
    cols: usize,
    wire_defs: &[Option<(usize, usize)>],
    out_targets: &[u128],
    out_wires: &[Option<usize>],
    proved_optimal: bool,
) -> Option<Gf2CircuitWide> {
    let total = wire_defs.len();
    let mut state = vec![0u8; total];
    let mut order: Vec<usize> = Vec::with_capacity(total);
    let mut dfs: Vec<(usize, bool)> = Vec::new();

    for &ow in out_wires {
        if let Some(w) = ow {
            if state[w] == 0 {
                dfs.push((w, false));
                while let Some((u, expanded)) = dfs.pop() {
                    if expanded {
                        state[u] = 2;
                        if u >= cols {
                            order.push(u);
                        }
                        continue;
                    }
                    if state[u] == 2 {
                        continue;
                    }
                    if state[u] == 1 {
                        return None;
                    }
                    state[u] = 1;
                    dfs.push((u, true));
                    if let Some((a, b)) = wire_defs[u] {
                        for &ch in &[b, a] {
                            if state[ch] == 1 {
                                return None;
                            }
                            if state[ch] == 0 {
                                dfs.push((ch, false));
                            }
                        }
                    }
                }
            }
        }
    }

    let mut remap: Vec<Option<usize>> = vec![None; total];
    let mut regs: Vec<u128> = Vec::with_capacity(cols + order.len());
    let mut mask_to_reg: FxHashMap<u128, usize> = FxHashMap::default();
    let mut ops: Vec<Gf2XorOpWide> = Vec::with_capacity(order.len());

    for (j, slot) in remap.iter_mut().enumerate().take(cols) {
        let m = 1u128 << j;
        *slot = Some(j);
        regs.push(m);
        mask_to_reg.insert(m, j);
    }

    for u in order {
        let (a, b) = wire_defs[u]?;
        remap[u] = match (remap[a], remap[b]) {
            (None, None) => None,
            (Some(r), None) | (None, Some(r)) => Some(r),
            (Some(ra), Some(rb)) if ra == rb => None,
            (Some(ra), Some(rb)) => {
                let mask = regs[ra] ^ regs[rb];
                if mask == 0 {
                    None
                } else if let Some(&ex) = mask_to_reg.get(&mask) {
                    Some(ex)
                } else {
                    let (lhs, rhs) = if ra < rb { (ra, rb) } else { (rb, ra) };
                    let dst = regs.len();
                    ops.push(Gf2XorOpWide {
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

    let output_map: Vec<Gf2OutputWide> = out_targets
        .iter()
        .zip(out_wires)
        .map(|(&target_mask, &ow)| Gf2OutputWide {
            target_mask,
            reg: if target_mask == 0 {
                None
            } else {
                ow.and_then(|w| remap[w])
            },
        })
        .collect();
    let xor_count = ops.len();
    Some(compact_gf2_circuit_wide(&Gf2CircuitWide {
        rows,
        cols,
        ops,
        output_map,
        xor_count,
        proved_optimal,
    }))
}

fn find_non_desc_pair(
    regs: &[u128],
    mask_pos: &FxHashMap<u128, usize>,
    desc: &DescBitset,
    gate_reg: usize,
    forbidden: usize,
    target: u128,
) -> Option<(usize, usize)> {
    for (u, &ru) in regs.iter().enumerate() {
        if u == forbidden || desc.is_desc(u, gate_reg) {
            continue;
        }
        if let Some(&v) = mask_pos.get(&(ru ^ target)) {
            if v != u && v != forbidden && !desc.is_desc(v, gate_reg) {
                return Some(if u < v { (u, v) } else { (v, u) });
            }
        }
    }
    None
}

/// Global acyclic pair-cancellation pass (unified `u128`): eliminates any non-output gate `g`
/// whose consumers can all be rewired to non-descendant live pairs.
pub(crate) fn global_pair_cancel_wide(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
) -> Gf2CircuitWide {
    let mut cur = local_rewrite_gf2_circuit_wide(circuit, max_depth);
    let n = cur.cols;
    let out_targets: Vec<u128> = cur.output_map.iter().map(|o| o.target_mask).collect();

    loop {
        let total = n + cur.ops.len();
        let mut regs = Vec::with_capacity(total);
        let mut mask_pos: FxHashMap<u128, usize> = FxHashMap::default();
        for j in 0..n {
            let m = 1u128 << j;
            regs.push(m);
            mask_pos.insert(m, j);
        }
        for op in &cur.ops {
            regs.push(op.mask);
            mask_pos.entry(op.mask).or_insert(op.dst);
        }
        let op_pairs: Vec<(usize, usize)> = cur.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);

        let mut is_out = vec![false; total];
        let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();
        for &ow in &out_wires {
            if let Some(r) = ow {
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
            if is_out[g_reg] || consumers[g_reg].is_empty() || consumers[g_reg].len() > 6 {
                continue;
            }
            let mut replacements = Vec::with_capacity(consumers[g_reg].len());
            let mut all_ok = true;
            for &h in &consumers[g_reg] {
                if let Some((u, v)) =
                    find_non_desc_pair(&regs, &mask_pos, &desc, n + h, g_reg, cur.ops[h].mask)
                {
                    replacements.push((h, u, v));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                continue;
            }
            let mut wire_defs: Vec<Option<(usize, usize)>> = vec![None; total];
            for (idx, op) in cur.ops.iter().enumerate() {
                wire_defs[n + idx] = Some((op.lhs, op.rhs));
            }
            for &(h, u, v) in &replacements {
                wire_defs[n + h] = Some((u, v));
            }
            if let Some(cand) =
                topo_compact_wide(cur.rows, n, &wire_defs, &out_targets, &out_wires, false)
            {
                if cand.xor_count < cur.xor_count
                    && max_depth.is_none_or(|md| cand.max_depth() <= md)
                {
                    cur = cand;
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }
    cur
}

/// Mask-reusing Tellegen DAG transposition (`u128` wide): greedily pairs existing masks for
/// 0-cost reduction during transposition and supports deterministic seeded dual tree orders.
pub(crate) fn transpose_gf2_guided_wide(circuit: &Gf2CircuitWide, seed: u64) -> Gf2CircuitWide {
    let (m, n) = (circuit.rows, circuit.cols);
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

    let mut rng = SplitMix64::new(seed);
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
            let mut free_pair = None;
            'scan: for p in 0..terms.len() {
                let mp = trans_regs[terms[p]];
                for q in (p + 1)..terms.len() {
                    let x = mp ^ trans_regs[terms[q]];
                    if x == 0 || mask_to_reg.contains_key(&x) {
                        free_pair = Some((p, q));
                        break 'scan;
                    }
                }
            }
            let (a, b) = if let Some((p, q)) = free_pair {
                let b = terms.swap_remove(q);
                let a = terms.swap_remove(p);
                (a, b)
            } else if seed == 0 || terms.len() == 2 {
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
                (a, b)
            } else {
                let p = (rng.next_u64() as usize) % terms.len();
                let a = terms.swap_remove(p);
                let q = (rng.next_u64() as usize) % terms.len();
                let b = terms.swap_remove(q);
                (a, b)
            };

            let mask = trans_regs[a] ^ trans_regs[b];
            if mask == 0 {
                continue;
            }
            if let Some(&existing) = mask_to_reg.get(&mask) {
                terms.push(existing);
            } else {
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = trans_regs.len();
                trans_ops.push(Gf2XorOpWide {
                    dst,
                    lhs,
                    rhs,
                    mask,
                });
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

fn transpose_gf2_guided_u64(circuit: &Gf2Circuit, seed: u64) -> Gf2Circuit {
    transpose_gf2_guided_wide(&Gf2CircuitWide::from_gf2_circuit(circuit), seed)
        .to_gf2_circuit()
        .expect("u64 transposed circuit fits in Gf2Circuit")
}

/// Applies up to `num_swaps` zero-cost neutral basis-swaps (rewiring gates to alternate
/// non-descendant pairs) to escape local minima.
pub(crate) fn neutral_basis_kick_wide(
    circuit: &Gf2CircuitWide,
    seed: u64,
    num_swaps: usize,
) -> Gf2CircuitWide {
    let mut cur = circuit.clone();
    let n = cur.cols;
    let out_targets: Vec<u128> = cur.output_map.iter().map(|o| o.target_mask).collect();
    let mut rng = SplitMix64::new(seed);

    for _ in 0..num_swaps {
        let k = cur.ops.len();
        if k < 4 {
            break;
        }
        let total = n + k;
        let mut regs = Vec::with_capacity(total);
        let mut mask_pos: FxHashMap<u128, usize> = FxHashMap::default();
        for j in 0..n {
            let m = 1u128 << j;
            regs.push(m);
            mask_pos.insert(m, j);
        }
        for op in &cur.ops {
            regs.push(op.mask);
            mask_pos.entry(op.mask).or_insert(op.dst);
        }
        let op_pairs: Vec<(usize, usize)> = cur.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);

        let start = (rng.next_u64() as usize) % k;
        let mut swapped = false;
        for step in 0..k {
            let h = (start + step) % k;
            let op = cur.ops[h];
            let h_reg = n + h;
            let mut alts: Vec<(usize, usize)> = Vec::new();
            for (u, &ru) in regs.iter().enumerate() {
                if desc.is_desc(u, h_reg) {
                    continue;
                }
                if let Some(&v) = mask_pos.get(&(ru ^ op.mask)) {
                    if u < v && !desc.is_desc(v, h_reg) && (u, v) != (op.lhs, op.rhs) {
                        alts.push((u, v));
                    }
                }
            }
            if alts.is_empty() {
                continue;
            }
            let (u, v) = alts[(rng.next_u64() as usize) % alts.len()];
            let mut wire_defs: Vec<Option<(usize, usize)>> = vec![None; total];
            for (idx, o) in cur.ops.iter().enumerate() {
                wire_defs[n + idx] = Some((o.lhs, o.rhs));
            }
            wire_defs[h_reg] = Some((u, v));
            let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();
            if let Some(cand) =
                topo_compact_wide(cur.rows, n, &wire_defs, &out_targets, &out_wires, false)
            {
                if cand.xor_count <= cur.xor_count {
                    cur = cand;
                    swapped = true;
                    break;
                }
            }
        }
        if !swapped {
            break;
        }
    }
    cur
}

/// Wave 59A Post-Synthesis GF(2) Algebraic Rewrite Optimizer (`u64`, `cols <= 64`).
pub fn optimize_gf2_circuit_v3(circuit: &Gf2Circuit, opts: Gf2RewriteV3Options) -> Gf2Circuit {
    if circuit.cols == 0 || circuit.xor_count <= 2 {
        return compact_gf2_circuit(circuit);
    }
    if let Some(md) = opts.max_depth {
        return optimize_gf2_depth_u64(circuit, md, opts);
    }
    let mut best = window_mitm_pass_u64(circuit, opts.max_depth, opts.parallel);
    let can_transpose = best.rows <= 64 && best.cols <= 64 && best.rows > 0;

    for round in 0..opts.max_rounds {
        let before = best.xor_count;
        let rseed = opts
            .seed
            .wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));

        if can_transpose && best.xor_count > best.rows {
            let n_dual = if opts.max_depth.is_none() { 4 } else { 1 };
            let duals = par_eval_indexed(n_dual, opts.parallel && n_dual >= 2, |di| {
                let dseed = if di == 0 {
                    0
                } else {
                    rseed ^ (0xD1B5_4A32_D192_ED03u64.wrapping_mul(di as u64))
                };
                let dual = transpose_gf2_guided_u64(&best, dseed);
                let dual_opt = window_mitm_pass_u64(&dual, None, false);
                let back = transpose_gf2_guided_u64(&dual_opt, 0);
                window_mitm_pass_u64(&back, opts.max_depth, false)
            });
            for c in duals {
                if opts.max_depth.is_none_or(|md| c.max_depth() <= md)
                    && is_better_circuit(&c, &best)
                {
                    best = c;
                }
            }
        }

        if opts.max_depth.is_none() && best.xor_count > best.rows {
            let best_w = Gf2CircuitWide::from_gf2_circuit(&best);
            let kicks = par_eval_indexed(4, opts.parallel, |ki| {
                let kseed = rseed ^ (0xBF58_476D_1CE4_E5B9u64.wrapping_mul((ki + 1) as u64));
                let kicked = neutral_basis_kick_wide(&best_w, kseed, 2 + (ki % 3))
                    .to_gf2_circuit()
                    .expect("fits in u64");
                let mut opt = window_mitm_pass_u64(&kicked, None, false);
                if can_transpose {
                    let dual =
                        window_mitm_pass_u64(&transpose_gf2_guided_u64(&opt, 0), None, false);
                    let back =
                        window_mitm_pass_u64(&transpose_gf2_guided_u64(&dual, 0), None, false);
                    if is_better_circuit(&back, &opt) {
                        opt = back;
                    }
                }
                opt
            });
            for c in kicks {
                if is_better_circuit(&c, &best) {
                    best = c;
                }
            }
        }

        if opts.max_depth.is_none() && opts.ripup_probes > 0 && best.cols >= 12 {
            let c1 =
                multi_cone_lns_v3_u64(&best, rseed ^ 0x1234_ABCD, opts.ripup_probes, opts.parallel);
            if is_better_circuit(&c1, &best) {
                best = c1;
            }
            if can_transpose {
                let dual = transpose_gf2_guided_u64(&best, 0);
                let d1 = multi_cone_lns_v3_u64(
                    &dual,
                    rseed ^ 0xFEDC_5678,
                    opts.ripup_probes,
                    opts.parallel,
                );
                if d1.xor_count < dual.xor_count {
                    let back = window_mitm_pass_u64(
                        &transpose_gf2_guided_u64(&d1, 0),
                        None,
                        opts.parallel,
                    );
                    if is_better_circuit(&back, &best) {
                        best = back;
                    }
                }
            }
        }

        if best.xor_count == before && round >= 1 {
            break;
        }
    }
    best
}

/// Wave 59A Post-Synthesis GF(2) Algebraic Rewrite Optimizer (`u128` wide, `cols <= 128`).
pub fn optimize_gf2_wide_v3(circuit: &Gf2CircuitWide, opts: Gf2RewriteV3Options) -> Gf2CircuitWide {
    if circuit.cols == 0 || circuit.xor_count <= 2 {
        return compact_gf2_circuit_wide(circuit);
    }
    if circuit.cols <= 64 && circuit.rows <= 64 && circuit.xor_count <= 240 {
        if let Some(narrow) = circuit.to_gf2_circuit() {
            return Gf2CircuitWide::from_gf2_circuit(&optimize_gf2_circuit_v3(&narrow, opts));
        }
    }

    let mut best = window_mitm_pass_wide(circuit, opts.max_depth, opts.parallel);
    let can_transpose = best.rows <= 128 && best.cols <= 128 && best.rows > 0;

    for round in 0..opts.max_rounds.min(3) {
        let before = best.xor_count;
        let rseed = opts
            .seed
            .wrapping_add((round as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        if can_transpose && best.xor_count > best.rows {
            let n_dual = if opts.max_depth.is_none() { 4 } else { 1 };
            let duals = par_eval_indexed(n_dual, opts.parallel && n_dual >= 2, |di| {
                let dseed = if di == 0 {
                    0
                } else {
                    rseed ^ (0xD1B5_4A32_D192_ED03u64.wrapping_mul(di as u64))
                };
                let dual = transpose_gf2_guided_wide(&best, dseed);
                let dual_opt = window_mitm_pass_wide(&dual, None, false);
                let back = transpose_gf2_guided_wide(&dual_opt, 0);
                window_mitm_pass_wide(&back, opts.max_depth, false)
            });
            for c in duals {
                if opts.max_depth.is_none_or(|md| c.max_depth() <= md) && is_better_wide(&c, &best)
                {
                    best = c;
                }
            }
        }
        if opts.ripup_probes > 0 && best.cols >= 16 {
            let c1 = multi_cone_lns_wide(
                &best,
                opts.max_depth,
                rseed ^ 0x1234_ABCD,
                opts.ripup_probes,
                opts.parallel,
            );
            if opts.max_depth.is_none_or(|md| c1.max_depth() <= md) && is_better_wide(&c1, &best) {
                best = window_mitm_pass_wide(&c1, opts.max_depth, opts.parallel);
            }
        }
        if best.xor_count == before {
            break;
        }
    }
    best
}

fn split_connected_components(matrix: &[Vec<u8>]) -> Option<Vec<(Vec<usize>, Vec<usize>)>> {
    let rows = matrix.len();
    let cols = matrix.first().map_or(0, Vec::len);
    if rows <= 1 || cols <= 1 {
        return None;
    }
    let mut row_seen = vec![false; rows];
    let mut col_seen = vec![false; cols];
    let mut comps: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();

    for r0 in 0..rows {
        if row_seen[r0] {
            continue;
        }
        let (mut comp_r, mut comp_c) = (Vec::new(), Vec::new());
        let (mut q_r, mut q_c) = (vec![r0], Vec::new());
        row_seen[r0] = true;
        while !q_r.is_empty() || !q_c.is_empty() {
            while let Some(r) = q_r.pop() {
                comp_r.push(r);
                for (c, &b) in matrix[r].iter().enumerate() {
                    if b == 1 && !col_seen[c] {
                        col_seen[c] = true;
                        q_c.push(c);
                    }
                }
            }
            while let Some(c) = q_c.pop() {
                comp_c.push(c);
                for (r, row) in matrix.iter().enumerate() {
                    if row[c] == 1 && !row_seen[r] {
                        row_seen[r] = true;
                        q_r.push(r);
                    }
                }
            }
        }
        comp_r.sort_unstable();
        comp_c.sort_unstable();
        if !comp_c.is_empty() {
            comps.push((comp_r, comp_c));
        }
    }
    (comps.len() > 1).then_some(comps)
}

/// Wave 59A End-to-End `GF(2)` XOR Circuit Synthesizer v3 (`cols <= 128`).
pub fn synthesize_gf2_v3(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Gf2CircuitWide {
    let rows = matrix.len();
    let cols = matrix.first().map_or(0, Vec::len);
    assert!(
        cols <= 128,
        "synthesize_gf2_v3 supports at most 128 columns (got {cols})"
    );
    if rows == 0 || cols == 0 {
        return synthesize_gf2_wide(matrix, opts);
    }

    // 1. Exact connected-component decomposition with identical-submatrix deduplication
    //    (e.g. Camellia 64x64 = 8 identical 8x8 blocks; ARIA 128x128 = 8 identical 16x16 blocks).
    if let Some(comps) = split_connected_components(matrix) {
        let mut unique_mats: Vec<Vec<Vec<u8>>> = Vec::new();
        let mut comp_to_unique: Vec<usize> = Vec::with_capacity(comps.len());
        let mut mat_map: FxHashMap<Vec<Vec<u8>>, usize> = FxHashMap::default();
        for (comp_r, comp_c) in &comps {
            let sub_mat: Vec<Vec<u8>> = comp_r
                .iter()
                .map(|&r| comp_c.iter().map(|&c| matrix[r][c]).collect())
                .collect();
            let uid = if let Some(&id) = mat_map.get(&sub_mat) {
                id
            } else {
                let id = unique_mats.len();
                mat_map.insert(sub_mat.clone(), id);
                unique_mats.push(sub_mat);
                id
            };
            comp_to_unique.push(uid);
        }

        let unique_circuits: Vec<Gf2CircuitWide> = if unique_mats.len() == 1 {
            vec![synthesize_gf2_v3(&unique_mats[0], opts)]
        } else {
            par_eval_indexed(unique_mats.len(), opts.parallel, |ui| {
                let sub_opts = Gf2SynthOptions {
                    seed: opts
                        .seed
                        .wrapping_add((ui as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    parallel: false,
                    ..opts
                };
                synthesize_gf2_v3(&unique_mats[ui], sub_opts)
            })
        };

        let mut ops: Vec<Gf2XorOpWide> = Vec::new();
        let mut regs: Vec<u128> = (0..cols).map(|j| 1u128 << j).collect();
        let mut out_regs: Vec<Option<usize>> = vec![None; rows];
        let mut all_optimal = true;

        for ((comp_r, comp_c), &uid) in comps.iter().zip(&comp_to_unique) {
            let sub = &unique_circuits[uid];
            all_optimal &= sub.proved_optimal;
            let mut local_map: Vec<usize> = Vec::with_capacity(comp_c.len() + sub.ops.len());
            for &c in comp_c {
                local_map.push(c);
            }
            for op in &sub.ops {
                let (a, b) = (local_map[op.lhs], local_map[op.rhs]);
                let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
                let dst = regs.len();
                let mask = regs[lhs] ^ regs[rhs];
                ops.push(Gf2XorOpWide {
                    dst,
                    lhs,
                    rhs,
                    mask,
                });
                regs.push(mask);
                local_map.push(dst);
            }
            for (&orig_r, o) in comp_r.iter().zip(&sub.output_map) {
                out_regs[orig_r] = o.reg.map(|lr| local_map[lr]);
            }
        }

        let output_map: Vec<Gf2OutputWide> = matrix
            .iter()
            .enumerate()
            .map(|(r, row)| {
                let mut target_mask = 0u128;
                for (c, &b) in row.iter().enumerate() {
                    if b == 1 {
                        target_mask |= 1u128 << c;
                    }
                }
                Gf2OutputWide {
                    target_mask,
                    reg: if target_mask == 0 { None } else { out_regs[r] },
                }
            })
            .collect();
        let xor_count = ops.len();
        return compact_gf2_circuit_wide(&Gf2CircuitWide {
            rows,
            cols,
            ops,
            output_map,
            xor_count,
            proved_optimal: all_optimal,
        });
    }

    // 2. Narrow u64 path (cols <= 48, e.g. AES 32x32, ARIA 16x16 slices, Camellia 8x8 slices):
    //    Combines Two-Sided Peel (E_row * M * E_col) + BP pool, XZL Algorithm 2 commutation,
    //    and baseline BP/exact synthesis, then optimizes the diverse top-K pool in parallel.
    if cols <= 48 {
        if rows <= 8 && cols <= 8 {
            let exact_c = synthesize_gf2_xor_opt(matrix, opts);
            if exact_c.proved_optimal || !opts.local_opt {
                return Gf2CircuitWide::from_gf2_circuit(&exact_c);
            }
            let opt = optimize_gf2_circuit_v3(
                &exact_c,
                Gf2RewriteV3Options {
                    max_depth: opts.max_depth,
                    seed: opts.seed ^ 0x59A0_0008,
                    parallel: opts.parallel,
                    max_rounds: 3,
                    ripup_probes: 24,
                },
            );
            return Gf2CircuitWide::from_gf2_circuit(&opt);
        }
        let mut best_opt: Option<Gf2Circuit> = None;
        let mut best_n = usize::MAX;

        if opts.max_depth.is_none() && rows == cols && cols >= 12 && opts.local_opt {
            let (_, row_masks) = parse_matrix(matrix);
            let bw = if opts.num_trials >= 24 { 128 } else { 48 };
            let max_steps = if cols >= 24 { 56 } else { (cols * 3) / 2 };
            let top_k = if opts.num_trials >= 24 { 16 } else { 4 };
            let bseed = opts.seed ^ 0x1234_5678_9ABC_8987;
            let mut pool = twosided_peel_bp_pool_u64(
                cols,
                &row_masks,
                bw,
                4,
                max_steps,
                top_k,
                bseed,
                opts.parallel,
            );
            if let Some(c_xzl) = xzl_commute_search_u64(
                cols,
                &row_masks,
                opts.num_trials.clamp(16, 48),
                opts.seed,
                opts.parallel,
            ) {
                pool.push(c_xzl);
            }
            if pool.is_empty() || cols < 24 {
                let base_fast = synthesize_gf2_xor_opt(
                    matrix,
                    Gf2SynthOptions {
                        num_trials: opts.num_trials.clamp(4, 16),
                        local_opt: false,
                        ..opts
                    },
                );
                if base_fast.proved_optimal {
                    return Gf2CircuitWide::from_gf2_circuit(&base_fast);
                }
                pool.push(base_fast);
            }

            let opt_pool = par_eval_indexed(pool.len(), opts.parallel && pool.len() >= 2, |pi| {
                optimize_gf2_circuit_v3(
                    &pool[pi],
                    Gf2RewriteV3Options {
                        max_depth: None,
                        seed: opts
                            .seed
                            .wrapping_add(((pi + 1) as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9)),
                        parallel: false,
                        max_rounds: 4,
                        ripup_probes: if cols >= 24 { 48 } else { 20 },
                    },
                )
            });
            for c in opt_pool {
                accept_circuit(c, None, &mut best_opt, &mut best_n);
            }
            if let Some(best) = best_opt {
                let boosted =
                    boost_unconstrained_u64(&best, opts.seed ^ 0x59A0_B005, opts.parallel);
                return Gf2CircuitWide::from_gf2_circuit(&boosted);
            }
        }

        if let Some(md) = opts.max_depth {
            if opts.local_opt && cols >= 12 {
                let (_, row_masks) = parse_matrix(matrix);
                let mut seeds = if rows == cols {
                    let (bw, tk) = if md >= 5 { (128, 16) } else { (64, 8) };
                    twosided_peel_bp_pool_u64(
                        cols,
                        &row_masks,
                        bw,
                        4,
                        56,
                        tk,
                        opts.seed ^ 0x1234_5678_9ABC_8987,
                        opts.parallel,
                    )
                } else {
                    Vec::new()
                };
                if rows == cols {
                    if let Some(cx) =
                        xzl_commute_search_u64(cols, &row_masks, 24, opts.seed, opts.parallel)
                    {
                        seeds.push(cx);
                    }
                }
                if let Some(best_d) = synthesize_depth_bounded_u64(matrix, opts, md, &seeds) {
                    return Gf2CircuitWide::from_gf2_circuit(&best_d);
                }
            }
        }

        let base = synthesize_gf2_xor_opt(matrix, opts);
        let proved = base.proved_optimal;
        if proved || !opts.local_opt {
            return Gf2CircuitWide::from_gf2_circuit(&base);
        }
        let best = optimize_gf2_circuit_v3(
            &base,
            Gf2RewriteV3Options {
                max_depth: opts.max_depth,
                seed: opts.seed ^ 0x59A0_0001_0002_0003,
                parallel: opts.parallel,
                max_rounds: 3,
                ripup_probes: if cols >= 24 { 32 } else { 20 },
            },
        );
        return Gf2CircuitWide::from_gf2_circuit(&best);
    }

    // 3. Wide u128 path (49 <= cols <= 128, e.g. Whirlpool 64x64, Khazad 64x64, ARIA 128x128).
    let base_wide = synthesize_gf2_wide(matrix, opts);
    if !opts.local_opt {
        return base_wide;
    }
    synthesize_wide_v3_boost(matrix, base_wide, opts)
}
