//! Exact Kraft-Frontier Tree-Height Reduction (`rebalance_circuit_to_depth`) for `cols <= 64`.
//!
//! Given ANY valid `Gf2Circuit` (e.g. a compact unconstrained 91-XOR AES MixColumns or 96-XOR
//! AES InvMixColumns circuit) and any feasible `max_depth`, expands ONLY over-depth outputs
//! backwards along their highest-depth gates (cancelling duplicate wires mod 2) until each
//! over-depth output has a Kraft-feasible frontier `sum_{w in F} 2^{asap[w]} <= 2^{max_depth}`,
//! then rebuilds all frontiers jointly via Kraft-feasible Paar CSE + free-mask reuse + Huffman
//! min-depth pairing and compacts away dead over-depth gates.

use rustc_hash::FxHashMap;

use super::super::gf2_opt::compact_gf2_circuit;
use super::super::gf2_xor::SplitMix64;
use super::super::{Gf2Circuit, Gf2Output, Gf2XorOp};
use super::compute_asap_alap;

fn emit_rebal_gate(
    regs: &mut Vec<u64>,
    depths: &mut Vec<usize>,
    mask_best: &mut FxHashMap<u64, (usize, usize)>,
    ops: &mut Vec<Gf2XorOp>,
    a: usize,
    b: usize,
) -> usize {
    let mask = regs[a] ^ regs[b];
    let nd = 1 + depths[a].max(depths[b]);
    if let Some(&(ex, ed)) = mask_best.get(&mask) {
        if ed <= nd {
            return ex;
        }
    }
    let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
    let dst = regs.len();
    ops.push(Gf2XorOp {
        dst,
        lhs,
        rhs,
        mask,
    });
    regs.push(mask);
    depths.push(nd);
    mask_best
        .entry(mask)
        .and_modify(|e| {
            if nd < e.1 {
                *e = (dst, nd);
            }
        })
        .or_insert((dst, nd));
    dst
}

#[inline]
fn toggle_wire(frontier: &mut Vec<usize>, w: usize) {
    if let Some(pos) = frontier.iter().position(|&x| x == w) {
        frontier.swap_remove(pos);
    } else {
        frontier.push(w);
    }
}

/// Rebalances ANY `Gf2Circuit` to strictly satisfy `max_depth() <= max_depth` in `< 1 ms`
/// via exact mod-2 Kraft-frontier expansion + joint Kraft-feasible Paar CSE + Huffman pairing.
pub(crate) fn rebalance_circuit_to_depth(
    circuit: &Gf2Circuit,
    max_depth: usize,
    seed: u64,
) -> Option<Gf2Circuit> {
    if circuit.max_depth() <= max_depth {
        return Some(circuit.clone());
    }
    let cap = 1u64 << max_depth.min(62);
    if circuit
        .output_map
        .iter()
        .any(|o| (o.target_mask.count_ones() as u64) > cap)
    {
        return None;
    }
    let n = circuit.cols;
    let (asap, _) = compute_asap_alap(circuit, max_depth);

    // 1. Copy all gates with `asap <= max_depth` into the working circuit.
    let mut old_to_new: Vec<Option<usize>> = vec![None; n + circuit.ops.len()];
    let mut regs: Vec<u64> = Vec::with_capacity(n + circuit.ops.len() + 64);
    let mut depths: Vec<usize> = Vec::with_capacity(n + circuit.ops.len() + 64);
    let mut mask_best: FxHashMap<u64, (usize, usize)> = FxHashMap::default();
    let mut ops: Vec<Gf2XorOp> = Vec::with_capacity(circuit.ops.len() + 64);
    for (j, slot) in old_to_new.iter_mut().enumerate().take(n) {
        let m = 1u64 << j;
        *slot = Some(j);
        regs.push(m);
        depths.push(0);
        mask_best.insert(m, (j, 0));
    }
    for op in &circuit.ops {
        if asap[op.dst] <= max_depth {
            if let (Some(na), Some(nb)) = (old_to_new[op.lhs], old_to_new[op.rhs]) {
                let dst = emit_rebal_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, na, nb);
                old_to_new[op.dst] = Some(dst);
            }
        }
    }

    // 2. For every over-depth output, expand backwards mod 2 until Kraft sum <= 2^max_depth.
    let mut rng = SplitMix64::new(seed);
    let mut out_regs: Vec<Option<usize>> = vec![None; circuit.rows];
    let mut frontiers: Vec<(usize, Vec<usize>)> = Vec::new();

    for (r, out) in circuit.output_map.iter().enumerate() {
        let Some(orig_r) = out.reg else {
            continue;
        };
        if asap[orig_r] <= max_depth {
            out_regs[r] = old_to_new[orig_r];
            continue;
        }
        let mut f = vec![orig_r];
        loop {
            let mut ksum = 0u64;
            let mut max_d = 0usize;
            for &w in &f {
                ksum = ksum.saturating_add(1u64 << asap[w].min(62));
                if asap[w] > max_d {
                    max_d = asap[w];
                }
            }
            if ksum <= cap && max_d <= max_depth {
                break;
            }
            // Pick a highest-depth gate in `f` (seeded tie-break among equal-depth gates).
            let mut pick_idx = None;
            let mut ties = 0u64;
            for (idx, &w) in f.iter().enumerate() {
                if w >= n && asap[w] == max_d {
                    ties += 1;
                    if pick_idx.is_none() || (seed != 0 && rng.next_u64().is_multiple_of(ties)) {
                        pick_idx = Some(idx);
                    }
                }
            }
            let idx = pick_idx?;
            let w = f.swap_remove(idx);
            let op = circuit.ops[w - n];
            toggle_wire(&mut f, op.lhs);
            toggle_wire(&mut f, op.rhs);
        }
        // Map every frontier wire to its new register index (guaranteed `asap <= max_depth`).
        let mut mapped: Vec<usize> = Vec::with_capacity(f.len());
        for w in f {
            mapped.push(old_to_new[w]?);
        }
        frontiers.push((r, mapped));
    }

    // 3. Joint Kraft-feasible Paar CSE across all over-depth frontiers (sharing new subtrees!).
    for _ in 0..96 {
        let mut pair_cnt: FxHashMap<(usize, usize), u32> = FxHashMap::default();
        for (_, ts) in &frontiers {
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
                    let mut sc = add_c;
                    for &t in ts {
                        if t != u && t != v {
                            sc = sc.saturating_add(1u64 << depths[t].min(62));
                        }
                    }
                    if sc <= cap {
                        let key = if u < v { (u, v) } else { (v, u) };
                        *pair_cnt.entry(key).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut best_cnt = 1u32;
        let mut best_pairs: Vec<(usize, usize)> = Vec::new();
        for ((u, v), cnt) in pair_cnt {
            if cnt > best_cnt {
                best_cnt = cnt;
                best_pairs.clear();
                best_pairs.push((u, v));
            } else if cnt == best_cnt && cnt >= 2 {
                best_pairs.push((u, v));
            }
        }
        if best_pairs.is_empty() {
            break;
        }
        best_pairs.sort_unstable();
        let (u, v) = best_pairs[(rng.next_u64() as usize) % best_pairs.len()];
        let dst = emit_rebal_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, u, v);
        let add_c = 1u64 << depths[dst].min(62);
        for (_, ts) in &mut frontiers {
            if ts.contains(&u) && ts.contains(&v) {
                let mut sc = add_c;
                for &t in ts.iter() {
                    if t != u && t != v {
                        sc = sc.saturating_add(1u64 << depths[t].min(62));
                    }
                }
                if sc <= cap {
                    ts.retain(|&t| t != u && t != v);
                    ts.push(dst);
                }
            }
        }
    }

    // 4. Complete each frontier via free-mask reuse + Huffman min-depth pairing.
    for (r, mut ts) in frontiers {
        let tm = circuit.output_map[r].target_mask;
        if let Some(&(ex, ed)) = mask_best.get(&tm) {
            if ed <= max_depth {
                out_regs[r] = Some(ex);
                continue;
            }
        }
        while ts.len() >= 2 {
            let mut free = None;
            'scan: for p in 0..ts.len() {
                for q in (p + 1)..ts.len() {
                    let x = regs[ts[p]] ^ regs[ts[q]];
                    let pd = 1 + depths[ts[p]].max(depths[ts[q]]);
                    if x == 0 || mask_best.get(&x).is_some_and(|&(_, ed)| ed <= pd) {
                        free = Some((p, q));
                        break 'scan;
                    }
                }
            }
            let (a, b) = if let Some((p, q)) = free {
                let b = ts.swap_remove(q);
                let a = ts.swap_remove(p);
                (a, b)
            } else {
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
                (a, b)
            };
            if regs[a] == regs[b] {
                continue;
            }
            let dst = emit_rebal_gate(&mut regs, &mut depths, &mut mask_best, &mut ops, a, b);
            ts.push(dst);
        }
        out_regs[r] = ts.pop();
    }

    let output_map = circuit
        .output_map
        .iter()
        .enumerate()
        .map(|(r, o)| Gf2Output {
            target_mask: o.target_mask,
            reg: if o.target_mask == 0 {
                None
            } else {
                out_regs[r]
            },
        })
        .collect();
    let xor_count = ops.len();
    let res = compact_gf2_circuit(&Gf2Circuit {
        rows: circuit.rows,
        cols: circuit.cols,
        ops,
        output_map,
        xor_count,
        proved_optimal: false,
    });
    (res.max_depth() <= max_depth).then_some(res)
}

/// Depth-preserving Tellegen DAG transposition (`rows, cols <= 64`).
pub(crate) fn transpose_gf2_depth_aware(circuit: &Gf2Circuit, seed: u64) -> Gf2Circuit {
    let (m, n) = (circuit.rows, circuit.cols);
    let total_nodes = n + circuit.ops.len();
    let mut incoming: Vec<Vec<usize>> = vec![Vec::new(); total_nodes];
    for (r, out) in circuit.output_map.iter().enumerate() {
        if let Some(reg) = out.reg {
            incoming[reg].push(r);
        }
    }
    let mut trans_regs: Vec<u64> = Vec::with_capacity(m + circuit.ops.len() + 16);
    let mut trans_depth: Vec<usize> = Vec::with_capacity(m + circuit.ops.len() + 16);
    let mut mask_best: FxHashMap<u64, (usize, usize)> = FxHashMap::default();
    for r in 0..m {
        let mask = 1u64 << r;
        trans_regs.push(mask);
        trans_depth.push(0);
        mask_best.insert(mask, (r, 0));
    }
    let mut rng = SplitMix64::new(seed);
    let mut trans_ops: Vec<Gf2XorOp> = Vec::with_capacity(circuit.ops.len());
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
            let mut free_pair: Option<(usize, usize, usize)> = None;
            for p in 0..terms.len() {
                let (mp, dp) = (trans_regs[terms[p]], trans_depth[terms[p]]);
                for q in (p + 1)..terms.len() {
                    let x = mp ^ trans_regs[terms[q]];
                    let pair_d = 1 + dp.max(trans_depth[terms[q]]);
                    if x == 0 {
                        free_pair = Some((p, q, 0));
                        break;
                    }
                    if let Some(&(_, ed)) = mask_best.get(&x) {
                        if ed <= pair_d && free_pair.is_none_or(|fp| ed < fp.2) {
                            free_pair = Some((p, q, ed));
                        }
                    }
                }
            }
            let (a, b) = if let Some((p, q, _)) = free_pair {
                let b = terms.swap_remove(q);
                let a = terms.swap_remove(p);
                (a, b)
            } else {
                let mut pop_min = |ts: &mut Vec<usize>| {
                    let mut best = 0;
                    let mut ties = 1u64;
                    for k in 1..ts.len() {
                        let (dk, db) = (trans_depth[ts[k]], trans_depth[ts[best]]);
                        if dk < db {
                            best = k;
                            ties = 1;
                        } else if dk == db {
                            ties += 1;
                            if (seed != 0 && rng.next_u64().is_multiple_of(ties))
                                || (seed == 0 && ts[k] < ts[best])
                            {
                                best = k;
                            }
                        }
                    }
                    ts.swap_remove(best)
                };
                let a = pop_min(&mut terms);
                let b = pop_min(&mut terms);
                (a, b)
            };
            let mask = trans_regs[a] ^ trans_regs[b];
            if mask == 0 {
                continue;
            }
            let new_d = 1 + trans_depth[a].max(trans_depth[b]);
            if let Some(&(ex, ed)) = mask_best.get(&mask) {
                if ed <= new_d {
                    terms.push(ex);
                    continue;
                }
            }
            let (lhs, rhs) = if a < b { (a, b) } else { (b, a) };
            let dst = trans_regs.len();
            trans_ops.push(Gf2XorOp {
                dst,
                lhs,
                rhs,
                mask,
            });
            trans_regs.push(mask);
            trans_depth.push(new_d);
            mask_best
                .entry(mask)
                .and_modify(|e| {
                    if new_d < e.1 {
                        *e = (dst, new_d);
                    }
                })
                .or_insert((dst, new_d));
            terms.push(dst);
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
            let mut target_mask = 0u64;
            for (r, out) in circuit.output_map.iter().enumerate() {
                if ((out.target_mask >> j) & 1) == 1 {
                    target_mask |= 1u64 << r;
                }
            }
            Gf2Output {
                target_mask,
                reg: if target_mask == 0 { None } else { reg },
            }
        })
        .collect();
    let xor_count = trans_ops.len();
    compact_gf2_circuit(&Gf2Circuit {
        rows: n,
        cols: m,
        ops: trans_ops,
        output_map,
        xor_count,
        proved_optimal: false,
    })
}
