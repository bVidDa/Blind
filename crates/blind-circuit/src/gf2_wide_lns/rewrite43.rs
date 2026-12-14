//! Full-circuit algebraic u128-mask 4->3, 2->1, and 4-leaf 3->2/3->1 rewriter.

use rustc_hash::FxHashMap;

use super::super::gf2_wide::Gf2CircuitWide;

/// Linear-time full-circuit `4->3` shared-pair fanout-1 chain rewrite for wide `u128` circuits:
/// scans ALL fanout-1 chains `(p, h)` (`h = (a ^ b) ^ s`, without the 28-chain cap of `mitm.rs`)
/// and replaces any two chains sharing a non-descendant leaf pair `(u, v)` with 3 gates (`-1` XOR),
/// or reuses an already-existing non-descendant mask `regs[u] ^ regs[v]` (`-1` or `-2` XORs!).
pub(crate) fn wide_4_to_3_pass(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
) -> Gf2CircuitWide {
    use super::super::gf2_rewrite_v3::{global_pair_cancel_wide, topo_compact_wide, DescBitset};
    let mut cur = global_pair_cancel_wide(circuit, max_depth);
    let n = cur.cols;
    let out_targets: Vec<u128> = cur.output_map.iter().map(|o| o.target_mask).collect();

    for _ in 0..64 {
        let k = cur.ops.len();
        let total = n + k;
        let mut regs: Vec<u128> = Vec::with_capacity(total);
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
        for o in &cur.output_map {
            if let Some(r) = o.reg {
                is_out[r] = true;
            }
        }
        let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); total];
        for (idx, &(a, b)) in op_pairs.iter().enumerate() {
            consumers[a].push(idx);
            consumers[b].push(idx);
        }

        // Collect all fanout-1 chains: `(p, h, leaves = [a, b, s])`.
        let mut chains: Vec<(usize, usize, [usize; 3])> = Vec::new();
        for g in 0..k {
            let gr = n + g;
            if !is_out[gr] && consumers[gr].len() == 1 {
                let h = consumers[gr][0];
                let (ha, hb) = op_pairs[h];
                let s = if ha == gr { hb } else { ha };
                let (pa, pb) = op_pairs[g];
                chains.push((g, h, [pa, pb, s]));
            }
        }
        let out_wires: Vec<Option<usize>> = cur.output_map.iter().map(|o| o.reg).collect();
        let mut improved = false;

        // 1. Direct 2->1 reuse: if `regs[pa]^regs[s]` or `regs[pb]^regs[s]` already exists!
        'direct: for &(_, h, [pa, pb, s]) in &chains {
            let hr = n + h;
            for (keep_leaf, x1, x2) in [(pa, pb, s), (pb, pa, s)] {
                let want = regs[x1] ^ regs[x2];
                if let Some(&w) = mask_pos.get(&want) {
                    if w != keep_leaf && !desc.is_desc(w, hr) && !desc.is_desc(keep_leaf, hr) {
                        let mut wd: Vec<Option<(usize, usize)>> = vec![None; total];
                        for (idx, &(a, b)) in op_pairs.iter().enumerate() {
                            wd[n + idx] = Some((a, b));
                        }
                        wd[hr] = Some((keep_leaf, w));
                        if let Some(cand) =
                            topo_compact_wide(cur.rows, n, &wd, &out_targets, &out_wires, false)
                        {
                            if cand.xor_count < cur.xor_count
                                && max_depth.is_none_or(|md| cand.max_depth() <= md)
                            {
                                cur = global_pair_cancel_wide(&cand, max_depth);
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

        // 1b. 4-leaf fanout-1 subtree `3->1` & `3->2` direct mask reuse (`h = l0 ^ l1 ^ l2 ^ l3`).
        'direct4: for &(g, h, [pa, pb, s]) in &chains {
            let hr = n + h;
            let leaves4 = if pa >= n && !is_out[pa] && consumers[pa].len() == 1 {
                let (qa, qb) = op_pairs[pa - n];
                Some([qa, qb, pb, s])
            } else if pb >= n && !is_out[pb] && consumers[pb].len() == 1 {
                let (qa, qb) = op_pairs[pb - n];
                Some([pa, qa, qb, s])
            } else if s >= n && !is_out[s] && consumers[s].len() == 1 {
                let (qa, qb) = op_pairs[s - n];
                Some([pa, pb, qa, qb])
            } else {
                None
            };
            let Some([l0, l1, l2, l3]) = leaves4 else {
                continue;
            };
            // Check 3-leaf sum already exists (`3->1`, saves 2 XORs).
            for (rem, a, b, c) in [
                (l0, l1, l2, l3),
                (l1, l0, l2, l3),
                (l2, l0, l1, l3),
                (l3, l0, l1, l2),
            ] {
                let want = regs[a] ^ regs[b] ^ regs[c];
                if let Some(&w) = mask_pos.get(&want) {
                    if w != rem && !desc.is_desc(w, hr) && !desc.is_desc(rem, hr) {
                        let mut wd: Vec<Option<(usize, usize)>> = vec![None; total];
                        for (idx, &(u, v)) in op_pairs.iter().enumerate() {
                            wd[n + idx] = Some((u, v));
                        }
                        wd[hr] = Some((w, rem));
                        if let Some(cand) =
                            topo_compact_wide(cur.rows, n, &wd, &out_targets, &out_wires, false)
                        {
                            if cand.xor_count < cur.xor_count
                                && max_depth.is_none_or(|md| cand.max_depth() <= md)
                            {
                                cur = global_pair_cancel_wide(&cand, max_depth);
                                improved = true;
                                break 'direct4;
                            }
                        }
                    }
                }
            }
            // Check any 2-leaf sum already exists (`3->2`, saves 1 XOR).
            for (x1, x2, r1, r2) in [
                (l0, l1, l2, l3),
                (l0, l2, l1, l3),
                (l0, l3, l1, l2),
                (l1, l2, l0, l3),
                (l1, l3, l0, l2),
                (l2, l3, l0, l1),
            ] {
                let want = regs[x1] ^ regs[x2];
                if let Some(&w) = mask_pos.get(&want) {
                    if w != n + g
                        && w != r1
                        && w != r2
                        && !desc.is_desc(w, hr)
                        && !desc.is_desc(r1, hr)
                        && !desc.is_desc(r2, hr)
                    {
                        let mut wd: Vec<Option<(usize, usize)>> = Vec::with_capacity(total + 1);
                        wd.resize(n, None);
                        for &(u, v) in &op_pairs {
                            wd.push(Some((u, v)));
                        }
                        let tmp = total;
                        wd.push(Some((w, r1)));
                        wd[hr] = Some((tmp, r2));
                        if let Some(cand) =
                            topo_compact_wide(cur.rows, n, &wd, &out_targets, &out_wires, false)
                        {
                            if cand.xor_count < cur.xor_count
                                && max_depth.is_none_or(|md| cand.max_depth() <= md)
                            {
                                cur = global_pair_cancel_wide(&cand, max_depth);
                                improved = true;
                                break 'direct4;
                            }
                        }
                    }
                }
            }
        }
        if improved {
            continue;
        }

        // 2. O(f1) ALGEBRAIC shared-mask `4->3` rewrite across ALL fanout-1 chains!
        //    Keys by exact `u128` XOR mask `regs[u] ^ regs[v]` so algebraically equal pairs
        //    using DIFFERENT intermediate wires still match and merge!
        type WideChainEntry = (usize, usize, usize, usize, usize);
        let mut mask_map: FxHashMap<u128, Vec<WideChainEntry>> = FxHashMap::default();
        for &(p, h, [a, b, s]) in &chains {
            for (u, v, rem) in [(a, b, s), (a, s, b), (b, s, a)] {
                let z = regs[u] ^ regs[v];
                if z != 0 {
                    mask_map.entry(z).or_default().push((p, h, u, v, rem));
                }
            }
        }
        let mut keys: Vec<u128> = mask_map
            .iter()
            .filter(|&(_, v)| v.len() >= 2)
            .map(|(&k, _)| k)
            .collect();
        keys.sort_unstable();

        'shared: for z in keys {
            let list = &mask_map[&z];
            for i in 0..list.len() {
                let (p1, h1, u1, v1, rem1) = list[i];
                let hr1 = n + h1;
                if desc.is_desc(u1, hr1) || desc.is_desc(v1, hr1) {
                    continue;
                }
                for &(p2, h2, u2, v2, rem2) in &list[(i + 1)..] {
                    if h1 == h2 || p1 == p2 {
                        continue;
                    }
                    let hr2 = n + h2;
                    // Pick whichever (u, v) pair is non-descendant of BOTH h1 and h2!
                    let ok1 = !desc.is_desc(u1, hr2)
                        && !desc.is_desc(v1, hr2)
                        && !desc.is_desc(u1, n + p1)
                        && !desc.is_desc(v1, n + p1)
                        && !desc.is_desc(u1, n + p2)
                        && !desc.is_desc(v1, n + p2);
                    let ok2 = !desc.is_desc(u2, hr1)
                        && !desc.is_desc(v2, hr1)
                        && !desc.is_desc(u2, hr2)
                        && !desc.is_desc(v2, hr2)
                        && !desc.is_desc(u2, n + p1)
                        && !desc.is_desc(v2, n + p1)
                        && !desc.is_desc(u2, n + p2)
                        && !desc.is_desc(v2, n + p2);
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
                    if let Some(cand) =
                        topo_compact_wide(cur.rows, n, &wd, &out_targets, &out_wires, false)
                    {
                        if cand.xor_count < cur.xor_count
                            && max_depth.is_none_or(|md| cand.max_depth() <= md)
                        {
                            cur = global_pair_cancel_wide(&cand, max_depth);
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

#[cfg(test)]
mod tests {
    use crate::{synthesize_gf2_v3, verify_gf2_circuit_wide, Gf2SynthOptions};
    use std::time::Instant;

    fn gf256_mul(mut a: u8, mut b: u8, poly: u16) -> u8 {
        let (mut acc, red) = (0u8, (poly & 0xff) as u8);
        for _ in 0..8 {
            if (b & 1) != 0 {
                acc ^= a;
            }
            let hi = (a & 0x80) != 0;
            a <<= 1;
            if hi {
                a ^= red;
            }
            b >>= 1;
        }
        acc
    }

    fn block_gf256(bytes: &[Vec<u8>], poly: u16) -> Vec<Vec<u8>> {
        let (br_n, bc_n) = (bytes.len(), bytes[0].len());
        let mut mat = vec![vec![0u8; bc_n * 8]; br_n * 8];
        for (br, row) in bytes.iter().enumerate() {
            for (bc, &val) in row.iter().enumerate() {
                for c in 0..8 {
                    let prod = gf256_mul(val, 1u8 << c, poly);
                    for r in 0..8 {
                        mat[br * 8 + r][bc * 8 + c] = (prod >> r) & 1;
                    }
                }
            }
        }
        mat
    }

    fn whirlpool_64x64() -> Vec<Vec<u8>> {
        let c = [0x01u8, 0x01, 0x04, 0x01, 0x08, 0x05, 0x02, 0x09];
        let rows: Vec<Vec<u8>> = (0..8)
            .map(|i| (0..8).map(|j| c[(j + 8 - i) % 8]).collect())
            .collect();
        block_gf256(&rows, 0x11d)
    }

    fn khazad_64x64() -> Vec<Vec<u8>> {
        let c = [0x01u8, 0x03, 0x04, 0x05, 0x06, 0x08, 0x0b, 0x07];
        let rows: Vec<Vec<u8>> = (0..8).map(|i| (0..8).map(|j| c[i ^ j]).collect()).collect();
        block_gf256(&rows, 0x11d)
    }

    #[test]
    #[ignore = "full-budget KPI benchmark sweep; run with --ignored"]
    fn kpi_whirlpool_and_khazad_64x64() {
        let wp = whirlpool_64x64();
        let t0 = Instant::now();
        let c_wp = synthesize_gf2_v3(&wp, Gf2SynthOptions::default());
        verify_gf2_circuit_wide(&wp, &c_wp).unwrap();
        println!(
            "[kpi] Whirlpool 64x64: xors={} (target<=445) depth={} time={}ms",
            c_wp.xor_count,
            c_wp.max_depth(),
            t0.elapsed().as_millis()
        );

        let kh = khazad_64x64();
        let t1 = Instant::now();
        let c_kh = synthesize_gf2_v3(&kh, Gf2SynthOptions::default());
        verify_gf2_circuit_wide(&kh, &c_kh).unwrap();
        println!(
            "[kpi] Khazad 64x64: xors={} (target<=460) depth={} time={}ms",
            c_kh.xor_count,
            c_kh.max_depth(),
            t1.elapsed().as_millis()
        );
    }

    #[test]
    fn determinism_wide_par_eq_seq() {
        let wp = whirlpool_64x64();
        let par = synthesize_gf2_v3(
            &wp,
            Gf2SynthOptions {
                num_trials: 4,
                parallel: true,
                ..Default::default()
            },
        );
        let seq = synthesize_gf2_v3(
            &wp,
            Gf2SynthOptions {
                num_trials: 4,
                parallel: false,
                ..Default::default()
            },
        );
        assert_eq!(par, seq, "wide u128 par vs seq must be bit-identical");
        verify_gf2_circuit_wide(&wp, &par).unwrap();
    }
}
