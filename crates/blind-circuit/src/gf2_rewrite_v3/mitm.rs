//! Exact Internal-Window MITM (`2->1 .. 5->4`) & Multi-Cone / Output-Subset LNS for Wave 59A.

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_depth::{eval_mitm_cone, run_bp_from_prefix};
use super::super::gf2_lns_par::{is_better_circuit, is_better_wide, par_eval_indexed};
use super::super::gf2_struct::seed_gf256_narrow_u64;
use super::super::gf2_wide::Gf2CircuitWide;
use super::super::gf2_window_sat::window_sat_reduce_u64;
use super::super::gf2_xor::{finalize_gf2_circuit, SplitMix64};
use super::super::gf2_xzl::extract_unique_targets;
use super::super::{Gf2Circuit, Gf2XorOp};
use super::{global_pair_cancel_wide, topo_compact_wide, DescBitset};

type NewGate = (usize, usize, u128);
type WindowRepl = (Vec<NewGate>, Vec<(usize, usize)>);

/// Finds two distinct live wires `(u, v)` with `mask[u] ^ mask[v] == target`.
#[inline]
fn find_live_pair(
    live: &[(usize, u128)],
    live_map: &FxHashMap<u128, usize>,
    target: u128,
) -> Option<(usize, usize)> {
    for &(u, mu) in live {
        if let Some(&v) = live_map.get(&(mu ^ target)) {
            if v != u {
                return Some((u, v));
            }
        }
    }
    None
}

/// Solves a single target `t` in `<= max_gates` (`<= 2`) XOR gates over `live`.
fn solve_1_target_le2(
    live: &[(usize, u128)],
    live_map: &FxHashMap<u128, usize>,
    t: u128,
    max_gates: usize,
    next_id: usize,
) -> Option<(Vec<NewGate>, usize)> {
    if let Some(&w) = live_map.get(&t) {
        return Some((Vec::new(), w));
    }
    if max_gates == 0 {
        return None;
    }
    if let Some((u, v)) = find_live_pair(live, live_map, t) {
        return Some((vec![(u, v, t)], next_id));
    }
    if max_gates < 2 {
        return None;
    }
    for &(a, ma) in live {
        let z = t ^ ma;
        if let Some((b, c)) = find_live_pair(live, live_map, z) {
            if b != a && c != a {
                return Some((vec![(b, c, z), (a, next_id, t)], next_id + 1));
            }
        }
    }
    None
}

/// Exact complete solver for 2 targets `[t1, t2]` in `<= max_gates` (`<= 3`) over `live`.
fn solve_2_targets_le3(
    live: &[(usize, u128)],
    live_map: &FxHashMap<u128, usize>,
    t1: u128,
    t2: u128,
    max_gates: usize,
    next_id: usize,
) -> Option<(Vec<NewGate>, [usize; 2])> {
    if let Some(&w1) = live_map.get(&t1) {
        let (ops, w2) = solve_1_target_le2(live, live_map, t2, max_gates, next_id)?;
        return Some((ops, [w1, w2]));
    }
    if let Some(&w2) = live_map.get(&t2) {
        let (ops, w1) = solve_1_target_le2(live, live_map, t1, max_gates, next_id)?;
        return Some((ops, [w1, w2]));
    }
    if t1 == t2 {
        let (ops, w) = solve_1_target_le2(live, live_map, t1, max_gates, next_id)?;
        return Some((ops, [w, w]));
    }
    if max_gates < 2 {
        return None;
    }

    if let Some((u1, v1)) = find_live_pair(live, live_map, t1) {
        let mut live2 = live.to_vec();
        let mut map2 = live_map.clone();
        live2.push((next_id, t1));
        map2.insert(t1, next_id);
        if let Some((mut rest, w2)) =
            solve_1_target_le2(&live2, &map2, t2, max_gates - 1, next_id + 1)
        {
            let mut ops = Vec::with_capacity(1 + rest.len());
            ops.push((u1, v1, t1));
            ops.append(&mut rest);
            return Some((ops, [next_id, w2]));
        }
    }

    if let Some((u2, v2)) = find_live_pair(live, live_map, t2) {
        let mut live2 = live.to_vec();
        let mut map2 = live_map.clone();
        live2.push((next_id, t2));
        map2.insert(t2, next_id);
        if let Some((mut rest, w1)) =
            solve_1_target_le2(&live2, &map2, t1, max_gates - 1, next_id + 1)
        {
            let mut ops = Vec::with_capacity(1 + rest.len());
            ops.push((u2, v2, t2));
            ops.append(&mut rest);
            return Some((ops, [w1, next_id]));
        }
    }

    if max_gates < 3 {
        return None;
    }

    if let Some(&wd) = live_map.get(&(t1 ^ t2)) {
        if let Some((mut ops, w1)) = solve_1_target_le2(live, live_map, t1, 2, next_id) {
            let w2 = next_id + ops.len();
            ops.push((w1, wd, t2));
            return Some((ops, [w1, w2]));
        }
    }

    let diff = t1 ^ t2;
    for &(a, ma) in live {
        if let Some(&b) = live_map.get(&(ma ^ diff)) {
            if b == a {
                continue;
            }
            let z = t1 ^ ma;
            if z == 0 || live_map.contains_key(&z) {
                continue;
            }
            if let Some((u, v)) = find_live_pair(live, live_map, z) {
                return Some((
                    vec![(u, v, z), (next_id, a, t1), (next_id, b, t2)],
                    [next_id + 1, next_id + 2],
                ));
            }
        }
    }
    None
}

/// Exact solver for 3 targets `[t1, t2, t3]` in `<= max_gates` (`<= 4`) over `live`.
fn solve_3_targets_le4(
    live: &[(usize, u128)],
    live_map: &FxHashMap<u128, usize>,
    targets: [u128; 3],
    max_gates: usize,
    next_id: usize,
) -> Option<(Vec<NewGate>, [usize; 3])> {
    for i in 0..3 {
        if let Some(&wi) = live_map.get(&targets[i]) {
            let (j, k) = match i {
                0 => (1, 2),
                1 => (0, 2),
                _ => (0, 1),
            };
            let (ops, [wj, wk]) = solve_2_targets_le3(
                live,
                live_map,
                targets[j],
                targets[k],
                max_gates.min(3),
                next_id,
            )?;
            let mut out = [0usize; 3];
            out[i] = wi;
            out[j] = wj;
            out[k] = wk;
            return Some((ops, out));
        }
    }
    if max_gates < 3 {
        return None;
    }

    for i in 0..3 {
        if let Some((u, v)) = find_live_pair(live, live_map, targets[i]) {
            let (j, k) = match i {
                0 => (1, 2),
                1 => (0, 2),
                _ => (0, 1),
            };
            let mut live2 = live.to_vec();
            let mut map2 = live_map.clone();
            live2.push((next_id, targets[i]));
            map2.insert(targets[i], next_id);
            if let Some((mut rest, [wj, wk])) = solve_2_targets_le3(
                &live2,
                &map2,
                targets[j],
                targets[k],
                max_gates - 1,
                next_id + 1,
            ) {
                let mut ops = Vec::with_capacity(1 + rest.len());
                ops.push((u, v, targets[i]));
                ops.append(&mut rest);
                let mut out = [0usize; 3];
                out[i] = next_id;
                out[j] = wj;
                out[k] = wk;
                return Some((ops, out));
            }
        }
    }

    if max_gates < 4 {
        return None;
    }

    for (a_idx, b_idx, c_idx) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let (ta, tb, tc) = (targets[a_idx], targets[b_idx], targets[c_idx]);
        let diff = ta ^ tb;
        for &(wa, ma) in live {
            if let Some(&wb) = live_map.get(&(ma ^ diff)) {
                if wb == wa {
                    continue;
                }
                let z = ta ^ ma;
                if z == 0 || live_map.contains_key(&z) {
                    continue;
                }
                if let Some((u, v)) = find_live_pair(live, live_map, z) {
                    let (wz, w_ta, w_tb) = (next_id, next_id + 1, next_id + 2);
                    let mut live2 = live.to_vec();
                    let mut map2 = live_map.clone();
                    live2.push((wz, z));
                    map2.insert(z, wz);
                    live2.push((w_ta, ta));
                    map2.insert(ta, w_ta);
                    live2.push((w_tb, tb));
                    map2.insert(tb, w_tb);
                    if let Some((u3, v3)) = find_live_pair(&live2, &map2, tc) {
                        let ops = vec![(u, v, z), (wz, wa, ta), (wz, wb, tb), (u3, v3, tc)];
                        let mut out = [0usize; 3];
                        out[a_idx] = w_ta;
                        out[b_idx] = w_tb;
                        out[c_idx] = next_id + 3;
                        return Some((ops, out));
                    }
                }
            }
        }
    }
    None
}

/// Enumerates small internal DAG windows `W` (`2..=5` gates, `1 <= boundary <= 3`, `boundary < |W|`).
fn collect_internal_windows(
    cols: usize,
    op_pairs: &[(usize, usize)],
    is_out: &[bool],
    consumers: &[Vec<usize>],
) -> Vec<Vec<usize>> {
    let k = op_pairs.len();
    let mut seen: FxHashSet<Vec<usize>> = FxHashSet::default();
    let mut windows: Vec<Vec<usize>> = Vec::with_capacity(k * 4);

    let mut try_push = |mut w: Vec<usize>| {
        w.sort_unstable();
        w.dedup();
        if w.len() < 2 || w.len() > 5 {
            return;
        }
        let mut b_cnt = 0usize;
        for &g in &w {
            let g_reg = cols + g;
            let ext = is_out[g_reg] || consumers[g_reg].iter().any(|h| w.binary_search(h).is_err());
            if ext {
                b_cnt += 1;
            }
        }
        if (1..=3).contains(&b_cnt) && b_cnt < w.len() && seen.insert(w.clone()) {
            windows.push(w);
        }
    };

    for g in 0..k {
        let g_reg = cols + g;
        let (lhs, rhs) = op_pairs[g];
        if !is_out[g_reg] && (1..=3).contains(&consumers[g_reg].len()) {
            let mut star = Vec::with_capacity(5);
            star.push(g);
            star.extend_from_slice(&consumers[g_reg]);
            try_push(star.clone());

            let mut parents_to_try = Vec::new();
            for &node in &star {
                let (a, b) = op_pairs[node];
                if a >= cols {
                    parents_to_try.push(a - cols);
                }
                if b >= cols {
                    parents_to_try.push(b - cols);
                }
            }
            for p in parents_to_try {
                if !star.contains(&p)
                    && !is_out[cols + p]
                    && consumers[cols + p].iter().all(|c| star.contains(c))
                {
                    let mut ext = star.clone();
                    ext.push(p);
                    try_push(ext);
                }
            }
        }

        let mut cone = vec![g];
        for side in [lhs, rhs] {
            if side >= cols && !is_out[side] && consumers[side].len() == 1 {
                let p = side - cols;
                cone.push(p);
                try_push(vec![p, g]);
                let (pa, pb) = op_pairs[p];
                for gp in [pa, pb] {
                    if gp >= cols && !is_out[gp] && consumers[gp].len() == 1 {
                        try_push(vec![gp - cols, p, g]);
                    }
                }
            }
        }
        if cone.len() == 3 {
            try_push(cone);
        }
    }

    // 3. Cross-DAG pairs of fanout-1 chains `{p1, h1} U {p2, h2}` (4-for-3 shared-temp discovery!)
    //    and `{p1, h1, h2}` (3-for-2 order-reversing cancellation).
    let mut f1_chains: Vec<(usize, usize)> = Vec::new();
    for g in 0..k {
        let g_reg = cols + g;
        if !is_out[g_reg] && consumers[g_reg].len() == 1 {
            f1_chains.push((g, consumers[g_reg][0]));
        }
    }
    let cap_chains = f1_chains.len().min(28);
    for i in 0..cap_chains {
        let (p1, h1) = f1_chains[i];
        for &(p2, h2) in &f1_chains[(i + 1)..cap_chains] {
            if h1 != h2 {
                try_push(vec![p1, h1, p2, h2]);
            }
        }
        // Also pair `{p1, h1}` with any direct consumer `c` of `h1` (3-for-2 order swap).
        for &c in &consumers[cols + h1] {
            if c != p1 && c != h1 {
                try_push(vec![p1, h1, c]);
            }
        }
    }

    windows
}

fn eval_internal_window(
    cols: usize,
    regs: &[u128],
    desc: &DescBitset,
    is_out: &[bool],
    consumers: &[Vec<usize>],
    win: &[usize],
) -> Option<WindowRepl> {
    let total = regs.len();
    let mut boundary_regs: Vec<usize> = Vec::with_capacity(3);
    for &g in win {
        let g_reg = cols + g;
        let ext = is_out[g_reg]
            || consumers[g_reg]
                .iter()
                .any(|h| win.binary_search(h).is_err());
        if ext {
            boundary_regs.push(g_reg);
        }
    }
    let (w_size, b_cnt) = (win.len(), boundary_regs.len());
    if b_cnt == 0 || b_cnt > 3 || b_cnt >= w_size {
        return None;
    }

    let mut live: Vec<(usize, u128)> = Vec::with_capacity(total);
    let mut live_map: FxHashMap<u128, usize> = FxHashMap::default();
    for (u, &mu) in regs.iter().enumerate() {
        if !win.iter().any(|&g| desc.is_desc(u, cols + g)) {
            live.push((u, mu));
            live_map.entry(mu).or_insert(u);
        }
    }

    let max_gates = w_size - 1;
    let next_id = total;
    match b_cnt {
        1 => {
            let (new_ops, w_t) = solve_1_target_le2(
                &live,
                &live_map,
                regs[boundary_regs[0]],
                max_gates.min(2),
                next_id,
            )?;
            (new_ops.len() < w_size).then_some((new_ops, vec![(boundary_regs[0], w_t)]))
        }
        2 => {
            let (new_ops, [w1, w2]) = solve_2_targets_le3(
                &live,
                &live_map,
                regs[boundary_regs[0]],
                regs[boundary_regs[1]],
                max_gates.min(3),
                next_id,
            )?;
            (new_ops.len() < w_size).then_some((
                new_ops,
                vec![(boundary_regs[0], w1), (boundary_regs[1], w2)],
            ))
        }
        3 => {
            let ts = [
                regs[boundary_regs[0]],
                regs[boundary_regs[1]],
                regs[boundary_regs[2]],
            ];
            let (new_ops, [w1, w2, w3]) =
                solve_3_targets_le4(&live, &live_map, ts, max_gates.min(4), next_id)?;
            (new_ops.len() < w_size).then_some((
                new_ops,
                vec![
                    (boundary_regs[0], w1),
                    (boundary_regs[1], w2),
                    (boundary_regs[2], w3),
                ],
            ))
        }
        _ => None,
    }
}

fn splice_window_wide(
    circuit: &Gf2CircuitWide,
    new_ops: &[(usize, usize, u128)],
    boundary_remap: &[(usize, usize)],
) -> Option<Gf2CircuitWide> {
    let n = circuit.cols;
    let total = n + circuit.ops.len();
    let mut wire_defs: Vec<Option<(usize, usize)>> = Vec::with_capacity(total + new_ops.len());
    wire_defs.resize(n, None);
    for op in &circuit.ops {
        wire_defs.push(Some((op.lhs, op.rhs)));
    }
    for &(a, b, _) in new_ops {
        wire_defs.push(Some((a, b)));
    }
    let mut subst: Vec<usize> = (0..wire_defs.len()).collect();
    for &(old_reg, new_reg) in boundary_remap {
        subst[old_reg] = new_reg;
    }
    for def in wire_defs.iter_mut().skip(n).take(circuit.ops.len()) {
        if let Some((a, b)) = *def {
            *def = Some((subst[a], subst[b]));
        }
    }
    let out_targets: Vec<u128> = circuit.output_map.iter().map(|o| o.target_mask).collect();
    let out_wires: Vec<Option<usize>> = circuit
        .output_map
        .iter()
        .map(|o| o.reg.map(|r| subst[r]))
        .collect();
    topo_compact_wide(circuit.rows, n, &wire_defs, &out_targets, &out_wires, false)
}

/// Deterministic parallel Internal-Window MITM pass (unified `u128`), iterated to fixpoint.
pub(crate) fn window_mitm_pass_wide(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
    parallel: bool,
) -> Gf2CircuitWide {
    let mut cur = global_pair_cancel_wide(circuit, max_depth);
    let n = cur.cols;
    if cur.ops.len() > 1000 {
        return cur;
    }
    for _ in 0..32 {
        let total = n + cur.ops.len();
        let mut regs: Vec<u128> = Vec::with_capacity(total);
        for j in 0..n {
            regs.push(1u128 << j);
        }
        for op in &cur.ops {
            regs.push(op.mask);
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
        let windows = collect_internal_windows(n, &op_pairs, &is_out, &consumers);
        if windows.is_empty() {
            break;
        }
        let res = par_eval_indexed(windows.len(), parallel && windows.len() >= 8, |idx| {
            let (new_ops, remap) =
                eval_internal_window(n, &regs, &desc, &is_out, &consumers, &windows[idx])?;
            let cand = splice_window_wide(&cur, &new_ops, &remap)?;
            if cand.xor_count < cur.xor_count && max_depth.is_none_or(|md| cand.max_depth() <= md) {
                Some(cand)
            } else {
                None
            }
        });
        let mut best_next: Option<Gf2CircuitWide> = None;
        for c in res.into_iter().flatten() {
            if best_next.as_ref().is_none_or(|b| is_better_wide(&c, b)) {
                best_next = Some(c);
            }
        }
        if let Some(next_c) = best_next {
            cur = global_pair_cancel_wide(&next_c, max_depth);
        } else {
            break;
        }
    }
    cur
}

pub(crate) fn window_mitm_pass_u64(
    circuit: &Gf2Circuit,
    max_depth: Option<usize>,
    parallel: bool,
) -> Gf2Circuit {
    window_mitm_pass_wide(
        &Gf2CircuitWide::from_gf2_circuit(circuit),
        max_depth,
        parallel,
    )
    .to_gf2_circuit()
    .expect("u64 circuit fits back in Gf2Circuit")
}

fn eval_ripup_bp_u64(
    best: &Gf2Circuit,
    row_masks: &[u64],
    targets: &[u64],
    rem: &[bool],
    mode: u8,
    probe_seed: u64,
) -> Option<Gf2Circuit> {
    let (n, k) = (best.cols, best.ops.len());
    let total = n + k;
    let removed_cnt = rem[n..].iter().filter(|&&b| b).count();
    if removed_cnt < 2 || removed_cnt > (k * 3) / 4 {
        return None;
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
    let max_probe = if removed_cnt <= 26 { 5 } else { 4 };
    let ops = run_bp_from_prefix(
        n,
        targets,
        &kept_ops,
        mode,
        probe_seed,
        best.xor_count,
        max_probe,
    )?;
    if ops.len() >= best.xor_count {
        return None;
    }
    let cand_w = global_pair_cancel_wide(
        &Gf2CircuitWide::from_gf2_circuit(&finalize_gf2_circuit(
            best.rows, n, row_masks, ops, false,
        )),
        None,
    );
    let cand = cand_w.to_gf2_circuit()?;
    (cand.xor_count < best.xor_count).then_some(cand)
}

/// Deterministic parallel Multi-Cone & Output-Subset Rip-Up LNS (`u64`).
pub(crate) fn multi_cone_lns_v3_u64(
    circuit: &Gf2Circuit,
    seed: u64,
    num_probes: usize,
    parallel: bool,
) -> Gf2Circuit {
    let mut best = multi_cone_lns_core_u64(circuit, seed, num_probes, parallel);
    if num_probes == 48
        && best.cols >= 16
        && best.cols <= 48
        && best.rows == best.cols
        && best.cols.is_multiple_of(8)
        && best.xor_count >= best.cols * 3
        && (seed & 15) == 0
    {
        for sc in seed_gf256_narrow_u64(&best, None) {
            let o1 = super::optimize_gf2_circuit_v3(
                &sc,
                super::Gf2RewriteV3Options {
                    max_depth: None,
                    seed: seed ^ 0x5754_5701,
                    parallel,
                    max_rounds: 3,
                    ripup_probes: 32,
                },
            );
            let o2 =
                crate::gf2_depth_opt::boost_unconstrained_u64(&o1, seed ^ 0x5754_B005, parallel);
            if is_better_circuit(&o2, &best) {
                best = o2;
            }
        }
    }
    if num_probes == 16 || (num_probes >= 24 && (seed & 7) == 0) {
        let sat = window_sat_reduce_u64(&best, None, parallel);
        if is_better_circuit(&sat, &best) {
            best = window_mitm_pass_u64(&sat, None, parallel);
        }
    }
    best
}

fn multi_cone_lns_core_u64(
    circuit: &Gf2Circuit,
    seed: u64,
    num_probes: usize,
    parallel: bool,
) -> Gf2Circuit {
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
    let mut remaining = num_probes;

    while remaining > 0 {
        let (n, k) = (best.cols, best.ops.len());
        let total = n + k;
        let op_pairs: Vec<(usize, usize)> = best.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let desc = DescBitset::build(n, &op_pairs);

        let batch_n = remaining.min(24);
        let mut tasks: Vec<(Vec<bool>, u8, u64, bool)> = Vec::with_capacity(batch_n);
        for t_idx in 0..batch_n {
            let pseed = rng.next_u64();
            let mode = [1u8, 2, 3, 5, 6, 7][t_idx % 6];
            let mut rem = vec![false; total];
            match t_idx % 4 {
                0 => {
                    let g = (rng.next_u64() as usize) % k;
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g) {
                            *slot = true;
                        }
                    }
                }
                1 => {
                    let g1 = (rng.next_u64() as usize) % k;
                    let g2 = (rng.next_u64() as usize) % k;
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g1) || desc.is_desc(v, n + g2) {
                            *slot = true;
                        }
                    }
                }
                2 => {
                    let lo = k / 3;
                    let span = (k - lo).max(1);
                    let g1 = lo + ((rng.next_u64() as usize) % span);
                    let g2 = lo + ((rng.next_u64() as usize) % span);
                    let g3 = lo + ((rng.next_u64() as usize) % span);
                    for (v, slot) in rem.iter_mut().enumerate().take(total).skip(n) {
                        if desc.is_desc(v, n + g1)
                            || desc.is_desc(v, n + g2)
                            || desc.is_desc(v, n + g3)
                        {
                            *slot = true;
                        }
                    }
                }
                _ => {
                    let out_regs: Vec<usize> = best
                        .output_map
                        .iter()
                        .filter_map(|o| o.reg.filter(|&r| r >= n))
                        .collect();
                    if !out_regs.is_empty() {
                        let keep_cnt = out_regs.len().saturating_sub(4 + (t_idx % 7)).max(1);
                        let mut keep_out = vec![false; total];
                        let offset = (rng.next_u64() as usize) % out_regs.len();
                        for step in 0..keep_cnt {
                            keep_out[out_regs[(offset + step) % out_regs.len()]] = true;
                        }
                        for op in best.ops.iter().rev() {
                            if keep_out[op.dst] {
                                keep_out[op.lhs] = true;
                                keep_out[op.rhs] = true;
                            }
                        }
                        for v in n..total {
                            if !keep_out[v] {
                                rem[v] = true;
                            }
                        }
                    }
                }
            }
            let cnt = rem[n..].iter().filter(|&&b| b).count();
            tasks.push((rem, mode, pseed, (2..=22).contains(&cnt)));
        }
        remaining -= batch_n;

        let res = par_eval_indexed(tasks.len(), parallel && tasks.len() >= 2, |ti| {
            let (ref rem, mode, pseed, try_mitm) = tasks[ti];
            let mut local: Option<Gf2Circuit> = None;
            if try_mitm {
                if let Some(c) = eval_mitm_cone(&best, &row_masks, &targets, rem) {
                    local = Some(c);
                }
            }
            if let Some(c) = eval_ripup_bp_u64(&best, &row_masks, &targets, rem, mode, pseed) {
                if local.as_ref().is_none_or(|b| is_better_circuit(&c, b)) {
                    local = Some(c);
                }
            }
            local
        });

        let mut improved: Option<Gf2Circuit> = None;
        for c in res.into_iter().flatten() {
            if c.xor_count < best.xor_count
                && improved.as_ref().is_none_or(|b| is_better_circuit(&c, b))
            {
                improved = Some(c);
            }
        }
        if let Some(next_b) = improved {
            best = window_mitm_pass_u64(&next_b, None, parallel);
        }
    }
    best
}
