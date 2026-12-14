//! Slack-aware internal-window MITM (`2->1 .. 5->4`) with exact ALAP deadlines (`cols <= 64`).

use rustc_hash::{FxHashMap, FxHashSet};

use super::super::gf2_lns_par::{is_better_circuit, par_eval_indexed};
use super::super::Gf2Circuit;
use super::{compact_wire_defs_u64, slack_pair_cancel_u64, DepthDag};

fn find_live_pair_depth(
    live: &[(usize, u64, usize)],
    live_best: &FxHashMap<u64, (usize, usize)>,
    target: u64,
    dl: usize,
) -> Option<(usize, usize, usize)> {
    let mut best: Option<(usize, usize, usize)> = None;
    for &(u, mu, du) in live {
        if du >= dl {
            continue;
        }
        if let Some(&(v, dv)) = live_best.get(&(mu ^ target)) {
            if v != u && dv < dl {
                let d = 1 + du.max(dv);
                if d <= dl && best.is_none_or(|b| d < b.2) {
                    best = Some((u, v, d));
                }
            }
        }
    }
    best
}

type GateOpList = Vec<(usize, usize, u64)>;

fn solve_1_depth(
    live: &[(usize, u64, usize)],
    live_best: &FxHashMap<u64, (usize, usize)>,
    t: u64,
    dl: usize,
    max_gates: usize,
    next_id: usize,
) -> Option<(GateOpList, usize)> {
    if let Some(&(w, dw)) = live_best.get(&t) {
        if dw <= dl {
            return Some((Vec::new(), w));
        }
    }
    if max_gates == 0 || dl == 0 {
        return None;
    }
    if let Some((u, v, _)) = find_live_pair_depth(live, live_best, t, dl) {
        return Some((vec![(u, v, t)], next_id));
    }
    if max_gates < 2 || dl < 2 {
        return None;
    }
    for &(a, ma, da) in live {
        if da >= dl {
            continue;
        }
        let z = t ^ ma;
        if let Some((b, c, _)) = find_live_pair_depth(live, live_best, z, dl - 1) {
            if b != a && c != a {
                return Some((vec![(b, c, z), (a, next_id, t)], next_id + 1));
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn solve_2_depth(
    live: &[(usize, u64, usize)],
    live_best: &FxHashMap<u64, (usize, usize)>,
    t1: u64,
    dl1: usize,
    t2: u64,
    dl2: usize,
    max_gates: usize,
    next_id: usize,
) -> Option<(GateOpList, [usize; 2])> {
    if let Some(&(w1, d1)) = live_best.get(&t1) {
        if d1 <= dl1 {
            let (ops, w2) = solve_1_depth(live, live_best, t2, dl2, max_gates, next_id)?;
            return Some((ops, [w1, w2]));
        }
    }
    if let Some(&(w2, d2)) = live_best.get(&t2) {
        if d2 <= dl2 {
            let (ops, w1) = solve_1_depth(live, live_best, t1, dl1, max_gates, next_id)?;
            return Some((ops, [w1, w2]));
        }
    }
    if max_gates < 2 {
        return None;
    }
    for (first_is_1, ta, dla, tb, dlb) in [(true, t1, dl1, t2, dl2), (false, t2, dl2, t1, dl1)] {
        if let Some((u, v, d_new)) = find_live_pair_depth(live, live_best, ta, dla) {
            let mut l2 = live.to_vec();
            let mut m2 = live_best.clone();
            l2.push((next_id, ta, d_new));
            m2.entry(ta)
                .and_modify(|e| {
                    if d_new < e.1 {
                        *e = (next_id, d_new);
                    }
                })
                .or_insert((next_id, d_new));
            if let Some((mut rest, wb)) =
                solve_1_depth(&l2, &m2, tb, dlb, max_gates - 1, next_id + 1)
            {
                let mut ops = Vec::with_capacity(1 + rest.len());
                ops.push((u, v, ta));
                ops.append(&mut rest);
                return Some((
                    ops,
                    if first_is_1 {
                        [next_id, wb]
                    } else {
                        [wb, next_id]
                    },
                ));
            }
        }
    }
    if max_gates < 3 {
        return None;
    }
    let diff = t1 ^ t2;
    if let Some(&(wd, dd)) = live_best.get(&diff) {
        if dd < dl2 {
            if let Some((mut ops, w1)) =
                solve_1_depth(live, live_best, t1, dl1.min(dl2 - 1), 2, next_id)
            {
                let w2 = next_id + ops.len();
                ops.push((w1, wd, t2));
                return Some((ops, [w1, w2]));
            }
        }
        if dd < dl1 {
            if let Some((mut ops, w2)) =
                solve_1_depth(live, live_best, t2, dl2.min(dl1 - 1), 2, next_id)
            {
                let w1 = next_id + ops.len();
                ops.push((w2, wd, t1));
                return Some((ops, [w1, w2]));
            }
        }
    }
    let dl_z = dl1.min(dl2).saturating_sub(1);
    if dl_z >= 1 {
        for &(a, ma, da) in live {
            if da >= dl1 {
                continue;
            }
            if let Some(&(b, db)) = live_best.get(&(ma ^ diff)) {
                if b == a || db >= dl2 {
                    continue;
                }
                let z = t1 ^ ma;
                if z == 0 {
                    continue;
                }
                if let Some((u, v, _)) = find_live_pair_depth(live, live_best, z, dl_z) {
                    return Some((
                        vec![(u, v, z), (next_id, a, t1), (next_id, b, t2)],
                        [next_id + 1, next_id + 2],
                    ));
                }
            }
        }
    }
    None
}

fn solve_3_depth(
    live: &[(usize, u64, usize)],
    live_best: &FxHashMap<u64, (usize, usize)>,
    ts: [u64; 3],
    dls: [usize; 3],
    max_gates: usize,
    next_id: usize,
) -> Option<(GateOpList, [usize; 3])> {
    for i in 0..3 {
        if let Some(&(wi, di)) = live_best.get(&ts[i]) {
            if di <= dls[i] {
                let (j, k) = match i {
                    0 => (1, 2),
                    1 => (0, 2),
                    _ => (0, 1),
                };
                let (ops, [wj, wk]) = solve_2_depth(
                    live,
                    live_best,
                    ts[j],
                    dls[j],
                    ts[k],
                    dls[k],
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
    }
    if max_gates < 3 {
        return None;
    }
    for i in 0..3 {
        if let Some((u, v, dn)) = find_live_pair_depth(live, live_best, ts[i], dls[i]) {
            let (j, k) = match i {
                0 => (1, 2),
                1 => (0, 2),
                _ => (0, 1),
            };
            let mut l2 = live.to_vec();
            let mut m2 = live_best.clone();
            l2.push((next_id, ts[i], dn));
            m2.entry(ts[i])
                .and_modify(|e| {
                    if dn < e.1 {
                        *e = (next_id, dn);
                    }
                })
                .or_insert((next_id, dn));
            if let Some((mut rest, [wj, wk])) = solve_2_depth(
                &l2,
                &m2,
                ts[j],
                dls[j],
                ts[k],
                dls[k],
                max_gates - 1,
                next_id + 1,
            ) {
                let mut ops = Vec::with_capacity(1 + rest.len());
                ops.push((u, v, ts[i]));
                ops.append(&mut rest);
                let mut out = [0usize; 3];
                out[i] = next_id;
                out[j] = wj;
                out[k] = wk;
                return Some((ops, out));
            }
        }
    }
    None
}

/// Slack-aware internal-window MITM (`2->1 .. 5->4`) respecting exact ALAP deadlines.
pub(crate) fn slack_window_mitm_u64(
    circuit: &Gf2Circuit,
    max_depth: usize,
    parallel: bool,
) -> Gf2Circuit {
    let mut cur = slack_pair_cancel_u64(circuit, max_depth);
    let n = cur.cols;
    for _ in 0..24 {
        let dag = DepthDag::build(&cur, max_depth);
        let k = cur.ops.len();
        let mut seen: FxHashSet<Vec<usize>> = FxHashSet::default();
        let mut windows: Vec<Vec<usize>> = Vec::with_capacity(k * 3);
        let mut try_push = |mut w: Vec<usize>| {
            w.sort_unstable();
            w.dedup();
            if w.len() < 2 || w.len() > 5 {
                return;
            }
            let b_cnt = w
                .iter()
                .filter(|&&g| {
                    dag.is_out[n + g]
                        || dag.consumers[n + g]
                            .iter()
                            .any(|h| w.binary_search(h).is_err())
                })
                .count();
            if (1..=3).contains(&b_cnt) && b_cnt < w.len() && seen.insert(w.clone()) {
                windows.push(w);
            }
        };
        let mut f1 = Vec::new();
        for (g, op) in cur.ops.iter().enumerate() {
            let gr = n + g;
            if !dag.is_out[gr] && (1..=3).contains(&dag.consumers[gr].len()) {
                let mut star = vec![g];
                star.extend_from_slice(&dag.consumers[gr]);
                try_push(star);
            }
            if !dag.is_out[gr] && dag.consumers[gr].len() == 1 {
                f1.push((g, dag.consumers[gr][0]));
            }
            let (a, b) = (op.lhs, op.rhs);
            let mut cone = vec![g];
            for s in [a, b] {
                if s >= n && !dag.is_out[s] && dag.consumers[s].len() == 1 {
                    let p = s - n;
                    cone.push(p);
                    try_push(vec![p, g]);
                }
            }
            if cone.len() == 3 {
                try_push(cone);
            }
        }
        let cap = f1.len().min(32);
        for i in 0..cap {
            let (p1, h1) = f1[i];
            for &(p2, h2) in &f1[(i + 1)..cap] {
                if h1 != h2 {
                    try_push(vec![p1, h1, p2, h2]);
                }
            }
        }
        if windows.is_empty() {
            break;
        }
        let total = n + k;
        let res = par_eval_indexed(windows.len(), parallel && windows.len() >= 8, |wi| {
            let win = &windows[wi];
            let mut b_regs = Vec::with_capacity(2);
            for &g in win {
                let gr = n + g;
                if dag.is_out[gr]
                    || dag.consumers[gr]
                        .iter()
                        .any(|h| win.binary_search(h).is_err())
                {
                    b_regs.push(gr);
                }
            }
            let mut live = Vec::with_capacity(total);
            let mut live_best: FxHashMap<u64, (usize, usize)> = FxHashMap::default();
            for u in 0..total {
                if !win.iter().any(|&g| dag.desc.is_desc(u, n + g)) {
                    let (mu, du) = (dag.regs[u], dag.asap[u]);
                    live.push((u, mu, du));
                    live_best
                        .entry(mu)
                        .and_modify(|e| {
                            if du < e.1 {
                                *e = (u, du);
                            }
                        })
                        .or_insert((u, du));
                }
            }
            let max_g = win.len() - 1;
            let (new_ops, remap) = match b_regs.len() {
                1 => {
                    let (ops, w) = solve_1_depth(
                        &live,
                        &live_best,
                        dag.regs[b_regs[0]],
                        dag.alap[b_regs[0]],
                        max_g.min(2),
                        total,
                    )?;
                    (ops, vec![(b_regs[0], w)])
                }
                2 => {
                    let (ops, [w1, w2]) = solve_2_depth(
                        &live,
                        &live_best,
                        dag.regs[b_regs[0]],
                        dag.alap[b_regs[0]],
                        dag.regs[b_regs[1]],
                        dag.alap[b_regs[1]],
                        max_g.min(3),
                        total,
                    )?;
                    (ops, vec![(b_regs[0], w1), (b_regs[1], w2)])
                }
                3 => {
                    let (ops, [w1, w2, w3]) = solve_3_depth(
                        &live,
                        &live_best,
                        [
                            dag.regs[b_regs[0]],
                            dag.regs[b_regs[1]],
                            dag.regs[b_regs[2]],
                        ],
                        [
                            dag.alap[b_regs[0]],
                            dag.alap[b_regs[1]],
                            dag.alap[b_regs[2]],
                        ],
                        max_g.min(4),
                        total,
                    )?;
                    (ops, vec![(b_regs[0], w1), (b_regs[1], w2), (b_regs[2], w3)])
                }
                _ => return None,
            };
            if new_ops.len() >= win.len() {
                return None;
            }
            let mut wire_defs: Vec<Option<(usize, usize)>> =
                Vec::with_capacity(total + new_ops.len());
            wire_defs.resize(n, None);
            for op in &cur.ops {
                wire_defs.push(Some((op.lhs, op.rhs)));
            }
            for &(a, b, _) in &new_ops {
                wire_defs.push(Some((a, b)));
            }
            let mut subst: Vec<usize> = (0..wire_defs.len()).collect();
            for &(old_r, new_r) in &remap {
                subst[old_r] = new_r;
            }
            for def in wire_defs.iter_mut().skip(n).take(k) {
                if let Some((a, b)) = *def {
                    *def = Some((subst[a], subst[b]));
                }
            }
            let out_wires: Vec<Option<usize>> = cur
                .output_map
                .iter()
                .map(|o| o.reg.map(|r| subst[r]))
                .collect();
            let cand = compact_wire_defs_u64(&cur, &wire_defs, &out_wires)?;
            (cand.xor_count < cur.xor_count && cand.max_depth() <= max_depth).then_some(cand)
        });
        let mut best_next: Option<Gf2Circuit> = None;
        for c in res.into_iter().flatten() {
            if best_next.as_ref().is_none_or(|b| is_better_circuit(&c, b)) {
                best_next = Some(c);
            }
        }
        if let Some(next) = best_next {
            cur = slack_pair_cancel_u64(&next, max_depth);
        } else {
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
        let mut acc = 0u8;
        let red = (poly & 0xff) as u8;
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
        for br in 0..br_n {
            for bc in 0..bc_n {
                for c in 0..8 {
                    let prod = gf256_mul(bytes[br][bc], 1u8 << c, poly);
                    for r in 0..8 {
                        mat[br * 8 + r][bc * 8 + c] = (prod >> r) & 1;
                    }
                }
            }
        }
        mat
    }

    fn aes_mc() -> Vec<Vec<u8>> {
        block_gf256(
            &[
                vec![0x02, 0x03, 0x01, 0x01],
                vec![0x01, 0x02, 0x03, 0x01],
                vec![0x01, 0x01, 0x02, 0x03],
                vec![0x03, 0x01, 0x01, 0x02],
            ],
            0x11b,
        )
    }

    fn aes_invmc() -> Vec<Vec<u8>> {
        block_gf256(
            &[
                vec![0x0e, 0x0b, 0x0d, 0x09],
                vec![0x09, 0x0e, 0x0b, 0x0d],
                vec![0x0d, 0x09, 0x0e, 0x0b],
                vec![0x0b, 0x0d, 0x09, 0x0e],
            ],
            0x11b,
        )
    }

    #[test]
    #[ignore = "full-budget KPI benchmark sweep; run with --ignored"]
    fn kpi_aes_and_invaes_unc_and_depth() {
        let aes = aes_mc();
        let inv = aes_invmc();

        let t0 = Instant::now();
        let c_aes = synthesize_gf2_v3(&aes, Gf2SynthOptions::default());
        verify_gf2_circuit_wide(&aes, &c_aes).unwrap();
        println!(
            "[kpi] AES MixColumns unc: xors={} depth={} time={}ms",
            c_aes.xor_count,
            c_aes.max_depth(),
            t0.elapsed().as_millis()
        );

        for (bound, target) in [(3usize, 96usize), (4, 94), (5, 92)] {
            let t = Instant::now();
            let c = synthesize_gf2_v3(
                &aes,
                Gf2SynthOptions {
                    max_depth: Some(bound),
                    ..Default::default()
                },
            );
            verify_gf2_circuit_wide(&aes, &c).unwrap();
            assert!(c.max_depth() <= bound);
            println!(
                "[kpi] AES MixColumns d<={bound}: xors={} (target<={target}) depth={} time={}ms",
                c.xor_count,
                c.max_depth(),
                t.elapsed().as_millis()
            );
        }

        let t1 = Instant::now();
        let c_inv = synthesize_gf2_v3(&inv, Gf2SynthOptions::default());
        verify_gf2_circuit_wide(&inv, &c_inv).unwrap();
        println!(
            "[kpi] AES InvMixColumns unc: xors={} depth={} time={}ms",
            c_inv.xor_count,
            c_inv.max_depth(),
            t1.elapsed().as_millis()
        );

        let t2 = Instant::now();
        let c_inv_d5 = synthesize_gf2_v3(
            &inv,
            Gf2SynthOptions {
                max_depth: Some(5),
                ..Default::default()
            },
        );
        verify_gf2_circuit_wide(&inv, &c_inv_d5).unwrap();
        assert!(c_inv_d5.max_depth() <= 5);
        println!(
            "[kpi] AES InvMixColumns d<=5: xors={} (target<=135) depth={} time={}ms",
            c_inv_d5.xor_count,
            c_inv_d5.max_depth(),
            t2.elapsed().as_millis()
        );
    }

    #[test]
    fn determinism_depth_par_eq_seq() {
        let aes = aes_mc();
        let opts = Gf2SynthOptions {
            max_depth: Some(4),
            num_trials: 4,
            ..Default::default()
        };
        let par = synthesize_gf2_v3(
            &aes,
            Gf2SynthOptions {
                parallel: true,
                ..opts
            },
        );
        let seq = synthesize_gf2_v3(
            &aes,
            Gf2SynthOptions {
                parallel: false,
                ..opts
            },
        );
        assert_eq!(par, seq, "depth-bounded par vs seq must be bit-identical");
        verify_gf2_circuit_wide(&aes, &par).unwrap();
        assert!(par.max_depth() <= 4);
    }
}
