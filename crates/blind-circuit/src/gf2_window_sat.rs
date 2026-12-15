//! Exact Pure-Rust Local Window Reducer (`k -> k-1`, `k in 5..=7`, `<= 8` inputs in `u8`).

use rustc_hash::FxHashSet;

use super::gf2_lns_par::{is_better_wide, par_eval_indexed};
use super::gf2_rewrite_v3::{global_pair_cancel_wide, topo_compact_wide, DescBitset};
use super::gf2_wide::Gf2CircuitWide;
use super::Gf2Circuit;

const NONE: u8 = u8::MAX;
const MAX_NODES: usize = 320;
const MAX_WINDOWS: usize = 128;

type Gate = (u8, u8, u8);

#[inline]
fn bs_has(bs: &[u64; 4], v: u8) -> bool {
    ((bs[(v >> 6) as usize] >> (v & 63)) & 1) != 0
}

#[derive(Clone)]
struct BasisU8 {
    n_in: usize,
    len: usize,
    masks: [u8; 16],
    depths: [u8; 16],
    pos: [u8; 256],
}

impl BasisU8 {
    fn new(in_d: &[u8]) -> Self {
        let (masks, depths, pos) = ([0; 16], [0; 16], [NONE; 256]);
        let mut b = Self {
            n_in: in_d.len(),
            len: in_d.len(),
            masks,
            depths,
            pos,
        };
        for (j, &d) in in_d.iter().enumerate() {
            (b.masks[j], b.depths[j], b.pos[(1u8 << j) as usize]) = (1u8 << j, d, j as u8);
        }
        b
    }

    #[inline]
    fn push(&mut self, m: u8, d: u8) {
        let (i, c) = (self.len, self.pos[m as usize]);
        (self.masks[i], self.depths[i], self.len) = (m, d, i + 1);
        if c == NONE || d < self.depths[c as usize] {
            self.pos[m as usize] = i as u8;
        }
    }

    #[inline]
    fn find_pair(&self, target: u8, dl: u8) -> Option<Gate> {
        let mut best: Option<Gate> = None;
        for u in 0..self.len {
            let (du, v) = (self.depths[u], self.pos[(self.masks[u] ^ target) as usize]);
            if du < dl && v != NONE && (v as usize) != u && self.depths[v as usize] < dl {
                let d = 1 + du.max(self.depths[v as usize]);
                if d <= dl && best.is_none_or(|b| d < b.2) {
                    best = Some(((u as u8).min(v), (u as u8).max(v), d));
                    if d <= 1 {
                        break;
                    }
                }
            }
        }
        best
    }

    fn reach1(&self) -> ([u64; 4], [u8; 256]) {
        let (mut bits, mut md) = ([0u64; 4], [NONE; 256]);
        for u in 0..self.len {
            for v in (u + 1)..self.len {
                let m = self.masks[u] ^ self.masks[v];
                let d = 1u8.saturating_add(self.depths[u].max(self.depths[v]));
                bits[(m >> 6) as usize] |= 1u64 << (m & 63);
                md[m as usize] = md[m as usize].min(d);
            }
        }
        (bits, md)
    }
}

fn gf2_rank_u8(masks: &[u8]) -> usize {
    let (mut piv, mut rank) = ([0u8; 8], 0usize);
    for &m in masks {
        let mut v = m;
        for p in &mut piv {
            if *p == 0 {
                if v != 0 {
                    (*p, rank) = (v, rank + 1);
                }
                break;
            }
            if ((v >> (7 - p.leading_zeros())) & 1) != 0 {
                v ^= *p;
            }
        }
    }
    rank
}

/// Exact MITM (`budget <= 3`) + lower-bound pruned DFS (`budget <= 6`) in `u8` coordinates.
fn solve_u8(
    b: &BasisU8,
    rem: &[(u8, u8)],
    budget: usize,
    d_act: bool,
    min_z: u8,
    nodes: &mut usize,
) -> Option<Vec<Gate>> {
    *nodes += 1;
    if *nodes > MAX_NODES {
        return None;
    }
    let (mut todo, mut rlen) = ([(0u8, 0u8); 6], 0usize);
    for &(t, dl) in rem {
        let p = b.pos[t as usize];
        if p == NONE || b.depths[p as usize] > dl {
            (todo[rlen], rlen) = ((t, dl), rlen + 1);
        }
    }
    if rlen == 0 {
        return Some(Vec::new());
    }
    if rlen > budget {
        return None;
    }
    let (r1, r1_d) = b.reach1();

    for i in 0..rlen {
        let (ti, dli) = todo[i];
        if bs_has(&r1, ti) && r1_d[ti as usize] <= dli {
            if let Some((u, v, di)) = b.find_pair(ti, dli) {
                if rlen == 1 {
                    return Some(vec![(u, v, ti)]);
                }
                let mut b2 = b.clone();
                b2.push(ti, di);
                let (mut next, mut k) = ([(0u8, 0u8); 5], 0usize);
                for (j, &x) in todo.iter().enumerate().take(rlen) {
                    if j != i {
                        (next[k], k) = (x, k + 1);
                    }
                }
                if let Some(mut tail) = solve_u8(&b2, &next[..k], budget - 1, d_act, 0, nodes) {
                    tail.insert(0, (u, v, ti));
                    return Some(tail);
                }
                if !d_act || di <= 1 {
                    return None;
                }
            }
        }
    }
    if budget <= 1 || rlen == budget {
        return None;
    }
    if rlen == 1 && budget == 3 && todo[0].1 >= 2 {
        let (t, dl) = todo[0];
        for z1 in 1u8..=255 {
            let z2 = t ^ z1;
            let ok = z2 > z1 && bs_has(&r1, z1) && bs_has(&r1, z2);
            if ok && r1_d[z1 as usize] < dl && r1_d[z2 as usize] < dl {
                let (p1, p2) = (b.find_pair(z1, dl - 1), b.find_pair(z2, dl - 1));
                if let (Some((u1, v1, _)), Some((u2, v2, _))) = (p1, p2) {
                    let g1 = b.len as u8;
                    return Some(vec![(u1, v1, z1), (u2, v2, z2), (g1, g1 + 1, t)]);
                }
            }
        }
    }

    let (mut r_or, mut nu_or, mut rmasks) = (0u8, 0u8, [0u8; 6]);
    for (i, &(t, _)) in todo.iter().enumerate().take(rlen) {
        (r_or, rmasks[i]) = (r_or | t, t);
    }
    for &m in &b.masks[b.n_in..b.len] {
        nu_or |= m;
    }
    let fresh = r_or & !nu_or;
    if (fresh.count_ones() as usize) > rlen + budget || gf2_rank_u8(&rmasks[..rlen]) > budget {
        return None;
    }
    let r2_ok = |&(t, dl): &(u8, u8)| {
        (0..b.len).any(|a| {
            b.depths[a] < dl && bs_has(&r1, t ^ b.masks[a]) && r1_d[(t ^ b.masks[a]) as usize] < dl
        })
    };
    if budget < rlen + 2 && !todo[..rlen].iter().any(r2_ok) {
        return None;
    }
    let max_dl = todo[..rlen].iter().map(|x| x.1).max().unwrap_or(250);
    let mut cands = Vec::with_capacity(64);
    for z in 1u8..=255 {
        if z <= min_z || b.pos[z as usize] != NONE || !bs_has(&r1, z) || r1_d[z as usize] >= max_dl
        {
            continue;
        }
        let mut sc = u16::from((z & fresh).count_ones() >= 2) * 3;
        for &(t, _) in &todo[..rlen] {
            let d = t ^ z;
            sc += if b.pos[d as usize] != NONE {
                12
            } else {
                u16::from(bs_has(&r1, d)) * 4
            };
        }
        if sc > 0 || budget >= 5 {
            cands.push((sc, z));
        }
    }
    cands.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    for &(_, z) in cands
        .iter()
        .take([32, 32, 32, 32, 32, 22, 14][budget.min(6)])
    {
        if *nodes > MAX_NODES {
            break;
        }
        let Some((u, v, dz)) = b.find_pair(z, max_dl - 1) else {
            continue;
        };
        let mut b2 = b.clone();
        b2.push(z, dz);
        if let Some(mut tail) = solve_u8(&b2, &todo[..rlen], budget - 1, d_act, z, nodes) {
            tail.insert(0, (u, v, z));
            return Some(tail);
        }
    }
    None
}

fn collect_windows(
    cols: usize,
    ops: &[(usize, usize)],
    is_out: &[bool],
    cons: &[Vec<usize>],
    desc: &DescBitset,
) -> Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> {
    let k = ops.len();
    if k < 5 {
        return Vec::new();
    }
    let (mut seen, mut wins) = (FxHashSet::default(), Vec::with_capacity(MAX_WINDOWS));
    let mut try_push = |mut w: Vec<usize>, out: &mut Vec<_>| {
        w.sort_unstable();
        w.dedup();
        if out.len() >= MAX_WINDOWS || !(5..=7).contains(&w.len()) || !seen.insert(w.clone()) {
            return;
        }
        let (mut ins, mut outs) = (Vec::with_capacity(9), Vec::with_capacity(7));
        for &g in &w {
            for s in [ops[g].0, ops[g].1] {
                if (s < cols || w.binary_search(&(s - cols)).is_err()) && !ins.contains(&s) {
                    ins.push(s);
                    if ins.len() > 8 {
                        return;
                    }
                }
            }
            let gr = cols + g;
            if is_out[gr] || cons[gr].iter().any(|h| w.binary_search(h).is_err()) {
                outs.push(gr);
                if outs.len() > 6 || outs.len() >= w.len() {
                    return;
                }
            }
        }
        ins.sort_unstable();
        let cyc = ins
            .iter()
            .any(|&i| w.iter().any(|&g| desc.is_desc(i, cols + g)));
        if !ins.is_empty() && !outs.is_empty() && !cyc {
            out.push((w, ins, outs));
        }
    };
    for seed in (0..k).step_by((k / 64).max(1)) {
        if wins.len() >= (MAX_WINDOWS * 3) / 4 {
            break;
        }
        let mut w = vec![seed];
        for _ in 0..6 {
            let mut best: Option<(usize, usize)> = None;
            let mut upd = |h: usize, bonus: usize| {
                if !w.contains(&h) {
                    let ii = usize::from(ops[h].0 >= cols && w.contains(&(ops[h].0 - cols)))
                        + usize::from(ops[h].1 >= cols && w.contains(&(ops[h].1 - cols)));
                    let key = (4usize.saturating_sub(ii * 2 + bonus), h);
                    if best.is_none_or(|b| key < b) {
                        best = Some(key);
                    }
                }
            };
            for &g in &w {
                for s in [ops[g].0, ops[g].1] {
                    if s >= cols {
                        upd(s - cols, 0);
                    }
                }
                for &h in &cons[cols + g] {
                    upd(h, 1);
                }
            }
            let Some((_, nh)) = best else { break };
            w.push(nh);
            if w.len() >= 5 {
                try_push(w.clone(), &mut wins);
            }
        }
    }
    for sz in [5usize, 6, 7] {
        for g in (0..=k.saturating_sub(sz)).step_by(((k.saturating_sub(sz) + 1) / 24).max(1)) {
            if k >= sz {
                try_push((g..(g + sz)).collect(), &mut wins);
            }
        }
    }
    wins
}

fn try_reduce_window(
    c: &Gf2CircuitWide,
    wio: &(Vec<usize>, Vec<usize>, Vec<usize>),
    asap: &[usize],
    alap: &[usize],
    md: Option<usize>,
) -> Option<Gf2CircuitWide> {
    let ((win, ins, outs), cols, d_act) = ((&wio.0, &wio.1, &wio.2), c.cols, md.is_some());
    let mut lmask = vec![0u8; win.len()];
    for (idx, &g) in win.iter().enumerate() {
        for s in [c.ops[g].lhs, c.ops[g].rhs] {
            lmask[idx] ^= match ins.binary_search(&s) {
                Ok(li) => 1u8 << li,
                Err(_) => lmask[win.binary_search(&(s - cols)).ok()?],
            };
        }
    }
    let f_in = |&r: &usize| if d_act { asap[r].min(240) as u8 } else { 0 };
    let in_d: Vec<u8> = ins.iter().map(f_in).collect();
    let (mut out_loc, mut rem) = (Vec::with_capacity(outs.len()), Vec::<(u8, u8)>::new());
    for &oreg in outs {
        let m = lmask[win.binary_search(&(oreg - cols)).ok()?];
        let dl = if d_act {
            alap[oreg].min(240) as u8
        } else {
            250
        };
        out_loc.push((oreg, m));
        if m != 0 {
            if let Some(p) = rem.iter_mut().find(|x| x.0 == m) {
                p.1 = p.1.min(dl);
            } else {
                rem.push((m, dl));
            }
        }
    }
    let (b0, mut nodes) = (BasisU8::new(&in_d), 0usize);
    let new_ops = solve_u8(&b0, &rem, win.len() - 1, d_act, 0, &mut nodes)?;
    if new_ops.len() >= win.len() {
        return None;
    }
    let mut defs: Vec<Option<(usize, usize)>> = vec![None; cols];
    defs.extend(c.ops.iter().map(|op| Some((op.lhs, op.rhs))));
    let (mut l2g, mut lms) = (
        ins.clone(),
        (0..ins.len()).map(|j| 1u8 << j).collect::<Vec<_>>(),
    );
    for &(lu, lv, lm) in &new_ops {
        l2g.push(defs.len());
        defs.push(Some((l2g[lu as usize], l2g[lv as usize])));
        lms.push(lm);
    }
    let mut subst: Vec<usize> = (0..defs.len()).collect();
    for &(oreg, m) in &out_loc {
        subst[oreg] = l2g[lms.iter().rposition(|&x| x == m && m != 0)?];
    }
    for def in defs.iter_mut().skip(cols).take(c.ops.len()) {
        *def = def.map(|(a, b)| (subst[a], subst[b]));
    }
    let ot: Vec<u128> = c.output_map.iter().map(|o| o.target_mask).collect();
    let ow: Vec<_> = c
        .output_map
        .iter()
        .map(|o| o.reg.map(|r| subst[r]))
        .collect();
    let cand = topo_compact_wide(c.rows, cols, &defs, &ot, &ow, false)?;
    let ok = is_better_wide(&cand, c) && md.is_none_or(|lim| cand.max_depth() <= lim);
    (ok && verify_masks_exact(c, &cand)).then_some(cand)
}

fn verify_masks_exact(orig: &Gf2CircuitWide, cand: &Gf2CircuitWide) -> bool {
    if cand.rows != orig.rows || cand.cols != orig.cols || cand.xor_count != cand.ops.len() {
        return false;
    }
    let mut regs: Vec<u128> = (0..cand.cols).map(|j| 1u128 << j).collect();
    for (i, op) in cand.ops.iter().enumerate() {
        let d = cand.cols + i;
        let bad = op.dst != d || op.lhs >= op.rhs || op.rhs >= d;
        if bad || (regs[op.lhs] ^ regs[op.rhs]) != op.mask {
            return false;
        }
        regs.push(op.mask);
    }
    orig.output_map.iter().zip(&cand.output_map).all(|(a, b)| {
        a.target_mask == b.target_mask && b.reg.map_or(0, |r| regs[r]) == a.target_mask
    })
}

/// Deterministic parallel exact local window reducer (`5->4`, `6->5`, `7->6`) on wide circuits.
pub(crate) fn window_sat_reduce_wide(
    circuit: &Gf2CircuitWide,
    max_depth: Option<usize>,
    parallel: bool,
) -> Gf2CircuitWide {
    let (mut cur, cols) = (circuit.clone(), circuit.cols);
    if cols == 0 || cur.ops.len() < 5 || cur.ops.len() > 800 {
        return cur;
    }
    for _ in 0..6 {
        let ops: Vec<_> = cur.ops.iter().map(|o| (o.lhs, o.rhs)).collect();
        let (desc, total) = (DescBitset::build(cols, &ops), cols + ops.len());
        let (mut is_out, mut cons) = (vec![false; total], vec![Vec::new(); total]);
        for r in cur.output_map.iter().filter_map(|o| o.reg) {
            is_out[r] = true;
        }
        for (i, &(a, b)) in ops.iter().enumerate() {
            cons[a].push(i);
            cons[b].push(i);
        }
        let wins = collect_windows(cols, &ops, &is_out, &cons, &desc);
        if wins.is_empty() {
            break;
        }
        let (mut asap, mut alap) = (vec![0usize; total], vec![max_depth.unwrap_or(0); total]);
        if max_depth.is_some() {
            for op in &cur.ops {
                asap[op.dst] = 1 + asap[op.lhs].max(asap[op.rhs]);
            }
            for op in cur.ops.iter().rev() {
                let d = alap[op.dst].saturating_sub(1);
                (alap[op.lhs], alap[op.rhs]) = (alap[op.lhs].min(d), alap[op.rhs].min(d));
            }
        }
        let res = par_eval_indexed(wins.len(), parallel && wins.len() >= 8, |wi| {
            try_reduce_window(&cur, &wins[wi], &asap, &alap, max_depth)
        });
        let pick = |a, b| if is_better_wide(&b, &a) { b } else { a };
        let Some(next_c) = res.into_iter().flatten().reduce(pick) else {
            break;
        };
        cur = global_pair_cancel_wide(&next_c, max_depth);
    }
    cur
}

/// Deterministic parallel exact local window reducer (`5->4`, `6->5`, `7->6`) on narrow `u64` circuits.
pub(crate) fn window_sat_reduce_u64(c: &Gf2Circuit, md: Option<usize>, par: bool) -> Gf2Circuit {
    window_sat_reduce_wide(&Gf2CircuitWide::from_gf2_circuit(c), md, par)
        .to_gf2_circuit()
        .expect("u64 circuit fits back in Gf2Circuit")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_wide(cols: usize, gates: &[(usize, usize)], outs: &[usize]) -> Gf2CircuitWide {
        let mut regs: Vec<u128> = (0..cols).map(|j| 1u128 << j).collect();
        let mut defs: Vec<Option<(usize, usize)>> = vec![None; cols];
        for &(a, b) in gates {
            regs.push(regs[a] ^ regs[b]);
            defs.push(Some((a.min(b), a.max(b))));
        }
        let ot: Vec<_> = outs.iter().map(|&r| regs[r]).collect();
        let ow: Vec<_> = outs.iter().map(|&r| Some(r)).collect();
        topo_compact_wide(outs.len(), cols, &defs, &ot, &ow, false).unwrap()
    }

    #[test]
    fn reduces_5_to_4_and_6_to_5_with_depth_and_determinism() {
        let c5 = mk_wide(4, &[(0, 1), (4, 2), (1, 2), (6, 3), (5, 3)], &[5, 7, 8]);
        let r = window_sat_reduce_wide(&c5, None, true);
        assert!(r == window_sat_reduce_wide(&c5, None, false) && r.xor_count <= 4);
        assert!(verify_masks_exact(&c5, &r));
        let rd = window_sat_reduce_wide(&c5, Some(3), true);
        assert!(rd.xor_count <= 4 && rd.max_depth() <= 3 && verify_masks_exact(&c5, &rd));
        assert!(window_sat_reduce_u64(&c5.to_gf2_circuit().unwrap(), None, true).xor_count <= 4);
        let c6 = mk_wide(
            5,
            &[(0, 1), (5, 2), (1, 2), (7, 3), (6, 3), (8, 4)],
            &[6, 8, 9, 10],
        );
        assert!(window_sat_reduce_wide(&c6, None, true).xor_count <= 5);
    }
}
