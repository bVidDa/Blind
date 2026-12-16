use std::cmp::Reverse;
use std::collections::BinaryHeap;

use rustc_hash::FxHashMap;

use super::{CmmCircuit, CmmOp, CmmOptions, CmmOutput};
use crate::{exact_shl_i128, synthesize_mcm_shl};

type Term = (i8, usize, u32);
type Pat = (usize, u32, usize, u32, i8);

fn csd_terms(v: i64) -> Vec<(i8, u32)> {
    let (mut out, sgn, mut n, mut p) = (
        Vec::new(),
        if v < 0 { -1i8 } else { 1 },
        v.unsigned_abs(),
        0,
    );
    while n > 0 {
        if (n & 1) == 1 {
            let neg = (n & 3) == 3;
            out.push((if neg { -sgn } else { sgn }, p));
            n = (n >> 1) + u64::from(neg);
        } else {
            n >>= 1;
        }
        p += 1;
    }
    out
}

fn canon_vec(v: &[i64]) -> Option<(Vec<i64>, u32, i8)> {
    let (mut tz, mut sgn) = (u32::MAX, 0i8);
    for &x in v {
        if x != 0 {
            if sgn == 0 {
                sgn = if x < 0 { -1 } else { 1 };
            }
            tz = tz.min(x.unsigned_abs().trailing_zeros());
        }
    }
    let sc = i64::from(sgn);
    (sgn != 0).then(|| (v.iter().map(|&x| (x >> tz) * sc).collect(), tz, sgn))
}

fn depth_ok(terms: &[Term], depths: &[usize], ia: usize, ib: usize, dn: usize, lim: usize) -> bool {
    let mut h: BinaryHeap<Reverse<usize>> = terms
        .iter()
        .enumerate()
        .filter_map(|(i, t)| (i != ia && i != ib).then_some(Reverse(depths[t.1])))
        .collect();
    h.push(Reverse(dn));
    while h.len() > 1 {
        let (Reverse(a), Reverse(b)) = (h.pop().unwrap(), h.pop().unwrap());
        h.push(Reverse(1 + a.max(b)));
    }
    h.pop().map_or(0, |Reverse(d)| d) <= lim
}

fn canon_pat(t1: Term, t2: Term, ms: u32) -> Option<(Pat, i8, u32)> {
    let ((s1, r1, sh1), (s2, r2, sh2)) = (t1, t2);
    let m = sh1.min(sh2);
    let (d1, d2) = (sh1 - m, sh2 - m);
    if d1 > ms || d2 > ms || (r1 == r2 && d1 == d2) {
        return None;
    }
    Some(if (r1, d1) <= (r2, d2) {
        ((r1, d1, r2, d2, s1 * s2), s1, m)
    } else {
        ((r2, d2, r1, d1, s1 * s2), s2, m)
    })
}

struct Dag {
    cols: usize,
    max_shift: u32,
    regs: Vec<Vec<i64>>,
    depths: Vec<usize>,
    ops: Vec<CmmOp>,
    canon: FxHashMap<Vec<i64>, (usize, u32, i8)>,
}

impl Dag {
    fn new(cols: usize, max_shift: u32) -> Self {
        let regs: Vec<Vec<i64>> = (0..cols)
            .map(|j| (0..cols).map(|c| i64::from(c == j)).collect())
            .collect();
        let canon = regs
            .iter()
            .enumerate()
            .map(|(j, e)| (e.clone(), (j, 0, 1)))
            .collect();
        Self {
            cols,
            max_shift,
            regs,
            depths: vec![0; cols],
            ops: Vec::new(),
            canon,
        }
    }

    fn add(
        &mut self,
        lhs: usize,
        ls: u32,
        rhs: usize,
        rs: u32,
        sign: i8,
        lim: Option<usize>,
    ) -> (usize, i8) {
        let coeffs: Vec<i64> = (0..self.cols)
            .map(|c| {
                let a = exact_shl_i128(i128::from(self.regs[lhs][c]), ls).expect("lhs");
                let b = exact_shl_i128(i128::from(self.regs[rhs][c]), rs).expect("rhs");
                i64::try_from(if sign == 1 { a + b } else { a - b }).expect("i64")
            })
            .collect();
        // An empty index disables sign folding in the full-width path.
        let can = if self.canon.is_empty() {
            None
        } else {
            canon_vec(&coeffs)
        };
        if let Some((ref cv, tz, sgn)) = can {
            if let Some(&(r, rtz, rsgn)) = self.canon.get(cv) {
                if rtz == tz && lim.is_none_or(|l| self.depths[r] <= l) {
                    return (r, sgn * rsgn);
                }
            }
        }
        let dst = self.regs.len();
        self.ops.push(CmmOp {
            dst,
            lhs,
            lhs_shift: ls,
            rhs,
            rhs_shift: rs,
            sign,
            coeffs: coeffs.clone(),
        });
        self.regs.push(coeffs);
        self.depths.push(1 + self.depths[lhs].max(self.depths[rhs]));
        if let Some((cv, tz, sgn)) = can {
            let e = self.canon.entry(cv).or_insert((dst, tz, sgn));
            if tz < e.1 {
                *e = (dst, tz, sgn);
            }
        }
        (dst, 1)
    }

    fn combine(&mut self, t1: Term, t2: Term, lim: Option<usize>) -> Term {
        let ((s1, mut r1, sh1), (s2, mut r2, sh2)) = (t1, t2);
        let m = sh1.min(sh2);
        let (mut d1, mut d2) = (sh1 - m, sh2 - m);
        for (r, d) in [(&mut r1, &mut d1), (&mut r2, &mut d2)] {
            while *d > self.max_shift {
                let s = self.max_shift.min(*d - 1).max(1);
                let (step, sh) = if self.max_shift == 0 {
                    (1, 0)
                } else {
                    (s, s - 1)
                };
                *r = self.add(*r, sh, *r, sh, 1, lim).0;
                *d -= step;
            }
        }
        let (dst, rs) = self.add(r1, d1, r2, d2, s1 * s2, lim);
        (s1 * rs, dst, m)
    }
}

fn norm_terms(terms: &mut Vec<Term>) {
    loop {
        let mut changed = false;
        terms.sort_unstable_by_key(|&(s, r, sh)| (r, sh, s));
        let (mut out, mut i) = (Vec::with_capacity(terms.len()), 0);
        while i < terms.len() {
            if i + 1 < terms.len() && terms[i].1 == terms[i + 1].1 && terms[i].2 == terms[i + 1].2 {
                changed = true;
                if terms[i].0 == terms[i + 1].0 {
                    out.push((terms[i].0, terms[i].1, terms[i].2 + 1));
                }
                i += 2;
            } else {
                out.push(terms[i]);
                i += 1;
            }
        }
        *terms = out;
        if !changed {
            break;
        }
    }
}

fn factor_butterflies(
    dag: &mut Dag,
    mat: &mut [Vec<i64>],
    basis: &mut Vec<usize>,
    lim: Option<usize>,
) {
    loop {
        let mut best: Option<(usize, usize, usize, bool, bool)> = None;
        for p in 0..basis.len() {
            for q in (p + 1)..basis.len() {
                if lim.is_some_and(|l| 2 + dag.depths[basis[p]].max(dag.depths[basis[q]]) > l) {
                    continue;
                }
                let (mut eq, mut neg, mut nz) = (0usize, 0usize, 0usize);
                for row in mat.iter() {
                    if row[p] != 0 || row[q] != 0 {
                        nz += 1;
                        eq += usize::from(row[p] == row[q]);
                        neg += usize::from(row[p] == -row[q]);
                    }
                }
                let saved = nz.saturating_sub(usize::from(eq > 0) + usize::from(neg > 0));
                if nz >= 2
                    && eq + neg == nz
                    && saved > 0
                    && best.is_none_or(|b| saved > b.0 || (saved == b.0 && (p, q) < (b.1, b.2)))
                {
                    best = Some((saved, p, q, eq > 0, neg > 0));
                }
            }
        }
        let Some((_, p, q, ns, nd)) = best else { break };
        let (rq, rp) = (basis.remove(q), basis.remove(p));
        let sr = ns.then(|| dag.add(rp, 0, rq, 0, 1, lim));
        let dr = nd.then(|| dag.add(rp, 0, rq, 0, -1, lim));
        if let Some((r, _)) = sr {
            basis.push(r);
        }
        if let Some((r, _)) = dr {
            basis.push(r);
        }
        for row in mat.iter_mut() {
            let (b, a) = (row.remove(q), row.remove(p));
            if let Some((_, sg)) = sr {
                row.push(if a == b { a * i64::from(sg) } else { 0 });
            }
            if let Some((_, dg)) = dr {
                row.push(if a == -b && a != 0 {
                    a * i64::from(dg)
                } else {
                    0
                });
            }
        }
    }
}

fn find_pat_hit(
    terms: &[Term],
    depths: &[usize],
    pat: Pat,
    dn: usize,
    opts: CmmOptions,
) -> Option<(usize, usize, i8, u32)> {
    for i in 0..terms.len() {
        for j in (i + 1)..terms.len() {
            if let Some((p, os, ms)) = canon_pat(terms[i], terms[j], opts.max_shift) {
                if p == pat
                    && opts
                        .max_depth
                        .is_none_or(|l| depth_ok(terms, depths, i, j, dn, l))
                {
                    return Some((i, j, os, ms));
                }
            }
        }
    }
    None
}

fn finish_cse(
    matrix: &[Vec<i64>],
    cols: usize,
    opts: CmmOptions,
    dag: &mut Dag,
    rows: &mut [Vec<Term>],
) -> CmmCircuit {
    loop {
        let mut freq: FxHashMap<Pat, usize> = FxHashMap::default();
        for terms in rows.iter().filter(|t| t.len() >= 2) {
            let mut rp: FxHashMap<Pat, Vec<(usize, usize)>> = FxHashMap::default();
            for i in 0..terms.len() {
                for j in (i + 1)..terms.len() {
                    if let Some((pat, _, _)) = canon_pat(terms[i], terms[j], opts.max_shift) {
                        let dn = 1 + dag.depths[pat.0].max(dag.depths[pat.2]);
                        if opts
                            .max_depth
                            .is_none_or(|l| dn <= l && depth_ok(terms, &dag.depths, i, j, dn, l))
                        {
                            rp.entry(pat).or_default().push((i, j));
                        }
                    }
                }
            }
            for (pat, pairs) in rp {
                let (mut used, mut cnt) = (vec![false; terms.len()], 0);
                for (i, j) in pairs {
                    if !used[i] && !used[j] {
                        used[i] = true;
                        used[j] = true;
                        cnt += 1;
                    }
                }
                if cnt > 0 {
                    *freq.entry(pat).or_insert(0) += cnt;
                }
            }
        }
        let best = freq
            .into_iter()
            .filter(|&(_, f)| f >= 2)
            .max_by(|&(p1, f1), &(p2, f2)| {
                let k = |p: Pat, f| {
                    (
                        f,
                        usize::MAX - (1 + dag.depths[p.0].max(dag.depths[p.2])),
                        u32::MAX - (p.1 + p.3),
                    )
                };
                k(p1, f1).cmp(&k(p2, f2)).then_with(|| p2.cmp(&p1))
            });
        let Some((pat, _)) = best else { break };
        let (rn, rsgn) = dag.add(pat.0, pat.1, pat.2, pat.3, pat.4, opts.max_depth);
        let dn = dag.depths[rn];
        for terms in rows.iter_mut() {
            let mut ch = false;
            while let Some((i, j, os, ms)) = find_pat_hit(terms, &dag.depths, pat, dn, opts) {
                terms.remove(j);
                terms.remove(i);
                terms.push((os * rsgn, rn, ms));
                ch = true;
            }
            if ch {
                norm_terms(terms);
            }
        }
    }
    let mut outs = Vec::with_capacity(matrix.len());
    for (ri, terms) in rows.iter_mut().enumerate() {
        let Some((cv, tz, sgn)) = canon_vec(&matrix[ri]) else {
            outs.push(CmmOutput {
                target: matrix[ri].clone(),
                reg: None,
                shift: 0,
                sign: 0,
            });
            continue;
        };
        if let Some(&(r, rtz, rs)) = dag.canon.get(&cv) {
            if rtz <= tz && opts.max_depth.is_none_or(|l| dag.depths[r] <= l) {
                outs.push(CmmOutput {
                    target: matrix[ri].clone(),
                    reg: Some(r),
                    shift: tz - rtz,
                    sign: sgn * rs,
                });
                continue;
            }
        }
        while terms.len() > 1 {
            let (mut bp, mut bk) = ((0, 1), (true, usize::MAX, u32::MAX, 0, 0));
            for i in 0..terms.len() {
                for j in (i + 1)..terms.len() {
                    let sd = terms[i].2.abs_diff(terms[j].2);
                    let k = (
                        sd > opts.max_shift,
                        1 + dag.depths[terms[i].1].max(dag.depths[terms[j].1]),
                        sd,
                        i,
                        j,
                    );
                    if k < bk {
                        bk = k;
                        bp = (i, j);
                    }
                }
            }
            let (t2, t1) = (terms.remove(bp.1), terms.remove(bp.0));
            let m = dag.combine(t1, t2, opts.max_depth);
            terms.push(m);
            norm_terms(terms);
        }
        let (reg, shift, sign) = terms
            .first()
            .map_or((None, 0, 0), |&(s, r, sh)| (Some(r), sh, s));
        outs.push(CmmOutput {
            target: matrix[ri].clone(),
            reg,
            shift,
            sign,
        });
    }
    compact_cmm(matrix, cols, opts.max_shift, &dag.ops, &outs)
}

fn synth_mode(matrix: &[Vec<i64>], opts: CmmOptions, use_bf: bool, col_mcm: bool) -> CmmCircuit {
    let cols = matrix.first().map_or(0, Vec::len);
    let (mut dag, mut red, mut basis) = (
        Dag::new(cols, opts.max_shift),
        matrix.to_vec(),
        (0..cols).collect(),
    );
    if use_bf && cols >= 2 && matrix.len() >= 2 {
        factor_butterflies(&mut dag, &mut red, &mut basis, opts.max_depth);
    }
    let mut rows = vec![Vec::new(); matrix.len()];
    if col_mcm {
        for (k, &br) in basis.iter().enumerate() {
            let act: Vec<_> = red
                .iter()
                .enumerate()
                .filter(|&(_, r)| r[k] != 0)
                .map(|(i, r)| (i, r[k]))
                .collect();
            if act.is_empty() {
                continue;
            }
            let mcm = synthesize_mcm_shl(
                &act.iter().map(|&(_, v)| v).collect::<Vec<_>>(),
                opts.max_shift,
                None,
            );
            let mut rmap = vec![(br, 1i8)];
            for op in &mcm.ops {
                let ((lr, ls), (rr, rs)) = (rmap[op.lhs], rmap[op.rhs]);
                let (dst, ds) = dag.add(
                    lr,
                    op.lhs_shift,
                    rr,
                    op.rhs_shift,
                    op.sign * ls * rs,
                    opts.max_depth,
                );
                rmap.push((dst, ls * ds));
            }
            for (&(ri, _), out) in act.iter().zip(&mcm.output_map) {
                if let Some(mr) = out.reg {
                    rows[ri].push((out.sign * rmap[mr].1, rmap[mr].0, out.shift));
                }
            }
        }
    } else {
        for (ri, row) in red.iter().enumerate() {
            for (&c, &r) in row.iter().zip(&basis) {
                for (s, p) in csd_terms(c) {
                    rows[ri].push((s, r, p));
                }
            }
        }
    }
    rows.iter_mut().for_each(norm_terms);
    finish_cse(matrix, cols, opts, &mut dag, &mut rows)
}

fn compact_cmm(
    matrix: &[Vec<i64>],
    cols: usize,
    max_shift: u32,
    ops: &[CmmOp],
    outs: &[CmmOutput],
) -> CmmCircuit {
    let mut live = vec![false; cols + ops.len()];
    for o in outs {
        if let Some(r) = o.reg {
            live[r] = true;
        }
    }
    for op in ops.iter().rev() {
        if live[op.dst] {
            live[op.lhs] = true;
            live[op.rhs] = true;
        }
    }
    let mut remap: Vec<usize> = (0..cols + ops.len())
        .map(|i| if i < cols { i } else { usize::MAX })
        .collect();
    let (mut new_ops, mut depths) = (Vec::new(), vec![0usize; cols]);
    for op in ops.iter().filter(|op| live[op.dst]) {
        let (dst, lhs, rhs) = (cols + new_ops.len(), remap[op.lhs], remap[op.rhs]);
        remap[op.dst] = dst;
        depths.push(1 + depths[lhs].max(depths[rhs]));
        new_ops.push(CmmOp {
            dst,
            lhs,
            lhs_shift: op.lhs_shift,
            rhs,
            rhs_shift: op.rhs_shift,
            sign: op.sign,
            coeffs: op.coeffs.clone(),
        });
    }
    let mut depth = 0usize;
    let output_map = outs
        .iter()
        .map(|o| {
            let reg = o.reg.map(|r| {
                depth = depth.max(depths[remap[r]]);
                remap[r]
            });
            CmmOutput {
                target: o.target.clone(),
                reg,
                shift: o.shift,
                sign: o.sign,
            }
        })
        .collect();
    let op_count = new_ops.len();
    CmmCircuit {
        rows: matrix.len(),
        cols,
        matrix: matrix.to_vec(),
        max_shift,
        ops: new_ops,
        output_map,
        op_count,
        depth,
    }
}

/// Signed binary Horner fallback. A signed digit expansion can temporarily
/// require +2^63 even when the target fits (e.g. 2^63 - 1). Here every
/// register is a signed prefix of the row and can never overshoot a target.
/// Do not fold opposite signs: negating i64::MIN would break this invariant.
fn full_width(matrix: &[Vec<i64>], opts: CmmOptions) -> CmmCircuit {
    let cols = matrix[0].len();
    let mut dag = Dag::new(cols, opts.max_shift);
    dag.canon.clear();
    let zero = dag.add(0, 0, 0, 0, -1, None).0;
    let mut outs = Vec::with_capacity(matrix.len());
    for row in matrix {
        let mut bits = row.iter().fold(0u64, |mask, x| mask | x.unsigned_abs());
        // A single signed power of two only needs output wiring, including
        // -2^63. The shift cap applies to gate inputs, not free output wires.
        if bits.is_power_of_two() {
            let mut active = row.iter().enumerate().filter(|(_, x)| **x != 0);
            if let Some((j, &x)) = active.next() {
                if active.next().is_none() {
                    outs.push(CmmOutput {
                        target: row.clone(),
                        reg: Some(j),
                        shift: bits.trailing_zeros(),
                        sign: x.signum() as i8,
                    });
                    continue;
                }
            }
        }
        let mut reg = zero;
        let mut last = 0u32;
        while bits != 0 {
            let bit = 63 - bits.leading_zeros();
            let mask = 1u64 << bit;
            bits ^= mask;
            let mut gap = last.saturating_sub(bit);
            while gap > opts.max_shift {
                let shift = (gap - 1).min(opts.max_shift);
                reg = dag.add(reg, shift, reg, shift, 1, None).0;
                gap -= shift + 1;
            }
            for (j, &x) in row.iter().enumerate() {
                if x.unsigned_abs() & mask != 0 {
                    reg = if reg == zero && x > 0 {
                        j
                    } else {
                        dag.add(reg, gap, j, 0, x.signum() as i8, None).0
                    };
                    gap = 0;
                }
            }
            last = bit;
        }
        outs.push(CmmOutput {
            target: row.clone(),
            reg: (reg != zero).then_some(reg),
            shift: last,
            sign: i8::from(reg != zero),
        });
    }
    compact_cmm(matrix, cols, opts.max_shift, &dag.ops, &outs)
}

pub(super) fn synthesize_cmm_portfolio(matrix: &[Vec<i64>], opts: CmmOptions) -> CmmCircuit {
    // Below 2^62 every subset of a CSD expansion fits in signed 64 bits.
    if matrix
        .iter()
        .flatten()
        .any(|x| x.unsigned_abs() >= (1 << 62))
    {
        return full_width(matrix, opts);
    }
    let can_factor = matrix.len() >= 2 && matrix[0].len() >= 2;
    [(true, false), (false, false), (true, true)]
        .into_iter()
        .filter(|&(bf, _)| bf || can_factor)
        .map(|(bf, cm)| synth_mode(matrix, opts, bf, cm))
        .min_by_key(|c| {
            (
                opts.max_depth.filter(|&d| c.depth > d).map(|_| c.depth),
                c.op_count,
                c.depth,
            )
        })
        .expect("non-empty")
}
