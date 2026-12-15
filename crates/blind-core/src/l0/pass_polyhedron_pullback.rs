//! Symbolic pullback, zero/equality/small-ratio candidate generation, `T^2` branch composition,
//! and finite-state modular guard discovery/verification for Axiom 16 (`PassLinearInvariant`).

use blind_bigint::{Nat, SignedInt};
use std::collections::{BTreeSet, VecDeque};

use crate::l0::pass_polyhedron::{
    abs_nat, add_reg, dot_i64, dot_sn, gcd_nat, unit_i, vec_mul_mat, CompiledPassBranch,
    PassModularGuard, MAX_POLY_BRANCHES,
};
use crate::proof_cert::ProofError;

pub const PULLBACK_TRACE_STEPS: usize = 8;
pub const MAX_PULLBACK_CANDS: usize = 64;
const MAX_MODULAR_TUPLES: usize = 64;

fn pullback_one(
    w: &[i64],
    map: &[Vec<SignedInt>],
    act: &[usize],
    tr: &[Vec<Nat>],
) -> Option<Vec<i64>> {
    let mut raw = vec![SignedInt::ZERO; w.len()];
    for (i, &wi) in w.iter().enumerate().filter(|&(_, &c)| c != 0) {
        let ws = SignedInt::from_i64(wi);
        for &j in act.iter().filter(|&&j| !map[i][j].is_zero()) {
            raw[j] = raw[j].add_ref(&ws.mul_ref(&map[i][j]));
        }
    }
    let mut g = Nat::ZERO;
    for x in &raw {
        if !x.is_zero() && !g.is_one() {
            g = gcd_nat(g, abs_nat(x));
        }
    }
    if g.is_zero() {
        return None;
    }
    let (gs, mut out, mut pos) = (SignedInt::from_nat(&g), Vec::with_capacity(w.len()), false);
    for x in &raw {
        let SignedInt::Small(v) = x.div_floor(&gs) else {
            return None;
        };
        let v = i64::try_from(v).ok().filter(|v| v.abs() <= 16)?;
        pos |= v > 0;
        out.push(v);
    }
    (pos && tr.iter().all(|s| dot_i64(&out, s) >= SignedInt::ONE)).then_some(out)
}

fn push_u(out: &mut Vec<(Vec<i64>, SignedInt)>, w: Vec<i64>, rhs: SignedInt) -> bool {
    if out.len() >= MAX_PULLBACK_CANDS || out.iter().any(|(ew, ec)| *ew == w && *ec == rhs) {
        return false;
    }
    out.push((w, rhs));
    true
}
/// Simulate `[init, T(init), ..., T^n(init)]`, returning `None` if `sv` hits `0`.
pub(crate) fn build_pullback_trace(
    ops: &[blind_ir::CompactOp],
    init: &[Nat],
    sv: usize,
    max_steps: usize,
) -> Option<Vec<Vec<Nat>>> {
    let cap = init.iter().map(Nat::bit_len).max().unwrap_or(0) + 2048;
    let (mut traj, mut cur) = (vec![init.to_vec()], init.to_vec());
    for _ in 0..max_steps {
        crate::literal::step_ops_nat(ops, &mut cur);
        if cur[sv].is_zero() {
            return None;
        }
        let over = cur.iter().any(|v| v.bit_len() > cap);
        traj.push(cur.clone());
        if over {
            break;
        }
    }
    Some(traj)
}
/// Collect zero-pinning, equality-pinning, positive unit seeds, 1-/2-step pullbacks,
/// and tight small-ratio candidates `a*x_i - b*x_j >= c` (`1 <= a,b <= 4`) valid on `tr`.
#[must_use]
pub(crate) fn collect_pullback_candidates(
    brs: &[CompiledPassBranch],
    active: &[usize],
    tr: &[Vec<Nat>],
    sv: usize,
    w: usize,
) -> Vec<(Vec<i64>, SignedInt)> {
    if w == 0 || active.is_empty() || tr.is_empty() || brs.is_empty() {
        return Vec::new();
    }
    let mut vis = Vec::new();
    for st in tr {
        if let Some(bi) = brs
            .iter()
            .position(|b| b.region.iter().all(|(a, r)| dot_sn(a, st) >= *r))
        {
            if !vis.contains(&bi) {
                vis.push(bi);
            }
        }
    }
    if vis.is_empty() {
        return Vec::new();
    }
    let (mut out, mut zp) = (Vec::with_capacity(MAX_PULLBACK_CANDS), vec![false; w]);
    for (v, z) in zp.iter_mut().enumerate() {
        if tr.iter().all(|s| s[v].is_zero()) {
            *z = true;
            push_u(&mut out, unit_i(w, v, -1), SignedInt::ZERO);
        }
    }
    let act: Vec<usize> = active.iter().copied().filter(|&v| v < w).collect();
    let nz: Vec<usize> = act.iter().copied().filter(|&v| !zp[v]).collect();
    let mut front = Vec::new();
    for v in core::iter::once(sv).chain(nz.iter().copied().filter(|&v| v != sv)) {
        if act.contains(&v) && tr.iter().all(|s| !s[v].is_zero()) {
            let e = unit_i(w, v, 1);
            if push_u(&mut out, e.clone(), SignedInt::ONE) {
                front.push(e);
            }
        }
    }
    for _ in 0..2 {
        let mut next = Vec::new();
        for cw in &front {
            for &bi in &vis {
                if let Some(pw) = pullback_one(cw, &brs[bi].map, &act, tr) {
                    if push_u(&mut out, pw.clone(), SignedInt::ONE) {
                        next.push(pw);
                    }
                }
            }
        }
        front = next;
    }
    for &i in &nz {
        for &j in nz.iter().filter(|&&j| j != i) {
            if tr.iter().all(|s| s[i] == s[j]) {
                let mut e = vec![0i64; w];
                (e[i], e[j]) = (1, -1);
                push_u(&mut out, e, SignedInt::ZERO);
                continue;
            }
            let mut added = 0usize;
            for (a, b) in (1i64..=4).flat_map(|a| (1i64..=4).map(move |b| (a, b))) {
                if added >= 2 || (a & 1 == 0 && b & 1 == 0) || (a == b && a > 1) {
                    continue;
                }
                let mut v = vec![0i64; w];
                (v[i], v[j]) = (a, -b);
                if tr.iter().all(|s| !dot_i64(&v, s).is_negative()) {
                    let pos = tr.iter().all(|s| dot_i64(&v, s).is_positive());
                    let r = [SignedInt::ZERO, SignedInt::ONE][usize::from(pos)].clone();
                    added += usize::from(push_u(&mut out, v, r));
                }
            }
        }
    }
    out
}
/// Compose `T^2` linear branches for every `(b1, b2)` with `b1 in feas_b1`.
pub(crate) fn compose_step2_branches(
    b1s: &[CompiledPassBranch],
    fb1: &[usize],
    w: usize,
) -> Option<Vec<CompiledPassBranch>> {
    let mut out = Vec::new();
    for &i1 in fb1 {
        let b1 = &b1s[i1];
        for b2 in b1s {
            let mut reg = b1.region.clone();
            if b2
                .region
                .iter()
                .all(|(a, r)| add_reg(&mut reg, vec_mul_mat(a, &b1.map), r.clone()))
            {
                let map = (0..w).map(|v| vec_mul_mat(&b2.map[v], &b1.map)).collect();
                out.push(CompiledPassBranch { region: reg, map });
                if out.len() > MAX_POLY_BRANCHES {
                    return None;
                }
            }
        }
    }
    Some(out)
}

#[inline]
pub(crate) fn signed_rem_euclid(x: &SignedInt, m: u64) -> u64 {
    if !x.is_negative() {
        return x.to_nat().unwrap().div_rem_u64(m).1;
    }
    (m - x.neg_ref().to_nat().unwrap().div_rem_u64(m).1) % m
}
pub(crate) fn eval_branch_row_mod(row: &[SignedInt], tv: &[usize], tup: &[u64], m: u64) -> u64 {
    let mut acc = 0u64;
    for (i, &u) in tv.iter().enumerate() {
        if tup[i] != 0 && !row[u].is_zero() {
            acc = (acc + (signed_rem_euclid(&row[u], m) * tup[i]) % m) % m;
        }
    }
    acc
}
fn step_tup(br: &CompiledPassBranch, tv: &[usize], tup: &[u64], m: u64) -> Vec<u64> {
    tv.iter()
        .map(|&v| eval_branch_row_mod(&br.map[v], tv, tup, m))
        .collect()
}
pub(crate) fn branch_eq_zero_rows<'a>(
    br: &'a CompiledPassBranch,
    pz: &[bool],
) -> Vec<&'a [SignedInt]> {
    let mut out = Vec::new();
    for (i, (a, r)) in br.region.iter().enumerate() {
        if r.is_zero() {
            for (b, rb) in &br.region[i + 1..] {
                if rb.is_zero()
                    && a.len() == b.len()
                    && (0..a.len()).all(|u| pz[u] || a[u].add_ref(&b[u]).is_zero())
                {
                    out.push(a.as_slice());
                    break;
                }
            }
        }
    }
    out
}
pub(crate) fn is_branch_mod_infeasible(
    mg: &PassModularGuard,
    br: &CompiledPassBranch,
    w: usize,
    pz: &[bool],
) -> bool {
    let (m, tv, ats) = (mg.modulus, &mg.tracked_vars, &mg.allowed_tuples);
    let cl = |a: &[SignedInt]| {
        (0..w).all(|u| pz[u] || tv.binary_search(&u).is_ok() || signed_rem_euclid(&a[u], m) == 0)
    };
    branch_eq_zero_rows(br, pz)
        .into_iter()
        .any(|a| cl(a) && ats.iter().all(|t| eval_branch_row_mod(a, tv, t, m) != 0))
}
pub(crate) fn verify_mod_guard_init(
    mg: &PassModularGuard,
    w: usize,
    cur: &[Nat],
) -> Result<(), ProofError> {
    let (err, m, tv) = (
        ProofError::InvalidFarkasCertificate,
        mg.modulus,
        &mg.tracked_vars,
    );
    let (nv, ats) = (&mg.nonzero_vars, &mg.allowed_tuples);
    let inc = |xs: &[usize]| xs.windows(2).all(|x| x[0] < x[1]);
    let bad_hdr = !(2..=8).contains(&m)
        || !(1..=4).contains(&tv.len())
        || !inc(tv)
        || tv.iter().any(|&v| v >= w)
        || nv.is_empty()
        || !inc(nv)
        || !(1..=MAX_MODULAR_TUPLES).contains(&ats.len())
        || !ats.windows(2).all(|x| x[0] < x[1]);
    if bad_hdr || nv.iter().any(|v| tv.binary_search(v).is_err()) {
        return Err(err);
    }
    let mut nzm = 0u8;
    for v in nv {
        nzm |= 1 << tv.binary_search(v).unwrap();
    }
    let init: Vec<u64> = tv.iter().map(|&v| cur[v].div_rem_u64(m).1).collect();
    let bad = |t: &Vec<u64>| {
        t.len() != tv.len() || (0..t.len()).any(|p| t[p] >= m || ((nzm >> p) & 1 != 0 && t[p] == 0))
    };
    if ats.iter().any(bad) || ats.binary_search(&init).is_err() {
        return Err(err);
    }
    Ok(())
}
pub(crate) fn verify_mod_guard_branch(
    mg: &PassModularGuard,
    br: &CompiledPassBranch,
    w: usize,
    pz: &[bool],
) -> Result<(), ProofError> {
    if is_branch_mod_infeasible(mg, br, w, pz) {
        return Ok(());
    }
    let (m, tv, ats) = (mg.modulus, &mg.tracked_vars, &mg.allowed_tuples);
    let leak = |&v: &usize| {
        (0..w).any(|u| {
            !pz[u] && tv.binary_search(&u).is_err() && signed_rem_euclid(&br.map[v][u], m) != 0
        })
    };
    let miss = |t: &Vec<u64>| ats.binary_search(&step_tup(br, tv, t, m)).is_err();
    if tv.iter().any(leak) || ats.iter().any(miss) {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    Ok(())
}
fn mark_row(r: &[SignedInt], pz: &[bool], cone: &mut [bool]) -> bool {
    let mut ch = false;
    for (u, c) in cone.iter_mut().enumerate() {
        if !*c && !pz[u] && !r[u].is_zero() {
            *c = true;
            ch = true;
        }
    }
    ch
}
pub(crate) fn discover_modular_guard(
    feas: &[&CompiledPassBranch],
    w: usize,
    cur: &[Nat],
    pz: &[bool],
    fv: &[usize],
) -> Option<PassModularGuard> {
    if feas.is_empty() || !(1..=2).contains(&fv.len()) || fv.iter().any(|&v| v >= w || pz[v]) {
        return None;
    }
    let eqs: Vec<Vec<&[SignedInt]>> = feas.iter().map(|b| branch_eq_zero_rows(b, pz)).collect();
    let mut cone = vec![false; w];
    fv.iter().for_each(|&v| cone[v] = true);
    let mut ch = true;
    while ch {
        ch = false;
        for (bi, br) in feas.iter().enumerate() {
            for v in 0..w {
                ch |= cone[v] && mark_row(&br.map[v], pz, &mut cone);
            }
            for r in &eqs[bi] {
                ch |= mark_row(r, pz, &mut cone);
            }
        }
    }
    let tv: Vec<usize> = (0..w).filter(|&v| cone[v]).collect();
    if !(1..=4).contains(&tv.len()) {
        return None;
    }
    let nzp: Vec<usize> = fv.iter().map(|v| tv.binary_search(v).unwrap()).collect();
    'm: for m in 2u64..=4 {
        let start: Vec<u64> = tv.iter().map(|&v| cur[v].div_rem_u64(m).1).collect();
        if nzp.iter().any(|&p| start[p] == 0) {
            continue;
        }
        let (mut seen, mut q) = (BTreeSet::from([start.clone()]), VecDeque::from([start]));
        while let Some(tup) = q.pop_front() {
            for (bi, br) in feas.iter().enumerate() {
                if eqs[bi]
                    .iter()
                    .any(|a| eval_branch_row_mod(a, &tv, &tup, m) != 0)
                {
                    continue;
                }
                let nx = step_tup(br, &tv, &tup, m);
                let bad = nzp.iter().any(|&p| nx[p] == 0)
                    || seen.len() >= MAX_MODULAR_TUPLES && !seen.contains(&nx);
                if bad {
                    continue 'm;
                }
                if seen.insert(nx.clone()) {
                    q.push_back(nx);
                }
            }
        }
        let mut nonzero_vars = fv.to_vec();
        nonzero_vars.sort_unstable();
        return Some(PassModularGuard {
            modulus: m,
            tracked_vars: tv,
            nonzero_vars,
            allowed_tuples: seen.into_iter().collect(),
        });
    }
    None
}
