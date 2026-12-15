//! Axiom 16 (`PassLinearInvariant`): exact zero-float pass-level piecewise-linear
//! polyhedral invariants with independent integer Farkas + Chvátal-Gomory certificates.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::cmp::Ordering;
use serde::Serialize;

use crate::l0::ehrhart::Rat;
use crate::l0::pass_polyhedron_pullback::{
    build_pullback_trace, collect_pullback_candidates, PULLBACK_TRACE_STEPS,
};
use crate::literal::step_ops_nat;
use crate::proof_cert::ProofError;

pub const MAX_POLY_WIDTH: usize = 16;
pub const MAX_POLY_OPS: usize = 36;
pub const MAX_POLY_BRANCHES: usize = 64;
pub const MAX_POLY_SPLITS: usize = 6;
pub const MAX_POLY_PREFIX: usize = 4;
const MAX_SIMPLEX_ITERS: usize = 160;

/// Single exact pass-level linear inequality `sum_v coeffs[v] * x_v >= rhs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PassLinearIneq {
    pub coeffs: Vec<i64>,
    pub rhs: String,
}

/// Exact integer Farkas (or Chvátal-Gomory rounded) witness for one branch/inequality or safety.
/// `denom > 0`: entailment; `denom == 0`: branch infeasibility (`0 >= slack >= 1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BranchFarkasWitness {
    pub denom: String,
    pub inv_mults: Vec<String>,
    pub region_mults: Vec<String>,
    pub nonneg_mults: Vec<String>,
    pub slack: String,
}

/// Complete, independently verifiable Axiom 16 pass-level polyhedral invariant certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PassLinearInvariantCert {
    pub prefix_steps: usize,
    pub inequalities: Vec<PassLinearIneq>,
    pub step_witnesses: Vec<Vec<BranchFarkasWitness>>,
    pub safety_witness: BranchFarkasWitness,
    pub active_branches: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CompiledPassBranch {
    pub region: Vec<(Vec<SignedInt>, SignedInt)>,
    pub map: Vec<Vec<SignedInt>>,
}

type LinRow = (Vec<SignedInt>, SignedInt);

// --- Exact integer & rational helpers (zero-float) ---

pub(crate) fn parse_nat_dec(s: &str) -> Option<Nat> {
    (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        .then(|| Nat::from_decimal_str(s).ok())
        .flatten()
}
pub(crate) fn parse_signed_dec(s: &str) -> Option<SignedInt> {
    match s.strip_prefix('-') {
        Some(rest) => Some(SignedInt::from_nat(&parse_nat_dec(rest)?).neg_ref()),
        None => Some(SignedInt::from_nat(&parse_nat_dec(s)?)),
    }
}
fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref()
    } else {
        x.clone()
    }
    .to_nat()
    .unwrap_or(Nat::ZERO)
}
fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}
fn lcm_nat(a: &Nat, b: &Nat) -> Nat {
    if a.is_zero() || b.is_zero() {
        Nat::ZERO
    } else {
        a.div_rem(&gcd_nat(a.clone(), b.clone())).0.mul_ref(b)
    }
}
fn vec_gcd_nat(v: &[SignedInt]) -> Nat {
    v.iter().fold(Nat::ZERO, |g, x| {
        if x.is_zero() || g.is_one() {
            g
        } else {
            gcd_nat(g, abs_nat(x))
        }
    })
}
fn cg_ceil_bound(b: &SignedInt, g: &Nat) -> SignedInt {
    if g.is_zero() || g.is_one() {
        return b.clone();
    }
    let gs = SignedInt::from_nat(g);
    b.neg_ref().div_floor(&gs).neg_ref().mul_ref(&gs)
}
fn rat_s(v: &SignedInt) -> Rat {
    Rat {
        num: v.clone(),
        den: Nat::ONE,
    }
}
fn rat_cmp(a: &Rat, b: &Rat) -> Ordering {
    a.num
        .mul_ref(&SignedInt::from_nat(&b.den))
        .cmp(&b.num.mul_ref(&SignedInt::from_nat(&a.den)))
}
fn rat_ceil_mult(val: &Rat, g: &Nat) -> SignedInt {
    if g.is_zero() {
        return val.num.div_floor(&SignedInt::from_nat(&val.den));
    }
    let dg = SignedInt::from_nat(&val.den.mul_ref(g));
    val.num
        .neg_ref()
        .div_floor(&dg)
        .neg_ref()
        .mul_ref(&SignedInt::from_nat(g))
}
fn dot_sn(w: &[SignedInt], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |a, (wi, xi)| {
        if wi.is_zero() || xi.is_zero() {
            a
        } else {
            a.add_ref(&wi.mul_ref(&SignedInt::from_nat(xi)))
        }
    })
}
fn dot_i64(w: &[i64], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |a, (&wi, xi)| {
        if wi == 0 || xi.is_zero() {
            a
        } else {
            a.add_ref(&SignedInt::from_i64(wi).mul_ref(&SignedInt::from_nat(xi)))
        }
    })
}
fn vec_mul_mat(w: &[SignedInt], mat: &[Vec<SignedInt>]) -> Vec<SignedInt> {
    let mut out = vec![SignedInt::ZERO; w.len()];
    for (i, wi) in w.iter().enumerate() {
        if !wi.is_zero() {
            for (j, mij) in mat[i].iter().enumerate() {
                if !mij.is_zero() {
                    out[j] = out[j].add_ref(&wi.mul_ref(mij));
                }
            }
        }
    }
    out
}
fn vec_neg(v: &[SignedInt]) -> Vec<SignedInt> {
    v.iter().map(SignedInt::neg_ref).collect()
}
fn vec_sub(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> {
    a.iter().zip(b).map(|(x, y)| x.sub_ref(y)).collect()
}
fn all_nonneg(v: &[SignedInt]) -> bool {
    v.iter().all(|x| !x.is_negative())
}
fn all_nonpos(v: &[SignedInt]) -> bool {
    v.iter().all(|x| !x.is_positive())
}

// --- Exact 1-Pass Piecewise-Linear Branch Compiler ---

#[derive(Clone)]
struct SymBranch {
    region: Vec<LinRow>,
    exprs: Vec<Vec<SignedInt>>,
    splits: usize,
}

fn add_reg(region: &mut Vec<LinRow>, a: Vec<SignedInt>, r: SignedInt) -> bool {
    if all_nonpos(&a) && r.is_positive() {
        return false;
    }
    let neg_a = vec_neg(&a);
    for (ea, er) in region.iter() {
        if *ea == neg_a && er.add_ref(&r).is_positive() {
            return false;
        }
        if *ea == a && *er >= r {
            return true;
        }
    }
    if all_nonneg(&a) && !r.is_positive() {
        return true;
    }
    region.push((a, r));
    true
}
fn add_reg_eq0(region: &mut Vec<LinRow>, a: &[SignedInt]) -> bool {
    add_reg(region, a.to_vec(), SignedInt::ZERO) && add_reg(region, vec_neg(a), SignedInt::ZERO)
}
fn apply_fire(exprs: &mut [Vec<SignedInt>], small: usize, big: Option<usize>, targets: &[u32]) {
    let w = exprs.len();
    let amt = core::mem::replace(&mut exprs[small], vec![SignedInt::ZERO; w]);
    if let Some(bg) = big {
        for (d, s) in exprs[bg].iter_mut().zip(&amt) {
            if !s.is_zero() {
                *d = d.sub_ref(s);
            }
        }
    }
    for &t in targets {
        for (d, s) in exprs[t as usize].iter_mut().zip(&amt) {
            if !s.is_zero() {
                *d = d.add_ref(s);
            }
        }
    }
}

/// Compile flat `ops` into an exhaustive partition of `Nat^width` into linear regions & maps.
pub(crate) fn compile_pass_branches(
    ops: &[CompactOp],
    width: usize,
) -> Option<Vec<CompiledPassBranch>> {
    if width == 0 || width > MAX_POLY_WIDTH || ops.len() > MAX_POLY_OPS {
        return None;
    }
    let id: Vec<Vec<SignedInt>> = (0..width)
        .map(|v| {
            let mut r = vec![SignedInt::ZERO; width];
            r[v] = SignedInt::ONE;
            r
        })
        .collect();
    let mut branches = vec![SymBranch {
        region: Vec::new(),
        exprs: id,
        splits: 0,
    }];
    for op in ops {
        let mut guards = Vec::new();
        for &g in op.guard_slice() {
            if !guards.contains(&(g as usize)) {
                guards.push(g as usize);
            }
        }
        let mut after_op = Vec::with_capacity(branches.len());
        for br in branches {
            let mut firing = vec![br];
            for &g in &guards {
                let mut next_f = Vec::new();
                for fb in firing {
                    let lg = fb.exprs[g].clone();
                    if all_nonpos(&lg) {
                        let mut skip = fb;
                        if add_reg_eq0(&mut skip.region, &lg) {
                            after_op.push(skip);
                        }
                        continue;
                    }
                    let (mut yes, mut no) = (fb.clone(), fb);
                    let (y_ok, n_ok) = (
                        add_reg(&mut yes.region, lg.clone(), SignedInt::ONE),
                        add_reg_eq0(&mut no.region, &lg),
                    );
                    if y_ok && n_ok {
                        if yes.splits >= MAX_POLY_SPLITS {
                            return None;
                        }
                        yes.splits += 1;
                        no.splits += 1;
                        next_f.push(yes);
                        after_op.push(no);
                    } else if y_ok {
                        next_f.push(yes);
                    } else if n_ok {
                        after_op.push(no);
                    }
                }
                firing = next_f;
                if after_op.len() + firing.len() > MAX_POLY_BRANCHES {
                    return None;
                }
            }
            for mut fb in firing {
                let tgts = op.target_slice();
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    apply_fire(&mut fb.exprs, op.sources[0] as usize, None, tgts);
                    after_op.push(fb);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (dba, dab) = (
                        vec_sub(&fb.exprs[b], &fb.exprs[a]),
                        vec_sub(&fb.exprs[a], &fb.exprs[b]),
                    );
                    if all_nonneg(&dba) {
                        apply_fire(&mut fb.exprs, a, Some(b), tgts);
                        after_op.push(fb);
                    } else if all_nonneg(&dab) {
                        apply_fire(&mut fb.exprs, b, Some(a), tgts);
                        after_op.push(fb);
                    } else {
                        let (mut ble, mut bgt) = (fb.clone(), fb);
                        let (le_ok, gt_ok) = (
                            add_reg(&mut ble.region, dba, SignedInt::ZERO),
                            add_reg(&mut bgt.region, dab, SignedInt::ONE),
                        );
                        if le_ok && gt_ok {
                            if ble.splits >= MAX_POLY_SPLITS {
                                return None;
                            }
                            ble.splits += 1;
                            bgt.splits += 1;
                        }
                        if le_ok {
                            apply_fire(&mut ble.exprs, a, Some(b), tgts);
                            after_op.push(ble);
                        }
                        if gt_ok {
                            apply_fire(&mut bgt.exprs, b, Some(a), tgts);
                            after_op.push(bgt);
                        }
                    }
                }
                if after_op.len() > MAX_POLY_BRANCHES {
                    return None;
                }
            }
        }
        branches = after_op;
    }
    Some(
        branches
            .into_iter()
            .map(|b| CompiledPassBranch {
                region: b.region,
                map: b.exprs,
            })
            .collect(),
    )
}

// --- Independent Solver-Free Exact Integer Micro-Verifier ---

fn accum_mults(
    mults: &[String],
    rows: &[LinRow],
    rhs_lin: &mut [SignedInt],
    b_const: &mut SignedInt,
) -> Result<(), ProofError> {
    if mults.len() != rows.len() {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    for (ms, (a, c)) in mults.iter().zip(rows) {
        let m = parse_nat_dec(ms).ok_or(ProofError::InvalidFarkasCertificate)?;
        if m.is_zero() {
            continue;
        }
        let mi = SignedInt::from_nat(&m);
        for (dst, coeff) in rhs_lin.iter_mut().zip(a) {
            if !coeff.is_zero() {
                *dst = dst.add_ref(&mi.mul_ref(coeff));
            }
        }
        if !c.is_zero() {
            *b_const = b_const.add_ref(&mi.mul_ref(c));
        }
    }
    Ok(())
}

fn verify_single_witness(
    width: usize,
    inv: &[LinRow],
    region: &[LinRow],
    target_w: &[SignedInt],
    target_c: &SignedInt,
    w: &BranchFarkasWitness,
    allow_infeasible: bool,
) -> Result<bool, ProofError> {
    let err = ProofError::InvalidFarkasCertificate;
    if w.nonneg_mults.len() != width {
        return Err(err);
    }
    let (denom, slack) = (
        parse_nat_dec(&w.denom).ok_or(err.clone())?,
        parse_nat_dec(&w.slack).ok_or(err.clone())?,
    );
    let (mut rhs_lin, mut b_const) = (vec![SignedInt::ZERO; width], SignedInt::ZERO);
    accum_mults(&w.inv_mults, inv, &mut rhs_lin, &mut b_const)?;
    accum_mults(&w.region_mults, region, &mut rhs_lin, &mut b_const)?;
    for (v, ms) in w.nonneg_mults.iter().enumerate() {
        let m = parse_nat_dec(ms).ok_or(err.clone())?;
        if !m.is_zero() {
            rhs_lin[v] = rhs_lin[v].add_ref(&SignedInt::from_nat(&m));
        }
    }
    if denom.is_zero() {
        if !allow_infeasible
            || slack.is_zero()
            || !rhs_lin.iter().all(SignedInt::is_zero)
            || b_const != SignedInt::from_nat(&slack)
        {
            return Err(err);
        }
        return Ok(false);
    }
    let d_i = SignedInt::from_nat(&denom);
    let lhs_lin: Vec<SignedInt> = target_w.iter().map(|c| d_i.mul_ref(c)).collect();
    if lhs_lin != rhs_lin {
        return Err(err);
    }
    let b_eff = cg_ceil_bound(&b_const, &vec_gcd_nat(&lhs_lin));
    if b_eff.sub_ref(&d_i.mul_ref(target_c)) != SignedInt::from_nat(&slack) {
        return Err(err);
    }
    Ok(true)
}

/// Independently verify an Axiom 16 `PassLinearInvariantCert` in exact arbitrary-precision integer
/// arithmetic (100% solver-free).
pub fn verify_pass_linear_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    cert: &PassLinearInvariantCert,
) -> Result<(), ProofError> {
    if width == 0 || width > MAX_POLY_WIDTH || initial.len() != width || stop_var >= width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    if ops.len() > MAX_POLY_OPS
        || cert.prefix_steps > MAX_POLY_PREFIX
        || cert.inequalities.is_empty()
    {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    let mut inv: Vec<LinRow> = Vec::with_capacity(cert.inequalities.len());
    for ineq in &cert.inequalities {
        if ineq.coeffs.len() != width {
            return Err(ProofError::DimensionMismatch);
        }
        inv.push((
            ineq.coeffs
                .iter()
                .map(|&c| SignedInt::from_i64(c))
                .collect(),
            parse_signed_dec(&ineq.rhs).ok_or(ProofError::InvalidFarkasCertificate)?,
        ));
    }
    let mut cur = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut cur);
        if cur[stop_var].is_zero() {
            return Err(ProofError::InvalidFarkasCertificate);
        }
    }
    if inv.iter().any(|(w, c)| dot_sn(w, &cur) < *c) {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    let branches = compile_pass_branches(ops, width).ok_or(ProofError::InvalidFarkasCertificate)?;
    if branches.len() != cert.step_witnesses.len() {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    let mut active_count = 0usize;
    for (br, bw) in branches.iter().zip(&cert.step_witnesses) {
        if bw.len() != inv.len() {
            return Err(ProofError::InvalidFarkasCertificate);
        }
        let mut br_feas = false;
        for (j, wit) in bw.iter().enumerate() {
            let tw = vec_mul_mat(&inv[j].0, &br.map);
            br_feas |= verify_single_witness(width, &inv, &br.region, &tw, &inv[j].1, wit, true)?;
        }
        if br_feas {
            active_count += 1;
        }
    }
    if active_count != cert.active_branches {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    let mut sv_w = vec![SignedInt::ZERO; width];
    sv_w[stop_var] = SignedInt::ONE;
    verify_single_witness(
        width,
        &inv,
        &[],
        &sv_w,
        &SignedInt::ONE,
        &cert.safety_witness,
        false,
    )?;
    Ok(())
}

// --- Exact Rational Linear Algebra & Dual Bland Simplex Farkas Finder ---

mod farkas;
use farkas::{left_nullspace, solve_dual_farkas};

fn push_cand(cands: &mut Vec<(Vec<i64>, SignedInt)>, w: Vec<i64>, c: SignedInt) {
    if w.iter().any(|&x| x != 0) && !cands.iter().any(|(ew, ec)| *ew == w && *ec == c) {
        cands.push((w, c));
    }
}

fn active_delta_rows(maps: &[&[Vec<SignedInt>]], active: &[usize]) -> Vec<Vec<SignedInt>> {
    let mut rows = Vec::new();
    for mat in maps {
        for &col_v in active {
            let row: Vec<SignedInt> = active
                .iter()
                .map(|&rv| {
                    if rv == col_v {
                        mat[rv][col_v].sub_ref(&SignedInt::ONE)
                    } else {
                        mat[rv][col_v].clone()
                    }
                })
                .collect();
            if row.iter().any(|x| !x.is_zero()) {
                rows.push(row);
            }
        }
    }
    rows
}

fn collect_candidates(
    branches: &[CompiledPassBranch],
    width: usize,
    s0: &[Nat],
    s1: &[Nat],
    stop_var: usize,
) -> Vec<(Vec<i64>, SignedInt)> {
    let mut cands = Vec::new();
    let zero_vars: Vec<bool> = (0..width)
        .map(|v| {
            s0[v].is_zero()
                && branches
                    .iter()
                    .all(|b| b.map[v].iter().all(SignedInt::is_zero))
        })
        .collect();
    let active: Vec<usize> = (0..width).filter(|&v| !zero_vars[v]).collect();
    for (v, &is_z) in zero_vars.iter().enumerate() {
        if is_z {
            let mut w = vec![0i64; width];
            w[v] = -1;
            push_cand(&mut cands, w, SignedInt::ZERO);
        }
    }
    let add_pair = |cands: &mut Vec<(Vec<i64>, SignedInt)>, full: Vec<i64>, orient_sv: bool| {
        let mut f = full;
        if orient_sv && f[stop_var] < 0 {
            for x in &mut f {
                *x = -*x;
            }
        }
        let val = dot_i64(&f, s0);
        if orient_sv && f[stop_var] > 0 {
            if val.is_positive() {
                push_cand(cands, f, val);
            }
        } else {
            let neg: Vec<i64> = f.iter().map(|&x| -x).collect();
            push_cand(cands, f, val.clone());
            push_cand(cands, neg, val.neg_ref());
        }
    };
    let all_maps: Vec<&[Vec<SignedInt>]> = branches.iter().map(|b| b.map.as_slice()).collect();
    for bv in left_nullspace(&active_delta_rows(&all_maps, &active), active.len()) {
        let mut full = vec![0i64; width];
        for (i, &v) in active.iter().enumerate() {
            full[v] = bv[i];
        }
        add_pair(&mut cands, full, false);
    }
    for v in 0..width {
        if !s0[v].is_zero()
            && branches.iter().all(|b| {
                b.map[v][v] >= SignedInt::ONE
                    && (0..width).all(|u| u == v || !b.map[v][u].is_negative())
            })
        {
            let mut w = vec![0i64; width];
            w[v] = 1;
            push_cand(&mut cands, w, SignedInt::from_nat(&s0[v]));
        }
    }
    let mut doms = Vec::new();
    for st in [s0, s1] {
        if let Some(bi) = branches
            .iter()
            .position(|b| b.region.iter().all(|(a, r)| dot_sn(a, st) >= *r))
        {
            if !doms.contains(&bi) {
                doms.push(bi);
            }
        }
    }
    for bi in doms {
        let b = &branches[bi];
        for bv in left_nullspace(
            &active_delta_rows(&[b.map.as_slice()], &active),
            active.len(),
        ) {
            let mut full = vec![0i64; width];
            for (i, &v) in active.iter().enumerate() {
                full[v] = bv[i];
            }
            add_pair(&mut cands, full, true);
        }
        let dx_sv = dot_sn(&b.map[stop_var], s0).sub_ref(&SignedInt::from_nat(&s0[stop_var]));
        if dx_sv.is_negative() {
            let a_mag = abs_nat(&dx_sv);
            for &u in &active {
                if u == stop_var {
                    continue;
                }
                let dx_u = dot_sn(&b.map[u], s0).sub_ref(&SignedInt::from_nat(&s0[u]));
                if !dx_u.is_negative() {
                    continue;
                }
                let b_mag = abs_nat(&dx_u);
                let g = gcd_nat(a_mag.clone(), b_mag.clone());
                if let (Some(ca), Some(cb)) =
                    (b_mag.div_rem(&g).0.to_u64(), a_mag.div_rem(&g).0.to_u64())
                {
                    if ca > 0 && cb > 0 && ca <= 1000 && cb <= 1000 {
                        let mut w = vec![0i64; width];
                        w[stop_var] = ca as i64;
                        w[u] = -(cb as i64);
                        let val = dot_i64(&w, s0);
                        if val.is_positive() {
                            push_cand(&mut cands, w, val);
                        }
                    }
                }
            }
        }
    }
    let mut sv_e = vec![0i64; width];
    sv_e[stop_var] = 1;
    push_cand(&mut cands, sv_e.clone(), SignedInt::ONE);
    if s0[stop_var] > Nat::ONE {
        push_cand(&mut cands, sv_e, SignedInt::from_nat(&s0[stop_var]));
    }
    cands
}

fn minimize_cert(
    prefix_steps: usize,
    cands: &[(Vec<i64>, SignedInt)],
    step_wits: &[Vec<BranchFarkasWitness>],
    safety_wit: &BranchFarkasWitness,
) -> PassLinearInvariantCert {
    let (m, mut used) = (
        cands.len(),
        safety_wit
            .inv_mults
            .iter()
            .map(|s| s != "0")
            .collect::<Vec<_>>(),
    );
    loop {
        let mut changed = false;
        for j in 0..m {
            if !used[j] {
                continue;
            }
            for bw in step_wits {
                for (k, ms) in bw[j].inv_mults.iter().enumerate() {
                    if ms != "0" && !used[k] {
                        used[k] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let kept: Vec<usize> = (0..m).filter(|&i| used[i]).collect();
    let filt = |w: &BranchFarkasWitness| BranchFarkasWitness {
        denom: w.denom.clone(),
        inv_mults: kept.iter().map(|&k| w.inv_mults[k].clone()).collect(),
        region_mults: w.region_mults.clone(),
        nonneg_mults: w.nonneg_mults.clone(),
        slack: w.slack.clone(),
    };
    let mut active_branches = 0usize;
    let step_witnesses: Vec<Vec<BranchFarkasWitness>> = step_wits
        .iter()
        .map(|bw| {
            let row: Vec<BranchFarkasWitness> = kept.iter().map(|&j| filt(&bw[j])).collect();
            if row.iter().any(|w| w.denom != "0") {
                active_branches += 1;
            }
            row
        })
        .collect();
    PassLinearInvariantCert {
        prefix_steps,
        inequalities: kept
            .iter()
            .map(|&k| PassLinearIneq {
                coeffs: cands[k].0.clone(),
                rhs: cands[k].1.to_string(),
            })
            .collect(),
        step_witnesses,
        safety_witness: filt(safety_wit),
        active_branches,
    }
}

fn solve_polyhedron_cands(
    ops: &[CompactOp],
    branches: &[CompiledPassBranch],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    prefix_steps: usize,
    mut cands: Vec<(Vec<i64>, SignedInt)>,
) -> Option<PassLinearInvariantCert> {
    let (mut relaxed, mut final_wits) = (vec![false; cands.len()], None);
    while !cands.is_empty() {
        let m = cands.len();
        let inv_prem: Vec<LinRow> = cands
            .iter()
            .map(|(w, c)| {
                (
                    w.iter().map(|&x| SignedInt::from_i64(x)).collect(),
                    c.clone(),
                )
            })
            .collect();
        let (mut all_wits, mut failed) = (Vec::with_capacity(branches.len()), None);
        for br in branches {
            let mut prem = inv_prem.clone();
            prem.extend(br.region.iter().cloned());
            let (mut bw, mut cached_inf) = (Vec::with_capacity(m), None::<BranchFarkasWitness>);
            for (j, (iw, ic)) in inv_prem.iter().enumerate() {
                if let Some(ref inf) = cached_inf {
                    bw.push(inf.clone());
                    continue;
                }
                let tw = vec_mul_mat(iw, &br.map);
                if let Some(wit) =
                    solve_dual_farkas(&prem, &tw, ic, width, m, br.region.len(), true)
                {
                    if wit.denom == "0" {
                        cached_inf = Some(wit.clone());
                    }
                    bw.push(wit);
                } else {
                    failed = Some((j, vec_gcd_nat(&tw)));
                    break;
                }
            }
            if failed.is_some() {
                break;
            }
            all_wits.push(bw);
        }
        if let Some((fi, g_tgt)) = failed {
            if !relaxed[fi] && g_tgt > Nat::ONE {
                let gs = SignedInt::from_nat(&g_tgt);
                let rounded = cands[fi].1.div_floor(&gs).mul_ref(&gs);
                if rounded < cands[fi].1 && (cands[fi].0[stop_var] <= 0 || rounded.is_positive()) {
                    cands[fi].1 = rounded;
                    relaxed[fi] = true;
                    continue;
                }
            }
            cands.remove(fi);
            relaxed.remove(fi);
        } else {
            final_wits = Some(all_wits);
            break;
        }
    }
    let step_wits = final_wits?;
    let inv_prem: Vec<LinRow> = cands
        .iter()
        .map(|(w, c)| {
            (
                w.iter().map(|&x| SignedInt::from_i64(x)).collect(),
                c.clone(),
            )
        })
        .collect();
    let mut sv_w = vec![SignedInt::ZERO; width];
    sv_w[stop_var] = SignedInt::ONE;
    let sw = solve_dual_farkas(
        &inv_prem,
        &sv_w,
        &SignedInt::ONE,
        width,
        cands.len(),
        0,
        false,
    )?;
    let cert = minimize_cert(prefix_steps, &cands, &step_wits, &sw);
    verify_pass_linear_cert(ops, width, initial, stop_var, &cert)
        .ok()
        .map(|()| cert)
}

/// Attempt to discover and independently certify a pass-level piecewise-linear polyhedral
/// invariant (`Axiom 16`) proving `state[stop_var] > 0` for all `t >= 0`.
#[must_use]
pub fn try_prove_never_pass_linear(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PassLinearInvariantCert> {
    if width == 0
        || width > MAX_POLY_WIDTH
        || ops.len() > MAX_POLY_OPS
        || initial.len() != width
        || stop_var >= width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let branches = compile_pass_branches(ops, width)?;
    let traj = build_pullback_trace(
        ops,
        initial,
        stop_var,
        MAX_POLY_PREFIX + PULLBACK_TRACE_STEPS + 1,
    )?;
    let max_pfx = MAX_POLY_PREFIX.min(traj.len().saturating_sub(2));
    for pfx in 0..=max_pfx {
        let cands = collect_candidates(&branches, width, &traj[pfx], &traj[pfx + 1], stop_var);
        if let Some(cert) =
            solve_polyhedron_cands(ops, &branches, width, initial, stop_var, pfx, cands)
        {
            return Some(cert);
        }
    }
    for pfx in 0..=max_pfx {
        let s0 = &traj[pfx];
        let mut cands = collect_candidates(&branches, width, s0, &traj[pfx + 1], stop_var);
        let active: Vec<usize> = (0..width)
            .filter(|&v| {
                !(s0[v].is_zero()
                    && branches
                        .iter()
                        .all(|b| b.map[v].iter().all(SignedInt::is_zero)))
            })
            .collect();
        let end = (pfx + PULLBACK_TRACE_STEPS + 1).min(traj.len());
        for (w, rhs) in
            collect_pullback_candidates(&branches, &active, &traj[pfx..end], stop_var, width)
        {
            push_cand(&mut cands, w, rhs);
        }
        if let Some(cert) =
            solve_polyhedron_cands(ops, &branches, width, initial, stop_var, pfx, cands)
        {
            return Some(cert);
        }
    }
    None
}
