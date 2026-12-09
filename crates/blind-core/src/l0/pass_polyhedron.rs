//! Axiom 16 (`PassLinearInvariant`): exact zero-float pass-level piecewise-linear
//! polyhedral invariants with independent integer Farkas + Chvátal-Gomory certificates.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::cmp::Ordering;
use serde::Serialize;

use crate::l0::ehrhart::Rat;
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
    (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())).then(|| Nat::from_decimal_str(s).ok()).flatten()
}
pub(crate) fn parse_signed_dec(s: &str) -> Option<SignedInt> {
    match s.strip_prefix('-') {
        Some(rest) => Some(SignedInt::from_nat(&parse_nat_dec(rest)?).neg_ref()),
        None => Some(SignedInt::from_nat(&parse_nat_dec(s)?)),
    }
}
fn abs_nat(x: &SignedInt) -> Nat { if x.is_negative() { x.neg_ref() } else { x.clone() }.to_nat().unwrap_or(Nat::ZERO) }
fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() { let r = a.div_rem(&b).1; a = b; b = r; }
    a
}
fn lcm_nat(a: &Nat, b: &Nat) -> Nat {
    if a.is_zero() || b.is_zero() { Nat::ZERO } else { a.div_rem(&gcd_nat(a.clone(), b.clone())).0.mul_ref(b) }
}
fn vec_gcd_nat(v: &[SignedInt]) -> Nat {
    v.iter().fold(Nat::ZERO, |g, x| if x.is_zero() || g.is_one() { g } else { gcd_nat(g, abs_nat(x)) })
}
fn cg_ceil_bound(b: &SignedInt, g: &Nat) -> SignedInt {
    if g.is_zero() || g.is_one() { return b.clone(); }
    let gs = SignedInt::from_nat(g);
    b.neg_ref().div_floor(&gs).neg_ref().mul_ref(&gs)
}
fn rat_s(v: &SignedInt) -> Rat { Rat { num: v.clone(), den: Nat::ONE } }
fn rat_cmp(a: &Rat, b: &Rat) -> Ordering {
    a.num.mul_ref(&SignedInt::from_nat(&b.den)).cmp(&b.num.mul_ref(&SignedInt::from_nat(&a.den)))
}
fn rat_ceil_mult(val: &Rat, g: &Nat) -> SignedInt {
    if g.is_zero() { return val.num.div_floor(&SignedInt::from_nat(&val.den)); }
    let dg = SignedInt::from_nat(&val.den.mul_ref(g));
    val.num.neg_ref().div_floor(&dg).neg_ref().mul_ref(&SignedInt::from_nat(g))
}
fn dot_sn(w: &[SignedInt], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |a, (wi, xi)| if wi.is_zero() || xi.is_zero() { a } else { a.add_ref(&wi.mul_ref(&SignedInt::from_nat(xi))) })
}
fn dot_i64(w: &[i64], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |a, (&wi, xi)| if wi == 0 || xi.is_zero() { a } else { a.add_ref(&SignedInt::from_i64(wi).mul_ref(&SignedInt::from_nat(xi))) })
}
fn vec_mul_mat(w: &[SignedInt], mat: &[Vec<SignedInt>]) -> Vec<SignedInt> {
    let mut out = vec![SignedInt::ZERO; w.len()];
    for (i, wi) in w.iter().enumerate() {
        if !wi.is_zero() { for (j, mij) in mat[i].iter().enumerate() { if !mij.is_zero() { out[j] = out[j].add_ref(&wi.mul_ref(mij)); } } }
    }
    out
}
fn vec_neg(v: &[SignedInt]) -> Vec<SignedInt> { v.iter().map(SignedInt::neg_ref).collect() }
fn vec_sub(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> { a.iter().zip(b).map(|(x, y)| x.sub_ref(y)).collect() }
fn all_nonneg(v: &[SignedInt]) -> bool { v.iter().all(|x| !x.is_negative()) }
fn all_nonpos(v: &[SignedInt]) -> bool { v.iter().all(|x| !x.is_positive()) }

// --- Exact 1-Pass Piecewise-Linear Branch Compiler ---

#[derive(Clone)]
struct SymBranch { region: Vec<LinRow>, exprs: Vec<Vec<SignedInt>>, splits: usize }

fn add_reg(region: &mut Vec<LinRow>, a: Vec<SignedInt>, r: SignedInt) -> bool {
    if all_nonpos(&a) && r.is_positive() { return false; }
    let neg_a = vec_neg(&a);
    for (ea, er) in region.iter() {
        if *ea == neg_a && er.add_ref(&r).is_positive() { return false; }
        if *ea == a && *er >= r { return true; }
    }
    if all_nonneg(&a) && !r.is_positive() { return true; }
    region.push((a, r));
    true
}
fn add_reg_eq0(region: &mut Vec<LinRow>, a: &[SignedInt]) -> bool {
    add_reg(region, a.to_vec(), SignedInt::ZERO) && add_reg(region, vec_neg(a), SignedInt::ZERO)
}
fn apply_fire(exprs: &mut [Vec<SignedInt>], small: usize, big: Option<usize>, targets: &[u32]) {
    let w = exprs.len();
    let amt = core::mem::replace(&mut exprs[small], vec![SignedInt::ZERO; w]);
    if let Some(bg) = big { for (d, s) in exprs[bg].iter_mut().zip(&amt) { if !s.is_zero() { *d = d.sub_ref(s); } } }
    for &t in targets { for (d, s) in exprs[t as usize].iter_mut().zip(&amt) { if !s.is_zero() { *d = d.add_ref(s); } } }
}

/// Compile flat `ops` into an exhaustive partition of `Nat^width` into linear regions & maps.
pub(crate) fn compile_pass_branches(ops: &[CompactOp], width: usize) -> Option<Vec<CompiledPassBranch>> {
    if width == 0 || width > MAX_POLY_WIDTH || ops.len() > MAX_POLY_OPS { return None; }
    let id: Vec<Vec<SignedInt>> = (0..width).map(|v| { let mut r = vec![SignedInt::ZERO; width]; r[v] = SignedInt::ONE; r }).collect();
    let mut branches = vec![SymBranch { region: Vec::new(), exprs: id, splits: 0 }];
    for op in ops {
        let mut guards = Vec::new();
        for &g in op.guard_slice() { if !guards.contains(&(g as usize)) { guards.push(g as usize); } }
        let mut after_op = Vec::with_capacity(branches.len());
        for br in branches {
            let mut firing = vec![br];
            for &g in &guards {
                let mut next_f = Vec::new();
                for fb in firing {
                    let lg = fb.exprs[g].clone();
                    if all_nonpos(&lg) {
                        let mut skip = fb;
                        if add_reg_eq0(&mut skip.region, &lg) { after_op.push(skip); }
                        continue;
                    }
                    let (mut yes, mut no) = (fb.clone(), fb);
                    let (y_ok, n_ok) = (add_reg(&mut yes.region, lg.clone(), SignedInt::ONE), add_reg_eq0(&mut no.region, &lg));
                    if y_ok && n_ok {
                        if yes.splits >= MAX_POLY_SPLITS { return None; }
                        yes.splits += 1; no.splits += 1;
                        next_f.push(yes); after_op.push(no);
                    } else if y_ok { next_f.push(yes); } else if n_ok { after_op.push(no); }
                }
                firing = next_f;
                if after_op.len() + firing.len() > MAX_POLY_BRANCHES { return None; }
            }
            for mut fb in firing {
                let tgts = op.target_slice();
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    apply_fire(&mut fb.exprs, op.sources[0] as usize, None, tgts);
                    after_op.push(fb);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (dba, dab) = (vec_sub(&fb.exprs[b], &fb.exprs[a]), vec_sub(&fb.exprs[a], &fb.exprs[b]));
                    if all_nonneg(&dba) { apply_fire(&mut fb.exprs, a, Some(b), tgts); after_op.push(fb); }
                    else if all_nonneg(&dab) { apply_fire(&mut fb.exprs, b, Some(a), tgts); after_op.push(fb); }
                    else {
                        let (mut ble, mut bgt) = (fb.clone(), fb);
                        let (le_ok, gt_ok) = (add_reg(&mut ble.region, dba, SignedInt::ZERO), add_reg(&mut bgt.region, dab, SignedInt::ONE));
                        if le_ok && gt_ok {
                            if ble.splits >= MAX_POLY_SPLITS { return None; }
                            ble.splits += 1; bgt.splits += 1;
                        }
                        if le_ok { apply_fire(&mut ble.exprs, a, Some(b), tgts); after_op.push(ble); }
                        if gt_ok { apply_fire(&mut bgt.exprs, b, Some(a), tgts); after_op.push(bgt); }
                    }
                }
                if after_op.len() > MAX_POLY_BRANCHES { return None; }
            }
        }
        branches = after_op;
    }
    Some(branches.into_iter().map(|b| CompiledPassBranch { region: b.region, map: b.exprs }).collect())
}

// --- Independent Solver-Free Exact Integer Micro-Verifier ---

fn accum_mults(mults: &[String], rows: &[LinRow], rhs_lin: &mut [SignedInt], b_const: &mut SignedInt) -> Result<(), ProofError> {
    if mults.len() != rows.len() { return Err(ProofError::InvalidFarkasCertificate); }
    for (ms, (a, c)) in mults.iter().zip(rows) {
        let m = parse_nat_dec(ms).ok_or(ProofError::InvalidFarkasCertificate)?;
        if m.is_zero() { continue; }
        let mi = SignedInt::from_nat(&m);
        for (dst, coeff) in rhs_lin.iter_mut().zip(a) { if !coeff.is_zero() { *dst = dst.add_ref(&mi.mul_ref(coeff)); } }
        if !c.is_zero() { *b_const = b_const.add_ref(&mi.mul_ref(c)); }
    }
    Ok(())
}

fn verify_single_witness(
    width: usize, inv: &[LinRow], region: &[LinRow], target_w: &[SignedInt], target_c: &SignedInt,
    w: &BranchFarkasWitness, allow_infeasible: bool,
) -> Result<bool, ProofError> {
    let err = ProofError::InvalidFarkasCertificate;
    if w.nonneg_mults.len() != width { return Err(err); }
    let (denom, slack) = (parse_nat_dec(&w.denom).ok_or(err.clone())?, parse_nat_dec(&w.slack).ok_or(err.clone())?);
    let (mut rhs_lin, mut b_const) = (vec![SignedInt::ZERO; width], SignedInt::ZERO);
    accum_mults(&w.inv_mults, inv, &mut rhs_lin, &mut b_const)?;
    accum_mults(&w.region_mults, region, &mut rhs_lin, &mut b_const)?;
    for (v, ms) in w.nonneg_mults.iter().enumerate() {
        let m = parse_nat_dec(ms).ok_or(err.clone())?;
        if !m.is_zero() { rhs_lin[v] = rhs_lin[v].add_ref(&SignedInt::from_nat(&m)); }
    }
    if denom.is_zero() {
        if !allow_infeasible || slack.is_zero() || !rhs_lin.iter().all(SignedInt::is_zero) || b_const != SignedInt::from_nat(&slack) {
            return Err(err);
        }
        return Ok(false);
    }
    let d_i = SignedInt::from_nat(&denom);
    let lhs_lin: Vec<SignedInt> = target_w.iter().map(|c| d_i.mul_ref(c)).collect();
    if lhs_lin != rhs_lin { return Err(err); }
    let b_eff = cg_ceil_bound(&b_const, &vec_gcd_nat(&lhs_lin));
    if b_eff.sub_ref(&d_i.mul_ref(target_c)) != SignedInt::from_nat(&slack) { return Err(err); }
    Ok(true)
}

/// Independently verify an Axiom 16 `PassLinearInvariantCert` in exact arbitrary-precision integer
/// arithmetic (100% solver-free).
pub fn verify_pass_linear_cert(
    ops: &[CompactOp], width: usize, initial: &[Nat], stop_var: usize, cert: &PassLinearInvariantCert,
) -> Result<(), ProofError> {
    if width == 0 || width > MAX_POLY_WIDTH || initial.len() != width || stop_var >= width { return Err(ProofError::DimensionMismatch); }
    if initial[stop_var].is_zero() { return Err(ProofError::InitialZero); }
    if ops.len() > MAX_POLY_OPS || cert.prefix_steps > MAX_POLY_PREFIX || cert.inequalities.is_empty() {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    let mut inv: Vec<LinRow> = Vec::with_capacity(cert.inequalities.len());
    for ineq in &cert.inequalities {
        if ineq.coeffs.len() != width { return Err(ProofError::DimensionMismatch); }
        inv.push((ineq.coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect(), parse_signed_dec(&ineq.rhs).ok_or(ProofError::InvalidFarkasCertificate)?));
    }
    let mut cur = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut cur);
        if cur[stop_var].is_zero() { return Err(ProofError::InvalidFarkasCertificate); }
    }
    if inv.iter().any(|(w, c)| dot_sn(w, &cur) < *c) { return Err(ProofError::InvalidFarkasCertificate); }
    let branches = compile_pass_branches(ops, width).ok_or(ProofError::InvalidFarkasCertificate)?;
    if branches.len() != cert.step_witnesses.len() { return Err(ProofError::InvalidFarkasCertificate); }
    let mut active_count = 0usize;
    for (br, bw) in branches.iter().zip(&cert.step_witnesses) {
        if bw.len() != inv.len() { return Err(ProofError::InvalidFarkasCertificate); }
        let mut br_feas = false;
        for (j, wit) in bw.iter().enumerate() {
            let tw = vec_mul_mat(&inv[j].0, &br.map);
            br_feas |= verify_single_witness(width, &inv, &br.region, &tw, &inv[j].1, wit, true)?;
        }
        if br_feas { active_count += 1; }
    }
    if active_count != cert.active_branches { return Err(ProofError::InvalidFarkasCertificate); }
    let mut sv_w = vec![SignedInt::ZERO; width];
    sv_w[stop_var] = SignedInt::ONE;
    verify_single_witness(width, &inv, &[], &sv_w, &SignedInt::ONE, &cert.safety_witness, false)?;
    Ok(())
}

// --- Exact Rational Linear Algebra & Dual Bland Simplex Farkas Finder ---

fn left_nullspace(rows: &[Vec<SignedInt>], dim: usize) -> Vec<Vec<i64>> {
    if dim == 0 { return Vec::new(); }
    let mut mat: Vec<Vec<Rat>> = rows.iter().map(|r| r.iter().map(rat_s).collect()).collect();
    let (m, mut pivs, mut row) = (mat.len(), Vec::new(), 0usize);
    for col in 0..dim {
        let Some(p) = (row..m).find(|&r| !mat[r][col].is_zero()) else { continue; };
        mat.swap(row, p);
        let pv = mat[row][col].clone();
        for cell in &mut mat[row][col..dim] { *cell = cell.div(&pv); }
        for r in 0..m {
            if r == row || mat[r][col].is_zero() { continue; }
            let f = mat[r][col].clone();
            for c in col..dim { let s = f.mul(&mat[row][c]); mat[r][c] = mat[r][c].sub(&s); }
        }
        pivs.push((row, col));
        row += 1;
        if row == m { break; }
    }
    let mut basis = Vec::new();
    for free in 0..dim {
        if pivs.iter().any(|&(_, pc)| pc == free) { continue; }
        let mut vr = vec![Rat::zero(); dim];
        vr[free] = Rat::one();
        for &(pr, pc) in &pivs { vr[pc] = mat[pr][free].neg(); }
        let lcm_d = vr.iter().fold(Nat::ONE, |a, r| lcm_nat(&a, &r.den));
        let ints: Vec<SignedInt> = vr.iter().map(|r| r.num.mul_ref(&SignedInt::from_nat(&lcm_d.div_rem(&r.den).0))).collect();
        let g = vec_gcd_nat(&ints);
        let out: Option<Vec<i64>> = ints.iter().map(|x| {
            let s = if g > Nat::ONE { x.div_floor(&SignedInt::from_nat(&g)) } else { x.clone() };
            match s { SignedInt::Small(v) => i64::try_from(v).ok(), _ => None }
        }).collect();
        if let Some(v) = out { if v.iter().any(|&x| x != 0) { basis.push(v); } }
    }
    basis
}

#[allow(clippy::too_many_arguments)]
fn build_witness_from_rats(
    rats: &[Rat], inv_len: usize, reg_len: usize, width: usize, denom_rat: Option<&Rat>,
    target_w: &[SignedInt], target_c: &SignedInt, premises: &[LinRow],
) -> Option<BranchFarkasWitness> {
    if rats.iter().any(Rat::is_neg) { return None; }
    let mut lcm_d = rats.iter().fold(Nat::ONE, |a, r| lcm_nat(&a, &r.den));
    if let Some(dr) = denom_rat { lcm_d = lcm_nat(&lcm_d, &dr.den); }
    let scale = |r: &Rat| abs_nat(&r.num).mul_ref(&lcm_d.div_rem(&r.den).0);
    let (mut vals, mut denom) = (rats.iter().map(scale).collect::<Vec<_>>(), denom_rat.map_or(Nat::ZERO, scale));
    let g = vals.iter().fold(denom.clone(), |a, v| if v.is_zero() { a } else { gcd_nat(a, v.clone()) });
    if g > Nat::ONE { denom = denom.div_rem(&g).0; for v in &mut vals { *v = v.div_rem(&g).0; } }
    let b_const = premises.iter().enumerate().fold(SignedInt::ZERO, |a, (i, (_, bi))| {
        if vals[i].is_zero() || bi.is_zero() { a } else { a.add_ref(&SignedInt::from_nat(&vals[i]).mul_ref(bi)) }
    });
    let slack_s = if denom.is_zero() {
        if !b_const.is_positive() { return None; }
        b_const
    } else {
        let d_i = SignedInt::from_nat(&denom);
        let lhs_lin: Vec<SignedInt> = target_w.iter().map(|c| d_i.mul_ref(c)).collect();
        let diff = cg_ceil_bound(&b_const, &vec_gcd_nat(&lhs_lin)).sub_ref(&d_i.mul_ref(target_c));
        if diff.is_negative() { return None; }
        diff
    };
    let (slack, n_p) = (slack_s.to_nat()?, inv_len + reg_len);
    Some(BranchFarkasWitness {
        denom: denom.to_decimal_string(),
        inv_mults: vals[..inv_len].iter().map(Nat::to_decimal_string).collect(),
        region_mults: vals[inv_len..n_p].iter().map(Nat::to_decimal_string).collect(),
        nonneg_mults: vals[n_p..n_p + width].iter().map(Nat::to_decimal_string).collect(),
        slack: slack.to_decimal_string(),
    })
}

enum SimplexRes { Optimal(Vec<Rat>, Rat), Unbounded(Vec<Rat>), Failed }

fn simplex_pivot(tab: &mut [Vec<Rat>], basis: &mut [usize], pr: usize, pc: usize) {
    let (cols, pv) = (tab[0].len(), tab[pr][pc].clone());
    for cell in &mut tab[pr][..cols] { *cell = cell.div(&pv); }
    for r in 0..tab.len() {
        if r == pr || tab[r][pc].is_zero() { continue; }
        let f = tab[r][pc].clone();
        for c in 0..cols { let s = f.mul(&tab[pr][c]); tab[r][c] = tab[r][c].sub(&s); }
    }
    basis[pr] = pc;
}

fn run_bland_simplex(tab: &mut [Vec<Rat>], basis: &mut [usize], obj: &[Rat], stop_at: Option<(&SignedInt, &Nat)>) -> SimplexRes {
    let (m, n_vars) = (tab.len(), obj.len());
    let read_x = |t: &[Vec<Rat>], b: &[usize]| {
        let mut x = vec![Rat::zero(); n_vars];
        for r in 0..m { x[b[r]] = t[r][n_vars].clone(); }
        x
    };
    for _ in 0..MAX_SIMPLEX_ITERS {
        let obj_val = (0..m).fold(Rat::zero(), |a, r| a.add(&obj[basis[r]].mul(&tab[r][n_vars])));
        if let Some((need, g)) = stop_at {
            if rat_ceil_mult(&obj_val, g) >= *need { return SimplexRes::Optimal(read_x(tab, basis), obj_val); }
        }
        let enter = (0..n_vars).find(|&c| {
            let cb_a = (0..m).fold(Rat::zero(), |a, r| {
                if obj[basis[r]].is_zero() || tab[r][c].is_zero() { a } else { a.add(&obj[basis[r]].mul(&tab[r][c])) }
            });
            obj[c].sub(&cb_a).is_pos()
        });
        let Some(pc) = enter else { return SimplexRes::Optimal(read_x(tab, basis), obj_val); };
        let mut leave: Option<(usize, Rat)> = None;
        for r in 0..m {
            if !tab[r][pc].is_pos() { continue; }
            let ratio = tab[r][n_vars].div(&tab[r][pc]);
            let better = leave.as_ref().is_none_or(|(lr, best)| {
                matches!(rat_cmp(&ratio, best), Ordering::Less)
                    || (matches!(rat_cmp(&ratio, best), Ordering::Equal) && basis[r] < basis[*lr])
            });
            if better { leave = Some((r, ratio)); }
        }
        let Some((pr, _)) = leave else {
            let mut ray = vec![Rat::zero(); n_vars];
            ray[pc] = Rat::one();
            for r in 0..m { if tab[r][pc].is_neg() { ray[basis[r]] = tab[r][pc].neg(); } }
            return SimplexRes::Unbounded(ray);
        };
        simplex_pivot(tab, basis, pr, pc);
    }
    SimplexRes::Failed
}

fn solve_infeas_lp(premises: &[LinRow], width: usize, inv_len: usize, reg_len: usize) -> Option<BranchFarkasWitness> {
    let (n_p, n_vars) = (premises.len(), premises.len() + width + 1);
    let (mut tab, mut basis) = (vec![vec![Rat::zero(); n_vars + 1]; width + 1], Vec::with_capacity(width + 1));
    for v in 0..width {
        for (i, (pi, _)) in premises.iter().enumerate() { tab[v][i] = rat_s(&pi[v]); }
        tab[v][n_p + v] = Rat::one();
        basis.push(n_p + v);
    }
    for cell in &mut tab[width][..n_p] { *cell = Rat::one(); }
    tab[width][n_p + width] = Rat::one();
    tab[width][n_vars] = Rat::one();
    basis.push(n_p + width);
    let mut obj = vec![Rat::zero(); n_vars];
    for (i, (_, bi)) in premises.iter().enumerate() { obj[i] = rat_s(bi); }
    match run_bland_simplex(&mut tab, &mut basis, &obj, None) {
        SimplexRes::Optimal(x, val) if val.is_pos() => build_witness_from_rats(&x[..n_p + width], inv_len, reg_len, width, None, &[], &SignedInt::ZERO, premises),
        _ => None,
    }
}

fn try_fast_farkas(
    premises: &[LinRow], target_w: &[SignedInt], target_c: &SignedInt, width: usize, inv_len: usize, reg_len: usize,
) -> Option<BranchFarkasWitness> {
    let g = vec_gcd_nat(target_w);
    let make = |chosen: &[usize]| -> Option<BranchFarkasWitness> {
        let mut nonneg = Vec::with_capacity(width);
        for v in 0..width {
            let sum = chosen.iter().fold(SignedInt::ZERO, |a, &i| a.add_ref(&premises[i].0[v]));
            nonneg.push(target_w[v].sub_ref(&sum).to_nat()?.to_decimal_string());
        }
        let b_c = chosen.iter().fold(SignedInt::ZERO, |a, &i| a.add_ref(&premises[i].1));
        let slack = cg_ceil_bound(&b_c, &g).sub_ref(target_c).to_nat()?;
        let (mut inv_m, mut reg_m) = (vec![0u64; inv_len], vec![0u64; reg_len]);
        for &i in chosen { if i < inv_len { inv_m[i] += 1; } else { reg_m[i - inv_len] += 1; } }
        Some(BranchFarkasWitness {
            denom: "1".into(), inv_mults: inv_m.iter().map(u64::to_string).collect(),
            region_mults: reg_m.iter().map(u64::to_string).collect(), nonneg_mults: nonneg, slack: slack.to_decimal_string(),
        })
    };
    if let Some(w) = make(&[]) { return Some(w); }
    for i in 0..premises.len() { if let Some(w) = make(&[i]) { return Some(w); } }
    for i in 0..premises.len() { for j in i..premises.len() { if let Some(w) = make(&[i, j]) { return Some(w); } } }
    None
}

fn solve_dual_farkas(
    premises: &[LinRow], target_w: &[SignedInt], target_c: &SignedInt,
    width: usize, inv_len: usize, reg_len: usize, allow_infeasible: bool,
) -> Option<BranchFarkasWitness> {
    if let Some(w) = try_fast_farkas(premises, target_w, target_c, width, inv_len, reg_len) { return Some(w); }
    let (n_p, n_orig) = (premises.len(), premises.len() + width);
    let n_art = target_w.iter().filter(|tv| tv.is_negative()).count();
    let n_tot = n_orig + n_art;
    let (mut tab, mut basis, mut art_idx) = (vec![vec![Rat::zero(); n_tot + 1]; width], vec![0usize; width], 0usize);
    for v in 0..width {
        let neg = target_w[v].is_negative();
        for (i, (pi, _)) in premises.iter().enumerate() { tab[v][i] = rat_s(&if neg { pi[v].neg_ref() } else { pi[v].clone() }); }
        tab[v][n_p + v] = Rat::from_i64(if neg { -1 } else { 1 });
        tab[v][n_tot] = rat_s(&if neg { target_w[v].neg_ref() } else { target_w[v].clone() });
        if neg { tab[v][n_orig + art_idx] = Rat::one(); basis[v] = n_orig + art_idx; art_idx += 1; } else { basis[v] = n_p + v; }
    }
    if n_art > 0 {
        let mut obj1 = vec![Rat::zero(); n_tot];
        for cell in &mut obj1[n_orig..n_tot] { *cell = Rat::from_i64(-1); }
        if !matches!(run_bland_simplex(&mut tab, &mut basis, &obj1, None), SimplexRes::Optimal(_, v) if v.is_zero()) {
            return if allow_infeasible { solve_infeas_lp(premises, width, inv_len, reg_len) } else { None };
        }
        let (mut nt, mut nb) = (Vec::with_capacity(tab.len()), Vec::with_capacity(tab.len()));
        for r in 0..tab.len() {
            if basis[r] >= n_orig {
                let Some(pc) = (0..n_orig).find(|&c| !tab[r][c].is_zero()) else { continue; };
                simplex_pivot(&mut tab, &mut basis, r, pc);
            }
            let mut nr = tab[r][..n_orig].to_vec();
            nr.push(tab[r][n_tot].clone());
            nt.push(nr); nb.push(basis[r]);
        }
        tab = nt; basis = nb;
    }
    let mut obj2 = vec![Rat::zero(); n_orig];
    for (i, (_, bi)) in premises.iter().enumerate() { obj2[i] = rat_s(bi); }
    let g = vec_gcd_nat(target_w);
    match run_bland_simplex(&mut tab, &mut basis, &obj2, Some((target_c, &g))) {
        SimplexRes::Optimal(x, val) if rat_ceil_mult(&val, &g) >= *target_c => {
            build_witness_from_rats(&x, inv_len, reg_len, width, Some(&Rat::one()), target_w, target_c, premises)
        }
        SimplexRes::Unbounded(ray) if allow_infeasible => {
            build_witness_from_rats(&ray, inv_len, reg_len, width, None, &[], &SignedInt::ZERO, premises)
        }
        _ => None,
    }
}

// --- Axiom 16 Polyhedral Invariant Discovery ---

fn push_cand(cands: &mut Vec<(Vec<i64>, SignedInt)>, w: Vec<i64>, c: SignedInt) {
    if w.iter().any(|&x| x != 0) && !cands.iter().any(|(ew, ec)| *ew == w && *ec == c) { cands.push((w, c)); }
}

fn active_delta_rows(maps: &[&[Vec<SignedInt>]], active: &[usize]) -> Vec<Vec<SignedInt>> {
    let mut rows = Vec::new();
    for mat in maps {
        for &col_v in active {
            let row: Vec<SignedInt> = active.iter().map(|&rv| if rv == col_v { mat[rv][col_v].sub_ref(&SignedInt::ONE) } else { mat[rv][col_v].clone() }).collect();
            if row.iter().any(|x| !x.is_zero()) { rows.push(row); }
        }
    }
    rows
}

fn collect_candidates(
    branches: &[CompiledPassBranch], width: usize, s0: &[Nat], s1: &[Nat], stop_var: usize,
) -> Vec<(Vec<i64>, SignedInt)> {
    let mut cands = Vec::new();
    let zero_vars: Vec<bool> = (0..width).map(|v| s0[v].is_zero() && branches.iter().all(|b| b.map[v].iter().all(SignedInt::is_zero))).collect();
    let active: Vec<usize> = (0..width).filter(|&v| !zero_vars[v]).collect();
    for (v, &is_z) in zero_vars.iter().enumerate() {
        if is_z { let mut w = vec![0i64; width]; w[v] = -1; push_cand(&mut cands, w, SignedInt::ZERO); }
    }
    let add_pair = |cands: &mut Vec<(Vec<i64>, SignedInt)>, full: Vec<i64>, orient_sv: bool| {
        let mut f = full;
        if orient_sv && f[stop_var] < 0 { for x in &mut f { *x = -*x; } }
        let val = dot_i64(&f, s0);
        if orient_sv && f[stop_var] > 0 {
            if val.is_positive() { push_cand(cands, f, val); }
        } else {
            let neg: Vec<i64> = f.iter().map(|&x| -x).collect();
            push_cand(cands, f, val.clone());
            push_cand(cands, neg, val.neg_ref());
        }
    };
    let all_maps: Vec<&[Vec<SignedInt>]> = branches.iter().map(|b| b.map.as_slice()).collect();
    for bv in left_nullspace(&active_delta_rows(&all_maps, &active), active.len()) {
        let mut full = vec![0i64; width];
        for (i, &v) in active.iter().enumerate() { full[v] = bv[i]; }
        add_pair(&mut cands, full, false);
    }
    for v in 0..width {
        if !s0[v].is_zero() && branches.iter().all(|b| b.map[v][v] >= SignedInt::ONE && (0..width).all(|u| u == v || !b.map[v][u].is_negative())) {
            let mut w = vec![0i64; width]; w[v] = 1;
            push_cand(&mut cands, w, SignedInt::from_nat(&s0[v]));
        }
    }
    let mut doms = Vec::new();
    for st in [s0, s1] {
        if let Some(bi) = branches.iter().position(|b| b.region.iter().all(|(a, r)| dot_sn(a, st) >= *r)) {
            if !doms.contains(&bi) { doms.push(bi); }
        }
    }
    for bi in doms {
        let b = &branches[bi];
        for bv in left_nullspace(&active_delta_rows(&[b.map.as_slice()], &active), active.len()) {
            let mut full = vec![0i64; width];
            for (i, &v) in active.iter().enumerate() { full[v] = bv[i]; }
            add_pair(&mut cands, full, true);
        }
        let dx_sv = dot_sn(&b.map[stop_var], s0).sub_ref(&SignedInt::from_nat(&s0[stop_var]));
        if dx_sv.is_negative() {
            let a_mag = abs_nat(&dx_sv);
            for &u in &active {
                if u == stop_var { continue; }
                let dx_u = dot_sn(&b.map[u], s0).sub_ref(&SignedInt::from_nat(&s0[u]));
                if !dx_u.is_negative() { continue; }
                let b_mag = abs_nat(&dx_u);
                let g = gcd_nat(a_mag.clone(), b_mag.clone());
                if let (Some(ca), Some(cb)) = (b_mag.div_rem(&g).0.to_u64(), a_mag.div_rem(&g).0.to_u64()) {
                    if ca > 0 && cb > 0 && ca <= 1000 && cb <= 1000 {
                        let mut w = vec![0i64; width]; w[stop_var] = ca as i64; w[u] = -(cb as i64);
                        let val = dot_i64(&w, s0);
                        if val.is_positive() { push_cand(&mut cands, w, val); }
                    }
                }
            }
        }
    }
    let mut sv_e = vec![0i64; width]; sv_e[stop_var] = 1;
    push_cand(&mut cands, sv_e.clone(), SignedInt::ONE);
    if s0[stop_var] > Nat::ONE { push_cand(&mut cands, sv_e, SignedInt::from_nat(&s0[stop_var])); }
    cands
}

fn minimize_cert(
    prefix_steps: usize, cands: &[(Vec<i64>, SignedInt)],
    step_wits: &[Vec<BranchFarkasWitness>], safety_wit: &BranchFarkasWitness,
) -> PassLinearInvariantCert {
    let (m, mut used) = (cands.len(), safety_wit.inv_mults.iter().map(|s| s != "0").collect::<Vec<_>>());
    loop {
        let mut changed = false;
        for j in 0..m {
            if !used[j] { continue; }
            for bw in step_wits {
                for (k, ms) in bw[j].inv_mults.iter().enumerate() { if ms != "0" && !used[k] { used[k] = true; changed = true; } }
            }
        }
        if !changed { break; }
    }
    let kept: Vec<usize> = (0..m).filter(|&i| used[i]).collect();
    let filt = |w: &BranchFarkasWitness| BranchFarkasWitness {
        denom: w.denom.clone(), inv_mults: kept.iter().map(|&k| w.inv_mults[k].clone()).collect(),
        region_mults: w.region_mults.clone(), nonneg_mults: w.nonneg_mults.clone(), slack: w.slack.clone(),
    };
    let mut active_branches = 0usize;
    let step_witnesses: Vec<Vec<BranchFarkasWitness>> = step_wits.iter().map(|bw| {
        let row: Vec<BranchFarkasWitness> = kept.iter().map(|&j| filt(&bw[j])).collect();
        if row.iter().any(|w| w.denom != "0") { active_branches += 1; }
        row
    }).collect();
    PassLinearInvariantCert {
        prefix_steps,
        inequalities: kept.iter().map(|&k| PassLinearIneq { coeffs: cands[k].0.clone(), rhs: cands[k].1.to_string() }).collect(),
        step_witnesses, safety_witness: filt(safety_wit), active_branches,
    }
}

/// Attempt to discover and independently certify a pass-level piecewise-linear polyhedral
/// invariant (`Axiom 16`) proving `state[stop_var] > 0` for all `t >= 0`.
#[must_use]
pub fn try_prove_never_pass_linear(
    ops: &[CompactOp], width: usize, initial: &[Nat], stop_var: usize,
) -> Option<PassLinearInvariantCert> {
    if width == 0 || width > MAX_POLY_WIDTH || ops.len() > MAX_POLY_OPS || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let branches = compile_pass_branches(ops, width)?;
    let mut cur = initial.to_vec();
    for prefix_steps in 0..=MAX_POLY_PREFIX {
        if prefix_steps > 0 { step_ops_nat(ops, &mut cur); if cur[stop_var].is_zero() { return None; } }
        let mut s1 = cur.clone();
        step_ops_nat(ops, &mut s1);
        let mut cands = collect_candidates(&branches, width, &cur, &s1, stop_var);
        let (mut relaxed, mut final_wits) = (vec![false; cands.len()], None);
        while !cands.is_empty() {
            let m = cands.len();
            let inv_prem: Vec<LinRow> = cands.iter().map(|(w, c)| (w.iter().map(|&x| SignedInt::from_i64(x)).collect(), c.clone())).collect();
            let (mut all_wits, mut failed) = (Vec::with_capacity(branches.len()), None);
            for br in &branches {
                let mut prem = inv_prem.clone();
                prem.extend(br.region.iter().cloned());
                let (mut bw, mut cached_inf) = (Vec::with_capacity(m), None::<BranchFarkasWitness>);
                for (j, (iw, ic)) in inv_prem.iter().enumerate() {
                    if let Some(ref inf) = cached_inf { bw.push(inf.clone()); continue; }
                    let tw = vec_mul_mat(iw, &br.map);
                    if let Some(wit) = solve_dual_farkas(&prem, &tw, ic, width, m, br.region.len(), true) {
                        if wit.denom == "0" { cached_inf = Some(wit.clone()); }
                        bw.push(wit);
                    } else { failed = Some((j, vec_gcd_nat(&tw))); break; }
                }
                if failed.is_some() { break; }
                all_wits.push(bw);
            }
            if let Some((fi, g_tgt)) = failed {
                if !relaxed[fi] && g_tgt > Nat::ONE {
                    let gs = SignedInt::from_nat(&g_tgt);
                    let rounded = cands[fi].1.div_floor(&gs).mul_ref(&gs);
                    if rounded < cands[fi].1 && (cands[fi].0[stop_var] <= 0 || rounded.is_positive()) {
                        cands[fi].1 = rounded; relaxed[fi] = true; continue;
                    }
                }
                cands.remove(fi); relaxed.remove(fi);
            } else { final_wits = Some(all_wits); break; }
        }
        let Some(step_wits) = final_wits else { continue; };
        let inv_prem: Vec<LinRow> = cands.iter().map(|(w, c)| (w.iter().map(|&x| SignedInt::from_i64(x)).collect(), c.clone())).collect();
        let mut sv_w = vec![SignedInt::ZERO; width]; sv_w[stop_var] = SignedInt::ONE;
        if let Some(sw) = solve_dual_farkas(&inv_prem, &sv_w, &SignedInt::ONE, width, cands.len(), 0, false) {
            let cert = minimize_cert(prefix_steps, &cands, &step_wits, &sw);
            if verify_pass_linear_cert(ops, width, initial, stop_var, &cert).is_ok() { return Some(cert); }
        }
    }
    None
}
