//! Axiom 16 (`PassLinearInvariant`): exact zero-float pass-level piecewise-linear
//! polyhedral invariants with independent integer Farkas + Chvátal-Gomory certificates.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::cmp::Ordering;
use serde::{Deserialize, Serialize};

use crate::l0::ehrhart::Rat;
use crate::l0::pass_polyhedron_pullback::{
    build_pullback_trace, collect_pullback_candidates, compose_step2_branches,
    discover_modular_guard, verify_mod_guard_branch, verify_mod_guard_init, PULLBACK_TRACE_STEPS,
};
use crate::literal::step_ops_nat;
use crate::proof_cert::ProofError;

pub const MAX_POLY_WIDTH: usize = 16;
pub const MAX_POLY_OPS: usize = 36;
pub const MAX_POLY_BRANCHES: usize = 64;
pub const MAX_POLY_SPLITS: usize = 6;
pub const MAX_POLY_PREFIX: usize = 8;
const MAX_SIMPLEX_ITERS: usize = 160;

const fn default_step_period_one() -> u8 {
    1
}

/// Single exact pass-level linear inequality `sum_v coeffs[v] * x_v >= rhs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PassLinearIneq {
    pub coeffs: Vec<i64>,
    pub rhs: String,
}

/// Exact integer Farkas (or Chvátal-Gomory rounded) witness for one branch/inequality or safety.
/// `denom > 0`: entailment; `denom == 0`: branch infeasibility (`0 >= slack >= 1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchFarkasWitness {
    pub denom: String,
    pub inv_mults: Vec<String>,
    pub region_mults: Vec<String>,
    pub nonneg_mults: Vec<String>,
    pub slack: String,
}

/// Finite-state modular congruence refinement coupled with a pass-level polyhedron.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PassModularGuard {
    pub modulus: u64,
    pub tracked_vars: Vec<usize>,
    pub nonzero_vars: Vec<usize>,
    pub allowed_tuples: Vec<Vec<u64>>,
}

/// Complete, independently verifiable Axiom 16 pass-level polyhedral invariant certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PassLinearInvariantCert {
    pub prefix_steps: usize,
    #[serde(default = "default_step_period_one")]
    pub step_period: u8,
    pub inequalities: Vec<PassLinearIneq>,
    pub step_witnesses: Vec<Vec<BranchFarkasWitness>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mid_safety_witnesses: Vec<BranchFarkasWitness>,
    pub safety_witness: BranchFarkasWitness,
    pub active_branches: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub modular_guard: Option<PassModularGuard>,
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
pub(crate) fn abs_nat(x: &SignedInt) -> Nat {
    (if x.is_negative() {
        x.neg_ref()
    } else {
        x.clone()
    })
    .to_nat()
    .unwrap_or(Nat::ZERO)
}
pub(crate) fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}
fn lcm_nat(a: &Nat, b: &Nat) -> Nat {
    if a.is_zero() || b.is_zero() {
        return Nat::ZERO;
    }
    a.div_rem(&gcd_nat(a.clone(), b.clone())).0.mul_ref(b)
}
fn vec_gcd_nat(v: &[SignedInt]) -> Nat {
    let mut g = Nat::ZERO;
    for x in v.iter().filter(|x| !x.is_zero()) {
        if !g.is_one() {
            g = gcd_nat(g, abs_nat(x));
        }
    }
    g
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
pub(crate) fn dot_sn(w: &[SignedInt], x: &[Nat]) -> SignedInt {
    let mut a = SignedInt::ZERO;
    for (wi, xi) in w
        .iter()
        .zip(x)
        .filter(|(w, x)| !w.is_zero() && !x.is_zero())
    {
        a = a.add_ref(&wi.mul_ref(&SignedInt::from_nat(xi)));
    }
    a
}
pub(crate) fn dot_i64(w: &[i64], x: &[Nat]) -> SignedInt {
    let mut a = SignedInt::ZERO;
    for (&wi, xi) in w.iter().zip(x).filter(|(&w, x)| w != 0 && !x.is_zero()) {
        a = a.add_ref(&SignedInt::from_i64(wi).mul_ref(&SignedInt::from_nat(xi)));
    }
    a
}
pub(crate) fn vec_mul_mat(w: &[SignedInt], mat: &[Vec<SignedInt>]) -> Vec<SignedInt> {
    let mut out = vec![SignedInt::ZERO; w.len()];
    for (i, wi) in w.iter().enumerate().filter(|(_, w)| !w.is_zero()) {
        for (j, mij) in mat[i].iter().enumerate().filter(|(_, m)| !m.is_zero()) {
            out[j] = out[j].add_ref(&wi.mul_ref(mij));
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
fn unit_s(w: usize, v: usize) -> Vec<SignedInt> {
    let mut r = vec![SignedInt::ZERO; w];
    r[v] = SignedInt::ONE;
    r
}
pub(crate) fn unit_i(w: usize, v: usize, c: i64) -> Vec<i64> {
    let mut r = vec![0i64; w];
    r[v] = c;
    r
}

// --- Exact 1-Pass Piecewise-Linear Branch Compiler ---
#[derive(Clone)]
struct SymBranch {
    region: Vec<LinRow>,
    exprs: Vec<Vec<SignedInt>>,
    splits: usize,
}

pub(crate) fn add_reg(region: &mut Vec<LinRow>, a: Vec<SignedInt>, r: SignedInt) -> bool {
    if all_nonpos(&a) && r.is_positive() {
        return false;
    }
    let neg_a = vec_neg(&a);
    if region
        .iter()
        .any(|(ea, er)| *ea == neg_a && er.add_ref(&r).is_positive())
    {
        return false;
    }
    if !(all_nonneg(&a) && !r.is_positive()) && !region.iter().any(|(ea, er)| *ea == a && *er >= r)
    {
        region.push((a, r));
    }
    true
}
fn add_reg_eq0(region: &mut Vec<LinRow>, a: &[SignedInt]) -> bool {
    add_reg(region, a.to_vec(), SignedInt::ZERO) && add_reg(region, vec_neg(a), SignedInt::ZERO)
}
fn apply_fire(exprs: &mut [Vec<SignedInt>], sm: usize, bg: Option<usize>, ts: &[u32]) {
    let z = vec![SignedInt::ZERO; exprs.len()];
    let amt = core::mem::replace(&mut exprs[sm], z);
    if let Some(b) = bg {
        for (d, s) in exprs[b].iter_mut().zip(&amt).filter(|(_, s)| !s.is_zero()) {
            *d = d.sub_ref(s);
        }
    }
    for &t in ts {
        for (d, s) in exprs[t as usize]
            .iter_mut()
            .zip(&amt)
            .filter(|(_, s)| !s.is_zero())
        {
            *d = d.add_ref(s);
        }
    }
}

fn split_two(
    fb: SymBranch,
    r1: impl FnOnce(&mut Vec<LinRow>) -> bool,
    r2: impl FnOnce(&mut Vec<LinRow>) -> bool,
) -> Option<(Option<SymBranch>, Option<SymBranch>)> {
    let (mut a, mut b) = (fb.clone(), fb);
    let (ok1, ok2) = (r1(&mut a.region), r2(&mut b.region));
    if ok1 && ok2 {
        if a.splits >= MAX_POLY_SPLITS {
            return None;
        }
        a.splits += 1;
        b.splits += 1;
    }
    Some((ok1.then_some(a), ok2.then_some(b)))
}

/// Compile flat `ops` into an exhaustive partition of `Nat^width` into linear regions & maps.
pub(crate) fn compile_pass_branches(
    ops: &[CompactOp],
    w: usize,
) -> Option<Vec<CompiledPassBranch>> {
    if w == 0 || w > MAX_POLY_WIDTH || ops.len() > MAX_POLY_OPS {
        return None;
    }
    let id: Vec<Vec<SignedInt>> = (0..w).map(|v| unit_s(w, v)).collect();
    let mut brs = vec![SymBranch {
        region: Vec::new(),
        exprs: id,
        splits: 0,
    }];
    for op in ops {
        let gs = crate::lean4_export::common::dedup_guards(op);
        let mut after = Vec::with_capacity(brs.len());
        for br in brs {
            let mut firing = vec![br];
            for &g in &gs {
                let mut nf = Vec::new();
                for fb in firing {
                    let lg = fb.exprs[g].clone();
                    let (y, n) = split_two(
                        fb,
                        |r| add_reg(r, lg.clone(), SignedInt::ONE),
                        |r| add_reg_eq0(r, &lg),
                    )?;
                    nf.extend(y);
                    after.extend(n);
                }
                firing = nf;
                if after.len() + firing.len() > MAX_POLY_BRANCHES {
                    return None;
                }
            }
            for mut fb in firing {
                let ts = op.target_slice();
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    apply_fire(&mut fb.exprs, op.sources[0] as usize, None, ts);
                    after.push(fb);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let dba = vec_sub(&fb.exprs[b], &fb.exprs[a]);
                    let dab = vec_sub(&fb.exprs[a], &fb.exprs[b]);
                    let (bl, bg) = if all_nonneg(&dab) && !all_nonneg(&dba) {
                        (None, Some(fb))
                    } else {
                        split_two(
                            fb,
                            |r| add_reg(r, dba, SignedInt::ZERO),
                            |r| add_reg(r, dab, SignedInt::ONE),
                        )?
                    };
                    for (opt, s, b) in [(bl, a, b), (bg, b, a)] {
                        if let Some(mut x) = opt {
                            apply_fire(&mut x.exprs, s, Some(b), ts);
                            after.push(x);
                        }
                    }
                }
                if after.len() > MAX_POLY_BRANCHES {
                    return None;
                }
            }
        }
        brs = after;
    }
    let mut out = Vec::with_capacity(brs.len());
    for b in brs {
        out.push(CompiledPassBranch {
            region: b.region,
            map: b.exprs,
        });
    }
    Some(out)
}

// --- Independent Solver-Free Exact Integer Micro-Verifier ---
fn accum_mults(
    ms: &[String],
    rows: &[LinRow],
    rhs: &mut [SignedInt],
    bc: &mut SignedInt,
) -> Result<(), ProofError> {
    if ms.len() != rows.len() {
        return Err(ProofError::InvalidFarkasCertificate);
    }
    for (s, (a, c)) in ms.iter().zip(rows) {
        let m = parse_nat_dec(s).ok_or(ProofError::InvalidFarkasCertificate)?;
        if !m.is_zero() {
            let mi = SignedInt::from_nat(&m);
            for (dst, co) in rhs.iter_mut().zip(a).filter(|(_, co)| !co.is_zero()) {
                *dst = dst.add_ref(&mi.mul_ref(co));
            }
            if !c.is_zero() {
                *bc = bc.add_ref(&mi.mul_ref(c));
            }
        }
    }
    Ok(())
}
struct WitCtx<'a> {
    w: usize,
    inv: &'a [LinRow],
    reg: &'a [LinRow],
}
impl<'a> WitCtx<'a> {
    fn new(w: usize, inv: &'a [LinRow], reg: &'a [LinRow]) -> Self {
        Self { w, inv, reg }
    }
    fn check(
        &self,
        tw: &[SignedInt],
        tc: &SignedInt,
        wit: &BranchFarkasWitness,
        inf: bool,
    ) -> Result<bool, ProofError> {
        let err = ProofError::InvalidFarkasCertificate;
        if wit.nonneg_mults.len() != self.w {
            return Err(err);
        }
        let denom = parse_nat_dec(&wit.denom).ok_or(err.clone())?;
        let slack = parse_nat_dec(&wit.slack).ok_or(err.clone())?;
        let (mut rhs, mut bc) = (vec![SignedInt::ZERO; self.w], SignedInt::ZERO);
        accum_mults(&wit.inv_mults, self.inv, &mut rhs, &mut bc)?;
        accum_mults(&wit.region_mults, self.reg, &mut rhs, &mut bc)?;
        for (v, ms) in wit.nonneg_mults.iter().enumerate() {
            let m = parse_nat_dec(ms).ok_or(err.clone())?;
            if !m.is_zero() {
                rhs[v] = rhs[v].add_ref(&SignedInt::from_nat(&m));
            }
        }
        if denom.is_zero() {
            let ok = inf
                && !slack.is_zero()
                && rhs.iter().all(SignedInt::is_zero)
                && bc == SignedInt::from_nat(&slack);
            return ok.then_some(false).ok_or(err);
        }
        let di = SignedInt::from_nat(&denom);
        let lhs: Vec<SignedInt> = tw.iter().map(|c| di.mul_ref(c)).collect();
        let diff = cg_ceil_bound(&bc, &vec_gcd_nat(&lhs)).sub_ref(&di.mul_ref(tc));
        if lhs != rhs || diff != SignedInt::from_nat(&slack) {
            return Err(err);
        }
        Ok(true)
    }
}
fn is_unit_row(row: &LinRow, v: usize, coeff: i64) -> bool {
    let t = SignedInt::from_i64(coeff);
    row.0
        .iter()
        .enumerate()
        .all(|(i, c)| if i == v { *c == t } else { c.is_zero() })
}

/// Independently verify an Axiom 16 `PassLinearInvariantCert` in exact arbitrary-precision integer
/// arithmetic (100% solver-free).
pub fn verify_pass_linear_cert(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    sv: usize,
    cert: &PassLinearInvariantCert,
) -> Result<(), ProofError> {
    if w == 0 || w > MAX_POLY_WIDTH || init.len() != w || sv >= w {
        return Err(ProofError::DimensionMismatch);
    }
    if init[sv].is_zero() {
        return Err(ProofError::InitialZero);
    }
    let err = ProofError::InvalidFarkasCertificate;
    if ops.len() > MAX_POLY_OPS
        || cert.prefix_steps > MAX_POLY_PREFIX
        || cert.inequalities.is_empty()
        || !(1..=2).contains(&cert.step_period)
    {
        return Err(err);
    }
    let mut inv: Vec<LinRow> = Vec::with_capacity(cert.inequalities.len());
    for q in &cert.inequalities {
        if q.coeffs.len() != w {
            return Err(ProofError::DimensionMismatch);
        }
        let cs = q.coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect();
        inv.push((cs, parse_signed_dec(&q.rhs).ok_or_else(|| err.clone())?));
    }
    let mut cur = init.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut cur);
        if cur[sv].is_zero() {
            return Err(err);
        }
    }
    if inv.iter().any(|(iw, c)| dot_sn(iw, &cur) < *c) {
        return Err(err);
    }
    let b1 = compile_pass_branches(ops, w).ok_or_else(|| err.clone())?;
    let branches = if cert.step_period == 1 {
        if !cert.mid_safety_witnesses.is_empty() {
            return Err(err);
        }
        b1
    } else {
        if cert.modular_guard.is_some() || cert.mid_safety_witnesses.len() != b1.len() {
            return Err(err);
        }
        let mut fb1 = Vec::new();
        for (i, (b, mw)) in b1.iter().zip(&cert.mid_safety_witnesses).enumerate() {
            if WitCtx::new(w, &inv, &b.region).check(&b.map[sv], &SignedInt::ONE, mw, true)? {
                fb1.push(i);
            }
        }
        compose_step2_branches(&b1, &fb1, w).ok_or_else(|| err.clone())?
    };
    if let Some(mg) = &cert.modular_guard {
        verify_mod_guard_init(mg, w, &cur)?;
    }
    if branches.len() != cert.step_witnesses.len() {
        return Err(err);
    }
    let pz: Vec<bool> = (0..w)
        .map(|v| {
            inv.iter()
                .any(|r| !r.1.is_negative() && is_unit_row(r, v, -1))
        })
        .collect();
    let mut active_count = 0usize;
    for (br, bw) in branches.iter().zip(&cert.step_witnesses) {
        if bw.len() != inv.len() {
            return Err(err);
        }
        let (ctx, mut feas) = (WitCtx::new(w, &inv, &br.region), false);
        for (j, wit) in bw.iter().enumerate() {
            let tw = vec_mul_mat(&inv[j].0, &br.map);
            let mnz = cert.modular_guard.as_ref().is_some_and(|mg| {
                inv[j].1 == SignedInt::ONE
                    && mg.nonzero_vars.iter().any(|&v| is_unit_row(&inv[j], v, 1))
            });
            feas |= match ctx.check(&tw, &inv[j].1, wit, true) {
                Ok(v) => v,
                Err(_) if mnz => ctx.check(&tw, &SignedInt::ZERO, wit, true)?,
                Err(e) => return Err(e),
            };
        }
        if feas {
            if let Some(mg) = &cert.modular_guard {
                verify_mod_guard_branch(mg, br, w, &pz)?;
            }
            active_count += 1;
        }
    }
    if active_count != cert.active_branches {
        return Err(err);
    }
    let sv_w = unit_s(w, sv);
    WitCtx::new(w, &inv, &[]).check(&sv_w, &SignedInt::ONE, &cert.safety_witness, false)?;
    Ok(())
}

// --- Exact Rational Linear Algebra & Dual Bland Simplex Farkas Finder ---
mod farkas;
use farkas::{left_nullspace, solve_dual_farkas};

fn solve_f(
    p: &[LinRow],
    tw: &[SignedInt],
    tc: &SignedInt,
    w: usize,
    m: usize,
    inf: bool,
) -> Option<BranchFarkasWitness> {
    solve_dual_farkas(p, tw, tc, w, m, p.len() - m, inf)
}
fn push_cand(cands: &mut Vec<(Vec<i64>, SignedInt)>, w: Vec<i64>, c: SignedInt) {
    if w.iter().any(|&x| x != 0) && !cands.iter().any(|(ew, ec)| *ew == w && *ec == c) {
        cands.push((w, c));
    }
}
fn add_ns_cands(
    cands: &mut Vec<(Vec<i64>, SignedInt)>,
    maps: &[&[Vec<SignedInt>]],
    act: &[usize],
    s0: &[Nat],
    sv: usize,
    orient: bool,
) {
    let mut rows = Vec::new();
    for mat in maps {
        for &cv in act {
            let mut row = Vec::with_capacity(act.len());
            for &rv in act {
                row.push(if rv == cv {
                    mat[rv][cv].sub_ref(&SignedInt::ONE)
                } else {
                    mat[rv][cv].clone()
                });
            }
            if row.iter().any(|x| !x.is_zero()) {
                rows.push(row);
            }
        }
    }
    for bv in left_nullspace(&rows, act.len()) {
        let mut f = vec![0i64; s0.len()];
        act.iter().enumerate().for_each(|(i, &v)| f[v] = bv[i]);
        if orient && f[sv] < 0 {
            f.iter_mut().for_each(|x| *x = -*x);
        }
        let val = dot_i64(&f, s0);
        if orient && f[sv] > 0 {
            if val.is_positive() {
                push_cand(cands, f, val);
            }
        } else {
            let neg = f.iter().map(|&x| -x).collect();
            push_cand(cands, f, val.clone());
            push_cand(cands, neg, val.neg_ref());
        }
    }
}
fn collect_candidates(
    brs: &[CompiledPassBranch],
    w: usize,
    s0: &[Nat],
    s1: &[Nat],
    sv: usize,
) -> Vec<(Vec<i64>, SignedInt)> {
    let (mut cands, mut act) = (Vec::new(), Vec::with_capacity(w));
    for v in 0..w {
        if s0[v].is_zero() && brs.iter().all(|b| b.map[v].iter().all(SignedInt::is_zero)) {
            push_cand(&mut cands, unit_i(w, v, -1), SignedInt::ZERO);
        } else {
            act.push(v);
        }
    }
    let all_maps: Vec<&[Vec<SignedInt>]> = brs.iter().map(|b| b.map.as_slice()).collect();
    add_ns_cands(&mut cands, &all_maps, &act, s0, sv, false);
    for v in (0..w).filter(|&v| !s0[v].is_zero()) {
        if brs.iter().all(|b| {
            b.map[v][v] >= SignedInt::ONE && (0..w).all(|u| u == v || !b.map[v][u].is_negative())
        }) {
            push_cand(&mut cands, unit_i(w, v, 1), SignedInt::from_nat(&s0[v]));
        }
    }
    let mut vis = Vec::new();
    for st in [s0, s1] {
        if let Some(bi) = brs
            .iter()
            .position(|b| b.region.iter().all(|(a, r)| dot_sn(a, st) >= *r))
        {
            if !vis.contains(&bi) {
                vis.push(bi);
            }
        }
    }
    for bi in vis {
        let b = &brs[bi];
        add_ns_cands(&mut cands, &[b.map.as_slice()], &act, s0, sv, true);
        let dx_sv = dot_sn(&b.map[sv], s0).sub_ref(&SignedInt::from_nat(&s0[sv]));
        if !dx_sv.is_negative() {
            continue;
        }
        let a_mag = abs_nat(&dx_sv);
        for &u in act.iter().filter(|&&u| u != sv) {
            let dx_u = dot_sn(&b.map[u], s0).sub_ref(&SignedInt::from_nat(&s0[u]));
            if dx_u.is_negative() {
                let b_mag = abs_nat(&dx_u);
                let g = gcd_nat(a_mag.clone(), b_mag.clone());
                let (ca, cb) = (b_mag.div_rem(&g).0.to_u64(), a_mag.div_rem(&g).0.to_u64());
                if let (Some(ca), Some(cb)) = (ca, cb) {
                    if (1..=1000).contains(&ca) && (1..=1000).contains(&cb) {
                        let mut cw = vec![0i64; w];
                        (cw[sv], cw[u]) = (ca as i64, -(cb as i64));
                        let val = dot_i64(&cw, s0);
                        if val.is_positive() {
                            push_cand(&mut cands, cw, val);
                        }
                    }
                }
            }
        }
    }
    push_cand(&mut cands, unit_i(w, sv, 1), SignedInt::ONE);
    if s0[sv] > Nat::ONE {
        push_cand(&mut cands, unit_i(w, sv, 1), SignedInt::from_nat(&s0[sv]));
    }
    cands
}

fn minimize_cert(
    prefix_steps: usize,
    step_period: u8,
    cands: &[(Vec<i64>, SignedInt)],
    step_wits: &[Vec<BranchFarkasWitness>],
    mid_wits: &[BranchFarkasWitness],
    safety_wit: &BranchFarkasWitness,
    modular_guard: Option<PassModularGuard>,
) -> PassLinearInvariantCert {
    let mut used = vec![false; cands.len()];
    for w in core::iter::once(safety_wit).chain(mid_wits) {
        used.iter_mut()
            .zip(&w.inv_mults)
            .for_each(|(u, ms)| *u |= ms != "0");
    }
    if modular_guard.is_some() {
        for (u, (cw, c)) in used.iter_mut().zip(cands) {
            *u |= !c.is_negative() && cw.iter().filter(|&&x| x != 0).count() == 1;
        }
    }
    let mut ch = true;
    while ch {
        ch = false;
        for j in (0..cands.len()).filter(|&j| used[j]).collect::<Vec<_>>() {
            for bw in step_wits {
                for (u, ms) in used.iter_mut().zip(&bw[j].inv_mults) {
                    if ms != "0" && !*u {
                        *u = true;
                        ch = true;
                    }
                }
            }
        }
    }
    let kept: Vec<usize> = (0..cands.len()).filter(|&i| used[i]).collect();
    let filt = |w: &BranchFarkasWitness| BranchFarkasWitness {
        denom: w.denom.clone(),
        inv_mults: kept.iter().map(|&k| w.inv_mults[k].clone()).collect(),
        region_mults: w.region_mults.clone(),
        nonneg_mults: w.nonneg_mults.clone(),
        slack: w.slack.clone(),
    };
    let (mut active_branches, mut step_witnesses) = (0usize, Vec::with_capacity(step_wits.len()));
    for bw in step_wits {
        let row: Vec<_> = kept.iter().map(|&j| filt(&bw[j])).collect();
        active_branches += usize::from(row.iter().any(|w| w.denom != "0"));
        step_witnesses.push(row);
    }
    let mut inequalities = Vec::with_capacity(kept.len());
    for &k in &kept {
        inequalities.push(PassLinearIneq {
            coeffs: cands[k].0.clone(),
            rhs: cands[k].1.to_string(),
        });
    }
    PassLinearInvariantCert {
        prefix_steps,
        step_period,
        inequalities,
        step_witnesses,
        mid_safety_witnesses: mid_wits.iter().map(filt).collect(),
        safety_witness: filt(safety_wit),
        active_branches,
        modular_guard,
    }
}

fn cands_to_rows(cands: &[(Vec<i64>, SignedInt)]) -> Vec<LinRow> {
    let to_s = |w: &[i64]| w.iter().map(|&x| SignedInt::from_i64(x)).collect();
    cands.iter().map(|(w, c)| (to_s(w), c.clone())).collect()
}
fn prove_branch_infeasible(prem: &[LinRow], w: usize, m: usize) -> Option<BranchFarkasWitness> {
    let mut inf = solve_f(prem, &vec![SignedInt::ZERO; w], &SignedInt::ONE, w, m, true)?;
    if inf.denom != "0" {
        let (d, sl) = (parse_nat_dec(&inf.denom)?, parse_nat_dec(&inf.slack)?);
        inf.denom = "0".into();
        inf.slack = d.add_ref(&sl).to_decimal_string();
    }
    (inf.denom == "0").then_some(inf)
}
fn make_prem(inv: &[LinRow], reg: &[LinRow]) -> Vec<LinRow> {
    let mut p = inv.to_vec();
    p.extend(reg.iter().cloned());
    p
}
struct ProveEnv<'a> {
    ops: &'a [CompactOp],
    w: usize,
    init: &'a [Nat],
    sv: usize,
}
impl ProveEnv<'_> {
    fn mid_safety(
        &self,
        b1: &[CompiledPassBranch],
        inv: &[LinRow],
    ) -> Option<(Vec<BranchFarkasWitness>, Vec<usize>)> {
        let (m, mut mwits, mut feas) = (inv.len(), Vec::with_capacity(b1.len()), Vec::new());
        for (i, br) in b1.iter().enumerate() {
            let prem = make_prem(inv, &br.region);
            if let Some(inf) = prove_branch_infeasible(&prem, self.w, m) {
                mwits.push(inf);
                continue;
            }
            let wit = solve_f(&prem, &br.map[self.sv], &SignedInt::ONE, self.w, m, true)?;
            if wit.denom != "0" {
                feas.push(i);
            }
            mwits.push(wit);
        }
        Some((mwits, feas))
    }
    fn farkas_loop(
        &self,
        brs: &[CompiledPassBranch],
        cands: &mut Vec<(Vec<i64>, SignedInt)>,
        relax: bool,
    ) -> Option<Vec<Vec<BranchFarkasWitness>>> {
        let mut relaxed = vec![false; cands.len()];
        while !cands.is_empty() {
            let (m, inv) = (cands.len(), cands_to_rows(cands));
            let (mut all, mut failed) = (Vec::with_capacity(brs.len()), None);
            'br: for br in brs {
                let prem = make_prem(&inv, &br.region);
                let (mut bw, mut cinf) = (Vec::with_capacity(m), None::<BranchFarkasWitness>);
                for (j, (iw, ic)) in inv.iter().enumerate() {
                    if let Some(ref inf) = cinf {
                        bw.push(inf.clone());
                        continue;
                    }
                    let tw = vec_mul_mat(iw, &br.map);
                    if let Some(wit) = solve_f(&prem, &tw, ic, self.w, m, true) {
                        if wit.denom == "0" {
                            cinf = Some(wit.clone());
                        }
                        bw.push(wit);
                    } else {
                        failed = Some((j, vec_gcd_nat(&tw)));
                        break 'br;
                    }
                }
                all.push(bw);
            }
            let Some((fi, gt)) = failed else {
                return Some(all);
            };
            if relax && !relaxed[fi] && gt > Nat::ONE {
                let gs = SignedInt::from_nat(&gt);
                let rnd = cands[fi].1.div_floor(&gs).mul_ref(&gs);
                if rnd < cands[fi].1 && (cands[fi].0[self.sv] <= 0 || rnd.is_positive()) {
                    cands[fi].1 = rnd;
                    relaxed[fi] = true;
                    continue;
                }
            }
            cands.remove(fi);
            relaxed.remove(fi);
        }
        None
    }
    fn finalize(
        &self,
        pfx: usize,
        period: u8,
        cands: &[(Vec<i64>, SignedInt)],
        swits: &[Vec<BranchFarkasWitness>],
        mwits: &[BranchFarkasWitness],
        mg: Option<PassModularGuard>,
    ) -> Option<PassLinearInvariantCert> {
        let (inv, sv_w) = (cands_to_rows(cands), unit_s(self.w, self.sv));
        let sw = solve_f(&inv, &sv_w, &SignedInt::ONE, self.w, cands.len(), false)?;
        let cert = minimize_cert(pfx, period, cands, swits, mwits, &sw, mg);
        verify_pass_linear_cert(self.ops, self.w, self.init, self.sv, &cert)
            .ok()
            .map(|()| cert)
    }
    fn try_modular(
        &self,
        brs: &[CompiledPassBranch],
        traj: &[Vec<Nat>],
        pfx: usize,
    ) -> Option<PassLinearInvariantCert> {
        let (mut cands, mut pzero) = (Vec::with_capacity(self.w), vec![false; self.w]);
        for (v, z) in pzero.iter_mut().enumerate() {
            if traj.iter().all(|s| s[v].is_zero()) {
                cands.push((unit_i(self.w, v, -1), SignedInt::ZERO));
                *z = true;
            } else if traj.iter().all(|s| !s[v].is_zero()) {
                cands.push((unit_i(self.w, v, 1), SignedInt::ONE));
            }
        }
        let (m, inv) = (cands.len(), cands_to_rows(&cands));
        if m == 0 {
            return None;
        }
        let (mut all, mut feas, mut fvars) =
            (Vec::with_capacity(brs.len()), Vec::new(), Vec::new());
        for br in brs {
            let prem = make_prem(&inv, &br.region);
            if let Some(inf) = prove_branch_infeasible(&prem, self.w, m) {
                all.push(vec![inf; m]);
                continue;
            }
            let mut bw = Vec::with_capacity(m);
            for (j, (iw, ic)) in inv.iter().enumerate() {
                let tw = vec_mul_mat(iw, &br.map);
                if let Some(wit) = solve_f(&prem, &tw, ic, self.w, m, true) {
                    bw.push(wit);
                } else {
                    let v = (0..self.w)
                        .find(|&v| inv[j].1 == SignedInt::ONE && is_unit_row(&inv[j], v, 1))?;
                    bw.push(solve_f(&prem, &tw, &SignedInt::ZERO, self.w, m, true)?);
                    if !fvars.contains(&v) {
                        fvars.push(v);
                    }
                }
            }
            feas.push(br);
            all.push(bw);
        }
        let mg = discover_modular_guard(&feas, self.w, &traj[0], &pzero, &fvars)?;
        self.finalize(pfx, 1, &cands, &all, &[], Some(mg))
    }
    fn try_step2(
        &self,
        b1: &[CompiledPassBranch],
        traj: &[Vec<Nat>],
        pfx: usize,
    ) -> Option<PassLinearInvariantCert> {
        if traj.len() < 2 {
            return None;
        }
        let act: Vec<usize> = (0..self.w)
            .filter(|&v| !traj.iter().all(|s| s[v].is_zero()))
            .collect();
        let mut cands = collect_pullback_candidates(b1, &act, traj, self.sv, self.w);
        let (_, fb1) = self.mid_safety(b1, &cands_to_rows(&cands))?;
        let b2 = compose_step2_branches(b1, &fb1, self.w)?;
        for (cw, c) in collect_candidates(&b2, self.w, &traj[0], &traj[1], self.sv)
            .into_iter()
            .chain(collect_pullback_candidates(
                &b2, &act, traj, self.sv, self.w,
            ))
        {
            push_cand(&mut cands, cw, c);
        }
        let swits = self.farkas_loop(&b2, &mut cands, false)?;
        let (mwits, ff) = self.mid_safety(b1, &cands_to_rows(&cands))?;
        (ff == fb1)
            .then(|| self.finalize(pfx, 2, &cands, &swits, &mwits, None))
            .flatten()
    }
}

/// Attempt to discover and independently certify a pass-level piecewise-linear polyhedral
/// invariant (`Axiom 16`) proving `state[stop_var] > 0` for all `t >= 0`.
#[must_use]
pub fn try_prove_never_pass_linear(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    sv: usize,
) -> Option<PassLinearInvariantCert> {
    let bad = w == 0 || w > MAX_POLY_WIDTH || ops.len() > MAX_POLY_OPS || init.len() != w;
    if bad || sv >= w || init[sv].is_zero() {
        return None;
    }
    let env = ProveEnv { ops, w, init, sv };
    let brs = compile_pass_branches(ops, w)?;
    let max_t = MAX_POLY_PREFIX + 2 * PULLBACK_TRACE_STEPS + 1;
    let traj = build_pullback_trace(ops, init, sv, max_t)?;
    let mp1 = 4.min(traj.len().saturating_sub(2));
    for with_pb in [false, true] {
        for pfx in 0..=mp1 {
            let (s0, end) = (&traj[pfx], (pfx + PULLBACK_TRACE_STEPS + 1).min(traj.len()));
            let mut cands = collect_candidates(&brs, w, s0, &traj[pfx + 1], sv);
            if with_pb {
                let act: Vec<usize> = (0..w)
                    .filter(|&v| {
                        !s0[v].is_zero()
                            || !brs.iter().all(|b| b.map[v].iter().all(SignedInt::is_zero))
                    })
                    .collect();
                for (cw, rhs) in collect_pullback_candidates(&brs, &act, &traj[pfx..end], sv, w) {
                    push_cand(&mut cands, cw, rhs);
                }
            }
            if let Some(c) = env
                .farkas_loop(&brs, &mut cands, true)
                .and_then(|sw| env.finalize(pfx, 1, &cands, &sw, &[], None))
            {
                return Some(c);
            }
        }
    }
    for pfx in 0..=mp1 {
        let end = (pfx + PULLBACK_TRACE_STEPS + 1).min(traj.len());
        if let Some(c) = env.try_modular(&brs, &traj[pfx..end], pfx) {
            return Some(c);
        }
    }
    for pfx in 0..=MAX_POLY_PREFIX.min(traj.len().saturating_sub(3)) {
        let sub: Vec<_> = traj[pfx..]
            .iter()
            .step_by(2)
            .take(PULLBACK_TRACE_STEPS + 1)
            .cloned()
            .collect();
        if let Some(c) = env.try_step2(&brs, &sub, pfx) {
            return Some(c);
        }
    }
    None
}
