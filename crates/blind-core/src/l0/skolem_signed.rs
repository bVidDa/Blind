//! Certified zero-float Skolem & Positivity solver for signed Linear Recurrence Sequences (LRS).
//!
//! Decides `exists n >= 0: u_n == 0` for integer recurrences of order `1 <= k <= 12`:
//! `u_{n+k} = c_0 * u_{n+k-1} + c_1 * u_{n+k-2} + ... + c_{k-1} * u_n`
//! with deep algebraic certification for orders `k <= 5` and exact structural, modular, and
//! spectral engines for higher orders. Strictly zero floating-point arithmetic anywhere.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt::Write as _;

use blind_bigint::{BitBudget, Nat, SignedInt};
use serde::Serialize;

use crate::l0::cfinite_positivity::{
    isolate_real_roots, poly_eval_dyadic_sign, CFiniteRecurrence, Dyadic, DyadicInterval,
};
use crate::l0::dynamic::NewtonPoly;
use crate::l0::ehrhart::{abs_nat, gcd_nat};
use crate::l0::pass_polyhedron::parse_signed_dec;
use crate::l0::poly_roots::same_sign_horizon;
use crate::l0::positive_fir::nat_isqrt;
use crate::l0::rational_spectrum::{
    berkowitz_charpoly, factor_rational_spectrum, poly_div_exact_monic,
};

const DEFAULT_HORIZON: usize = 512;
const MAX_ORDER: usize = 12;
const MAX_POS_SEMI_CUTOFF: usize = 128;
const MAX_PERIODIC_PERIOD: usize = 256;
const MAX_QUASI_PERIOD: usize = 24;
const MAX_MOD_STEPS: usize = 4096;
const MAX_MOD_TRANSIENT: usize = 32;
const MAX_DOM_BOUND: usize = 1024;
const MODULUS_CANDIDATES: &[u64] = &[
    2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 49, 64, 81, 121, 125, 128,
];
const COMPLEX_STRIDES: &[usize] = &[2, 3, 4, 6, 8, 12];

/// Exact sound proof strategy certifying `u_n != 0` for all `n >= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SkolemProofKind {
    PositiveSemigroup,
    CyclotomicPeriodic { period: usize },
    CyclotomicQuasiPoly { period: usize, degree: usize },
    RealDominantRoot { bound_n: usize, root_interval_lo: String, root_interval_hi: String },
    ModularNonZero { modulus: u64, period: usize },
    ComplexConjugateDominant { bound_n: usize },
}

/// Decision outcome of the exact zero-float Skolem solver.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SkolemVerdict {
    ZeroFound { index: usize },
    NeverZero { method: SkolemProofKind, cutoff_n: usize, details: String },
    UndecidedUpTo { checked_horizon: usize, reason: String },
}

/// Complete certified Skolem report including optional pure-LIA SMT-LIB2 certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SkolemReport {
    pub order: usize,
    pub verdict: SkolemVerdict,
    pub smt2_certificate: Option<String>,
}

// --- Exact Dyadic, Polynomial, and Matrix Helpers ---

fn pow2_nat(e: u32) -> Nat { Nat::from_u64(2).pow_u64_budget(u64::from(e), &BitBudget::unbounded()).unwrap() }
fn dyadic_reduce(mut d: Dyadic) -> Dyadic {
    if d.num.is_zero() { return Dyadic::from_i64(0); }
    while d.shift > 0 { let Some(h) = d.num.div_exact(2) else { break }; (d.num, d.shift) = (h, d.shift - 1); }
    d
}
fn dyadic_to_string(d: &Dyadic) -> String {
    let r = dyadic_reduce(d.clone());
    if r.shift == 0 { r.num.to_string() } else { format!("{}/{}", r.num, pow2_nat(r.shift).to_decimal_string()) }
}
fn parse_dyadic_str(s: &str) -> Option<Dyadic> {
    let Some((ns, ds)) = s.trim().split_once('/') else { return Some(Dyadic::from_signed(parse_signed_dec(s.trim())?)); };
    let (num, mut cur, mut shift) = (parse_signed_dec(ns.trim())?, parse_signed_dec(ds.trim())?.to_nat()?, 0u32);
    if cur.is_zero() { return None; }
    while !cur.is_one() {
        let (q, r) = cur.div_rem_u64(2);
        if r != 0 || shift >= 256 { return None; }
        (cur, shift) = (q, shift + 1);
    }
    Some(dyadic_reduce(Dyadic { num, shift }))
}
fn dyadic_floor_shift(d: &Dyadic, max_shift: u32) -> Dyadic {
    let r = dyadic_reduce(d.clone());
    if r.shift <= max_shift { return r; }
    Dyadic { num: r.num.div_floor(&SignedInt::from_nat(&pow2_nat(r.shift - max_shift))), shift: max_shift }
}
fn dyadic_ceil_shift(d: &Dyadic, max_shift: u32) -> Dyadic {
    let r = dyadic_reduce(d.clone());
    if r.shift <= max_shift { return r; }
    let (q, rem) = abs_nat(&r.num).div_rem(&pow2_nat(r.shift - max_shift));
    let num = if r.num.is_negative() { SignedInt::from_nat(&q).neg_ref() }
              else { SignedInt::from_nat(&(if rem.is_zero() { q } else { q.add_u64(1) })) };
    dyadic_reduce(Dyadic { num, shift: max_shift })
}

fn d_max(a: &Dyadic, b: &Dyadic) -> Dyadic { if a.cmp_dyadic(b) == Ordering::Greater { a.clone() } else { b.clone() } }
fn d_min(a: &Dyadic, b: &Dyadic) -> Dyadic { if a.cmp_dyadic(b) == Ordering::Less { a.clone() } else { b.clone() } }
fn trim_poly(p: &[SignedInt]) -> Vec<SignedInt> { p[..p.iter().rposition(|c| !c.is_zero()).map_or(0, |i| i + 1)].to_vec() }
fn poly_deriv(p: &[SignedInt]) -> Vec<SignedInt> { (1..p.len()).map(|i| p[i].mul_ref(&SignedInt::from_i64(i as i64))).collect() }
fn eval_seq(coeffs: &[SignedInt], init: &[SignedInt], count: usize) -> Vec<SignedInt> { CFiniteRecurrence { coeffs: coeffs.to_vec(), init: init.to_vec() }.eval_prefix(count) }
fn charpoly_of(coeffs: &[SignedInt]) -> Vec<SignedInt> { CFiniteRecurrence { coeffs: coeffs.to_vec(), init: Vec::new() }.charpoly() }
fn mat_ident(k: usize) -> Vec<Vec<SignedInt>> { (0..k).map(|i| (0..k).map(|j| if i == j { SignedInt::ONE } else { SignedInt::ZERO }).collect()).collect() }
fn rem_euclid_u64(x: &SignedInt, m: u64) -> u64 { let (_, r) = abs_nat(x).div_rem_u64(m); if x.is_negative() && r != 0 { m - r } else { r } }
fn smt_int(x: &SignedInt) -> String { if x.is_negative() { format!("(- {})", abs_nat(x).to_decimal_string()) } else { x.to_string() } }

fn poly_primitive(p: &[SignedInt]) -> Vec<SignedInt> {
    let p = trim_poly(p);
    let g = p.iter().fold(Nat::ZERO, |a, c| if c.is_zero() { a } else { gcd_nat(a, abs_nat(c)) });
    if g.is_zero() || g.is_one() { return p; }
    p.iter().map(|c| {
        let q = SignedInt::from_nat(&abs_nat(c).div_rem(&g).0);
        if c.is_negative() { q.neg_ref() } else { q }
    }).collect()
}

fn poly_pseudo_rem(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> {
    let (mut r, b) = (trim_poly(a), trim_poly(b));
    if b.is_empty() || r.len() < b.len() { return r; }
    let (db, lb) = (b.len() - 1, b[b.len() - 1].clone());
    while r.len() > db {
        let (shift, lr) = (r.len() - 1 - db, r[r.len() - 1].clone());
        r.iter_mut().for_each(|c| *c = c.mul_ref(&lb));
        for (i, bi) in b.iter().enumerate() {
            r[shift + i] = r[shift + i].sub_ref(&lr.mul_ref(bi));
        }
        r = trim_poly(&r);
    }
    poly_primitive(&r)
}

fn poly_gcd(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> {
    let (mut x, mut y) = (poly_primitive(a), poly_primitive(b));
    while !y.is_empty() {
        let r = poly_pseudo_rem(&x, &y);
        (x, y) = (y, r);
    }
    if x.last().is_some_and(SignedInt::is_negative) { x.iter().map(SignedInt::neg_ref).collect() } else { x }
}

fn poly_div_primitive(a: &[SignedInt], b: &[SignedInt]) -> Option<Vec<SignedInt>> {
    let (mut rem, b) = (trim_poly(a), trim_poly(b));
    if b.is_empty() || rem.len() < b.len() { return None; }
    let (db, lb) = (b.len() - 1, b[b.len() - 1].clone());
    let (lb_mag, qlen) = (abs_nat(&lb), rem.len() - db);
    let mut q = vec![SignedInt::ZERO; qlen];
    for i in (0..qlen).rev() {
        let c = rem[i + db].clone();
        if !c.is_zero() {
            let (qm, r) = abs_nat(&c).div_rem(&lb_mag);
            if !r.is_zero() { return None; }
            let qi = SignedInt::from_nat(&qm);
            let qi = if c.is_negative() != lb.is_negative() { qi.neg_ref() } else { qi };
            q[i] = qi.clone();
            for (j, bj) in b.iter().enumerate() {
                rem[i + j] = rem[i + j].sub_ref(&qi.mul_ref(bj));
            }
        }
    }
    rem.iter().all(SignedInt::is_zero).then(|| poly_primitive(&q))
}

fn poly_sqfree_monic(p: &[SignedInt]) -> Vec<SignedInt> {
    let mut sq = poly_div_primitive(p, &poly_gcd(p, &poly_deriv(p))).unwrap_or_else(|| trim_poly(p));
    if sq.last().is_some_and(SignedInt::is_negative) {
        sq = sq.into_iter().map(|c| c.neg_ref()).collect();
    }
    sq
}

fn poly_eval_interval(p: &[SignedInt], iv: &DyadicInterval) -> DyadicInterval {
    let p = trim_poly(p);
    let Some((last, rest)) = p.split_last() else { return DyadicInterval::point(Dyadic::from_i64(0)); };
    rest.iter().rev().fold(DyadicInterval::point(Dyadic::from_signed(last.clone())), |acc, c| {
        acc.mul(iv).add(&DyadicInterval::point(Dyadic::from_signed(c.clone())))
    })
}

fn refine_root_interval(q: &[SignedInt], iv: &mut DyadicInterval, steps: usize) {
    let mut s_hi = poly_eval_dyadic_sign(q, &iv.hi);
    if s_hi == 0 { iv.lo = iv.hi.clone(); return; }
    if poly_eval_dyadic_sign(q, &iv.lo) == 0 { iv.hi = iv.lo.clone(); return; }
    for _ in 0..steps {
        if iv.lo.cmp_dyadic(&iv.hi) == Ordering::Equal { break; }
        let mid = dyadic_reduce(iv.lo.midpoint(&iv.hi));
        let sm = poly_eval_dyadic_sign(q, &mid);
        if sm == 0 { (iv.lo, iv.hi) = (mid.clone(), mid); return; }
        if sm == s_hi { (iv.hi, s_hi) = (mid, sm); } else { iv.lo = mid; }
    }
}

fn companion_matrix(coeffs: &[SignedInt]) -> Vec<Vec<SignedInt>> {
    let k = coeffs.len();
    let mut m = vec![vec![SignedInt::ZERO; k]; k];
    for (i, row) in m.iter_mut().enumerate().take(k.saturating_sub(1)) { row[i + 1] = SignedInt::ONE; }
    for j in 0..k { m[k - 1][j] = coeffs[k - 1 - j].clone(); }
    m
}

fn mat_mul(a: &[Vec<SignedInt>], b: &[Vec<SignedInt>]) -> Vec<Vec<SignedInt>> {
    let k = a.len();
    let mut out = vec![vec![SignedInt::ZERO; k]; k];
    for i in 0..k {
        for t in 0..k {
            if !a[i][t].is_zero() {
                for j in 0..k {
                    if !b[t][j].is_zero() { out[i][j] = out[i][j].add_ref(&a[i][t].mul_ref(&b[t][j])); }
                }
            }
        }
    }
    out
}

fn mat_pow(base: &[Vec<SignedInt>], mut exp: usize) -> Vec<Vec<SignedInt>> {
    let (mut acc, mut cur) = (mat_ident(base.len()), base.to_vec());
    while exp > 0 {
        if (exp & 1) != 0 { acc = mat_mul(&acc, &cur); }
        exp >>= 1;
        if exp > 0 { cur = mat_mul(&cur, &cur); }
    }
    acc
}

fn mat_eval_poly_is_zero(poly: &[SignedInt], m: &[Vec<SignedInt>]) -> bool {
    let k = m.len();
    let (mut acc, mut pwr) = (vec![vec![SignedInt::ZERO; k]; k], mat_ident(k));
    for (deg, c) in poly.iter().enumerate() {
        if !c.is_zero() {
            for i in 0..k {
                for j in 0..k {
                    if !pwr[i][j].is_zero() { acc[i][j] = acc[i][j].add_ref(&c.mul_ref(&pwr[i][j])); }
                }
            }
        }
        if deg + 1 < poly.len() { pwr = mat_mul(&pwr, m); }
    }
    acc.iter().all(|row| row.iter().all(SignedInt::is_zero))
}

// --- Pure-LIA SMT-LIB2 Certificate Emitters ---

fn emit_smt2_positive_semigroup(coeffs: &[SignedInt], cutoff_n: usize, pos: bool) -> String {
    let (k, cmp) = (coeffs.len(), if pos { ">" } else { "<" });
    let mut s = format!("; QF_LIA PositiveSemigroup (cutoff={cutoff_n})\n(set-logic QF_LIA)\n");
    for i in 0..k { let _ = writeln!(s, "(declare-const x_{i} Int)\n(assert ({cmp} x_{i} 0))"); }
    let mut rhs = String::from("(+");
    for (i, ci) in coeffs.iter().enumerate() { let _ = write!(rhs, " (* {} x_{})", smt_int(ci), k - 1 - i); }
    let _ = writeln!(s, "(assert (not ({cmp} {rhs}) 0)))\n(check-sat)");
    s
}

fn emit_smt2_cyclotomic_periodic(k: usize, vals: &[SignedInt], cutoff: usize, period: usize, anti: bool) -> String {
    let mut s = String::from("; QF_LIA CyclotomicPeriodic\n(set-logic QF_LIA)\n");
    for (i, v) in vals.iter().enumerate().take(cutoff + period + k) {
        let _ = writeln!(s, "(declare-const u_{i} Int)\n(assert (= u_{i} {}))", smt_int(v));
    }
    let mut chk = String::from("(and");
    for i in 0..(cutoff + period) { let _ = write!(chk, " (not (= u_{i} 0))"); }
    for i in 0..k {
        let (a, b) = (cutoff + i, cutoff + period + i);
        let _ = if anti { write!(chk, " (= u_{b} (- u_{a}))") } else { write!(chk, " (= u_{b} u_{a})") };
    }
    let _ = writeln!(s, "(assert (not {chk})))\n(check-sat)");
    s
}

fn emit_smt2_modular_nonzero(coeffs: &[SignedInt], cyc: &[u64], m: u64, cutoff: usize, period: usize) -> String {
    let k = coeffs.len();
    let mut s = format!("; QF_LIA ModularNonZero (mod={m}, cutoff={cutoff}, period={period})\n(set-logic QF_LIA)\n");
    for (i, &r) in cyc.iter().enumerate() { let _ = writeln!(s, "(declare-const r_{i} Int)\n(assert (= r_{i} {r}))"); }
    let mut ok = String::from("(and");
    for i in 0..period {
        let _ = write!(ok, " (> r_{i} 0) (< r_{i} {m})");
        let mut lhs = String::from("(+");
        for (j, cj) in coeffs.iter().enumerate() {
            let _ = write!(lhs, " (* {} r_{})", smt_int(cj), (i + k - 1 - j) % period);
        }
        let _ = write!(ok, " (= (mod {lhs}) {m}) r_{})", (i + k) % period);
    }
    let _ = writeln!(s, "(assert (not {ok})))\n(check-sat)");
    s
}

// --- Engine 1: PositiveSemigroup & Engine 2a: CyclotomicPeriodic ---

fn try_positive_semigroup(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let k = coeffs.len();
    if !coeffs.iter().all(|c| !c.is_negative()) || !coeffs.iter().any(SignedInt::is_positive) { return None; }
    let need = MAX_POS_SEMI_CUTOFF + k;
    let owned;
    let seq = if vals.len() >= need { vals } else { owned = eval_seq(coeffs, init, need); &owned };
    for cutoff in 0..=MAX_POS_SEMI_CUTOFF {
        if cutoff > 0 && seq[cutoff - 1].is_zero() { return None; }
        let win = &seq[cutoff..cutoff + k];
        let (all_pos, all_neg) = (win.iter().all(SignedInt::is_positive), win.iter().all(SignedInt::is_negative));
        if all_pos || all_neg {
            return Some(SkolemReport {
                order: k,
                verdict: SkolemVerdict::NeverZero {
                    method: SkolemProofKind::PositiveSemigroup,
                    cutoff_n: cutoff,
                    details: format!("Non-negative LRS preserves strict sign from n={cutoff}"),
                },
                smt2_certificate: Some(emit_smt2_positive_semigroup(coeffs, cutoff, all_pos)),
            });
        }
    }
    None
}

fn verify_positive_semigroup(coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize) -> Result<(), String> {
    if !coeffs.iter().all(|c| !c.is_negative()) || !coeffs.iter().any(SignedInt::is_positive) {
        return Err("PositiveSemigroup requires c_i >= 0 and some c_i > 0".into());
    }
    let seq = eval_seq(coeffs, init, cutoff_n + coeffs.len());
    if let Some(j) = seq[..cutoff_n].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} < cutoff_n {cutoff_n}"));
    }
    let win = &seq[cutoff_n..cutoff_n + coeffs.len()];
    if win.iter().all(SignedInt::is_positive) || win.iter().all(SignedInt::is_negative) {
        Ok(())
    } else {
        Err("Window at cutoff_n lacks uniform strict sign".into())
    }
}

fn try_cyclotomic_periodic(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let k = coeffs.len();
    let spec = factor_rational_spectrum(charpoly_of(coeffs));
    let mut cutoffs = vec![0usize];
    if spec.zero_mult > 0 && spec.zero_mult <= 16 { cutoffs.push(spec.zero_mult); }
    for c in 1..=k.min(8) { if !cutoffs.contains(&c) { cutoffs.push(c); } }
    let max_need = cutoffs.iter().copied().max().unwrap_or(0) + MAX_PERIODIC_PERIOD + k;
    let owned;
    let seq = if vals.len() >= max_need { vals } else { owned = eval_seq(coeffs, init, max_need); &owned };
    for cutoff in cutoffs {
        if seq[..cutoff].iter().any(SignedInt::is_zero) { continue; }
        for period in 1..=MAX_PERIODIC_PERIOD {
            if seq[cutoff + period - 1].is_zero() { break; }
            let same = (0..k).all(|i| seq[cutoff + period + i] == seq[cutoff + i]);
            let anti = !same && (0..k).all(|i| seq[cutoff + period + i] == seq[cutoff + i].neg_ref());
            if same || anti {
                return Some(SkolemReport {
                    order: k,
                    verdict: SkolemVerdict::NeverZero {
                        method: SkolemProofKind::CyclotomicPeriodic { period },
                        cutoff_n: cutoff,
                        details: format!("Exact {} cycle of period {period} from n={cutoff}", if anti { "anti-periodic" } else { "periodic" }),
                    },
                    smt2_certificate: Some(emit_smt2_cyclotomic_periodic(k, seq, cutoff, period, anti)),
                });
            }
        }
    }
    None
}

fn verify_cyclotomic_periodic(coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize, period: usize) -> Result<(), String> {
    if period == 0 { return Err("CyclotomicPeriodic requires period >= 1".into()); }
    let k = coeffs.len();
    let seq = eval_seq(coeffs, init, cutoff_n + period + k);
    if let Some(j) = seq[..cutoff_n + period].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} within periodic cycle"));
    }
    let same = (0..k).all(|i| seq[cutoff_n + period + i] == seq[cutoff_n + i]);
    let anti = (0..k).all(|i| seq[cutoff_n + period + i] == seq[cutoff_n + i].neg_ref());
    if same || anti { Ok(()) } else { Err("Periodic state window mismatch".into()) }
}

// --- Engine 2b: CyclotomicQuasiPoly (repeated roots of unity) ---

fn strided_newton_diffs(seq: &[SignedInt], start: usize, period: usize, deg: usize) -> Vec<SignedInt> {
    let mut row: Vec<SignedInt> = (0..=deg).map(|j| seq[start + j * period].clone()).collect();
    let mut out = vec![row[0].clone()];
    for _ in 0..deg {
        for i in 0..(row.len() - 1) { row[i] = row[i + 1].sub_ref(&row[i]); }
        row.pop();
        out.push(row[0].clone());
    }
    out
}

/// Exact check: `Ok(())` iff Newton polynomial has NO integer root `m >= 0`, `Err(Some(m0))` if root found.
fn certify_newton_root_free_nat(diffs: &[SignedInt]) -> Result<(), Option<usize>> {
    let eff = diffs.iter().rposition(|c| !c.is_zero()).unwrap_or(0);
    if diffs[0].is_zero() { return Err(Some(0)); }
    if eff == 0
        || (diffs[0].is_positive() && diffs[1..=eff].iter().all(|c| !c.is_negative()))
        || (diffs[0].is_negative() && diffs[1..=eff].iter().all(|c| !c.is_positive()))
    {
        return Ok(());
    }
    if eff == 1 {
        let (b, a) = (&diffs[0], &diffs[1]);
        if a.is_positive() == b.is_positive() { return Ok(()); }
        let (q, r) = abs_nat(b).div_rem(&abs_nat(a));
        return if r.is_zero() { Err(q.to_u64().map(|v| v as usize)) } else { Ok(()) };
    }
    if eff == 2 {
        let s2 = SignedInt::from_i64(2);
        let (a, b, c) = (&diffs[2], diffs[1].mul_ref(&s2).sub_ref(&diffs[2]), diffs[0].mul_ref(&s2));
        let disc = b.mul_ref(&b).sub_ref(&a.mul_ref(&c).mul_ref(&SignedInt::from_i64(4)));
        if disc.is_negative() { return Ok(()); }
        let dn = disc.to_nat().unwrap_or(Nat::ZERO);
        let rd = nat_isqrt(&dn);
        if rd.mul_ref(&rd) != dn { return Ok(()); }
        let (sr, two_a) = (SignedInt::from_nat(&rd), a.mul_ref(&s2));
        let two_a_mag = abs_nat(&two_a);
        let mut best: Option<Nat> = None;
        for num in [b.neg_ref().sub_ref(&sr), b.neg_ref().add_ref(&sr)] {
            if num.is_zero() { return Err(Some(0)); }
            if num.is_negative() == two_a.is_negative() {
                let (q, r) = abs_nat(&num).div_rem(&two_a_mag);
                if r.is_zero() && best.as_ref().is_none_or(|p| q < *p) { best = Some(q); }
            }
        }
        return match best { Some(r) => Err(r.to_u64().map(|v| v as usize)), None => Ok(()) };
    }
    // General degree >= 3: jump past each sign change using exact `poly_roots::same_sign_horizon`.
    let cap = pow2_nat(256);
    let (mut offset, mut cur) = (Nat::ZERO, diffs[..=eff].to_vec());
    for _ in 0..=(eff + 1) {
        let Some(h) = same_sign_horizon(&NewtonPoly { c: cur.clone() }, &cap) else { return Ok(()); };
        if h >= cap { return Err(None); }
        let step = h.add_u64(1);
        offset = offset.add_ref(&step);
        if SignedInt::eval_newton(&cur, &step).is_zero() {
            return Err(offset.to_u64().map(|v| v as usize));
        }
        let mut row: Vec<SignedInt> = (0..=eff).map(|r| SignedInt::eval_newton(&cur, &step.add_u64(r as u64))).collect();
        let mut nxt = vec![row[0].clone()];
        for _ in 0..eff {
            for i in 0..(row.len() - 1) { row[i] = row[i + 1].sub_ref(&row[i]); }
            row.pop();
            nxt.push(row[0].clone());
        }
        cur = nxt;
    }
    Err(None)
}

fn try_cyclotomic_quasi_poly(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let k = coeffs.len();
    let spec = factor_rational_spectrum(charpoly_of(coeffs));
    let mut periods = Vec::new();
    if spec.all_unit_roots && spec.period >= 1 && (spec.period as usize) <= MAX_QUASI_PERIOD {
        periods.push(spec.period as usize);
    }
    for p in [1usize, 2, 3, 4, 5, 6, 8, 10, 12] { if !periods.contains(&p) { periods.push(p); } }
    let mut cutoffs = vec![0usize];
    if spec.zero_mult > 0 && spec.zero_mult <= 12 { cutoffs.push(spec.zero_mult); }
    for cutoff in cutoffs {
        for &period in &periods {
            for degree in 1..=k.saturating_sub(1).clamp(1, 4) {
                let need = cutoff + (degree + 1) * period + k;
                let owned;
                let seq = if vals.len() >= need { vals } else { owned = eval_seq(coeffs, init, need); &owned };
                if seq[..cutoff].iter().any(SignedInt::is_zero)
                    || !(0..k).all(|i| strided_newton_diffs(seq, cutoff + i, period, degree + 1)[degree + 1].is_zero())
                {
                    continue;
                }
                let (mut earliest_zero, mut all_ok) = (None::<usize>, true);
                for r in 0..period {
                    match certify_newton_root_free_nat(&strided_newton_diffs(seq, cutoff + r, period, degree)) {
                        Ok(()) => {}
                        Err(Some(m0)) => {
                            all_ok = false;
                            if let Some(idx) = m0.checked_mul(period).and_then(|v| v.checked_add(cutoff + r)) {
                                earliest_zero = Some(earliest_zero.map_or(idx, |p| p.min(idx)));
                            }
                        }
                        Err(None) => all_ok = false,
                    }
                }
                if let Some(z_idx) = earliest_zero {
                    if z_idx < 10_000 {
                        if let Some(first) = eval_seq(coeffs, init, z_idx + 1).iter().position(SignedInt::is_zero) {
                            return Some(SkolemReport { order: k, verdict: SkolemVerdict::ZeroFound { index: first }, smt2_certificate: None });
                        }
                    }
                    return None;
                }
                if all_ok {
                    return Some(SkolemReport {
                        order: k,
                        verdict: SkolemVerdict::NeverZero {
                            method: SkolemProofKind::CyclotomicQuasiPoly { period, degree },
                            cutoff_n: cutoff,
                            details: format!("Quasi-poly (period={period}, deg={degree}) from n={cutoff} root-free on Z>=0"),
                        },
                        smt2_certificate: None,
                    });
                }
            }
        }
    }
    None
}

fn verify_cyclotomic_quasi_poly(coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize, period: usize, degree: usize) -> Result<(), String> {
    if period == 0 || degree == 0 || degree > MAX_ORDER {
        return Err("Invalid CyclotomicQuasiPoly parameters".into());
    }
    let k = coeffs.len();
    let seq = eval_seq(coeffs, init, cutoff_n + (degree + 1) * period + k);
    if let Some(j) = seq[..cutoff_n].iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} < cutoff_n {cutoff_n}"));
    }
    for i in 0..k {
        if !strided_newton_diffs(&seq, cutoff_n + i, period, degree + 1)[degree + 1].is_zero() {
            return Err(format!("Non-zero strided difference at offset {i}"));
        }
    }
    for r in 0..period {
        if certify_newton_root_free_nat(&strided_newton_diffs(&seq, cutoff_n + r, period, degree)).is_err() {
            return Err(format!("Residue r={r} mod {period} not certified root-free on Z>=0"));
        }
    }
    Ok(())
}

// --- Engine 3: RealDominantRoot (Exact Sturm + Cauchy Integral Formula bound) ---

fn cyclotomic_poly_raw(d: u32) -> &'static [i64] {
    match d {
        3 => &[1, 1, 1], 4 => &[1, 0, 1], 5 => &[1, 1, 1, 1, 1], 6 => &[1, -1, 1],
        7 => &[1, 1, 1, 1, 1, 1, 1], 8 => &[1, 0, 0, 0, 1], 9 => &[1, 0, 0, 1, 0, 0, 1],
        10 => &[1, -1, 1, -1, 1], 12 => &[1, 0, -1, 0, 1], 14 => &[1, -1, 1, -1, 1, -1, 1],
        15 => &[1, -1, 0, 1, -1, 1, 0, -1, 1], 16 => &[1, 0, 0, 0, 0, 0, 0, 0, 1],
        18 => &[1, 0, 0, -1, 0, 0, 1], 20 => &[1, 0, -1, 0, 1, 0, -1, 0, 1],
        24 => &[1, 0, 0, 0, -1, 0, 0, 0, 1], _ => &[],
    }
}

fn certify_subdominant_circle(p: &[SignedInt], is_sqfree: bool, all_roots: &[DyadicInterval], dom_idx: usize) -> Option<(Dyadic, Dyadic)> {
    let k = p.len() - 1;
    let dom = &all_roots[dom_idx];
    let r_min = d_min(&dom.lo.abs(), &dom.hi.abs());
    if !r_min.num.is_positive() { return None; }
    let zero_mult = p.iter().take_while(|c| c.is_zero()).count();
    if k == 1 || zero_mult == k - 1 { return Some((Dyadic::from_i64(0), Dyadic::from_i64(1))); }
    // Strategy A: All roots are real & simple.
    if is_sqfree && all_roots.len() == k {
        let mut max_m = Dyadic::from_i64(0);
        let others: Vec<Dyadic> = all_roots.iter().enumerate().filter(|&(i, _)| i != dom_idx)
            .map(|(_, iv)| { let m = d_max(&iv.lo.abs(), &iv.hi.abs()); max_m = d_max(&max_m, &m); m }).collect();
        if max_m.cmp_dyadic(&r_min) == Ordering::Less {
            let mu = dyadic_reduce(max_m.midpoint(&r_min));
            let delta = others.iter().fold(Dyadic::from_i64(1), |a, m| dyadic_reduce(a.mul(&mu.sub(m))));
            return delta.num.is_positive().then_some((mu, delta));
        }
        return None;
    }
    // Strategy B: Exact Vieta modulus bound for single complex pair (square-free, deg <= 5).
    let (p_nz, k_nz) = (&p[zero_mult..], p.len() - 1 - zero_mult);
    let nz_reals: Vec<&DyadicInterval> = all_roots.iter().enumerate()
        .filter(|&(i, iv)| i != dom_idx && !(iv.lo.num.is_zero() && iv.hi.num.is_zero())).map(|(_, iv)| iv).collect();
    if is_sqfree && k_nz <= 5 && nz_reals.len() + 3 == k_nz {
        let (mut prod_min, mut real_max, mut ok) = (r_min.clone(), Dyadic::from_i64(0), true);
        for iv in &nz_reals {
            if !iv.is_strictly_positive() && !iv.is_strictly_negative() { ok = false; break; }
            prod_min = dyadic_reduce(prod_min.mul(&d_min(&iv.lo.abs(), &iv.hi.abs())));
            real_max = d_max(&real_max, &d_max(&iv.lo.abs(), &iv.hi.abs()));
        }
        let c0 = Dyadic::from_signed(SignedInt::from_nat(&abs_nat(&p_nz[0])));
        if ok && real_max.cmp_dyadic(&r_min) == Ordering::Less && r_min.pow_u32(2).mul(&prod_min).cmp_dyadic(&c0) == Ordering::Greater {
            let (mut lo, mut hi) = (Dyadic::from_i64(0), r_min.clone());
            for _ in 0..16 {
                let mid = dyadic_reduce(lo.midpoint(&hi));
                if mid.pow_u32(2).mul(&prod_min).cmp_dyadic(&c0) == Ordering::Greater { hi = mid; } else { lo = mid; }
            }
            let max_sub = d_max(&hi, &real_max);
            if max_sub.cmp_dyadic(&r_min) == Ordering::Less {
                let mu = dyadic_reduce(max_sub.midpoint(&r_min));
                let dc = mu.sub(&hi);
                let delta = nz_reals.iter().fold(dyadic_reduce(mu.pow_u32(zero_mult as u32).mul(&dc).mul(&dc)),
                    |a, iv| dyadic_reduce(a.mul(&mu.sub(&d_max(&iv.lo.abs(), &iv.hi.abs())))));
                if delta.num.is_positive() { return Some((mu, delta)); }
            }
        }
    }
    // Strategy C: Peel integer/cyclotomic subdominant roots, then synthetic-division interval Rouché.
    let (mut rem_poly, mut radii) = (p[zero_mult..].to_vec(), vec![Dyadic::from_i64(0); zero_mult]);
    let (one_d, spec) = (Dyadic::from_i64(1), factor_rational_spectrum(rem_poly.clone()));
    if r_min.cmp_dyadic(&one_d) == Ordering::Greater {
        for &d in &spec.cyclotomic_orders {
            let raw = cyclotomic_poly_raw(d);
            if raw.len() >= 2 {
                let phi: Vec<SignedInt> = raw.iter().map(|&c| SignedInt::from_i64(c)).collect();
                while let Some(q) = poly_div_exact_monic(&rem_poly, &phi) {
                    rem_poly = q;
                    radii.extend(std::iter::repeat_n(one_d.clone(), raw.len() - 1));
                }
            }
        }
    }
    for (r, sgn) in spec.pos_int_roots.iter().map(|&(r, _)| (r, -1i64)).chain(spec.neg_int_roots.iter().map(|&(r, _)| (r, 1i64))) {
        let rd = Dyadic::from_i64(r as i64);
        if rd.cmp_dyadic(&r_min) == Ordering::Less {
            let lin = vec![SignedInt::from_i64(sgn * (r as i64)), SignedInt::ONE];
            while let Some(q) = poly_div_exact_monic(&rem_poly, &lin) { rem_poly = q; radii.push(rd.clone()); }
        }
    }
    let (max_fac, rem_deg) = (radii.iter().fold(Dyadic::from_i64(0), |a, r| d_max(&a, r)), rem_poly.len().saturating_sub(1));
    if rem_deg == 1 {
        let mu = dyadic_reduce(max_fac.midpoint(&r_min));
        let delta = radii.iter().fold(Dyadic::from_i64(1), |a, r| dyadic_reduce(a.mul(&mu.sub(r))));
        return delta.num.is_positive().then_some((mu, delta));
    }
    let mut q_iv = vec![DyadicInterval::point(Dyadic::from_i64(0)); rem_deg];
    q_iv[rem_deg - 1] = DyadicInterval::point(Dyadic::from_signed(rem_poly[rem_deg].clone()));
    for j in (0..(rem_deg - 1)).rev() {
        q_iv[j] = q_iv[j + 1].mul(dom).add(&DyadicInterval::point(Dyadic::from_signed(rem_poly[j + 1].clone())));
    }
    let q_abs: Vec<Dyadic> = q_iv.iter().map(|iv| dyadic_reduce(d_max(&iv.lo.abs(), &iv.hi.abs()))).collect();
    for nf in [4i64, 8, 12, 16, 20, 24, 28, 30, 31] {
        let mu = dyadic_reduce(r_min.mul(&Dyadic { num: SignedInt::from_i64(nf), shift: 5 }));
        if mu.cmp_dyadic(&max_fac) != Ordering::Greater || mu.cmp_dyadic(&r_min) != Ordering::Less { continue; }
        let lhs = mu.pow_u32((rem_deg - 1) as u32);
        let rhs = q_abs.iter().enumerate().take(rem_deg - 1)
            .fold(Dyadic::from_i64(0), |acc, (j, c)| acc.add(&c.mul(&mu.pow_u32(j as u32))));
        if lhs.cmp_dyadic(&rhs) == Ordering::Greater {
            let delta = radii.iter().fold(dyadic_reduce(lhs.sub(&rhs)), |a, r| dyadic_reduce(a.mul(&mu.sub(r))));
            if delta.num.is_positive() { return Some((mu, delta)); }
        }
    }
    None
}

fn compute_dominant_root_cert(coeffs: &[SignedInt], init: &[SignedInt]) -> Option<(DyadicInterval, usize)> {
    let lrs = CFiniteRecurrence { coeffs: coeffs.to_vec(), init: init.to_vec() };
    let p = lrs.charpoly();
    let dp = poly_deriv(&p);
    let g = poly_gcd(&p, &dp);
    let (is_sqfree, sqfree) = (g.len() <= 1, poly_div_primitive(&p, &g).unwrap_or_else(|| p.clone()));
    let mut roots = isolate_real_roots(&sqfree);
    if roots.is_empty() { return None; }
    for iv in &mut roots { refine_root_interval(&sqfree, iv, 14); }
    let mut cands = if roots.len() > 1 { vec![roots.len() - 1, 0] } else { vec![0] };
    cands.sort_by(|&a, &b| {
        d_min(&roots[b].lo.abs(), &roots[b].hi.abs()).cmp_dyadic(&d_min(&roots[a].lo.abs(), &roots[a].hi.abs()))
    });
    let a_poly = lrs.numerator_poly();
    for dom_idx in cands {
        for pass in 0..2 {
            if pass > 0 { for iv in &mut roots { refine_root_interval(&sqfree, iv, 14); } }
            let dom = &roots[dom_idx];
            if !dom.is_strictly_positive() && !dom.is_strictly_negative() { continue; }
            let (dp_iv, a_iv) = (poly_eval_interval(&dp, dom), poly_eval_interval(&a_poly, dom));
            if (!dp_iv.is_strictly_positive() && !dp_iv.is_strictly_negative())
                || (!a_iv.is_strictly_positive() && !a_iv.is_strictly_negative())
            {
                continue;
            }
            let Some((mu, delta)) = certify_subdominant_circle(&p, is_sqfree, &roots, dom_idx) else { continue; };
            if mu.num.is_zero() { return Some((dom.clone(), coeffs.len().saturating_sub(1))); }
            let r_min = d_min(&dom.lo.abs(), &dom.hi.abs());
            let gap = r_min.sub(&mu);
            if !gap.num.is_positive() { continue; }
            let (a_min, a_max) = (d_min(&a_iv.lo.abs(), &a_iv.hi.abs()), d_max(&a_iv.lo.abs(), &a_iv.hi.abs()));
            let (dp_min, dp_max) = (d_min(&dp_iv.lo.abs(), &dp_iv.hi.abs()), d_max(&dp_iv.lo.abs(), &dp_iv.hi.abs()));
            let a_circ = a_poly.iter().enumerate().fold(Dyadic::from_i64(0), |acc, (j, cj)| {
                if cj.is_zero() { acc } else {
                    acc.add(&Dyadic::from_signed(SignedInt::from_nat(&abs_nat(cj))).mul(&mu.pow_u32(j as u32)))
                }
            });
            // Cauchy integral formula exact dominance bound:
            //   a_min * delta * dp_min * (r_min - mu) * r_min^n > dp_max * mu * (a_circ * dp_min + a_max * delta) * mu^n
            let lhs_c = dyadic_reduce(a_min.mul(&delta).mul(&dp_min).mul(&gap));
            let rhs_c = dyadic_reduce(dp_max.mul(&mu).mul(&a_circ.mul(&dp_min).add(&a_max.mul(&delta))));
            let (rf, mc) = (dyadic_floor_shift(&r_min, 14), dyadic_ceil_shift(&mu, 14));
            let (rb, mb) = if rf.cmp_dyadic(&mc) == Ordering::Greater { (rf, mc) } else { (r_min, mu) };
            let (mut lo_n, mut hi_n) = (0usize, None);
            for cand in [1usize, 2, 4, 8, 16, 32, 64, 128, 256, 512, MAX_DOM_BOUND] {
                if lhs_c.mul(&rb.pow_u32(cand as u32)).cmp_dyadic(&rhs_c.mul(&mb.pow_u32(cand as u32))) == Ordering::Greater {
                    hi_n = Some(cand); break;
                }
                lo_n = cand;
            }
            if let Some(mut hi) = hi_n {
                while lo_n + 1 < hi {
                    let mid = (lo_n + hi) / 2;
                    if lhs_c.mul(&rb.pow_u32(mid as u32)).cmp_dyadic(&rhs_c.mul(&mb.pow_u32(mid as u32))) == Ordering::Greater {
                        hi = mid;
                    } else { lo_n = mid; }
                }
                return Some((dom.clone(), hi));
            }
        }
    }
    None
}

fn try_real_dominant_root(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let (dom, bound_n) = compute_dominant_root_cert(coeffs, init)?;
    let owned;
    let seq = if vals.len() > bound_n { vals } else { owned = eval_seq(coeffs, init, bound_n + 1); &owned };
    if let Some(idx) = seq[..=bound_n].iter().position(SignedInt::is_zero) {
        return Some(SkolemReport { order: coeffs.len(), verdict: SkolemVerdict::ZeroFound { index: idx }, smt2_certificate: None });
    }
    let (lo_s, hi_s) = (dyadic_to_string(&dom.lo), dyadic_to_string(&dom.hi));
    Some(SkolemReport {
        order: coeffs.len(),
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::RealDominantRoot { bound_n, root_interval_lo: lo_s.clone(), root_interval_hi: hi_s.clone() },
            cutoff_n: bound_n,
            details: format!("Simple real dominant root in [{lo_s}, {hi_s}] dominates for n >= {bound_n}"),
        },
        smt2_certificate: None,
    })
}

fn verify_real_dominant_root(
    coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize, bound_n: usize, lo_s: &str, hi_s: &str,
) -> Result<(), String> {
    let lo = parse_dyadic_str(lo_s).ok_or_else(|| format!("Invalid dyadic lo '{lo_s}'"))?;
    let hi = parse_dyadic_str(hi_s).ok_or_else(|| format!("Invalid dyadic hi '{hi_s}'"))?;
    if lo.cmp_dyadic(&hi) == Ordering::Greater { return Err("Root interval has lo > hi".into()); }
    let p = charpoly_of(coeffs);
    let (s_lo, s_hi) = (poly_eval_dyadic_sign(&p, &lo), poly_eval_dyadic_sign(&p, &hi));
    if s_lo != 0 && s_hi != 0 && s_lo == s_hi { return Err("Root interval does not bracket a root".into()); }
    let (cert_dom, cert_n) = compute_dominant_root_cert(coeffs, init).ok_or_else(|| "No certified real dominant root".to_string())?;
    if hi.cmp_dyadic(&cert_dom.lo) == Ordering::Less || lo.cmp_dyadic(&cert_dom.hi) == Ordering::Greater {
        return Err("Root interval does not match certified dominant root".into());
    }
    if bound_n < cert_n || cutoff_n < cert_n { return Err(format!("bound_n={bound_n} < certified {cert_n}")); }
    if let Some(j) = eval_seq(coeffs, init, bound_n + 1).iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} <= bound_n {bound_n}"));
    }
    Ok(())
}

// --- Engine 4a: ModularNonZero & Engine 4b: ComplexConjugateDominant ---

fn init_gcd_normalized(init: &[SignedInt]) -> Option<Vec<SignedInt>> {
    let g = init.iter().fold(Nat::ZERO, |a, x| if x.is_zero() { a } else { gcd_nat(a, abs_nat(x)) });
    if g.is_zero() { return None; }
    if g.is_one() { return Some(init.to_vec()); }
    Some(init.iter().map(|x| {
        let q = SignedInt::from_nat(&abs_nat(x).div_rem(&g).0);
        if x.is_negative() { q.neg_ref() } else { q }
    }).collect())
}

fn try_modular_nonzero(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let (k, norm) = (coeffs.len(), init_gcd_normalized(init)?);
    for &m in MODULUS_CANDIDATES {
        let c_mod: Vec<u64> = coeffs.iter().map(|c| rem_euclid_u64(c, m)).collect();
        let mut r_seq: Vec<u64> = norm.iter().map(|x| rem_euclid_u64(x, m)).collect();
        let mut seen: HashMap<Vec<u64>, usize> = HashMap::from([(r_seq[0..k].to_vec(), 0)]);
        let mut last_z = r_seq.iter().rposition(|&v| v == 0);
        if last_z.is_some_and(|p| p >= MAX_MOD_TRANSIENT) { continue; }
        let mut cyc = None;
        for step in 1..=MAX_MOD_STEPS {
            let acc: u128 = (0..k).map(|i| u128::from(c_mod[i]) * u128::from(r_seq[step + k - 2 - i])).sum();
            let (nr, nidx) = ((acc % u128::from(m)) as u64, step + k - 1);
            r_seq.push(nr);
            if nr == 0 {
                if nidx >= MAX_MOD_TRANSIENT { break; }
                last_z = Some(nidx);
            }
            let st = r_seq[step..step + k].to_vec();
            if let Some(&prefix) = seen.get(&st) {
                if !last_z.is_some_and(|z| z >= prefix) && prefix <= DEFAULT_HORIZON { cyc = Some((prefix, step - prefix)); }
                break;
            }
            seen.insert(st, step);
        }
        if let Some((prefix, period)) = cyc {
            let ok = if vals.len() >= prefix { !vals[..prefix].iter().any(SignedInt::is_zero) }
                     else { !eval_seq(coeffs, init, prefix).iter().any(SignedInt::is_zero) };
            if ok {
                let smt2 = (period <= 64).then(|| emit_smt2_modular_nonzero(coeffs, &r_seq[prefix..prefix + period], m, prefix, period));
                return Some(SkolemReport {
                    order: k,
                    verdict: SkolemVerdict::NeverZero {
                        method: SkolemProofKind::ModularNonZero { modulus: m, period },
                        cutoff_n: prefix,
                        details: format!("Orbit mod {m} enters non-zero cycle of period {period} at cutoff {prefix}"),
                    },
                    smt2_certificate: smt2,
                });
            }
        }
    }
    None
}

fn verify_modular_nonzero(coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize, modulus: u64, period: usize) -> Result<(), String> {
    if modulus < 2 || period == 0 { return Err("ModularNonZero requires modulus >= 2 and period >= 1".into()); }
    let k = coeffs.len();
    let norm = init_gcd_normalized(init).ok_or_else(|| "Initial vector is zero".to_string())?;
    if let Some(j) = eval_seq(coeffs, init, cutoff_n).iter().position(SignedInt::is_zero) {
        return Err(format!("Exact zero at index {j} < cutoff_n {cutoff_n}"));
    }
    let c_mod: Vec<u64> = coeffs.iter().map(|c| rem_euclid_u64(c, modulus)).collect();
    let need = cutoff_n + period + k;
    let mut r_seq: Vec<u64> = norm.iter().take(need.min(k)).map(|x| rem_euclid_u64(x, modulus)).collect();
    for t in k..need {
        let acc: u128 = (0..k).map(|i| u128::from(c_mod[i]) * u128::from(r_seq[t - 1 - i])).sum();
        r_seq.push((acc % u128::from(modulus)) as u64);
    }
    if let Some(off) = r_seq[cutoff_n..cutoff_n + period].iter().position(|&r| r == 0) {
        return Err(format!("Residue mod {modulus} hits 0 at index {}", cutoff_n + off));
    }
    if (0..k).all(|i| r_seq[cutoff_n + period + i] == r_seq[cutoff_n + i]) { Ok(()) } else { Err("Modular cycle mismatch".into()) }
}

fn compute_complex_conjugate_dominant(coeffs: &[SignedInt], init: &[SignedInt]) -> Option<(usize, usize)> {
    if !(2..=5).contains(&coeffs.len()) { return None; }
    let comp = companion_matrix(coeffs);
    for &stride in COMPLEX_STRIDES {
        let cs = mat_pow(&comp, stride);
        let sq = poly_sqfree_monic(&berkowitz_charpoly(&cs));
        if sq.last() != Some(&SignedInt::ONE) || !mat_eval_poly_is_zero(&sq, &cs) { continue; }
        let d = sq.len().saturating_sub(1);
        if d == 0 || d > MAX_ORDER { continue; }
        let m_coeffs: Vec<SignedInt> = (0..d).map(|i| sq[d - 1 - i].neg_ref()).collect();
        let base = eval_seq(coeffs, init, stride * d + stride);
        let (mut max_n, mut all_ok) = (0usize, true);
        for r in 0..stride {
            let sub: Vec<SignedInt> = (0..d).map(|m| base[m * stride + r].clone()).collect();
            if let Some((_, bn)) = compute_dominant_root_cert(&m_coeffs, &sub) { max_n = max_n.max(bn * stride + r); }
            else { all_ok = false; break; }
        }
        if all_ok && max_n <= MAX_DOM_BOUND * 4 { return Some((stride, max_n)); }
    }
    None
}

fn try_complex_conjugate_dominant(coeffs: &[SignedInt], init: &[SignedInt], vals: &[SignedInt]) -> Option<SkolemReport> {
    let (stride, bound_n) = compute_complex_conjugate_dominant(coeffs, init)?;
    let owned;
    let seq = if vals.len() > bound_n { vals } else { owned = eval_seq(coeffs, init, bound_n + 1); &owned };
    if let Some(idx) = seq[..=bound_n].iter().position(SignedInt::is_zero) {
        return Some(SkolemReport { order: coeffs.len(), verdict: SkolemVerdict::ZeroFound { index: idx }, smt2_certificate: None });
    }
    Some(SkolemReport {
        order: coeffs.len(),
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::ComplexConjugateDominant { bound_n },
            cutoff_n: bound_n,
            details: format!("Complex conjugate pair collapses at stride {stride} for n >= {bound_n}"),
        },
        smt2_certificate: None,
    })
}

fn verify_complex_conjugate_dominant(coeffs: &[SignedInt], init: &[SignedInt], cutoff_n: usize, bound_n: usize) -> Result<(), String> {
    let (_, cert_n) = compute_complex_conjugate_dominant(coeffs, init)
        .ok_or_else(|| "No certified strided complex-conjugate dominant proof".to_string())?;
    if bound_n < cert_n || cutoff_n < cert_n { return Err(format!("bound_n={bound_n} < certified {cert_n}")); }
    if let Some(j) = eval_seq(coeffs, init, bound_n + 1).iter().position(SignedInt::is_zero) {
        return Err(format!("Zero at index {j} <= bound_n {bound_n}"));
    }
    Ok(())
}

// --- Public Entrypoints ---

/// Certified zero-float Skolem solver for signed integer LRS of order `1 <= k <= 12`.
#[must_use]
pub fn decide_skolem_lrs(coeffs: &[i64], init: &[i64], horizon: Option<usize>) -> SkolemReport {
    let k = coeffs.len();
    if k == 0 || k > MAX_ORDER || init.len() != k {
        return SkolemReport {
            order: k,
            verdict: SkolemVerdict::UndecidedUpTo {
                checked_horizon: 0,
                reason: format!("Invalid LRS dimensions: order={k}, init_len={}", init.len()),
            },
            smt2_certificate: None,
        };
    }
    let c_si: Vec<SignedInt> = coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect();
    let i_si: Vec<SignedInt> = init.iter().map(|&x| SignedInt::from_i64(x)).collect();
    let h = horizon.unwrap_or(DEFAULT_HORIZON);
    let cache_len = (h + 1).min(1025);
    let mut vals = Vec::with_capacity(cache_len);
    for (idx, x) in i_si.iter().enumerate() {
        if idx > h { break; }
        if x.is_zero() { return SkolemReport { order: k, verdict: SkolemVerdict::ZeroFound { index: idx }, smt2_certificate: None }; }
        vals.push(x.clone());
    }
    if h >= k {
        let mut win = i_si.clone();
        for t in k..=h {
            let acc = (0..k).fold(SignedInt::ZERO, |a, i| a.add_ref(&c_si[i].mul_ref(&win[k - 1 - i])));
            if acc.is_zero() { return SkolemReport { order: k, verdict: SkolemVerdict::ZeroFound { index: t }, smt2_certificate: None }; }
            if t < cache_len { vals.push(acc.clone()); }
            win.rotate_left(1);
            win[k - 1] = acc;
        }
    }
    try_positive_semigroup(&c_si, &i_si, &vals)
        .or_else(|| try_cyclotomic_periodic(&c_si, &i_si, &vals))
        .or_else(|| try_cyclotomic_quasi_poly(&c_si, &i_si, &vals))
        .or_else(|| try_real_dominant_root(&c_si, &i_si, &vals))
        .or_else(|| try_modular_nonzero(&c_si, &i_si, &vals))
        .or_else(|| try_complex_conjugate_dominant(&c_si, &i_si, &vals))
        .unwrap_or_else(|| SkolemReport {
            order: k,
            verdict: SkolemVerdict::UndecidedUpTo {
                checked_horizon: h,
                reason: "No zero up to horizon and no certified NeverZero proof applied".into(),
            },
            smt2_certificate: None,
        })
}

/// Independent exact zero-float micro-verifier for [`SkolemReport`].
pub fn verify_skolem_verdict(coeffs: &[i64], init: &[i64], report: &SkolemReport) -> Result<(), String> {
    let k = coeffs.len();
    if k == 0 || k > MAX_ORDER || init.len() != k {
        return Err(format!("Invalid LRS dimensions: order={k}, init_len={}", init.len()));
    }
    if report.order != k { return Err(format!("Report order {} != coeffs length {k}", report.order)); }
    let c_si: Vec<SignedInt> = coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect();
    let i_si: Vec<SignedInt> = init.iter().map(|&x| SignedInt::from_i64(x)).collect();
    match &report.verdict {
        SkolemVerdict::ZeroFound { index } => {
            let seq = eval_seq(&c_si, &i_si, *index + 1);
            if let Some(j) = seq[..*index].iter().position(SignedInt::is_zero) {
                return Err(format!("Earlier zero at index {j} < claimed index {index}"));
            }
            if seq[*index].is_zero() { Ok(()) } else { Err(format!("Non-zero value {} at index {index}", seq[*index])) }
        }
        SkolemVerdict::NeverZero { method, cutoff_n, .. } => match method {
            SkolemProofKind::PositiveSemigroup => verify_positive_semigroup(&c_si, &i_si, *cutoff_n),
            SkolemProofKind::CyclotomicPeriodic { period } => verify_cyclotomic_periodic(&c_si, &i_si, *cutoff_n, *period),
            SkolemProofKind::CyclotomicQuasiPoly { period, degree } => {
                verify_cyclotomic_quasi_poly(&c_si, &i_si, *cutoff_n, *period, *degree)
            }
            SkolemProofKind::RealDominantRoot { bound_n, root_interval_lo, root_interval_hi } => {
                verify_real_dominant_root(&c_si, &i_si, *cutoff_n, *bound_n, root_interval_lo, root_interval_hi)
            }
            SkolemProofKind::ModularNonZero { modulus, period } => {
                verify_modular_nonzero(&c_si, &i_si, *cutoff_n, *modulus, *period)
            }
            SkolemProofKind::ComplexConjugateDominant { bound_n } => {
                verify_complex_conjugate_dominant(&c_si, &i_si, *cutoff_n, *bound_n)
            }
        },
        SkolemVerdict::UndecidedUpTo { checked_horizon, .. } => {
            if let Some(j) = eval_seq(&c_si, &i_si, *checked_horizon + 1).iter().position(SignedInt::is_zero) {
                return Err(format!("UndecidedUpTo({checked_horizon}) invalid: zero at index {j}"));
            }
            Ok(())
        }
    }
}
