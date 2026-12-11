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
    CyclotomicPeriodic {
        period: usize,
    },
    CyclotomicQuasiPoly {
        period: usize,
        degree: usize,
    },
    RealDominantRoot {
        bound_n: usize,
        root_interval_lo: String,
        root_interval_hi: String,
    },
    ModularNonZero {
        modulus: u64,
        period: usize,
    },
    ComplexConjugateDominant {
        bound_n: usize,
    },
}

/// Decision outcome of the exact zero-float Skolem solver.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SkolemVerdict {
    ZeroFound {
        index: usize,
    },
    NeverZero {
        method: SkolemProofKind,
        cutoff_n: usize,
        details: String,
    },
    UndecidedUpTo {
        checked_horizon: usize,
        reason: String,
    },
}

/// Complete certified Skolem report including optional pure-LIA SMT-LIB2 certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SkolemReport {
    pub order: usize,
    pub verdict: SkolemVerdict,
    pub smt2_certificate: Option<String>,
}

// --- Exact Dyadic, Polynomial, and Matrix Helpers ---

fn pow2_nat(e: u32) -> Nat {
    Nat::from_u64(2)
        .pow_u64_budget(u64::from(e), &BitBudget::unbounded())
        .unwrap()
}
fn dyadic_reduce(mut d: Dyadic) -> Dyadic {
    if d.num.is_zero() {
        return Dyadic::from_i64(0);
    }
    while d.shift > 0 {
        let Some(h) = d.num.div_exact(2) else { break };
        (d.num, d.shift) = (h, d.shift - 1);
    }
    d
}
fn dyadic_to_string(d: &Dyadic) -> String {
    let r = dyadic_reduce(d.clone());
    if r.shift == 0 {
        r.num.to_string()
    } else {
        format!("{}/{}", r.num, pow2_nat(r.shift).to_decimal_string())
    }
}
fn parse_dyadic_str(s: &str) -> Option<Dyadic> {
    let Some((ns, ds)) = s.trim().split_once('/') else {
        return Some(Dyadic::from_signed(parse_signed_dec(s.trim())?));
    };
    let (num, mut cur, mut shift) = (
        parse_signed_dec(ns.trim())?,
        parse_signed_dec(ds.trim())?.to_nat()?,
        0u32,
    );
    if cur.is_zero() {
        return None;
    }
    while !cur.is_one() {
        let (q, r) = cur.div_rem_u64(2);
        if r != 0 || shift >= 256 {
            return None;
        }
        (cur, shift) = (q, shift + 1);
    }
    Some(dyadic_reduce(Dyadic { num, shift }))
}
fn dyadic_floor_shift(d: &Dyadic, max_shift: u32) -> Dyadic {
    let r = dyadic_reduce(d.clone());
    if r.shift <= max_shift {
        return r;
    }
    Dyadic {
        num: r
            .num
            .div_floor(&SignedInt::from_nat(&pow2_nat(r.shift - max_shift))),
        shift: max_shift,
    }
}
fn dyadic_ceil_shift(d: &Dyadic, max_shift: u32) -> Dyadic {
    let r = dyadic_reduce(d.clone());
    if r.shift <= max_shift {
        return r;
    }
    let (q, rem) = abs_nat(&r.num).div_rem(&pow2_nat(r.shift - max_shift));
    let num = if r.num.is_negative() {
        SignedInt::from_nat(&q).neg_ref()
    } else {
        SignedInt::from_nat(&(if rem.is_zero() { q } else { q.add_u64(1) }))
    };
    dyadic_reduce(Dyadic {
        num,
        shift: max_shift,
    })
}

fn d_max(a: &Dyadic, b: &Dyadic) -> Dyadic {
    if a.cmp_dyadic(b) == Ordering::Greater {
        a.clone()
    } else {
        b.clone()
    }
}
fn d_min(a: &Dyadic, b: &Dyadic) -> Dyadic {
    if a.cmp_dyadic(b) == Ordering::Less {
        a.clone()
    } else {
        b.clone()
    }
}
fn trim_poly(p: &[SignedInt]) -> Vec<SignedInt> {
    p[..p.iter().rposition(|c| !c.is_zero()).map_or(0, |i| i + 1)].to_vec()
}
fn poly_deriv(p: &[SignedInt]) -> Vec<SignedInt> {
    (1..p.len())
        .map(|i| p[i].mul_ref(&SignedInt::from_i64(i as i64)))
        .collect()
}
fn eval_seq(coeffs: &[SignedInt], init: &[SignedInt], count: usize) -> Vec<SignedInt> {
    CFiniteRecurrence {
        coeffs: coeffs.to_vec(),
        init: init.to_vec(),
    }
    .eval_prefix(count)
}
fn charpoly_of(coeffs: &[SignedInt]) -> Vec<SignedInt> {
    CFiniteRecurrence {
        coeffs: coeffs.to_vec(),
        init: Vec::new(),
    }
    .charpoly()
}
fn mat_ident(k: usize) -> Vec<Vec<SignedInt>> {
    (0..k)
        .map(|i| {
            (0..k)
                .map(|j| {
                    if i == j {
                        SignedInt::ONE
                    } else {
                        SignedInt::ZERO
                    }
                })
                .collect()
        })
        .collect()
}
fn rem_euclid_u64(x: &SignedInt, m: u64) -> u64 {
    let (_, r) = abs_nat(x).div_rem_u64(m);
    if x.is_negative() && r != 0 {
        m - r
    } else {
        r
    }
}
fn smt_int(x: &SignedInt) -> String {
    if x.is_negative() {
        format!("(- {})", abs_nat(x).to_decimal_string())
    } else {
        x.to_string()
    }
}

fn poly_primitive(p: &[SignedInt]) -> Vec<SignedInt> {
    let p = trim_poly(p);
    let g = p.iter().fold(Nat::ZERO, |a, c| {
        if c.is_zero() {
            a
        } else {
            gcd_nat(a, abs_nat(c))
        }
    });
    if g.is_zero() || g.is_one() {
        return p;
    }
    p.iter()
        .map(|c| {
            let q = SignedInt::from_nat(&abs_nat(c).div_rem(&g).0);
            if c.is_negative() {
                q.neg_ref()
            } else {
                q
            }
        })
        .collect()
}

fn poly_pseudo_rem(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> {
    let (mut r, b) = (trim_poly(a), trim_poly(b));
    if b.is_empty() || r.len() < b.len() {
        return r;
    }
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
    if x.last().is_some_and(SignedInt::is_negative) {
        x.iter().map(SignedInt::neg_ref).collect()
    } else {
        x
    }
}

fn poly_div_primitive(a: &[SignedInt], b: &[SignedInt]) -> Option<Vec<SignedInt>> {
    let (mut rem, b) = (trim_poly(a), trim_poly(b));
    if b.is_empty() || rem.len() < b.len() {
        return None;
    }
    let (db, lb) = (b.len() - 1, b[b.len() - 1].clone());
    let (lb_mag, qlen) = (abs_nat(&lb), rem.len() - db);
    let mut q = vec![SignedInt::ZERO; qlen];
    for i in (0..qlen).rev() {
        let c = rem[i + db].clone();
        if !c.is_zero() {
            let (qm, r) = abs_nat(&c).div_rem(&lb_mag);
            if !r.is_zero() {
                return None;
            }
            let qi = SignedInt::from_nat(&qm);
            let qi = if c.is_negative() != lb.is_negative() {
                qi.neg_ref()
            } else {
                qi
            };
            q[i] = qi.clone();
            for (j, bj) in b.iter().enumerate() {
                rem[i + j] = rem[i + j].sub_ref(&qi.mul_ref(bj));
            }
        }
    }
    rem.iter()
        .all(SignedInt::is_zero)
        .then(|| poly_primitive(&q))
}

fn poly_sqfree_monic(p: &[SignedInt]) -> Vec<SignedInt> {
    let mut sq =
        poly_div_primitive(p, &poly_gcd(p, &poly_deriv(p))).unwrap_or_else(|| trim_poly(p));
    if sq.last().is_some_and(SignedInt::is_negative) {
        sq = sq.into_iter().map(|c| c.neg_ref()).collect();
    }
    sq
}

fn poly_eval_interval(p: &[SignedInt], iv: &DyadicInterval) -> DyadicInterval {
    let p = trim_poly(p);
    let Some((last, rest)) = p.split_last() else {
        return DyadicInterval::point(Dyadic::from_i64(0));
    };
    rest.iter().rev().fold(
        DyadicInterval::point(Dyadic::from_signed(last.clone())),
        |acc, c| {
            acc.mul(iv)
                .add(&DyadicInterval::point(Dyadic::from_signed(c.clone())))
        },
    )
}

fn refine_root_interval(q: &[SignedInt], iv: &mut DyadicInterval, steps: usize) {
    let mut s_hi = poly_eval_dyadic_sign(q, &iv.hi);
    if s_hi == 0 {
        iv.lo = iv.hi.clone();
        return;
    }
    if poly_eval_dyadic_sign(q, &iv.lo) == 0 {
        iv.hi = iv.lo.clone();
        return;
    }
    for _ in 0..steps {
        if iv.lo.cmp_dyadic(&iv.hi) == Ordering::Equal {
            break;
        }
        let mid = dyadic_reduce(iv.lo.midpoint(&iv.hi));
        let sm = poly_eval_dyadic_sign(q, &mid);
        if sm == 0 {
            (iv.lo, iv.hi) = (mid.clone(), mid);
            return;
        }
        if sm == s_hi {
            (iv.hi, s_hi) = (mid, sm);
        } else {
            iv.lo = mid;
        }
    }
}

fn companion_matrix(coeffs: &[SignedInt]) -> Vec<Vec<SignedInt>> {
    let k = coeffs.len();
    let mut m = vec![vec![SignedInt::ZERO; k]; k];
    for (i, row) in m.iter_mut().enumerate().take(k.saturating_sub(1)) {
        row[i + 1] = SignedInt::ONE;
    }
    for j in 0..k {
        m[k - 1][j] = coeffs[k - 1 - j].clone();
    }
    m
}

fn mat_mul(a: &[Vec<SignedInt>], b: &[Vec<SignedInt>]) -> Vec<Vec<SignedInt>> {
    let k = a.len();
    let mut out = vec![vec![SignedInt::ZERO; k]; k];
    for i in 0..k {
        for t in 0..k {
            if !a[i][t].is_zero() {
                for j in 0..k {
                    if !b[t][j].is_zero() {
                        out[i][j] = out[i][j].add_ref(&a[i][t].mul_ref(&b[t][j]));
                    }
                }
            }
        }
    }
    out
}

fn mat_pow(base: &[Vec<SignedInt>], mut exp: usize) -> Vec<Vec<SignedInt>> {
    let (mut acc, mut cur) = (mat_ident(base.len()), base.to_vec());
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = mat_mul(&acc, &cur);
        }
        exp >>= 1;
        if exp > 0 {
            cur = mat_mul(&cur, &cur);
        }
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
                    if !pwr[i][j].is_zero() {
                        acc[i][j] = acc[i][j].add_ref(&c.mul_ref(&pwr[i][j]));
                    }
                }
            }
        }
        if deg + 1 < poly.len() {
            pwr = mat_mul(&pwr, m);
        }
    }
    acc.iter().all(|row| row.iter().all(SignedInt::is_zero))
}

// --- Pure-LIA SMT-LIB2 Certificate Emitters ---

fn emit_smt2_positive_semigroup(coeffs: &[SignedInt], cutoff_n: usize, pos: bool) -> String {
    let (k, cmp) = (coeffs.len(), if pos { ">" } else { "<" });
    let mut s = format!("; QF_LIA PositiveSemigroup (cutoff={cutoff_n})\n(set-logic QF_LIA)\n");
    for i in 0..k {
        let _ = writeln!(s, "(declare-const x_{i} Int)\n(assert ({cmp} x_{i} 0))");
    }
    let mut rhs = String::from("(+");
    for (i, ci) in coeffs.iter().enumerate() {
        let _ = write!(rhs, " (* {} x_{})", smt_int(ci), k - 1 - i);
    }
    let _ = writeln!(s, "(assert (not ({cmp} {rhs}) 0)))\n(check-sat)");
    s
}

fn emit_smt2_cyclotomic_periodic(
    k: usize,
    vals: &[SignedInt],
    cutoff: usize,
    period: usize,
    anti: bool,
) -> String {
    let mut s = String::from("; QF_LIA CyclotomicPeriodic\n(set-logic QF_LIA)\n");
    for (i, v) in vals.iter().enumerate().take(cutoff + period + k) {
        let _ = writeln!(
            s,
            "(declare-const u_{i} Int)\n(assert (= u_{i} {}))",
            smt_int(v)
        );
    }
    let mut chk = String::from("(and");
    for i in 0..(cutoff + period) {
        let _ = write!(chk, " (not (= u_{i} 0))");
    }
    for i in 0..k {
        let (a, b) = (cutoff + i, cutoff + period + i);
        let _ = if anti {
            write!(chk, " (= u_{b} (- u_{a}))")
        } else {
            write!(chk, " (= u_{b} u_{a})")
        };
    }
    let _ = writeln!(s, "(assert (not {chk})))\n(check-sat)");
    s
}

fn emit_smt2_modular_nonzero(
    coeffs: &[SignedInt],
    cyc: &[u64],
    m: u64,
    cutoff: usize,
    period: usize,
) -> String {
    let k = coeffs.len();
    let mut s = format!(
        "; QF_LIA ModularNonZero (mod={m}, cutoff={cutoff}, period={period})\n(set-logic QF_LIA)\n"
    );
    for (i, &r) in cyc.iter().enumerate() {
        let _ = writeln!(s, "(declare-const r_{i} Int)\n(assert (= r_{i} {r}))");
    }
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

mod cyclotomic;
use cyclotomic::{
    try_cyclotomic_periodic, try_cyclotomic_quasi_poly, try_positive_semigroup,
    verify_cyclotomic_periodic, verify_cyclotomic_quasi_poly, verify_positive_semigroup,
};

mod dominant;
use dominant::{compute_dominant_root_cert, try_real_dominant_root, verify_real_dominant_root};

fn init_gcd_normalized(init: &[SignedInt]) -> Option<Vec<SignedInt>> {
    let g = init.iter().fold(Nat::ZERO, |a, x| {
        if x.is_zero() {
            a
        } else {
            gcd_nat(a, abs_nat(x))
        }
    });
    if g.is_zero() {
        return None;
    }
    if g.is_one() {
        return Some(init.to_vec());
    }
    Some(
        init.iter()
            .map(|x| {
                let q = SignedInt::from_nat(&abs_nat(x).div_rem(&g).0);
                if x.is_negative() {
                    q.neg_ref()
                } else {
                    q
                }
            })
            .collect(),
    )
}

fn try_modular_nonzero(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let (k, norm) = (coeffs.len(), init_gcd_normalized(init)?);
    for &m in MODULUS_CANDIDATES {
        let c_mod: Vec<u64> = coeffs.iter().map(|c| rem_euclid_u64(c, m)).collect();
        let mut r_seq: Vec<u64> = norm.iter().map(|x| rem_euclid_u64(x, m)).collect();
        let mut seen: HashMap<Vec<u64>, usize> = HashMap::from([(r_seq[0..k].to_vec(), 0)]);
        let mut last_z = r_seq.iter().rposition(|&v| v == 0);
        if last_z.is_some_and(|p| p >= MAX_MOD_TRANSIENT) {
            continue;
        }
        let mut cyc = None;
        for step in 1..=MAX_MOD_STEPS {
            let acc: u128 = (0..k)
                .map(|i| u128::from(c_mod[i]) * u128::from(r_seq[step + k - 2 - i]))
                .sum();
            let (nr, nidx) = ((acc % u128::from(m)) as u64, step + k - 1);
            r_seq.push(nr);
            if nr == 0 {
                if nidx >= MAX_MOD_TRANSIENT {
                    break;
                }
                last_z = Some(nidx);
            }
            let st = r_seq[step..step + k].to_vec();
            if let Some(&prefix) = seen.get(&st) {
                if !last_z.is_some_and(|z| z >= prefix) && prefix <= DEFAULT_HORIZON {
                    cyc = Some((prefix, step - prefix));
                }
                break;
            }
            seen.insert(st, step);
        }
        if let Some((prefix, period)) = cyc {
            let ok = if vals.len() >= prefix {
                !vals[..prefix].iter().any(SignedInt::is_zero)
            } else {
                !eval_seq(coeffs, init, prefix)
                    .iter()
                    .any(SignedInt::is_zero)
            };
            if ok {
                let smt2 = (period <= 64).then(|| {
                    emit_smt2_modular_nonzero(
                        coeffs,
                        &r_seq[prefix..prefix + period],
                        m,
                        prefix,
                        period,
                    )
                });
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

fn verify_modular_nonzero(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
    modulus: u64,
    period: usize,
) -> Result<(), String> {
    if modulus < 2 || period == 0 {
        return Err("ModularNonZero requires modulus >= 2 and period >= 1".into());
    }
    let k = coeffs.len();
    let norm = init_gcd_normalized(init).ok_or_else(|| "Initial vector is zero".to_string())?;
    if let Some(j) = eval_seq(coeffs, init, cutoff_n)
        .iter()
        .position(SignedInt::is_zero)
    {
        return Err(format!("Exact zero at index {j} < cutoff_n {cutoff_n}"));
    }
    let c_mod: Vec<u64> = coeffs.iter().map(|c| rem_euclid_u64(c, modulus)).collect();
    let need = cutoff_n + period + k;
    let mut r_seq: Vec<u64> = norm
        .iter()
        .take(need.min(k))
        .map(|x| rem_euclid_u64(x, modulus))
        .collect();
    for t in k..need {
        let acc: u128 = (0..k)
            .map(|i| u128::from(c_mod[i]) * u128::from(r_seq[t - 1 - i]))
            .sum();
        r_seq.push((acc % u128::from(modulus)) as u64);
    }
    if let Some(off) = r_seq[cutoff_n..cutoff_n + period]
        .iter()
        .position(|&r| r == 0)
    {
        return Err(format!(
            "Residue mod {modulus} hits 0 at index {}",
            cutoff_n + off
        ));
    }
    if (0..k).all(|i| r_seq[cutoff_n + period + i] == r_seq[cutoff_n + i]) {
        Ok(())
    } else {
        Err("Modular cycle mismatch".into())
    }
}

fn compute_complex_conjugate_dominant(
    coeffs: &[SignedInt],
    init: &[SignedInt],
) -> Option<(usize, usize)> {
    if !(2..=5).contains(&coeffs.len()) {
        return None;
    }
    let comp = companion_matrix(coeffs);
    for &stride in COMPLEX_STRIDES {
        let cs = mat_pow(&comp, stride);
        let sq = poly_sqfree_monic(&berkowitz_charpoly(&cs));
        if sq.last() != Some(&SignedInt::ONE) || !mat_eval_poly_is_zero(&sq, &cs) {
            continue;
        }
        let d = sq.len().saturating_sub(1);
        if d == 0 || d > MAX_ORDER {
            continue;
        }
        let m_coeffs: Vec<SignedInt> = (0..d).map(|i| sq[d - 1 - i].neg_ref()).collect();
        let base = eval_seq(coeffs, init, stride * d + stride);
        let (mut max_n, mut all_ok) = (0usize, true);
        for r in 0..stride {
            let sub: Vec<SignedInt> = (0..d).map(|m| base[m * stride + r].clone()).collect();
            if let Some((_, bn)) = compute_dominant_root_cert(&m_coeffs, &sub) {
                max_n = max_n.max(bn * stride + r);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok && max_n <= MAX_DOM_BOUND * 4 {
            return Some((stride, max_n));
        }
    }
    None
}

fn try_complex_conjugate_dominant(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    vals: &[SignedInt],
) -> Option<SkolemReport> {
    let (stride, bound_n) = compute_complex_conjugate_dominant(coeffs, init)?;
    let owned;
    let seq = if vals.len() > bound_n {
        vals
    } else {
        owned = eval_seq(coeffs, init, bound_n + 1);
        &owned
    };
    if let Some(idx) = seq[..=bound_n].iter().position(SignedInt::is_zero) {
        return Some(SkolemReport {
            order: coeffs.len(),
            verdict: SkolemVerdict::ZeroFound { index: idx },
            smt2_certificate: None,
        });
    }
    Some(SkolemReport {
        order: coeffs.len(),
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::ComplexConjugateDominant { bound_n },
            cutoff_n: bound_n,
            details: format!(
                "Complex conjugate pair collapses at stride {stride} for n >= {bound_n}"
            ),
        },
        smt2_certificate: None,
    })
}

fn verify_complex_conjugate_dominant(
    coeffs: &[SignedInt],
    init: &[SignedInt],
    cutoff_n: usize,
    bound_n: usize,
) -> Result<(), String> {
    let (_, cert_n) = compute_complex_conjugate_dominant(coeffs, init)
        .ok_or_else(|| "No certified strided complex-conjugate dominant proof".to_string())?;
    if bound_n < cert_n || cutoff_n < cert_n {
        return Err(format!("bound_n={bound_n} < certified {cert_n}"));
    }
    if let Some(j) = eval_seq(coeffs, init, bound_n + 1)
        .iter()
        .position(SignedInt::is_zero)
    {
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
        if idx > h {
            break;
        }
        if x.is_zero() {
            return SkolemReport {
                order: k,
                verdict: SkolemVerdict::ZeroFound { index: idx },
                smt2_certificate: None,
            };
        }
        vals.push(x.clone());
    }
    if h >= k {
        let mut win = i_si.clone();
        for t in k..=h {
            let acc = (0..k).fold(SignedInt::ZERO, |a, i| {
                a.add_ref(&c_si[i].mul_ref(&win[k - 1 - i]))
            });
            if acc.is_zero() {
                return SkolemReport {
                    order: k,
                    verdict: SkolemVerdict::ZeroFound { index: t },
                    smt2_certificate: None,
                };
            }
            if t < cache_len {
                vals.push(acc.clone());
            }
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
pub fn verify_skolem_verdict(
    coeffs: &[i64],
    init: &[i64],
    report: &SkolemReport,
) -> Result<(), String> {
    let k = coeffs.len();
    if k == 0 || k > MAX_ORDER || init.len() != k {
        return Err(format!(
            "Invalid LRS dimensions: order={k}, init_len={}",
            init.len()
        ));
    }
    if report.order != k {
        return Err(format!(
            "Report order {} != coeffs length {k}",
            report.order
        ));
    }
    let c_si: Vec<SignedInt> = coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect();
    let i_si: Vec<SignedInt> = init.iter().map(|&x| SignedInt::from_i64(x)).collect();
    match &report.verdict {
        SkolemVerdict::ZeroFound { index } => {
            let seq = eval_seq(&c_si, &i_si, *index + 1);
            if let Some(j) = seq[..*index].iter().position(SignedInt::is_zero) {
                return Err(format!("Earlier zero at index {j} < claimed index {index}"));
            }
            if seq[*index].is_zero() {
                Ok(())
            } else {
                Err(format!("Non-zero value {} at index {index}", seq[*index]))
            }
        }
        SkolemVerdict::NeverZero {
            method, cutoff_n, ..
        } => match method {
            SkolemProofKind::PositiveSemigroup => {
                verify_positive_semigroup(&c_si, &i_si, *cutoff_n)
            }
            SkolemProofKind::CyclotomicPeriodic { period } => {
                verify_cyclotomic_periodic(&c_si, &i_si, *cutoff_n, *period)
            }
            SkolemProofKind::CyclotomicQuasiPoly { period, degree } => {
                verify_cyclotomic_quasi_poly(&c_si, &i_si, *cutoff_n, *period, *degree)
            }
            SkolemProofKind::RealDominantRoot {
                bound_n,
                root_interval_lo,
                root_interval_hi,
            } => verify_real_dominant_root(
                &c_si,
                &i_si,
                *cutoff_n,
                *bound_n,
                root_interval_lo,
                root_interval_hi,
            ),
            SkolemProofKind::ModularNonZero { modulus, period } => {
                verify_modular_nonzero(&c_si, &i_si, *cutoff_n, *modulus, *period)
            }
            SkolemProofKind::ComplexConjugateDominant { bound_n } => {
                verify_complex_conjugate_dominant(&c_si, &i_si, *cutoff_n, *bound_n)
            }
        },
        SkolemVerdict::UndecidedUpTo {
            checked_horizon, ..
        } => {
            if let Some(j) = eval_seq(&c_si, &i_si, *checked_horizon + 1)
                .iter()
                .position(SignedInt::is_zero)
            {
                return Err(format!(
                    "UndecidedUpTo({checked_horizon}) invalid: zero at index {j}"
                ));
            }
            Ok(())
        }
    }
}
