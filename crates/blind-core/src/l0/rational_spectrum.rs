//! Exact zero-float Periodic Rational Spectral Decomposition & Berkowitz charpoly (L1).
//!
//! Grounded in:
//! - Berkowitz (1984): division-free `O(n^4)` characteristic polynomial over any commutative ring `Z`,
//! - Kincaid, Breck, Cyphert & Reps (POPL 2019): *Closed Forms for Numerical Loops* — exact
//!   cyclotomic torsion `p = lcm(d_i)` so `M^p` has strictly non-negative rational spectrum,
//! - Kovács (TACAS 2008): algebraic reasoning over P-solvable loops.
//!
//! Zero floating-point arithmetic; all polynomial divisions, cyclotomic factorizations, and
//! rational root extractions are exact over `Z[lambda]`.

use blind_bigint::{BitBudget, Nat, SignedInt};

use crate::d0::matrix::NatMatrix;
use crate::d0::power::try_apply_unipotent_power;
use crate::types::EvalError;

/// Maximum matrix dimension supported by SCC-factorized rational spectrum & cyclotomic powering.
pub const MAX_SPECTRUM_ROWS: usize = 24;
/// Maximum single-SCC block size permitted for dense Berkowitz charpoly inside `analyze_rational_spectrum`.
pub const MAX_SPECTRUM_SCC_SIZE: usize = 16;

/// Exact spectral summary of an integer square matrix `M in Z^{W x W}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalSpectrum {
    /// Characteristic polynomial `chi_M(lambda) = det(lambda I - M)` in ascending degree
    /// (`charpoly[k]` is the coefficient of `lambda^k`; monic: `charpoly[W] == 1`).
    pub charpoly: Vec<SignedInt>,
    /// Multiplicity of eigenvalue `0`.
    pub zero_mult: usize,
    /// Non-negative positive integer eigenvalues `(root, multiplicity)`.
    pub pos_int_roots: Vec<(u64, usize)>,
    /// Strictly negative integer eigenvalues `(abs_val, multiplicity)` (torsion order 2).
    pub neg_int_roots: Vec<(u64, usize)>,
    /// Exact cyclotomic orders `d >= 2` (`Phi_d(lambda) | chi_M(lambda)`).
    pub cyclotomic_orders: Vec<u32>,
    /// Exact periodic torsion `p = lcm` of detected cyclotomic & negative-root orders (`p >= 1`).
    pub period: u32,
    /// `true` iff every non-zero factor of `chi_M(lambda)` was completely factored into
    /// rational roots and cyclotomic / scaled-binomial factors (`M^p` has spectrum in `Z_{>=0}`).
    pub fully_rational_periodic: bool,
    /// `true` iff every non-zero eigenvalue is a `p`-th root of unity (`M^p` is unipotent on its range!).
    pub all_unit_roots: bool,
}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lcm_u32(a: u32, b: u32) -> u32 {
    if a == 0 || b == 0 {
        return 0;
    }
    (a / gcd_u32(a, b)).saturating_mul(b)
}

fn signed_abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref().to_nat().unwrap_or(Nat::ZERO)
    } else {
        x.to_nat().unwrap_or(Nat::ZERO)
    }
}

fn mat_pow_u64(mat: &NatMatrix, mut exp: u64, budget: &BitBudget) -> Result<NatMatrix, EvalError> {
    let mut acc = NatMatrix::identity(mat.rows);
    let mut base = mat.clone();
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = acc.mul_mat(&base, budget)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul_mat(&base, budget)?;
        }
    }
    Ok(acc)
}

/// Division-free Berkowitz algorithm computing `chi_M(lambda) = det(lambda I - M)` in `Z[lambda]`.
///
/// Returns coefficients in **ascending** order (`res[0] + res[1]*x + ... + res[n]*x^n`, monic).
#[must_use]
pub fn berkowitz_charpoly(mat: &[Vec<SignedInt>]) -> Vec<SignedInt> {
    let n = mat.len();
    if n == 0 {
        return vec![SignedInt::ONE];
    }
    // Maintain characteristic polynomial in descending degree `[c_n, c_{n-1}, ..., c_0]`.
    let mut p: Vec<SignedInt> = vec![SignedInt::ONE, mat[n - 1][n - 1].neg_ref()];
    for k in (0..n - 1).rev() {
        let m = n - 1 - k; // size of bottom-right submatrix A
        let a = &mat[k][k];
        // Row R = mat[k][k+1..n] (len m), Col C = mat[k+1..n][k] (len m).
        // Compute Toeplitz entries t[0..=m+1]:
        //   t[0] = 1
        //   t[1] = -a
        //   t[j] = -(R * A^{j-2} * C) for j = 2..=m+1
        let mut t = Vec::with_capacity(m + 2);
        t.push(SignedInt::ONE);
        t.push(a.neg_ref());
        let mut v: Vec<SignedInt> = (0..m).map(|i| mat[k + 1 + i][k].clone()).collect();
        for _j in 2..=(m + 1) {
            let mut dot = SignedInt::ZERO;
            for i in 0..m {
                dot = dot.add_ref(&mat[k][k + 1 + i].mul_ref(&v[i]));
            }
            t.push(dot.neg_ref());
            // Advance v <- A * v
            let mut nxt = vec![SignedInt::ZERO; m];
            for i in 0..m {
                let mut acc = SignedInt::ZERO;
                for j in 0..m {
                    let entry = &mat[k + 1 + i][k + 1 + j];
                    if !entry.is_zero() && !v[j].is_zero() {
                        acc = acc.add_ref(&entry.mul_ref(&v[j]));
                    }
                }
                nxt[i] = acc;
            }
            v = nxt;
        }
        // Multiply (m+2) x (m+1) lower-triangular Toeplitz matrix T by p (len m+1).
        let mut next_p = vec![SignedInt::ZERO; m + 2];
        for i in 0..(m + 2) {
            let mut acc = SignedInt::ZERO;
            for j in 0..=i.min(m) {
                acc = acc.add_ref(&t[i - j].mul_ref(&p[j]));
            }
            next_p[i] = acc;
        }
        p = next_p;
    }
    p.reverse();
    p
}

fn tarjan_sccs_nat(mat: &NatMatrix) -> Vec<Vec<usize>> {
    let n = mat.rows;
    struct St<'a> {
        mat: &'a NatMatrix,
        n: usize,
        idx: usize,
        ix: Vec<usize>,
        low: Vec<usize>,
        on: Vec<bool>,
        stk: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    fn dfs(v: usize, s: &mut St<'_>) {
        (s.ix[v], s.low[v], s.on[v]) = (s.idx, s.idx, true);
        s.idx += 1;
        s.stk.push(v);
        for w in 0..s.n {
            if s.mat.get(w, v).is_zero() {
                continue;
            }
            if s.ix[w] == usize::MAX {
                dfs(w, s);
                s.low[v] = s.low[v].min(s.low[w]);
            } else if s.on[w] {
                s.low[v] = s.low[v].min(s.ix[w]);
            }
        }
        if s.low[v] == s.ix[v] {
            let mut comp = Vec::new();
            while let Some(w) = s.stk.pop() {
                s.on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            s.sccs.push(comp);
        }
    }
    let mut s = St {
        mat,
        n,
        idx: 0,
        ix: vec![usize::MAX; n],
        low: vec![0; n],
        on: vec![false; n],
        stk: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if s.ix[v] == usize::MAX {
            dfs(v, &mut s);
        }
    }
    s.sccs
}

fn poly_mul(a: &[SignedInt], b: &[SignedInt]) -> Vec<SignedInt> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![SignedInt::ZERO; a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] = out[i + j].add_ref(&ca.mul_ref(cb));
            }
        }
    }
    out
}

fn berkowitz_charpoly_nat_sccs(mat: &NatMatrix, sccs: &[Vec<usize>]) -> Vec<SignedInt> {
    if mat.rows == 0 {
        return vec![SignedInt::ONE];
    }
    let mut acc = vec![SignedInt::ONE];
    for comp in sccs {
        let factor = if comp.len() == 1 {
            let v = comp[0];
            vec![SignedInt::from_nat(mat.get(v, v)).neg_ref(), SignedInt::ONE]
        } else {
            let k = comp.len();
            let sub: Vec<Vec<SignedInt>> = (0..k)
                .map(|r| {
                    (0..k)
                        .map(|c| SignedInt::from_nat(mat.get(comp[r], comp[c])))
                        .collect()
                })
                .collect();
            berkowitz_charpoly(&sub)
        };
        acc = poly_mul(&acc, &factor);
    }
    acc
}

/// SCC block-factorized division-free Berkowitz characteristic polynomial of a `NatMatrix`:
/// `chi_M(lambda) = prod_i chi_{M_{C_i}}(lambda)`.
#[must_use]
pub fn berkowitz_charpoly_nat(mat: &NatMatrix) -> Vec<SignedInt> {
    if mat.rows == 0 || mat.rows != mat.cols {
        return vec![SignedInt::ONE];
    }
    let sccs = tarjan_sccs_nat(mat);
    berkowitz_charpoly_nat_sccs(mat, &sccs)
}

/// Exact polynomial division `num / den` in `Z[x]` when `den` is monic (`den.last() == 1`).
/// Returns `Some(quotient)` iff remainder is identically zero.
#[must_use]
pub fn poly_div_exact_monic(num: &[SignedInt], den: &[SignedInt]) -> Option<Vec<SignedInt>> {
    let dn = trim_poly(num);
    let dd = trim_poly(den);
    if dd.is_empty() || !dd.last()?.eq(&SignedInt::ONE) {
        return None;
    }
    let deg_n = dn.len().saturating_sub(1);
    let deg_d = dd.len() - 1;
    if dn.is_empty() {
        return Some(Vec::new());
    }
    if deg_n < deg_d {
        return None;
    }
    let mut rem = dn;
    let qlen = deg_n - deg_d + 1;
    let mut q = vec![SignedInt::ZERO; qlen];
    for i in (0..qlen).rev() {
        let coeff = rem[i + deg_d].clone();
        if !coeff.is_zero() {
            q[i] = coeff.clone();
            for j in 0..=deg_d {
                let sub = coeff.mul_ref(&dd[j]);
                rem[i + j] = rem[i + j].sub_ref(&sub);
            }
        }
    }
    if rem.iter().all(SignedInt::is_zero) {
        Some(trim_poly(&q))
    } else {
        None
    }
}

fn trim_poly(p: &[SignedInt]) -> Vec<SignedInt> {
    let mut end = p.len();
    while end > 0 && p[end - 1].is_zero() {
        end -= 1;
    }
    p[..end].to_vec()
}

/// Precomputed exact monic cyclotomic polynomials `Phi_d(x)` in ascending degree.
fn cyclotomic_poly(d: u32) -> &'static [i64] {
    match d {
        2 => &[1, 1],
        3 => &[1, 1, 1],
        4 => &[1, 0, 1],
        5 => &[1, 1, 1, 1, 1],
        6 => &[1, -1, 1],
        7 => &[1, 1, 1, 1, 1, 1, 1],
        8 => &[1, 0, 0, 0, 1],
        9 => &[1, 0, 0, 1, 0, 0, 1],
        10 => &[1, -1, 1, -1, 1],
        12 => &[1, 0, -1, 0, 1],
        14 => &[1, -1, 1, -1, 1, -1, 1],
        15 => &[1, -1, 0, 1, -1, 1, 0, -1, 1],
        16 => &[1, 0, 0, 0, 0, 0, 0, 0, 1],
        18 => &[1, 0, 0, -1, 0, 0, 1],
        20 => &[1, 0, -1, 0, 1, 0, -1, 0, 1],
        24 => &[1, 0, 0, 0, -1, 0, 0, 0, 1],
        _ => &[],
    }
}

const CYCLOTOMIC_ORDERS: &[u32] = &[2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24];

/// Evaluate a monic integer polynomial at small integer `r` and return `true` iff `p(r) == 0`.
fn eval_is_zero(p: &[SignedInt], r: i64) -> bool {
    let mut acc = SignedInt::ZERO;
    let sr = SignedInt::from_i64(r);
    for c in p.iter().rev() {
        acc = acc.mul_ref(&sr).add_ref(c);
    }
    acc.is_zero()
}

/// Extract exact periodic rational spectrum of a `NatMatrix` (`W <= 24`, per-SCC `<= 16`).
#[must_use]
pub fn analyze_rational_spectrum(mat: &NatMatrix) -> Option<RationalSpectrum> {
    if mat.rows == 0 || mat.rows != mat.cols || mat.rows > MAX_SPECTRUM_ROWS {
        return None;
    }
    let sccs = tarjan_sccs_nat(mat);
    if sccs.iter().any(|c| c.len() > MAX_SPECTRUM_SCC_SIZE) {
        return None;
    }
    let charpoly = berkowitz_charpoly_nat_sccs(mat, &sccs);
    Some(factor_rational_spectrum(charpoly))
}

/// Factor a monic characteristic polynomial `chi(lambda) in Z[lambda]` into zero roots,
/// positive/negative integer roots, cyclotomic factors `Phi_d(lambda)`, and scaled binomials
/// `lambda^d - c` (`c > 0`), returning the exact periodic torsion `p`.
#[must_use]
pub fn factor_rational_spectrum(charpoly: Vec<SignedInt>) -> RationalSpectrum {
    let mut rem = trim_poly(&charpoly);
    // 1. Extract factor lambda^zero_mult.
    let mut zero_mult = 0usize;
    while zero_mult < rem.len() && rem[zero_mult].is_zero() {
        zero_mult += 1;
    }
    rem = rem[zero_mult..].to_vec();

    let mut period: u32 = 1;
    let mut pos_int_roots: Vec<(u64, usize)> = Vec::new();
    let mut neg_int_roots: Vec<(u64, usize)> = Vec::new();
    let mut cyclotomic_orders: Vec<u32> = Vec::new();

    // 2. Extract exact cyclotomic factors Phi_d(lambda) for d in CYCLOTOMIC_ORDERS.
    for &d in CYCLOTOMIC_ORDERS {
        let coeffs = cyclotomic_poly(d);
        if rem.len() < coeffs.len() {
            continue;
        }
        let phi: Vec<SignedInt> = coeffs.iter().map(|&c| SignedInt::from_i64(c)).collect();
        let mut count = 0usize;
        while let Some(q) = poly_div_exact_monic(&rem, &phi) {
            rem = q;
            count += 1;
        }
        if count > 0 {
            if d == 2 {
                neg_int_roots.push((1, count));
            } else {
                cyclotomic_orders.push(d);
            }
            period = lcm_u32(period, d);
        }
    }

    // 3. Extract integer roots via Gauss's Rational Root Theorem (divisors of |rem[0]|).
    //    First extract root +1 eagerly (most common in TIPL).
    let mut one_cnt = 0usize;
    let lin_one = vec![SignedInt::from_i64(-1), SignedInt::ONE];
    while rem.len() >= 2 {
        if let Some(q) = poly_div_exact_monic(&rem, &lin_one) {
            rem = q;
            one_cnt += 1;
        } else {
            break;
        }
    }
    if one_cnt > 0 {
        pos_int_roots.push((1, one_cnt));
    }

    if rem.len() >= 2 {
        if let Some(c0_abs) = signed_abs_nat(&rem[0]).to_u64() {
            if c0_abs > 1 && c0_abs <= 1_000_000 {
                let mut divs: Vec<u64> = Vec::new();
                let mut d = 2u64;
                while d * d <= c0_abs {
                    if c0_abs.is_multiple_of(d) {
                        divs.push(d);
                        if d != c0_abs / d {
                            divs.push(c0_abs / d);
                        }
                    }
                    d += 1;
                }
                divs.push(c0_abs);
                divs.sort_unstable();
                for cand in divs {
                    // Positive root +cand
                    let mut pcnt = 0usize;
                    if eval_is_zero(&rem, cand as i64) {
                        let lin = vec![SignedInt::from_i64(-(cand as i64)), SignedInt::ONE];
                        while let Some(q) = poly_div_exact_monic(&rem, &lin) {
                            rem = q;
                            pcnt += 1;
                        }
                    }
                    if pcnt > 0 {
                        pos_int_roots.push((cand, pcnt));
                    }
                    // Negative root -cand (torsion order 2)
                    let mut ncnt = 0usize;
                    if eval_is_zero(&rem, -(cand as i64)) {
                        let lin = vec![SignedInt::from_i64(cand as i64), SignedInt::ONE];
                        while let Some(q) = poly_div_exact_monic(&rem, &lin) {
                            rem = q;
                            ncnt += 1;
                        }
                    }
                    if ncnt > 0 {
                        neg_int_roots.push((cand, ncnt));
                        period = lcm_u32(period, 2);
                    }
                }
            }
        }
    }

    // 4. Detect pure scaled binomial factor `lambda^d - c` (`c > 0`): M^d has rational eigenvalue `c`!
    let mut scaled_binomial_ok = false;
    if rem.len() >= 3 {
        let deg = rem.len() - 1;
        if rem[0].is_negative() && rem[1..deg].iter().all(SignedInt::is_zero) {
            period = lcm_u32(period, deg as u32);
            scaled_binomial_ok = true;
        }
    }

    let fully_rational_periodic = rem.len() <= 1 || scaled_binomial_ok;
    let all_unit_roots = fully_rational_periodic
        && !scaled_binomial_ok
        && pos_int_roots.iter().all(|&(r, _)| r == 1)
        && neg_int_roots.iter().all(|&(r, _)| r == 1);

    RationalSpectrum {
        charpoly,
        zero_mult,
        pos_int_roots,
        neg_int_roots,
        cyclotomic_orders,
        period,
        fully_rational_periodic,
        all_unit_roots,
    }
}

/// Evaluate `M^steps * x` by lifting a periodic-torsion matrix `M` (`period = p >= 2`,
/// `all_unit_roots == true`) to `M^p`, which becomes unipotent (`I + N`) on its non-zero range
/// and resolves in `O(W^3)` via `try_apply_unipotent_power` for arbitrary `steps = 2^512`!
pub fn try_eval_cyclotomic_power(
    mat: &NatMatrix,
    x: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Result<Option<Vec<Nat>>, EvalError> {
    if mat.rows == 0 || mat.rows > MAX_SPECTRUM_ROWS || steps.to_u64().is_some_and(|t| t < 8) {
        return Ok(None);
    }
    let Some(spec) = analyze_rational_spectrum(mat) else {
        return Ok(None);
    };
    if spec.period < 2 || spec.period > 60 || !spec.all_unit_roots {
        return Ok(None);
    }
    let p = u64::from(spec.period);
    // Peel transient `zero_mult` steps so `M^p` acts cleanly on the range.
    let peel = spec.zero_mult as u64;
    if steps.to_u64().is_some_and(|t| t <= peel + p) {
        return Ok(None);
    }
    let mut cur = x.to_vec();
    for _ in 0..peel {
        cur = mat.mul_vec(&cur, budget)?;
    }
    let rem_after_peel = steps.sub_u64_checked(peel).unwrap();
    let (q, r) = rem_after_peel.div_rem_u64(p);
    for _ in 0..r {
        cur = mat.mul_vec(&cur, budget)?;
    }
    if q.is_zero() {
        return Ok(Some(cur));
    }
    // Compute M^p exactly (p <= 60 via binary squaring in <= 6 matrix multiplies).
    let mp = mat_pow_u64(mat, p, budget)?;
    if let Some(res) = try_apply_unipotent_power(&mp, &cur, &q, budget)? {
        return Ok(Some(res));
    }
    Ok(None)
}
