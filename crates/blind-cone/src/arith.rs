//! Exact zero-float integer and rational arithmetic helpers (`i128` fast lane + `BigInt` fallback).

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};

/// Fast Stein binary GCD for `u128`.
#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

/// Divide a non-negative `i128` vector in place by its GCD.
#[inline]
pub fn normalize_nonneg_i128(v: &mut [i128]) {
    let mut g: u128 = 0;
    for &x in v.iter() {
        if x != 0 {
            g = gcd_u128(g, x.unsigned_abs());
            if g == 1 {
                return;
            }
        }
    }
    if g > 1 {
        let gi = g as i128;
        for x in v.iter_mut() {
            *x /= gi;
        }
    }
}

/// Exact zero-allocation check whether two non-zero `i128` vectors are proportional
/// (`b == k * a` for some non-zero rational `k`).
/// Returns `Some(flipped)` where `flipped == (k < 0)`, or `None` if not proportional.
#[inline]
pub fn proportional_sign_i128(a: &[i128], b: &[i128]) -> Option<bool> {
    debug_assert_eq!(a.len(), b.len());
    let mut pivot = None;
    for (i, (&x, &y)) in a.iter().zip(b.iter()).enumerate() {
        if x != 0 {
            if y == 0 {
                return None;
            }
            pivot = Some((i, x, y));
            break;
        } else if y != 0 {
            return None;
        }
    }
    let (p_idx, ax, by) = pivot?;
    for (&x, &y) in a[p_idx + 1..].iter().zip(b[p_idx + 1..].iter()) {
        if x == 0 && y == 0 {
            continue;
        }
        if x == 0 || y == 0 {
            return None;
        }
        let eq = match (x.checked_mul(by), y.checked_mul(ax)) {
            (Some(lhs), Some(rhs)) => lhs == rhs,
            _ => BigInt::from(x) * BigInt::from(by) == BigInt::from(y) * BigInt::from(ax),
        };
        if !eq {
            return None;
        }
    }
    Some((ax < 0) ^ (by < 0))
}

/// Canonical primitive orientation for a signed `i128` hyperplane vector:
/// divide by GCD and make the first non-zero entry positive.
/// Returns `(canonical_vec, flipped)`.
pub fn canonical_delta_i128(v: &[i128]) -> (Vec<i128>, bool) {
    let mut g: u128 = 0;
    let mut first: i128 = 0;
    for &x in v {
        if x != 0 {
            if first == 0 {
                first = x;
            }
            g = gcd_u128(g, x.unsigned_abs());
        }
    }
    if g == 0 {
        return (vec![0; v.len()], false);
    }
    let flipped = first < 0;
    let gi = g as i128;
    let out = if flipped {
        v.iter().map(|&x| -(x / gi)).collect()
    } else {
        v.iter().map(|&x| x / gi).collect()
    };
    (out, flipped)
}

/// Exact checked dot product in `i128`. Returns `None` on overflow.
#[inline]
pub fn checked_dot_i128(a: &[i128], b: &[i128]) -> Option<i128> {
    debug_assert_eq!(a.len(), b.len());
    let mut acc: i128 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let prod = x.checked_mul(y)?;
        acc = acc.checked_add(prod)?;
    }
    Some(acc)
}

/// Exact checked positive combination `a * r1 + b * r2` (`a > 0, b > 0`), normalized by GCD.
/// Returns `None` on `i128` overflow.
#[inline]
pub fn checked_combine_pos_i128(
    a: i128,
    r1: &[i128],
    b: i128,
    r2: &[i128],
    out: &mut [i128],
) -> Option<()> {
    debug_assert!(a > 0 && b > 0);
    // Reduce scalar multipliers first to minimize overflow probability.
    let g = gcd_u128(a as u128, b as u128) as i128;
    let a = a / g;
    let b = b / g;
    for ((&x, &y), dst) in r1.iter().zip(r2.iter()).zip(out.iter_mut()) {
        let t1 = a.checked_mul(x)?;
        let t2 = b.checked_mul(y)?;
        *dst = t1.checked_add(t2)?;
    }
    normalize_nonneg_i128(out);
    Some(())
}

/// Exact `BigInt` dot product.
pub fn dot_big(a: &[BigInt], b: &[BigInt]) -> BigInt {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = BigInt::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            acc += x * y;
        }
    }
    acc
}

/// Divide a `BigInt` vector in place by its positive GCD.
pub fn normalize_big_vec(v: &mut [BigInt]) {
    let mut g = BigInt::zero();
    for x in v.iter() {
        if !x.is_zero() {
            let ax = x.abs();
            g = if g.is_zero() { ax } else { g.gcd(&ax) };
            if g == BigInt::from(1u8) {
                return;
            }
        }
    }
    if g > BigInt::from(1u8) {
        for x in v.iter_mut() {
            if !x.is_zero() {
                *x = &*x / &g;
            }
        }
    }
}

/// Positive combination `a * r1 + b * r2` (`a > 0, b > 0`) in `BigInt`, normalized by GCD.
pub fn combine_pos_big(a: &BigInt, r1: &[BigInt], b: &BigInt, r2: &[BigInt]) -> Vec<BigInt> {
    let g = a.gcd(b);
    let a_red = a / &g;
    let b_red = b / &g;
    let mut out: Vec<BigInt> = r1
        .iter()
        .zip(r2.iter())
        .map(|(x, y)| &a_red * x + &b_red * y)
        .collect();
    normalize_big_vec(&mut out);
    out
}

/// Exact comparison of two non-negative fractions `p1 / q1` vs `p2 / q2` (`q1, q2 > 0`)
/// using `u128` widening / `BigInt` fallback (zero overflow ever).
#[inline]
pub fn cmp_pos_frac_i128(p1: i128, q1: i128, p2: i128, q2: i128) -> Ordering {
    debug_assert!(p1 >= 0 && q1 > 0 && p2 >= 0 && q2 > 0);
    if let (Some(lhs), Some(rhs)) = (
        (p1 as u128).checked_mul(q2 as u128),
        (p2 as u128).checked_mul(q1 as u128),
    ) {
        lhs.cmp(&rhs)
    } else {
        let lhs = BigInt::from(p1) * BigInt::from(q2);
        let rhs = BigInt::from(p2) * BigInt::from(q1);
        lhs.cmp(&rhs)
    }
}

/// Exact rational number backed by `BigInt` (`den > 0`, always reduced).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::from(1u8),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::from(1u8),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_i128(n: i128) -> Self {
        Self {
            num: BigInt::from(n),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_bigint(n: BigInt) -> Self {
        Self {
            num: n,
            den: BigInt::from(1u8),
        }
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "BigRat zero denominator");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = num.abs().gcd(&den);
        if g > BigInt::from(1u8) {
            num /= &g;
            den /= &g;
        }
        Self { num, den }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[inline]
    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    #[inline]
    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn neg(&self) -> Self {
        Self {
            num: -&self.num,
            den: self.den.clone(),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        Self::new(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
    }

    pub fn sub(&self, other: &Self) -> Self {
        if other.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return other.neg();
        }
        Self::new(
            &self.num * &other.den - &other.num * &self.den,
            &self.den * &other.den,
        )
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        Self::new(&self.num * &other.num, &self.den * &other.den)
    }

    pub fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero(), "BigRat division by zero");
        if self.is_zero() {
            return Self::zero();
        }
        Self::new(&self.num * &other.den, &self.den * &other.num)
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
