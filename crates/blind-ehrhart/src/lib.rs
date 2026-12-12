//! Exact zero-float H-representation Ehrhart polynomial & quasi-polynomial engine.
//!
//! Uses exact integer Hermite Normal Form lattice projection, Double Description
//! vertex enumeration, exact `GL_d(Z)` symmetry-orbit grouping, polar cone
//! triangulation, Barvinok signed unimodular decomposition with exact integer LLL,
//! univariate Todd/Bernoulli Laurent specialization, and independent
//! Ehrhart-Macdonald reciprocity verification.

pub mod barvinok;
pub mod normaliz;
pub mod parallel;
pub mod polytope;
pub mod reciprocity;

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};

use blind_bigint::{Nat, SignedInt};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

pub use crate::normaliz::parse_normaliz;
pub use crate::parallel::EhrhartOptions;
pub use crate::reciprocity::{verify_reciprocity, ReciprocityCheck};

/// Exact rational number `num / den` in lowest terms with `den > 0`.
#[derive(Clone, Debug, Eq)]
pub struct Rat {
    pub num: SignedInt,
    pub den: Nat,
}

impl Rat {
    pub const ZERO: Self = Self {
        num: SignedInt::ZERO,
        den: Nat::ONE,
    };
    pub const ONE: Self = Self {
        num: SignedInt::ONE,
        den: Nat::ONE,
    };

    #[inline]
    #[must_use]
    pub const fn from_i64(n: i64) -> Self {
        Self {
            num: SignedInt::from_i64(n),
            den: Nat::ONE,
        }
    }

    #[inline]
    #[must_use]
    pub const fn from_signed(num: SignedInt) -> Self {
        Self { num, den: Nat::ONE }
    }

    #[must_use]
    pub fn from_i64_pair(num: i64, den: i64) -> Self {
        Self::new(SignedInt::from_i64(num), SignedInt::from_i64(den))
    }

    /// Construct a reduced rational `num / den`. Panics if `den == 0`.
    #[must_use]
    pub fn new(num: SignedInt, den: SignedInt) -> Self {
        assert!(!den.is_zero(), "Rat division by zero");
        if num.is_zero() {
            return Self::ZERO;
        }
        let neg = num.is_negative() ^ den.is_negative();
        let a = abs_nat(&num);
        let b = abs_nat(&den);
        Self::from_sign_nat(neg, a, b)
    }

    /// Construct a reduced rational from signed numerator and positive `Nat` denominator.
    #[must_use]
    pub fn from_signed_nat(num: SignedInt, den: Nat) -> Self {
        assert!(!den.is_zero(), "Rat division by zero");
        if num.is_zero() {
            return Self::ZERO;
        }
        if den.is_one() {
            return Self { num, den: Nat::ONE };
        }
        let neg = num.is_negative();
        let a = abs_nat(&num);
        Self::from_sign_nat(neg, a, den)
    }

    #[inline]
    fn from_sign_nat(neg: bool, a: Nat, b: Nat) -> Self {
        if a.is_zero() {
            return Self::ZERO;
        }
        if b.is_one() {
            return Self {
                num: signed_from_nat(a, neg),
                den: Nat::ONE,
            };
        }
        // Fast path when both fit in u64.
        if let (Some(au), Some(bu)) = (a.to_u64(), b.to_u64()) {
            let g = gcd_u64(au, bu);
            let na = au / g;
            let nb = bu / g;
            let num = if neg {
                SignedInt::from_i128(-(na as i128))
            } else {
                SignedInt::from_i128(na as i128)
            };
            return Self {
                num,
                den: Nat::from_u64(nb),
            };
        }
        let g = a.gcd(&b);
        if g.is_one() {
            Self {
                num: signed_from_nat(a, neg),
                den: b,
            }
        } else {
            let (na, _) = a.div_rem(&g);
            let (nb, _) = b.div_rem(&g);
            Self {
                num: signed_from_nat(na, neg),
                den: nb,
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[inline]
    #[must_use]
    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    #[inline]
    #[must_use]
    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    #[inline]
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    #[inline]
    #[must_use]
    pub fn neg_ref(&self) -> Self {
        Self {
            num: self.num.neg_ref(),
            den: self.den.clone(),
        }
    }

    #[must_use]
    pub fn inv_ref(&self) -> Self {
        assert!(!self.is_zero(), "Rat reciprocal of zero");
        let neg = self.num.is_negative();
        let a = abs_nat(&self.num);
        Self {
            num: signed_from_nat(self.den.clone(), neg),
            den: a,
        }
    }

    #[must_use]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if self.den == rhs.den {
            return Self::from_signed_nat(self.num.add_ref(&rhs.num), self.den.clone());
        }
        // Fast i128 path when denominators are small.
        if let (SignedInt::Small(a), SignedInt::Small(c), Some(b), Some(d)) =
            (&self.num, &rhs.num, self.den.to_u64(), rhs.den.to_u64())
        {
            let g = gcd_u64(b, d);
            let b_g = (b / g) as i128;
            let d_g = (d / g) as i128;
            if let (Some(t1), Some(t2)) = (a.checked_mul(d_g), c.checked_mul(b_g)) {
                if let Some(num) = t1.checked_add(t2) {
                    if let Some(den_u64) = (b / g).checked_mul(d) {
                        return Self::from_signed_nat(
                            SignedInt::from_i128(num),
                            Nat::from_u64(den_u64),
                        );
                    }
                }
            }
        }
        let g = self.den.gcd(&rhs.den);
        let (b_g, _) = self.den.div_rem(&g);
        let (d_g, _) = rhs.den.div_rem(&g);
        let t1 = self.num.mul_ref(&SignedInt::from_nat(&d_g));
        let t2 = rhs.num.mul_ref(&SignedInt::from_nat(&b_g));
        let num = t1.add_ref(&t2);
        let den = b_g.mul_ref(&rhs.den);
        Self::from_signed_nat(num, den)
    }

    #[must_use]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        if rhs.is_zero() {
            return self.clone();
        }
        self.add_ref(&rhs.neg_ref())
    }

    #[must_use]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if self.den.is_one() && rhs.den.is_one() {
            return Self::from_signed(self.num.mul_ref(&rhs.num));
        }
        if let (SignedInt::Small(a_s), SignedInt::Small(c_s), Some(b), Some(d)) =
            (&self.num, &rhs.num, self.den.to_u64(), rhs.den.to_u64())
        {
            if let (Ok(au), Ok(cu)) = (
                u64::try_from(a_s.unsigned_abs()),
                u64::try_from(c_s.unsigned_abs()),
            ) {
                let g1 = gcd_u64(au, d);
                let g2 = gcd_u64(cu, b);
                let (a1, d1) = (au / g1, d / g1);
                let (c1, b1) = (cu / g2, b / g2);
                if let (Some(num_u), Some(den_u)) = (a1.checked_mul(c1), b1.checked_mul(d1)) {
                    let neg = (*a_s < 0) ^ (*c_s < 0);
                    let num = if neg {
                        SignedInt::from_i128(-(num_u as i128))
                    } else {
                        SignedInt::from_i128(num_u as i128)
                    };
                    return Self {
                        num,
                        den: Nat::from_u64(den_u),
                    };
                }
            }
        }
        let neg = self.num.is_negative() ^ rhs.num.is_negative();
        let a = abs_nat(&self.num);
        let c = abs_nat(&rhs.num);
        let g1 = a.gcd(&rhs.den);
        let g2 = c.gcd(&self.den);
        let (a1, _) = a.div_rem(&g1);
        let (d1, _) = rhs.den.div_rem(&g1);
        let (c1, _) = c.div_rem(&g2);
        let (b1, _) = self.den.div_rem(&g2);
        Self {
            num: signed_from_nat(a1.mul_ref(&c1), neg),
            den: b1.mul_ref(&d1),
        }
    }

    #[must_use]
    pub fn div_ref(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero(), "Rat division by zero");
        if self.is_zero() {
            return Self::ZERO;
        }
        self.mul_ref(&rhs.inv_ref())
    }

    /// Exact ceiling `ceil(num / den)`.
    #[must_use]
    pub fn ceil(&self) -> SignedInt {
        if self.den.is_one() {
            return self.num.clone();
        }
        let d = SignedInt::from_nat(&self.den);
        // ceil(a / d) = -floor((-a) / d)
        self.num.neg_ref().div_floor(&d).neg_ref()
    }

    /// Exact floor `floor(num / den)`.
    #[must_use]
    pub fn floor(&self) -> SignedInt {
        if self.den.is_one() {
            return self.num.clone();
        }
        let d = SignedInt::from_nat(&self.den);
        self.num.div_floor(&d)
    }

    /// Nearest integer (half rounded toward +infinity): `floor(self + 1/2)`.
    #[must_use]
    pub fn round_nearest(&self) -> SignedInt {
        let two = SignedInt::from_i64(2);
        let num = self
            .num
            .mul_ref(&two)
            .add_ref(&SignedInt::from_nat(&self.den));
        let den = SignedInt::from_nat(&self.den).mul_ref(&two);
        num.div_floor(&den)
    }

    /// Convert to exact integer if `den == 1`.
    #[must_use]
    pub fn to_signed(&self) -> Option<SignedInt> {
        if self.den.is_one() {
            Some(self.num.clone())
        } else {
            None
        }
    }
}

impl PartialEq for Rat {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.num == other.num && self.den == other.den
    }
}

impl PartialOrd for Rat {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        let lhs = self.num.mul_ref(&SignedInt::from_nat(&other.den));
        let rhs = other.num.mul_ref(&SignedInt::from_nat(&self.den));
        lhs.cmp(&rhs)
    }
}

impl Hash for Rat {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.num.is_negative().hash(state);
        abs_nat(&self.num).hash(state);
        self.den.hash(state);
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den.to_decimal_string())
        }
    }
}

impl Serialize for Rat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for Rat {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        if let Some((n_str, d_str)) = s.split_once('/') {
            let n = parse_signed_decimal(n_str).map_err(serde::de::Error::custom)?;
            let d = Nat::from_decimal_str(d_str).map_err(serde::de::Error::custom)?;
            if d.is_zero() {
                return Err(serde::de::Error::custom("zero denominator"));
            }
            Ok(Self::from_signed_nat(n, d))
        } else {
            let n = parse_signed_decimal(&s).map_err(serde::de::Error::custom)?;
            Ok(Self::from_signed(n))
        }
    }
}

/// Parse an exact signed decimal integer string (optional leading `-` or `+`).
pub fn parse_signed_decimal(s: &str) -> Result<SignedInt, String> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err("empty integer string".to_string());
    }
    let (neg, digits) = if let Some(rest) = trimmed.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = trimmed.strip_prefix('+') {
        (false, rest)
    } else {
        (false, trimmed)
    };
    let mag = Nat::from_decimal_str(digits)?;
    Ok(signed_from_nat(mag, neg))
}

/// Exact nonnegative magnitude of a `SignedInt`.
#[inline]
#[must_use]
pub fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref()
            .to_nat()
            .expect("negated negative SignedInt is nonnegative")
    } else {
        x.to_nat().expect("nonnegative SignedInt converts to Nat")
    }
}

/// Build a `SignedInt` from magnitude `Nat` and sign flag.
#[inline]
#[must_use]
pub fn signed_from_nat(mag: Nat, neg: bool) -> SignedInt {
    if mag.is_zero() {
        return SignedInt::ZERO;
    }
    let pos = SignedInt::from_nat(&mag);
    if neg {
        pos.neg_ref()
    } else {
        pos
    }
}

/// Exact greatest common divisor of two `SignedInt`s as a `Nat`.
#[inline]
#[must_use]
pub fn signed_gcd(a: &SignedInt, b: &SignedInt) -> Nat {
    abs_nat(a).gcd(&abs_nat(b))
}

/// Exact least common multiple of two positive `Nat`s.
#[inline]
#[must_use]
pub fn lcm_nat(a: &Nat, b: &Nat) -> Nat {
    if a.is_zero() || b.is_zero() {
        return Nat::ZERO;
    }
    if a.is_one() {
        return b.clone();
    }
    if b.is_one() {
        return a.clone();
    }
    let g = a.gcd(b);
    let (q, _) = a.div_rem(&g);
    q.mul_ref(b)
}

/// Exact division `a / b` when `b` divides `a` cleanly.
#[must_use]
pub fn signed_div_exact(a: &SignedInt, b: &SignedInt) -> Option<SignedInt> {
    assert!(!b.is_zero(), "division by zero");
    if a.is_zero() {
        return Some(SignedInt::ZERO);
    }
    if let (SignedInt::Small(x), SignedInt::Small(y)) = (a, b) {
        if let Some(q) = x.checked_div(*y) {
            if x % y == 0 {
                return Some(SignedInt::Small(q));
            }
            return None;
        }
    }
    let neg = a.is_negative() ^ b.is_negative();
    let (q, r) = abs_nat(a).div_rem(&abs_nat(b));
    if r.is_zero() {
        Some(signed_from_nat(q, neg))
    } else {
        None
    }
}

/// Truncated integer division and remainder `(q, r)` with `a = q * b + r`.
#[must_use]
pub fn signed_div_rem(a: &SignedInt, b: &SignedInt) -> (SignedInt, SignedInt) {
    assert!(!b.is_zero(), "division by zero");
    if let (SignedInt::Small(x), SignedInt::Small(y)) = (a, b) {
        if let Some(q) = x.checked_div(*y) {
            return (SignedInt::Small(q), SignedInt::Small(x % y));
        }
    }
    let neg_q = a.is_negative() ^ b.is_negative();
    let neg_r = a.is_negative();
    let (q, r) = abs_nat(a).div_rem(&abs_nat(b));
    (signed_from_nat(q, neg_q), signed_from_nat(r, neg_r))
}

#[inline]
pub(crate) const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

pub(crate) fn vec_gcd(v: &[SignedInt]) -> Nat {
    let mut g = Nat::ZERO;
    for x in v {
        if !x.is_zero() {
            let a = abs_nat(x);
            g = if g.is_zero() { a } else { g.gcd(&a) };
            if g.is_one() {
                return Nat::ONE;
            }
        }
    }
    g
}

pub(crate) fn primitive_vec(v: &[SignedInt]) -> Vec<SignedInt> {
    let g = vec_gcd(v);
    if g.is_zero() || g.is_one() {
        return v.to_vec();
    }
    let g_s = SignedInt::from_nat(&g);
    v.iter()
        .map(|x| signed_div_exact(x, &g_s).expect("gcd divides"))
        .collect()
}

pub(crate) fn dot_signed(a: &[SignedInt], b: &[SignedInt]) -> SignedInt {
    let mut acc = SignedInt::ZERO;
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            acc = acc.add_ref(&x.mul_ref(y));
        }
    }
    acc
}

pub(crate) fn dot_rat_signed(a: &[Rat], b: &[SignedInt]) -> Rat {
    let mut acc = Rat::ZERO;
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            acc = acc.add_ref(&x.mul_ref(&Rat::from_signed(y.clone())));
        }
    }
    acc
}

pub(crate) fn mat_vec_signed(mat: &[Vec<SignedInt>], v: &[SignedInt]) -> Vec<SignedInt> {
    mat.iter().map(|row| dot_signed(row, v)).collect()
}

pub(crate) fn transpose_signed(m: &[Vec<SignedInt>]) -> Vec<Vec<SignedInt>> {
    if m.is_empty() {
        return Vec::new();
    }
    let (rows, cols) = (m.len(), m[0].len());
    let mut out = vec![vec![SignedInt::ZERO; rows]; cols];
    for i in 0..rows {
        for j in 0..cols {
            out[j][i] = m[i][j].clone();
        }
    }
    out
}

pub(crate) fn rat_vec_to_primitive_int(v: &[Rat]) -> Vec<SignedInt> {
    let mut lcm = Nat::ONE;
    for x in v {
        if !x.is_zero() {
            lcm = lcm_nat(&lcm, &x.den);
        }
    }
    let lcm_rat = Rat::from_signed(SignedInt::from_nat(&lcm));
    let ints: Vec<SignedInt> = v
        .iter()
        .map(|x| {
            x.mul_ref(&lcm_rat)
                .to_signed()
                .expect("lcm clears denominators")
        })
        .collect();
    primitive_vec(&ints)
}

mod serde_signed_vec {
    use super::{parse_signed_decimal, SignedInt};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<S: Serializer>(v: &[SignedInt], s: S) -> Result<S::Ok, S::Error> {
        let strs: Vec<String> = v.iter().map(ToString::to_string).collect();
        strs.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<SignedInt>, D::Error> {
        let strs = Vec::<String>::deserialize(d)?;
        strs.into_iter()
            .map(|x| parse_signed_decimal(&x).map_err(serde::de::Error::custom))
            .collect()
    }
}

mod serde_signed_mat {
    use super::{parse_signed_decimal, SignedInt};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<S: Serializer>(m: &[Vec<SignedInt>], s: S) -> Result<S::Ok, S::Error> {
        let rows: Vec<Vec<String>> = m
            .iter()
            .map(|r| r.iter().map(ToString::to_string).collect())
            .collect();
        rows.serialize(s)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Vec<SignedInt>>, D::Error> {
        let rows = Vec::<Vec<String>>::deserialize(d)?;
        rows.into_iter()
            .map(|r| {
                r.into_iter()
                    .map(|x| parse_signed_decimal(&x).map_err(serde::de::Error::custom))
                    .collect()
            })
            .collect()
    }
}

/// Rational convex polytope in H-representation:
/// `{ x in R^ambient_dim : ineq_a * x <= ineq_b, eq_a * x = eq_b }`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HPolytope {
    pub ambient_dim: usize,
    #[serde(with = "serde_signed_mat")]
    pub ineq_a: Vec<Vec<SignedInt>>,
    #[serde(with = "serde_signed_vec")]
    pub ineq_b: Vec<SignedInt>,
    #[serde(with = "serde_signed_mat")]
    pub eq_a: Vec<Vec<SignedInt>>,
    #[serde(with = "serde_signed_vec")]
    pub eq_b: Vec<SignedInt>,
}

impl HPolytope {
    /// Create an `HPolytope` from `i64` inequality and equality matrices.
    #[must_use]
    pub fn from_i64(
        ambient_dim: usize,
        ineq_a: &[&[i64]],
        ineq_b: &[i64],
        eq_a: &[&[i64]],
        eq_b: &[i64],
    ) -> Self {
        Self {
            ambient_dim,
            ineq_a: ineq_a
                .iter()
                .map(|row| row.iter().map(|&v| SignedInt::from_i64(v)).collect())
                .collect(),
            ineq_b: ineq_b.iter().map(|&v| SignedInt::from_i64(v)).collect(),
            eq_a: eq_a
                .iter()
                .map(|row| row.iter().map(|&v| SignedInt::from_i64(v)).collect())
                .collect(),
            eq_b: eq_b.iter().map(|&v| SignedInt::from_i64(v)).collect(),
        }
    }

    /// Parse a Normaliz `.in` string into an `HPolytope`.
    pub fn from_normaliz_str(input: &str) -> Result<Self, String> {
        parse_normaliz(input)
    }

    /// Validate row dimensions and lengths.
    pub fn validate(&self) -> Result<(), String> {
        if self.ineq_a.len() != self.ineq_b.len() {
            return Err("ineq_a and ineq_b length mismatch".to_string());
        }
        if self.eq_a.len() != self.eq_b.len() {
            return Err("eq_a and eq_b length mismatch".to_string());
        }
        for (i, row) in self.ineq_a.iter().enumerate() {
            if row.len() != self.ambient_dim {
                return Err(format!(
                    "ineq_a row {i} has length {}, expected {}",
                    row.len(),
                    self.ambient_dim
                ));
            }
        }
        for (i, row) in self.eq_a.iter().enumerate() {
            if row.len() != self.ambient_dim {
                return Err(format!(
                    "eq_a row {i} has length {}, expected {}",
                    row.len(),
                    self.ambient_dim
                ));
            }
        }
        Ok(())
    }
}

/// Exact Ehrhart polynomial or quasi-polynomial `E_P(r)`.
///
/// For integer `r`, the value is given by evaluating the constituent polynomial
/// `constituents[r.rem_euclid(period)]` at `r`, where `coeffs[k]` is the exact
/// rational coefficient of `r^k`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EhrhartPoly {
    pub dim: usize,
    pub period: usize,
    pub constituents: Vec<Vec<Rat>>,
}

impl EhrhartPoly {
    /// Zero Ehrhart polynomial (for the empty polytope).
    #[must_use]
    pub fn zero() -> Self {
        Self {
            dim: 0,
            period: 1,
            constituents: vec![vec![Rat::ZERO]],
        }
    }

    /// True if all constituents are identical (minimal period is 1).
    #[must_use]
    pub fn is_polynomial(&self) -> bool {
        self.period == 1
    }

    /// Reduce the period to its minimal divisor when constituents repeat.
    pub fn minimize_period(&mut self) {
        if self.period <= 1 {
            return;
        }
        let p = self.period;
        for d in 1..p {
            if !p.is_multiple_of(d) {
                continue;
            }
            let repeats = (0..p).all(|i| self.constituents[i] == self.constituents[i % d]);
            if repeats {
                self.constituents.truncate(d);
                self.period = d;
                return;
            }
        }
    }

    /// Leading coefficient of constituent 0 (for lattice polytopes, equals the exact volume).
    #[must_use]
    pub fn volume(&self) -> Rat {
        if self.constituents.is_empty() || self.constituents[0].len() <= self.dim {
            return Rat::ZERO;
        }
        self.constituents[0][self.dim].clone()
    }

    /// Evaluate `E_P(r)` at an exact signed integer `r` (supports negative `r` for reciprocity).
    pub fn eval_signed(&self, r: &SignedInt) -> Result<SignedInt, String> {
        if self.period == 0 || self.constituents.is_empty() {
            return Err("invalid EhrhartPoly with zero period".to_string());
        }
        let residue = if self.period == 1 {
            0usize
        } else {
            let p_s = SignedInt::from_i64(self.period as i64);
            let q = r.div_floor(&p_s);
            let rem = r.sub_ref(&q.mul_ref(&p_s));
            rem.to_nat()
                .and_then(|n| n.to_usize())
                .ok_or_else(|| "residue out of range".to_string())?
        };
        let coeffs = &self.constituents[residue];
        // Horner evaluation in exact rationals.
        let r_rat = Rat::from_signed(r.clone());
        let mut acc = Rat::ZERO;
        for c in coeffs.iter().rev() {
            acc = acc.mul_ref(&r_rat).add_ref(c);
        }
        acc.to_signed().ok_or_else(|| {
            format!("Ehrhart evaluation at r={r} produced non-integer rational {acc}")
        })
    }

    /// Evaluate `E_P(r)` at an exact nonnegative `Nat`.
    pub fn eval_nat(&self, r: &Nat) -> Result<Nat, String> {
        let val = self.eval_signed(&SignedInt::from_nat(r))?;
        val.to_nat().ok_or_else(|| {
            format!(
                "negative Ehrhart value {val} at r={}",
                r.to_decimal_string()
            )
        })
    }

    /// Evaluate `E_P(r)` at `u64`.
    pub fn eval_u64(&self, r: u64) -> Result<Nat, String> {
        self.eval_nat(&Nat::from_u64(r))
    }

    /// Evaluate Ehrhart-Macdonald reciprocity `(-1)^d * E_P(-r)` for `r >= 1`.
    pub fn eval_reciprocity(&self, r: u64) -> Result<SignedInt, String> {
        let neg_r = SignedInt::from_i128(-(r as i128));
        let v = self.eval_signed(&neg_r)?;
        if self.dim % 2 == 1 {
            Ok(v.neg_ref())
        } else {
            Ok(v)
        }
    }
}

/// Detailed report produced by [`compute_ehrhart_hrep`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EhrhartReport {
    pub poly: EhrhartPoly,
    pub ambient_dim: usize,
    pub intrinsic_dim: usize,
    pub vertex_count: usize,
    pub orbit_count: usize,
    pub unimodular_cones_per_orbit: Vec<usize>,
    pub total_unimodular_cones: usize,
    pub polar_cancellation_verified: bool,
    pub reciprocity: ReciprocityCheck,
    pub volume: Rat,
}

/// Evaluate an exact [`EhrhartPoly`] at an arbitrary-precision nonnegative dilation `r`.
pub fn eval_ehrhart_at(poly: &EhrhartPoly, r: &Nat) -> Result<Nat, String> {
    poly.eval_nat(r)
}

/// Compute the exact Ehrhart polynomial / quasi-polynomial of an H-representation polytope.
pub fn compute_ehrhart_hrep(hpoly: &HPolytope) -> Result<EhrhartReport, String> {
    compute_ehrhart_hrep_with_options(hpoly, EhrhartOptions::default())
}

/// Compute the exact Ehrhart polynomial / quasi-polynomial of an H-representation polytope
/// with explicit parallel execution options (bit-for-bit identical for `parallel = true/false`).
pub fn compute_ehrhart_hrep_with_options(
    hpoly: &HPolytope,
    opts: EhrhartOptions,
) -> Result<EhrhartReport, String> {
    hpoly.validate()?;
    let projected = polytope::project_and_analyze(hpoly)?;
    if projected.is_empty {
        let poly = EhrhartPoly::zero();
        let reciprocity = ReciprocityCheck {
            verified: true,
            constant_term_ok: true,
            interior_checks_passed: 0,
            negative_nonneg_checked: 0,
        };
        return Ok(EhrhartReport {
            volume: Rat::ZERO,
            poly,
            ambient_dim: hpoly.ambient_dim,
            intrinsic_dim: 0,
            vertex_count: 0,
            orbit_count: 0,
            unimodular_cones_per_orbit: Vec::new(),
            total_unimodular_cones: 0,
            polar_cancellation_verified: true,
            reciprocity,
        });
    }

    let barv = barvinok::compute_ehrhart_projected_with_options(&projected, opts)?;
    let reciprocity = verify_reciprocity(&projected, &barv.poly)?;
    if !reciprocity.verified {
        return Err("Ehrhart-Macdonald reciprocity verification failed".to_string());
    }
    let volume = barv.poly.volume();
    Ok(EhrhartReport {
        poly: barv.poly,
        ambient_dim: hpoly.ambient_dim,
        intrinsic_dim: projected.dim,
        vertex_count: projected.vertices.len(),
        orbit_count: projected.orbits.len(),
        unimodular_cones_per_orbit: barv.unimodular_cones_per_orbit,
        total_unimodular_cones: barv.total_unimodular_cones,
        polar_cancellation_verified: barv.polar_cancellation_verified,
        reciprocity,
        volume,
    })
}

/// Construct the `n x n` Birkhoff polytope `B_n` of doubly stochastic matrices in H-rep.
///
/// Ambient dimension `n^2`, intrinsic dimension `(n - 1)^2`.
#[must_use]
pub fn birkhoff_polytope(n: usize) -> HPolytope {
    let dim = n * n;
    let mut ineq_a = Vec::with_capacity(dim);
    let mut ineq_b = Vec::with_capacity(dim);
    for idx in 0..dim {
        let mut row = vec![SignedInt::ZERO; dim];
        row[idx] = SignedInt::from_i64(-1);
        ineq_a.push(row);
        ineq_b.push(SignedInt::ZERO);
    }
    let mut eq_a = Vec::with_capacity(2 * n);
    let mut eq_b = Vec::with_capacity(2 * n);
    for i in 0..n {
        let mut row = vec![SignedInt::ZERO; dim];
        for j in 0..n {
            row[i * n + j] = SignedInt::ONE;
        }
        eq_a.push(row);
        eq_b.push(SignedInt::ONE);
    }
    for j in 0..n {
        let mut row = vec![SignedInt::ZERO; dim];
        for i in 0..n {
            row[i * n + j] = SignedInt::ONE;
        }
        eq_a.push(row);
        eq_b.push(SignedInt::ONE);
    }
    HPolytope {
        ambient_dim: dim,
        ineq_a,
        ineq_b,
        eq_a,
        eq_b,
    }
}

/// Construct the `n x n` magic square polytope `M_n` in H-rep:
/// `x_{ij} >= 0`, all row sums = 1, all column sums = 1, both main diagonal sums = 1.
#[must_use]
pub fn magic_square_polytope(n: usize) -> HPolytope {
    let mut poly = birkhoff_polytope(n);
    let dim = n * n;
    let mut main_diag = vec![SignedInt::ZERO; dim];
    let mut anti_diag = vec![SignedInt::ZERO; dim];
    for i in 0..n {
        main_diag[i * n + i] = SignedInt::ONE;
        anti_diag[i * n + (n - 1 - i)] = SignedInt::ONE;
    }
    poly.eq_a.push(main_diag);
    poly.eq_b.push(SignedInt::ONE);
    poly.eq_a.push(anti_diag);
    poly.eq_b.push(SignedInt::ONE);
    poly
}
