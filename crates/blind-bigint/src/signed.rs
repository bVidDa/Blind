use core::cmp::Ordering;
use core::fmt;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive};

use crate::nat::Nat;

/// Exact signed integer with inline `i128` SVO for finite differences & symbolic polynomials.
#[derive(Clone, Debug)]
pub enum SignedInt {
    Small(i128),
    Big(Box<BigInt>),
}

impl SignedInt {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    #[inline]
    #[must_use]
    pub const fn from_i64(v: i64) -> Self {
        Self::Small(v as i128)
    }

    #[inline]
    #[must_use]
    pub const fn from_i128(v: i128) -> Self {
        Self::Small(v)
    }

    #[inline]
    #[must_use]
    pub fn from_bigint(b: BigInt) -> Self {
        if let Some(s) = b.to_i128() {
            Self::Small(s)
        } else {
            Self::Big(Box::new(b))
        }
    }

    #[inline]
    #[must_use]
    pub fn from_nat(n: &Nat) -> Self {
        match n {
            Nat::Small(v) => Self::Small(*v as i128),
            Nat::Big(b) => match b.to_u128() {
                Some(u) if u <= i128::MAX as u128 => Self::Small(u as i128),
                _ => Self::from_bigint(BigInt::from_biguint(Sign::Plus, (**b).clone())),
            },
        }
    }

    #[inline]
    #[must_use]
    pub fn to_nat(&self) -> Option<Nat> {
        match self {
            Self::Small(v) if *v >= 0 => Some(Nat::from_u128(*v as u128)),
            Self::Small(_) => None,
            Self::Big(b) => {
                let (sign, mag) = b.to_biguint().map(|m| (b.sign(), m))?;
                if sign == Sign::Minus {
                    None
                } else {
                    Some(Nat::from_biguint(mag))
                }
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn to_bigint(&self) -> BigInt {
        match self {
            Self::Small(v) => BigInt::from(*v),
            Self::Big(b) => (**b).clone(),
        }
    }

    #[inline]
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        match self {
            Self::Small(v) => (128 - v.unsigned_abs().leading_zeros()) as u64,
            Self::Big(b) => b.bits(),
        }
    }

    #[inline]
    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[inline]
    #[must_use]
    pub fn is_positive(&self) -> bool {
        match self {
            Self::Small(v) => *v > 0,
            Self::Big(b) => b.is_positive(),
        }
    }

    #[inline]
    #[must_use]
    pub fn is_negative(&self) -> bool {
        match self {
            Self::Small(v) => *v < 0,
            Self::Big(b) => b.is_negative(),
        }
    }

    #[inline]
    #[must_use]
    pub fn neg_ref(&self) -> Self {
        match self {
            Self::Small(v) => match v.checked_neg() {
                Some(n) => Self::Small(n),
                None => Self::Big(Box::new(-BigInt::from(*v))),
            },
            Self::Big(b) => Self::from_bigint(-(&**b)),
        }
    }

    #[inline]
    #[must_use]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(0), r) => r.clone(),
            (l, Self::Small(0)) => l.clone(),
            (Self::Small(a), Self::Small(b)) => match a.checked_add(*b) {
                Some(s) => Self::Small(s),
                None => Self::from_bigint(BigInt::from(*a) + *b),
            },
            (Self::Big(a), Self::Small(b)) => Self::from_bigint(&**a + *b),
            (Self::Small(a), Self::Big(b)) => Self::from_bigint(&**b + *a),
            (Self::Big(a), Self::Big(b)) => Self::from_bigint(&**a + &**b),
        }
    }

    #[inline]
    #[must_use]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (l, Self::Small(0)) => l.clone(),
            (Self::Small(0), r) => r.neg_ref(),
            (Self::Small(a), Self::Small(b)) => match a.checked_sub(*b) {
                Some(s) => Self::Small(s),
                None => Self::from_bigint(BigInt::from(*a) - *b),
            },
            (Self::Big(a), Self::Small(b)) => Self::from_bigint(&**a - *b),
            (Self::Small(a), Self::Big(b)) => Self::from_bigint(-(&**b - *a)),
            (Self::Big(a), Self::Big(b)) => Self::from_bigint(&**a - &**b),
        }
    }

    #[inline]
    #[must_use]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(0), _) | (_, Self::Small(0)) => Self::ZERO,
            (Self::Small(1), r) => r.clone(),
            (l, Self::Small(1)) => l.clone(),
            (Self::Small(-1), r) => r.neg_ref(),
            (l, Self::Small(-1)) => l.neg_ref(),
            (Self::Small(a), Self::Small(b)) => match a.checked_mul(*b) {
                Some(p) => Self::Small(p),
                None => Self::from_bigint(BigInt::from(*a) * *b),
            },
            (Self::Big(a), Self::Small(b)) => Self::from_bigint(&**a * *b),
            (Self::Small(a), Self::Big(b)) => Self::from_bigint(&**b * *a),
            (Self::Big(a), Self::Big(b)) => {
                let mag = crate::ntt::mul_biguint(a.magnitude(), b.magnitude());
                let sign = a.sign() * b.sign();
                Self::from_bigint(BigInt::from_biguint(sign, mag))
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn div_floor(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero(), "division by zero");
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => {
                if let Some(q) = a.checked_div(*b) {
                    let r = a % b;
                    if r != 0 && ((*a < 0) ^ (*b < 0)) {
                        Self::Small(q - 1)
                    } else {
                        Self::Small(q)
                    }
                } else {
                    Self::from_bigint(BigInt::from(*a).div_floor(&BigInt::from(*b)))
                }
            }
            (Self::Small(0), Self::Big(_)) => Self::ZERO,
            (Self::Small(a), Self::Big(b)) => {
                if (*a > 0) == b.is_positive() {
                    Self::ZERO
                } else {
                    Self::Small(-1)
                }
            }
            (Self::Big(a), Self::Small(b)) => Self::from_bigint(a.div_floor(&BigInt::from(*b))),
            (Self::Big(a), Self::Big(b)) => Self::from_bigint(a.div_floor(b)),
        }
    }

    #[inline]
    #[must_use]
    pub fn div_exact(&self, rhs: u64) -> Option<Self> {
        assert!(rhs > 0);
        if rhs == 1 {
            return Some(self.clone());
        }
        match self {
            Self::Small(a) => {
                let d = rhs as i128;
                if a % d == 0 {
                    Some(Self::Small(a / d))
                } else {
                    None
                }
            }
            Self::Big(b) => {
                let mag = b.magnitude();
                if crate::nat::rem_biguint_u64(mag, rhs) != 0 {
                    return None;
                }
                let q_mag = if rhs.is_power_of_two() {
                    mag >> rhs.trailing_zeros()
                } else {
                    mag / rhs
                };
                Some(Self::from_bigint(BigInt::from_biguint(b.sign(), q_mag)))
            }
        }
    }

    /// Evaluate Newton-basis polynomial: sum_{i=0..d} diffs[i] * C(k, i).
    #[must_use]
    pub fn eval_newton(diffs: &[Self], k: &Nat) -> Self {
        if diffs.is_empty() {
            return Self::ZERO;
        }
        let eff = diffs.iter().rposition(|c| !c.is_zero()).unwrap_or(0);
        if eff == 0 || k.is_zero() {
            return diffs[0].clone();
        }
        let k_s = Self::from_nat(k);
        let mut acc = if diffs[1].is_zero() {
            diffs[0].clone()
        } else {
            diffs[0].add_ref(&diffs[1].mul_ref(&k_s))
        };
        if eff == 1 {
            return acc;
        }
        let mut binom = k_s.clone();
        for (i, coeff) in diffs[..=eff].iter().enumerate().skip(2) {
            let num = k_s.sub_ref(&Self::from_i64((i - 1) as i64));
            binom = binom
                .mul_ref(&num)
                .div_exact(i as u64)
                .expect("exact binomial");
            if binom.is_zero() {
                break;
            }
            if !coeff.is_zero() {
                acc = acc.add_ref(&coeff.mul_ref(&binom));
            }
        }
        acc
    }
}

impl PartialEq for SignedInt {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Big(a), Self::Big(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for SignedInt {}

impl PartialOrd for SignedInt {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SignedInt {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Small(_), Self::Big(b)) => {
                if b.is_positive() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (Self::Big(a), Self::Small(_)) => {
                if a.is_positive() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Self::Big(a), Self::Big(b)) => a.cmp(b),
        }
    }
}

impl fmt::Display for SignedInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(b) => write!(f, "{b}"),
        }
    }
}
