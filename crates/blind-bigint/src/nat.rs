use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::{Add, Mul};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

use crate::limits::{BitBudget, LimitError};

/// Exact nonnegative integer with Small-Value Optimization (inline `u64`).
///
/// Invariant: any value `<= u64::MAX` MUST be stored as `Nat::Small(u64)`.
#[derive(Clone, Debug)]
pub enum Nat {
    Small(u64),
    Big(Box<BigUint>),
}

impl Nat {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    #[inline]
    #[must_use]
    pub const fn from_u64(v: u64) -> Self {
        Self::Small(v)
    }

    #[inline]
    #[must_use]
    pub fn from_u128(v: u128) -> Self {
        if let Ok(s) = u64::try_from(v) {
            Self::Small(s)
        } else {
            Self::Big(Box::new(BigUint::from(v)))
        }
    }

    #[inline]
    #[must_use]
    pub fn from_biguint(b: BigUint) -> Self {
        if let Some(s) = b.to_u64() {
            Self::Small(s)
        } else {
            Self::Big(Box::new(b))
        }
    }

    #[inline]
    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[inline]
    #[must_use]
    pub fn is_one(&self) -> bool {
        matches!(self, Self::Small(1))
    }

    #[inline]
    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(_) => None,
        }
    }

    #[inline]
    #[must_use]
    pub fn to_u128(&self) -> Option<u128> {
        match self {
            Self::Small(v) => Some(*v as u128),
            Self::Big(b) => b.to_u128(),
        }
    }

    #[inline]
    #[must_use]
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|v| usize::try_from(v).ok())
    }

    #[inline]
    #[must_use]
    pub fn bit_len(&self) -> u64 {
        match self {
            Self::Small(v) => (64 - v.leading_zeros()) as u64,
            Self::Big(b) => b.bits(),
        }
    }

    /// Extra heap bytes allocated by this `Nat` beyond `size_of::<Nat>()`.
    #[inline]
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        match self {
            Self::Small(_) => 0,
            Self::Big(b) => {
                let bytes = b.bits().div_ceil(8) as usize;
                bytes.max(8) + core::mem::size_of::<BigUint>()
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn as_biguint(&self) -> Option<&BigUint> {
        match self {
            Self::Small(_) => None,
            Self::Big(b) => Some(b),
        }
    }

    #[must_use]
    pub fn to_biguint(&self) -> BigUint {
        match self {
            Self::Small(v) => BigUint::from(*v),
            Self::Big(b) => (**b).clone(),
        }
    }

    #[inline]
    pub fn add_assign_ref(&mut self, rhs: &Self) {
        self.add_assign_owned(rhs);
    }

    #[inline]
    #[must_use]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => match a.checked_add(*b) {
                Some(sum) => Self::Small(sum),
                None => Self::from_u128((*a as u128) + (*b as u128)),
            },
            (Self::Small(0), r) => r.clone(),
            (l, Self::Small(0)) => l.clone(),
            (Self::Small(a), Self::Big(b)) => Self::Big(Box::new(&**b + *a)),
            (Self::Big(a), Self::Small(b)) => Self::Big(Box::new(&**a + *b)),
            (Self::Big(a), Self::Big(b)) => Self::Big(Box::new(&**a + &**b)),
        }
    }

    #[inline]
    #[must_use]
    pub fn add_u64(&self, rhs: u64) -> Self {
        match self {
            Self::Small(a) => match a.checked_add(rhs) {
                Some(sum) => Self::Small(sum),
                None => Self::from_u128((*a as u128) + (rhs as u128)),
            },
            Self::Big(a) => Self::Big(Box::new(&**a + rhs)),
        }
    }

    #[inline]
    #[must_use]
    pub fn sub_checked(&self, rhs: &Self) -> Option<Self> {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => a.checked_sub(*b).map(Self::Small),
            (Self::Small(_), Self::Big(_)) => None,
            (Self::Big(a), Self::Small(b)) => Some(Self::from_biguint(&**a - *b)),
            (Self::Big(a), Self::Big(b)) => {
                if **a < **b {
                    None
                } else {
                    Some(Self::from_biguint(&**a - &**b))
                }
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn sub_u64_checked(&self, rhs: u64) -> Option<Self> {
        match self {
            Self::Small(a) => a.checked_sub(rhs).map(Self::Small),
            Self::Big(a) => Some(Self::from_biguint(&**a - rhs)),
        }
    }

    #[inline]
    #[must_use]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        match (self, rhs) {
            (Self::Small(0), _) | (_, Self::Small(0)) => Self::ZERO,
            (Self::Small(1), r) => r.clone(),
            (l, Self::Small(1)) => l.clone(),
            (Self::Small(a), Self::Small(b)) => match a.checked_mul(*b) {
                Some(prod) => Self::Small(prod),
                None => Self::from_u128((*a as u128) * (*b as u128)),
            },
            (Self::Small(a), Self::Big(b)) => Self::Big(Box::new(&**b * *a)),
            (Self::Big(a), Self::Small(b)) => Self::Big(Box::new(&**a * *b)),
            (Self::Big(a), Self::Big(b)) => Self::Big(Box::new(crate::ntt::mul_biguint(a, b))),
        }
    }

    #[inline]
    #[must_use]
    pub fn sqr_ref(&self) -> Self {
        match self {
            Self::Small(0) => Self::ZERO,
            Self::Small(1) => Self::ONE,
            Self::Small(a) => match a.checked_mul(*a) {
                Some(prod) => Self::Small(prod),
                None => Self::from_u128((*a as u128) * (*a as u128)),
            },
            Self::Big(a) => Self::Big(Box::new(crate::ntt::sqr_biguint(a))),
        }
    }

    pub fn checked_sqr_budget(&self, budget: &BitBudget) -> Result<Self, LimitError> {
        if self.is_zero() {
            return Ok(Self::ZERO);
        }
        let min_bits = self.bit_len().saturating_mul(2).saturating_sub(1);
        budget.check_value_bits(min_bits)?;
        let res = self.sqr_ref();
        budget.check_value_bits(res.bit_len())?;
        Ok(res)
    }

    pub fn checked_mul_budget(&self, rhs: &Self, budget: &BitBudget) -> Result<Self, LimitError> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::ZERO);
        }
        let min_bits = self.bit_len() + rhs.bit_len() - 1;
        budget.check_value_bits(min_bits)?;
        let res = self.mul_ref(rhs);
        budget.check_value_bits(res.bit_len())?;
        Ok(res)
    }

    pub fn pow_u64_budget(&self, mut exp: u64, budget: &BitBudget) -> Result<Self, LimitError> {
        if exp == 0 || self.is_one() {
            return Ok(Self::ONE);
        }
        if self.is_zero() {
            return Ok(Self::ZERO);
        }
        if exp == 1 {
            budget.check_value_bits(self.bit_len())?;
            return Ok(self.clone());
        }
        budget.check_pow_bits(self.bit_len(), exp)?;
        let mut base = self.clone();
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.checked_mul_budget(&base, budget)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.checked_sqr_budget(budget)?;
            }
        }
        Ok(acc)
    }

    pub fn pow_nat_budget(&self, exp: &Self, budget: &BitBudget) -> Result<Self, LimitError> {
        if exp.is_zero() || self.is_one() {
            return Ok(Self::ONE);
        }
        if self.is_zero() {
            return Ok(Self::ZERO);
        }
        let Some(e) = exp.to_u64() else {
            // Base >= 2 and exp >= 2^64 exceeds any feasible bit budget unless budget is unbounded.
            if let Some(limit) = budget.max_value_bits {
                return Err(LimitError::ValueBitsExceeded {
                    bits: u64::MAX,
                    limit,
                });
            }
            panic!("exponent >= 2^64 cannot fit in addressable memory");
        };
        self.pow_u64_budget(e, budget)
    }

    #[inline]
    #[must_use]
    pub fn div_rem_u64(&self, divisor: u64) -> (Self, u64) {
        assert!(divisor > 0, "division by zero");
        match self {
            Self::Small(a) => (Self::Small(a / divisor), a % divisor),
            Self::Big(b) => {
                if divisor == 1 {
                    return (self.clone(), 0);
                }
                if divisor.is_power_of_two() {
                    let shift = divisor.trailing_zeros();
                    let low = b.iter_u64_digits().next().unwrap_or(0);
                    let rem = low & (divisor - 1);
                    return (Self::from_biguint(&**b >> shift), rem);
                }
                let rem = rem_biguint_u64(b, divisor);
                let q = &**b / divisor;
                (Self::from_biguint(q), rem)
            }
        }
    }

    /// In-place Euclidean division by `divisor > 0`, returning the remainder without
    /// allocating a divisor or remainder `BigUint`.
    #[inline]
    pub fn div_rem_u64_assign(&mut self, divisor: u64) -> u64 {
        assert!(divisor > 0, "division by zero");
        match self {
            Self::Small(a) => {
                let r = *a % divisor;
                *a /= divisor;
                r
            }
            Self::Big(b) => {
                if divisor == 1 {
                    return 0;
                }
                let rem = rem_biguint_u64(b, divisor);
                if divisor.is_power_of_two() {
                    **b >>= divisor.trailing_zeros();
                } else {
                    **b /= divisor;
                }
                if let Some(s) = b.to_u64() {
                    *self = Self::Small(s);
                }
                rem
            }
        }
    }

    /// In-place floor division by `divisor > 0` without computing remainder or allocating.
    #[inline]
    pub fn div_u64_assign(&mut self, divisor: u64) {
        assert!(divisor > 0, "division by zero");
        match self {
            Self::Small(a) => *a /= divisor,
            Self::Big(b) => {
                if divisor == 1 {
                    return;
                }
                if divisor.is_power_of_two() {
                    **b >>= divisor.trailing_zeros();
                } else {
                    **b /= divisor;
                }
                if let Some(s) = b.to_u64() {
                    *self = Self::Small(s);
                }
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "division by zero");
        match (self, divisor) {
            (Self::Small(a), Self::Small(b)) => (Self::Small(a / b), Self::Small(a % b)),
            (Self::Small(_), Self::Big(_)) => (Self::ZERO, self.clone()),
            (Self::Big(_), Self::Small(b)) => {
                let (q, r) = self.div_rem_u64(*b);
                (q, Self::Small(r))
            }
            (Self::Big(a), Self::Big(b)) => {
                let (q, r) = a.div_rem(b);
                (Self::from_biguint(q), Self::from_biguint(r))
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn gcd(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => Self::Small(gcd_u64(*a, *b)),
            _ => Self::from_biguint(self.to_biguint().gcd(&other.to_biguint())),
        }
    }

    #[inline]
    #[must_use]
    pub fn min_ref<'a>(&'a self, other: &'a Self) -> &'a Self {
        if self <= other {
            self
        } else {
            other
        }
    }

    #[must_use]
    pub fn from_le_bytes(bytes: &[u8]) -> Self {
        if bytes.len() <= 8 {
            let mut buf = [0u8; 8];
            buf[..bytes.len()].copy_from_slice(bytes);
            Self::Small(u64::from_le_bytes(buf))
        } else {
            Self::from_biguint(BigUint::from_bytes_le(bytes))
        }
    }

    #[inline]
    #[must_use]
    pub fn le_byte_len(&self) -> usize {
        self.bit_len().div_ceil(8) as usize
    }

    #[inline]
    pub fn write_le_bytes(&self, mut f: impl FnMut(&[u8])) {
        match self {
            Self::Small(0) => {}
            Self::Small(v) => {
                let bytes = v.to_le_bytes();
                let len = 8 - (v.leading_zeros() as usize / 8);
                f(&bytes[..len]);
            }
            Self::Big(b) => {
                let mut iter = b.iter_u32_digits();
                let total = iter.len();
                for idx in 0..total {
                    let limb = iter.next().unwrap();
                    let bytes = limb.to_le_bytes();
                    if idx + 1 < total {
                        f(&bytes);
                    } else {
                        let len = 4 - (limb.leading_zeros() as usize / 8);
                        f(&bytes[..len]);
                    }
                }
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn bit(&self, index: u64) -> bool {
        match self {
            Self::Small(v) => index < 64 && ((*v >> index) & 1) == 1,
            Self::Big(b) => b.bit(index),
        }
    }

    #[must_use]
    pub fn to_le_bytes(&self) -> Vec<u8> {
        match self {
            Self::Small(0) => Vec::new(),
            Self::Small(v) => {
                let bytes = v.to_le_bytes();
                let len = 8 - (v.leading_zeros() as usize / 8);
                bytes[..len].to_vec()
            }
            Self::Big(b) => b.to_bytes_le(),
        }
    }

    pub fn from_decimal_str(s: &str) -> Result<Self, String> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid nonnegative decimal integer: {s:?}"));
        }
        if let Ok(v) = s.parse::<u64>() {
            return Ok(Self::Small(v));
        }
        let b = BigUint::parse_bytes(s.as_bytes(), 10)
            .ok_or_else(|| format!("invalid decimal integer: {s:?}"))?;
        Ok(Self::from_biguint(b))
    }

    #[must_use]
    pub fn to_decimal_string(&self) -> String {
        match self {
            Self::Small(v) => v.to_string(),
            Self::Big(b) => b.to_str_radix(10),
        }
    }
}

#[inline]
const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
pub(crate) fn rem_biguint_u64(b: &BigUint, divisor: u64) -> u64 {
    if divisor == 1 {
        return 0;
    }
    if divisor.is_power_of_two() {
        let low = b.iter_u64_digits().next().unwrap_or(0);
        return low & (divisor - 1);
    }
    if divisor <= u32::MAX as u64 {
        let mut rem: u64 = 0;
        for limb in b.iter_u32_digits().rev() {
            rem = ((rem << 32) | (limb as u64)) % divisor;
        }
        rem
    } else {
        let d = divisor as u128;
        let mut rem: u128 = 0;
        for limb in b.iter_u64_digits().rev() {
            rem = ((rem << 64) | (limb as u128)) % d;
        }
        rem as u64
    }
}

impl Nat {
    #[inline]
    pub fn add_assign_owned(&mut self, rhs: &Self) {
        match (self, rhs) {
            (_, Self::Small(0)) => {}
            (lhs @ Self::Small(0), r) => *lhs = r.clone(),
            (lhs @ Self::Small(_), Self::Small(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                if let Some(sum) = a.checked_add(*b) {
                    *lhs = Self::Small(sum);
                } else {
                    *lhs = Self::from_u128((a as u128) + (*b as u128));
                }
            }
            (Self::Big(a), Self::Small(b)) => {
                **a += *b;
            }
            (Self::Big(a), Self::Big(b)) => {
                **a += &**b;
            }
            (lhs @ Self::Small(_), Self::Big(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                *lhs = Self::Big(Box::new(&**b + a));
            }
        }
    }

    /// In-place addition consuming `rhs` to reuse its `Box<BigUint>` when `self` is `Small`.
    #[inline]
    pub fn add_assign_val(&mut self, rhs: Self) {
        match (self, rhs) {
            (_, Self::Small(0)) => {}
            (lhs @ Self::Small(0), r) => *lhs = r,
            (lhs @ Self::Small(_), Self::Small(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                if let Some(sum) = a.checked_add(b) {
                    *lhs = Self::Small(sum);
                } else {
                    *lhs = Self::from_u128((a as u128) + (b as u128));
                }
            }
            (Self::Big(a), Self::Small(b)) => {
                **a += b;
            }
            (Self::Big(a), Self::Big(b)) => {
                **a += &*b;
            }
            (lhs @ Self::Small(_), Self::Big(mut b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                *b += a;
                *lhs = Self::Big(b);
            }
        }
    }

    /// In-place fused accumulate `self += base * factor` avoiding intermediate `Box` churn.
    #[inline]
    pub fn add_mul_u64_assign(&mut self, base: &Self, factor: u64) {
        if factor == 0 || base.is_zero() {
            return;
        }
        if factor == 1 {
            self.add_assign_owned(base);
            return;
        }
        match (self, base) {
            (Self::Big(acc), Self::Big(b)) => {
                if factor == 2 {
                    **acc += &**b;
                    **acc += &**b;
                } else {
                    **acc += &**b * factor;
                }
            }
            (Self::Big(acc), Self::Small(b)) => {
                **acc += (*b as u128) * (factor as u128);
            }
            (lhs @ Self::Small(_), Self::Big(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                let mut prod = &**b * factor;
                if a != 0 {
                    prod += a;
                }
                *lhs = Self::Big(Box::new(prod));
            }
            (lhs @ Self::Small(_), Self::Small(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                let prod = (*b as u128) * (factor as u128);
                if let Some(sum) = prod.checked_add(a as u128) {
                    *lhs = Self::from_u128(sum);
                } else {
                    let mut big = BigUint::from(prod);
                    big += a;
                    *lhs = Self::Big(Box::new(big));
                }
            }
        }
    }

    /// In-place multiplication `self *= rhs`, avoiding `Box` re-wrapping when `self` stays `Big`.
    #[inline]
    pub fn mul_assign_ref(&mut self, rhs: &Self) {
        match (self, rhs) {
            (Self::Small(0), _) | (_, Self::Small(1)) => {}
            (lhs, Self::Small(0)) => *lhs = Self::ZERO,
            (lhs @ Self::Small(1), r) => *lhs = r.clone(),
            (lhs @ Self::Small(_), Self::Small(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                *lhs = match a.checked_mul(*b) {
                    Some(prod) => Self::Small(prod),
                    None => Self::from_u128((a as u128) * (*b as u128)),
                };
            }
            (Self::Big(a), Self::Small(b)) => {
                **a *= *b;
            }
            (Self::Big(a), Self::Big(b)) => {
                if crate::ntt::should_use_ntt(a, b) {
                    **a = crate::ntt::mul_biguint(a, b);
                } else {
                    **a *= &**b;
                }
            }
            (lhs @ Self::Small(_), Self::Big(b)) => {
                let Self::Small(a) = *lhs else { unreachable!() };
                *lhs = Self::Big(Box::new(&**b * a));
            }
        }
    }

    /// In-place subtraction `self -= rhs` (panics on underflow), normalizing `Big -> Small`.
    #[inline]
    pub fn sub_u64_assign(&mut self, rhs: u64) {
        match self {
            Self::Small(a) => *a = a.checked_sub(rhs).expect("Nat underflow"),
            Self::Big(a) => {
                **a -= rhs;
                if let Some(s) = a.to_u64() {
                    *self = Self::Small(s);
                }
            }
        }
    }

    #[inline]
    pub fn sub_assign_ref(&mut self, rhs: &Self) {
        match (self, rhs) {
            (Self::Small(a), Self::Small(b)) => {
                *a = a.checked_sub(*b).expect("Nat underflow");
            }
            (Self::Small(_), Self::Big(_)) => panic!("Nat underflow"),
            (lhs @ Self::Big(_), Self::Small(b)) => lhs.sub_u64_assign(*b),
            (lhs @ Self::Big(_), Self::Big(b)) => {
                let Self::Big(a) = lhs else { unreachable!() };
                assert!(**a >= **b, "Nat underflow");
                **a -= &**b;
                if let Some(s) = a.to_u64() {
                    *lhs = Self::Small(s);
                }
            }
        }
    }
}

impl Default for Nat {
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialEq for Nat {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Big(a), Self::Big(b)) => a == b,
            _ => false, // Normalized invariant guarantees Small and Big are disjoint.
        }
    }
}

impl Eq for Nat {}

impl PartialOrd for Nat {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Nat {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Small(_), Self::Big(_)) => Ordering::Less,
            (Self::Big(_), Self::Small(_)) => Ordering::Greater,
            (Self::Big(a), Self::Big(b)) => a.cmp(b),
        }
    }
}

impl Hash for Nat {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Small(v) => {
                0u8.hash(state);
                v.hash(state);
            }
            Self::Big(b) => {
                1u8.hash(state);
                b.hash(state);
            }
        }
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(b) => write!(f, "{b}"),
        }
    }
}

impl From<u64> for Nat {
    #[inline]
    fn from(v: u64) -> Self {
        Self::Small(v)
    }
}

impl From<u32> for Nat {
    #[inline]
    fn from(v: u32) -> Self {
        Self::Small(v as u64)
    }
}

impl From<usize> for Nat {
    #[inline]
    fn from(v: usize) -> Self {
        Self::Small(v as u64)
    }
}

impl From<u128> for Nat {
    #[inline]
    fn from(v: u128) -> Self {
        Self::from_u128(v)
    }
}

impl Add for Nat {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_ref(&rhs)
    }
}

impl Add<&Nat> for &Nat {
    type Output = Nat;
    #[inline]
    fn add(self, rhs: &Nat) -> Nat {
        self.add_ref(rhs)
    }
}

impl Mul for Nat {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_ref(&rhs)
    }
}

impl Mul<&Nat> for &Nat {
    type Output = Nat;
    #[inline]
    fn mul(self, rhs: &Nat) -> Nat {
        self.mul_ref(rhs)
    }
}

impl Zero for Nat {
    fn zero() -> Self {
        Self::ZERO
    }
    fn is_zero(&self) -> bool {
        Nat::is_zero(self)
    }
}

impl One for Nat {
    fn one() -> Self {
        Self::ONE
    }
}
