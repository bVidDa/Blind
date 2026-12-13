//! Exact `d == 2` homogeneous cone solver over `x0 > 0, x1 > 0` via slope intervals `t = x0 / x1`.
//!
//! Zero heap allocations on the `i128` fast path; automatic exact `BigInt` fallback on overflow.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::arith::cmp_pos_frac_i128;
use crate::SignPossibilities;

/// Open slope interval `(lo, hi) ⊆ (0, +∞)` for `t = x0 / x1`.
#[derive(Clone, Copy, Debug)]
pub struct SlopeIntervalI128 {
    pub lo_num: i128,             // >= 0
    pub lo_den: i128,             // > 0
    pub hi: Option<(i128, i128)>, // Some((num > 0, den > 0)) or None (+inf)
}

impl SlopeIntervalI128 {
    #[inline]
    pub const fn positive_orthant() -> Self {
        Self {
            lo_num: 0,
            lo_den: 1,
            hi: None,
        }
    }

    /// Intersect with strict homogeneous inequality `a * x0 + b * x1 > 0`.
    /// Returns `Some(true)` if feasible, `Some(false)` if empty, `None` if `i128::MIN` encountered.
    #[inline]
    pub fn intersect_gt(&mut self, a: i128, b: i128) -> Option<bool> {
        if a == i128::MIN || b == i128::MIN {
            return None;
        }
        if a >= 0 && b >= 0 {
            return Some(a > 0 || b > 0);
        }
        if a <= 0 && b <= 0 {
            return Some(false);
        }
        if a > 0 {
            // a * x0 + b * x1 > 0 with b < 0 => t > (-b) / a
            let num = -b;
            let den = a;
            if cmp_pos_frac_i128(num, den, self.lo_num, self.lo_den) == Ordering::Greater {
                self.lo_num = num;
                self.lo_den = den;
            }
        } else {
            // a < 0, b > 0 => t < b / (-a)
            let num = b;
            let den = -a;
            match self.hi {
                None => self.hi = Some((num, den)),
                Some((hn, hd)) => {
                    if cmp_pos_frac_i128(num, den, hn, hd) == Ordering::Less {
                        self.hi = Some((num, den));
                    }
                }
            }
        }
        if let Some((hn, hd)) = self.hi {
            if cmp_pos_frac_i128(self.lo_num, self.lo_den, hn, hd) != Ordering::Less {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Query exact sign possibilities of `c0 * x0 + c1 * x1` on this non-empty open interval.
    /// Returns `None` only if `c0 == i128::MIN || c1 == i128::MIN`.
    #[inline]
    pub fn query_sign(&self, c0: i128, c1: i128) -> Option<SignPossibilities> {
        if c0 == i128::MIN || c1 == i128::MIN {
            return None;
        }
        if c0 == 0 && c1 == 0 {
            return Some(SignPossibilities::ONLY_EQ);
        }
        if c0 >= 0 && c1 >= 0 {
            return Some(SignPossibilities::ONLY_GT);
        }
        if c0 <= 0 && c1 <= 0 {
            return Some(SignPossibilities::ONLY_LT);
        }
        let (r_num, r_den, increasing) = if c0 > 0 {
            (-c1, c0, true)
        } else {
            (c1, -c0, false)
        };
        // If root <= lo: entire open interval (lo, hi) is strictly right of root.
        if cmp_pos_frac_i128(r_num, r_den, self.lo_num, self.lo_den) != Ordering::Greater {
            return Some(if increasing {
                SignPossibilities::ONLY_GT
            } else {
                SignPossibilities::ONLY_LT
            });
        }
        // If root >= hi: entire open interval (lo, hi) is strictly left of root.
        if let Some((hn, hd)) = self.hi {
            if cmp_pos_frac_i128(r_num, r_den, hn, hd) != Ordering::Less {
                return Some(if increasing {
                    SignPossibilities::ONLY_LT
                } else {
                    SignPossibilities::ONLY_GT
                });
            }
        }
        Some(SignPossibilities::ALL)
    }
}

/// Solve `d == 2` strict homogeneous inequalities `h_0 * x0 + h_1 * x1 > 0` and query `delta`.
/// Returns `None` only if `i128::MIN` appears (caller falls back to `solve_dim2_big`).
#[inline]
pub fn solve_dim2_i128(strict_gt: &[[i128; 2]], delta: [i128; 2]) -> Option<SignPossibilities> {
    let mut iv = SlopeIntervalI128::positive_orthant();
    for &[a, b] in strict_gt {
        if !iv.intersect_gt(a, b)? {
            return Some(SignPossibilities::EMPTY);
        }
    }
    iv.query_sign(delta[0], delta[1])
}

/// Exact `BigInt` fallback for `d == 2`.
pub fn solve_dim2_big(strict_gt: &[[BigInt; 2]], delta: &[BigInt; 2]) -> SignPossibilities {
    let mut lo_num = BigInt::zero();
    let mut lo_den = BigInt::from(1u8);
    let mut hi: Option<(BigInt, BigInt)> = None;

    for [a, b] in strict_gt {
        let a_pos = a.is_positive();
        let a_neg = a.is_negative();
        let b_pos = b.is_positive();
        let b_neg = b.is_negative();
        if !a_neg && !b_neg {
            if !a_pos && !b_pos {
                return SignPossibilities::EMPTY;
            }
            continue;
        }
        if !a_pos && !b_pos {
            return SignPossibilities::EMPTY;
        }
        if a_pos {
            let num = -b;
            let den = a.clone();
            if &num * &lo_den > &lo_num * &den {
                lo_num = num;
                lo_den = den;
            }
        } else {
            let num = b.clone();
            let den = -a;
            match &hi {
                None => hi = Some((num, den)),
                Some((hn, hd)) => {
                    if &num * hd < hn * &den {
                        hi = Some((num, den));
                    }
                }
            }
        }
        if let Some((hn, hd)) = &hi {
            if &lo_num * hd >= hn * &lo_den {
                return SignPossibilities::EMPTY;
            }
        }
    }

    let [c0, c1] = delta;
    let c0_pos = c0.is_positive();
    let c0_neg = c0.is_negative();
    let c1_pos = c1.is_positive();
    let c1_neg = c1.is_negative();
    if !c0_pos && !c0_neg && !c1_pos && !c1_neg {
        return SignPossibilities::ONLY_EQ;
    }
    if !c0_neg && !c1_neg {
        return SignPossibilities::ONLY_GT;
    }
    if !c0_pos && !c1_pos {
        return SignPossibilities::ONLY_LT;
    }
    let (r_num, r_den, increasing) = if c0_pos {
        (-c1, c0.clone(), true)
    } else {
        (c1.clone(), -c0, false)
    };
    if &r_num * &lo_den <= &lo_num * &r_den {
        return if increasing {
            SignPossibilities::ONLY_GT
        } else {
            SignPossibilities::ONLY_LT
        };
    }
    if let Some((hn, hd)) = &hi {
        if &r_num * hd >= hn * &r_den {
            return if increasing {
                SignPossibilities::ONLY_LT
            } else {
                SignPossibilities::ONLY_GT
            };
        }
    }
    SignPossibilities::ALL
}
