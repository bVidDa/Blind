//! Exact zero-allocation fast lanes for mixed cones in `dim == 1`, `dim == 2`, and `dim == 3`.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_combine_pos_i128, checked_dot_i128, gcd_u128};
use crate::dd::ZeroSet;
use crate::mixed::dd::{MixedDdBig, MixedDdI128, MixedRayBig, MixedRayI128};
use crate::mixed::MixedSign;

// ============================================================================
// dim == 1 fast lane
// ============================================================================

/// Exact mixed cone in `R^1_{>= 0}`: `{0}`, `[0, ∞)`, `(0, ∞)`, or empty.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MixedDim1 {
    pub(crate) has_pos: bool,
    pub(crate) has_strict: bool,
    pub(crate) feasible: bool,
}

impl MixedDim1 {
    #[inline]
    pub(crate) const fn new(pos: bool) -> Self {
        Self {
            has_pos: true,
            has_strict: pos,
            feasible: true,
        }
    }

    #[inline]
    pub(crate) fn cut(&mut self, a: i128, strict: bool) -> bool {
        if !self.feasible {
            return false;
        }
        if strict {
            self.has_strict = true;
            if a <= 0 || !self.has_pos {
                self.has_pos = false;
                self.feasible = false;
            }
        } else if a < 0 {
            self.has_pos = false;
            if self.has_strict {
                self.feasible = false;
            }
        }
        self.feasible
    }

    #[inline]
    pub(crate) fn classify(&self, c: i128) -> MixedSign {
        if !self.feasible || !self.has_pos || c == 0 {
            return MixedSign::Zero;
        }
        if c > 0 {
            if self.has_strict {
                MixedSign::Pos
            } else {
                MixedSign::NonNeg
            }
        } else if self.has_strict {
            MixedSign::Neg
        } else {
            MixedSign::NonPos
        }
    }
}

// ============================================================================
// dim == 2 exact mixed slope interval `t = x_0 / x_1 ∈ [0, +∞]` (< 20 ns!)
// ============================================================================

/// Exact comparison of projective slopes `p1 / q1` vs `p2 / q2` on `[0, +∞]`,
/// where `(0, 1)` is `0` and `(1, 0)` is `+∞` (`p >= 0, q >= 0, (p, q) != (0, 0)`).
#[inline]
fn cmp_proj_i128(p1: i128, q1: i128, p2: i128, q2: i128) -> Ordering {
    debug_assert!(p1 >= 0 && q1 >= 0 && (p1 > 0 || q1 > 0));
    debug_assert!(p2 >= 0 && q2 >= 0 && (p2 > 0 || q2 > 0));
    if let (Some(lhs), Some(rhs)) = (
        (p1 as u128).checked_mul(q2 as u128),
        (p2 as u128).checked_mul(q1 as u128),
    ) {
        lhs.cmp(&rhs)
    } else {
        (BigInt::from(p1) * BigInt::from(q2)).cmp(&(BigInt::from(p2) * BigInt::from(q1)))
    }
}

#[inline]
fn cmp_proj_big(p1: &BigInt, q1: &BigInt, p2: &BigInt, q2: &BigInt) -> Ordering {
    (p1 * q2).cmp(&(p2 * q1))
}

/// Exact mixed cone in `R^2_{>= 0}` represented by projective slope interval
/// `t = x_0 / x_1 ∈ [lo, hi] ⊆ [0, +∞]` with open/closed endpoints and `has_strict`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MixedDim2I128 {
    pub(crate) lo_num: i128,
    pub(crate) lo_den: i128,
    pub(crate) lo_open: bool,
    pub(crate) hi_num: i128,
    pub(crate) hi_den: i128,
    pub(crate) hi_open: bool,
    pub(crate) has_strict: bool,
    pub(crate) nonzero_empty: bool,
}

pub(crate) type Dim2RaysStrict = (SmallVec<[[i128; 2]; 2]>, SmallVec<[u64; 2]>, u64);

impl MixedDim2I128 {
    #[inline]
    pub(crate) const fn new(pos0: bool, pos1: bool) -> Self {
        Self {
            lo_num: 0,
            lo_den: 1,
            lo_open: pos0,
            hi_num: 1,
            hi_den: 0,
            hi_open: pos1,
            has_strict: pos0 || pos1,
            nonzero_empty: false,
        }
    }

    #[inline]
    pub(crate) fn is_feasible(&self) -> bool {
        !self.nonzero_empty || !self.has_strict
    }

    #[inline]
    fn tighten_lo(&mut self, num: i128, den: i128, open: bool) {
        match cmp_proj_i128(num, den, self.lo_num, self.lo_den) {
            Ordering::Greater => {
                self.lo_num = num;
                self.lo_den = den;
                self.lo_open = open;
            }
            Ordering::Equal => {
                self.lo_open |= open;
            }
            Ordering::Less => {}
        }
    }

    #[inline]
    fn tighten_hi(&mut self, num: i128, den: i128, open: bool) {
        match cmp_proj_i128(num, den, self.hi_num, self.hi_den) {
            Ordering::Less => {
                self.hi_num = num;
                self.hi_den = den;
                self.hi_open = open;
            }
            Ordering::Equal => {
                self.hi_open |= open;
            }
            Ordering::Greater => {}
        }
    }

    #[inline]
    fn refresh_nonzero_empty(&mut self) {
        if self.nonzero_empty {
            return;
        }
        match cmp_proj_i128(self.lo_num, self.lo_den, self.hi_num, self.hi_den) {
            Ordering::Greater => self.nonzero_empty = true,
            Ordering::Equal => {
                if self.lo_open || self.hi_open {
                    self.nonzero_empty = true;
                }
            }
            Ordering::Less => {}
        }
    }

    /// Intersect with `a * x_0 + b * x_1 >= 0` (`strict=false`) or `> 0` (`strict=true`).
    /// Returns `None` only if `a == i128::MIN || b == i128::MIN`.
    #[inline]
    pub(crate) fn cut(&mut self, a: i128, b: i128, strict: bool) -> Option<bool> {
        if a == i128::MIN || b == i128::MIN {
            return None;
        }
        if strict {
            self.has_strict = true;
        }
        if self.nonzero_empty {
            return Some(!self.has_strict);
        }
        if a == 0 && b == 0 {
            if strict {
                self.nonzero_empty = true;
            }
        } else if a >= 0 && b >= 0 {
            if strict {
                if a > 0 && b == 0 {
                    self.tighten_lo(0, 1, true);
                } else if a == 0 && b > 0 {
                    self.tighten_hi(1, 0, true);
                }
            }
        } else if a <= 0 && b <= 0 {
            if strict || (a < 0 && b < 0) {
                self.nonzero_empty = true;
            } else if a < 0 {
                // -x_0 >= 0 => t <= 0
                self.tighten_hi(0, 1, false);
            } else {
                // -x_1 >= 0 => t >= +inf
                self.tighten_lo(1, 0, false);
            }
        } else if a > 0 {
            // a > 0, b < 0 => t >= (-b)/a (or >)
            self.tighten_lo(-b, a, strict);
        } else {
            // a < 0, b > 0 => t <= b/(-a) (or <)
            self.tighten_hi(b, -a, strict);
        }
        self.refresh_nonzero_empty();
        Some(self.is_feasible())
    }

    /// Classify `c0 * x_0 + c1 * x_1` on this feasible 2D mixed cone.
    /// Returns `None` only if `c0 == i128::MIN || c1 == i128::MIN`.
    #[inline]
    pub(crate) fn classify(&self, c0: i128, c1: i128) -> Option<MixedSign> {
        if c0 == i128::MIN || c1 == i128::MIN {
            return None;
        }
        if !self.is_feasible() || self.nonzero_empty || (c0 == 0 && c1 == 0) {
            return Some(MixedSign::Zero);
        }
        if c0 > 0 && c1 > 0 {
            return Some(if self.has_strict {
                MixedSign::Pos
            } else {
                MixedSign::NonNeg
            });
        }
        if c0 < 0 && c1 < 0 {
            return Some(if self.has_strict {
                MixedSign::Neg
            } else {
                MixedSign::NonPos
            });
        }
        // Root slope r = (r_num, r_den) in [0, +inf], and sign for t > r (`increasing`).
        let (r_num, r_den, increasing) = if c0 > 0 && c1 == 0 {
            (0i128, 1i128, true)
        } else if c0 < 0 && c1 == 0 {
            (0i128, 1i128, false)
        } else if c0 == 0 && c1 > 0 {
            (1i128, 0i128, false)
        } else if c0 == 0 && c1 < 0 {
            (1i128, 0i128, true)
        } else if c0 > 0 {
            (-c1, c0, true)
        } else {
            (c1, -c0, false)
        };

        let ord_lo = cmp_proj_i128(r_num, r_den, self.lo_num, self.lo_den);
        let ord_hi = cmp_proj_i128(r_num, r_den, self.hi_num, self.hi_den);

        let has_gt = ord_hi == Ordering::Less;
        let has_lt = ord_lo == Ordering::Greater;
        let has_eq = (ord_lo == Ordering::Greater || (ord_lo == Ordering::Equal && !self.lo_open))
            && (ord_hi == Ordering::Less || (ord_hi == Ordering::Equal && !self.hi_open));

        let (can_pos, can_neg) = if increasing {
            (has_gt, has_lt)
        } else {
            (has_lt, has_gt)
        };
        let can_zero = !self.has_strict || has_eq;
        Some(match (can_neg, can_zero, can_pos) {
            (true, _, true) => MixedSign::Unknown,
            (false, _, false) => MixedSign::Zero,
            (false, true, true) => MixedSign::NonNeg,
            (false, false, true) => MixedSign::Pos,
            (true, true, false) => MixedSign::NonPos,
            (true, false, false) => MixedSign::Neg,
        })
    }

    /// Primitive extreme rays `[x_0, x_1]` and `(zeros_bit, strict_mask)` representation.
    pub(crate) fn rays_with_strict(&self) -> Dim2RaysStrict {
        let mut rays = SmallVec::new();
        let mut zeros = SmallVec::new();
        if !self.is_feasible() || self.nonzero_empty {
            return (rays, zeros, 0);
        }
        let norm2 = |a: i128, b: i128| -> [i128; 2] {
            let g = gcd_u128(a as u128, b as u128) as i128;
            if g > 1 {
                [a / g, b / g]
            } else {
                [a, b]
            }
        };
        let r_lo = norm2(self.lo_num, self.lo_den);
        let r_hi = norm2(self.hi_num, self.hi_den);
        if r_lo == r_hi {
            rays.push(r_lo);
            zeros.push(0);
            (rays, zeros, 0)
        } else {
            let mut sm = 0u64;
            let z0 = if self.lo_open {
                sm |= 1;
                1
            } else {
                0
            };
            let z1 = if self.hi_open {
                sm |= 2;
                2
            } else {
                0
            };
            rays.push(r_lo);
            zeros.push(z0);
            rays.push(r_hi);
            zeros.push(z1);
            (rays, zeros, sm)
        }
    }

    pub(crate) fn to_big(self) -> MixedDim2Big {
        MixedDim2Big {
            lo_num: BigInt::from(self.lo_num),
            lo_den: BigInt::from(self.lo_den),
            lo_open: self.lo_open,
            hi_num: BigInt::from(self.hi_num),
            hi_den: BigInt::from(self.hi_den),
            hi_open: self.hi_open,
            has_strict: self.has_strict,
            nonzero_empty: self.nonzero_empty,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct MixedDim2Big {
    pub(crate) lo_num: BigInt,
    pub(crate) lo_den: BigInt,
    pub(crate) lo_open: bool,
    pub(crate) hi_num: BigInt,
    pub(crate) hi_den: BigInt,
    pub(crate) hi_open: bool,
    pub(crate) has_strict: bool,
    pub(crate) nonzero_empty: bool,
}

impl MixedDim2Big {
    #[inline]
    pub(crate) fn is_feasible(&self) -> bool {
        !self.nonzero_empty || !self.has_strict
    }

    fn tighten_lo(&mut self, num: BigInt, den: BigInt, open: bool) {
        match cmp_proj_big(&num, &den, &self.lo_num, &self.lo_den) {
            Ordering::Greater => {
                self.lo_num = num;
                self.lo_den = den;
                self.lo_open = open;
            }
            Ordering::Equal => self.lo_open |= open,
            Ordering::Less => {}
        }
    }

    fn tighten_hi(&mut self, num: BigInt, den: BigInt, open: bool) {
        match cmp_proj_big(&num, &den, &self.hi_num, &self.hi_den) {
            Ordering::Less => {
                self.hi_num = num;
                self.hi_den = den;
                self.hi_open = open;
            }
            Ordering::Equal => self.hi_open |= open,
            Ordering::Greater => {}
        }
    }

    fn refresh_nonzero_empty(&mut self) {
        if self.nonzero_empty {
            return;
        }
        match cmp_proj_big(&self.lo_num, &self.lo_den, &self.hi_num, &self.hi_den) {
            Ordering::Greater => self.nonzero_empty = true,
            Ordering::Equal => {
                if self.lo_open || self.hi_open {
                    self.nonzero_empty = true;
                }
            }
            Ordering::Less => {}
        }
    }

    pub(crate) fn cut(&mut self, a: &BigInt, b: &BigInt, strict: bool) -> bool {
        if strict {
            self.has_strict = true;
        }
        if self.nonzero_empty {
            return !self.has_strict;
        }
        let (az, bz) = (a.is_zero(), b.is_zero());
        if az && bz {
            if strict {
                self.nonzero_empty = true;
            }
        } else if !a.is_negative() && !b.is_negative() {
            if strict {
                if a.is_positive() && bz {
                    self.tighten_lo(BigInt::zero(), BigInt::from(1u8), true);
                } else if az && b.is_positive() {
                    self.tighten_hi(BigInt::from(1u8), BigInt::zero(), true);
                }
            }
        } else if !a.is_positive() && !b.is_positive() {
            if strict || (a.is_negative() && b.is_negative()) {
                self.nonzero_empty = true;
            } else if a.is_negative() {
                self.tighten_hi(BigInt::zero(), BigInt::from(1u8), false);
            } else {
                self.tighten_lo(BigInt::from(1u8), BigInt::zero(), false);
            }
        } else if a.is_positive() {
            self.tighten_lo(-b, a.clone(), strict);
        } else {
            self.tighten_hi(b.clone(), -a, strict);
        }
        self.refresh_nonzero_empty();
        self.is_feasible()
    }

    pub(crate) fn classify(&self, c0: &BigInt, c1: &BigInt) -> MixedSign {
        if !self.is_feasible() || self.nonzero_empty || (c0.is_zero() && c1.is_zero()) {
            return MixedSign::Zero;
        }
        if c0.is_positive() && c1.is_positive() {
            return if self.has_strict {
                MixedSign::Pos
            } else {
                MixedSign::NonNeg
            };
        }
        if c0.is_negative() && c1.is_negative() {
            return if self.has_strict {
                MixedSign::Neg
            } else {
                MixedSign::NonPos
            };
        }
        let (r_num, r_den, increasing) = if c0.is_positive() && c1.is_zero() {
            (BigInt::zero(), BigInt::from(1u8), true)
        } else if c0.is_negative() && c1.is_zero() {
            (BigInt::zero(), BigInt::from(1u8), false)
        } else if c0.is_zero() && c1.is_positive() {
            (BigInt::from(1u8), BigInt::zero(), false)
        } else if c0.is_zero() && c1.is_negative() {
            (BigInt::from(1u8), BigInt::zero(), true)
        } else if c0.is_positive() {
            (-c1, c0.clone(), true)
        } else {
            (c1.clone(), -c0, false)
        };

        let ord_lo = cmp_proj_big(&r_num, &r_den, &self.lo_num, &self.lo_den);
        let ord_hi = cmp_proj_big(&r_num, &r_den, &self.hi_num, &self.hi_den);
        let has_gt = ord_hi == Ordering::Less;
        let has_lt = ord_lo == Ordering::Greater;
        let has_eq = (ord_lo == Ordering::Greater || (ord_lo == Ordering::Equal && !self.lo_open))
            && (ord_hi == Ordering::Less || (ord_hi == Ordering::Equal && !self.hi_open));

        let (can_pos, can_neg) = if increasing {
            (has_gt, has_lt)
        } else {
            (has_lt, has_gt)
        };
        let can_zero = !self.has_strict || has_eq;
        match (can_neg, can_zero, can_pos) {
            (true, _, true) => MixedSign::Unknown,
            (false, _, false) => MixedSign::Zero,
            (false, true, true) => MixedSign::NonNeg,
            (false, false, true) => MixedSign::Pos,
            (true, true, false) => MixedSign::NonPos,
            (true, false, false) => MixedSign::Neg,
        }
    }

    pub(crate) fn to_dd_big(&self) -> MixedDdBig {
        let mut rays = Vec::new();
        let mut strict_mask = ZeroSet::empty(1);
        if self.is_feasible() && !self.nonzero_empty {
            let mut r_lo = vec![self.lo_num.clone(), self.lo_den.clone()];
            let mut r_hi = vec![self.hi_num.clone(), self.hi_den.clone()];
            crate::arith::normalize_big_vec(&mut r_lo);
            crate::arith::normalize_big_vec(&mut r_hi);
            if r_lo == r_hi {
                rays.push(MixedRayBig {
                    coords: r_lo,
                    zeros: ZeroSet::empty(1),
                });
            } else {
                let mut z0 = ZeroSet::empty(1);
                let mut z1 = ZeroSet::empty(1);
                if self.lo_open {
                    z0.set(0);
                    strict_mask.set(0);
                }
                if self.hi_open {
                    z1.set(1);
                    strict_mask.set(1);
                }
                rays.push(MixedRayBig {
                    coords: r_lo,
                    zeros: z0,
                });
                rays.push(MixedRayBig {
                    coords: r_hi,
                    zeros: z1,
                });
            }
        }
        MixedDdBig {
            cone_dim: rays.len(),
            num_hyperplanes: 2,
            has_strict: self.has_strict,
            strict_mask,
            rays,
        }
    }
}

// ============================================================================
// dim == 3 exact mixed 2-simplex polygon clipper (zero heap, O(|V|) per cut!)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub(crate) struct Poly3Vert {
    pub(crate) coords: [i128; 3],
    pub(crate) zeros: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Poly3Abort {
    Overflow,
    TooManyHyperplanes,
}

#[derive(Clone, Debug)]
pub(crate) struct MixedPoly3I128 {
    pub(crate) verts: SmallVec<[Poly3Vert; 16]>,
    pub(crate) num_hyperplanes: usize,
    pub(crate) has_strict: bool,
    pub(crate) strict_mask: u64,
}

impl MixedPoly3I128 {
    pub(crate) fn nonneg_orthant(pos0: bool, pos1: bool, pos2: bool) -> Self {
        let mut strict_mask = 0u64;
        if pos0 {
            strict_mask |= 1 << 0;
        }
        if pos1 {
            strict_mask |= 1 << 1;
        }
        if pos2 {
            strict_mask |= 1 << 2;
        }
        let mut verts = SmallVec::new();
        verts.push(Poly3Vert {
            coords: [1, 0, 0],
            zeros: (1 << 1) | (1 << 2),
        });
        verts.push(Poly3Vert {
            coords: [0, 1, 0],
            zeros: (1 << 0) | (1 << 2),
        });
        verts.push(Poly3Vert {
            coords: [0, 0, 1],
            zeros: (1 << 0) | (1 << 1),
        });
        Self {
            verts,
            num_hyperplanes: 3,
            has_strict: strict_mask != 0,
            strict_mask,
        }
    }

    #[inline]
    pub(crate) fn is_feasible(&self) -> bool {
        if !self.has_strict {
            return true;
        }
        if self.verts.is_empty() {
            return false;
        }
        let mut common = self.verts[0].zeros;
        for v in &self.verts[1..] {
            common &= v.zeros;
            if (common & self.strict_mask) == 0 {
                return true;
            }
        }
        (common & self.strict_mask) == 0
    }

    #[inline]
    pub(crate) fn subset_satisfies_strict(&self, indices: &[usize]) -> bool {
        if !self.has_strict {
            return true;
        }
        if indices.is_empty() {
            return false;
        }
        let mut common = self.verts[indices[0]].zeros;
        for &idx in &indices[1..] {
            common &= self.verts[idx].zeros;
            if (common & self.strict_mask) == 0 {
                return true;
            }
        }
        (common & self.strict_mask) == 0
    }

    pub(crate) fn cut(&mut self, h: [i128; 3], strict: bool) -> Result<bool, Poly3Abort> {
        if self.verts.is_empty() {
            if strict {
                self.has_strict = true;
                return Ok(false);
            }
            return Ok(!self.has_strict);
        }

        let m = self.verts.len();
        let mut signs: SmallVec<[i128; 16]> = SmallVec::with_capacity(m);
        let mut has_pos = false;
        let mut has_neg = false;
        let mut has_zero = false;
        for v in &self.verts {
            let s = checked_dot_i128(&h, &v.coords).ok_or(Poly3Abort::Overflow)?;
            if s > 0 {
                has_pos = true;
            } else if s < 0 {
                has_neg = true;
            } else {
                has_zero = true;
            }
            signs.push(s);
        }

        if strict {
            self.has_strict = true;
            if !has_pos {
                self.verts.clear();
                return Ok(false);
            }
        } else if !has_pos && !has_zero {
            self.verts.clear();
            return Ok(!self.has_strict);
        }

        if !has_neg {
            if has_zero {
                if self.num_hyperplanes >= 64 {
                    return Err(Poly3Abort::TooManyHyperplanes);
                }
                let bit = 1u64 << self.num_hyperplanes;
                for (i, &s) in signs.iter().enumerate() {
                    if s == 0 {
                        self.verts[i].zeros |= bit;
                    }
                }
                if strict {
                    self.strict_mask |= bit;
                }
                self.num_hyperplanes += 1;
            }
            return Ok(self.is_feasible());
        }

        if self.num_hyperplanes >= 64 {
            return Err(Poly3Abort::TooManyHyperplanes);
        }
        let bit = 1u64 << self.num_hyperplanes;

        if !has_pos {
            // Non-strict cut keeping only zero-valued vertices (drops dimension to 2, 1, or 0).
            let mut next: SmallVec<[Poly3Vert; 16]> = SmallVec::new();
            for (i, &s) in signs.iter().enumerate() {
                if s == 0 {
                    let mut v = self.verts[i];
                    v.zeros |= bit;
                    next.push(v);
                }
            }
            self.verts = next;
            self.num_hyperplanes += 1;
            return Ok(self.is_feasible());
        }

        // Both pos and neg non-empty!
        let mut next: SmallVec<[Poly3Vert; 16]> = SmallVec::with_capacity(m + 2);
        if m == 2 {
            // Segment [v0, v1]: keep the positive endpoint + exact intersection point.
            let (pi, ni) = if signs[0] > 0 { (0, 1) } else { (1, 0) };
            let mut edge = [0i128; 3];
            let neg_sn = signs[ni].checked_neg().ok_or(Poly3Abort::Overflow)?;
            checked_combine_pos_i128(
                signs[pi],
                &self.verts[ni].coords,
                neg_sn,
                &self.verts[pi].coords,
                &mut edge,
            )
            .ok_or(Poly3Abort::Overflow)?;
            let edge_zeros = (self.verts[0].zeros & self.verts[1].zeros) | bit;
            next.push(self.verts[pi]);
            next.push(Poly3Vert {
                coords: edge,
                zeros: edge_zeros,
            });
        } else {
            // Cyclic Sutherland–Hodgman clipping on the 2-simplex polygon (m >= 3).
            for i in 0..m {
                let j = if i + 1 == m { 0 } else { i + 1 };
                let si = signs[i];
                let sj = signs[j];
                if si > 0 {
                    next.push(self.verts[i]);
                } else if si == 0 {
                    let mut v = self.verts[i];
                    v.zeros |= bit;
                    next.push(v);
                }
                if si > 0 && sj < 0 {
                    let mut edge = [0i128; 3];
                    let neg_sj = sj.checked_neg().ok_or(Poly3Abort::Overflow)?;
                    checked_combine_pos_i128(
                        si,
                        &self.verts[j].coords,
                        neg_sj,
                        &self.verts[i].coords,
                        &mut edge,
                    )
                    .ok_or(Poly3Abort::Overflow)?;
                    let edge_zeros = (self.verts[i].zeros & self.verts[j].zeros) | bit;
                    next.push(Poly3Vert {
                        coords: edge,
                        zeros: edge_zeros,
                    });
                } else if si < 0 && sj > 0 {
                    let mut edge = [0i128; 3];
                    let neg_si = si.checked_neg().ok_or(Poly3Abort::Overflow)?;
                    checked_combine_pos_i128(
                        sj,
                        &self.verts[i].coords,
                        neg_si,
                        &self.verts[j].coords,
                        &mut edge,
                    )
                    .ok_or(Poly3Abort::Overflow)?;
                    let edge_zeros = (self.verts[i].zeros & self.verts[j].zeros) | bit;
                    next.push(Poly3Vert {
                        coords: edge,
                        zeros: edge_zeros,
                    });
                }
            }
        }
        self.verts = next;
        self.num_hyperplanes += 1;
        if strict {
            self.strict_mask |= bit;
        }
        Ok(self.is_feasible())
    }

    pub(crate) fn classify(&self, expr: [i128; 3]) -> Result<MixedSign, Poly3Abort> {
        if self.verts.is_empty() {
            return Ok(MixedSign::Zero);
        }
        let mut has_pos = false;
        let mut has_neg = false;
        let mut any_zero = false;
        let mut zero_common = u64::MAX;
        for v in &self.verts {
            let s = checked_dot_i128(&expr, &v.coords).ok_or(Poly3Abort::Overflow)?;
            if s > 0 {
                has_pos = true;
            } else if s < 0 {
                has_neg = true;
            } else {
                any_zero = true;
                zero_common &= v.zeros;
            }
            if has_pos && has_neg {
                return Ok(MixedSign::Unknown);
            }
        }
        if !has_pos && !has_neg {
            return Ok(MixedSign::Zero);
        }
        let can_zero = !self.has_strict || (any_zero && (zero_common & self.strict_mask) == 0);
        if has_pos {
            Ok(if can_zero {
                MixedSign::NonNeg
            } else {
                MixedSign::Pos
            })
        } else {
            Ok(if can_zero {
                MixedSign::NonPos
            } else {
                MixedSign::Neg
            })
        }
    }

    pub(crate) fn to_dd_i128(&self) -> MixedDdI128 {
        let nwords = ((self.num_hyperplanes.max(1) - 1) >> 6) + 1;
        let mask_to_zs = |bits: u64| -> ZeroSet {
            let mut zs = ZeroSet::empty(nwords);
            let mut b = bits;
            while b != 0 {
                let tz = b.trailing_zeros() as usize;
                zs.set(tz);
                b &= b - 1;
            }
            zs
        };
        MixedDdI128 {
            dim: 3,
            cone_dim: self.verts.len().min(3),
            num_hyperplanes: self.num_hyperplanes,
            has_strict: self.has_strict,
            strict_mask: mask_to_zs(self.strict_mask),
            rays: self
                .verts
                .iter()
                .map(|v| MixedRayI128 {
                    coords: SmallVec::from_slice(&v.coords),
                    zeros: mask_to_zs(v.zeros),
                })
                .collect(),
        }
    }

    pub(crate) fn to_dd_big(&self) -> MixedDdBig {
        self.to_dd_i128().to_big()
    }
}
