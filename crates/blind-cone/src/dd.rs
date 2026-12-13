//! Incremental homogeneous Double Description (Motzkin–Burger / Fukuda–Prodon)
//! for pointed cones in `R^d_{>= 0}`.
//!
//! Features:
//! - `i128` fast lane with zero-allocation bitsets (`ZeroSet`: inline up to 128 facets).
//! - Exact combinatorial adjacency test (Fukuda–Prodon Prop. 7) + cardinality pre-filter.
//! - Automatic promotion to `BigInt` on `i128` overflow.
//! - Shared-cut `split_ternary` producing `(LT, EQ, GT)` child cones in a single DD pass.

use num_bigint::BigInt;
use num_traits::Signed;
use smallvec::SmallVec;

use crate::arith::{
    checked_combine_pos_i128, checked_dot_i128, combine_pos_big, dot_big,
};
use crate::{Branch, SignPossibilities};

/// Compact bitset of active (zero-valued) hyperplane indices for a ray.
/// Inline up to 128 hyperplanes; transparently spills to heap beyond 128.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroSet {
    words: SmallVec<[u64; 2]>,
}

impl ZeroSet {
    #[inline]
    pub fn empty(num_words: usize) -> Self {
        let mut words = SmallVec::with_capacity(num_words);
        words.resize(num_words, 0);
        Self { words }
    }

    #[inline]
    pub fn ensure_bit_capacity(&mut self, bit: usize) {
        let needed = (bit >> 6) + 1;
        if self.words.len() < needed {
            self.words.resize(needed, 0);
        }
    }

    #[inline]
    pub fn set(&mut self, bit: usize) {
        self.ensure_bit_capacity(bit);
        self.words[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline]
    pub fn intersect(a: &Self, b: &Self) -> Self {
        let len = a.words.len().min(b.words.len());
        let mut words = SmallVec::with_capacity(len);
        for i in 0..len {
            words.push(a.words[i] & b.words[i]);
        }
        Self { words }
    }

    #[inline]
    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Returns `true` iff every bit set in `self` is also set in `other` (`self ⊆ other`).
    #[inline]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        let olen = other.words.len();
        for (i, &w) in self.words.iter().enumerate() {
            let ow = if i < olen { other.words[i] } else { 0 };
            if (w & ow) != w {
                return false;
            }
        }
        true
    }

    /// Bitwise AND in place: `self &= other`.
    #[inline]
    pub fn intersect_assign(&mut self, other: &Self) {
        let olen = other.words.len();
        for (i, w) in self.words.iter_mut().enumerate() {
            let ow = if i < olen { other.words[i] } else { 0 };
            *w &= ow;
        }
    }

    #[inline]
    pub fn intersects(&self, other: &Self) -> bool {
        let len = self.words.len().min(other.words.len());
        for i in 0..len {
            if (self.words[i] & other.words[i]) != 0 {
                return true;
            }
        }
        false
    }
}

/// Reason a fast `i128` DD step could not complete in place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DdAbort {
    /// Intermediate integer overflowed `i128`; promote to `BigInt` DD.
    Overflow,
    /// Ray count exceeded `max_rays`; caller should fall back to exact Simplex.
    RayLimitExceeded,
}

#[derive(Clone, Debug)]
struct RayI128 {
    coords: SmallVec<[i128; 8]>,
    zeros: ZeroSet,
}

#[derive(Clone, Debug)]
struct RayBig {
    coords: Vec<BigInt>,
    zeros: ZeroSet,
}

/// Incremental pointed cone in `R^d_{>= 0}` using `i128` coordinates.
#[derive(Clone, Debug)]
pub struct DdConeI128 {
    dim: usize,
    cone_dim: usize,
    num_hyperplanes: usize,
    strict_mask: ZeroSet,
    rays: Vec<RayI128>,
    empty: bool,
}

impl DdConeI128 {
    pub fn positive_orthant(dim: usize) -> Self {
        if dim == 0 {
            return Self {
                dim: 0,
                cone_dim: 0,
                num_hyperplanes: 0,
                strict_mask: ZeroSet::empty(1),
                rays: Vec::new(),
                empty: true,
            };
        }
        let nwords = ((dim - 1) >> 6) + 1;
        let mut strict_mask = ZeroSet::empty(nwords);
        for i in 0..dim {
            strict_mask.set(i);
        }
        let mut rays = Vec::with_capacity(dim);
        for i in 0..dim {
            let mut coords: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
            coords.resize(dim, 0);
            coords[i] = 1;
            let mut zeros = ZeroSet::empty(nwords);
            for j in 0..dim {
                if j != i {
                    zeros.set(j);
                }
            }
            rays.push(RayI128 { coords, zeros });
        }
        Self {
            dim,
            cone_dim: dim,
            num_hyperplanes: dim,
            strict_mask,
            rays,
            empty: false,
        }
    }

    pub fn empty_cone(dim: usize) -> Self {
        Self {
            dim,
            cone_dim: 0,
            num_hyperplanes: dim,
            strict_mask: ZeroSet::empty(1),
            rays: Vec::new(),
            empty: true,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.dim
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.empty || self.rays.is_empty()
    }

    #[inline]
    pub fn num_rays(&self) -> usize {
        self.rays.len()
    }

    /// Return the primitive extreme rays as slices of `i128`.
    pub fn rays_i128(&self) -> Vec<Vec<i128>> {
        self.rays.iter().map(|r| r.coords.to_vec()).collect()
    }

    /// Exact check that the strict relative interior `S` is non-empty:
    /// no strict hyperplane vanishes on every ray.
    #[inline]
    fn strict_interior_nonempty(&self) -> bool {
        if self.rays.is_empty() {
            return false;
        }
        let mut common = self.rays[0].zeros.clone();
        for r in &self.rays[1..] {
            common.intersect_assign(&r.zeros);
            if !common.intersects(&self.strict_mask) {
                return true;
            }
        }
        !common.intersects(&self.strict_mask)
    }

    /// Query sign possibilities of `delta · x` on the strict relative interior.
    /// Returns `Err(DdAbort::Overflow)` on `i128` dot overflow.
    pub fn query_sign(&self, delta: &[i128]) -> Result<SignPossibilities, DdAbort> {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            return Ok(SignPossibilities::EMPTY);
        }
        let mut has_pos = false;
        let mut has_neg = false;
        for r in &self.rays {
            let s = checked_dot_i128(delta, &r.coords).ok_or(DdAbort::Overflow)?;
            if s > 0 {
                has_pos = true;
            } else if s < 0 {
                has_neg = true;
            }
            if has_pos && has_neg {
                return Ok(SignPossibilities::ALL);
            }
        }
        Ok(match (has_neg, has_pos) {
            (true, true) => SignPossibilities::ALL,
            (true, false) => SignPossibilities::ONLY_LT,
            (false, true) => SignPossibilities::ONLY_GT,
            (false, false) => SignPossibilities::ONLY_EQ,
        })
    }

    /// Compute the new boundary rays on `h · x == 0` from adjacent `(pos, neg)` pairs.
    fn compute_boundary_rays(
        &self,
        signs: &[i128],
        pos_idx: &[usize],
        neg_idx: &[usize],
        h_idx: usize,
        max_rays: usize,
        base_keep_count: usize,
    ) -> Result<Vec<RayI128>, DdAbort> {
        let min_common = self.cone_dim.saturating_sub(2);
        let mut new_rays: Vec<RayI128> = Vec::new();
        let mut scratch: SmallVec<[i128; 8]> = SmallVec::with_capacity(self.dim);
        scratch.resize(self.dim, 0);

        for &i in pos_idx {
            let ri = &self.rays[i];
            let si = signs[i];
            for &j in neg_idx {
                let rj = &self.rays[j];
                let mut common = ZeroSet::intersect(&ri.zeros, &rj.zeros);
                if common.count_ones() < min_common {
                    continue;
                }
                // Exact Fukuda–Prodon combinatorial adjacency test:
                // adjacent iff no third ray k != i, j has common ⊆ Z_k.
                let mut adjacent = true;
                for (k, rk) in self.rays.iter().enumerate() {
                    if k == i || k == j {
                        continue;
                    }
                    if common.is_subset_of(&rk.zeros) {
                        adjacent = false;
                        break;
                    }
                }
                if !adjacent {
                    continue;
                }
                if base_keep_count + new_rays.len() >= max_rays {
                    return Err(DdAbort::RayLimitExceeded);
                }
                let neg_sj = signs[j].checked_neg().ok_or(DdAbort::Overflow)?;
                checked_combine_pos_i128(si, &rj.coords, neg_sj, &ri.coords, &mut scratch)
                    .ok_or(DdAbort::Overflow)?;
                common.set(h_idx);
                new_rays.push(RayI128 {
                    coords: scratch.clone(),
                    zeros: common,
                });
            }
        }
        Ok(new_rays)
    }

    /// Intersect this cone in place with a single homogeneous constraint `(delta, branch)`.
    pub fn intersect_in_place(
        &mut self,
        delta: &[i128],
        branch: Branch,
        max_rays: usize,
    ) -> Result<(), DdAbort> {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            return Ok(());
        }

        let m = self.rays.len();
        let mut signs: SmallVec<[i128; 32]> = SmallVec::with_capacity(m);
        let mut pos_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut neg_idx: SmallVec<[usize; 32]> = SmallVec::new();

        for (idx, r) in self.rays.iter().enumerate() {
            let s = checked_dot_i128(delta, &r.coords).ok_or(DdAbort::Overflow)?;
            signs.push(s);
            if s > 0 {
                pos_idx.push(idx);
            } else if s < 0 {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
        }

        match branch {
            Branch::Gt => {
                if pos_idx.is_empty() {
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                if neg_idx.is_empty() {
                    // Redundant on the closed cone, but record zeros on R^0 if any.
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.rays[zi].zeros.set(h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = pos_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &pi in &pos_idx {
                    next_rays.push(self.rays[pi].clone());
                }
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
            Branch::Lt => {
                if neg_idx.is_empty() {
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                if pos_idx.is_empty() {
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.rays[zi].zeros.set(h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = neg_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &ni in &neg_idx {
                    next_rays.push(self.rays[ni].clone());
                }
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
            Branch::Eq => {
                if pos_idx.is_empty() && neg_idx.is_empty() {
                    // Already satisfied identically on the entire cone.
                    return Ok(());
                }
                if pos_idx.is_empty() || neg_idx.is_empty() {
                    // Only touches a proper boundary face => misses strict relative interior.
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.cone_dim = self.cone_dim.saturating_sub(1);
                // NOTE: h_idx is NOT added to strict_mask because this is an equality.
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
        }
    }

    /// Split this cone into `(cone_lt, cone_eq, cone_gt)` in ONE shared DD pass!
    /// Reuses the boundary rays on `delta · x == 0` across all three child cones.
    pub fn split_ternary(
        &self,
        delta: &[i128],
        max_rays: usize,
    ) -> Result<(Self, Self, Self), DdAbort> {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            let e = Self::empty_cone(self.dim);
            return Ok((e.clone(), e.clone(), e));
        }

        let m = self.rays.len();
        let mut signs: SmallVec<[i128; 32]> = SmallVec::with_capacity(m);
        let mut pos_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut neg_idx: SmallVec<[usize; 32]> = SmallVec::new();

        for (idx, r) in self.rays.iter().enumerate() {
            let s = checked_dot_i128(delta, &r.coords).ok_or(DdAbort::Overflow)?;
            signs.push(s);
            if s > 0 {
                pos_idx.push(idx);
            } else if s < 0 {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
        }

        if pos_idx.is_empty() && neg_idx.is_empty() {
            return Ok((
                Self::empty_cone(self.dim),
                self.clone(),
                Self::empty_cone(self.dim),
            ));
        }
        if pos_idx.is_empty() {
            let mut lt = self.clone();
            if !zero_idx.is_empty() {
                let h_idx = lt.num_hyperplanes;
                lt.num_hyperplanes += 1;
                lt.strict_mask.set(h_idx);
                for &zi in &zero_idx {
                    lt.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok((lt, Self::empty_cone(self.dim), Self::empty_cone(self.dim)));
        }
        if neg_idx.is_empty() {
            let mut gt = self.clone();
            if !zero_idx.is_empty() {
                let h_idx = gt.num_hyperplanes;
                gt.num_hyperplanes += 1;
                gt.strict_mask.set(h_idx);
                for &zi in &zero_idx {
                    gt.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok((Self::empty_cone(self.dim), Self::empty_cone(self.dim), gt));
        }

        // Both pos and neg non-empty: compute boundary rays ONCE and share across all 3 children.
        let h_idx = self.num_hyperplanes;
        let max_keep = pos_idx.len().max(neg_idx.len()) + zero_idx.len();
        let new_rays = self.compute_boundary_rays(
            &signs,
            &pos_idx,
            &neg_idx,
            h_idx,
            max_rays,
            max_keep,
        )?;

        let mut zero_rays: Vec<RayI128> = Vec::with_capacity(zero_idx.len());
        for &zi in &zero_idx {
            let mut r = self.rays[zi].clone();
            r.zeros.set(h_idx);
            zero_rays.push(r);
        }

        let mut strict_child = self.strict_mask.clone();
        strict_child.set(h_idx);

        // LT child
        let mut lt_rays = Vec::with_capacity(neg_idx.len() + zero_rays.len() + new_rays.len());
        for &ni in &neg_idx {
            lt_rays.push(self.rays[ni].clone());
        }
        lt_rays.extend(zero_rays.iter().cloned());
        lt_rays.extend(new_rays.iter().cloned());
        let mut cone_lt = Self {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: h_idx + 1,
            strict_mask: strict_child.clone(),
            rays: lt_rays,
            empty: false,
        };
        if !cone_lt.strict_interior_nonempty() {
            cone_lt.rays.clear();
            cone_lt.empty = true;
        }

        // EQ child
        let mut eq_rays = Vec::with_capacity(zero_rays.len() + new_rays.len());
        eq_rays.extend(zero_rays.iter().cloned());
        eq_rays.extend(new_rays.iter().cloned());
        let mut cone_eq = Self {
            dim: self.dim,
            cone_dim: self.cone_dim.saturating_sub(1),
            num_hyperplanes: h_idx + 1,
            strict_mask: self.strict_mask.clone(),
            rays: eq_rays,
            empty: false,
        };
        if !cone_eq.strict_interior_nonempty() {
            cone_eq.rays.clear();
            cone_eq.empty = true;
        }

        // GT child
        let mut gt_rays = Vec::with_capacity(pos_idx.len() + zero_rays.len() + new_rays.len());
        for &pi in &pos_idx {
            gt_rays.push(self.rays[pi].clone());
        }
        gt_rays.extend(zero_rays);
        gt_rays.extend(new_rays);
        let mut cone_gt = Self {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: h_idx + 1,
            strict_mask: strict_child,
            rays: gt_rays,
            empty: false,
        };
        if !cone_gt.strict_interior_nonempty() {
            cone_gt.rays.clear();
            cone_gt.empty = true;
        }

        Ok((cone_lt, cone_eq, cone_gt))
    }

    /// Promote this `i128` cone losslessly to `DdConeBig`.
    pub fn to_big(&self) -> DdConeBig {
        DdConeBig {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: self.num_hyperplanes,
            strict_mask: self.strict_mask.clone(),
            rays: self
                .rays
                .iter()
                .map(|r| RayBig {
                    coords: r.coords.iter().map(|&x| BigInt::from(x)).collect(),
                    zeros: r.zeros.clone(),
                })
                .collect(),
            empty: self.empty,
        }
    }
}

/// Exact `BigInt` Double Description pointed cone (promoted on `i128` overflow).
#[derive(Clone, Debug)]
pub struct DdConeBig {
    dim: usize,
    cone_dim: usize,
    num_hyperplanes: usize,
    strict_mask: ZeroSet,
    rays: Vec<RayBig>,
    empty: bool,
}

impl DdConeBig {
    pub fn positive_orthant(dim: usize) -> Self {
        DdConeI128::positive_orthant(dim).to_big()
    }

    pub fn empty_cone(dim: usize) -> Self {
        DdConeI128::empty_cone(dim).to_big()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.empty || self.rays.is_empty()
    }

    #[inline]
    pub fn num_rays(&self) -> usize {
        self.rays.len()
    }

    pub fn rays_big(&self) -> Vec<Vec<BigInt>> {
        self.rays.iter().map(|r| r.coords.clone()).collect()
    }

    fn strict_interior_nonempty(&self) -> bool {
        if self.rays.is_empty() {
            return false;
        }
        let mut common = self.rays[0].zeros.clone();
        for r in &self.rays[1..] {
            common.intersect_assign(&r.zeros);
            if !common.intersects(&self.strict_mask) {
                return true;
            }
        }
        !common.intersects(&self.strict_mask)
    }

    pub fn query_sign(&self, delta: &[BigInt]) -> SignPossibilities {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            return SignPossibilities::EMPTY;
        }
        let mut has_pos = false;
        let mut has_neg = false;
        for r in &self.rays {
            let s = dot_big(delta, &r.coords);
            if s.is_positive() {
                has_pos = true;
            } else if s.is_negative() {
                has_neg = true;
            }
            if has_pos && has_neg {
                return SignPossibilities::ALL;
            }
        }
        match (has_neg, has_pos) {
            (true, true) => SignPossibilities::ALL,
            (true, false) => SignPossibilities::ONLY_LT,
            (false, true) => SignPossibilities::ONLY_GT,
            (false, false) => SignPossibilities::ONLY_EQ,
        }
    }

    fn compute_boundary_rays(
        &self,
        signs: &[BigInt],
        pos_idx: &[usize],
        neg_idx: &[usize],
        h_idx: usize,
        max_rays: usize,
        base_keep_count: usize,
    ) -> Result<Vec<RayBig>, DdAbort> {
        let min_common = self.cone_dim.saturating_sub(2);
        let mut new_rays: Vec<RayBig> = Vec::new();

        for &i in pos_idx {
            let ri = &self.rays[i];
            let si = &signs[i];
            for &j in neg_idx {
                let rj = &self.rays[j];
                let mut common = ZeroSet::intersect(&ri.zeros, &rj.zeros);
                if common.count_ones() < min_common {
                    continue;
                }
                let mut adjacent = true;
                for (k, rk) in self.rays.iter().enumerate() {
                    if k == i || k == j {
                        continue;
                    }
                    if common.is_subset_of(&rk.zeros) {
                        adjacent = false;
                        break;
                    }
                }
                if !adjacent {
                    continue;
                }
                if base_keep_count + new_rays.len() >= max_rays {
                    return Err(DdAbort::RayLimitExceeded);
                }
                let neg_sj = -&signs[j];
                let coords = combine_pos_big(si, &rj.coords, &neg_sj, &ri.coords);
                common.set(h_idx);
                new_rays.push(RayBig {
                    coords,
                    zeros: common,
                });
            }
        }
        Ok(new_rays)
    }

    pub fn intersect_in_place(
        &mut self,
        delta: &[BigInt],
        branch: Branch,
        max_rays: usize,
    ) -> Result<(), DdAbort> {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            return Ok(());
        }
        let m = self.rays.len();
        let mut signs: Vec<BigInt> = Vec::with_capacity(m);
        let mut pos_idx: Vec<usize> = Vec::new();
        let mut zero_idx: Vec<usize> = Vec::new();
        let mut neg_idx: Vec<usize> = Vec::new();
        for (idx, r) in self.rays.iter().enumerate() {
            let s = dot_big(delta, &r.coords);
            if s.is_positive() {
                pos_idx.push(idx);
            } else if s.is_negative() {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
            signs.push(s);
        }

        match branch {
            Branch::Gt => {
                if pos_idx.is_empty() {
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                if neg_idx.is_empty() {
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.rays[zi].zeros.set(h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = pos_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &pi in &pos_idx {
                    next_rays.push(self.rays[pi].clone());
                }
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
            Branch::Lt => {
                if neg_idx.is_empty() {
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                if pos_idx.is_empty() {
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.rays[zi].zeros.set(h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = neg_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &ni in &neg_idx {
                    next_rays.push(self.rays[ni].clone());
                }
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
            Branch::Eq => {
                if pos_idx.is_empty() && neg_idx.is_empty() {
                    return Ok(());
                }
                if pos_idx.is_empty() || neg_idx.is_empty() {
                    self.rays.clear();
                    self.empty = true;
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs,
                    &pos_idx,
                    &neg_idx,
                    h_idx,
                    max_rays,
                    keep_count,
                )?;
                let mut next_rays = Vec::with_capacity(keep_count + new_rays.len());
                for &zi in &zero_idx {
                    let mut r = self.rays[zi].clone();
                    r.zeros.set(h_idx);
                    next_rays.push(r);
                }
                next_rays.extend(new_rays);
                self.num_hyperplanes += 1;
                self.cone_dim = self.cone_dim.saturating_sub(1);
                self.rays = next_rays;
                if !self.strict_interior_nonempty() {
                    self.rays.clear();
                    self.empty = true;
                }
                Ok(())
            }
        }
    }

    pub fn split_ternary(
        &self,
        delta: &[BigInt],
        max_rays: usize,
    ) -> Result<(Self, Self, Self), DdAbort> {
        debug_assert_eq!(delta.len(), self.dim);
        if self.is_empty() {
            let e = Self::empty_cone(self.dim);
            return Ok((e.clone(), e.clone(), e));
        }

        let m = self.rays.len();
        let mut signs: Vec<BigInt> = Vec::with_capacity(m);
        let mut pos_idx: Vec<usize> = Vec::new();
        let mut zero_idx: Vec<usize> = Vec::new();
        let mut neg_idx: Vec<usize> = Vec::new();
        for (idx, r) in self.rays.iter().enumerate() {
            let s = dot_big(delta, &r.coords);
            if s.is_positive() {
                pos_idx.push(idx);
            } else if s.is_negative() {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
            signs.push(s);
        }

        if pos_idx.is_empty() && neg_idx.is_empty() {
            return Ok((
                Self::empty_cone(self.dim),
                self.clone(),
                Self::empty_cone(self.dim),
            ));
        }
        if pos_idx.is_empty() {
            let mut lt = self.clone();
            if !zero_idx.is_empty() {
                let h_idx = lt.num_hyperplanes;
                lt.num_hyperplanes += 1;
                lt.strict_mask.set(h_idx);
                for &zi in &zero_idx {
                    lt.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok((lt, Self::empty_cone(self.dim), Self::empty_cone(self.dim)));
        }
        if neg_idx.is_empty() {
            let mut gt = self.clone();
            if !zero_idx.is_empty() {
                let h_idx = gt.num_hyperplanes;
                gt.num_hyperplanes += 1;
                gt.strict_mask.set(h_idx);
                for &zi in &zero_idx {
                    gt.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok((Self::empty_cone(self.dim), Self::empty_cone(self.dim), gt));
        }

        let h_idx = self.num_hyperplanes;
        let max_keep = pos_idx.len().max(neg_idx.len()) + zero_idx.len();
        let new_rays = self.compute_boundary_rays(
            &signs,
            &pos_idx,
            &neg_idx,
            h_idx,
            max_rays,
            max_keep,
        )?;

        let mut zero_rays: Vec<RayBig> = Vec::with_capacity(zero_idx.len());
        for &zi in &zero_idx {
            let mut r = self.rays[zi].clone();
            r.zeros.set(h_idx);
            zero_rays.push(r);
        }

        let mut strict_child = self.strict_mask.clone();
        strict_child.set(h_idx);

        let mut lt_rays = Vec::with_capacity(neg_idx.len() + zero_rays.len() + new_rays.len());
        for &ni in &neg_idx {
            lt_rays.push(self.rays[ni].clone());
        }
        lt_rays.extend(zero_rays.iter().cloned());
        lt_rays.extend(new_rays.iter().cloned());
        let mut cone_lt = Self {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: h_idx + 1,
            strict_mask: strict_child.clone(),
            rays: lt_rays,
            empty: false,
        };
        if !cone_lt.strict_interior_nonempty() {
            cone_lt.rays.clear();
            cone_lt.empty = true;
        }

        let mut eq_rays = Vec::with_capacity(zero_rays.len() + new_rays.len());
        eq_rays.extend(zero_rays.iter().cloned());
        eq_rays.extend(new_rays.iter().cloned());
        let mut cone_eq = Self {
            dim: self.dim,
            cone_dim: self.cone_dim.saturating_sub(1),
            num_hyperplanes: h_idx + 1,
            strict_mask: self.strict_mask.clone(),
            rays: eq_rays,
            empty: false,
        };
        if !cone_eq.strict_interior_nonempty() {
            cone_eq.rays.clear();
            cone_eq.empty = true;
        }

        let mut gt_rays = Vec::with_capacity(pos_idx.len() + zero_rays.len() + new_rays.len());
        for &pi in &pos_idx {
            gt_rays.push(self.rays[pi].clone());
        }
        gt_rays.extend(zero_rays);
        gt_rays.extend(new_rays);
        let mut cone_gt = Self {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: h_idx + 1,
            strict_mask: strict_child,
            rays: gt_rays,
            empty: false,
        };
        if !cone_gt.strict_interior_nonempty() {
            cone_gt.rays.clear();
            cone_gt.empty = true;
        }

        Ok((cone_lt, cone_eq, cone_gt))
    }
}
