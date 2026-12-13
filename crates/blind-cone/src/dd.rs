//! Incremental homogeneous Double Description (Motzkin–Burger / Fukuda–Prodon)
//! for pointed cones in `R^d_{>= 0}`.
//!
//! Features:
//! - `i128` fast lane with flat Structure-of-Arrays (SoA) inline ray storage and
//!   zero-allocation bitsets (`ZeroSet`: inline up to 128 facets; `u64` fast path for `<= 64`).
//! - Exact combinatorial adjacency test (Fukuda–Prodon Prop. 7) + cardinality pre-filter.
//! - Automatic promotion to `BigInt` on `i128` overflow.
//! - Shared-cut `split_ternary` producing `(LT, EQ, GT)` child cones in a single DD pass.

use num_bigint::BigInt;
use smallvec::SmallVec;

use crate::arith::{checked_combine_pos_i128, checked_dot_i128};
pub use crate::dd_big::DdConeBig;
use crate::dd_big::RayBig;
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
        if a.words.len() == 1 && b.words.len() == 1 {
            let mut words = SmallVec::new();
            words.push(a.words[0] & b.words[0]);
            return Self { words };
        }
        let len = a.words.len().min(b.words.len());
        let mut words = SmallVec::with_capacity(len);
        for i in 0..len {
            words.push(a.words[i] & b.words[i]);
        }
        Self { words }
    }

    #[inline]
    pub fn count_ones(&self) -> usize {
        if self.words.len() == 1 {
            return self.words[0].count_ones() as usize;
        }
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Returns `true` iff every bit set in `self` is also set in `other` (`self ⊆ other`).
    #[inline]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if self.words.len() == 1 && other.words.len() == 1 {
            let w = self.words[0];
            return (w & other.words[0]) == w;
        }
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
        if self.words.len() == 1 && other.words.len() == 1 {
            self.words[0] &= other.words[0];
            return;
        }
        let olen = other.words.len();
        for (i, w) in self.words.iter_mut().enumerate() {
            let ow = if i < olen { other.words[i] } else { 0 };
            *w &= ow;
        }
    }

    #[inline]
    pub fn intersects(&self, other: &Self) -> bool {
        if self.words.len() == 1 && other.words.len() == 1 {
            return (self.words[0] & other.words[0]) != 0;
        }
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

/// Stack-first flat buffer of newly computed boundary rays on `h · x == 0`.
struct BoundaryRays {
    coords: SmallVec<[i128; 64]>,
    zeros_lo: SmallVec<[u64; 16]>,
    zeros_hi: Vec<SmallVec<[u64; 2]>>,
}

/// Incremental pointed cone in `R^d_{>= 0}` using flat SoA `i128` ray coordinates.
#[derive(Clone, Debug)]
pub struct DdConeI128 {
    dim: usize,
    cone_dim: usize,
    num_hyperplanes: usize,
    strict_mask: ZeroSet,
    /// Contiguous ray coordinates: ray `r` occupies `ray_coords[r * dim .. (r + 1) * dim]`.
    /// Inline for up to 32 `i128`s (e.g., 8 rays in 4D, 6 in 5D, 5 in 6D).
    ray_coords: SmallVec<[i128; 32]>,
    /// Low 64 active-hyperplane bits per ray (one `u64` per ray; contiguous for L1 adjacency scan).
    ray_zeros_lo: SmallVec<[u64; 8]>,
    /// Overflow active-hyperplane words (`bit >= 64`); kept empty unless `num_hyperplanes > 64`.
    ray_zeros_hi: Vec<SmallVec<[u64; 2]>>,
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
                ray_coords: SmallVec::new(),
                ray_zeros_lo: SmallVec::new(),
                ray_zeros_hi: Vec::new(),
                empty: true,
            };
        }
        let nwords = ((dim - 1) >> 6) + 1;
        let mut strict_mask = ZeroSet::empty(nwords);
        for i in 0..dim {
            strict_mask.set(i);
        }
        let mut ray_coords: SmallVec<[i128; 32]> = SmallVec::with_capacity(dim * dim);
        ray_coords.resize(dim * dim, 0);
        let mut ray_zeros_lo: SmallVec<[u64; 8]> = SmallVec::with_capacity(dim);
        let mut ray_zeros_hi: Vec<SmallVec<[u64; 2]>> = if dim > 64 {
            Vec::with_capacity(dim)
        } else {
            Vec::new()
        };
        if dim <= 64 {
            let all_bits = if dim == 64 { !0u64 } else { (1u64 << dim) - 1 };
            for i in 0..dim {
                ray_coords[i * dim + i] = 1;
                ray_zeros_lo.push(all_bits & !(1u64 << i));
            }
        } else {
            let hi_words = nwords - 1;
            for i in 0..dim {
                ray_coords[i * dim + i] = 1;
                let lo = if i < 64 { !(1u64 << i) } else { !0u64 };
                ray_zeros_lo.push(lo);
                let mut hi: SmallVec<[u64; 2]> = SmallVec::with_capacity(hi_words);
                for w in 0..hi_words {
                    let base = (w + 1) * 64;
                    let rem = dim - base;
                    let mut mask = if rem >= 64 { !0u64 } else { (1u64 << rem) - 1 };
                    if i >= base && i < base + 64 {
                        mask &= !(1u64 << (i - base));
                    }
                    hi.push(mask);
                }
                ray_zeros_hi.push(hi);
            }
        }
        Self {
            dim,
            cone_dim: dim,
            num_hyperplanes: dim,
            strict_mask,
            ray_coords,
            ray_zeros_lo,
            ray_zeros_hi,
            empty: false,
        }
    }

    pub fn empty_cone(dim: usize) -> Self {
        Self {
            dim,
            cone_dim: 0,
            num_hyperplanes: dim,
            strict_mask: ZeroSet::empty(1),
            ray_coords: SmallVec::new(),
            ray_zeros_lo: SmallVec::new(),
            ray_zeros_hi: Vec::new(),
            empty: true,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.dim
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.empty || self.ray_zeros_lo.is_empty()
    }

    #[inline]
    pub fn num_rays(&self) -> usize {
        self.ray_zeros_lo.len()
    }

    #[inline]
    pub(crate) fn ray_coords_flat(&self) -> &[i128] {
        &self.ray_coords
    }

    /// Return the primitive extreme rays as slices of `i128`.
    pub fn rays_i128(&self) -> Vec<Vec<i128>> {
        if self.dim == 0 || self.ray_zeros_lo.is_empty() {
            return Vec::new();
        }
        self.ray_coords
            .chunks_exact(self.dim)
            .map(<[i128]>::to_vec)
            .collect()
    }

    #[inline]
    fn clear_empty(&mut self) {
        self.ray_coords.clear();
        self.ray_zeros_lo.clear();
        self.ray_zeros_hi.clear();
        self.empty = true;
    }

    #[inline]
    fn set_ray_zero(&mut self, r: usize, bit: usize) {
        if bit < 64 {
            self.ray_zeros_lo[r] |= 1u64 << bit;
        } else {
            if self.ray_zeros_hi.is_empty() {
                self.ray_zeros_hi = vec![SmallVec::new(); self.ray_zeros_lo.len()];
            }
            let hi_w = (bit >> 6) - 1;
            let words = &mut self.ray_zeros_hi[r];
            if words.len() <= hi_w {
                words.resize(hi_w + 1, 0);
            }
            words[hi_w] |= 1u64 << (bit & 63);
        }
    }

    fn ray_zero_set(&self, r: usize) -> ZeroSet {
        let mut words: SmallVec<[u64; 2]> = SmallVec::new();
        words.push(self.ray_zeros_lo[r]);
        if !self.ray_zeros_hi.is_empty() {
            words.extend_from_slice(&self.ray_zeros_hi[r]);
        }
        ZeroSet { words }
    }

    /// Exact check that the strict relative interior `S` is non-empty:
    /// no strict hyperplane vanishes on every ray.
    #[inline]
    fn strict_interior_nonempty(&self) -> bool {
        if self.ray_zeros_lo.is_empty() {
            return false;
        }
        let mut common_lo = !0u64;
        for &z in &self.ray_zeros_lo {
            common_lo &= z;
        }
        let strict_lo = self.strict_mask.words.first().copied().unwrap_or(0);
        if (common_lo & strict_lo) != 0 {
            return false;
        }
        if self.strict_mask.words.len() <= 1 || self.ray_zeros_hi.is_empty() {
            return true;
        }
        for (w_idx, &sw) in self.strict_mask.words.iter().enumerate().skip(1) {
            if sw == 0 {
                continue;
            }
            let hi_idx = w_idx - 1;
            let mut common_w = !0u64;
            for hi in &self.ray_zeros_hi {
                common_w &= hi.get(hi_idx).copied().unwrap_or(0);
            }
            if (common_w & sw) != 0 {
                return false;
            }
        }
        true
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
        for coords in self.ray_coords.chunks_exact(self.dim) {
            let s = checked_dot_i128(delta, coords).ok_or(DdAbort::Overflow)?;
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
    ) -> Result<BoundaryRays, DdAbort> {
        let dim = self.dim;
        let min_common = self.cone_dim.saturating_sub(2);
        let mut coords: SmallVec<[i128; 64]> = SmallVec::new();
        let mut zeros_lo: SmallVec<[u64; 16]> = SmallVec::new();
        let mut zeros_hi: Vec<SmallVec<[u64; 2]>> = Vec::new();

        if h_idx < 64 && self.ray_zeros_hi.is_empty() {
            let h_bit = 1u64 << h_idx;
            let z_lo = &self.ray_zeros_lo;
            for &i in pos_idx {
                let zi = z_lo[i];
                let si = signs[i];
                let ci = &self.ray_coords[i * dim..(i + 1) * dim];
                for &j in neg_idx {
                    let cw = zi & z_lo[j];
                    if (cw.count_ones() as usize) < min_common {
                        continue;
                    }
                    // Exact Fukuda–Prodon combinatorial adjacency test over contiguous u64 slice.
                    let mut adjacent = true;
                    for (k, &zk) in z_lo.iter().enumerate() {
                        if k != i && k != j && (cw & zk) == cw {
                            adjacent = false;
                            break;
                        }
                    }
                    if !adjacent {
                        continue;
                    }
                    if base_keep_count + zeros_lo.len() >= max_rays {
                        return Err(DdAbort::RayLimitExceeded);
                    }
                    let neg_sj = signs[j].checked_neg().ok_or(DdAbort::Overflow)?;
                    let cj = &self.ray_coords[j * dim..(j + 1) * dim];
                    let base = coords.len();
                    coords.resize(base + dim, 0);
                    checked_combine_pos_i128(si, cj, neg_sj, ci, &mut coords[base..base + dim])
                        .ok_or(DdAbort::Overflow)?;
                    zeros_lo.push(cw | h_bit);
                }
            }
            return Ok(BoundaryRays {
                coords,
                zeros_lo,
                zeros_hi,
            });
        }

        // General multi-word path (`num_hyperplanes >= 64`).
        let m = self.ray_zeros_lo.len();
        let full_zeros: Vec<ZeroSet> = (0..m).map(|r| self.ray_zero_set(r)).collect();
        for &i in pos_idx {
            let si = signs[i];
            let ci = &self.ray_coords[i * dim..(i + 1) * dim];
            for &j in neg_idx {
                let mut common = ZeroSet::intersect(&full_zeros[i], &full_zeros[j]);
                if common.count_ones() < min_common {
                    continue;
                }
                let mut adjacent = true;
                for (k, zk) in full_zeros.iter().enumerate() {
                    if k != i && k != j && common.is_subset_of(zk) {
                        adjacent = false;
                        break;
                    }
                }
                if !adjacent {
                    continue;
                }
                if base_keep_count + zeros_lo.len() >= max_rays {
                    return Err(DdAbort::RayLimitExceeded);
                }
                let neg_sj = signs[j].checked_neg().ok_or(DdAbort::Overflow)?;
                let cj = &self.ray_coords[j * dim..(j + 1) * dim];
                let base = coords.len();
                coords.resize(base + dim, 0);
                checked_combine_pos_i128(si, cj, neg_sj, ci, &mut coords[base..base + dim])
                    .ok_or(DdAbort::Overflow)?;
                common.set(h_idx);
                zeros_lo.push(common.words[0]);
                let mut hi: SmallVec<[u64; 2]> = SmallVec::new();
                if common.words.len() > 1 {
                    hi.extend_from_slice(&common.words[1..]);
                }
                zeros_hi.push(hi);
            }
        }
        Ok(BoundaryRays {
            coords,
            zeros_lo,
            zeros_hi,
        })
    }

    fn compact_and_append(
        &mut self,
        keep_pred: impl Fn(usize) -> Option<bool>,
        h_idx: usize,
        boundary: BoundaryRays,
    ) {
        let dim = self.dim;
        let m = self.ray_zeros_lo.len();
        let has_hi = !self.ray_zeros_hi.is_empty();
        let mut write = 0usize;
        for read in 0..m {
            if let Some(mark_h) = keep_pred(read) {
                if write != read {
                    self.ray_zeros_lo[write] = self.ray_zeros_lo[read];
                    if has_hi {
                        self.ray_zeros_hi.swap(write, read);
                    }
                    let src = read * dim;
                    self.ray_coords.copy_within(src..src + dim, write * dim);
                }
                if mark_h {
                    self.set_ray_zero(write, h_idx);
                }
                write += 1;
            }
        }
        self.ray_zeros_lo.truncate(write);
        self.ray_coords.truncate(write * dim);
        if !self.ray_zeros_hi.is_empty() {
            self.ray_zeros_hi.truncate(write);
        }

        self.ray_coords.extend_from_slice(&boundary.coords);
        if self.ray_zeros_hi.is_empty() && boundary.zeros_hi.is_empty() {
            self.ray_zeros_lo.extend_from_slice(&boundary.zeros_lo);
        } else {
            if self.ray_zeros_hi.is_empty() {
                self.ray_zeros_hi = vec![SmallVec::new(); self.ray_zeros_lo.len()];
            }
            let nb = boundary.zeros_lo.len();
            self.ray_zeros_lo.extend_from_slice(&boundary.zeros_lo);
            if boundary.zeros_hi.is_empty() {
                self.ray_zeros_hi.resize_with(write + nb, SmallVec::new);
            } else {
                self.ray_zeros_hi.extend(boundary.zeros_hi);
            }
        }
    }

    fn build_child(
        &self,
        keep_idx: &[usize],
        zero_idx: &[usize],
        boundary: &BoundaryRays,
        h_idx: usize,
        cone_dim: usize,
        strict_mask: ZeroSet,
    ) -> Self {
        let dim = self.dim;
        let nb = boundary.zeros_lo.len();
        let total = keep_idx.len() + zero_idx.len() + nb;
        let mut ray_coords: SmallVec<[i128; 32]> = SmallVec::with_capacity(total * dim);
        let mut ray_zeros_lo: SmallVec<[u64; 8]> = SmallVec::with_capacity(total);
        let need_hi = !self.ray_zeros_hi.is_empty()
            || !boundary.zeros_hi.is_empty()
            || (h_idx >= 64 && !zero_idx.is_empty());
        let mut ray_zeros_hi: Vec<SmallVec<[u64; 2]>> = if need_hi {
            Vec::with_capacity(total)
        } else {
            Vec::new()
        };

        for &ki in keep_idx {
            ray_coords.extend_from_slice(&self.ray_coords[ki * dim..(ki + 1) * dim]);
            ray_zeros_lo.push(self.ray_zeros_lo[ki]);
            if need_hi {
                ray_zeros_hi.push(self.ray_zeros_hi.get(ki).cloned().unwrap_or_default());
            }
        }
        let h_bit_lo = if h_idx < 64 { 1u64 << h_idx } else { 0 };
        for &zi in zero_idx {
            ray_coords.extend_from_slice(&self.ray_coords[zi * dim..(zi + 1) * dim]);
            ray_zeros_lo.push(self.ray_zeros_lo[zi] | h_bit_lo);
            if need_hi {
                let mut hi = self.ray_zeros_hi.get(zi).cloned().unwrap_or_default();
                if h_idx >= 64 {
                    let hi_w = (h_idx >> 6) - 1;
                    if hi.len() <= hi_w {
                        hi.resize(hi_w + 1, 0);
                    }
                    hi[hi_w] |= 1u64 << (h_idx & 63);
                }
                ray_zeros_hi.push(hi);
            }
        }
        ray_coords.extend_from_slice(&boundary.coords);
        ray_zeros_lo.extend_from_slice(&boundary.zeros_lo);
        if need_hi {
            if boundary.zeros_hi.is_empty() {
                ray_zeros_hi.resize_with(total, SmallVec::new);
            } else {
                ray_zeros_hi.extend(boundary.zeros_hi.iter().cloned());
            }
        }

        let mut child = Self {
            dim,
            cone_dim,
            num_hyperplanes: h_idx + 1,
            strict_mask,
            ray_coords,
            ray_zeros_lo,
            ray_zeros_hi,
            empty: false,
        };
        if !child.strict_interior_nonempty() {
            child.clear_empty();
        }
        child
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

        let m = self.ray_zeros_lo.len();
        let mut signs: SmallVec<[i128; 32]> = SmallVec::with_capacity(m);
        let mut pos_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut neg_idx: SmallVec<[usize; 32]> = SmallVec::new();

        for (idx, coords) in self.ray_coords.chunks_exact(self.dim).enumerate() {
            let s = checked_dot_i128(delta, coords).ok_or(DdAbort::Overflow)?;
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
                    self.clear_empty();
                    return Ok(());
                }
                if neg_idx.is_empty() {
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.set_ray_zero(zi, h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = pos_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
                )?;
                self.compact_and_append(
                    |i| {
                        let s = signs[i];
                        (s >= 0).then_some(s == 0)
                    },
                    h_idx,
                    new_rays,
                );
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                if !self.strict_interior_nonempty() {
                    self.clear_empty();
                }
                Ok(())
            }
            Branch::Lt => {
                if neg_idx.is_empty() {
                    self.clear_empty();
                    return Ok(());
                }
                if pos_idx.is_empty() {
                    if !zero_idx.is_empty() {
                        let h_idx = self.num_hyperplanes;
                        self.num_hyperplanes += 1;
                        self.strict_mask.set(h_idx);
                        for &zi in &zero_idx {
                            self.set_ray_zero(zi, h_idx);
                        }
                    }
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = neg_idx.len() + zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
                )?;
                self.compact_and_append(
                    |i| {
                        let s = signs[i];
                        (s <= 0).then_some(s == 0)
                    },
                    h_idx,
                    new_rays,
                );
                self.num_hyperplanes += 1;
                self.strict_mask.set(h_idx);
                if !self.strict_interior_nonempty() {
                    self.clear_empty();
                }
                Ok(())
            }
            Branch::Eq => {
                if pos_idx.is_empty() && neg_idx.is_empty() {
                    return Ok(());
                }
                if pos_idx.is_empty() || neg_idx.is_empty() {
                    self.clear_empty();
                    return Ok(());
                }
                let h_idx = self.num_hyperplanes;
                let keep_count = zero_idx.len();
                let new_rays = self.compute_boundary_rays(
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
                )?;
                self.compact_and_append(|i| (signs[i] == 0).then_some(true), h_idx, new_rays);
                self.num_hyperplanes += 1;
                self.cone_dim = self.cone_dim.saturating_sub(1);
                if !self.strict_interior_nonempty() {
                    self.clear_empty();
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

        let m = self.ray_zeros_lo.len();
        let mut signs: SmallVec<[i128; 32]> = SmallVec::with_capacity(m);
        let mut pos_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut neg_idx: SmallVec<[usize; 32]> = SmallVec::new();

        for (idx, coords) in self.ray_coords.chunks_exact(self.dim).enumerate() {
            let s = checked_dot_i128(delta, coords).ok_or(DdAbort::Overflow)?;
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
                    lt.set_ray_zero(zi, h_idx);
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
                    gt.set_ray_zero(zi, h_idx);
                }
            }
            return Ok((Self::empty_cone(self.dim), Self::empty_cone(self.dim), gt));
        }

        // Both pos and neg non-empty: compute boundary rays ONCE and share across all 3 children.
        let h_idx = self.num_hyperplanes;
        let max_keep = pos_idx.len().max(neg_idx.len()) + zero_idx.len();
        let boundary =
            self.compute_boundary_rays(&signs, &pos_idx, &neg_idx, h_idx, max_rays, max_keep)?;

        let mut strict_child = self.strict_mask.clone();
        strict_child.set(h_idx);

        let cone_lt = self.build_child(
            &neg_idx,
            &zero_idx,
            &boundary,
            h_idx,
            self.cone_dim,
            strict_child.clone(),
        );
        let cone_eq = self.build_child(
            &[],
            &zero_idx,
            &boundary,
            h_idx,
            self.cone_dim.saturating_sub(1),
            self.strict_mask.clone(),
        );
        let cone_gt = self.build_child(
            &pos_idx,
            &zero_idx,
            &boundary,
            h_idx,
            self.cone_dim,
            strict_child,
        );

        Ok((cone_lt, cone_eq, cone_gt))
    }

    /// Promote this `i128` cone losslessly to `DdConeBig`.
    pub fn to_big(&self) -> DdConeBig {
        let n = self.ray_zeros_lo.len();
        let rays = if self.dim == 0 || n == 0 {
            Vec::new()
        } else {
            (0..n)
                .map(|r| {
                    let row = &self.ray_coords[r * self.dim..(r + 1) * self.dim];
                    RayBig {
                        coords: row.iter().map(|&x| BigInt::from(x)).collect(),
                        zeros: self.ray_zero_set(r),
                    }
                })
                .collect()
        };
        DdConeBig {
            dim: self.dim,
            cone_dim: self.cone_dim,
            num_hyperplanes: self.num_hyperplanes,
            strict_mask: self.strict_mask.clone(),
            rays,
            empty: self.empty,
        }
    }
}
