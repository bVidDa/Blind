//! Double Description (`i128` + `BigInt`) and Phase-I Bland Simplex backends for mixed cones.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_combine_pos_i128, checked_dot_i128, combine_pos_big, dot_big, BigRat};
use crate::dd::{DdAbort, ZeroSet};
use crate::mixed::MixedSign;

/// Exact Phase-I Bland Simplex for homogeneous mixed systems over `x >= 0`:
/// `h_ge · x >= 0` and `h_gt · x >= 1` (by homogeneity, equivalent to `h_gt · x > 0`).
pub fn is_mixed_feasible_simplex_big(
    dim: usize,
    ge_rows: &[Vec<BigInt>],
    gt_rows: &[Vec<BigInt>],
) -> bool {
    if gt_rows.is_empty() {
        return true;
    }
    if dim == 0 {
        return false;
    }

    let m_ge = ge_rows.len();
    let m_gt = gt_rows.len();
    let m = m_ge + m_gt;
    let slack_start = dim;
    let art_start = dim + m;
    let total_vars = art_start + m_gt;
    let rhs_col = total_vars;

    let mut tab: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); total_vars + 1]; m + 1];
    let mut basis: Vec<usize> = vec![0; m];

    for (i, h) in ge_rows.iter().enumerate() {
        for (j, v) in h.iter().enumerate() {
            if !v.is_zero() {
                tab[i][j] = BigRat::from_bigint(-v);
            }
        }
        tab[i][slack_start + i] = BigRat::one();
        basis[i] = slack_start + i;
    }

    for (k, h) in gt_rows.iter().enumerate() {
        let r = m_ge + k;
        for (j, v) in h.iter().enumerate() {
            if !v.is_zero() {
                tab[r][j] = BigRat::from_bigint(v.clone());
            }
        }
        tab[r][slack_start + r] = BigRat::from_i128(-1);
        let acol = art_start + k;
        tab[r][acol] = BigRat::one();
        tab[r][rhs_col] = BigRat::one();
        basis[r] = acol;
    }

    for k in 0..m_gt {
        tab[m][art_start + k] = BigRat::one();
    }
    for r in m_ge..m {
        for j in 0..=rhs_col {
            if !tab[r][j].is_zero() {
                tab[m][j] = tab[m][j].sub(&tab[r][j]);
            }
        }
    }

    while let Some(enter) = (0..total_vars).find(|&j| tab[m][j].is_negative()) {
        let mut leave: Option<(usize, BigRat)> = None;
        for r in 0..m {
            let a = &tab[r][enter];
            if !a.is_positive() {
                continue;
            }
            let ratio = tab[r][rhs_col].div(a);
            match &leave {
                None => leave = Some((r, ratio)),
                Some((best_r, best_ratio)) => {
                    let ord = ratio.cmp(best_ratio);
                    if ord == std::cmp::Ordering::Less
                        || (ord == std::cmp::Ordering::Equal && basis[r] < basis[*best_r])
                    {
                        leave = Some((r, ratio));
                    }
                }
            }
        }
        let Some((leave_row, _)) = leave else {
            break;
        };
        let pivot = tab[leave_row][enter].clone();
        for cell in &mut tab[leave_row][..=rhs_col] {
            if !cell.is_zero() {
                *cell = cell.div(&pivot);
            }
        }
        for r in 0..=m {
            if r == leave_row || tab[r][enter].is_zero() {
                continue;
            }
            let factor = tab[r][enter].clone();
            for j in 0..=rhs_col {
                if !tab[leave_row][j].is_zero() {
                    let sub = factor.mul(&tab[leave_row][j]);
                    tab[r][j] = tab[r][j].sub(&sub);
                }
            }
        }
        basis[leave_row] = enter;
    }

    tab[m][rhs_col].is_zero()
}

/// Classify `expr` on a mixed system via exact Simplex (fallback when DD exceeds `max_rays`).
pub(crate) fn classify_mixed_simplex_big(
    dim: usize,
    ge_rows: &[Vec<BigInt>],
    gt_rows: &[Vec<BigInt>],
    expr: &[BigInt],
) -> MixedSign {
    let neg_e: Vec<BigInt> = expr.iter().map(|v| -v).collect();
    let mut gt_neg = gt_rows.to_vec();
    gt_neg.push(neg_e.clone());
    let can_neg = is_mixed_feasible_simplex_big(dim, ge_rows, &gt_neg);

    let mut gt_pos = gt_rows.to_vec();
    gt_pos.push(expr.to_vec());
    let can_pos = is_mixed_feasible_simplex_big(dim, ge_rows, &gt_pos);

    if can_neg && can_pos {
        return MixedSign::Unknown;
    }
    if !can_neg && !can_pos {
        return MixedSign::Zero;
    }
    let mut ge_eq = ge_rows.to_vec();
    ge_eq.push(expr.to_vec());
    ge_eq.push(neg_e);
    let can_zero = is_mixed_feasible_simplex_big(dim, &ge_eq, gt_rows);
    if can_pos {
        if can_zero {
            MixedSign::NonNeg
        } else {
            MixedSign::Pos
        }
    } else if can_zero {
        MixedSign::NonPos
    } else {
        MixedSign::Neg
    }
}

#[derive(Clone, Debug)]
pub(crate) struct MixedRayI128 {
    pub(crate) coords: SmallVec<[i128; 8]>,
    pub(crate) zeros: ZeroSet,
}

#[derive(Clone, Debug)]
pub(crate) struct MixedRayBig {
    pub(crate) coords: Vec<BigInt>,
    pub(crate) zeros: ZeroSet,
}

/// Homogeneous pointed DD cone over `x >= 0` with arbitrary `strict_mask` subset of hyperplanes.
#[derive(Clone, Debug)]
pub(crate) struct MixedDdI128 {
    pub(crate) dim: usize,
    pub(crate) cone_dim: usize,
    pub(crate) num_hyperplanes: usize,
    pub(crate) has_strict: bool,
    pub(crate) strict_mask: ZeroSet,
    pub(crate) rays: Vec<MixedRayI128>,
}

impl MixedDdI128 {
    pub(crate) fn nonneg_orthant(dim: usize, pos_flags: &[bool]) -> Self {
        let nwords = if dim == 0 { 1 } else { ((dim - 1) >> 6) + 1 };
        let mut strict_mask = ZeroSet::empty(nwords);
        let mut has_strict = false;
        for (i, &p) in pos_flags.iter().enumerate() {
            if p {
                strict_mask.set(i);
                has_strict = true;
            }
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
            rays.push(MixedRayI128 { coords, zeros });
        }
        Self {
            dim,
            cone_dim: dim,
            num_hyperplanes: dim,
            has_strict,
            strict_mask,
            rays,
        }
    }

    #[inline]
    pub(crate) fn subset_satisfies_strict(&self, indices: &[usize]) -> bool {
        if !self.has_strict {
            return true;
        }
        if indices.is_empty() {
            return false;
        }
        let mut common = self.rays[indices[0]].zeros.clone();
        for &idx in &indices[1..] {
            common.intersect_assign(&self.rays[idx].zeros);
            if !common.intersects(&self.strict_mask) {
                return true;
            }
        }
        !common.intersects(&self.strict_mask)
    }

    #[inline]
    pub(crate) fn is_feasible(&self) -> bool {
        if !self.has_strict {
            return true;
        }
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

    pub(crate) fn cut(
        &mut self,
        h: &[i128],
        strict: bool,
        max_rays: usize,
    ) -> Result<bool, DdAbort> {
        let m = self.rays.len();
        let mut signs: SmallVec<[i128; 32]> = SmallVec::with_capacity(m);
        let mut pos_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        let mut neg_idx: SmallVec<[usize; 32]> = SmallVec::new();

        for (idx, r) in self.rays.iter().enumerate() {
            let s = checked_dot_i128(h, &r.coords).ok_or(DdAbort::Overflow)?;
            signs.push(s);
            if s > 0 {
                pos_idx.push(idx);
            } else if s < 0 {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
        }

        if strict {
            self.has_strict = true;
            if pos_idx.is_empty() {
                self.rays.clear();
                return Ok(false);
            }
        } else if pos_idx.is_empty() && zero_idx.is_empty() {
            self.rays.clear();
            return Ok(!self.has_strict);
        }

        if neg_idx.is_empty() {
            if !zero_idx.is_empty() {
                let h_idx = self.num_hyperplanes;
                self.num_hyperplanes += 1;
                if strict {
                    self.strict_mask.set(h_idx);
                }
                for &zi in &zero_idx {
                    self.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok(self.is_feasible());
        }

        if pos_idx.is_empty() {
            let h_idx = self.num_hyperplanes;
            let mut next = Vec::with_capacity(zero_idx.len());
            for &zi in &zero_idx {
                let mut r = self.rays[zi].clone();
                r.zeros.set(h_idx);
                next.push(r);
            }
            self.num_hyperplanes += 1;
            self.cone_dim = self.cone_dim.saturating_sub(1);
            self.rays = next;
            return Ok(self.is_feasible());
        }

        let h_idx = self.num_hyperplanes;
        let min_common = self.cone_dim.saturating_sub(2);
        let keep_count = pos_idx.len() + zero_idx.len();
        let mut new_rays: Vec<MixedRayI128> = Vec::new();
        let mut scratch: SmallVec<[i128; 8]> = SmallVec::from_elem(0, self.dim);

        for &i in &pos_idx {
            let ri = &self.rays[i];
            let si = signs[i];
            for &j in &neg_idx {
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
                if keep_count + new_rays.len() >= max_rays {
                    return Err(DdAbort::RayLimitExceeded);
                }
                let neg_sj = signs[j].checked_neg().ok_or(DdAbort::Overflow)?;
                checked_combine_pos_i128(si, &rj.coords, neg_sj, &ri.coords, &mut scratch)
                    .ok_or(DdAbort::Overflow)?;
                common.set(h_idx);
                new_rays.push(MixedRayI128 {
                    coords: scratch.clone(),
                    zeros: common,
                });
            }
        }

        let mut next = Vec::with_capacity(keep_count + new_rays.len());
        for &pi in &pos_idx {
            next.push(self.rays[pi].clone());
        }
        for &zi in &zero_idx {
            let mut r = self.rays[zi].clone();
            r.zeros.set(h_idx);
            next.push(r);
        }
        next.extend(new_rays);
        self.num_hyperplanes += 1;
        if strict {
            self.strict_mask.set(h_idx);
        }
        self.rays = next;
        Ok(self.is_feasible())
    }

    pub(crate) fn classify(&self, expr: &[i128]) -> Result<MixedSign, DdAbort> {
        if self.rays.is_empty() {
            return Ok(MixedSign::Zero);
        }
        let mut has_pos = false;
        let mut has_neg = false;
        let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
        for (idx, r) in self.rays.iter().enumerate() {
            let s = checked_dot_i128(expr, &r.coords).ok_or(DdAbort::Overflow)?;
            if s > 0 {
                has_pos = true;
            } else if s < 0 {
                has_neg = true;
            } else {
                zero_idx.push(idx);
            }
            if has_pos && has_neg {
                return Ok(MixedSign::Unknown);
            }
        }
        if !has_pos && !has_neg {
            return Ok(MixedSign::Zero);
        }
        let can_zero = self.subset_satisfies_strict(&zero_idx);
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

    pub(crate) fn to_big(&self) -> MixedDdBig {
        MixedDdBig {
            cone_dim: self.cone_dim,
            num_hyperplanes: self.num_hyperplanes,
            has_strict: self.has_strict,
            strict_mask: self.strict_mask.clone(),
            rays: self
                .rays
                .iter()
                .map(|r| MixedRayBig {
                    coords: r.coords.iter().map(|&v| BigInt::from(v)).collect(),
                    zeros: r.zeros.clone(),
                })
                .collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct MixedDdBig {
    pub(crate) cone_dim: usize,
    pub(crate) num_hyperplanes: usize,
    pub(crate) has_strict: bool,
    pub(crate) strict_mask: ZeroSet,
    pub(crate) rays: Vec<MixedRayBig>,
}

impl MixedDdBig {
    pub(crate) fn subset_satisfies_strict(&self, indices: &[usize]) -> bool {
        if !self.has_strict {
            return true;
        }
        if indices.is_empty() {
            return false;
        }
        let mut common = self.rays[indices[0]].zeros.clone();
        for &idx in &indices[1..] {
            common.intersect_assign(&self.rays[idx].zeros);
            if !common.intersects(&self.strict_mask) {
                return true;
            }
        }
        !common.intersects(&self.strict_mask)
    }

    pub(crate) fn is_feasible(&self) -> bool {
        if !self.has_strict {
            return true;
        }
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

    pub(crate) fn cut(
        &mut self,
        h: &[BigInt],
        strict: bool,
        max_rays: usize,
    ) -> Result<bool, DdAbort> {
        let mut signs: Vec<BigInt> = Vec::with_capacity(self.rays.len());
        let mut pos_idx: Vec<usize> = Vec::new();
        let mut zero_idx: Vec<usize> = Vec::new();
        let mut neg_idx: Vec<usize> = Vec::new();

        for (idx, r) in self.rays.iter().enumerate() {
            let s = dot_big(h, &r.coords);
            if s.is_positive() {
                pos_idx.push(idx);
            } else if s.is_negative() {
                neg_idx.push(idx);
            } else {
                zero_idx.push(idx);
            }
            signs.push(s);
        }

        if strict {
            self.has_strict = true;
            if pos_idx.is_empty() {
                self.rays.clear();
                return Ok(false);
            }
        } else if pos_idx.is_empty() && zero_idx.is_empty() {
            self.rays.clear();
            return Ok(!self.has_strict);
        }

        if neg_idx.is_empty() {
            if !zero_idx.is_empty() {
                let h_idx = self.num_hyperplanes;
                self.num_hyperplanes += 1;
                if strict {
                    self.strict_mask.set(h_idx);
                }
                for &zi in &zero_idx {
                    self.rays[zi].zeros.set(h_idx);
                }
            }
            return Ok(self.is_feasible());
        }

        if pos_idx.is_empty() {
            let h_idx = self.num_hyperplanes;
            let mut next = Vec::with_capacity(zero_idx.len());
            for &zi in &zero_idx {
                let mut r = self.rays[zi].clone();
                r.zeros.set(h_idx);
                next.push(r);
            }
            self.num_hyperplanes += 1;
            self.cone_dim = self.cone_dim.saturating_sub(1);
            self.rays = next;
            return Ok(self.is_feasible());
        }

        let h_idx = self.num_hyperplanes;
        let min_common = self.cone_dim.saturating_sub(2);
        let keep_count = pos_idx.len() + zero_idx.len();
        let mut new_rays: Vec<MixedRayBig> = Vec::new();

        for &i in &pos_idx {
            let ri = &self.rays[i];
            let si = &signs[i];
            for &j in &neg_idx {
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
                if keep_count + new_rays.len() >= max_rays {
                    return Err(DdAbort::RayLimitExceeded);
                }
                let neg_sj = -&signs[j];
                let coords = combine_pos_big(si, &rj.coords, &neg_sj, &ri.coords);
                common.set(h_idx);
                new_rays.push(MixedRayBig {
                    coords,
                    zeros: common,
                });
            }
        }

        let mut next = Vec::with_capacity(keep_count + new_rays.len());
        for &pi in &pos_idx {
            next.push(self.rays[pi].clone());
        }
        for &zi in &zero_idx {
            let mut r = self.rays[zi].clone();
            r.zeros.set(h_idx);
            next.push(r);
        }
        next.extend(new_rays);
        self.num_hyperplanes += 1;
        if strict {
            self.strict_mask.set(h_idx);
        }
        self.rays = next;
        Ok(self.is_feasible())
    }

    pub(crate) fn classify(&self, expr: &[BigInt]) -> MixedSign {
        if self.rays.is_empty() {
            return MixedSign::Zero;
        }
        let mut has_pos = false;
        let mut has_neg = false;
        let mut zero_idx: Vec<usize> = Vec::new();
        for (idx, r) in self.rays.iter().enumerate() {
            let s = dot_big(expr, &r.coords);
            if s.is_positive() {
                has_pos = true;
            } else if s.is_negative() {
                has_neg = true;
            } else {
                zero_idx.push(idx);
            }
            if has_pos && has_neg {
                return MixedSign::Unknown;
            }
        }
        if !has_pos && !has_neg {
            return MixedSign::Zero;
        }
        let can_zero = self.subset_satisfies_strict(&zero_idx);
        if has_pos {
            if can_zero {
                MixedSign::NonNeg
            } else {
                MixedSign::Pos
            }
        } else if can_zero {
            MixedSign::NonPos
        } else {
            MixedSign::Neg
        }
    }
}
