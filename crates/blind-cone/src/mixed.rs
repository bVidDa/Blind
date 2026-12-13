//! Exact homogeneous mixed strict/non-strict cone feasibility & 6-way sign classification
//! over `x ∈ R^k_{>= 0}` (designed for `blind-core/src/l0/cone_algebra.rs`).
//!
//! Unlike `PathCone` (which requires all coordinates `x_i > 0`), a mixed cone supports:
//! - `zero_mask`: coordinates fixed to `x_i == 0` (eliminated immediately),
//! - `pos_mask`: coordinates strictly positive `x_i > 0`,
//! - remaining coordinates merely non-negative `x_i >= 0`,
//! - mixed homogeneous inequalities `(coeffs, strict)` where `strict=false` means `>= 0`
//!   and `strict=true` means `> 0`.
//!
//! A SINGLE cone build classifies all 6 `MixedSign` outcomes (`Zero`, `Pos`, `NonNeg`,
//! `Neg`, `NonPos`, `Unknown`) with exact `i128 -> BigInt -> Bland Simplex` fallbacks.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_combine_pos_i128, checked_dot_i128, combine_pos_big, dot_big, BigRat};
use crate::dd::{DdAbort, ZeroSet};
use crate::DEFAULT_MAX_RAYS;

/// 6-way exact sign classification matching `blind_core::l0::cone_algebra::Sign`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MixedSign {
    Zero,
    Pos,
    NonNeg,
    Neg,
    NonPos,
    Unknown,
}

/// Exact feasibility of a mixed cone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MixedFeas {
    Sat,
    Unsat,
}

/// Exact Phase-I Bland Simplex for homogeneous mixed systems over `x >= 0`:
/// `h_ge · x >= 0` and `h_gt · x >= 1` (by homogeneity, equivalent to `h_gt · x > 0`).
pub fn is_mixed_feasible_simplex_big(
    dim: usize,
    ge_rows: &[Vec<BigInt>],
    gt_rows: &[Vec<BigInt>],
) -> bool {
    if gt_rows.is_empty() {
        // x = 0 satisfies every homogeneous >= 0 inequality.
        return true;
    }
    if dim == 0 {
        return false;
    }

    // Standard form over x_0..x_{dim-1} >= 0, slacks s_0..s_{m-1} >= 0:
    //   ge row i: h · x - s_i = 0   -> multiply by -1: -h · x + s_i = 0 (s_i basic, RHS = 0!)
    //   gt row j: h · x - s_j = 1   -> needs artificial a_j >= 0 (a_j basic, RHS = 1).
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

    // Objective row: minimize sum(a_k).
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

    // Bland's rule Phase-I Simplex.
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
fn classify_mixed_simplex_big(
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
    // Check if expr == 0 is feasible on the mixed cone.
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
struct MixedRayI128 {
    coords: SmallVec<[i128; 8]>,
    zeros: ZeroSet,
}

#[derive(Clone, Debug)]
struct MixedRayBig {
    coords: Vec<BigInt>,
    zeros: ZeroSet,
}

/// Homogeneous pointed DD cone over `x >= 0` with arbitrary `strict_mask` subset of hyperplanes.
struct MixedDdI128 {
    dim: usize,
    cone_dim: usize,
    num_hyperplanes: usize,
    has_strict: bool,
    strict_mask: ZeroSet,
    rays: Vec<MixedRayI128>,
}

impl MixedDdI128 {
    fn nonneg_orthant(dim: usize, pos_flags: &[bool]) -> Self {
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
    fn subset_satisfies_strict(&self, indices: &[usize]) -> bool {
        if !self.has_strict {
            // Origin x = 0 always satisfies all non-strict homogeneous inequalities!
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
    fn is_feasible(&self) -> bool {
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

    fn cut(&mut self, h: &[i128], strict: bool, max_rays: usize) -> Result<bool, DdAbort> {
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
            // Closed cone shrinks to {0}.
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
            // Only zero_idx survives (non-strict cut forcing h · x == 0 on remaining rays).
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

        // Standard Fukuda–Prodon combinatorial adjacency step.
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

    fn classify(&self, expr: &[i128]) -> Result<MixedSign, DdAbort> {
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

    fn to_big(&self) -> MixedDdBig {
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

struct MixedDdBig {
    cone_dim: usize,
    num_hyperplanes: usize,
    has_strict: bool,
    strict_mask: ZeroSet,
    rays: Vec<MixedRayBig>,
}

impl MixedDdBig {
    fn subset_satisfies_strict(&self, indices: &[usize]) -> bool {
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

    fn is_feasible(&self) -> bool {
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

    fn cut(&mut self, h: &[BigInt], strict: bool, max_rays: usize) -> Result<bool, DdAbort> {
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

    fn classify(&self, expr: &[BigInt]) -> MixedSign {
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

struct MixedProjection {
    active: SmallVec<[usize; 8]>,
    pos_flags: SmallVec<[bool; 8]>,
    ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]>,
}

/// Build active-variable projection removing `zero_mask` coordinates.
fn project_mixed(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
) -> Option<MixedProjection> {
    if (zero_mask & pos_mask) != 0 {
        return None;
    }
    let mut active: SmallVec<[usize; 8]> = SmallVec::new();
    let mut pos_flags: SmallVec<[bool; 8]> = SmallVec::new();
    for i in 0..k {
        if (zero_mask >> i) & 1 == 0 {
            active.push(i);
            pos_flags.push((pos_mask >> i) & 1 != 0);
        }
    }
    let mut proj_ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]> =
        SmallVec::with_capacity(ineqs.len());
    for &(row, strict) in ineqs {
        let mut v: SmallVec<[i128; 8]> = SmallVec::with_capacity(active.len());
        let mut has_pos = false;
        let mut has_neg = false;
        for &ai in &active {
            let c = row[ai];
            if c > 0 {
                has_pos = true;
            } else if c < 0 {
                has_neg = true;
            }
            v.push(c);
        }
        if !has_pos {
            if strict {
                return None; // <= 0 cannot be > 0
            }
            if !has_neg {
                continue; // 0 >= 0 redundant
            }
        }
        if !has_neg && !strict {
            continue; // >= 0 on x >= 0 is redundant
        }
        proj_ineqs.push((v, strict));
    }
    Some(MixedProjection {
        active,
        pos_flags,
        ineqs: proj_ineqs,
    })
}

fn build_simplex_rows_from_proj(
    dim: usize,
    pos_flags: &[bool],
    proj_ineqs: &[(SmallVec<[i128; 8]>, bool)],
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let mut ge_rows = Vec::new();
    let mut gt_rows = Vec::new();
    for (i, &p) in pos_flags.iter().enumerate() {
        if p {
            let mut u = vec![BigInt::zero(); dim];
            u[i] = BigInt::from(1u8);
            gt_rows.push(u);
        }
    }
    for (row, strict) in proj_ineqs {
        let bv: Vec<BigInt> = row.iter().map(|&c| BigInt::from(c)).collect();
        if *strict {
            gt_rows.push(bv);
        } else {
            ge_rows.push(bv);
        }
    }
    (ge_rows, gt_rows)
}

/// Exact feasibility of a homogeneous mixed cone over `x ∈ R^k_{>= 0}` (zero floats, zero false Unknown).
pub fn check_mixed_feasible(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    max_rays: usize,
) -> MixedFeas {
    let Some(MixedProjection {
        active,
        pos_flags,
        ineqs: proj_ineqs,
    }) = project_mixed(k, zero_mask, pos_mask, ineqs)
    else {
        return MixedFeas::Unsat;
    };
    let dim = active.len();
    if dim == 0 {
        return if pos_flags.iter().any(|&p| p) || proj_ineqs.iter().any(|&(_, st)| st) {
            MixedFeas::Unsat
        } else {
            MixedFeas::Sat
        };
    }

    let mut cone = MixedDdI128::nonneg_orthant(dim, &pos_flags);
    let mut overflow_at: Option<usize> = None;
    let mut ray_limit = false;

    for (idx, (row, strict)) in proj_ineqs.iter().enumerate() {
        match cone.cut(row, *strict, max_rays) {
            Ok(true) => {}
            Ok(false) => return MixedFeas::Unsat,
            Err(DdAbort::Overflow) => {
                overflow_at = Some(idx);
                break;
            }
            Err(DdAbort::RayLimitExceeded) => {
                ray_limit = true;
                break;
            }
        }
    }
    if !ray_limit && overflow_at.is_none() {
        return if cone.is_feasible() {
            MixedFeas::Sat
        } else {
            MixedFeas::Unsat
        };
    }

    if let Some(start) = overflow_at {
        let mut big = cone.to_big();
        for (row, strict) in &proj_ineqs[start..] {
            let hb: Vec<BigInt> = row.iter().map(|&c| BigInt::from(c)).collect();
            match big.cut(&hb, *strict, max_rays) {
                Ok(true) => {}
                Ok(false) => return MixedFeas::Unsat,
                Err(_) => {
                    ray_limit = true;
                    break;
                }
            }
        }
        if !ray_limit {
            return if big.is_feasible() {
                MixedFeas::Sat
            } else {
                MixedFeas::Unsat
            };
        }
    }

    let (ge_rows, gt_rows) = build_simplex_rows_from_proj(dim, &pos_flags, &proj_ineqs);
    if is_mixed_feasible_simplex_big(dim, &ge_rows, &gt_rows) {
        MixedFeas::Sat
    } else {
        MixedFeas::Unsat
    }
}

/// Exact 6-way sign classification of `expr` over a feasible mixed homogeneous cone in ONE cone pass.
/// Returns `None` if the mixed cone itself is infeasible.
pub fn classify_mixed_sign(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    expr: &[i128],
    max_rays: usize,
) -> Option<MixedSign> {
    let MixedProjection {
        active,
        pos_flags,
        ineqs: proj_ineqs,
    } = project_mixed(k, zero_mask, pos_mask, ineqs)?;
    let dim = active.len();
    let proj_e: SmallVec<[i128; 8]> = active.iter().map(|&ai| expr[ai]).collect();
    if dim == 0 {
        return if pos_flags.iter().any(|&p| p) || proj_ineqs.iter().any(|&(_, st)| st) {
            None
        } else {
            Some(MixedSign::Zero)
        };
    }

    let mut cone = MixedDdI128::nonneg_orthant(dim, &pos_flags);
    let mut overflow_at: Option<usize> = None;
    let mut ray_limit = false;

    for (idx, (row, strict)) in proj_ineqs.iter().enumerate() {
        match cone.cut(row, *strict, max_rays) {
            Ok(true) => {}
            Ok(false) => return None,
            Err(DdAbort::Overflow) => {
                overflow_at = Some(idx);
                break;
            }
            Err(DdAbort::RayLimitExceeded) => {
                ray_limit = true;
                break;
            }
        }
    }

    if !ray_limit && overflow_at.is_none() {
        if !cone.is_feasible() {
            return None;
        }
        match cone.classify(&proj_e) {
            Ok(s) => return Some(s),
            Err(DdAbort::Overflow) => overflow_at = Some(proj_ineqs.len()),
            Err(DdAbort::RayLimitExceeded) => ray_limit = true,
        }
    }

    if let Some(start) = overflow_at {
        let mut big = cone.to_big();
        for (row, strict) in &proj_ineqs[start..] {
            let hb: Vec<BigInt> = row.iter().map(|&c| BigInt::from(c)).collect();
            match big.cut(&hb, *strict, max_rays) {
                Ok(true) => {}
                Ok(false) => return None,
                Err(_) => {
                    ray_limit = true;
                    break;
                }
            }
        }
        if !ray_limit {
            if !big.is_feasible() {
                return None;
            }
            let eb: Vec<BigInt> = proj_e.iter().map(|&c| BigInt::from(c)).collect();
            return Some(big.classify(&eb));
        }
    }

    let (ge_rows, gt_rows) = build_simplex_rows_from_proj(dim, &pos_flags, &proj_ineqs);
    if !is_mixed_feasible_simplex_big(dim, &ge_rows, &gt_rows) {
        return None;
    }
    let eb: Vec<BigInt> = proj_e.iter().map(|&c| BigInt::from(c)).collect();
    Some(classify_mixed_simplex_big(dim, &ge_rows, &gt_rows, &eb))
}

/// Convenience helper using `DEFAULT_MAX_RAYS`.
#[inline]
pub fn check_mixed_feasible_default(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
) -> MixedFeas {
    check_mixed_feasible(k, zero_mask, pos_mask, ineqs, DEFAULT_MAX_RAYS)
}

/// Convenience helper using `DEFAULT_MAX_RAYS`.
#[inline]
pub fn classify_mixed_sign_default(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    expr: &[i128],
) -> Option<MixedSign> {
    classify_mixed_sign(k, zero_mask, pos_mask, ineqs, expr, DEFAULT_MAX_RAYS)
}
