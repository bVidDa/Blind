//! Exact `BigInt` Double Description pointed cone (promoted on `i128` overflow).

use num_bigint::BigInt;
use num_traits::Signed;

use crate::arith::{combine_pos_big, dot_big};
use crate::dd::{DdAbort, DdConeI128, ZeroSet};
use crate::{Branch, SignPossibilities};

#[derive(Clone, Debug)]
pub(crate) struct RayBig {
    pub(crate) coords: Vec<BigInt>,
    pub(crate) zeros: ZeroSet,
}

/// Exact `BigInt` Double Description pointed cone (promoted on `i128` overflow).
#[derive(Clone, Debug)]
pub struct DdConeBig {
    pub(crate) dim: usize,
    pub(crate) cone_dim: usize,
    pub(crate) num_hyperplanes: usize,
    pub(crate) strict_mask: ZeroSet,
    pub(crate) rays: Vec<RayBig>,
    pub(crate) empty: bool,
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
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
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
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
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
                    &signs, &pos_idx, &neg_idx, h_idx, max_rays, keep_count,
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
        let new_rays =
            self.compute_boundary_rays(&signs, &pos_idx, &neg_idx, h_idx, max_rays, max_keep)?;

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
