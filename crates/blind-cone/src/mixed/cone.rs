//! Incremental stateful homogeneous mixed cone (`MixedCone`) with exact closed-face
//! linear-image H-rep inclusion (`linear_image_satisfies_hrep_closed`).

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_dot_i128, dot_big};
use crate::dd::DdAbort;
use crate::mixed::dd::{
    classify_mixed_simplex_big, is_mixed_feasible_simplex_big, MixedDdBig, MixedDdI128,
};
use crate::mixed::fast::{MixedDim1, MixedDim2Big, MixedDim2I128, MixedPoly3I128, Poly3Abort};
use crate::mixed::MixedSign;
use crate::DEFAULT_MAX_RAYS;

#[derive(Clone, Debug)]
enum MixedBackend {
    Empty,
    OriginOnly,
    Dim1(MixedDim1),
    Dim2I128(MixedDim2I128),
    Dim2Big(MixedDim2Big),
    Dim3I128 {
        poly: Box<MixedPoly3I128>,
        history: Vec<(SmallVec<[i128; 8]>, bool)>,
    },
    DdI128 {
        cone: MixedDdI128,
        history: Vec<(SmallVec<[i128; 8]>, bool)>,
    },
    DdBig {
        cone: MixedDdBig,
        history: Vec<(Vec<BigInt>, bool)>,
    },
    Simplex {
        ge_rows: Vec<Vec<BigInt>>,
        gt_rows: Vec<Vec<BigInt>>,
    },
}

/// Incremental stateful homogeneous cone over `x ∈ R^k_{>= 0}` supporting arbitrary zero faces
/// (`zero_mask`), strictly positive coordinates (`pos_mask`), and mixed non-strict (`>= 0`) /
/// strict (`> 0`) inequalities without rebuilding from scratch on every query or cut.
#[derive(Clone, Debug)]
pub struct MixedCone {
    k: usize,
    active: SmallVec<[usize; 8]>,
    pos_flags: SmallVec<[bool; 8]>,
    max_rays: usize,
    backend: MixedBackend,
}

impl MixedCone {
    /// Construct `{ x ∈ R^k_{>= 0} : x_i == 0 for i in zero_mask, x_i > 0 for i in pos_mask }`.
    pub fn nonneg_orthant(k: usize, zero_mask: u64, pos_mask: u64) -> Self {
        Self::nonneg_orthant_with_max_rays(k, zero_mask, pos_mask, DEFAULT_MAX_RAYS)
    }

    /// Same as `nonneg_orthant`, with an explicit DD ray limit before exact Simplex fallback.
    pub fn nonneg_orthant_with_max_rays(
        k: usize,
        zero_mask: u64,
        pos_mask: u64,
        max_rays: usize,
    ) -> Self {
        let valid_mask = if k >= 64 { u64::MAX } else { (1u64 << k) - 1 };
        let zm = zero_mask & valid_mask;
        let pm = pos_mask & valid_mask;
        if (zm & pm) != 0 {
            return Self {
                k,
                active: SmallVec::new(),
                pos_flags: SmallVec::new(),
                max_rays,
                backend: MixedBackend::Empty,
            };
        }
        let mut active: SmallVec<[usize; 8]> = SmallVec::with_capacity(k);
        let mut pos_flags: SmallVec<[bool; 8]> = SmallVec::with_capacity(k);
        for i in 0..k {
            let is_zero = i < 64 && ((zm >> i) & 1 != 0);
            if !is_zero {
                active.push(i);
                pos_flags.push(i < 64 && ((pm >> i) & 1 != 0));
            }
        }
        let dim = active.len();
        let backend = match dim {
            0 => MixedBackend::OriginOnly,
            1 => MixedBackend::Dim1(MixedDim1::new(pos_flags[0])),
            2 => MixedBackend::Dim2I128(MixedDim2I128::new(pos_flags[0], pos_flags[1])),
            3 => MixedBackend::Dim3I128 {
                poly: Box::new(MixedPoly3I128::nonneg_orthant(
                    pos_flags[0],
                    pos_flags[1],
                    pos_flags[2],
                )),
                history: Vec::new(),
            },
            _ => MixedBackend::DdI128 {
                cone: MixedDdI128::nonneg_orthant(dim, &pos_flags),
                history: Vec::new(),
            },
        };
        Self {
            k,
            active,
            pos_flags,
            max_rays,
            backend,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.k
    }

    #[inline]
    pub fn is_feasible(&self) -> bool {
        match &self.backend {
            MixedBackend::Empty => false,
            MixedBackend::OriginOnly => true,
            MixedBackend::Dim1(c) => c.feasible,
            MixedBackend::Dim2I128(c) => c.is_feasible(),
            MixedBackend::Dim2Big(c) => c.is_feasible(),
            MixedBackend::Dim3I128 { poly, .. } => poly.is_feasible(),
            MixedBackend::DdI128 { cone, .. } => cone.is_feasible(),
            MixedBackend::DdBig { cone, .. } => cone.is_feasible(),
            MixedBackend::Simplex { ge_rows, gt_rows } => {
                is_mixed_feasible_simplex_big(self.active.len(), ge_rows, gt_rows)
            }
        }
    }

    fn build_simplex_from_big_history(
        dim: usize,
        pos_flags: &[bool],
        history: &[(Vec<BigInt>, bool)],
    ) -> MixedBackend {
        let mut ge_rows = Vec::new();
        let mut gt_rows = Vec::new();
        for (i, &p) in pos_flags.iter().enumerate() {
            if p {
                let mut u = vec![BigInt::zero(); dim];
                u[i] = BigInt::from(1u8);
                gt_rows.push(u);
            }
        }
        for (row, strict) in history {
            if *strict {
                gt_rows.push(row.clone());
            } else {
                ge_rows.push(row.clone());
            }
        }
        if is_mixed_feasible_simplex_big(dim, &ge_rows, &gt_rows) {
            MixedBackend::Simplex { ge_rows, gt_rows }
        } else {
            MixedBackend::Empty
        }
    }

    fn build_simplex_from_i128_history(
        dim: usize,
        pos_flags: &[bool],
        history: &[(SmallVec<[i128; 8]>, bool)],
    ) -> MixedBackend {
        let big_hist: Vec<(Vec<BigInt>, bool)> = history
            .iter()
            .map(|(r, st)| (r.iter().map(|&v| BigInt::from(v)).collect(), *st))
            .collect();
        Self::build_simplex_from_big_history(dim, pos_flags, &big_hist)
    }

    /// Intersect this cone in place with `h · x >= 0` (`strict=false`) or `h · x > 0` (`strict=true`).
    /// Returns `true` iff the resulting cone remains feasible.
    pub fn cut_in_place(&mut self, h: &[i128], strict: bool) -> bool {
        debug_assert_eq!(h.len(), self.k);
        if matches!(self.backend, MixedBackend::Empty) {
            return false;
        }
        let dim = self.active.len();
        let mut hp: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
        let mut any_nz = false;
        for &ai in &self.active {
            let v = h[ai];
            if v != 0 {
                any_nz = true;
            }
            hp.push(v);
        }
        if !any_nz {
            if strict {
                self.backend = MixedBackend::Empty;
                return false;
            }
            return self.is_feasible();
        }
        self.cut_projected_i128(hp, strict)
    }

    fn cut_projected_i128(&mut self, hp: SmallVec<[i128; 8]>, strict: bool) -> bool {
        let max_rays = self.max_rays;
        let dim = self.active.len();
        match &mut self.backend {
            MixedBackend::Empty => false,
            MixedBackend::OriginOnly => {
                if strict {
                    self.backend = MixedBackend::Empty;
                    false
                } else {
                    true
                }
            }
            MixedBackend::Dim1(c) => {
                let ok = c.cut(hp[0], strict);
                if !ok {
                    self.backend = MixedBackend::Empty;
                }
                ok
            }
            MixedBackend::Dim2I128(c) => match c.cut(hp[0], hp[1], strict) {
                Some(true) => true,
                Some(false) => {
                    self.backend = MixedBackend::Empty;
                    false
                }
                None => {
                    let mut big = c.to_big();
                    let ok = big.cut(&BigInt::from(hp[0]), &BigInt::from(hp[1]), strict);
                    self.backend = if ok {
                        MixedBackend::Dim2Big(big)
                    } else {
                        MixedBackend::Empty
                    };
                    ok
                }
            },
            MixedBackend::Dim2Big(c) => {
                let ok = c.cut(&BigInt::from(hp[0]), &BigInt::from(hp[1]), strict);
                if !ok {
                    self.backend = MixedBackend::Empty;
                }
                ok
            }
            MixedBackend::Dim3I128 { poly, history } => {
                match poly.cut([hp[0], hp[1], hp[2]], strict) {
                    Ok(true) => {
                        history.push((hp, strict));
                        true
                    }
                    Ok(false) => {
                        self.backend = MixedBackend::Empty;
                        false
                    }
                    Err(Poly3Abort::TooManyHyperplanes) => {
                        let cone = poly.to_dd_i128();
                        let hist = std::mem::take(history);
                        self.backend = MixedBackend::DdI128 {
                            cone,
                            history: hist,
                        };
                        self.cut_projected_i128(hp, strict)
                    }
                    Err(Poly3Abort::Overflow) => {
                        let cone = poly.to_dd_big();
                        let hist: Vec<(Vec<BigInt>, bool)> = history
                            .iter()
                            .map(|(r, st)| (r.iter().map(|&v| BigInt::from(v)).collect(), *st))
                            .collect();
                        self.backend = MixedBackend::DdBig {
                            cone,
                            history: hist,
                        };
                        let hb: Vec<BigInt> = hp.iter().map(|&v| BigInt::from(v)).collect();
                        self.cut_projected_big(hb, strict)
                    }
                }
            }
            MixedBackend::DdI128 { cone, history } => match cone.cut(&hp, strict, max_rays) {
                Ok(true) => {
                    history.push((hp, strict));
                    true
                }
                Ok(false) => {
                    self.backend = MixedBackend::Empty;
                    false
                }
                Err(DdAbort::Overflow) => {
                    let big = cone.to_big();
                    let hist: Vec<(Vec<BigInt>, bool)> = history
                        .iter()
                        .map(|(r, st)| (r.iter().map(|&v| BigInt::from(v)).collect(), *st))
                        .collect();
                    self.backend = MixedBackend::DdBig {
                        cone: big,
                        history: hist,
                    };
                    let hb: Vec<BigInt> = hp.iter().map(|&v| BigInt::from(v)).collect();
                    self.cut_projected_big(hb, strict)
                }
                Err(DdAbort::RayLimitExceeded) => {
                    let mut hist = std::mem::take(history);
                    hist.push((hp, strict));
                    self.backend =
                        Self::build_simplex_from_i128_history(dim, &self.pos_flags, &hist);
                    self.is_feasible()
                }
            },
            MixedBackend::DdBig { .. } | MixedBackend::Simplex { .. } => {
                let hb: Vec<BigInt> = hp.iter().map(|&v| BigInt::from(v)).collect();
                self.cut_projected_big(hb, strict)
            }
        }
    }

    fn cut_projected_big(&mut self, hb: Vec<BigInt>, strict: bool) -> bool {
        let max_rays = self.max_rays;
        let dim = self.active.len();
        match &mut self.backend {
            MixedBackend::Empty => false,
            MixedBackend::OriginOnly => {
                if strict {
                    self.backend = MixedBackend::Empty;
                    false
                } else {
                    true
                }
            }
            MixedBackend::Dim1(c) => {
                let s = if hb[0].is_positive() {
                    1i128
                } else if hb[0].is_negative() {
                    -1i128
                } else {
                    0i128
                };
                let ok = c.cut(s, strict);
                if !ok {
                    self.backend = MixedBackend::Empty;
                }
                ok
            }
            MixedBackend::Dim2I128(c) => {
                let mut big = c.to_big();
                let ok = big.cut(&hb[0], &hb[1], strict);
                self.backend = if ok {
                    MixedBackend::Dim2Big(big)
                } else {
                    MixedBackend::Empty
                };
                ok
            }
            MixedBackend::Dim2Big(c) => {
                let ok = c.cut(&hb[0], &hb[1], strict);
                if !ok {
                    self.backend = MixedBackend::Empty;
                }
                ok
            }
            MixedBackend::Dim3I128 { poly, history } => {
                let cone = poly.to_dd_big();
                let hist: Vec<(Vec<BigInt>, bool)> = history
                    .iter()
                    .map(|(r, st)| (r.iter().map(|&v| BigInt::from(v)).collect(), *st))
                    .collect();
                self.backend = MixedBackend::DdBig {
                    cone,
                    history: hist,
                };
                self.cut_projected_big(hb, strict)
            }
            MixedBackend::DdI128 { cone, history } => {
                let big = cone.to_big();
                let hist: Vec<(Vec<BigInt>, bool)> = history
                    .iter()
                    .map(|(r, st)| (r.iter().map(|&v| BigInt::from(v)).collect(), *st))
                    .collect();
                self.backend = MixedBackend::DdBig {
                    cone: big,
                    history: hist,
                };
                self.cut_projected_big(hb, strict)
            }
            MixedBackend::DdBig { cone, history } => match cone.cut(&hb, strict, max_rays) {
                Ok(true) => {
                    history.push((hb, strict));
                    true
                }
                Ok(false) => {
                    self.backend = MixedBackend::Empty;
                    false
                }
                Err(_) => {
                    let mut hist = std::mem::take(history);
                    hist.push((hb, strict));
                    self.backend =
                        Self::build_simplex_from_big_history(dim, &self.pos_flags, &hist);
                    self.is_feasible()
                }
            },
            MixedBackend::Simplex { ge_rows, gt_rows } => {
                if strict {
                    gt_rows.push(hb);
                } else {
                    ge_rows.push(hb);
                }
                let ok = is_mixed_feasible_simplex_big(dim, ge_rows, gt_rows);
                if !ok {
                    self.backend = MixedBackend::Empty;
                }
                ok
            }
        }
    }

    /// Return a cloned cone intersected with `h · x >= 0` (`strict=false`) or `> 0` (`strict=true`),
    /// or `None` if infeasible.
    #[must_use]
    pub fn with_cut(&self, h: &[i128], strict: bool) -> Option<Self> {
        let mut next = self.clone();
        next.cut_in_place(h, strict).then_some(next)
    }

    /// Return a cloned cone intersected with `h · x == 0`, or `None` if infeasible.
    #[must_use]
    pub fn with_eq_zero(&self, h: &[i128]) -> Option<Self> {
        debug_assert_eq!(h.len(), self.k);
        if matches!(self.backend, MixedBackend::Empty) {
            return None;
        }
        let mut next = self.clone();
        if !next.cut_in_place(h, false) {
            return None;
        }
        let dim = next.active.len();
        let mut neg_hp: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
        let mut overflow = false;
        let mut any_nz = false;
        for &ai in &next.active {
            if let Some(nv) = h[ai].checked_neg() {
                if nv != 0 {
                    any_nz = true;
                }
                neg_hp.push(nv);
            } else {
                overflow = true;
                break;
            }
        }
        if overflow {
            let neg_hb: Vec<BigInt> = next.active.iter().map(|&ai| -BigInt::from(h[ai])).collect();
            next.cut_projected_big(neg_hb, false).then_some(next)
        } else if !any_nz {
            Some(next)
        } else {
            next.cut_projected_i128(neg_hp, false).then_some(next)
        }
    }

    /// Exact 6-way sign classification of `expr · x` across this cone.
    pub fn classify_sign(&self, expr: &[i128]) -> MixedSign {
        debug_assert_eq!(expr.len(), self.k);
        if matches!(self.backend, MixedBackend::Empty | MixedBackend::OriginOnly) {
            return MixedSign::Zero;
        }
        let dim = self.active.len();
        let mut ep: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
        let mut any_nz = false;
        for &ai in &self.active {
            let v = expr[ai];
            if v != 0 {
                any_nz = true;
            }
            ep.push(v);
        }
        if !any_nz {
            return MixedSign::Zero;
        }
        match &self.backend {
            MixedBackend::Empty | MixedBackend::OriginOnly => MixedSign::Zero,
            MixedBackend::Dim1(c) => c.classify(ep[0]),
            MixedBackend::Dim2I128(c) => match c.classify(ep[0], ep[1]) {
                Some(s) => s,
                None => c
                    .to_big()
                    .classify(&BigInt::from(ep[0]), &BigInt::from(ep[1])),
            },
            MixedBackend::Dim2Big(c) => c.classify(&BigInt::from(ep[0]), &BigInt::from(ep[1])),
            MixedBackend::Dim3I128 { poly, .. } => match poly.classify([ep[0], ep[1], ep[2]]) {
                Ok(s) => s,
                Err(_) => {
                    let eb: Vec<BigInt> = ep.iter().map(|&v| BigInt::from(v)).collect();
                    poly.to_dd_big().classify(&eb)
                }
            },
            MixedBackend::DdI128 { cone, .. } => match cone.classify(&ep) {
                Ok(s) => s,
                Err(_) => {
                    let eb: Vec<BigInt> = ep.iter().map(|&v| BigInt::from(v)).collect();
                    cone.to_big().classify(&eb)
                }
            },
            MixedBackend::DdBig { cone, .. } => {
                let eb: Vec<BigInt> = ep.iter().map(|&v| BigInt::from(v)).collect();
                cone.classify(&eb)
            }
            MixedBackend::Simplex { ge_rows, gt_rows } => {
                let eb: Vec<BigInt> = ep.iter().map(|&v| BigInt::from(v)).collect();
                classify_mixed_simplex_big(dim, ge_rows, gt_rows, &eb)
            }
        }
    }

    /// Return primitive extreme rays in full `k`-dimensional coordinates (with `0` at `zero_mask`),
    /// or `None` if backed by `BigInt` or `Simplex`.
    pub fn rays_i128(&self) -> Option<Vec<Vec<i128>>> {
        let embed = |active_ray: &[i128]| -> Vec<i128> {
            let mut full = vec![0i128; self.k];
            for (&ai, &v) in self.active.iter().zip(active_ray.iter()) {
                full[ai] = v;
            }
            full
        };
        match &self.backend {
            MixedBackend::Empty | MixedBackend::OriginOnly => Some(Vec::new()),
            MixedBackend::Dim1(c) => {
                if c.feasible && c.has_pos {
                    Some(vec![embed(&[1])])
                } else {
                    Some(Vec::new())
                }
            }
            MixedBackend::Dim2I128(c) => {
                let (rays, _, _) = c.rays_with_strict();
                Some(rays.iter().map(|r| embed(r)).collect())
            }
            MixedBackend::Dim3I128 { poly, .. } => {
                Some(poly.verts.iter().map(|v| embed(&v.coords)).collect())
            }
            MixedBackend::DdI128 { cone, .. } => {
                Some(cone.rays.iter().map(|r| embed(&r.coords)).collect())
            }
            MixedBackend::Dim2Big(_)
            | MixedBackend::DdBig { .. }
            | MixedBackend::Simplex { .. } => None,
        }
    }

    /// Exact closed/mixed-face inclusion check: does `M(x) ∈ Target` hold for ALL `x ∈ self`?
    ///
    /// Directly tests mapped extreme rays `M r_i` in `i128` (zero `canonical_extreme_rays`,
    /// zero `BigInt` on non-overflowing cones) using exact boundary-ray strictness verification:
    /// - Non-strict `u · (M x) >= 0` iff `u · (M r_i) >= 0` for all rays `r_i`.
    /// - Zero `u · (M x) == 0` iff `u · (M r_i) == 0` for all rays `r_i`.
    /// - Strict `u · (M x) > 0` iff `u · (M r_i) >= 0` for all `r_i` AND the zero-face ray subset
    ///   `{ i : u · (M r_i) == 0 }` does NOT satisfy all strict constraints of `self`.
    ///
    /// Returns `None` only on dimension mismatch or when `self` is in `Simplex` fallback mode.
    pub fn linear_image_satisfies_hrep_closed(
        &self,
        matrix: &[&[i128]],
        target_zero_mask: u64,
        target_pos_mask: u64,
        target_ineqs: &[(&[i128], bool)],
    ) -> Option<bool> {
        let target_dim = matrix.len();
        if matrix.iter().any(|row| row.len() != self.k)
            || target_ineqs.iter().any(|&(u, _)| u.len() != target_dim)
        {
            return None;
        }
        if !self.is_feasible() {
            return Some(false);
        }
        let valid_tmask = if target_dim >= 64 {
            u64::MAX
        } else {
            (1u64 << target_dim) - 1
        };
        let tzm = target_zero_mask & valid_tmask;
        let tpm = target_pos_mask & valid_tmask;
        if (tzm & tpm) != 0 {
            return Some(false);
        }

        let origin_satisfies = || -> bool { tpm == 0 && target_ineqs.iter().all(|&(_, st)| !st) };

        match &self.backend {
            MixedBackend::Empty => Some(false),
            MixedBackend::OriginOnly => Some(origin_satisfies()),
            MixedBackend::Dim1(c) => {
                if !c.has_pos {
                    return Some(origin_satisfies());
                }
                let rays: [&[i128]; 1] = [&[1i128]];
                let sub_ok = |idx: &[usize]| -> bool { !c.has_strict || !idx.is_empty() };
                match check_mapped_rays_i128(
                    &self.active,
                    &rays,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    sub_ok,
                ) {
                    Ok(res) => Some(res),
                    Err(()) => {
                        let rb = vec![vec![BigInt::from(1u8)]];
                        Some(check_mapped_rays_big(
                            &self.active,
                            &rb,
                            matrix,
                            tzm,
                            tpm,
                            target_ineqs,
                            sub_ok,
                        ))
                    }
                }
            }
            MixedBackend::Dim2I128(c) => {
                let (rays_arr, zeros, sm) = c.rays_with_strict();
                if rays_arr.is_empty() {
                    return Some(origin_satisfies());
                }
                let ray_slices: SmallVec<[&[i128]; 2]> =
                    rays_arr.iter().map(|r| r.as_slice()).collect();
                let sub_ok = |idx: &[usize]| -> bool {
                    if !c.has_strict {
                        return true;
                    }
                    if idx.is_empty() {
                        return false;
                    }
                    let common = idx.iter().fold(u64::MAX, |acc, &i| acc & zeros[i]);
                    (common & sm) == 0
                };
                match check_mapped_rays_i128(
                    &self.active,
                    &ray_slices,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    sub_ok,
                ) {
                    Ok(res) => Some(res),
                    Err(()) => {
                        let rb: Vec<Vec<BigInt>> = rays_arr
                            .iter()
                            .map(|r| r.iter().map(|&v| BigInt::from(v)).collect())
                            .collect();
                        Some(check_mapped_rays_big(
                            &self.active,
                            &rb,
                            matrix,
                            tzm,
                            tpm,
                            target_ineqs,
                            sub_ok,
                        ))
                    }
                }
            }
            MixedBackend::Dim2Big(c) => {
                let dd = c.to_dd_big();
                if dd.rays.is_empty() {
                    return Some(origin_satisfies());
                }
                let rb: Vec<Vec<BigInt>> = dd.rays.iter().map(|r| r.coords.clone()).collect();
                Some(check_mapped_rays_big(
                    &self.active,
                    &rb,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    |idx| dd.subset_satisfies_strict(idx),
                ))
            }
            MixedBackend::Dim3I128 { poly, .. } => {
                if poly.verts.is_empty() {
                    return Some(origin_satisfies());
                }
                let ray_slices: SmallVec<[&[i128]; 16]> =
                    poly.verts.iter().map(|v| v.coords.as_slice()).collect();
                let sub_ok = |idx: &[usize]| poly.subset_satisfies_strict(idx);
                match check_mapped_rays_i128(
                    &self.active,
                    &ray_slices,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    sub_ok,
                ) {
                    Ok(res) => Some(res),
                    Err(()) => {
                        let rb: Vec<Vec<BigInt>> = poly
                            .verts
                            .iter()
                            .map(|v| v.coords.iter().map(|&x| BigInt::from(x)).collect())
                            .collect();
                        Some(check_mapped_rays_big(
                            &self.active,
                            &rb,
                            matrix,
                            tzm,
                            tpm,
                            target_ineqs,
                            sub_ok,
                        ))
                    }
                }
            }
            MixedBackend::DdI128 { cone, .. } => {
                if cone.rays.is_empty() {
                    return Some(origin_satisfies());
                }
                let ray_slices: SmallVec<[&[i128]; 32]> =
                    cone.rays.iter().map(|r| r.coords.as_slice()).collect();
                let sub_ok = |idx: &[usize]| cone.subset_satisfies_strict(idx);
                match check_mapped_rays_i128(
                    &self.active,
                    &ray_slices,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    sub_ok,
                ) {
                    Ok(res) => Some(res),
                    Err(()) => {
                        let rb: Vec<Vec<BigInt>> = cone
                            .rays
                            .iter()
                            .map(|r| r.coords.iter().map(|&x| BigInt::from(x)).collect())
                            .collect();
                        Some(check_mapped_rays_big(
                            &self.active,
                            &rb,
                            matrix,
                            tzm,
                            tpm,
                            target_ineqs,
                            sub_ok,
                        ))
                    }
                }
            }
            MixedBackend::DdBig { cone, .. } => {
                if cone.rays.is_empty() {
                    return Some(origin_satisfies());
                }
                let rb: Vec<Vec<BigInt>> = cone.rays.iter().map(|r| r.coords.clone()).collect();
                Some(check_mapped_rays_big(
                    &self.active,
                    &rb,
                    matrix,
                    tzm,
                    tpm,
                    target_ineqs,
                    |idx| cone.subset_satisfies_strict(idx),
                ))
            }
            MixedBackend::Simplex { .. } => None,
        }
    }
}

fn check_mapped_rays_i128<F>(
    active: &[usize],
    rays: &[&[i128]],
    matrix: &[&[i128]],
    target_zero_mask: u64,
    target_pos_mask: u64,
    target_ineqs: &[(&[i128], bool)],
    subset_satisfies_strict: F,
) -> Result<bool, ()>
where
    F: Fn(&[usize]) -> bool,
{
    let target_dim = matrix.len();
    let m = rays.len();
    let mut mapped: SmallVec<[SmallVec<[i128; 8]>; 32]> = SmallVec::with_capacity(m);

    for r in rays {
        let mut y: SmallVec<[i128; 8]> = SmallVec::with_capacity(target_dim);
        for (t, row) in matrix.iter().enumerate() {
            let mut acc: i128 = 0;
            for (&ai, &rv) in active.iter().zip(r.iter()) {
                let mv = row[ai];
                if mv != 0 && rv != 0 {
                    let prod = mv.checked_mul(rv).ok_or(())?;
                    acc = acc.checked_add(prod).ok_or(())?;
                }
            }
            if acc < 0 {
                return Ok(false);
            }
            if t < 64 && ((target_zero_mask >> t) & 1 != 0) && acc != 0 {
                return Ok(false);
            }
            y.push(acc);
        }
        mapped.push(y);
    }

    let mut zero_idx: SmallVec<[usize; 32]> = SmallVec::new();
    for t in 0..target_dim {
        if t < 64 && ((target_pos_mask >> t) & 1 != 0) {
            zero_idx.clear();
            for (i, y) in mapped.iter().enumerate() {
                if y[t] == 0 {
                    zero_idx.push(i);
                }
            }
            if subset_satisfies_strict(&zero_idx) {
                return Ok(false);
            }
        }
    }

    for &(u, strict) in target_ineqs {
        zero_idx.clear();
        for (i, y) in mapped.iter().enumerate() {
            let s = checked_dot_i128(u, y).ok_or(())?;
            if s < 0 {
                return Ok(false);
            }
            if strict && s == 0 {
                zero_idx.push(i);
            }
        }
        if strict && subset_satisfies_strict(&zero_idx) {
            return Ok(false);
        }
    }

    Ok(true)
}

fn check_mapped_rays_big<F>(
    active: &[usize],
    rays: &[Vec<BigInt>],
    matrix: &[&[i128]],
    target_zero_mask: u64,
    target_pos_mask: u64,
    target_ineqs: &[(&[i128], bool)],
    subset_satisfies_strict: F,
) -> bool
where
    F: Fn(&[usize]) -> bool,
{
    let target_dim = matrix.len();
    let m = rays.len();
    let mut mapped: Vec<Vec<BigInt>> = Vec::with_capacity(m);

    for r in rays {
        let mut y = Vec::with_capacity(target_dim);
        for (t, row) in matrix.iter().enumerate() {
            let mut acc = BigInt::zero();
            for (&ai, rv) in active.iter().zip(r.iter()) {
                let mv = row[ai];
                if mv != 0 && !rv.is_zero() {
                    acc += BigInt::from(mv) * rv;
                }
            }
            if acc.is_negative() {
                return false;
            }
            if t < 64 && ((target_zero_mask >> t) & 1 != 0) && !acc.is_zero() {
                return false;
            }
            y.push(acc);
        }
        mapped.push(y);
    }

    let mut zero_idx: Vec<usize> = Vec::new();
    for t in 0..target_dim {
        if t < 64 && ((target_pos_mask >> t) & 1 != 0) {
            zero_idx.clear();
            for (i, y) in mapped.iter().enumerate() {
                if y[t].is_zero() {
                    zero_idx.push(i);
                }
            }
            if subset_satisfies_strict(&zero_idx) {
                return false;
            }
        }
    }

    for &(u, strict) in target_ineqs {
        let ub: Vec<BigInt> = u.iter().map(|&v| BigInt::from(v)).collect();
        zero_idx.clear();
        for (i, y) in mapped.iter().enumerate() {
            let s = dot_big(&ub, y);
            if s.is_negative() {
                return false;
            }
            if strict && s.is_zero() {
                zero_idx.push(i);
            }
        }
        if strict && subset_satisfies_strict(&zero_idx) {
            return false;
        }
    }

    true
}
