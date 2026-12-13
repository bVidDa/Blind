//! `blind-cone`: Exact zero-float homogeneous cone & delta-path sign resolver.
//!
//! Designed as a fast, zero-external-C-dependency Rust replacement for `pycddlib` (`cdd.gmp`)
//! on homogeneous hyperplane systems passing through the origin over the strictly positive
//! orthant `x ∈ R^n_{> 0}`.
//!
//! Architecture (5 layered fast paths, 100% exact):
//! - Layer 0: Trivial uniform sign on `x > 0` (`O(n)`).
//! - Layer 1: Primitive `gcd` canonicalization & direct path match (`O(|path|)`).
//! - Layer 2: Connected-component variable projection (`u128` bitmask fast path).
//! - Layer 3: Exact `EQ` subspace elimination via RREF (`eq_reduce.rs`).
//! - Layer 4: Dimension-specialized exact solvers (`i128` fast lane + `BigInt` fallback):
//!   - `d_eff == 1`: scalar check.
//!   - `d_eff == 2`: exact rational slope interval `t = x0 / x1` (`dim2.rs`, `< 20 ns`).
//!   - `d_eff == 3`: cyclic Sutherland–Hodgman polygon clipping in the 2-simplex (`dim3.rs`).
//!   - `d_eff >= 4`: incremental Motzkin–Burger / Fukuda–Prodon Double Description (`dd.rs`),
//!     with exact Phase-I Bland Simplex fallback (`simplex.rs`) if `num_rays > max_rays`.

pub mod arith;
pub mod dd;
pub mod dim2;
pub mod dim3;
pub mod eq_reduce;
pub mod mixed;
pub mod router;
pub mod simplex;

pub use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{normalize_big_vec, proportional_sign_i128};
use crate::dd::{DdAbort, DdConeBig, DdConeI128};
use crate::dim2::{solve_dim2_big, solve_dim2_i128};
use crate::dim3::{solve_dim3_big, solve_dim3_i128};
use crate::eq_reduce::{reduce_equalities, try_reduce_single_eq_i128, EqReduction};
use crate::simplex::{find_interior_point_simplex_big, is_feasible_big, query_sign_simplex_big};

/// Default maximum extreme rays before DD falls back to exact Simplex.
pub const DEFAULT_MAX_RAYS: usize = 256;

/// Branch relation of a homogeneous guard `delta · x <rel> 0`.
/// Numeric values match `legacy_pid_system.analyze.{LT, EQ, GT}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Branch {
    Lt = 1,
    Eq = 2,
    Gt = 3,
}

impl Branch {
    #[inline]
    pub const fn flip(self) -> Self {
        match self {
            Branch::Lt => Branch::Gt,
            Branch::Eq => Branch::Eq,
            Branch::Gt => Branch::Lt,
        }
    }

    #[inline]
    pub const fn from_u8(code: u8) -> Option<Self> {
        match code {
            1 => Some(Branch::Lt),
            2 => Some(Branch::Eq),
            3 => Some(Branch::Gt),
            _ => None,
        }
    }
}

/// Exact feasibility of `delta · x < 0`, `== 0`, `> 0` on the strict path domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SignPossibilities {
    pub lt: bool,
    pub eq: bool,
    pub gt: bool,
}

impl SignPossibilities {
    pub const EMPTY: Self = Self {
        lt: false,
        eq: false,
        gt: false,
    };
    pub const ONLY_LT: Self = Self {
        lt: true,
        eq: false,
        gt: false,
    };
    pub const ONLY_EQ: Self = Self {
        lt: false,
        eq: true,
        gt: false,
    };
    pub const ONLY_GT: Self = Self {
        lt: false,
        eq: false,
        gt: true,
    };
    pub const ALL: Self = Self {
        lt: true,
        eq: true,
        gt: true,
    };

    #[inline]
    pub const fn is_empty(self) -> bool {
        !self.lt && !self.eq && !self.gt
    }

    #[inline]
    pub const fn forced_branch(self) -> Option<Branch> {
        match (self.lt, self.eq, self.gt) {
            (true, false, false) => Some(Branch::Lt),
            (false, true, false) => Some(Branch::Eq),
            (false, false, true) => Some(Branch::Gt),
            _ => None,
        }
    }

    #[inline]
    pub const fn flip(self) -> Self {
        Self {
            lt: self.gt,
            eq: self.eq,
            gt: self.lt,
        }
    }

    #[inline]
    pub const fn as_tuple(self) -> (bool, bool, bool) {
        (self.lt, self.eq, self.gt)
    }
}

/// High-level outcome matching `_delta_sign(delta, path)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeltaSign {
    Forced(Branch),
    Unforced,
    InfeasiblePath,
}

/// Options controlling path feasibility checks and DD ray limits.
#[derive(Clone, Copy, Debug)]
pub struct ResolveOptions {
    /// If `true` (default, matching `legacy_pid_system.analyze._delta_sign`), assumes the
    /// parent `path` is already known to be feasible and skips disconnected components.
    /// Set to `false` to validate global feasibility of arbitrary unverified paths.
    pub assume_path_feasible: bool,
    /// Maximum extreme rays allowed in Double Description before falling back to Simplex.
    pub max_rays: usize,
}

impl Default for ResolveOptions {
    fn default() -> Self {
        Self {
            assume_path_feasible: true,
            max_rays: DEFAULT_MAX_RAYS,
        }
    }
}

/// Borrowed homogeneous path constraint `(delta, branch)`.
#[derive(Clone, Copy, Debug)]
pub struct PathConstraint<'a> {
    pub delta: &'a [i128],
    pub branch: Branch,
}

impl<'a> PathConstraint<'a> {
    #[inline]
    pub const fn new(delta: &'a [i128], branch: Branch) -> Self {
        Self { delta, branch }
    }
}

/// Trivial sign of `v · x` over `x ∈ R^n_{> 0}` (`None` if mixed signs).
#[inline]
fn trivial_sign_i128(v: &[i128]) -> Option<Branch> {
    let mut has_pos = false;
    let mut has_neg = false;
    for &x in v {
        if x > 0 {
            has_pos = true;
            if has_neg {
                return None;
            }
        } else if x < 0 {
            has_neg = true;
            if has_pos {
                return None;
            }
        }
    }
    Some(match (has_neg, has_pos) {
        (false, false) => Branch::Eq,
        (true, false) => Branch::Lt,
        (false, true) => Branch::Gt,
        (true, true) => unreachable!(),
    })
}

#[inline]
fn trivial_sign_big(v: &[BigInt]) -> Option<Branch> {
    let mut has_pos = false;
    let mut has_neg = false;
    for x in v {
        if x.is_positive() {
            has_pos = true;
            if has_neg {
                return None;
            }
        } else if x.is_negative() {
            has_neg = true;
            if has_pos {
                return None;
            }
        }
    }
    Some(match (has_neg, has_pos) {
        (false, false) => Branch::Eq,
        (true, false) => Branch::Lt,
        (false, true) => Branch::Gt,
        (true, true) => unreachable!(),
    })
}

/// Solve a reduced system with NO equalities (`strict_gt`: `h · y > 0` over `y > 0`) in `i128`
/// using stack-backed `SmallVec` rows (zero heap allocations for typical dimensions).
fn solve_strict_i128_sv(
    dim: usize,
    strict_gt: &[SmallVec<[i128; 8]>],
    delta: &[i128],
    max_rays: usize,
) -> SignPossibilities {
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }

    // Fast scalar check for d == 1.
    if dim == 1 {
        for h in strict_gt {
            if h[0] <= 0 {
                return SignPossibilities::EMPTY;
            }
        }
        return match delta[0].cmp(&0) {
            std::cmp::Ordering::Less => SignPossibilities::ONLY_LT,
            std::cmp::Ordering::Equal => SignPossibilities::ONLY_EQ,
            std::cmp::Ordering::Greater => SignPossibilities::ONLY_GT,
        };
    }

    if dim == 2 {
        let mut h2: SmallVec<[[i128; 2]; 24]> = SmallVec::with_capacity(strict_gt.len());
        for h in strict_gt {
            h2.push([h[0], h[1]]);
        }
        if let Some(res) = solve_dim2_i128(&h2, [delta[0], delta[1]]) {
            return res;
        }
        let h2_big: Vec<[BigInt; 2]> = strict_gt
            .iter()
            .map(|h| [BigInt::from(h[0]), BigInt::from(h[1])])
            .collect();
        let d2_big = [BigInt::from(delta[0]), BigInt::from(delta[1])];
        return solve_dim2_big(&h2_big, &d2_big);
    }

    if dim == 3 {
        let mut h3: SmallVec<[[i128; 3]; 24]> = SmallVec::with_capacity(strict_gt.len());
        for h in strict_gt {
            h3.push([h[0], h[1], h[2]]);
        }
        if let Some(res) = solve_dim3_i128(&h3, [delta[0], delta[1], delta[2]]) {
            return res;
        }
        let h3_big: Vec<[BigInt; 3]> = strict_gt
            .iter()
            .map(|h| [BigInt::from(h[0]), BigInt::from(h[1]), BigInt::from(h[2])])
            .collect();
        let d3_big = [
            BigInt::from(delta[0]),
            BigInt::from(delta[1]),
            BigInt::from(delta[2]),
        ];
        return solve_dim3_big(&h3_big, &d3_big);
    }

    // d >= 4: incremental Double Description in i128, with BigInt & Simplex fallbacks.
    let mut cone = DdConeI128::positive_orthant(dim);
    let mut overflow_at: Option<usize> = None;
    let mut ray_limit_hit = false;

    for (idx, h) in strict_gt.iter().enumerate() {
        match cone.intersect_in_place(h, Branch::Gt, max_rays) {
            Ok(()) => {
                if cone.is_empty() {
                    return SignPossibilities::EMPTY;
                }
            }
            Err(DdAbort::Overflow) => {
                overflow_at = Some(idx);
                break;
            }
            Err(DdAbort::RayLimitExceeded) => {
                ray_limit_hit = true;
                break;
            }
        }
    }

    if !ray_limit_hit && overflow_at.is_none() {
        match cone.query_sign(delta) {
            Ok(res) => return res,
            Err(DdAbort::Overflow) => overflow_at = Some(strict_gt.len()),
            Err(DdAbort::RayLimitExceeded) => ray_limit_hit = true,
        }
    }

    if let Some(start_idx) = overflow_at {
        let mut big_cone = cone.to_big();
        for h in &strict_gt[start_idx..] {
            let hb: Vec<BigInt> = h.iter().map(|&v| BigInt::from(v)).collect();
            match big_cone.intersect_in_place(&hb, Branch::Gt, max_rays) {
                Ok(()) => {
                    if big_cone.is_empty() {
                        return SignPossibilities::EMPTY;
                    }
                }
                Err(DdAbort::RayLimitExceeded) | Err(DdAbort::Overflow) => {
                    ray_limit_hit = true;
                    break;
                }
            }
        }
        if !ray_limit_hit {
            let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
            return big_cone.query_sign(&db);
        }
    }

    // Final exact safety net: Phase-I Bland Simplex.
    let gt_big: Vec<Vec<BigInt>> = strict_gt
        .iter()
        .map(|h| h.iter().map(|&v| BigInt::from(v)).collect())
        .collect();
    let d_big: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
    query_sign_simplex_big(dim, &[], &gt_big, &d_big)
}

fn solve_strict_i128(
    dim: usize,
    strict_gt: &[Vec<i128>],
    delta: &[i128],
    max_rays: usize,
) -> SignPossibilities {
    let sv: SmallVec<[SmallVec<[i128; 8]>; 24]> =
        strict_gt.iter().map(|r| SmallVec::from_slice(r)).collect();
    solve_strict_i128_sv(dim, &sv, delta, max_rays)
}

/// Solve a reduced system with NO equalities in `BigInt`.
fn solve_strict_big(
    dim: usize,
    strict_gt: &[Vec<BigInt>],
    delta: &[BigInt],
    max_rays: usize,
) -> SignPossibilities {
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }
    if dim == 1 {
        for h in strict_gt {
            if !h[0].is_positive() {
                return SignPossibilities::EMPTY;
            }
        }
        return if delta[0].is_negative() {
            SignPossibilities::ONLY_LT
        } else if delta[0].is_positive() {
            SignPossibilities::ONLY_GT
        } else {
            SignPossibilities::ONLY_EQ
        };
    }
    if dim == 2 {
        let h2: Vec<[BigInt; 2]> = strict_gt
            .iter()
            .map(|h| [h[0].clone(), h[1].clone()])
            .collect();
        return solve_dim2_big(&h2, &[delta[0].clone(), delta[1].clone()]);
    }
    if dim == 3 {
        let h3: Vec<[BigInt; 3]> = strict_gt
            .iter()
            .map(|h| [h[0].clone(), h[1].clone(), h[2].clone()])
            .collect();
        return solve_dim3_big(&h3, &[delta[0].clone(), delta[1].clone(), delta[2].clone()]);
    }

    let mut cone = DdConeBig::positive_orthant(dim);
    for h in strict_gt {
        match cone.intersect_in_place(h, Branch::Gt, max_rays) {
            Ok(()) => {
                if cone.is_empty() {
                    return SignPossibilities::EMPTY;
                }
            }
            Err(_) => {
                return query_sign_simplex_big(dim, &[], strict_gt, delta);
            }
        }
    }
    cone.query_sign(delta)
}

/// Solve a single projected connected component directly from `(vars, rows)` with zero heap Vec-of-Vecs!
fn solve_projected_component(
    vars: &[usize],
    rows: &[usize],
    path: &[PathConstraint<'_>],
    delta_full: &[i128],
    assume_feasible: bool,
    max_rays: usize,
) -> SignPossibilities {
    let dim = vars.len();
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }

    let mut delta: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
    for &vi in vars {
        delta.push(delta_full[vi]);
    }

    if rows.is_empty() {
        return match trivial_sign_i128(&delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    // Ultra-fast zero-copy path for dim == 2 without any EQ constraints.
    if dim == 2 && rows.iter().all(|&ri| path[ri].branch != Branch::Eq) {
        let (v0, v1) = (vars[0], vars[1]);
        let mut h2: SmallVec<[[i128; 2]; 24]> = SmallVec::with_capacity(rows.len());
        let mut ok = true;
        for &ri in rows {
            let c = path[ri];
            let (a, b) = (c.delta[v0], c.delta[v1]);
            if c.branch == Branch::Gt {
                h2.push([a, b]);
            } else if let (Some(na), Some(nb)) = (a.checked_neg(), b.checked_neg()) {
                h2.push([na, nb]);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if let Some(res) = solve_dim2_i128(&h2, [delta[0], delta[1]]) {
                return res;
            }
        }
    }

    // Ultra-fast zero-copy path for dim == 3 without any EQ constraints.
    if dim == 3 && rows.iter().all(|&ri| path[ri].branch != Branch::Eq) {
        let (v0, v1, v2) = (vars[0], vars[1], vars[2]);
        let mut h3: SmallVec<[[i128; 3]; 24]> = SmallVec::with_capacity(rows.len());
        let mut ok = true;
        for &ri in rows {
            let c = path[ri];
            let (a, b, e) = (c.delta[v0], c.delta[v1], c.delta[v2]);
            if c.branch == Branch::Gt {
                h3.push([a, b, e]);
            } else if let (Some(na), Some(nb), Some(ne)) =
                (a.checked_neg(), b.checked_neg(), e.checked_neg())
            {
                h3.push([na, nb, ne]);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if let Some(res) = solve_dim3_i128(&h3, [delta[0], delta[1], delta[2]]) {
                return res;
            }
        }
    }

    let mut eq_rows: SmallVec<[SmallVec<[i128; 8]>; 4]> = SmallVec::new();
    let mut strict_gt: SmallVec<[SmallVec<[i128; 8]>; 24]> = SmallVec::new();
    let mut needs_big_gt = false;

    for &ri in rows {
        let c = path[ri];
        let mut d: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
        for &vi in vars {
            d.push(c.delta[vi]);
        }
        match c.branch {
            Branch::Eq => match trivial_sign_i128(&d) {
                Some(Branch::Eq) => continue,
                Some(Branch::Lt) | Some(Branch::Gt) => return SignPossibilities::EMPTY,
                None => eq_rows.push(d),
            },
            Branch::Gt => match trivial_sign_i128(&d) {
                Some(Branch::Gt) => continue,
                Some(Branch::Lt) | Some(Branch::Eq) => return SignPossibilities::EMPTY,
                None => strict_gt.push(d),
            },
            Branch::Lt => match trivial_sign_i128(&d) {
                Some(Branch::Lt) => continue,
                Some(Branch::Gt) | Some(Branch::Eq) => return SignPossibilities::EMPTY,
                None => {
                    for x in &mut d {
                        if let Some(nx) = x.checked_neg() {
                            *x = nx;
                        } else {
                            needs_big_gt = true;
                            break;
                        }
                    }
                    if !needs_big_gt {
                        strict_gt.push(d);
                    }
                }
            },
        }
    }

    if needs_big_gt {
        let eq_big: Vec<Vec<BigInt>> = rows
            .iter()
            .filter(|&&ri| path[ri].branch == Branch::Eq)
            .map(|&ri| {
                vars.iter()
                    .map(|&vi| BigInt::from(path[ri].delta[vi]))
                    .collect()
            })
            .collect();
        let gt_big: Vec<Vec<BigInt>> = rows
            .iter()
            .filter(|&&ri| path[ri].branch != Branch::Eq)
            .map(|&ri| {
                let c = path[ri];
                if c.branch == Branch::Gt {
                    vars.iter().map(|&vi| BigInt::from(c.delta[vi])).collect()
                } else {
                    vars.iter().map(|&vi| -BigInt::from(c.delta[vi])).collect()
                }
            })
            .collect();
        let d_big: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
        return query_sign_simplex_big(dim, &eq_big, &gt_big, &d_big);
    }

    // Layer 3: exact equality elimination (with zero-heap 1-EQ fast path!).
    if !eq_rows.is_empty() {
        if eq_rows.len() == 1 {
            if let Some(res) = try_reduce_single_eq_i128(dim, &eq_rows[0], &strict_gt, &delta) {
                let Some(red) = res else {
                    return SignPossibilities::EMPTY;
                };
                let (rdim, rgt, rdelta) = (red.dim, red.strict_gt, red.delta);
                if let Some(triv) = trivial_sign_i128(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let zero_d: SmallVec<[i128; 8]> = SmallVec::from_elem(0, rdim);
                    let feas = !solve_strict_i128_sv(rdim, &rgt, &zero_d, max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                return solve_strict_i128_sv(rdim, &rgt, &rdelta, max_rays);
            }
        }

        let eq_vecs: Vec<Vec<i128>> = eq_rows.iter().map(|r| r.to_vec()).collect();
        let gt_vecs: Vec<Vec<i128>> = strict_gt.iter().map(|r| r.to_vec()).collect();
        return match reduce_equalities(dim, &eq_vecs, &gt_vecs, &delta) {
            EqReduction::Infeasible => SignPossibilities::EMPTY,
            EqReduction::ReducedI128 {
                dim: rdim,
                strict_gt: rgt,
                delta: rdelta,
            } => {
                if let Some(triv) = trivial_sign_i128(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let feas = !solve_strict_i128(rdim, &rgt, &vec![0; rdim], max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                solve_strict_i128(rdim, &rgt, &rdelta, max_rays)
            }
            EqReduction::ReducedBig {
                dim: rdim,
                strict_gt: rgt,
                delta: rdelta,
            } => {
                if let Some(triv) = trivial_sign_big(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let zero_d = vec![BigInt::zero(); rdim];
                    let feas = !solve_strict_big(rdim, &rgt, &zero_d, max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                solve_strict_big(rdim, &rgt, &rdelta, max_rays)
            }
        };
    }

    if let Some(triv) = trivial_sign_i128(&delta) {
        if assume_feasible || strict_gt.is_empty() {
            return match triv {
                Branch::Lt => SignPossibilities::ONLY_LT,
                Branch::Eq => SignPossibilities::ONLY_EQ,
                Branch::Gt => SignPossibilities::ONLY_GT,
            };
        }
    }

    solve_strict_i128_sv(dim, &strict_gt, &delta, max_rays)
}

/// Extract connected component of variables & constraints starting from `seed_vars` (`n <= 128`).
fn collect_component_small(
    n: usize,
    mut used_mask: u128,
    path: &[PathConstraint<'_>],
    consumed: &mut [bool],
) -> (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) {
    let mut row_masks: SmallVec<[u128; 32]> = SmallVec::with_capacity(path.len());
    for c in path {
        let mut m = 0u128;
        for (i, &v) in c.delta.iter().enumerate() {
            if v != 0 {
                m |= 1u128 << i;
            }
        }
        row_masks.push(m);
    }

    let mut chosen_rows: SmallVec<[usize; 32]> = SmallVec::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (idx, &rm) in row_masks.iter().enumerate() {
            if consumed[idx] {
                continue;
            }
            if (rm & used_mask) != 0 {
                consumed[idx] = true;
                chosen_rows.push(idx);
                if (rm & !used_mask) != 0 {
                    used_mask |= rm;
                    changed = true;
                }
            }
        }
    }

    let mut vars: SmallVec<[usize; 16]> = SmallVec::new();
    let mut bits = used_mask;
    while bits != 0 {
        let tz = bits.trailing_zeros() as usize;
        if tz < n {
            vars.push(tz);
        }
        bits &= bits - 1;
    }
    (vars, chosen_rows)
}

/// Generic connected-component collector for arbitrary `n > 128`.
fn collect_component_large(
    n: usize,
    mut used: Vec<bool>,
    path: &[PathConstraint<'_>],
    consumed: &mut [bool],
) -> (Vec<usize>, Vec<usize>) {
    let mut chosen_rows = Vec::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (idx, c) in path.iter().enumerate() {
            if consumed[idx] {
                continue;
            }
            let touches = c.delta.iter().enumerate().any(|(i, &v)| v != 0 && used[i]);
            if touches {
                consumed[idx] = true;
                chosen_rows.push(idx);
                for (i, &v) in c.delta.iter().enumerate() {
                    if v != 0 && !used[i] {
                        used[i] = true;
                        changed = true;
                    }
                }
            }
        }
    }
    let vars: Vec<usize> = (0..n).filter(|&i| used[i]).collect();
    (vars, chosen_rows)
}

/// Check exact strict feasibility of a homogeneous `path` over `x ∈ R^n_{> 0}`.
pub fn path_is_feasible(dim: usize, path: &[PathConstraint<'_>], max_rays: usize) -> bool {
    if dim == 0 {
        return false;
    }
    if path.is_empty() {
        return true;
    }
    let mut consumed = vec![false; path.len()];
    for start_idx in 0..path.len() {
        if consumed[start_idx] {
            continue;
        }
        let c0 = path[start_idx];
        // Handle all-zero constraint directly.
        if c0.delta.iter().all(|&v| v == 0) {
            consumed[start_idx] = true;
            if c0.branch != Branch::Eq {
                return false;
            }
            continue;
        }
        let (vars, rows): (Vec<usize>, Vec<usize>) = if dim <= 128 {
            let mut seed = 0u128;
            for (i, &v) in c0.delta.iter().enumerate() {
                if v != 0 {
                    seed |= 1u128 << i;
                }
            }
            let (v, r) = collect_component_small(dim, seed, path, &mut consumed);
            (v.into_vec(), r.into_vec())
        } else {
            let mut seed = vec![false; dim];
            for (i, &v) in c0.delta.iter().enumerate() {
                if v != 0 {
                    seed[i] = true;
                }
            }
            collect_component_large(dim, seed, path, &mut consumed)
        };
        let zero_full = vec![0i128; dim];
        if solve_projected_component(&vars, &rows, path, &zero_full, false, max_rays).is_empty() {
            return false;
        }
    }
    true
}

/// Exact stateless query for `(can_lt, can_eq, can_gt)` of `delta · x` given `path` over `x > 0`.
pub fn query_sign_possibilities(
    delta: &[i128],
    path: &[PathConstraint<'_>],
    options: ResolveOptions,
) -> SignPossibilities {
    let n = delta.len();
    if n == 0 {
        return SignPossibilities::EMPTY;
    }

    // Layer 0: trivial sign when path is empty or assumed feasible.
    if path.is_empty() {
        return match trivial_sign_i128(delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    if options.assume_path_feasible {
        if let Some(triv) = trivial_sign_i128(delta) {
            return match triv {
                Branch::Lt => SignPossibilities::ONLY_LT,
                Branch::Eq => SignPossibilities::ONLY_EQ,
                Branch::Gt => SignPossibilities::ONLY_GT,
            };
        }

        // Layer 1: zero-allocation proportional match in path (O(|path|)).
        for c in path.iter().rev() {
            if let Some(flipped) = proportional_sign_i128(delta, c.delta) {
                let effective = if flipped { c.branch.flip() } else { c.branch };
                return match effective {
                    Branch::Lt => SignPossibilities::ONLY_LT,
                    Branch::Eq => SignPossibilities::ONLY_EQ,
                    Branch::Gt => SignPossibilities::ONLY_GT,
                };
            }
        }
    }

    // Layer 2: connected-component variable projection (zero-heap SmallVec for n <= 128).
    let mut consumed: SmallVec<[bool; 32]> = SmallVec::from_elem(false, path.len());
    let (vars_sv, rows_sv): (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) = if n <= 128 {
        let mut seed = 0u128;
        for (i, &v) in delta.iter().enumerate() {
            if v != 0 {
                seed |= 1u128 << i;
            }
        }
        collect_component_small(n, seed, path, &mut consumed)
    } else {
        let mut seed = vec![false; n];
        for (i, &v) in delta.iter().enumerate() {
            if v != 0 {
                seed[i] = true;
            }
        }
        let (v, r) = collect_component_large(n, seed, path, &mut consumed);
        (SmallVec::from_vec(v), SmallVec::from_vec(r))
    };

    // If global feasibility of disconnected components is requested, verify them first.
    if !options.assume_path_feasible {
        let mut zero_full: SmallVec<[i128; 16]> = SmallVec::from_elem(0, n);
        if zero_full.len() < n {
            zero_full.resize(n, 0);
        }
        for idx in 0..path.len() {
            if consumed[idx] {
                continue;
            }
            let c0 = path[idx];
            if c0.delta.iter().all(|&v| v == 0) {
                consumed[idx] = true;
                if c0.branch != Branch::Eq {
                    return SignPossibilities::EMPTY;
                }
                continue;
            }
            let (ovars, orows): (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) = if n <= 128 {
                let mut seed = 0u128;
                for (i, &v) in c0.delta.iter().enumerate() {
                    if v != 0 {
                        seed |= 1u128 << i;
                    }
                }
                collect_component_small(n, seed, path, &mut consumed)
            } else {
                let mut seed = vec![false; n];
                for (i, &v) in c0.delta.iter().enumerate() {
                    if v != 0 {
                        seed[i] = true;
                    }
                }
                let (v, r) = collect_component_large(n, seed, path, &mut consumed);
                (SmallVec::from_vec(v), SmallVec::from_vec(r))
            };
            if solve_projected_component(&ovars, &orows, path, &zero_full, false, options.max_rays)
                .is_empty()
            {
                return SignPossibilities::EMPTY;
            }
        }
    }

    if vars_sv.is_empty() {
        return SignPossibilities::ONLY_EQ;
    }

    if rows_sv.is_empty() {
        return match trivial_sign_i128(delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    solve_projected_component(
        &vars_sv,
        &rows_sv,
        path,
        delta,
        options.assume_path_feasible,
        options.max_rays,
    )
}

/// Drop-in replacement for `legacy_pid_system.analyze._delta_sign(delta_key, path)`.
#[inline]
pub fn resolve_delta_sign(
    delta: &[i128],
    path: &[PathConstraint<'_>],
    options: ResolveOptions,
) -> DeltaSign {
    let poss = query_sign_possibilities(delta, path, options);
    if poss.is_empty() {
        DeltaSign::InfeasiblePath
    } else if let Some(b) = poss.forced_branch() {
        DeltaSign::Forced(b)
    } else {
        DeltaSign::Unforced
    }
}

// ============================================================================
// Stateful Incremental Cone API (`PathCone`)
// ============================================================================

#[derive(Clone, Debug)]
enum ConeBackend {
    Empty {
        dim: usize,
    },
    DdI128 {
        cone: DdConeI128,
        /// Exact history kept only to seamlessly switch to Simplex if `max_rays` is exceeded.
        history: Vec<(Vec<BigInt>, Branch)>,
    },
    DdBig {
        cone: DdConeBig,
        history: Vec<(Vec<BigInt>, Branch)>,
    },
    Simplex {
        dim: usize,
        eqs: Vec<Vec<BigInt>>,
        gts: Vec<Vec<BigInt>>,
    },
}

/// Incremental homogeneous pointed cone in `R^n_{> 0}` for tree-walking without re-solving.
///
/// Supports:
/// - `query_sign(delta)` in `O(|R|)` `i128` dot products (zero LPs).
/// - `split_ternary(delta)` sharing boundary rays across `(LT, EQ, GT)` in a single DD pass.
/// - Automatic lossless promotion `DdI128 -> DdBig -> Simplex` on overflow or ray-limit overflow.
#[derive(Clone, Debug)]
pub struct PathCone {
    backend: ConeBackend,
    max_rays: usize,
}

impl PathCone {
    pub fn positive_orthant(dim: usize) -> Self {
        Self::positive_orthant_with_max_rays(dim, DEFAULT_MAX_RAYS)
    }

    pub fn positive_orthant_with_max_rays(dim: usize, max_rays: usize) -> Self {
        if dim == 0 {
            return Self {
                backend: ConeBackend::Empty { dim: 0 },
                max_rays,
            };
        }
        Self {
            backend: ConeBackend::DdI128 {
                cone: DdConeI128::positive_orthant(dim),
                history: Vec::new(),
            },
            max_rays,
        }
    }

    pub fn empty_cone(dim: usize) -> Self {
        Self {
            backend: ConeBackend::Empty { dim },
            max_rays: DEFAULT_MAX_RAYS,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        match &self.backend {
            ConeBackend::Empty { dim } => *dim,
            ConeBackend::DdI128 { cone, .. } => cone.dim(),
            ConeBackend::DdBig { cone, .. } => cone.rays_big().first().map_or(0, |r| r.len()),
            ConeBackend::Simplex { dim, .. } => *dim,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        match &self.backend {
            ConeBackend::Empty { .. } => true,
            ConeBackend::DdI128 { cone, .. } => cone.is_empty(),
            ConeBackend::DdBig { cone, .. } => cone.is_empty(),
            ConeBackend::Simplex { dim, eqs, gts } => !is_feasible_big(*dim, eqs, gts),
        }
    }

    #[inline]
    pub fn num_rays(&self) -> Option<usize> {
        match &self.backend {
            ConeBackend::Empty { .. } => Some(0),
            ConeBackend::DdI128 { cone, .. } => Some(cone.num_rays()),
            ConeBackend::DdBig { cone, .. } => Some(cone.num_rays()),
            ConeBackend::Simplex { .. } => None,
        }
    }

    pub fn rays_big(&self) -> Option<Vec<Vec<BigInt>>> {
        match &self.backend {
            ConeBackend::Empty { .. } => Some(Vec::new()),
            ConeBackend::DdI128 { cone, .. } => Some(
                cone.rays_i128()
                    .into_iter()
                    .map(|r| r.into_iter().map(BigInt::from).collect())
                    .collect(),
            ),
            ConeBackend::DdBig { cone, .. } => Some(cone.rays_big()),
            ConeBackend::Simplex { .. } => None,
        }
    }

    /// Exact linear image `M(self)` returning the canonical extreme rays.
    pub fn linear_image_rays(&self, matrix: &[&[i128]]) -> Option<Vec<Vec<BigInt>>> {
        crate::router::linear_image_rays(self, matrix)
    }

    /// Exact inclusion check: whether `relint(self)` satisfies every inequality `(h, strict)`.
    pub fn satisfies_hrep(&self, ineqs: &[(&[i128], bool)]) -> Option<bool> {
        let rays = self.rays_big()?;
        Some(crate::router::rays_satisfy_hrep(&rays, ineqs))
    }

    fn history_to_simplex(dim: usize, history: &[(Vec<BigInt>, Branch)]) -> ConeBackend {
        let mut eqs = Vec::new();
        let mut gts = Vec::new();
        for (d, b) in history {
            match b {
                Branch::Eq => eqs.push(d.clone()),
                Branch::Gt => gts.push(d.clone()),
                Branch::Lt => gts.push(d.iter().map(|v| -v).collect()),
            }
        }
        if is_feasible_big(dim, &eqs, &gts) {
            ConeBackend::Simplex { dim, eqs, gts }
        } else {
            ConeBackend::Empty { dim }
        }
    }

    /// Exact sign possibilities of `delta · x` on this cone's strict relative interior.
    pub fn query_sign(&self, delta: &[i128]) -> SignPossibilities {
        match &self.backend {
            ConeBackend::Empty { .. } => SignPossibilities::EMPTY,
            ConeBackend::DdI128 { cone, .. } => match cone.query_sign(delta) {
                Ok(res) => res,
                Err(_) => {
                    let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
                    cone.to_big().query_sign(&db)
                }
            },
            ConeBackend::DdBig { cone, .. } => {
                let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
                cone.query_sign(&db)
            }
            ConeBackend::Simplex { dim, eqs, gts } => {
                let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
                query_sign_simplex_big(*dim, eqs, gts, &db)
            }
        }
    }

    /// Intersect this cone in place with `(delta, branch)`.
    pub fn intersect_in_place(&mut self, delta: &[i128], branch: Branch) {
        let max_rays = self.max_rays;
        let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
        match &mut self.backend {
            ConeBackend::Empty { .. } => {}
            ConeBackend::DdI128 { cone, history } => {
                let dim = cone.dim();
                match cone.intersect_in_place(delta, branch, max_rays) {
                    Ok(()) => {
                        history.push((db, branch));
                        if cone.is_empty() {
                            self.backend = ConeBackend::Empty { dim };
                        }
                    }
                    Err(DdAbort::Overflow) => {
                        let mut big = cone.to_big();
                        let mut hist = std::mem::take(history);
                        match big.intersect_in_place(&db, branch, max_rays) {
                            Ok(()) => {
                                hist.push((db, branch));
                                if big.is_empty() {
                                    self.backend = ConeBackend::Empty { dim };
                                } else {
                                    self.backend = ConeBackend::DdBig {
                                        cone: big,
                                        history: hist,
                                    };
                                }
                            }
                            Err(_) => {
                                hist.push((db, branch));
                                self.backend = Self::history_to_simplex(dim, &hist);
                            }
                        }
                    }
                    Err(DdAbort::RayLimitExceeded) => {
                        let mut hist = std::mem::take(history);
                        hist.push((db, branch));
                        self.backend = Self::history_to_simplex(dim, &hist);
                    }
                }
            }
            ConeBackend::DdBig { cone, history } => {
                let dim = delta.len();
                match cone.intersect_in_place(&db, branch, max_rays) {
                    Ok(()) => {
                        history.push((db, branch));
                        if cone.is_empty() {
                            self.backend = ConeBackend::Empty { dim };
                        }
                    }
                    Err(_) => {
                        let mut hist = std::mem::take(history);
                        hist.push((db, branch));
                        self.backend = Self::history_to_simplex(dim, &hist);
                    }
                }
            }
            ConeBackend::Simplex { dim, eqs, gts } => {
                match branch {
                    Branch::Eq => eqs.push(db),
                    Branch::Gt => gts.push(db),
                    Branch::Lt => gts.push(db.into_iter().map(|v| -v).collect()),
                }
                if !is_feasible_big(*dim, eqs, gts) {
                    self.backend = ConeBackend::Empty { dim: *dim };
                }
            }
        }
    }

    /// Return a new cone intersected with `(delta, branch)`.
    pub fn intersect(&self, delta: &[i128], branch: Branch) -> Self {
        let mut copy = self.clone();
        copy.intersect_in_place(delta, branch);
        copy
    }

    /// Intersect with a full sequence of homogeneous guards.
    pub fn intersect_path(&self, path: &[PathConstraint<'_>]) -> Self {
        let mut copy = self.clone();
        for c in path {
            copy.intersect_in_place(c.delta, c.branch);
            if copy.is_empty() {
                break;
            }
        }
        copy
    }

    /// Split into `(cone_lt, cone_eq, cone_gt)` sharing boundary rays in a single DD pass.
    pub fn split_ternary(&self, delta: &[i128]) -> (Self, Self, Self) {
        let max_rays = self.max_rays;
        let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
        match &self.backend {
            ConeBackend::Empty { dim } => {
                let e = Self::empty_cone(*dim);
                (e.clone(), e.clone(), e)
            }
            ConeBackend::DdI128 { cone, history } => {
                let dim = cone.dim();
                match cone.split_ternary(delta, max_rays) {
                    Ok((lt, eq, gt)) => {
                        let wrap = |c: DdConeI128, b: Branch| -> Self {
                            if c.is_empty() {
                                Self::empty_cone(dim)
                            } else {
                                let mut h = history.clone();
                                h.push((db.clone(), b));
                                Self {
                                    backend: ConeBackend::DdI128 {
                                        cone: c,
                                        history: h,
                                    },
                                    max_rays,
                                }
                            }
                        };
                        (
                            wrap(lt, Branch::Lt),
                            wrap(eq, Branch::Eq),
                            wrap(gt, Branch::Gt),
                        )
                    }
                    Err(DdAbort::Overflow) => {
                        let big = cone.to_big();
                        let promoted = Self {
                            backend: ConeBackend::DdBig {
                                cone: big,
                                history: history.clone(),
                            },
                            max_rays,
                        };
                        promoted.split_ternary(delta)
                    }
                    Err(DdAbort::RayLimitExceeded) => (
                        self.intersect(delta, Branch::Lt),
                        self.intersect(delta, Branch::Eq),
                        self.intersect(delta, Branch::Gt),
                    ),
                }
            }
            ConeBackend::DdBig { cone, history } => {
                let dim = delta.len();
                match cone.split_ternary(&db, max_rays) {
                    Ok((lt, eq, gt)) => {
                        let wrap = |c: DdConeBig, b: Branch| -> Self {
                            if c.is_empty() {
                                Self::empty_cone(dim)
                            } else {
                                let mut h = history.clone();
                                h.push((db.clone(), b));
                                Self {
                                    backend: ConeBackend::DdBig {
                                        cone: c,
                                        history: h,
                                    },
                                    max_rays,
                                }
                            }
                        };
                        (
                            wrap(lt, Branch::Lt),
                            wrap(eq, Branch::Eq),
                            wrap(gt, Branch::Gt),
                        )
                    }
                    Err(_) => (
                        self.intersect(delta, Branch::Lt),
                        self.intersect(delta, Branch::Eq),
                        self.intersect(delta, Branch::Gt),
                    ),
                }
            }
            ConeBackend::Simplex { .. } => (
                self.intersect(delta, Branch::Lt),
                self.intersect(delta, Branch::Eq),
                self.intersect(delta, Branch::Gt),
            ),
        }
    }

    /// Free strictly-interior primitive integer witness `x* = (1/g) * sum_i r_i ∈ Z^dim_{> 0}`
    /// directly from the extreme rays (or from the Phase-I Bland Simplex tableau if ray-capped).
    ///
    /// Returns `None` iff this cone is empty. For every non-empty cone, `x*` satisfies:
    /// - `x*_j > 0` for all `j in 0..dim`,
    /// - `h · x* > 0` for every strict `GT` / `LT` guard,
    /// - `e · x* == 0` for every `EQ` guard.
    #[must_use]
    pub fn interior_point_big(&self) -> Option<Vec<BigInt>> {
        match &self.backend {
            ConeBackend::Empty { .. } => None,
            ConeBackend::DdI128 { cone, .. } => {
                if cone.is_empty() {
                    return None;
                }
                let rays = cone.rays_i128();
                let dim = cone.dim();
                if rays.is_empty() || dim == 0 {
                    return None;
                }
                let mut sum = vec![BigInt::zero(); dim];
                for r in &rays {
                    for (slot, &v) in sum.iter_mut().zip(r.iter()) {
                        *slot += v;
                    }
                }
                normalize_big_vec(&mut sum);
                Some(sum)
            }
            ConeBackend::DdBig { cone, .. } => {
                if cone.is_empty() {
                    return None;
                }
                let rays = cone.rays_big();
                let dim = rays.first()?.len();
                let mut sum = vec![BigInt::zero(); dim];
                for r in &rays {
                    for (slot, v) in sum.iter_mut().zip(r.iter()) {
                        *slot += v;
                    }
                }
                normalize_big_vec(&mut sum);
                Some(sum)
            }
            ConeBackend::Simplex { dim, eqs, gts } => {
                find_interior_point_simplex_big(*dim, eqs, gts)
            }
        }
    }
}

/// One-shot strictly-interior primitive integer witness `x* ∈ Z^dim_{> 0}` for `path`.
/// Returns `None` iff the cone `{ x ∈ R^dim_{> 0} : path(x) }` is empty.
#[must_use]
pub fn cone_interior_point_big(
    dim: usize,
    path: &[PathConstraint<'_>],
    max_rays: usize,
) -> Option<Vec<BigInt>> {
    PathCone::positive_orthant_with_max_rays(dim, max_rays)
        .intersect_path(path)
        .interior_point_big()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simplex::split_path_for_simplex;

    fn simplex_oracle(delta: &[i128], path: &[(&[i128], Branch)]) -> SignPossibilities {
        let (eqs, gts) = split_path_for_simplex(path);
        let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
        query_sign_simplex_big(delta.len(), &eqs, &gts, &db)
    }

    fn check_all_engines(delta: &[i128], path: &[(&[i128], Branch)]) {
        let oracle = simplex_oracle(delta, path);
        let pcs: Vec<PathConstraint<'_>> = path
            .iter()
            .map(|&(d, b)| PathConstraint::new(d, b))
            .collect();

        // 1) Stateless with strict global feasibility check (always matches oracle)
        let strict_opts = ResolveOptions {
            assume_path_feasible: false,
            max_rays: DEFAULT_MAX_RAYS,
        };
        let got_strict = query_sign_possibilities(delta, &pcs, strict_opts);
        assert_eq!(
            got_strict, oracle,
            "strict stateless mismatch for delta={delta:?}, path={path:?}"
        );

        // 2) If path is feasible, fast assume_path_feasible=true must also match
        if !oracle.is_empty() {
            let fast_opts = ResolveOptions::default();
            let got_fast = query_sign_possibilities(delta, &pcs, fast_opts);
            assert_eq!(
                got_fast, oracle,
                "fast stateless mismatch for delta={delta:?}, path={path:?}"
            );
        }

        // 3) Stateful incremental PathCone must match oracle
        let cone = PathCone::positive_orthant(delta.len()).intersect_path(&pcs);
        let got_cone = cone.query_sign(delta);
        assert_eq!(
            got_cone, oracle,
            "stateful PathCone mismatch for delta={delta:?}, path={path:?}"
        );

        // 4) Low max_rays forcing Simplex fallback inside PathCone
        let cone_low =
            PathCone::positive_orthant_with_max_rays(delta.len(), 2).intersect_path(&pcs);
        assert_eq!(
            cone_low.query_sign(delta),
            oracle,
            "low-max-rays PathCone mismatch for delta={delta:?}, path={path:?}"
        );
    }

    #[test]
    fn dim2_slope_intervals_and_infeasible_boundaries() {
        // x0 - x1 < 0 => x0 < x1; 2x0 - x1 < 0 => 2x0 < x1; test 3x0 - x1
        check_all_engines(&[3, -1], &[(&[1, -1], Branch::Lt), (&[2, -1], Branch::Lt)]);
        // x0 > x1 and x0 < x1 => infeasible!
        let p = [(&[1i128, -1][..], Branch::Gt), (&[1, -1], Branch::Lt)];
        check_all_engines(&[2, -1], &p);
        assert!(!path_is_feasible(
            2,
            &[
                PathConstraint::new(&[1, -1], Branch::Gt),
                PathConstraint::new(&[1, -1], Branch::Lt)
            ],
            DEFAULT_MAX_RAYS
        ));
        // Forced GT: x0 > 2*x1 => 3*x0 - 5*x1 > 0
        check_all_engines(&[3, -5], &[(&[1, -2], Branch::Gt)]);
        assert_eq!(
            resolve_delta_sign(
                &[3, -5],
                &[PathConstraint::new(&[1, -2], Branch::Gt)],
                ResolveOptions::default()
            ),
            DeltaSign::Forced(Branch::Gt)
        );
        // Forced EQ: x0 == 2*x1 => 3*x0 - 6*x1 == 0
        check_all_engines(&[3, -6], &[(&[1, -2], Branch::Eq)]);
        assert_eq!(
            resolve_delta_sign(
                &[3, -6],
                &[PathConstraint::new(&[1, -2], Branch::Eq)],
                ResolveOptions::default()
            ),
            DeltaSign::Forced(Branch::Eq)
        );
    }

    #[test]
    fn dim3_polygon_and_eq_reduction() {
        // x0 > x1, x1 > x2 => x0 > x2 (forced GT)
        let p = [(&[1i128, -1, 0][..], Branch::Gt), (&[0, 1, -1], Branch::Gt)];
        check_all_engines(&[1, 0, -1], &p);
        assert_eq!(
            resolve_delta_sign(
                &[1, 0, -1],
                &[
                    PathConstraint::new(&[1, -1, 0], Branch::Gt),
                    PathConstraint::new(&[0, 1, -1], Branch::Gt)
                ],
                ResolveOptions::default()
            ),
            DeltaSign::Forced(Branch::Gt)
        );
        // Degenerate infeasible boundary: x0 > x1, x1 > x2, x2 > x0
        let cyc = [
            (&[1i128, -1, 0][..], Branch::Gt),
            (&[0, 1, -1], Branch::Gt),
            (&[-1, 0, 1], Branch::Gt),
        ];
        check_all_engines(&[1, -2, 1], &cyc);
        // With EQ: x0 - x1 - x2 == 0 and x1 > 2*x2 => x0 > 3*x2
        let eqp = [
            (&[1i128, -1, -1][..], Branch::Eq),
            (&[0, 1, -2], Branch::Gt),
        ];
        check_all_engines(&[1, 0, -3], &eqp);
        assert_eq!(
            resolve_delta_sign(
                &[1, 0, -3],
                &[
                    PathConstraint::new(&[1, -1, -1], Branch::Eq),
                    PathConstraint::new(&[0, 1, -2], Branch::Gt)
                ],
                ResolveOptions::default()
            ),
            DeltaSign::Forced(Branch::Gt)
        );
        // Contradictory EQ on x > 0: x0 + x1 + x2 == 0
        check_all_engines(&[1, -1, 0], &[(&[1, 1, 1], Branch::Eq)]);
    }

    #[test]
    fn dim4_and_dim5_dd_and_split_ternary() {
        // 4D transitivity chain + extra cuts
        let p4 = [
            (&[1i128, -1, 0, 0][..], Branch::Gt),
            (&[0, 1, -1, 0], Branch::Gt),
            (&[0, 0, 1, -1], Branch::Gt),
            (&[1, 0, -2, 0], Branch::Lt),
        ];
        check_all_engines(&[1, 0, 0, -1], &p4);
        check_all_engines(&[1, 1, -3, 0], &p4);
        check_all_engines(&[1, -2, 1, 0], &p4);

        // Verify PathCone::split_ternary matches individual intersects
        let pcs: Vec<PathConstraint<'_>> =
            p4.iter().map(|&(d, b)| PathConstraint::new(d, b)).collect();
        let base = PathCone::positive_orthant(4).intersect_path(&pcs);
        let cut = [1i128, -2, 1, 0];
        let (c_lt, c_eq, c_gt) = base.split_ternary(&cut);
        let probes: &[[i128; 4]] = &[
            [1, 0, 0, -2],
            [2, -1, -1, 0],
            [1, -1, 1, -1],
            [0, 2, -1, -1],
            [3, -2, -1, 1],
        ];
        for probe in probes {
            assert_eq!(
                c_lt.query_sign(probe),
                base.intersect(&cut, Branch::Lt).query_sign(probe)
            );
            assert_eq!(
                c_eq.query_sign(probe),
                base.intersect(&cut, Branch::Eq).query_sign(probe)
            );
            assert_eq!(
                c_gt.query_sign(probe),
                base.intersect(&cut, Branch::Gt).query_sign(probe)
            );
        }

        // 5D coupled system with 2 EQs and 3 strict cuts
        let p5 = [
            (&[1i128, -1, -1, 0, 0][..], Branch::Eq),
            (&[0, 0, 1, -1, -1], Branch::Eq),
            (&[0, 1, 0, -2, 0], Branch::Gt),
            (&[0, 0, 0, 1, -1], Branch::Gt),
        ];
        check_all_engines(&[1, 0, 0, 0, -4], &p5);
        check_all_engines(&[1, -1, 0, -1, -1], &p5);
    }

    #[test]
    fn disconnected_components_strict_vs_fast() {
        // Component A (x0, x1): infeasible (x0 > x1 and x0 < x1)
        // Component B (x2, x3): unconstrained
        let bad_path = [
            (&[1i128, -1, 0, 0][..], Branch::Gt),
            (&[1, -1, 0, 0], Branch::Lt),
        ];
        check_all_engines(&[0, 0, 1, -1], &bad_path);
        assert_eq!(
            resolve_delta_sign(
                &[0, 0, 1, -1],
                &[
                    PathConstraint::new(&[1, -1, 0, 0], Branch::Gt),
                    PathConstraint::new(&[1, -1, 0, 0], Branch::Lt)
                ],
                ResolveOptions {
                    assume_path_feasible: false,
                    max_rays: DEFAULT_MAX_RAYS
                }
            ),
            DeltaSign::InfeasiblePath
        );
    }

    #[test]
    fn large_i128_overflow_promotes_to_bigint_exact() {
        let big: i128 = 1i128 << 70;
        let d1 = [big, -(big + 1), 0, 0];
        let d2 = [0, big + 3, -big, 0];
        let d3 = [0, 0, big, -(big - 5)];
        let q = [big, 0, 0, -big];
        let p = [
            (&d1[..], Branch::Gt),
            (&d2[..], Branch::Gt),
            (&d3[..], Branch::Gt),
        ];
        check_all_engines(&q, &p);
    }

    #[test]
    fn randomized_differential_parity_against_exact_simplex_dims_2_to_6() {
        // Deterministic xorshift64 PRNG so test is 100% reproducible.
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for dim in 2..=6 {
            let trials = if dim <= 4 { 120 } else { 50 };
            for _ in 0..trials {
                let path_len = (next_u64() as usize % 6) + 1;
                let mut stored: Vec<(Vec<i128>, Branch)> = Vec::with_capacity(path_len);
                for _ in 0..path_len {
                    let mut v = vec![0i128; dim];
                    for x in &mut v {
                        let r = (next_u64() % 9) as i128 - 4; // [-4, 4]
                        *x = r;
                    }
                    let b = match next_u64() % 10 {
                        0 => Branch::Eq,
                        1..=5 => Branch::Gt,
                        _ => Branch::Lt,
                    };
                    stored.push((v, b));
                }
                let mut delta = vec![0i128; dim];
                for x in &mut delta {
                    *x = (next_u64() % 9) as i128 - 4;
                }
                let refs: Vec<(&[i128], Branch)> =
                    stored.iter().map(|(v, b)| (v.as_slice(), *b)).collect();
                check_all_engines(&delta, &refs);
            }
        }
    }

    #[test]
    fn mixed_cone_randomized_parity_against_simplex() {
        use crate::mixed::{
            check_mixed_feasible, classify_mixed_sign, is_mixed_feasible_simplex_big, MixedFeas,
            MixedSign,
        };

        let mut seed: u64 = 0xCAFE_BABE_1234_5678;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for dim in 2..=5 {
            for _ in 0..80 {
                let mut zero_mask = 0u64;
                let mut pos_mask = 0u64;
                for i in 0..dim {
                    match next_u64() % 6 {
                        0 => zero_mask |= 1 << i,
                        1 | 2 => pos_mask |= 1 << i,
                        _ => {}
                    }
                }
                let n_ineqs = (next_u64() as usize % 5) + 1;
                let mut ineqs_owned: Vec<(Vec<i128>, bool)> = Vec::with_capacity(n_ineqs);
                for _ in 0..n_ineqs {
                    let v: Vec<i128> = (0..dim).map(|_| (next_u64() % 7) as i128 - 3).collect();
                    let strict = (next_u64() % 3) == 0;
                    ineqs_owned.push((v, strict));
                }
                let expr: Vec<i128> = (0..dim).map(|_| (next_u64() % 7) as i128 - 3).collect();
                let refs: Vec<(&[i128], bool)> = ineqs_owned
                    .iter()
                    .map(|(v, st)| (v.as_slice(), *st))
                    .collect();

                // Build independent Simplex reference directly on full dim.
                let mut ge_ref: Vec<Vec<BigInt>> = Vec::new();
                let mut gt_ref: Vec<Vec<BigInt>> = Vec::new();
                for i in 0..dim {
                    if (zero_mask >> i) & 1 != 0 {
                        let mut u = vec![BigInt::zero(); dim];
                        u[i] = BigInt::from(-1);
                        ge_ref.push(u); // -x_i >= 0 with x_i >= 0 forces x_i == 0
                    } else if (pos_mask >> i) & 1 != 0 {
                        let mut u = vec![BigInt::zero(); dim];
                        u[i] = BigInt::from(1);
                        gt_ref.push(u);
                    }
                }
                for (v, st) in &ineqs_owned {
                    let bv: Vec<BigInt> = v.iter().map(|&x| BigInt::from(x)).collect();
                    if *st {
                        gt_ref.push(bv);
                    } else {
                        ge_ref.push(bv);
                    }
                }
                let ref_sat = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_ref);
                let got_feas = check_mixed_feasible(dim, zero_mask, pos_mask, &refs, 256);
                assert_eq!(got_feas == MixedFeas::Sat, ref_sat);

                let got_sign = classify_mixed_sign(dim, zero_mask, pos_mask, &refs, &expr, 256);
                if !ref_sat {
                    assert_eq!(got_sign, None);
                } else {
                    let eb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(x)).collect();
                    let neb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(-x)).collect();
                    let mut gt_p = gt_ref.clone();
                    gt_p.push(eb.clone());
                    let can_pos = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_p);
                    let mut gt_n = gt_ref.clone();
                    gt_n.push(neb.clone());
                    let can_neg = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_n);
                    let mut ge_z = ge_ref.clone();
                    ge_z.push(eb);
                    ge_z.push(neb);
                    let can_zero = is_mixed_feasible_simplex_big(dim, &ge_z, &gt_ref);
                    let expected = match (can_neg, can_zero, can_pos) {
                        (true, _, true) => MixedSign::Unknown,
                        (false, _, false) => MixedSign::Zero,
                        (false, true, true) => MixedSign::NonNeg,
                        (false, false, true) => MixedSign::Pos,
                        (true, true, false) => MixedSign::NonPos,
                        (true, false, false) => MixedSign::Neg,
                    };
                    assert_eq!(
                        got_sign,
                        Some(expected),
                        "mixed sign mismatch: dim={dim} zm={zero_mask} pm={pos_mask} ineqs={ineqs_owned:?} expr={expr:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn router_linear_image_and_hrep_inclusion() {
        use crate::router::rays_satisfy_hrep;
        // Positive orthant R^2_{>0} cut by x0 > x1 => rays (1,0), (1,1).
        let c = PathCone::positive_orthant(2).intersect(&[1, -1], Branch::Gt);
        // Apply M = [[2, 1], [1, 1]]: images of (1,0) and (1,1) are (2,1) and (3,2).
        // Both satisfy x0 > x1 and 2*x1 >= x0!
        let m0 = [2i128, 1];
        let m1 = [1i128, 1];
        let img = c.linear_image_rays(&[&m0, &m1]).unwrap();
        assert_eq!(img.len(), 2);
        assert!(rays_satisfy_hrep(
            &img,
            &[(&[1, -1], true), (&[-1, 2], false)]
        ));
        assert!(!rays_satisfy_hrep(&img, &[(&[1, -2], true)]));
    }

    #[test]
    fn interior_point_exact_rays_and_simplex_dims_2_to_10() {
        use crate::arith::dot_big;
        // 1. Dim 2..10 non-trivial coupled cones via DD rays (`x* = sum r_i`).
        for dim in 2..=10usize {
            // x_0 > x_1 > ... > x_{dim-1} > 0 PLUS x_0 + x_{dim-1} > 2 * x_1 (when dim >= 3)
            let mut rows: Vec<Vec<i128>> = Vec::new();
            for i in 0..(dim - 1) {
                let mut r = vec![0i128; dim];
                r[i] = 1;
                r[i + 1] = -1;
                rows.push(r);
            }
            if dim >= 3 {
                let mut r = vec![0i128; dim];
                r[0] = 1;
                r[1] = -2;
                r[dim - 1] = 1;
                rows.push(r);
            }
            let pcs: Vec<PathConstraint<'_>> = rows
                .iter()
                .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
                .collect();
            let wit = cone_interior_point_big(dim, &pcs, DEFAULT_MAX_RAYS)
                .unwrap_or_else(|| panic!("expected interior witness in dim {dim}"));
            assert_eq!(wit.len(), dim);
            assert!(wit.iter().all(Signed::is_positive));
            for r in &rows {
                let rb: Vec<BigInt> = r.iter().map(|&v| BigInt::from(v)).collect();
                assert!(dot_big(&rb, &wit).is_positive());
            }
        }

        // 2. Force Simplex backend (`max_rays = 2`) on a 5D cone and verify interior witness!
        let rows5: Vec<Vec<i128>> = vec![
            vec![1, -1, 0, 0, 0],
            vec![0, 1, -1, 0, 0],
            vec![0, 0, 1, -1, 0],
            vec![0, 0, 0, 1, -1],
            vec![1, -2, 0, 0, 1],
        ];
        let pcs5: Vec<PathConstraint<'_>> = rows5
            .iter()
            .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
            .collect();
        let wit_sx = cone_interior_point_big(5, &pcs5, 2).expect("simplex interior witness");
        assert!(wit_sx.iter().all(Signed::is_positive));
        for r in &rows5 {
            let rb: Vec<BigInt> = r.iter().map(|&v| BigInt::from(v)).collect();
            assert!(dot_big(&rb, &wit_sx).is_positive());
        }

        // 3. Infeasible 3-row cycle -> None.
        let bad_rows = [vec![1i128, -1, 0], vec![0, 1, -1], vec![-1, 0, 1]];
        let bad_pcs: Vec<PathConstraint<'_>> = bad_rows
            .iter()
            .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
            .collect();
        assert!(cone_interior_point_big(3, &bad_pcs, DEFAULT_MAX_RAYS).is_none());
    }
}
