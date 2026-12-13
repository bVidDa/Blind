//! Incremental homogeneous pointed cone `PathCone` in `R^n_{> 0}` for tree-walking without re-solving.

use num_bigint::BigInt;
use num_traits::Zero;
use smallvec::SmallVec;

use crate::arith::normalize_big_vec;
use crate::dd::{DdAbort, DdConeBig, DdConeI128};
use crate::simplex::{find_interior_point_simplex_big, is_feasible_big, query_sign_simplex_big};
use crate::{Branch, PathConstraint, SignPossibilities, DEFAULT_MAX_RAYS};

/// Stack-first flat `i128` constraint history for `DdI128`.
/// Stores all coordinates contiguously in a single inline buffer (holding up to 6 constraints
/// in 4D, or 4 in 5D/6D with zero heap allocations) and promotes to `BigInt` lazily only
/// when `DdI128` overflows or falls back to `Simplex`.
#[derive(Clone, Debug, Default)]
struct I128History {
    coords: SmallVec<[i128; 24]>,
    branches: SmallVec<[Branch; 8]>,
}

impl I128History {
    #[inline]
    fn new() -> Self {
        Self {
            coords: SmallVec::new(),
            branches: SmallVec::new(),
        }
    }

    #[inline]
    fn push(&mut self, delta: &[i128], branch: Branch) {
        self.coords.extend_from_slice(delta);
        self.branches.push(branch);
    }

    #[cold]
    fn to_big(&self, dim: usize) -> Vec<(Vec<BigInt>, Branch)> {
        debug_assert_eq!(self.coords.len(), self.branches.len() * dim);
        self.branches
            .iter()
            .enumerate()
            .map(|(i, &b)| {
                let row = &self.coords[i * dim..(i + 1) * dim];
                (delta_to_big(row), b)
            })
            .collect()
    }
}

#[inline]
fn delta_to_big(delta: &[i128]) -> Vec<BigInt> {
    delta.iter().map(|&v| BigInt::from(v)).collect()
}

#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)] // DdI128 is the stack-first fast lane (zero heap allocs for d <= 6).
enum ConeBackend {
    Empty {
        dim: usize,
    },
    DdI128 {
        cone: DdConeI128,
        /// Exact `i128` history kept stack-first to seamlessly promote on overflow or `max_rays`.
        history: I128History,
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
                history: I128History::new(),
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

    /// Return `i128` extreme rays when backed by `DdI128` (or empty), `None` if `DdBig`/`Simplex`.
    pub fn rays_i128(&self) -> Option<Vec<Vec<i128>>> {
        match &self.backend {
            ConeBackend::Empty { .. } => Some(Vec::new()),
            ConeBackend::DdI128 { cone, .. } => Some(cone.rays_i128()),
            ConeBackend::DdBig { .. } | ConeBackend::Simplex { .. } => None,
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
        match &mut self.backend {
            ConeBackend::Empty { .. } => {}
            ConeBackend::DdI128 { cone, history } => {
                let dim = cone.dim();
                match cone.intersect_in_place(delta, branch, max_rays) {
                    Ok(()) => {
                        if cone.is_empty() {
                            self.backend = ConeBackend::Empty { dim };
                        } else {
                            history.push(delta, branch);
                        }
                    }
                    Err(DdAbort::Overflow) => {
                        let db = delta_to_big(delta);
                        let mut big = cone.to_big();
                        let mut hist = history.to_big(dim);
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
                        let mut hist = history.to_big(dim);
                        hist.push((delta_to_big(delta), branch));
                        self.backend = Self::history_to_simplex(dim, &hist);
                    }
                }
            }
            ConeBackend::DdBig { cone, history } => {
                let dim = delta.len();
                let db = delta_to_big(delta);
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
                let db = delta_to_big(delta);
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
                                h.push(delta, b);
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
                                history: history.to_big(dim),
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
                let db = delta_to_big(delta);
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
    /// Returns `None` iff this cone is empty.
    #[must_use]
    pub fn interior_point_big(&self) -> Option<Vec<BigInt>> {
        match &self.backend {
            ConeBackend::Empty { .. } => None,
            ConeBackend::DdI128 { cone, .. } => {
                if cone.is_empty() {
                    return None;
                }
                let dim = cone.dim();
                let flat = cone.ray_coords_flat();
                if flat.is_empty() || dim == 0 {
                    return None;
                }
                let mut sum = vec![BigInt::zero(); dim];
                for r in flat.chunks_exact(dim) {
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
