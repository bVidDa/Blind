//! `blind-cone`: Exact zero-float homogeneous cone & delta-path sign resolver.
//!
//! Designed as a fast, zero-external-C-dependency Rust replacement for `pycddlib` (`cdd.gmp`)
//! on homogeneous hyperplane systems passing through the origin over the strictly positive
//! orthant `x ∈ R^n_{> 0}` and mixed closed/open cones `x ∈ R^n_{>= 0}`.
//!
//! Architecture (layered exact fast paths, zero floats):
//! - Layer 0: Trivial uniform sign (`O(n)`).
//! - Layer 1: Primitive `gcd` canonicalization & direct path match (`O(|path|)`).
//! - Layer 2: Connected-component variable projection (`u64`/`u128` bitmask fast path).
//! - Layer 3: Exact `EQ` subspace elimination (`eq_reduce.rs`).
//! - Layer 4: Dimension-specialized exact solvers (`i128` fast lane + `BigInt` fallback):
//!   - `d_eff == 1`: scalar check.
//!   - `d_eff == 2`: exact rational slope interval `t = x0 / x1` (`dim2.rs`, `< 20 ns`).
//!   - `d_eff == 3`: cyclic Sutherland–Hodgman polygon clipping in the 2-simplex (`dim3.rs`).
//!   - `d_eff >= 4`: incremental Motzkin–Burger / Fukuda–Prodon Double Description (`dd.rs`, `dd_big.rs`),
//!     with exact Phase-I Bland Simplex fallback (`simplex.rs`) if `num_rays > max_rays`.

pub mod arith;
pub mod dd;
pub mod dd_big;
pub mod dim2;
pub mod dim3;
pub mod eq_reduce;
pub mod mixed;
pub mod path_cone;
pub mod router;
pub mod simplex;
pub mod stateless;

#[cfg(test)]
mod tests;

pub use num_bigint::BigInt;

pub use path_cone::{cone_interior_point_big, PathCone};
pub use stateless::{path_is_feasible, query_sign_possibilities, resolve_delta_sign};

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
