//! Prime PID Sieve facade (Levels 1+2 and Level 3 Arithmetic Cone Pruning) for flat L0 programs.
//!
//! - [`prime_decompose`] (Level 1+2): 100% backward-compatible wrapper around
//!   `blind_ir::prime_factorize_l0` (preserving the exact `176` primes in `1..=10_000`).
//! - [`prime_decompose_level3`] (Level 3): Applies Pass-1 exact `N^W`-equivalent homogeneous-cone
//!   arithmetic dead-op elimination (`blind_ir::cone_prune::prune_cone_dead_ops`) BEFORE running
//!   Level 1+2 prime decomposition, recording `cone_pruned_ops` and marking any arithmetically
//!   pruned program as strictly reducible (`is_irreducible_prime = false`).

use blind_ir::cone_prune::prune_cone_dead_ops;
use blind_ir::{prime_factorize_l0, CompactOp, PrimeFactorization};
use serde::Serialize;

/// Prime Sieve reduction level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum PrimeSieveLevel {
    /// Level 1+2: exact boolean non-coexistence + backward dead-target + Mazurkiewicz canonical
    /// form + connected-component / passive-sink / const-guard factorization.
    Level12Strict,
    /// Level 3: Pass-1 exact `N^W`-equivalent homogeneous-cone arithmetic dead-op elimination
    /// followed by Level 1+2 prime decomposition.
    Level3Arithmetic,
}

/// Result of flat L0 Prime Sieve decomposition at Level 1+2 or Level 3.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PrimeDecompResult {
    pub level: PrimeSieveLevel,
    pub factorization: PrimeFactorization,
    /// Number of instructions eliminated by Pass-1 exact homogeneous-cone arithmetic pruning
    /// (`0` for Level 1+2).
    pub cone_pruned_ops: usize,
    /// True iff Pass-1 homogeneous-cone pruning completed within symbolic budget (`false` for L1+2).
    pub cone_prune_complete: bool,
    /// Number of surviving delta ops with at least one arithmetically unreachable branch.
    pub forced_delta_count: usize,
    /// True iff the original input program is an irreducible prime at the selected sieve level.
    pub is_irreducible_prime: bool,
}

/// Level 1+2 exact prime decomposition (100% backward-compatible with `blind_ir::prime_factorize_l0`).
#[must_use]
pub fn prime_decompose(ops: &[CompactOp], width: usize) -> PrimeDecompResult {
    let factorization = prime_factorize_l0(ops, width);
    let is_irreducible_prime = factorization.is_irreducible_prime;
    PrimeDecompResult {
        level: PrimeSieveLevel::Level12Strict,
        factorization,
        cone_pruned_ops: 0,
        cone_prune_complete: false,
        forced_delta_count: 0,
        is_irreducible_prime,
    }
}

/// Level 3 exact prime decomposition: runs `blind_ir::cone_prune::prune_cone_dead_ops` (Pass-1
/// exact `N^W`-equivalent arithmetic dead-op elimination) and then Level 1+2 prime decomposition
/// on the pruned program.
#[must_use]
pub fn prime_decompose_level3(ops: &[CompactOp], width: usize) -> PrimeDecompResult {
    let report = prune_cone_dead_ops(ops, width);
    let cone_pruned_ops = if report.complete {
        report.dead_op_indices.len()
    } else {
        0
    };
    let forced_delta_count = if report.complete {
        report.forced_deltas.len()
    } else {
        0
    };
    let factorization = prime_factorize_l0(&report.ops, width);
    let is_irreducible_prime = cone_pruned_ops == 0 && factorization.is_irreducible_prime;
    PrimeDecompResult {
        level: PrimeSieveLevel::Level3Arithmetic,
        factorization,
        cone_pruned_ops,
        cone_prune_complete: report.complete,
        forced_delta_count,
        is_irreducible_prime,
    }
}

/// Dispatch prime decomposition at the requested `PrimeSieveLevel`.
#[must_use]
pub fn prime_decompose_with_level(
    ops: &[CompactOp],
    width: usize,
    level: PrimeSieveLevel,
) -> PrimeDecompResult {
    match level {
        PrimeSieveLevel::Level12Strict => prime_decompose(ops, width),
        PrimeSieveLevel::Level3Arithmetic => prime_decompose_level3(ops, width),
    }
}
