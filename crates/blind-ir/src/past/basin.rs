//! Exact backward halting basin saturation `B_0 = {x[sv] == 0}`, `B_{k+1} = B_k ∪ P^{-1}(B_k)`.
//!
//! When saturation completes (`saturated == true`), the finite union `⋃ cones` equals the
//! ENTIRE exact halting basin `B_∞ ⊆ N^W` of the program:
//! - Every concrete state `x` inside `⋃ cones` reaches `x[sv] == 0` in at most `layers` passes.
//! - Every concrete state `x` OUTSIDE `⋃ cones` is mathematically proved to NEVER halt!

use blind_bigint::Nat;
use serde::Serialize;

use crate::ir::CompactOp;
use crate::past::symbolic::{
    cone_subsumes, merge_and_prune_cones, pullback_prog, PastCone, MAX_PAST_VARS,
};

/// Result of exact symbolic backward halting basin saturation from `B_0 = {x[stop_var] == 0}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BackwardBasinResult {
    pub stop_var: usize,
    pub width: usize,
    pub layers: usize,
    pub saturated: bool,
    pub cones: Vec<PastCone>,
    pub layer_cone_counts: Vec<usize>,
}

/// Exact union-preserving relaxation: since `B_0 = {x[sv] == 0} ⊆ ⋃ all_cones`,
/// `B_0 ∪ C == B_0 ∪ (C without x[sv] > 0)` for every cone `C`.
fn relax_stop_var(cone: &PastCone, stop_var: usize) -> PastCone {
    let mut out = cone.clone();
    out.pos_mask &= !(1u16 << stop_var);
    out
}

/// Compute exact backward halting basin `B_0 = {x[sv] == 0}, B_{k+1} = B_k ∪ P^{-1}(B_k)`
/// up to `max_depth` backward passes and `max_cones` total/frontier cones.
#[must_use]
pub fn compute_backward_basin(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
    max_depth: usize,
    max_cones: usize,
) -> BackwardBasinResult {
    if width == 0 || width > MAX_PAST_VARS || stop_var >= width || max_cones == 0 {
        return BackwardBasinResult {
            stop_var,
            width,
            layers: 0,
            saturated: false,
            cones: Vec::new(),
            layer_cone_counts: Vec::new(),
        };
    }

    let b0 = PastCone::with_zero_var(width, stop_var);
    let mut all_cones = vec![b0.clone()];
    let mut frontier = vec![b0];
    let mut layer_cone_counts = vec![1usize];
    let mut layers = 0usize;
    let mut saturated = false;

    for depth in 1..=max_depth {
        let Some(pulled) = pullback_prog(ops, &frontier, max_cones) else {
            break;
        };

        // Keep only newly uncovered cones (not subsumed by existing basin `all_cones`).
        let mut new_frontier: Vec<PastCone> = Vec::new();
        for c in pulled {
            if all_cones.iter().any(|existing| cone_subsumes(existing, &c)) {
                continue;
            }
            new_frontier.push(c);
        }
        merge_and_prune_cones(&mut new_frontier);

        if new_frontier.is_empty() {
            saturated = true;
            break;
        }

        // Fold relaxed copies into candidate `next_all` while preserving `B_0 ⊆ ⋃ next_all`.
        let mut next_all = all_cones.clone();
        for c in &new_frontier {
            let relaxed = relax_stop_var(c, stop_var);
            if !next_all.iter().any(|e| cone_subsumes(e, &relaxed)) {
                next_all.retain(|e| !cone_subsumes(&relaxed, e));
                next_all.push(relaxed);
            }
        }
        merge_and_prune_cones(&mut next_all);

        if next_all.len() > max_cones {
            break;
        }

        all_cones = next_all;
        layer_cone_counts.push(new_frontier.len());
        layers = depth;
        frontier = new_frontier;
    }

    BackwardBasinResult {
        stop_var,
        width,
        layers,
        saturated,
        cones: all_cones,
        layer_cone_counts,
    }
}

/// Exact membership test: returns `true` iff concrete state `x` belongs to `⋃ cones`.
#[must_use]
pub fn state_in_basin(cones: &[PastCone], x: &[Nat]) -> bool {
    cones.iter().any(|c| c.contains_nat(x))
}
