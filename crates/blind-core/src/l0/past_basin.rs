//! `BackwardBasinSaturation` (Axiom 18): Exact verifiable backward halting-basin saturation
//! proofs backed by `blind_ir::past`.
//!
//! Computes the exact backward halting basin `B_0 = {x[sv] == 0}`, `B_{k+1} = B_k ∪ P^{-1}(B_k)`
//! over homogeneous mixed cones in `N^W` (`W <= 12`). When saturation completes (`P^{-1}(B) ⊆ B`)
//! and `initial ∉ B`, the finite cone union `B` is an independently checkable non-termination
//! certificate proving `∀ t >= 0, (P^t(initial))[sv] > 0`.

use blind_bigint::Nat;
use blind_ir::past::{
    compute_backward_basin, cone_subsumes, pullback_prog, state_in_basin, PastCone, PastExpr,
    MAX_PAST_INEQS, MAX_PAST_VARS,
};
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::proof_cert::valid_proof_ops;

/// Default maximum backward saturation passes for Axiom 18 discovery.
pub const BACKWARD_BASIN_MAX_DEPTH: usize = 6;
/// Default maximum cone count for Axiom 18 discovery.
pub const BACKWARD_BASIN_MAX_CONES: usize = 32;

/// Serializable homogeneous mixed cone clause inside a `BackwardBasinCert`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BackwardBasinConeSpec {
    pub zero_mask: u16,
    pub pos_mask: u16,
    pub ineqs: Vec<(Vec<i64>, bool)>,
}

/// Independently verifiable `BackwardBasinSaturation` (Axiom 18) certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BackwardBasinCert {
    pub stop_var: usize,
    pub width: usize,
    pub layers: usize,
    pub cones: Vec<BackwardBasinConeSpec>,
}

#[must_use]
pub(crate) fn past_cone_to_spec(cone: &PastCone) -> BackwardBasinConeSpec {
    BackwardBasinConeSpec {
        zero_mask: cone.zero_mask,
        pos_mask: cone.pos_mask,
        ineqs: cone
            .ineqs
            .iter()
            .map(|&(e, strict)| (e.c[..cone.k].to_vec(), strict))
            .collect(),
    }
}

#[must_use]
pub(crate) fn spec_to_past_cone(spec: &BackwardBasinConeSpec, width: usize) -> Option<PastCone> {
    if width == 0 || width > MAX_PAST_VARS {
        return None;
    }
    let valid_bits = (1u16 << width) - 1;
    if (spec.zero_mask & !valid_bits) != 0
        || (spec.pos_mask & !valid_bits) != 0
        || (spec.zero_mask & spec.pos_mask) != 0
        || spec.ineqs.len() > MAX_PAST_INEQS
    {
        return None;
    }
    let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
    for (coeffs, strict) in &spec.ineqs {
        if coeffs.len() != width {
            return None;
        }
        ineqs.push((PastExpr::from_slice(coeffs), *strict));
    }
    let cone = PastCone {
        k: width,
        zero_mask: spec.zero_mask,
        pos_mask: spec.pos_mask,
        ineqs,
    };
    cone.is_feasible().then_some(cone)
}

/// Attempt to prove non-termination via exact backward halting-basin saturation.
///
/// Succeeds ONLY when `compute_backward_basin` saturates (`P^{-1}(B) ⊆ B`), `initial ∉ B`,
/// and the independent micro-verifier `verify_backward_basin_cert` accepts the certificate.
#[must_use]
pub fn try_prove_never_backward_basin(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<BackwardBasinCert> {
    if width == 0
        || width > MAX_PAST_VARS
        || stop_var >= width
        || initial.len() != width
        || initial[stop_var].is_zero()
        || !valid_proof_ops(ops, width)
    {
        return None;
    }

    let res = compute_backward_basin(
        ops,
        width,
        stop_var,
        BACKWARD_BASIN_MAX_DEPTH,
        BACKWARD_BASIN_MAX_CONES,
    );
    if !res.saturated || res.cones.is_empty() || state_in_basin(&res.cones, initial) {
        return None;
    }

    let cert = BackwardBasinCert {
        stop_var,
        width,
        layers: res.layers,
        cones: res.cones.iter().map(past_cone_to_spec).collect(),
    };
    verify_backward_basin_cert(ops, width, initial, &cert).then_some(cert)
}

/// Independent micro-verifier for `BackwardBasinCert` (Axiom 18).
///
/// Independently checks all 4 soundness obligations:
/// a) Bounds & valid cone specs (`1 <= width <= 12`, `stop_var < width`, `initial[stop_var] > 0`,
///    valid ops, non-empty feasible cone list).
/// b) Root coverage (`H = {x[stop_var] == 0} ⊆ B`).
/// c) Initial state outside basin (`initial ∉ B`).
/// d) Backward closure (`P^{-1}(B) ⊆ B`): recomputes `pullback_prog(ops, &cones, ...)` and
///    verifies every pulled-back cone is subsumed by at least one cone in `cones`.
#[must_use]
pub fn verify_backward_basin_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &BackwardBasinCert,
) -> bool {
    // (a) Bounds & structural validity.
    if width == 0
        || width > MAX_PAST_VARS
        || cert.width != width
        || cert.stop_var >= width
        || initial.len() != width
        || initial[cert.stop_var].is_zero()
        || cert.cones.is_empty()
        || !valid_proof_ops(ops, width)
    {
        return false;
    }

    let mut cones: Vec<PastCone> = Vec::with_capacity(cert.cones.len());
    for spec in &cert.cones {
        let Some(cone) = spec_to_past_cone(spec, width) else {
            return false;
        };
        cones.push(cone);
    }

    // (b) Root coverage: H = { x[stop_var] == 0 } ⊆ ⋃ cones.
    let root = PastCone::with_zero_var(width, cert.stop_var);
    if !cones.iter().any(|c| cone_subsumes(c, &root)) {
        return false;
    }

    // (c) Initial state outside basin: initial ∉ ⋃ cones.
    if state_in_basin(&cones, initial) {
        return false;
    }

    // (d) Backward closure: P^{-1}(B) ⊆ B.
    let verify_budget = cones.len().saturating_mul(16).max(256);
    let Some(pulled) = pullback_prog(ops, &cones, verify_budget) else {
        return false;
    };
    pulled
        .iter()
        .all(|p| cones.iter().any(|c| cone_subsumes(c, p)))
}
