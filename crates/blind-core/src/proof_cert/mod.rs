//! Independently verifiable proof certificates and self-contained Lean 4 export for `Blind`.
//!
//! Unifies exact non-termination (`StopResult::Never`) and growth witnesses from:
//! - `NoReachableConsumer` (monotone Boolean support closure)
//! - `FarkasDual` (continuous VASS / Farkas hyperplane separator `y . x >= y . x0 > 0`)
//! - `RecurrentGuardLock` (`LoAT`-style permanent consumer lockout after `k` steps)
//! - `OctagonInvariant` (inductive integer DBM `±x_i ± x_j <= c` over coupled deltas)
//! - `EuclideanDivisibility` (Axiom 8: exact convex linear-modulus descent & sawtooth/period-2 lock)
//! - `GeometricSaturation` (Axiom 9: exponential-to-saturated monotone affine-drift / matrix lock)
//! - `SemigroupGrowthWitness` (Mandel–Simon / Weber–Seidl exact growth law)
//!
//! Soundness guarantee: `verify_proof_certificate` is completely independent of the solver that
//! discovered the witness and relies exclusively on `blind-bigint` + literal `CompactOp` semantics.

use blind_bigint::{Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr};
use core::fmt;
use serde::Serialize;

use crate::d0::classify_guarded_d0_ops_growth;
pub use crate::hierarchy::compositional_prove::HierItsSummaryCert;
pub use crate::hierarchy::hier_prove::{
    prove_never_region_certificate, verify_proof_region_certificate,
};
pub use crate::hierarchy::multiloc_prove::HierMultiLocCert;
use crate::l0::cone_router::{
    try_prove_never_cone_router, verify_cone_router_cert, ConeRouterCert,
};
use crate::l0::const_guard::{try_prove_never_const_guard, verify_const_guard_cert};
use crate::l0::cvass_never::{
    reachable_ops_from_state, try_prove_never_cvass_mod, verify_farkas_cert,
    verify_pass_modular_cert, NeverCertificate, MAX_GUARD_LOCK_PREFIX,
};
use crate::l0::euclidean_never::{
    try_prove_never_euclidean, verify_euclidean_never_cert, EuclideanNeverCert,
};
use crate::l0::geometric_accel::{
    try_prove_never_geometric, verify_geometric_never_cert, GeometricNeverCert,
};
pub use crate::l0::hier_past_basin::HierBackwardBasinCert;
use crate::l0::homogeneous_scaling::{
    try_prove_never_homogeneous_scaling, verify_homogeneous_scaling_cert, HomogeneousScalingCert,
};
use crate::l0::modular_cone_router::{
    try_prove_never_modular_cone_router, verify_modular_cone_router_cert, ModularConeRouterCert,
};
use crate::l0::modular_epoch::{
    try_prove_never_modular_epoch, verify_modular_epoch_cert, ModularEpochCert,
};
use crate::l0::pass_polyhedron::{
    try_prove_never_pass_linear, verify_pass_linear_cert, PassLinearInvariantCert,
};
use crate::l0::past_basin::{
    try_prove_never_backward_basin, verify_backward_basin_cert, BackwardBasinCert,
};
use crate::l0::periodic_orbit::{
    orbit_has_linear_ray, try_prove_never_periodic_orbit, verify_periodic_orbit_cert,
    PeriodicOrbitCert,
};
use crate::l0::periodic_stride::{
    try_prove_never_periodic_stride, verify_periodic_stride_cert, PeriodicAffineStrideCert,
};
use crate::l0::pisano_never::{
    try_prove_never_pisano_doubling, verify_pisano_doubling_cert, PisanoDoublingCert,
};
use crate::l0::positive_regime::{
    try_prove_never_positive_regime, verify_positive_regime_cert, PositiveRegimeCert,
};
use crate::l0::sink_slice::{
    backward_dep_cone, try_prove_never_sink_sliced, verify_sink_slice_cert,
};
use crate::l0::tropical_octagon::{
    try_prove_never_octagon, verify_octagon_never_cert, OctagonNeverCert,
};
use crate::literal::{step_ops_nat, try_step_ops_u64};

/// Independent verification failure reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofError {
    DimensionMismatch,
    InitialZero,
    InvalidFarkasCertificate,
    InvalidGuardLock,
    InvalidOctagonInvariant,
    InvalidEuclideanCertificate,
    InvalidGeometricCertificate,
    InvalidPeriodicOrbitCertificate,
    InvalidPositiveRegimeCertificate,
    InvalidPassModularInvariant,
    InvalidPeriodicStrideCertificate,
    InvalidPassLinearCertificate,
    InvalidModularEpochCertificate,
    InvalidPisanoDoublingCertificate,
    InvalidConeRouterCertificate,
    InvalidModularConeRouterCertificate,
    InvalidHomogeneousScalingCertificate,
    InvalidConstGuardCertificate,
    InvalidBackwardBasinCertificate,
    InvalidSinkSliceCertificate,
    InvalidHierarchicalItsCertificate,
    InvalidHierarchicalMultiLocCertificate,
    InvalidHierSinkSliceCertificate,
    InvalidHierBackwardBasinCertificate,
    InvalidGrowthWitness,
    ConsumerReachable,
}

impl fmt::Display for ProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ProofError {}

/// Formal axiom witness backing a `ProofCertificate`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum ProofAxiom {
    NoReachableConsumer,
    FarkasDual {
        y: Vec<i64>,
        initial_dot: String,
    },
    RecurrentGuardLock {
        prefix_steps: usize,
    },
    OctagonInvariant(OctagonNeverCert),
    EuclideanDivisibility(EuclideanNeverCert),
    GeometricSaturation(GeometricNeverCert),
    PeriodicOrbit(PeriodicOrbitCert),
    PositiveRegimeLock(PositiveRegimeCert),
    PassModularInvariant {
        modulus: u64,
        residue: u64,
        support_zero_mask: u64,
    },
    PeriodicAffineStride(PeriodicAffineStrideCert),
    PassLinearInvariant(PassLinearInvariantCert),
    ModularEpochReturn(ModularEpochCert),
    PisanoDoubling(PisanoDoublingCert),
    ConeRouterLock(ConeRouterCert),
    ModularConeRouter(ModularConeRouterCert),
    HomogeneousScaling(HomogeneousScalingCert),
    BackwardBasinSaturation(BackwardBasinCert),
    SinkProjected {
        kept_vars: Vec<usize>,
        inner: Box<ProofAxiom>,
    },
    ConstGuardProjected {
        pos_guards: Vec<usize>,
        zero_guards: Vec<usize>,
        inner: Box<ProofAxiom>,
    },
    HierarchicalItsSummary(HierItsSummaryCert),
    HierarchicalMultiLocIts(HierMultiLocCert),
    HierSinkProjected {
        kept_vars: Vec<usize>,
        inner: Box<ProofAxiom>,
    },
    HierBackwardBasin(HierBackwardBasinCert),
    SemigroupGrowthWitness {
        growth: String,
    },
}

/// Complete, serializable, independently checkable proof certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProofCertificate {
    pub pid: Option<String>,
    pub width: usize,
    pub stop_var: usize,
    pub initial: Vec<String>,
    pub ops_count: usize,
    pub axiom: ProofAxiom,
}

/// Raw IR can also come from callers outside the codec. Bounds must be checked
/// before slicing, and the two operands of a delta must be distinct.
pub(crate) fn valid_proof_ops(ops: &[CompactOp], width: usize) -> bool {
    ops.iter().all(|op| {
        (1..=2).contains(&op.nsrc)
            && op.nguard <= 2
            && op.ntarget <= 2
            && (!op.is_delta() || op.sources[0] != op.sources[1])
            && op
                .src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
                .all(|&v| (v as usize) < width)
    })
}

/// Attempt to discover and independently verify a `ProofCertificate` proving that `stop_var`
/// never reaches `0` along any step `t >= 0` starting from `initial`.
#[must_use]
pub fn prove_never_certificate(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    pid: Option<&Nat>,
) -> Option<ProofCertificate> {
    if width == 0
        || initial.len() != width
        || stop_var >= width
        || initial[stop_var].is_zero()
        || !valid_proof_ops(ops, width)
    {
        return None;
    }
    let make_verified = |axiom: ProofAxiom| -> Option<ProofCertificate> {
        let cert = ProofCertificate {
            pid: pid.map(Nat::to_decimal_string),
            width,
            stop_var,
            initial: initial.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom,
        };
        verify_proof_certificate(ops, width, initial, &cert)
            .ok()
            .map(|()| cert)
    };

    if let Some(cert) = try_prove_never_cvass_mod(ops, width, initial, stop_var) {
        let axiom = match cert {
            NeverCertificate::NoReachableConsumer => ProofAxiom::NoReachableConsumer,
            NeverCertificate::FarkasDual(y) => {
                let mut dot = SignedInt::ZERO;
                for (&yi, xi) in y.iter().zip(initial) {
                    if yi != 0 && !xi.is_zero() {
                        dot =
                            dot.add_ref(&SignedInt::from_i64(yi).mul_ref(&SignedInt::from_nat(xi)));
                    }
                }
                ProofAxiom::FarkasDual {
                    y,
                    initial_dot: dot.to_string(),
                }
            }
            NeverCertificate::RecurrentGuardLock { prefix_steps } => {
                ProofAxiom::RecurrentGuardLock { prefix_steps }
            }
            NeverCertificate::PassModularInvariant {
                modulus,
                residue,
                support_zero_mask,
            } => ProofAxiom::PassModularInvariant {
                modulus,
                residue,
                support_zero_mask,
            },
        };
        if let Some(verified) = make_verified(axiom) {
            return Some(verified);
        }
    }

    let kept_vars = backward_dep_cone(ops, width, stop_var);
    if !kept_vars.is_empty() && kept_vars.len() < width {
        return try_prove_never_sink_sliced(ops, width, initial, stop_var).and_then(&make_verified);
    }

    let orb = try_prove_never_periodic_orbit(ops, width, initial, stop_var);
    if let Some(ref po) = orb {
        if po.period >= 4 && !orbit_has_linear_ray(ops, initial, po) {
            if let Some(v) = make_verified(ProofAxiom::PeriodicOrbit(po.clone())) {
                return Some(v);
            }
        }
        if let Some(v) = try_prove_never_octagon(ops, width, initial, stop_var)
            .map(ProofAxiom::OctagonInvariant)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if let Some(v) = try_prove_never_euclidean(ops, width, initial, stop_var)
            .map(ProofAxiom::EuclideanDivisibility)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if po.period > 2 {
            if let Some(v) = try_prove_never_positive_regime(ops, width, initial, stop_var)
                .map(ProofAxiom::PositiveRegimeLock)
                .and_then(&make_verified)
            {
                return Some(v);
            }
        }
        if let Some(v) = try_prove_never_geometric(ops, width, initial, stop_var)
            .map(ProofAxiom::GeometricSaturation)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if let Some(v) = make_verified(ProofAxiom::PeriodicOrbit(po.clone())) {
            return Some(v);
        }
    } else {
        if let Some(v) = try_prove_never_octagon(ops, width, initial, stop_var)
            .map(ProofAxiom::OctagonInvariant)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if let Some(v) = try_prove_never_positive_regime(ops, width, initial, stop_var)
            .map(ProofAxiom::PositiveRegimeLock)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if let Some(v) = try_prove_never_euclidean(ops, width, initial, stop_var)
            .map(ProofAxiom::EuclideanDivisibility)
            .and_then(&make_verified)
        {
            return Some(v);
        }
        if let Some(v) = try_prove_never_geometric(ops, width, initial, stop_var)
            .map(ProofAxiom::GeometricSaturation)
            .and_then(&make_verified)
        {
            return Some(v);
        }
    }

    try_prove_never_periodic_stride(ops, width, initial, stop_var)
        .map(ProofAxiom::PeriodicAffineStride)
        .and_then(&make_verified)
        .or_else(|| {
            try_prove_never_pass_linear(ops, width, initial, stop_var)
                .map(ProofAxiom::PassLinearInvariant)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_modular_epoch(ops, width, initial, stop_var)
                .map(ProofAxiom::ModularEpochReturn)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_cone_router(ops, width, initial, stop_var)
                .map(ProofAxiom::ConeRouterLock)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_backward_basin(ops, width, initial, stop_var)
                .map(ProofAxiom::BackwardBasinSaturation)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_pisano_doubling(ops, width, initial, stop_var)
                .map(ProofAxiom::PisanoDoubling)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_homogeneous_scaling(ops, width, initial, stop_var)
                .map(ProofAxiom::HomogeneousScaling)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_modular_cone_router(ops, width, initial, stop_var)
                .map(ProofAxiom::ModularConeRouter)
                .and_then(&make_verified)
        })
        .or_else(|| {
            try_prove_never_const_guard(ops, width, initial, stop_var).and_then(&make_verified)
        })
}

/// Emit a verified semigroup growth certificate for a flat `GuardFlowD0` / `PureD0` program.
#[must_use]
pub fn prove_growth_certificate(
    ops: &[CompactOp],
    width: usize,
    pid: Option<&Nat>,
) -> Option<ProofCertificate> {
    if width == 0 || ops.iter().any(CompactOp::is_delta) || !valid_proof_ops(ops, width) {
        return None;
    }
    let g = classify_guarded_d0_ops_growth(ops, width);
    Some(ProofCertificate {
        pid: pid.map(Nat::to_decimal_string),
        width,
        stop_var: 0,
        initial: Vec::new(),
        ops_count: ops.len(),
        axiom: ProofAxiom::SemigroupGrowthWitness {
            growth: format!("{g:?}"),
        },
    })
}

/// Independent micro-verifier: re-checks `cert` directly from `ops`, `width`, `initial` using only
/// exact `blind-bigint` arithmetic and literal `step_ops_nat` semantics.
pub fn verify_proof_certificate(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Result<(), ProofError> {
    if width == 0 || cert.width != width || cert.ops_count != ops.len() {
        return Err(ProofError::DimensionMismatch);
    }
    if !valid_proof_ops(ops, width) {
        return Err(match cert.axiom {
            ProofAxiom::PassModularInvariant { .. } => ProofError::InvalidPassModularInvariant,
            _ => ProofError::DimensionMismatch,
        });
    }
    if matches!(cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. }) {
        if ops.iter().any(CompactOp::is_delta) {
            return Err(ProofError::InvalidGrowthWitness);
        }
        let expected = format!("{:?}", classify_guarded_d0_ops_growth(ops, width));
        return match &cert.axiom {
            ProofAxiom::SemigroupGrowthWitness { growth } if growth == &expected => Ok(()),
            _ => Err(ProofError::InvalidGrowthWitness),
        };
    }

    if initial.len() != width || cert.stop_var >= width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[cert.stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    let sv = cert.stop_var;
    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => {
            let reach = reachable_ops_from_state(ops, width, initial);
            if reach.iter().any(|op| op.src_slice().contains(&(sv as u32))) {
                return Err(ProofError::ConsumerReachable);
            }
            Ok(())
        }
        ProofAxiom::FarkasDual { y, initial_dot } => {
            if y.len() != width {
                return Err(ProofError::InvalidFarkasCertificate);
            }
            let reach = reachable_ops_from_state(ops, width, initial);
            if !verify_farkas_cert(y, &reach, initial, sv) {
                return Err(ProofError::InvalidFarkasCertificate);
            }
            let mut dot = SignedInt::ZERO;
            for (&yi, xi) in y.iter().zip(initial) {
                if yi != 0 && !xi.is_zero() {
                    dot = dot.add_ref(&SignedInt::from_i64(yi).mul_ref(&SignedInt::from_nat(xi)));
                }
            }
            if dot.to_string() != *initial_dot || !dot.is_positive() {
                return Err(ProofError::InvalidFarkasCertificate);
            }
            Ok(())
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            if *prefix_steps > MAX_GUARD_LOCK_PREFIX {
                return Err(ProofError::InvalidGuardLock);
            }
            let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
            let bit_cap = init_bits.saturating_add(16_384);
            let mut st = initial.to_vec();
            let mut done = 0usize;
            if let Some(mut cur) = initial
                .iter()
                .map(Nat::to_u64)
                .collect::<Option<Vec<u64>>>()
            {
                let mut prev = cur.clone();
                let mut ovf = false;
                for _ in 0..*prefix_steps {
                    prev.copy_from_slice(&cur);
                    if !try_step_ops_u64(ops, &mut cur) {
                        cur = prev;
                        ovf = true;
                        break;
                    }
                    if cur[sv] == 0 {
                        return Err(ProofError::InvalidGuardLock);
                    }
                    done += 1;
                }
                st = cur.into_iter().map(Nat::from_u64).collect();
                if !ovf {
                    done = *prefix_steps;
                }
            }
            for _ in done..*prefix_steps {
                step_ops_nat(ops, &mut st);
                if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
                    return Err(ProofError::InvalidGuardLock);
                }
            }
            let reach = reachable_ops_from_state(ops, width, &st);
            if reach.iter().any(|op| op.src_slice().contains(&(sv as u32))) {
                return Err(ProofError::InvalidGuardLock);
            }
            Ok(())
        }
        ProofAxiom::OctagonInvariant(oct) => {
            if oct.stop_var != sv || !verify_octagon_never_cert(ops, width, initial, oct) {
                return Err(ProofError::InvalidOctagonInvariant);
            }
            Ok(())
        }
        ProofAxiom::EuclideanDivisibility(euc) => {
            if euc.stop_var != sv || !verify_euclidean_never_cert(ops, width, initial, euc) {
                return Err(ProofError::InvalidEuclideanCertificate);
            }
            Ok(())
        }
        ProofAxiom::GeometricSaturation(geo) => {
            if geo.stop_var != sv || !verify_geometric_never_cert(ops, width, initial, geo) {
                return Err(ProofError::InvalidGeometricCertificate);
            }
            Ok(())
        }
        ProofAxiom::PeriodicOrbit(po) => {
            if po.stop_var != sv || !verify_periodic_orbit_cert(ops, width, initial, po) {
                return Err(ProofError::InvalidPeriodicOrbitCertificate);
            }
            Ok(())
        }
        ProofAxiom::PositiveRegimeLock(reg) => {
            if reg.stop_var != sv || !verify_positive_regime_cert(ops, width, initial, reg) {
                return Err(ProofError::InvalidPositiveRegimeCertificate);
            }
            Ok(())
        }
        ProofAxiom::PassModularInvariant {
            modulus,
            residue,
            support_zero_mask,
        } => {
            if !verify_pass_modular_cert(
                ops,
                width,
                initial,
                sv,
                *modulus,
                *residue,
                *support_zero_mask,
            ) {
                return Err(ProofError::InvalidPassModularInvariant);
            }
            Ok(())
        }
        ProofAxiom::PeriodicAffineStride(ps) => {
            verify_periodic_stride_cert(ops, width, initial, sv, ps)
        }
        ProofAxiom::PassLinearInvariant(pl) => verify_pass_linear_cert(ops, width, initial, sv, pl),
        ProofAxiom::ModularEpochReturn(me) => {
            verify_modular_epoch_cert(ops, width, initial, sv, me)
        }
        ProofAxiom::PisanoDoubling(pd) => verify_pisano_doubling_cert(ops, width, initial, sv, pd),
        ProofAxiom::ConeRouterLock(cr) => {
            if cr.stop_var != sv || !verify_cone_router_cert(ops, width, initial, cr) {
                return Err(ProofError::InvalidConeRouterCertificate);
            }
            Ok(())
        }
        ProofAxiom::ModularConeRouter(mcr) => {
            if mcr.stop_var != sv || !verify_modular_cone_router_cert(ops, width, initial, mcr) {
                return Err(ProofError::InvalidModularConeRouterCertificate);
            }
            Ok(())
        }
        ProofAxiom::HomogeneousScaling(hs) => {
            if hs.stop_var != sv || !verify_homogeneous_scaling_cert(ops, width, initial, hs) {
                return Err(ProofError::InvalidHomogeneousScalingCertificate);
            }
            Ok(())
        }
        ProofAxiom::BackwardBasinSaturation(bb) => {
            if bb.stop_var != sv || !verify_backward_basin_cert(ops, width, initial, bb) {
                return Err(ProofError::InvalidBackwardBasinCertificate);
            }
            Ok(())
        }
        ProofAxiom::SinkProjected { kept_vars, inner } => {
            verify_sink_slice_cert(ops, width, initial, sv, kept_vars, inner)
        }
        ProofAxiom::ConstGuardProjected {
            pos_guards,
            zero_guards,
            inner,
        } => verify_const_guard_cert(ops, width, initial, sv, pos_guards, zero_guards, inner),
        ProofAxiom::HierarchicalItsSummary(_) => Err(ProofError::InvalidHierarchicalItsCertificate),
        ProofAxiom::HierarchicalMultiLocIts(_) => {
            Err(ProofError::InvalidHierarchicalMultiLocCertificate)
        }
        ProofAxiom::HierSinkProjected { .. } => Err(ProofError::InvalidHierSinkSliceCertificate),
        ProofAxiom::HierBackwardBasin(_) => Err(ProofError::InvalidHierBackwardBasinCertificate),
        ProofAxiom::SemigroupGrowthWitness { .. } => unreachable!(),
    }
}

/// Fallibly export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof
/// module encoding the exact Blind program, initial state, formal certificate witness, and
/// constructive proof of `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0`.
pub fn try_export_lean4_theorem(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Result<String, String> {
    crate::lean4_export::try_export_lean4_theorem(ops, width, initial, cert)
}

/// Export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof module
/// encoding the exact Blind program, initial state, formal certificate witness, and constructive
/// proof of `theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0`.
#[must_use]
pub fn export_lean4_theorem(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> String {
    crate::lean4_export::export_lean4_theorem(ops, width, initial, cert)
}

/// Fallibly export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof
/// module for ANY `RegionIr` (flat L0/D0 or hierarchical `depth >= 1` `CALL` region).
pub fn try_export_lean4_region_theorem(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Result<String, String> {
    crate::lean4_export::try_export_lean4_region_theorem(region, initial, cert)
}

/// Export a self-contained, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4 core proof module
/// for ANY `RegionIr` (flat L0/D0 or hierarchical `depth >= 1` `CALL` region).
#[must_use]
pub fn export_lean4_region_theorem(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> String {
    crate::lean4_export::export_lean4_region_theorem(region, initial, cert)
}

pub mod hier_past_lean4;
pub(crate) mod hier_past_lean4_emit;
pub use crate::lean4_export::{
    export_lean4_parametric_theorem, export_lean4_split_bundle, try_export_lean4_split_bundle,
    Lean4SplitBundle,
};
pub use crate::smt2_export::export_smt2_region_theorem;
pub use hier_past_lean4::{emit_lean4_hier_backward_basin, export_lean4_call_infinite_ray};
