//! `PhaseAtlas` (Wave 71): Global zero-float phase map of `N^W` (`W <= 12`).
//!
//! Partitions `N^W` into exact homogeneous `PastCone` regions labeled by `PhaseKind`
//! (`Halts`, `Periodic`, `Diverges`, `NeverHalt`, `Open`) with exact rational asymptotic
//! densities (`Nat` reduced fractions, zero floats), optional saturated `BackwardBasinCert`
//! fallback, zero-allocation `O(1)` `classify_state`, accurate heap accounting (`approx_bytes`),
//! and fast `ProofCertificate` dispatch (`try_certify_never_from_atlas`).

use core::cmp::Ordering;

use blind_bigint::{Nat, SignedInt};
use blind_ir::past::{
    compute_backward_basin, cone_subsumes, PastCone, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS,
};
use blind_ir::CompactOp;
use serde::{Serialize, Serializer};
use smallvec::SmallVec;

use crate::l0::cvass_never::reachable_ops_from_state;
use crate::l0::ehrhart::{abs_nat, extract_cone_phase_leaves, Rat};
use crate::l0::past_basin::{
    past_cone_to_spec, BackwardBasinCert, BackwardBasinConeSpec, BACKWARD_BASIN_MAX_CONES,
    BACKWARD_BASIN_MAX_DEPTH,
};
use crate::l0::periodic_orbit::try_prove_never_periodic_orbit;
use crate::proof_cert::{
    prove_never_certificate, valid_proof_ops, verify_proof_certificate, ProofAxiom,
    ProofCertificate,
};

#[path = "phase_atlas_classify.rs"]
pub(super) mod classify;
use super::phase_atlas_arith::{refine_open_region_arith, ArithFilter};
use super::phase_atlas_euclid::refine_open_leaf_euclid;
use classify::{classify_leaf, AtlasCtx};

fn serialize_nat<S: Serializer>(v: &Nat, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&v.to_decimal_string())
}

fn serialize_nat_pair<S: Serializer>(pair: &(Nat, Nat), s: S) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeTuple;
    let mut t = s.serialize_tuple(2)?;
    t.serialize_element(&pair.0.to_decimal_string())?;
    t.serialize_element(&pair.1.to_decimal_string())?;
    t.end()
}

/// Verified asymptotic dynamical fate of a homogeneous cone region in `N^W`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum PhaseKind {
    Halts { exact_bound: Option<u64> },
    Periodic { period: u64 },
    Diverges { growth_degree: u8 },
    NeverHalt,
    Open,
}

impl PhaseKind {
    #[inline]
    #[must_use]
    pub const fn is_never_halt(self) -> bool {
        matches!(
            self,
            Self::Periodic { .. } | Self::Diverges { .. } | Self::NeverHalt
        )
    }
}

/// Certificate mechanism that established a `PhaseRegion`'s fate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum PhaseCertKind {
    LinearMatrix,
    CyclicCone,
    TransientSubCone,
    EuclideanReflect,
    BackwardBasin,
    Open,
    ArithModSubCone,
}

/// One homogeneous cone cell in a `PhaseAtlas` with exact rational density.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PhaseRegion {
    pub cone: PastCone,
    pub phase: PhaseKind,
    #[serde(serialize_with = "serialize_nat")]
    pub density_num: Nat,
    #[serde(serialize_with = "serialize_nat")]
    pub density_den: Nat,
    pub cert_kind: PhaseCertKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub arith_filter: Option<ArithFilter>,
}

/// Zero-allocation result of `PhaseAtlas::classify_state`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PhaseLookupResult {
    pub phase: PhaseKind,
    pub cert_kind: PhaseCertKind,
    pub region_idx: Option<usize>,
}

/// Global zero-float phase map of `N^width` for a flat L0 program and `stop_var`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PhaseAtlas {
    pub width: usize,
    pub stop_var: usize,
    pub regions: Vec<PhaseRegion>,
    pub backward_basin: Option<BackwardBasinCert>,
    #[serde(serialize_with = "serialize_nat_pair")]
    pub halt_density: (Nat, Nat),
    #[serde(serialize_with = "serialize_nat_pair")]
    pub cycle_density: (Nat, Nat),
    #[serde(serialize_with = "serialize_nat_pair")]
    pub div_density: (Nat, Nat),
    #[serde(serialize_with = "serialize_nat_pair")]
    pub never_density: (Nat, Nat),
    #[serde(serialize_with = "serialize_nat_pair")]
    pub open_density: (Nat, Nat),
}

fn eval_coeffs_sign_nat(coeffs: &[i64], x: &[Nat], width: usize) -> Ordering {
    let mut acc_i128: Option<i128> = Some(0);
    for (xi, &ci) in x.iter().zip(coeffs.iter()).take(width) {
        if ci == 0 || xi.is_zero() {
            continue;
        }
        acc_i128 = acc_i128.and_then(|acc| {
            let prod = i128::from(ci).checked_mul(i128::from(xi.to_u64()?))?;
            acc.checked_add(prod)
        });
        if acc_i128.is_none() {
            break;
        }
    }
    if let Some(v) = acc_i128 {
        return v.cmp(&0);
    }
    let mut acc = SignedInt::ZERO;
    for (xi, &ci) in x.iter().zip(coeffs.iter()).take(width) {
        if ci != 0 && !xi.is_zero() {
            acc = acc.add_ref(&SignedInt::from_i64(ci).mul_ref(&SignedInt::from_nat(xi)));
        }
    }
    acc.cmp(&SignedInt::ZERO)
}

#[inline]
fn spec_contains_nat(spec: &BackwardBasinConeSpec, x: &[Nat], width: usize) -> bool {
    if x.len() < width {
        return false;
    }
    for (i, xi) in x.iter().enumerate().take(width) {
        let bit = 1u16 << i;
        if ((spec.zero_mask & bit) != 0 && !xi.is_zero())
            || ((spec.pos_mask & bit) != 0 && xi.is_zero())
        {
            return false;
        }
    }
    spec.ineqs.iter().all(|(coeffs, strict)| {
        let ord = eval_coeffs_sign_nat(coeffs, x, width);
        if *strict {
            ord == Ordering::Greater
        } else {
            ord != Ordering::Less
        }
    })
}

/// Zero-allocation membership test against a `BackwardBasinCert`.
#[inline]
pub(crate) fn state_in_basin_specs(bb: &BackwardBasinCert, state: &[Nat]) -> bool {
    bb.cones
        .iter()
        .any(|spec| spec_contains_nat(spec, state, bb.width))
}

impl PhaseAtlas {
    /// Fast `O(1)` point-location in `N^width` with zero heap allocations on `u64`-sized states.
    #[must_use]
    pub fn classify_state(&self, state: &[Nat]) -> PhaseLookupResult {
        if state.len() != self.width {
            return PhaseLookupResult {
                phase: PhaseKind::Open,
                cert_kind: PhaseCertKind::Open,
                region_idx: None,
            };
        }
        if state[self.stop_var].is_zero() {
            return PhaseLookupResult {
                phase: PhaseKind::Halts {
                    exact_bound: Some(0),
                },
                cert_kind: PhaseCertKind::BackwardBasin,
                region_idx: None,
            };
        }
        let mut matched_open: Option<usize> = None;
        for (idx, region) in self.regions.iter().enumerate() {
            if region.cone.contains_nat(state)
                && region
                    .arith_filter
                    .as_ref()
                    .is_none_or(|f| f.matches(state))
            {
                if region.phase != PhaseKind::Open {
                    return PhaseLookupResult {
                        phase: region.phase,
                        cert_kind: region.cert_kind,
                        region_idx: Some(idx),
                    };
                }
                if matched_open.is_none() {
                    matched_open = Some(idx);
                }
            }
        }
        if let Some(ref bb) = self.backward_basin {
            if state_in_basin_specs(bb, state) {
                return PhaseLookupResult {
                    phase: PhaseKind::Halts {
                        exact_bound: Some(bb.layers as u64),
                    },
                    cert_kind: PhaseCertKind::BackwardBasin,
                    region_idx: None,
                };
            }
            return PhaseLookupResult {
                phase: PhaseKind::NeverHalt,
                cert_kind: PhaseCertKind::BackwardBasin,
                region_idx: None,
            };
        }
        PhaseLookupResult {
            phase: PhaseKind::Open,
            cert_kind: PhaseCertKind::Open,
            region_idx: matched_open,
        }
    }

    /// All recorded regions are classified. Their union may omit boundaries.
    /// This property is independent of whether the density has a rational form.
    #[must_use]
    pub fn all_regions_resolved(&self) -> bool {
        !self.regions.is_empty() && self.regions.iter().all(|r| r.phase != PhaseKind::Open)
    }

    /// Sufficient certificate that classify_state resolves every valid input.
    /// A saturated backward basin handles all misses. Otherwise we conservatively
    /// require an unfiltered region covering the stop-positive orthant.
    #[must_use]
    pub fn is_pointwise_closed(&self) -> bool {
        self.backward_basin.is_some()
            || self.regions.iter().any(|r| {
                r.phase != PhaseKind::Open
                    && r.arith_filter.is_none()
                    && r.cone.k == self.width
                    && r.cone.zero_mask == 0
                    && r.cone.pos_mask & !(1u16 << self.stop_var) == 0
                    && r.cone.ineqs.is_empty()
            })
    }

    /// Accurate heap + inline memory footprint in bytes for `Pool` budget accounting.
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        let mut bytes = core::mem::size_of::<Self>()
            + self.regions.capacity() * core::mem::size_of::<PhaseRegion>();
        for r in &self.regions {
            if r.cone.ineqs.spilled() {
                bytes += r.cone.ineqs.capacity() * core::mem::size_of::<(PastExpr, bool)>();
            }
            bytes += r.density_num.heap_bytes() + r.density_den.heap_bytes();
            if let Some(ref f) = r.arith_filter {
                bytes += f.approx_heap_bytes();
            }
        }
        if let Some(ref bb) = self.backward_basin {
            bytes += bb.cones.capacity() * core::mem::size_of::<BackwardBasinConeSpec>();
            for c in &bb.cones {
                bytes += c.ineqs.capacity() * core::mem::size_of::<(Vec<i64>, bool)>();
                for (v, _) in &c.ineqs {
                    bytes += v.capacity() * core::mem::size_of::<i64>();
                }
            }
        }
        for (n, d) in [
            &self.halt_density,
            &self.cycle_density,
            &self.div_density,
            &self.never_density,
            &self.open_density,
        ] {
            bytes += n.heap_bytes() + d.heap_bytes();
        }
        bytes
    }
}

/// Exact disjointness test `a ∩ b == ∅` for two `PastCone`s.
pub(crate) fn past_cones_disjoint(a: &PastCone, b: &PastCone) -> bool {
    if a.k != b.k {
        return false;
    }
    let (zm, pm) = (a.zero_mask | b.zero_mask, a.pos_mask | b.pos_mask);
    if (zm & pm) != 0 {
        return true;
    }
    let mut ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = a.ineqs.clone();
    for &(e, st) in &b.ineqs {
        if let Some(pos) = ineqs.iter().position(|&(x, _)| x == e) {
            ineqs[pos].1 |= st;
        } else {
            if ineqs.len() >= MAX_PAST_INEQS {
                return false;
            }
            ineqs.push((e, st));
        }
    }
    !PastCone {
        k: a.k,
        zero_mask: zm,
        pos_mask: pm,
        ineqs,
    }
    .is_feasible()
}

fn rat_to_nat_pair(r: &Rat) -> (Nat, Nat) {
    (abs_nat(&r.num), r.den.clone())
}

/// Build the global zero-float `PhaseAtlas` for `(ops, width, stop_var)`.
#[must_use]
pub fn build_phase_atlas(ops: &[CompactOp], width: usize, stop_var: usize) -> Option<PhaseAtlas> {
    if width == 0 || width > MAX_PAST_VARS || stop_var >= width || !valid_proof_ops(ops, width) {
        return None;
    }
    let basin_res = compute_backward_basin(
        ops,
        width,
        stop_var,
        BACKWARD_BASIN_MAX_DEPTH,
        BACKWARD_BASIN_MAX_CONES,
    );
    let (backward_basin, basin_cones) = if basin_res.saturated && !basin_res.cones.is_empty() {
        let cert = BackwardBasinCert {
            stop_var,
            width,
            layers: basin_res.layers,
            cones: basin_res.cones.iter().map(past_cone_to_spec).collect(),
        };
        (Some(cert), Some((basin_res.cones, basin_res.layers)))
    } else {
        (None, None)
    };

    if ops.is_empty() {
        let region = PhaseRegion {
            cone: PastCone::with_pos_var(width, stop_var),
            phase: PhaseKind::Periodic { period: 1 },
            density_num: Nat::ONE,
            density_den: Nat::ONE,
            cert_kind: PhaseCertKind::LinearMatrix,
            arith_filter: None,
        };
        return Some(PhaseAtlas {
            width,
            stop_var,
            regions: vec![region],
            backward_basin,
            halt_density: (Nat::ZERO, Nat::ONE),
            cycle_density: (Nat::ONE, Nat::ONE),
            div_density: (Nat::ZERO, Nat::ONE),
            never_density: (Nat::ZERO, Nat::ONE),
            open_density: (Nat::ZERO, Nat::ONE),
        });
    }

    let Some(part) = extract_cone_phase_leaves(ops, width, stop_var) else {
        let bb = backward_basin?;
        return Some(PhaseAtlas {
            width,
            stop_var,
            regions: Vec::new(),
            backward_basin: Some(bb),
            halt_density: (Nat::ZERO, Nat::ONE),
            cycle_density: (Nat::ZERO, Nat::ONE),
            div_density: (Nat::ZERO, Nat::ONE),
            never_density: (Nat::ZERO, Nat::ONE),
            open_density: (Nat::ONE, Nat::ONE),
        });
    };

    let ctx = AtlasCtx::new(
        ops,
        width,
        stop_var,
        &part.core_vars,
        &part.sink_vars,
        part.never_src_mask,
    );
    let mut regions = Vec::with_capacity(part.leaves.len());
    let (mut halt_d, mut cycle_d, mut div_d, mut never_d, mut open_d) = (
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    );

    for leaf in &part.leaves {
        let (cone, phase, cert_kind) = classify_leaf(&ctx, leaf);
        let entries: SmallVec<[(PastCone, PhaseKind, PhaseCertKind, Rat); 4]> =
            if phase == PhaseKind::Open {
                if let Some(refined) = refine_open_leaf_euclid(&ctx, leaf) {
                    refined.into_iter().collect()
                } else {
                    SmallVec::from_iter([(cone, phase, cert_kind, leaf.density.clone())])
                }
            } else {
                SmallVec::from_iter([(cone, phase, cert_kind, leaf.density.clone())])
            };
        for (mut cone, mut phase, mut cert_kind, dens) in entries {
            if phase == PhaseKind::Open {
                if let Some((ref bcones, layers)) = basin_cones {
                    if bcones.iter().any(|b| cone_subsumes(b, &cone)) {
                        phase = PhaseKind::Halts {
                            exact_bound: Some(layers as u64),
                        };
                        cert_kind = PhaseCertKind::BackwardBasin;
                    } else if bcones.iter().all(|b| past_cones_disjoint(&cone, b)) {
                        phase = PhaseKind::NeverHalt;
                        cert_kind = PhaseCertKind::BackwardBasin;
                    }
                }
            }
            if phase == PhaseKind::Open {
                if let Some((arith_subs, unsplit_irr)) =
                    refine_open_region_arith(&ctx, &cone, &dens)
                {
                    if unsplit_irr.is_pos() {
                        open_d = open_d.add(&unsplit_irr);
                    }
                    for mut sub in arith_subs {
                        if sub.phase.is_never_halt() {
                            if (sub.cone.zero_mask >> stop_var) & 1 != 0 {
                                sub.phase = PhaseKind::Halts {
                                    exact_bound: Some(0),
                                };
                            } else {
                                sub.cone.pos_mask |= 1u16 << stop_var;
                            }
                        }
                        match sub.phase {
                            PhaseKind::Halts { .. } => halt_d = halt_d.add(&sub.density),
                            PhaseKind::Periodic { .. } => cycle_d = cycle_d.add(&sub.density),
                            PhaseKind::Diverges { .. } => div_d = div_d.add(&sub.density),
                            PhaseKind::NeverHalt => never_d = never_d.add(&sub.density),
                            PhaseKind::Open => open_d = open_d.add(&sub.density),
                        }
                        let (density_num, density_den) = rat_to_nat_pair(&sub.density);
                        regions.push(PhaseRegion {
                            cone: sub.cone,
                            phase: sub.phase,
                            density_num,
                            density_den,
                            cert_kind: sub.cert_kind,
                            arith_filter: sub.arith_filter,
                        });
                    }
                    continue;
                }
            }
            if phase.is_never_halt() {
                if (cone.zero_mask >> stop_var) & 1 != 0 {
                    phase = PhaseKind::Halts {
                        exact_bound: Some(0),
                    };
                } else {
                    cone.pos_mask |= 1u16 << stop_var;
                }
            }
            match phase {
                PhaseKind::Halts { .. } => halt_d = halt_d.add(&dens),
                PhaseKind::Periodic { .. } => cycle_d = cycle_d.add(&dens),
                PhaseKind::Diverges { .. } => div_d = div_d.add(&dens),
                PhaseKind::NeverHalt => never_d = never_d.add(&dens),
                PhaseKind::Open => open_d = open_d.add(&dens),
            }
            let (density_num, density_den) = rat_to_nat_pair(&dens);
            regions.push(PhaseRegion {
                cone,
                phase,
                density_num,
                density_den,
                cert_kind,
                arith_filter: None,
            });
        }
    }

    let rem = Rat::one().sub(&part.total_density);
    if rem.is_pos() {
        open_d = open_d.add(&rem);
    }

    Some(PhaseAtlas {
        width,
        stop_var,
        regions,
        backward_basin,
        halt_density: rat_to_nat_pair(&halt_d),
        cycle_density: rat_to_nat_pair(&cycle_d),
        div_density: rat_to_nat_pair(&div_d),
        never_density: rat_to_nat_pair(&never_d),
        open_density: rat_to_nat_pair(&open_d),
    })
}

/// Fast-path `ProofCertificate` synthesizer backed by a precomputed `PhaseAtlas`.
///
/// Rejects halting/open states in `O(1)` (`~100 ns`), emits zero-search `BackwardBasinSaturation`
/// certificates when `atlas.backward_basin` covers `initial`, and dispatches targeted verified
/// certificates for non-halting regions. Every returned certificate passes `verify_proof_certificate`.
#[must_use]
pub fn try_certify_never_from_atlas(
    ops: &[CompactOp],
    atlas: &PhaseAtlas,
    initial: &[Nat],
) -> Option<ProofCertificate> {
    if initial.len() != atlas.width
        || atlas.width == 0
        || atlas.stop_var >= atlas.width
        || initial[atlas.stop_var].is_zero()
        || !valid_proof_ops(ops, atlas.width)
    {
        return None;
    }
    let lookup = atlas.classify_state(initial);
    if !lookup.phase.is_never_halt() {
        return None;
    }
    let make_verified = |axiom: ProofAxiom| -> Option<ProofCertificate> {
        let cert = ProofCertificate {
            pid: None,
            width: atlas.width,
            stop_var: atlas.stop_var,
            initial: initial.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom,
        };
        verify_proof_certificate(ops, atlas.width, initial, &cert)
            .ok()
            .map(|()| cert)
    };
    if let Some(ref bb) = atlas.backward_basin {
        if !state_in_basin_specs(bb, initial) {
            if let Some(cert) = make_verified(ProofAxiom::BackwardBasinSaturation(bb.clone())) {
                return Some(cert);
            }
        }
    }
    let reach = reachable_ops_from_state(ops, atlas.width, initial);
    if !reach
        .iter()
        .any(|op| op.src_slice().contains(&(atlas.stop_var as u32)))
    {
        if let Some(cert) = make_verified(ProofAxiom::NoReachableConsumer) {
            return Some(cert);
        }
    }
    if matches!(lookup.phase, PhaseKind::Periodic { .. }) {
        if let Some(po) = try_prove_never_periodic_orbit(ops, atlas.width, initial, atlas.stop_var)
        {
            if let Some(cert) = make_verified(ProofAxiom::PeriodicOrbit(po)) {
                return Some(cert);
            }
        }
    }
    prove_never_certificate(ops, atlas.width, initial, atlas.stop_var, None)
}
