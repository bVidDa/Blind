//! Wave 54B + Wave 4: Complete `L1/L2+ -> MultiLocIts` lowering, summary-assisted proving,
//! independent micro-verification, and Lean 4.37.0 summary bridge.
//!
//! Translates hierarchical guard arities (`0, 1, 2` guards inside `CALL` bodies AND parent
//! pre/post ops) into an exact multi-location CFG [`blind_its::MultiLocIts`], optionally
//! accelerating summarized `CallNode`s into direct `in_loc -> post_loc` summary edges with
//! precondition-violation edges routed to a dedicated `err_loc`.
//! Strictly zero-float (`i64`/`i128` + `blind-bigint`).

pub mod export_lean;
pub mod lower;

use blind_bigint::Nat;
use blind_ir::RegionIr;
use blind_its::{verify_multiloc_cert, verify_multiloc_its, MultiLocCert, MultiLocVerdict};
use serde::Serialize;

pub use export_lean::export_hier_multiloc_summary_lean4;
pub use lower::{
    lower_l1_to_multiloc_its, lower_l1_to_multiloc_its_with_summaries, LoweredHierMultiLoc,
};

use crate::hierarchy::compositional_prove::CallSummaryKind;
use crate::hierarchy::hier_prove::{advance_checked, step_region_bounded};
use crate::proof_cert::ProofError;
use lower::{MAX_MULTILOC_DEPTH, MAX_MULTILOC_L1_WIDTH};

pub(crate) const MAX_HIER_MULTILOC_PREFIX: usize = 4;
const QUICK_HALT_PROBE_STEPS: usize = 16;
const QUICK_HALT_FUEL: u64 = 32_768;
const QUICK_HALT_BIT_HEADROOM: u64 = 512;
const VERIFY_WORK_FUEL: u64 = 262_144;
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// Summary binding the `call_index`-th `CallNode` (in tree pre-order) to a verified
/// [`CallSummaryKind`] inside a summary-assisted [`HierMultiLocCert`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MultiLocCallSummary {
    pub call_index: usize,
    pub summary: CallSummaryKind,
}

/// Independently micro-verifiable hierarchical `MultiLocIts` non-termination certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HierMultiLocCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub multiloc_cert: MultiLocCert,
    #[serde(default)]
    pub call_summaries: Vec<MultiLocCallSummary>,
}

fn is_safety_cert(cert: &MultiLocCert) -> bool {
    matches!(
        cert,
        MultiLocCert::PerLocOctagon { .. }
            | MultiLocCert::PerLocFarkasPolyhedron { .. }
            | MultiLocCert::PerLocModular { .. }
    )
}

/// Independent micro-verifier for [`HierMultiLocCert`] (both standard and summary-assisted).
///
/// Re-runs any prefix steps literally (checking `x[stop_var] > 0` at every pass), deterministically
/// re-lowers `region` from the anchor state via [`lower_l1_to_multiloc_its_with_summaries`]
/// (which statically verifies every `CallSummaryKind` in `cert.call_summaries`), and checks the
/// safety certificate via [`blind_its::verify_multiloc_cert`].
pub fn verify_hier_multiloc_cert(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    cert: &HierMultiLocCert,
) -> Result<(), ProofError> {
    if !region.has_calls
        || !(1..=MAX_MULTILOC_DEPTH).contains(&region.depth)
        || region.width == 0
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
        || cert.stop_var != stop_var
        || cert.prefix_steps > MAX_HIER_MULTILOC_PREFIX
        || !is_safety_cert(&cert.multiloc_cert)
    {
        return Err(ProofError::InvalidHierarchicalMultiLocCertificate);
    }

    let anchor = if cert.prefix_steps == 0 {
        initial.to_vec()
    } else {
        let bit_cap = initial
            .iter()
            .map(Nat::bit_len)
            .max()
            .unwrap_or(0)
            .saturating_add(VERIFY_BIT_HEADROOM);
        let mut fuel = VERIFY_WORK_FUEL;
        advance_checked(
            region,
            initial,
            cert.prefix_steps,
            stop_var,
            &mut fuel,
            bit_cap,
        )
        .map_err(|()| ProofError::InvalidHierarchicalMultiLocCertificate)?
    };

    let lowered =
        lower_l1_to_multiloc_its_with_summaries(region, &anchor, stop_var, &cert.call_summaries)
            .ok_or(ProofError::InvalidHierarchicalMultiLocCertificate)?;
    if !verify_multiloc_cert(&lowered.spec, &cert.multiloc_cert) {
        return Err(ProofError::InvalidHierarchicalMultiLocCertificate);
    }
    Ok(())
}

/// Discover and independently verify a summary-assisted [`HierMultiLocCert`] using explicit
/// `call_summaries` (allocating `err_loc` and direct summary edges `in_loc -> post_loc`).
#[must_use]
pub fn try_prove_hier_multiloc_with_summaries(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    call_summaries: &[MultiLocCallSummary],
) -> Option<HierMultiLocCert> {
    let lowered =
        lower_l1_to_multiloc_its_with_summaries(region, initial, stop_var, call_summaries)?;
    let report = verify_multiloc_its(&lowered.spec, false, false);
    let MultiLocVerdict::Safe(multiloc_cert) = report.verdict else {
        return None;
    };
    let cert = HierMultiLocCert {
        stop_var,
        prefix_steps: 0,
        multiloc_cert,
        call_summaries: call_summaries.to_vec(),
    };
    verify_hier_multiloc_cert(region, initial, stop_var, &cert)
        .ok()
        .map(|()| cert)
}

/// Discover and independently verify a [`HierMultiLocCert`] for an `L1/L2+` [`RegionIr`].
///
/// Always runs a fast bounded literal halting probe first so halting programs return `None`
/// immediately with zero false positives.
#[must_use]
pub fn try_prove_hier_multiloc(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierMultiLocCert> {
    if !region.has_calls
        || !(1..=MAX_MULTILOC_DEPTH).contains(&region.depth)
        || region.width == 0
        || region.width > MAX_MULTILOC_L1_WIDTH
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }

    // 1. Quick literal halting probe (0 false positives on halting L1s) + collect prefix anchors.
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(QUICK_HALT_BIT_HEADROOM);
    let mut fuel = QUICK_HALT_FUEL;
    let mut probe_st = initial.to_vec();
    let mut anchors: Vec<Vec<Nat>> = vec![probe_st.clone()];
    for step in 1..=QUICK_HALT_PROBE_STEPS {
        if step_region_bounded(region, &mut probe_st, &mut fuel, bit_cap).is_err() {
            break;
        }
        if probe_st[stop_var].is_zero() {
            return None;
        }
        if step <= MAX_HIER_MULTILOC_PREFIX {
            anchors.push(probe_st.clone());
        }
    }

    // 2. Try standard lowering + MultiLocIts safety verification from prefix_steps = 0..=MAX_PREFIX.
    for (prefix_steps, anchor) in anchors.iter().enumerate() {
        let Some(lowered) = lower_l1_to_multiloc_its(region, anchor, stop_var) else {
            continue;
        };
        let report = verify_multiloc_its(&lowered.spec, false, false);
        match report.verdict {
            MultiLocVerdict::Safe(multiloc_cert) => {
                let cert = HierMultiLocCert {
                    stop_var,
                    prefix_steps,
                    multiloc_cert,
                    call_summaries: Vec::new(),
                };
                if verify_hier_multiloc_cert(region, initial, stop_var, &cert).is_ok() {
                    return Some(cert);
                }
            }
            MultiLocVerdict::Counterexample { .. } => {
                // Exact lowering found a real halting trace to Outer with x[stop_var] == 0.
                return None;
            }
            MultiLocVerdict::Terminating(_) | MultiLocVerdict::Unknown => {}
        }
    }

    None
}
