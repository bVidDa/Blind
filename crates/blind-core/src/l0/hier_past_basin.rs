//! Hierarchical `BackwardBasinSaturation` (Hierarchical Axiom 18) for depth-1 `CALL` regions.
//!
//! Proves non-termination `forall t >= 0, (step_region^t(initial))[stop_var] > 0` for
//! `RegionIr` programs with `CALL`s via two exact, independently micro-verifiable paths:
//! 1. [`HierBackwardBasinKind::StutteringFlatBasin`]: exact stuttering flattening via
//!    [`flatten_l1_to_l0`] + flat Axiom 18 [`try_prove_never_backward_basin`].
//! 2. [`HierBackwardBasinKind::DirectCallPreservingBasin`]: direct depth-1 basin `B` over
//!    `N^W` oblivious to every `CallNode` `timer`/`counter` and jointly backward-closed
//!    under every `FlatBlock` and every `CallNode` body (`body^{-1}(B) ⊆ B`).
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::Nat;
use blind_ir::past::{cone_subsumes, pullback_prog, state_in_basin, PastCone, MAX_PAST_VARS};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use serde::Serialize;

use crate::hierarchy::compositional_prove::extract_flat_call_ops;
use crate::hierarchy::l1_flatten::flatten_l1_to_l0;
use crate::l0::past_basin::{
    past_cone_to_spec, spec_to_past_cone, try_prove_never_backward_basin,
    verify_backward_basin_cert, BackwardBasinCert, BACKWARD_BASIN_MAX_CONES,
    BACKWARD_BASIN_MAX_DEPTH,
};
use crate::proof_cert::valid_proof_ops;

/// Strategy backing a verified [`HierBackwardBasinCert`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum HierBackwardBasinKind {
    /// Path 1: single-`CALL` `L1` flattened via `flatten_l1_to_l0` (`JZDEC` 1-token automaton)
    /// and certified via flat `BackwardBasinSaturation` on the flattened `L0` program.
    StutteringFlatBasin {
        flat_width: usize,
        orig_to_flat: Vec<usize>,
        phase_one_var: usize,
        phase_active_var: usize,
        flat_cert: BackwardBasinCert,
    },
    /// Path 2: direct depth-1 backward basin `B ⊆ N^width` oblivious to all `CallNode`
    /// `timer`/`counter` variables and backward-closed under every `FlatBlock` and `CallNode` body.
    DirectCallPreservingBasin { basin_cert: BackwardBasinCert },
}

/// Independently micro-verifiable Hierarchical Axiom 18 non-termination certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HierBackwardBasinCert {
    pub width: usize,
    pub stop_var: usize,
    pub kind: HierBackwardBasinKind,
}

/// Returns `true` iff `cone` constrains variable `var` via `zero_mask`, `pos_mask`, or any inequality.
#[must_use]
pub(crate) fn cone_mentions_var(cone: &PastCone, var: usize) -> bool {
    if var >= cone.k {
        return false;
    }
    if ((cone.zero_mask >> var) & 1) != 0 || ((cone.pos_mask >> var) & 1) != 0 {
        return true;
    }
    cone.ineqs.iter().any(|&(e, _)| e.c[var] != 0)
}

/// Extract all `FlatBlock` and `CallNode` body op sequences in parent coordinates,
/// together with every `CallNode`'s header `(timer, counter)` coordinates.
pub(crate) fn extract_depth1_item_ops(
    region: &RegionIr,
) -> Option<(Vec<Vec<CompactOp>>, Vec<usize>)> {
    if !region.has_calls || region.depth != 1 || region.width == 0 || region.width > MAX_PAST_VARS {
        return None;
    }
    let mut blocks: Vec<Vec<CompactOp>> = Vec::with_capacity(region.items.len());
    let mut header_vars: Vec<usize> = Vec::new();
    let mut saw_call = false;

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, region.width) {
                    return None;
                }
                if !ops.is_empty() {
                    blocks.push(ops.clone());
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                saw_call = true;
                let t = *timer as usize;
                if t >= region.width
                    || guard.is_some_and(|g| (g as usize) >= region.width)
                    || counter.is_some_and(|c| (c as usize) >= region.width)
                {
                    return None;
                }
                if !header_vars.contains(&t) {
                    header_vars.push(t);
                }
                if let Some(c) = counter.map(|v| v as usize) {
                    if !header_vars.contains(&c) {
                        header_vars.push(c);
                    }
                }
                let body_ops = extract_flat_call_ops(
                    region.width,
                    *timer,
                    *guard,
                    *counter,
                    child,
                    local_to_parent,
                )?;
                if !valid_proof_ops(&body_ops, region.width) {
                    return None;
                }
                if !body_ops.is_empty() {
                    blocks.push(body_ops);
                }
            }
        }
    }

    saw_call.then_some((blocks, header_vars))
}

/// Attempt Path 1 (`StutteringFlatBasin`): flatten single-`CALL` `L1` via `flatten_l1_to_l0`
/// and certify via flat `BackwardBasinSaturation`.
#[must_use]
pub fn try_prove_never_hier_stuttering_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || stop_var >= region.width
        || initial.len() != region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let flat = flatten_l1_to_l0(region)?;
    let flat_init = flat.map_initial(initial)?;
    let flat_sv = *flat.orig_to_flat.get(stop_var)?;
    let flat_cert =
        try_prove_never_backward_basin(&flat.flat_ops, flat.flat_width, &flat_init, flat_sv)?;
    let cert = HierBackwardBasinCert {
        width: region.width,
        stop_var,
        kind: HierBackwardBasinKind::StutteringFlatBasin {
            flat_width: flat.flat_width,
            orig_to_flat: flat.orig_to_flat,
            phase_one_var: flat.phase_one_var,
            phase_active_var: flat.phase_active_var,
            flat_cert,
        },
    };
    verify_hier_backward_basin_cert(region, initial, &cert).then_some(cert)
}

/// Attempt Path 2 (`DirectCallPreservingBasin`): saturate a joint backward basin `B ⊆ N^width`
/// oblivious to all `CallNode` `timer`/`counter` variables and backward-closed under every
/// `FlatBlock` and every `CallNode` body.
#[must_use]
pub fn try_prove_never_hier_direct_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_PAST_VARS
        || stop_var >= region.width
        || initial.len() != region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let (blocks, header_vars) = extract_depth1_item_ops(region)?;
    if header_vars.contains(&stop_var) {
        return None;
    }

    let root = PastCone::with_zero_var(region.width, stop_var);
    let mut cones: Vec<PastCone> = vec![root.clone()];
    let mut frontier: Vec<PastCone> = vec![root];
    let mut layers: usize = 0;

    while layers < BACKWARD_BASIN_MAX_DEPTH && !frontier.is_empty() {
        let mut next_frontier: Vec<PastCone> = Vec::new();
        let pullback_budget = BACKWARD_BASIN_MAX_CONES.saturating_mul(8);
        for ops in &blocks {
            let pulled = pullback_prog(ops, &frontier, pullback_budget)?;
            for cone in pulled {
                if header_vars.iter().any(|&hv| cone_mentions_var(&cone, hv)) {
                    return None;
                }
                if cones.iter().any(|c| cone_subsumes(c, &cone))
                    || next_frontier.iter().any(|c| cone_subsumes(c, &cone))
                {
                    continue;
                }
                let mut relaxed = cone;
                relaxed.pos_mask &= !(1u16 << stop_var);
                if cones.iter().any(|c| cone_subsumes(c, &relaxed))
                    || next_frontier.iter().any(|c| cone_subsumes(c, &relaxed))
                {
                    continue;
                }
                if cones.len() + next_frontier.len() >= BACKWARD_BASIN_MAX_CONES {
                    return None;
                }
                next_frontier.push(relaxed);
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        // Remove any existing cones subsumed by newly added broader cones.
        cones.retain(|old| !next_frontier.iter().any(|n| cone_subsumes(n, old)));
        cones.extend(next_frontier.iter().cloned());
        frontier = next_frontier;
        layers += 1;
    }

    if !frontier.is_empty() && layers >= BACKWARD_BASIN_MAX_DEPTH {
        // Check one more time whether all pullbacks are now subsumed.
        let verify_budget = cones.len().saturating_mul(16).max(256);
        for ops in &blocks {
            let pulled = pullback_prog(ops, &cones, verify_budget)?;
            if !pulled
                .iter()
                .all(|p| cones.iter().any(|c| cone_subsumes(c, p)))
            {
                return None;
            }
        }
    }

    if state_in_basin(&cones, initial) {
        return None;
    }

    let basin_cert = BackwardBasinCert {
        stop_var,
        width: region.width,
        layers,
        cones: cones.iter().map(past_cone_to_spec).collect(),
    };
    let cert = HierBackwardBasinCert {
        width: region.width,
        stop_var,
        kind: HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert },
    };
    verify_hier_backward_basin_cert(region, initial, &cert).then_some(cert)
}

/// Attempt to prove non-termination for a depth-1 `CALL` [`RegionIr`] via Hierarchical Axiom 18.
///
/// Tries Path 1 (`StutteringFlatBasin`) and Path 2 (`DirectCallPreservingBasin`), returning
/// only certificates accepted by the independent micro-verifier [`verify_hier_backward_basin_cert`].
#[must_use]
pub fn try_prove_never_hier_backward_basin(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierBackwardBasinCert> {
    if let Some(cert) = try_prove_never_hier_stuttering_basin(region, initial, stop_var) {
        return Some(cert);
    }
    try_prove_never_hier_direct_basin(region, initial, stop_var)
}

/// Independent micro-verifier for [`HierBackwardBasinCert`] (Hierarchical Axiom 18).
#[must_use]
pub fn verify_hier_backward_basin_cert(
    region: &RegionIr,
    initial: &[Nat],
    cert: &HierBackwardBasinCert,
) -> bool {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || cert.width != region.width
        || cert.stop_var >= region.width
        || initial.len() != region.width
        || initial[cert.stop_var].is_zero()
    {
        return false;
    }

    match &cert.kind {
        HierBackwardBasinKind::StutteringFlatBasin {
            flat_width,
            orig_to_flat,
            phase_one_var,
            phase_active_var,
            flat_cert,
        } => {
            let Some(flat) = flatten_l1_to_l0(region) else {
                return false;
            };
            if flat.flat_width != *flat_width
                || flat.orig_to_flat != *orig_to_flat
                || flat.phase_one_var != *phase_one_var
                || flat.phase_active_var != *phase_active_var
            {
                return false;
            }
            let Some(flat_init) = flat.map_initial(initial) else {
                return false;
            };
            let Some(&flat_sv) = flat.orig_to_flat.get(cert.stop_var) else {
                return false;
            };
            flat_cert.stop_var == flat_sv
                && flat_cert.width == flat.flat_width
                && verify_backward_basin_cert(
                    &flat.flat_ops,
                    flat.flat_width,
                    &flat_init,
                    flat_cert,
                )
        }
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            if region.width > MAX_PAST_VARS
                || basin_cert.width != region.width
                || basin_cert.stop_var != cert.stop_var
                || basin_cert.cones.is_empty()
            {
                return false;
            }
            let Some((blocks, header_vars)) = extract_depth1_item_ops(region) else {
                return false;
            };
            let mut cones = Vec::with_capacity(basin_cert.cones.len());
            for spec in &basin_cert.cones {
                let Some(cone) = spec_to_past_cone(spec, region.width) else {
                    return false;
                };
                if header_vars.iter().any(|&hv| cone_mentions_var(&cone, hv)) {
                    return false;
                }
                cones.push(cone);
            }

            // (b) Root coverage: { x[stop_var] == 0 } ⊆ B.
            let root = PastCone::with_zero_var(region.width, cert.stop_var);
            if !cones.iter().any(|c| cone_subsumes(c, &root)) {
                return false;
            }
            // (c) Initial state outside basin: initial ∉ B.
            if state_in_basin(&cones, initial) {
                return false;
            }
            // (d) Joint backward closure under EVERY FlatBlock and EVERY CallNode body.
            let verify_budget = cones.len().saturating_mul(16).max(256);
            for ops in &blocks {
                let Some(pulled) = pullback_prog(ops, &cones, verify_budget) else {
                    return false;
                };
                if !pulled
                    .iter()
                    .all(|p| cones.iter().any(|c| cone_subsumes(c, p)))
                {
                    return false;
                }
            }
            true
        }
    }
}

// ============================================================================
// Zero-Axiom Lean 4.37.0 Emitter for `DirectCallPreservingBasin`
// ============================================================================

use core::fmt::Write;

use crate::lean4_export::common::{
    emit_basin_leaf, emit_disj_cases, emit_past_cone_branch, identity_past_vals, wrap_disj,
};
use crate::proof_cert::hier_past_lean4::CompiledItem;

fn emit_block_closed_lemmas(
    s: &mut String,
    tag: &str,
    fn_name: &str,
    ops: &[(usize, CompactOp)],
    width: usize,
    basin_cones: &[PastCone],
    cone_lens: &[usize],
) {
    let n_cones = basin_cones.len();
    let (full, id_vals) = (PastCone::full_nonneg(width), identity_past_vals(width));
    for q in 0..n_cones {
        let _ = writeln!(s, "theorem {tag}_back_{q} (st : State) (hpost : basinCone{q} ({fn_name} st)) : inBasin st := by");
        if ops.is_empty() {
            let _ = writeln!(
                s,
                "  unfold {fn_name} at hpost\n  unfold inBasin\n  exact {}\n",
                wrap_disj("hpost", q, n_cones)
            );
        } else {
            let _ = writeln!(s, "  revert hpost\n  unfold {fn_name}");
            for (i, &(op_id, _)) in ops.iter().enumerate() {
                let src = if i == 0 { "st".into() } else { format!("s{i}") };
                let _ = writeln!(s, "  generalize h{i} : stepOp{op_id} {src} = s{}", i + 1);
            }
            let _ = writeln!(s, "  intro hpost");
            emit_past_cone_branch(
                s,
                ops,
                width,
                0,
                0,
                &full,
                id_vals,
                2,
                &|out, pc, vals, ind_n| {
                    emit_basin_leaf(out, q, pc, vals, basin_cones, cone_lens, ind_n);
                },
            );
            let _ = writeln!(s);
        }
    }
    let _ = writeln!(s, "theorem {tag}_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin ({fn_name} st) := by\n  intro hpost\n  apply h\n  simp only [inBasin] at hpost");
    emit_disj_cases(s, "hpost", n_cones, |q, hv| {
        format!("exact {tag}_back_{q} st {hv}")
    });
}

#[path = "hier_past_basin_emit.rs"]
mod emit;
pub(crate) use emit::emit_direct_hier_basin_lean4;
