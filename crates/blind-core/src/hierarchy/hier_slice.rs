//! Hierarchical (`L1`, `L2+`) backward sink-slicing (`ProofAxiom::HierSinkProjected`),
//! recursive region disjointness validation, and exact `PhaseAtlas` / `ProofCertificate` projection.
//!
//! Unlike flat `SinkProjected`, hierarchical slicing handles nested `RegionItem::CallNode`s via
//! three exact, sound transformations:
//! - [`HierSlicePlan::DropCall`]: neither `timer`, `counter`, nor any variable written transitively
//!   by `child` lies in `kept_vars` -> the entire `CallNode` is a no-op on `kept_vars`.
//! - [`HierSlicePlan::CollapseCall`]: `child` writes NO variable in `kept_vars` (and if guarded,
//!   does not write `guard`), while `timer` or `counter` lies in `kept_vars` -> the `CallNode`
//!   collapses to a single exact flat op `(timer | guard? -> counter? if kept)`.
//! - [`HierSlicePlan::KeepCall`]: `child` writes at least one variable in `kept_vars` -> recurse
//!   into `child` onto its kept local variables (dropping `counter` if outside `kept_vars`).
//!
//! Strictly zero-float, `wasm32`-clean. Does NOT modify `DateSlice`.

use blind_bigint::Nat;
use blind_ir::mazurkiewicz::build_region_from_items;
use blind_ir::{CompactOp, RegionIr, RegionItem};
use std::sync::Arc;

use crate::hierarchy::hier_prove::{
    prove_never_region_certificate, region_ops_count, verify_proof_region_certificate,
};
use crate::proof_cert::{valid_proof_ops, ProofAxiom, ProofCertificate, ProofError};

/// 1-to-1 structural correspondence between compiled outer region steps and sliced inner steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HierSlicePlan {
    DropOp,
    KeepOp {
        sub_op_idx: usize,
    },
    DropCall,
    CollapseCall {
        sub_op_idx: usize,
    },
    KeepCall {
        sub_call_idx: usize,
        body_plans: Vec<HierSlicePlan>,
    },
}

/// Verified hierarchical backward sink-slice of a `RegionIr`.
#[derive(Clone, Debug)]
pub struct HierSinkSlice {
    pub kept_vars: Vec<usize>,
    pub stop_var: usize,
    pub sliced_ir: Arc<RegionIr>,
    pub plan: Vec<HierSlicePlan>,
}

/// Validated hierarchical slice together with the projected initial state.
#[derive(Clone, Debug)]
pub struct ProjectedHierProgram {
    pub slice: HierSinkSlice,
    pub initial: Vec<Nat>,
}

fn collect_transitive_footprint(region: &RegionIr, map: &[u32], out: &mut [bool]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &v in op
                        .src_slice()
                        .iter()
                        .chain(op.guard_slice())
                        .chain(op.target_slice())
                    {
                        let rv = map[v as usize] as usize;
                        if rv < out.len() {
                            out[rv] = true;
                        }
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tv = map[*timer as usize] as usize;
                if tv < out.len() {
                    out[tv] = true;
                }
                if let Some(g) = *guard {
                    let gv = map[g as usize] as usize;
                    if gv < out.len() {
                        out[gv] = true;
                    }
                }
                if let Some(c) = *counter {
                    let cv = map[c as usize] as usize;
                    if cv < out.len() {
                        out[cv] = true;
                    }
                }
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                collect_transitive_footprint(child, &sub_map, out);
            }
        }
    }
}

fn collect_written_vars(region: &RegionIr, map: &[u32], out: &mut [bool]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &v in op.src_slice().iter().chain(op.target_slice()) {
                        let rv = map[v as usize] as usize;
                        if rv < out.len() {
                            out[rv] = true;
                        }
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                counter,
                child,
                local_to_parent,
                ..
            } => {
                let tv = map[*timer as usize] as usize;
                if tv < out.len() {
                    out[tv] = true;
                }
                if let Some(c) = *counter {
                    let cv = map[c as usize] as usize;
                    if cv < out.len() {
                        out[cv] = true;
                    }
                }
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                collect_written_vars(child, &sub_map, out);
            }
        }
    }
}

/// Recursively validate `RegionIr` well-formedness and header/child disjointness on `L0/L1/L2+`:
/// - `width > 0` and `valid_proof_ops` on every `FlatBlock`.
/// - Distinct `timer`, optional `guard`, optional `counter` all `< width`.
/// - `local_to_parent.len() == child.width`, injective, all entries `< width`.
/// - `timer` and optional `counter` are strictly disjoint from `child`'s entire transitive footprint.
#[must_use]
pub fn validate_region_disjoint(region: &RegionIr) -> bool {
    if region.width == 0 {
        return false;
    }
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, region.width) {
                    return false;
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let t = *timer as usize;
                if t >= region.width {
                    return false;
                }
                if let Some(g) = *guard {
                    if (g as usize) >= region.width || g == *timer {
                        return false;
                    }
                }
                if let Some(c) = *counter {
                    if (c as usize) >= region.width || c == *timer || Some(c) == *guard {
                        return false;
                    }
                }
                if local_to_parent.len() != child.width {
                    return false;
                }
                let mut seen = vec![false; region.width];
                for &pv in local_to_parent {
                    let pvu = pv as usize;
                    if pvu >= region.width || seen[pvu] {
                        return false;
                    }
                    seen[pvu] = true;
                }
                if !validate_region_disjoint(child) {
                    return false;
                }
                let mut foot = vec![false; region.width];
                collect_transitive_footprint(child, local_to_parent, &mut foot);
                if foot[t] || counter.is_some_and(|c| foot[c as usize]) {
                    return false;
                }
            }
        }
    }
    true
}

fn propagate_hier_dep(region: &RegionIr, map: &[u32], dep: &mut [bool], changed: &mut bool) {
    let w = dep.len();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let touches = op
                        .src_slice()
                        .iter()
                        .chain(op.target_slice())
                        .any(|&v| dep[map[v as usize] as usize]);
                    if touches {
                        for &v in op.src_slice().iter().chain(op.guard_slice()) {
                            let rv = map[v as usize] as usize;
                            if !dep[rv] {
                                dep[rv] = true;
                                *changed = true;
                            }
                        }
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tv = map[*timer as usize] as usize;
                let gv_opt = guard.map(|g| map[g as usize] as usize);
                let cv_opt = counter.map(|c| map[c as usize] as usize);
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();

                let mut child_writes = vec![false; w];
                collect_written_vars(child, &sub_map, &mut child_writes);
                let child_touches_dep = (0..w).any(|v| child_writes[v] && dep[v]);
                let hdr_touches_dep = dep[tv] || cv_opt.is_some_and(|c| dep[c]);

                if child_touches_dep || hdr_touches_dep {
                    if !dep[tv] {
                        dep[tv] = true;
                        *changed = true;
                    }
                    if let Some(gv) = gv_opt {
                        if !dep[gv] {
                            dep[gv] = true;
                            *changed = true;
                        }
                    }
                }
                if child_touches_dep {
                    propagate_hier_dep(child, &sub_map, dep, changed);
                }
            }
        }
    }
}

/// Compute the minimal sorted backward dependency cone of `stop_var` in a `RegionIr`.
#[must_use]
pub fn hier_backward_dep_cone(region: &RegionIr, stop_var: usize) -> Vec<usize> {
    if region.width == 0 || stop_var >= region.width || !validate_region_disjoint(region) {
        return Vec::new();
    }
    let mut dep = vec![false; region.width];
    dep[stop_var] = true;
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    loop {
        let mut changed = false;
        propagate_hier_dep(region, &id_map, &mut dep, &mut changed);
        if !changed {
            break;
        }
    }
    (0..region.width).filter(|&v| dep[v]).collect()
}

fn is_kept_backward_closed(region: &RegionIr, kept_mask: &[bool]) -> bool {
    let mut dep = kept_mask.to_vec();
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let mut changed = false;
    propagate_hier_dep(region, &id_map, &mut dep, &mut changed);
    !changed
}

fn push_flat_op(items: &mut Vec<RegionItem>, op: CompactOp) {
    if let Some(RegionItem::FlatBlock(ops)) = items.last_mut() {
        ops.push(op);
    } else {
        items.push(RegionItem::FlatBlock(vec![op]));
    }
}

fn project_region_rec(
    region: &RegionIr,
    map: &[u32],
    kept_mask: &[bool],
    local_remap: &[Option<u32>],
    next_op: &mut usize,
    next_call: &mut usize,
) -> Option<(Vec<RegionItem>, Vec<HierSlicePlan>)> {
    let root_w = kept_mask.len();
    let mut items: Vec<RegionItem> = Vec::new();
    let mut plans: Vec<HierSlicePlan> = Vec::new();

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let touches = op
                        .src_slice()
                        .iter()
                        .chain(op.target_slice())
                        .any(|&v| kept_mask[map[v as usize] as usize]);
                    if !touches {
                        plans.push(HierSlicePlan::DropOp);
                        continue;
                    }
                    let (mut sv, mut gv, mut tv, mut nt) =
                        ([0u32; 2], [0u32; 2], [0u32; 2], 0usize);
                    for (i, &s) in op.src_slice().iter().enumerate() {
                        sv[i] = local_remap[s as usize]?;
                    }
                    for (i, &g) in op.guard_slice().iter().enumerate() {
                        gv[i] = local_remap[g as usize]?;
                    }
                    for &t in op.target_slice() {
                        if let Some(nt_v) = local_remap[t as usize] {
                            tv[nt] = nt_v;
                            nt += 1;
                        }
                    }
                    let sub_op_idx = *next_op;
                    *next_op += 1;
                    push_flat_op(
                        &mut items,
                        CompactOp::from_slices(
                            &sv[..op.nsrc as usize],
                            &gv[..op.nguard as usize],
                            &tv[..nt],
                        ),
                    );
                    plans.push(HierSlicePlan::KeepOp { sub_op_idx });
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tv_root = map[*timer as usize] as usize;
                let cv_root = counter.map(|c| map[c as usize] as usize);
                let sub_map: Vec<u32> =
                    local_to_parent.iter().map(|&pv| map[pv as usize]).collect();

                let mut child_writes = vec![false; root_w];
                collect_written_vars(child, &sub_map, &mut child_writes);
                let child_touches_kept = (0..root_w).any(|v| child_writes[v] && kept_mask[v]);
                let hdr_touches_kept = kept_mask[tv_root] || cv_root.is_some_and(|c| kept_mask[c]);

                if !child_touches_kept && !hdr_touches_kept {
                    plans.push(HierSlicePlan::DropCall);
                } else if !child_touches_kept {
                    let t_new = local_remap[*timer as usize]?;
                    let mut gv = [0u32; 1];
                    let ng = if let Some(g) = *guard {
                        gv[0] = local_remap[g as usize]?;
                        1
                    } else {
                        0
                    };
                    let mut tv = [0u32; 1];
                    let nt = if let Some(c) = *counter {
                        if let Some(cn) = local_remap[c as usize] {
                            tv[0] = cn;
                            1
                        } else {
                            0
                        }
                    } else {
                        0
                    };
                    let sub_op_idx = *next_op;
                    *next_op += 1;
                    push_flat_op(
                        &mut items,
                        CompactOp::from_slices(&[t_new], &gv[..ng], &tv[..nt]),
                    );
                    plans.push(HierSlicePlan::CollapseCall { sub_op_idx });
                } else {
                    let t_new = local_remap[*timer as usize]?;
                    let g_new = match *guard {
                        Some(g) => Some(local_remap[g as usize]?),
                        None => None,
                    };
                    let c_new = counter.and_then(|c| local_remap[c as usize]);

                    let mut child_local_remap: Vec<Option<u32>> = vec![None; child.width];
                    let mut new_l2p: Vec<u32> = Vec::new();
                    for (lv, &pv) in local_to_parent.iter().enumerate() {
                        if let Some(p_new) = local_remap[pv as usize] {
                            let cl_new = new_l2p.len() as u32;
                            child_local_remap[lv] = Some(cl_new);
                            new_l2p.push(p_new);
                        }
                    }
                    let (mut child_items, body_plans) = project_region_rec(
                        child,
                        &sub_map,
                        kept_mask,
                        &child_local_remap,
                        next_op,
                        next_call,
                    )?;
                    if child_items.is_empty() {
                        child_items.push(RegionItem::FlatBlock(Vec::new()));
                    }
                    let sub_child = build_region_from_items(new_l2p.len(), child_items);
                    let sub_call_idx = *next_call;
                    *next_call += 1;
                    items.push(RegionItem::CallNode {
                        timer: t_new,
                        guard: g_new,
                        counter: c_new,
                        child: sub_child,
                        local_to_parent: new_l2p,
                    });
                    plans.push(HierSlicePlan::KeepCall {
                        sub_call_idx,
                        body_plans,
                    });
                }
            }
        }
    }
    Some((items, plans))
}

fn build_hier_slice(
    region: &RegionIr,
    stop_var: usize,
    kept_vars: &[usize],
) -> Option<HierSinkSlice> {
    if !region.has_calls
        || region.width == 0
        || stop_var >= region.width
        || kept_vars.is_empty()
        || kept_vars.len() > region.width
        || kept_vars.iter().any(|&v| v >= region.width)
        || !kept_vars.windows(2).all(|w| w[0] < w[1])
        || !validate_region_disjoint(region)
    {
        return None;
    }
    let sub_sv = kept_vars.binary_search(&stop_var).ok()?;
    let mut kept_mask = vec![false; region.width];
    let mut root_remap: Vec<Option<u32>> = vec![None; region.width];
    for (ni, &ov) in kept_vars.iter().enumerate() {
        kept_mask[ov] = true;
        root_remap[ov] = Some(ni as u32);
    }
    if !is_kept_backward_closed(region, &kept_mask) {
        return None;
    }
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    let (mut next_op, mut next_call) = (0usize, 0usize);
    let (mut items, plan) = project_region_rec(
        region,
        &id_map,
        &kept_mask,
        &root_remap,
        &mut next_op,
        &mut next_call,
    )?;
    if items.is_empty() {
        items.push(RegionItem::FlatBlock(Vec::new()));
    }
    let sliced_ir = build_region_from_items(kept_vars.len(), items);
    // Require strict reduction in width, depth, or call presence to prevent self-recursion.
    let strictly_reduced = kept_vars.len() < region.width
        || sliced_ir.depth < region.depth
        || (!sliced_ir.has_calls && region.has_calls);
    if !strictly_reduced {
        return None;
    }
    Some(HierSinkSlice {
        kept_vars: kept_vars.to_vec(),
        stop_var: sub_sv,
        sliced_ir,
        plan,
    })
}

/// Compute the minimal strict hierarchical backward sink-slice for `(region, stop_var)`.
#[must_use]
pub fn compute_hier_sink_slice(region: &RegionIr, stop_var: usize) -> Option<HierSinkSlice> {
    let kept_vars = hier_backward_dep_cone(region, stop_var);
    if kept_vars.is_empty() {
        return None;
    }
    build_hier_slice(region, stop_var, &kept_vars)
}

/// Independently validate `kept_vars` and project `(region, initial, stop_var)`.
pub fn validate_and_project_hier_slice(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    kept_vars: &[usize],
) -> Result<ProjectedHierProgram, ProofError> {
    if region.width == 0 || initial.len() != region.width || stop_var >= region.width {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    let slice = build_hier_slice(region, stop_var, kept_vars)
        .ok_or(ProofError::InvalidHierSinkSliceCertificate)?;
    let proj_init = slice
        .kept_vars
        .iter()
        .map(|&v| initial[v].clone())
        .collect();
    Ok(ProjectedHierProgram {
        slice,
        initial: proj_init,
    })
}

pub(crate) fn make_inner_region_cert(
    proj: &ProjectedHierProgram,
    inner: &ProofAxiom,
) -> ProofCertificate {
    ProofCertificate {
        pid: None,
        width: proj.slice.sliced_ir.width,
        stop_var: proj.slice.stop_var,
        initial: proj.initial.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&proj.slice.sliced_ir),
        axiom: inner.clone(),
    }
}

/// Attempt to prove non-termination for a hierarchical `RegionIr` by projecting out write-only
/// sinks/calls and certifying the strictly smaller/shallower sliced region.
#[must_use]
pub fn try_prove_hier_sink_sliced(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ProofAxiom> {
    let slice = compute_hier_sink_slice(region, stop_var)?;
    let proj = validate_and_project_hier_slice(region, initial, stop_var, &slice.kept_vars).ok()?;
    let inner_cert = prove_never_region_certificate(
        &proj.slice.sliced_ir,
        &proj.initial,
        proj.slice.stop_var,
        None,
    )?;
    if matches!(
        inner_cert.axiom,
        ProofAxiom::SemigroupGrowthWitness { .. } | ProofAxiom::HierBackwardBasin(_)
    ) {
        return None;
    }
    Some(ProofAxiom::HierSinkProjected {
        kept_vars: slice.kept_vars,
        inner: Box::new(inner_cert.axiom),
    })
}

/// Independent micro-verifier for `ProofAxiom::HierSinkProjected`.
pub fn verify_hier_sink_slice_cert(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    kept_vars: &[usize],
    inner: &ProofAxiom,
) -> Result<(), ProofError> {
    if matches!(
        inner,
        ProofAxiom::SemigroupGrowthWitness { .. } | ProofAxiom::HierBackwardBasin(_)
    ) {
        return Err(ProofError::InvalidHierSinkSliceCertificate);
    }
    let proj = validate_and_project_hier_slice(region, initial, stop_var, kept_vars)?;
    let inner_cert = make_inner_region_cert(&proj, inner);
    verify_proof_region_certificate(&proj.slice.sliced_ir, &proj.initial, &inner_cert)
        .map_err(|_| ProofError::InvalidHierSinkSliceCertificate)
}
