//! Forest-of-the-Past, backward age, ancestor tree, and Axioms 17-18 JSON dispatch.

mod prove;
pub use prove::*;

use std::collections::HashSet;
use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::past_forest_profile as core_past_forest_profile;
use blind_ir::past::{
    compute_past_age_region, inv_prog_concrete, inv_region_concrete,
    past_ancestor_tree as core_past_ancestor_tree, AgeKind, InDegreeKind, PastTreeResult,
};
use blind_ir::{RegionIr, RegionItem};
use serde_json::{json, Value};

use crate::parse::{
    parse_flat_program_val, parse_limits_val, parse_limits_val_with_label, parse_nat_vec,
    parse_region_val,
};

/// Canonical string label for [`InDegreeKind`].
#[must_use]
pub const fn in_degree_kind_str(kind: InDegreeKind) -> &'static str {
    match kind {
        InDegreeKind::GardenOfEden => "GardenOfEden",
        InDegreeKind::Finite => "Finite",
        InDegreeKind::InfiniteRay => "InfiniteRay",
        InDegreeKind::Unknown => "Unknown",
    }
}

/// Canonical string label for [`AgeKind`].
#[must_use]
pub const fn age_kind_str(kind: AgeKind) -> &'static str {
    match kind {
        AgeKind::GardenOfEden => "GardenOfEden",
        AgeKind::ExactFinite => "ExactFinite",
        AgeKind::InfiniteCycle => "InfiniteCycle",
        AgeKind::InfiniteRay => "InfiniteRay",
        AgeKind::Unknown => "Unknown",
    }
}

/// Count flat ops plus nested `CALL` nodes in a [`RegionIr`].
#[must_use]
pub fn count_region_ops(ir: &RegionIr) -> usize {
    ir.items
        .iter()
        .map(|item| match item {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_region_ops(child),
        })
        .sum()
}

/// Single canonical BFS backward ancestor tree computation for flat or hierarchical `CALL` regions.
///
/// Reused by `blind-dispatch`, `blind-ffi`, `blind-cli`, and `blind-py`.
#[must_use]
pub fn compute_region_past_tree(
    ir: &RegionIr,
    root: &[Nat],
    max_depth: usize,
    max_nodes: usize,
    stop_var: Option<usize>,
) -> (&'static str, PastTreeResult) {
    if let Some(ops) = ir.flat_ops() {
        let root_info = inv_prog_concrete(ops, ir.width, root, 16);
        let tree = core_past_ancestor_tree(ops, ir.width, root, max_depth, max_nodes, stop_var);
        return (in_degree_kind_str(root_info.kind), tree);
    }
    let root_req = max_nodes.clamp(16, 256);
    let root_info = inv_region_concrete(ir, root, root_req);
    let root_kind = in_degree_kind_str(root_info.kind);
    if max_nodes == 0 {
        return (
            root_kind,
            PastTreeResult {
                layer_counts: Vec::new(),
                saturated: false,
                hit_infinite_ray: false,
                total_nodes: 0,
            },
        );
    }
    let mut visited: HashSet<Vec<Nat>> = HashSet::new();
    let root_vec = root.to_vec();
    visited.insert(root_vec.clone());
    let mut frontier = vec![root_vec];
    let mut layer_counts = vec![1usize];
    let mut total_nodes = 1usize;
    let mut hit_infinite_ray = false;
    let mut saturated = false;
    let mut cached_root = Some(root_info);

    for _depth in 1..=max_depth {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        let mut any_truncated = false;
        let mut hit_budget = false;

        for node in &frontier {
            let remaining = max_nodes.saturating_sub(total_nodes);
            let req = remaining.saturating_add(4).min(max_nodes.max(16));
            let info = match cached_root.take() {
                Some(ri) => ri,
                None => inv_region_concrete(ir, node, req),
            };
            if info.kind == InDegreeKind::Unknown {
                any_truncated = true;
                continue;
            }
            if info.kind == InDegreeKind::InfiniteRay {
                let ray_runs = match stop_var {
                    None => true,
                    Some(sv) => info.predecessors.iter().any(|p| !p[sv].is_zero()),
                };
                if ray_runs {
                    hit_infinite_ray = true;
                }
            }
            if info.truncated {
                any_truncated = true;
            }
            for pred in info.predecessors {
                if let Some(sv) = stop_var {
                    if pred[sv].is_zero() {
                        continue;
                    }
                }
                if total_nodes >= max_nodes {
                    hit_budget = true;
                    break;
                }
                if visited.insert(pred.clone()) {
                    total_nodes += 1;
                    next_frontier.push(pred);
                }
            }
            if hit_budget {
                break;
            }
        }

        if next_frontier.is_empty() {
            if !hit_infinite_ray && !any_truncated && !hit_budget {
                saturated = true;
            }
            break;
        }
        layer_counts.push(next_frontier.len());
        frontier = next_frontier;
        if hit_budget || total_nodes >= max_nodes {
            break;
        }
    }

    (
        root_kind,
        PastTreeResult {
            layer_counts,
            saturated,
            hit_infinite_ray,
            total_nodes,
        },
    )
}

pub(super) fn find_program_field(req: &Value) -> Result<&Value, String> {
    req.get("program")
        .or_else(|| req.get("pid"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'program' (or 'pid'/'ops')".to_string())
}

/// Profile controlling output metadata and step clamp for `past_age_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PastAgeProfile {
    /// When `false` (WASM/FFI), returns the 6 compact fields; when `true` (MCP/Studio),
    /// includes `pid`, `limits`, `width`, `depth`, `has_calls`, `state`, `max_steps`.
    pub include_metadata: bool,
    /// Optional upper clamp on `max_steps` (MCP/Studio clamps to `1..=4096`).
    pub max_steps_cap: Option<usize>,
    /// Whether `limits` accepts a custom `Limits` object (WASM/FFI) or string-only (MCP/Studio).
    pub allow_object_limits: bool,
}

impl PastAgeProfile {
    /// WASM / FFI compact 6-field profile.
    #[must_use]
    pub const fn compact() -> Self {
        Self {
            include_metadata: false,
            max_steps_cap: None,
            allow_object_limits: true,
        }
    }

    /// MCP / Studio detailed profile with 7 metadata fields and `max_steps` clamped `1..=4096`.
    #[must_use]
    pub const fn detailed() -> Self {
        Self {
            include_metadata: true,
            max_steps_cap: Some(4096),
            allow_object_limits: false,
        }
    }
}

/// Exact backward age computation (`sup { k >= 0 : exists x, P^k(x) = state }`).
pub fn past_age_report(req: &Value, profile: PastAgeProfile) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let st_v = req
        .get("state")
        .or_else(|| req.get("y"))
        .or_else(|| req.get("root"))
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let (lim, lim_label) =
        parse_limits_val_with_label(req.get("limits"), Limits::l0(), profile.allow_object_limits)?;
    let (mut ir, raw_width, pid_opt) = parse_region_val(prog_v, width_opt, &lim)?;
    let mut state = parse_nat_vec(st_v, "state")?;
    let eff_width = if pid_opt.is_none() && width_opt.is_none() && profile.include_metadata {
        raw_width.max(state.len())
    } else {
        raw_width
    };
    if state.len() > eff_width {
        return Err(format!(
            "state length {} exceeds program width {eff_width}",
            state.len()
        ));
    }
    state.resize(eff_width, Nat::ZERO);
    if ir.width != eff_width {
        Arc::make_mut(&mut ir).width = eff_width;
    }
    let raw_steps = req.get("max_steps").and_then(Value::as_u64).unwrap_or(64);
    let max_steps = match profile.max_steps_cap {
        Some(cap) => raw_steps.clamp(1, cap as u64) as usize,
        None => raw_steps as usize,
    };

    let res = compute_past_age_region(&ir, &state, max_steps);
    let kind = age_kind_str(res.kind);
    let age_val = res.age.as_ref().map(Nat::to_decimal_string);
    let primordial_val = res
        .primordial
        .as_ref()
        .map(|v| v.iter().map(Nat::to_decimal_string).collect::<Vec<_>>());
    let accel = res.accelerated_steps.to_decimal_string();

    if profile.include_metadata {
        Ok(json!({
            "pid": pid_opt.map(|p| p.to_decimal_string()),
            "limits": lim_label,
            "width": eff_width,
            "depth": ir.depth,
            "has_calls": ir.has_calls,
            "state": state.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "max_steps": max_steps,
            "kind": kind,
            "age": age_val,
            "primordial": primordial_val,
            "cycle_period": res.cycle_period,
            "accelerated_steps": accel,
            "spine_steps": res.spine_steps,
        }))
    } else {
        Ok(json!({
            "kind": kind,
            "age": age_val,
            "primordial": primordial_val,
            "cycle_period": res.cycle_period,
            "accelerated_steps": accel,
            "spine_steps": res.spine_steps,
        }))
    }
}

/// Exact 1-step concrete backward pre-image `P^{-1}(state)` (FFI schema).
pub fn past_predecessors_report(req: &Value) -> Result<Value, String> {
    let prog = find_program_field(req)?;
    let sv = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let max_preds = req.get("max_preds").and_then(Value::as_u64).unwrap_or(64) as usize;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (mut ir, eff_width, pid_opt) = parse_region_val(prog, width_opt, &lim)?;
    let mut state = parse_nat_vec(sv, "state")?;
    if state.len() > eff_width {
        return Err(format!(
            "state length {} exceeds program width {eff_width}",
            state.len()
        ));
    }
    state.resize(eff_width, Nat::ZERO);
    let ops_count = count_region_ops(&ir);
    let info = if let Some(ops) = ir.flat_ops() {
        inv_prog_concrete(ops, eff_width, &state, max_preds)
    } else {
        if ir.width != eff_width {
            Arc::make_mut(&mut ir).width = eff_width;
        }
        inv_region_concrete(&ir, &state, max_preds)
    };
    let preds: Vec<Vec<String>> = info
        .predecessors
        .iter()
        .map(|p| p.iter().map(Nat::to_decimal_string).collect())
        .collect();
    Ok(json!({
        "pid": pid_opt.map(|p| p.to_decimal_string()),
        "width": eff_width,
        "ops_count": ops_count,
        "state": state.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
        "in_degree_kind": in_degree_kind_str(info.kind),
        "exact_count": info.exact_count,
        "truncated": info.truncated,
        "has_sink_op": info.has_sink_op,
        "predecessors": preds,
    }))
}

/// Profile controlling depth/node caps for `past_ancestor_tree_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PastTreeProfile {
    pub max_depth_cap: Option<usize>,
    pub max_nodes_cap: Option<usize>,
}

impl PastTreeProfile {
    /// FFI profile (unbounded).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            max_depth_cap: None,
            max_nodes_cap: None,
        }
    }

    /// MCP / Studio profile (`max_depth <= 16`, `max_nodes <= 4096`).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            max_depth_cap: Some(16),
            max_nodes_cap: Some(4096),
        }
    }
}

/// Bounded BFS backward ancestor tree `P^{-k}(root)` report (FFI / MCP / Studio).
pub fn past_ancestor_tree_report(req: &Value, profile: PastTreeProfile) -> Result<Value, String> {
    let prog = find_program_field(req)?;
    let rv = req
        .get("root")
        .or_else(|| req.get("state"))
        .ok_or_else(|| "missing required array field 'root' (or 'state')".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let lim = parse_limits_val(req.get("limits"), Limits::default())?;
    let (mut ir, raw_width, pid_opt) = parse_region_val(prog, width_opt, &lim)?;
    let mut root = parse_nat_vec(rv, "root")?;
    let eff_width = if pid_opt.is_none() && width_opt.is_none() {
        raw_width.max(root.len())
    } else {
        raw_width
    };
    if root.len() > eff_width {
        return Err(format!(
            "root length {} exceeds program width {eff_width}",
            root.len()
        ));
    }
    root.resize(eff_width, Nat::ZERO);

    let raw_depth = req.get("max_depth").and_then(Value::as_u64).unwrap_or(4);
    let max_depth = match profile.max_depth_cap {
        Some(cap) => raw_depth.min(cap as u64) as usize,
        None => raw_depth as usize,
    };
    let raw_nodes = req.get("max_nodes").and_then(Value::as_u64).unwrap_or(256);
    let max_nodes = match profile.max_nodes_cap {
        Some(cap) => raw_nodes.min(cap as u64) as usize,
        None => raw_nodes as usize,
    };
    let stop_var = match req.get("stop_variable") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "stop_variable must be a nonnegative integer or null".to_string())?
                as usize,
        ),
    };
    if let Some(sv) = stop_var {
        if eff_width == 0 || sv >= eff_width {
            return Err(format!(
                "stop_variable {sv} out of range for width {eff_width}"
            ));
        }
    }
    if ir.width != eff_width {
        Arc::make_mut(&mut ir).width = eff_width;
    }
    let (kind_str, tree) = compute_region_past_tree(&ir, &root, max_depth, max_nodes, stop_var);
    Ok(json!({
        "pid": pid_opt.map(|p| p.to_decimal_string()),
        "width": eff_width,
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "root": root.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
        "max_depth": max_depth,
        "max_nodes": max_nodes,
        "stop_variable": stop_var,
        "in_degree_kind": kind_str,
        "layer_counts": tree.layer_counts,
        "saturated": tree.saturated,
        "hit_infinite_ray": tree.hit_infinite_ray,
        "total_nodes": tree.total_nodes,
    }))
}

/// Forest-of-the-Past profile report (FFI flat 10-field schema).
pub fn past_forest_profile_report(req: &Value) -> Result<Value, String> {
    let prog = find_program_field(req)?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let stop_var = req
        .get("stop_variable")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ops, eff_width, pid_str) = parse_flat_program_val(prog, width_opt, &lim)?;
    if eff_width > 0 && stop_var >= eff_width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {eff_width}"
        ));
    }
    let prof = core_past_forest_profile(&ops, eff_width, stop_var);
    Ok(json!({
        "pid": pid_str,
        "width": eff_width,
        "ops_count": ops.len(),
        "stop_variable": stop_var,
        "is_conservative": prof.is_conservative,
        "box_goe_permille": prof.box_goe_permille,
        "exact_goe_density": prof.exact_goe_density,
        "basin_saturated": prof.basin_saturated,
        "basin_layers": prof.basin_layers,
        "basin_cones": prof.basin_cones,
    }))
}
