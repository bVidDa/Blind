//! Global zero-float `PhaseAtlas` construction and state classification JSON dispatch.

use blind_bigint::{BitBudget, Nat};
use blind_codec::Limits;
use blind_core::hierarchy::build_l1_phase_atlas;
use blind_core::l0::{
    build_phase_atlas as core_build_phase_atlas, emit_lean4_phase_atlas_region,
    emit_smt2_phase_atlas_region, PhaseAtlas, PhaseCertKind, PhaseKind,
};
use blind_ir::past::PastCone;
use serde_json::{json, Value};

use crate::parse::{
    parse_limits_val, parse_limits_val_with_label, parse_nat_vec, parse_region_val_checked,
};

const MAX_EXPORT_REGIONS: usize = 16;

/// Output schema profile for `phase_atlas_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseAtlasProfile {
    /// WASM / FFI compact raw-coefficient schema (returns `null` when unsupported).
    CompactRaw,
    /// MCP / Studio detailed schema with `supported`, `approx_bytes`, human-readable
    /// `cone.ineqs: Vec<String>`, optional inline `classification`, and `lean4_regions`/`smt2_regions`.
    DetailedText,
}

fn phase_label(phase: PhaseKind) -> &'static str {
    match phase {
        PhaseKind::Halts { .. } => "Halts",
        PhaseKind::Periodic { .. } => "Periodic",
        PhaseKind::Diverges { .. } => "Diverges",
        PhaseKind::NeverHalt => "NeverHalt",
        PhaseKind::Open => "Open",
    }
}

fn phase_param_json(phase: PhaseKind) -> Value {
    match phase {
        PhaseKind::Halts { exact_bound } => json!(exact_bound),
        PhaseKind::Periodic { period } => json!(period),
        PhaseKind::Diverges { growth_degree } => json!(growth_degree),
        PhaseKind::NeverHalt | PhaseKind::Open => Value::Null,
    }
}

fn phase_kind_parts(p: PhaseKind) -> (&'static str, Value) {
    match p {
        PhaseKind::Halts { exact_bound } => ("Halts", json!({ "exact_bound": exact_bound })),
        PhaseKind::Periodic { period } => ("Periodic", json!({ "period": period })),
        PhaseKind::Diverges { growth_degree } => {
            ("Diverges", json!({ "growth_degree": growth_degree }))
        }
        PhaseKind::NeverHalt => ("NeverHalt", json!({})),
        PhaseKind::Open => ("Open", json!({})),
    }
}

fn cert_kind_label(kind: PhaseCertKind) -> &'static str {
    match kind {
        PhaseCertKind::LinearMatrix => "LinearMatrix",
        PhaseCertKind::CyclicCone => "CyclicCone",
        PhaseCertKind::TransientSubCone => "TransientSubCone",
        PhaseCertKind::EuclideanReflect => "EuclideanReflect",
        PhaseCertKind::BackwardBasin => "BackwardBasin",
        PhaseCertKind::Open => "Open",
        PhaseCertKind::ArithModSubCone => "ArithModSubCone",
    }
}

fn rat_json(pair: &(Nat, Nat)) -> Value {
    json!({
        "num": pair.0.to_decimal_string(),
        "den": pair.1.to_decimal_string(),
    })
}

fn format_cone_summary(cone: &PastCone) -> Value {
    let mut zero_vars = Vec::new();
    let mut pos_vars = Vec::new();
    for i in 0..cone.k {
        let bit = 1u16 << i;
        if (cone.zero_mask & bit) != 0 {
            zero_vars.push(i);
        }
        if (cone.pos_mask & bit) != 0 {
            pos_vars.push(i);
        }
    }
    let ineqs: Vec<String> = cone
        .ineqs
        .iter()
        .map(|(expr, strict)| {
            let mut terms = Vec::new();
            for (i, &c) in expr.c.iter().enumerate().take(cone.k) {
                if c == 0 {
                    continue;
                }
                if terms.is_empty() {
                    if c == 1 {
                        terms.push(format!("x{i}"));
                    } else if c == -1 {
                        terms.push(format!("-x{i}"));
                    } else {
                        terms.push(format!("{c}*x{i}"));
                    }
                } else if c == 1 {
                    terms.push(format!("+ x{i}"));
                } else if c == -1 {
                    terms.push(format!("- x{i}"));
                } else if c > 0 {
                    terms.push(format!("+ {c}*x{i}"));
                } else {
                    terms.push(format!("- {}*x{i}", c.unsigned_abs()));
                }
            }
            let lhs = if terms.is_empty() {
                "0".to_string()
            } else {
                terms.join(" ")
            };
            let op = if *strict { ">" } else { ">=" };
            format!("{lhs} {op} 0")
        })
        .collect();
    json!({
        "zero_vars": zero_vars,
        "pos_vars": pos_vars,
        "ineq_count": cone.ineqs.len(),
        "ineqs": ineqs,
    })
}

/// Serialize a [`PhaseAtlas`] in the compact WASM / FFI JSON format.
#[must_use]
pub fn phase_atlas_to_compact_json(
    atlas: &PhaseAtlas,
    lean4: Option<Vec<String>>,
    smt2: Option<Vec<String>>,
) -> Value {
    let regions: Vec<Value> = atlas
        .regions
        .iter()
        .map(|r| {
            let ineqs: Vec<Value> = r
                .cone
                .ineqs
                .iter()
                .map(|(expr, strict)| {
                    json!({
                        "coeffs": &expr.c[..r.cone.k],
                        "strict": *strict,
                    })
                })
                .collect();
            let mut entry = json!({
                "phase": phase_label(r.phase),
                "phase_param": phase_param_json(r.phase),
                "cert_kind": cert_kind_label(r.cert_kind),
                "zero_mask": r.cone.zero_mask,
                "pos_mask": r.cone.pos_mask,
                "ineqs": ineqs,
                "density": {
                    "num": r.density_num.to_decimal_string(),
                    "den": r.density_den.to_decimal_string(),
                },
            });
            if let Some(ref af) = r.arith_filter {
                if let Value::Object(ref mut map) = entry {
                    map.insert(
                        "arith_filter".to_string(),
                        serde_json::to_value(af).unwrap_or(Value::Null),
                    );
                }
            }
            entry
        })
        .collect();
    json!({
        "width": atlas.width,
        "stop_variable": atlas.stop_var,
        "region_count": atlas.regions.len(),
        "regions": regions,
        "halt_density": rat_json(&atlas.halt_density),
        "cycle_density": rat_json(&atlas.cycle_density),
        "div_density": rat_json(&atlas.div_density),
        "never_density": rat_json(&atlas.never_density),
        "open_density": rat_json(&atlas.open_density),
        "is_pointwise_closed": atlas.is_pointwise_closed(),
        "all_regions_resolved": atlas.all_regions_resolved(),
        "has_backward_basin": atlas.backward_basin.is_some(),
        "lean4": lean4,
        "smt2": smt2,
    })
}

/// Build global zero-float `PhaseAtlas` over `N^width` according to `profile`.
pub fn phase_atlas_report(req: &Value, profile: PhaseAtlasProfile) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let stop_var = req
        .get("stop_variable")
        .or_else(|| req.get("stop_var"))
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let allow_obj_limits = matches!(profile, PhaseAtlasProfile::CompactRaw);
    let (lim, lim_label) =
        parse_limits_val_with_label(req.get("limits"), Limits::l0(), allow_obj_limits)?;
    let want_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let want_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);

    let (ir, width, pid_opt) = parse_region_val_checked(prog_v, width_opt, &lim, false)?;
    let pid_str = pid_opt.map(|p| p.to_decimal_string());
    if width == 0 || stop_var >= width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {width}"
        ));
    }

    let ops_opt = ir.flat_ops();
    let atlas_opt = if let Some(ops) = ops_opt {
        core_build_phase_atlas(ops, width, stop_var)
    } else if ir.depth == 1 {
        build_l1_phase_atlas(&ir, stop_var, &BitBudget::default())
    } else {
        return Ok(match profile {
            PhaseAtlasProfile::CompactRaw => Value::Null,
            PhaseAtlasProfile::DetailedText => json!({
                "supported": false,
                "pid": pid_str,
                "limits": lim_label,
                "width": width,
                "stop_variable": stop_var,
                "reason": "PhaseAtlas requires a depth-0 (L0) or depth-1 (L1) program",
                "regions": [],
                "classification": Value::Null,
                "lean4": Value::Null,
                "smt2": Value::Null,
            }),
        });
    };

    let Some(atlas) = atlas_opt else {
        return Ok(match profile {
            PhaseAtlasProfile::CompactRaw => Value::Null,
            PhaseAtlasProfile::DetailedText => json!({
                "supported": false,
                "pid": pid_str,
                "limits": lim_label,
                "width": width,
                "stop_variable": stop_var,
                "reason": "PhaseAtlas unsupported for this program (width > 12 or cone limit exceeded)",
                "regions": [],
                "classification": Value::Null,
                "lean4": Value::Null,
                "smt2": Value::Null,
            }),
        });
    };

    match profile {
        PhaseAtlasProfile::CompactRaw => {
            let lean4_list = want_lean4.then(|| {
                ops_opt
                    .map(|ops| {
                        atlas
                            .regions
                            .iter()
                            .filter(|r| r.phase.is_never_halt())
                            .filter_map(|r| emit_lean4_phase_atlas_region(ops, width, stop_var, r))
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
            });
            let smt2_list = want_smt2.then(|| {
                ops_opt
                    .map(|ops| {
                        atlas
                            .regions
                            .iter()
                            .filter(|r| r.phase.is_never_halt())
                            .filter_map(|r| emit_smt2_phase_atlas_region(ops, width, stop_var, r))
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default()
            });
            Ok(phase_atlas_to_compact_json(&atlas, lean4_list, smt2_list))
        }
        PhaseAtlasProfile::DetailedText => {
            let classification = if let Some(sv) = req.get("state").filter(|v| !v.is_null()) {
                let mut st = parse_nat_vec(sv, "state")?;
                if st.len() > width {
                    return Err(format!("state length {} exceeds width {width}", st.len()));
                }
                st.resize(width, Nat::ZERO);
                let (phase, region_idx, kind) = classify_point(&atlas, &ir, &st);
                let (pname, pdet) = phase_kind_parts(phase);
                Some(json!({
                    "state": st.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
                    "phase": pname,
                    "phase_detail": pdet,
                    "cert_kind": kind,
                    "region_index": region_idx,
                    "proven_never": phase.is_never_halt(),
                }))
            } else {
                None
            };

            let target_idx = req
                .get("region_index")
                .and_then(Value::as_u64)
                .map(|u| u as usize)
                .or_else(|| {
                    classification
                        .as_ref()
                        .and_then(|c| c.get("region_index"))
                        .and_then(Value::as_u64)
                        .map(|u| u as usize)
                });

            let mut lean4_regions = Vec::new();
            let mut smt2_regions = Vec::new();
            if want_lean4 || want_smt2 {
                let indices: Vec<usize> = if let Some(idx) = target_idx {
                    if idx >= atlas.regions.len() {
                        return Err(format!(
                            "region_index {idx} out of range (atlas has {} regions)",
                            atlas.regions.len()
                        ));
                    }
                    vec![idx]
                } else {
                    atlas
                        .regions
                        .iter()
                        .enumerate()
                        .filter(|(_, r)| r.phase.is_never_halt())
                        .map(|(i, _)| i)
                        .take(MAX_EXPORT_REGIONS)
                        .collect()
                };
                for idx in indices {
                    let reg = &atlas.regions[idx];
                    if let Some(ops) = ops_opt {
                        if want_lean4 {
                            if let Some(code) =
                                emit_lean4_phase_atlas_region(ops, width, stop_var, reg)
                            {
                                lean4_regions.push(json!({ "region_index": idx, "code": code }));
                            }
                        }
                        if want_smt2 {
                            if let Some(code) =
                                emit_smt2_phase_atlas_region(ops, width, stop_var, reg)
                            {
                                smt2_regions.push(json!({ "region_index": idx, "code": code }));
                            }
                        }
                    }
                }
            }

            let regions_json: Vec<Value> = atlas
                .regions
                .iter()
                .enumerate()
                .map(|(idx, r)| {
                    let (pname, pdet) = phase_kind_parts(r.phase);
                    let cone_s = format_cone_summary(&r.cone);
                    let mut entry = json!({
                        "index": idx,
                        "phase": pname,
                        "phase_detail": pdet,
                        "proven_never": r.phase.is_never_halt(),
                        "cert_kind": cert_kind_label(r.cert_kind),
                        "density": {
                            "num": r.density_num.to_decimal_string(),
                            "den": r.density_den.to_decimal_string(),
                        },
                        "cone": cone_s,
                    });
                    if let Some(ref af) = r.arith_filter {
                        if let Value::Object(ref mut map) = entry {
                            map.insert(
                                "arith_filter".to_string(),
                                serde_json::to_value(af).unwrap_or(Value::Null),
                            );
                        }
                    }
                    entry
                })
                .collect();

            let first_lean4 = lean4_regions
                .first()
                .and_then(|v| v.get("code"))
                .and_then(Value::as_str)
                .map(str::to_string);
            let first_smt2 = smt2_regions
                .first()
                .and_then(|v| v.get("code"))
                .and_then(Value::as_str)
                .map(str::to_string);

            Ok(json!({
                "supported": true,
                "pid": pid_str,
                "limits": lim_label,
                "width": atlas.width,
                "stop_variable": atlas.stop_var,
                "region_count": atlas.regions.len(),
                "has_backward_basin": atlas.backward_basin.is_some(),
                "approx_bytes": atlas.approx_bytes(),
                "halt_density": rat_json(&atlas.halt_density),
                "cycle_density": rat_json(&atlas.cycle_density),
                "div_density": rat_json(&atlas.div_density),
                "never_density": rat_json(&atlas.never_density),
                "open_density": rat_json(&atlas.open_density),
                "is_pointwise_closed": atlas.is_pointwise_closed(),
                "all_regions_resolved": atlas.all_regions_resolved(),
                "regions": regions_json,
                "classification": classification,
                "lean4": first_lean4,
                "smt2": first_smt2,
                "lean4_regions": if want_lean4 { Value::Array(lean4_regions) } else { Value::Null },
                "smt2_regions": if want_smt2 { Value::Array(smt2_regions) } else { Value::Null },
            }))
        }
    }
}

// Cone interiors can leave equality faces uncovered, even at zero open
// density. Only on an unmatched point, try bounded exact literal replay.
// Brent checkpoints use constant scratch space. An overflow or an expired
// budget leaves the query Open. Cached atlas lookups remain unchanged.
fn boundary_phase(ir: &blind_ir::RegionIr, state: &[Nat], stop: usize) -> Option<PhaseKind> {
    let ops = ir.flat_ops()?;
    let mut scratch = [0u64; blind_ir::past::MAX_PAST_VARS];
    let x = scratch.get_mut(..state.len())?;
    for (v, n) in x.iter_mut().zip(state) {
        *v = n.to_u64()?;
    }
    let mut checkpoint = [0u64; blind_ir::past::MAX_PAST_VARS];
    let anchor = &mut checkpoint[..x.len()];
    let mut start = 0;
    for t in 1u64..=32 {
        if t.is_power_of_two() {
            anchor.copy_from_slice(x);
            start = t - 1;
        }
        if !blind_core::literal::try_step_ops_u64(ops, x) {
            return None;
        }
        if x[stop] == 0 {
            return Some(PhaseKind::Halts {
                exact_bound: Some(t),
            });
        }
        if x == anchor {
            return Some(PhaseKind::Periodic { period: t - start });
        }
    }
    None
}

fn classify_point(
    atlas: &PhaseAtlas,
    ir: &blind_ir::RegionIr,
    state: &[Nat],
) -> (PhaseKind, Option<usize>, &'static str) {
    let res = atlas.classify_state(state);
    if res.phase == PhaseKind::Open
        && res.region_idx.is_none()
        && state.len() == ir.width
        && atlas.stop_var < ir.width
    {
        if let Some(phase) = boundary_phase(ir, state, atlas.stop_var) {
            return (phase, None, "LiteralReplay");
        }
    }
    (res.phase, res.region_idx, cert_kind_label(res.cert_kind))
}

/// Shared compact classification for an atlas and its original region.
pub fn classify_compact(atlas: &PhaseAtlas, ir: &blind_ir::RegionIr, state: &[Nat]) -> Value {
    let (phase, index, kind) = classify_point(atlas, ir, state);
    json!({
        "phase": phase_label(phase),
        "region_index": index,
        "cert_kind": kind,
        "proven_never": phase.is_never_halt(),
    })
}

/// Classify a concrete state in `N^width` against the program's exact `PhaseAtlas`.
pub fn phase_atlas_classify_report(req: &Value) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let st_v = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let stop_var = req
        .get("stop_variable")
        .or_else(|| req.get("stop_var"))
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ir, width, _) = parse_region_val_checked(prog_v, None, &lim, false)?;
    let mut state = parse_nat_vec(st_v, "state")?;
    if state.len() > width {
        return Err(format!(
            "state length {} exceeds program width {width}",
            state.len()
        ));
    }
    state.resize(width, Nat::ZERO);
    if width == 0 || stop_var >= width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {width}"
        ));
    }
    let atlas_opt = if let Some(ops) = ir.flat_ops() {
        core_build_phase_atlas(ops, width, stop_var)
    } else if ir.depth == 1 {
        build_l1_phase_atlas(&ir, stop_var, &BitBudget::default())
    } else {
        None
    };
    if let Some(atlas) = atlas_opt {
        Ok(classify_compact(&atlas, &ir, &state))
    } else {
        Ok(json!({
            "phase": "Open",
            "region_index": Value::Null,
            "cert_kind": "Open",
            "proven_never": false,
        }))
    }
}
