//! Waves 69-72 (Blind v2.3.0) MCP v2 tools (bringing total MCP tools from 34 to 39) plus
//! shared JSON report builders reused by Blind Studio v4.3 (`POST /api/past_age` & `POST /api/phase_atlas`):
//! - `blind_inverse_hier`
//! - `blind_reduce_l1`
//! - `blind_past_age`
//! - `blind_phase_atlas`
//! - `blind_hier_basin_prove`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::l1_reduce::{emit_lean4_l1_reduce, reduce_l1_to_l0, L1ReduceRegime};
use blind_core::l0::hier_past_basin::{
    try_prove_never_hier_backward_basin, verify_hier_backward_basin_cert, HierBackwardBasinKind,
};
use blind_core::l0::phase_atlas::{build_phase_atlas, PhaseCertKind, PhaseKind};
use blind_core::l0::phase_atlas_export::{
    emit_lean4_phase_atlas_region, emit_smt2_phase_atlas_region,
};
use blind_core::proof_cert::emit_lean4_hier_backward_basin;
use blind_ir::past::{compute_past_age_region, AgeKind, PastCone};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use blind_store::{inverse_search_hier, PartialIoPair, PrimeAtlas};
use serde_json::{json, Value};
use std::sync::Arc;

const MAX_ATLAS_COUNT: u64 = 100_000;
const MAX_HIER_TIMER: u64 = 256;
const MAX_AGE_STEPS: usize = 4096;
const MAX_EXPORT_REGIONS: usize = 16;

pub(crate) fn v230_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_inverse_hier",
            "description": "Hierarchical CALL-lift inverse program synthesis over PrimeAtlas (PrimeBodyLift, K1MitmLift, MatrixPowerLift) supporting null output wildcards and k >= 2 synthesis with 100% literal Pool verification.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID for PrimeAtlas" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "pairs": {
                        "type": "array",
                        "description": "List of [[in_vec], [out_vec_with_optional_nulls]] state pairs"
                    },
                    "max_timer": { "type": "integer", "minimum": 1, "maximum": 256, "default": 64 },
                    "allow_guarded": { "type": "boolean", "default": true }
                },
                "required": ["pairs"]
            }
        }),
        json!({
            "name": "blind_reduce_l1",
            "description": "Exact symbolic L1 -> L0 reduction (DeadCallElim, IdempotentPreGuard, StutteringFlatten) with optional standalone zero-axiom Lean 4.36.0 equivalence proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID of an L1 (depth 1) program" },
                    "program": { "description": "Alias for `pid`" },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "full", "l0", "d0", null], "default": "canonical" },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_past_age",
            "description": "Compute exact backward age sup { k >= 0 : exists x, P^k(x) = state } with 10^18 affine spine acceleration, primordial ancestor, and depth 0..4 CALL support.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program`" },
                    "ops": { "type": "array", "description": "Alias for `program`" },
                    "state": { "type": "array", "description": "Target state vector y in N^W (nonnegative integers or decimal strings)" },
                    "root": { "type": "array", "description": "Alias for `state`" },
                    "limits": { "type": ["string", "null"], "enum": ["l0", "d0", "canonical", "full", null], "default": "l0" },
                    "max_steps": { "type": "integer", "minimum": 1, "maximum": 4096, "default": 64 },
                    "width": { "type": "integer", "minimum": 0 }
                }
            }
        }),
        json!({
            "name": "blind_phase_atlas",
            "description": "Build the global zero-float PhaseAtlas partitioning N^W into exact homogeneous cones with rational asymptotic densities, optional O(1) state classification, and optional Lean 4.36.0 / QF_LIA SMT-LIB2 region proofs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program`" },
                    "ops": { "type": "array", "description": "Alias for `program`" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["l0", "d0", "canonical", "full", null], "default": "l0" },
                    "state": { "type": "array", "description": "Optional state vector in N^W to classify in O(1)" },
                    "region_index": { "type": ["integer", "null"], "minimum": 0, "description": "Optional region index for Lean 4 / SMT2 export" },
                    "lean4": { "type": "boolean", "default": false },
                    "smt2": { "type": "boolean", "default": false },
                    "width": { "type": "integer", "minimum": 0 }
                }
            }
        }),
        json!({
            "name": "blind_hier_basin_prove",
            "description": "Prove non-termination for a depth-1 hierarchical CALL program via Hierarchical Axiom 18 (StutteringFlatBasin or DirectCallPreservingBasin) with independent micro-verification and optional zero-axiom Lean 4.36.0 proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID of a depth-1 CALL program" },
                    "program": { "description": "Alias for `pid`" },
                    "initial": { "type": "array", "description": "Initial state vector x0 in N^W" },
                    "input": { "type": "array", "description": "Alias for `initial`" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "full", "l0", "d0", null], "default": "canonical" },
                    "lean4": { "type": "boolean", "default": false },
                    "theorem_name": { "type": "string", "default": "hier_basin_never_zero" }
                }
            }
        }),
    ]
}

fn parse_limits_val(v: Option<&Value>, default_limits: Limits) -> Result<(Limits, &'static str), String> {
    let label = match v {
        None => {
            return Ok((
                default_limits,
                if default_limits == Limits::l0() {
                    "l0"
                } else if default_limits == Limits::d0() {
                    "d0"
                } else {
                    "canonical"
                },
            ));
        }
        Some(Value::Null) => return Ok((Limits::default(), "canonical")),
        Some(Value::String(s)) => s.trim().to_ascii_lowercase(),
        Some(_) => return Err("limits must be 'l0', 'd0', 'canonical', 'full', or null".into()),
    };
    match label.as_str() {
        "l0" => Ok((Limits::l0(), "l0")),
        "d0" => Ok((Limits::d0(), "d0")),
        "canonical" | "full" | "default" | "unlimited" => Ok((Limits::default(), "canonical")),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        )),
    }
}

fn parse_u128_value(v: &Value, ctx: &str) -> Result<u128, String> {
    match v {
        Value::Number(n) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| format!("{ctx} must be a nonnegative integer")),
        Value::String(s) => {
            let t = s.trim();
            if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                u128::from_str_radix(hex, 16).map_err(|e| format!("invalid hex {ctx}: {e}"))
            } else {
                t.parse::<u128>()
                    .map_err(|e| format!("invalid decimal {ctx}: {e}"))
            }
        }
        _ => Err(format!("{ctx} must be an integer or numeric string")),
    }
}

fn parse_nat_arr(v: &Value, name: &str) -> Result<Vec<Nat>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{name} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let nat = match item {
            Value::Number(n) => n
                .as_u64()
                .map(Nat::from_u64)
                .ok_or_else(|| format!("{name}[{i}] must be a nonnegative integer"))?,
            Value::String(s) => {
                Nat::from_decimal_str(s.trim()).map_err(|e| format!("invalid {name}[{i}]: {e}"))?
            }
            _ => {
                return Err(format!(
                    "{name}[{i}] must be a nonnegative integer or decimal string"
                ))
            }
        };
        out.push(nat);
    }
    Ok(out)
}

fn parse_region_arg(
    args: &Value,
    default_limits: Limits,
) -> Result<(Arc<RegionIr>, usize, Option<String>, &'static str), String> {
    let prog = args
        .get("program")
        .or_else(|| args.get("pid"))
        .or_else(|| args.get("ops"))
        .ok_or_else(|| "missing required field 'program' (or 'pid'/'ops')".to_string())?;
    let width_opt = args
        .get("width")
        .and_then(Value::as_u64)
        .map(|u| u as usize);
    let (lim, lim_label) = parse_limits_val(args.get("limits"), default_limits)?;

    if let Some(arr) = prog.as_array() {
        let mut ops = Vec::with_capacity(arr.len());
        let mut max_v = 0usize;
        for (i, row) in arr.iter().enumerate() {
            let triple = row.as_array().filter(|a| a.len() == 3).ok_or_else(|| {
                format!("ops[{i}] must be a 3-element array [sources, guards, targets]")
            })?;
            let parse_u32s = |val: &Value, lbl: &str| -> Result<Vec<u32>, String> {
                val.as_array()
                    .ok_or_else(|| format!("ops[{i}].{lbl} must be an array"))?
                    .iter()
                    .map(|x| {
                        let u = x
                            .as_u64()
                            .ok_or_else(|| format!("ops[{i}].{lbl} entries must be u32"))?;
                        u32::try_from(u).map_err(|_| format!("ops[{i}].{lbl} entry exceeds u32"))
                    })
                    .collect()
            };
            let s = parse_u32s(&triple[0], "sources")?;
            let g = parse_u32s(&triple[1], "guards")?;
            let t = parse_u32s(&triple[2], "targets")?;
            for &v in s.iter().chain(&g).chain(&t) {
                max_v = max_v.max(v as usize + 1);
            }
            ops.push(CompactOp::from_slices(&s, &g, &t));
        }
        let eff_w = match width_opt {
            Some(w) if w < max_v => {
                return Err(format!(
                    "width {w} is smaller than maximum variable index + 1 ({max_v})"
                ));
            }
            Some(w) => w,
            None => max_v,
        };
        return Ok((region_from_flat_ops(ops, eff_w), eff_w, None, lim_label));
    }

    let pid_str = match prog {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "program PID must be a positive integer".to_string())?,
        _ => {
            return Err(
                "program must be a positive PID or a list of [sources, guards, targets] ops"
                    .to_string(),
            );
        }
    };
    let pid = Nat::from_decimal_str(&pid_str).map_err(|e| format!("invalid PID: {e}"))?;
    if pid.is_zero() {
        return Err("program PID must be >= 1".to_string());
    }
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let eff_w = match width_opt {
        Some(w) if w < ir.width => {
            return Err(format!(
                "width {w} is smaller than decoded program width {}",
                ir.width
            ));
        }
        Some(w) => w,
        None => ir.width,
    };
    Ok((ir, eff_w, Some(pid.to_decimal_string()), lim_label))
}

fn age_kind_str(kind: AgeKind) -> &'static str {
    match kind {
        AgeKind::GardenOfEden => "GardenOfEden",
        AgeKind::ExactFinite => "ExactFinite",
        AgeKind::InfiniteCycle => "InfiniteCycle",
        AgeKind::InfiniteRay => "InfiniteRay",
        AgeKind::Unknown => "Unknown",
    }
}

fn regime_str(r: L1ReduceRegime) -> &'static str {
    match r {
        L1ReduceRegime::DeadCallElim => "DeadCallElim",
        L1ReduceRegime::IdempotentPreGuard => "IdempotentPreGuard",
        L1ReduceRegime::StutteringFlatten => "StutteringFlatten",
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

fn cert_kind_str(ck: PhaseCertKind) -> &'static str {
    match ck {
        PhaseCertKind::LinearMatrix => "LinearMatrix",
        PhaseCertKind::CyclicCone => "CyclicCone",
        PhaseCertKind::TransientSubCone => "TransientSubCone",
        PhaseCertKind::EuclideanReflect => "EuclideanReflect",
        PhaseCertKind::BackwardBasin => "BackwardBasin",
        PhaseCertKind::Open => "Open",
    }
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
            for i in 0..cone.k {
                let c = expr.c[i];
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

pub(crate) fn handle_inverse_hier(args: &Value) -> Result<Value, String> {
    let p0 = match args.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_value(v, "p0")?,
    };
    let count = args
        .get("count")
        .map_or(Some(10_000), Value::as_u64)
        .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?;
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    if count > MAX_ATLAS_COUNT {
        return Err(format!("count exceeds MCP limit {MAX_ATLAS_COUNT}"));
    }
    let (_, lim_label) = parse_limits_val(args.get("limits"), Limits::l0())?;
    let max_timer = args
        .get("max_timer")
        .and_then(Value::as_u64)
        .unwrap_or(64)
        .clamp(1, MAX_HIER_TIMER);
    let allow_guarded = args
        .get("allow_guarded")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let pairs_val = args
        .get("pairs")
        .ok_or_else(|| "missing required array field 'pairs'".to_string())?;
    let (raw_pairs, _) = crate::mcp_v220::parse_partial_pairs(pairs_val, "pairs")?;
    let partial_pairs: Vec<PartialIoPair> = raw_pairs
        .into_iter()
        .map(|(input, output)| PartialIoPair { input, output })
        .collect();

    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, lim_label);
    let res = inverse_search_hier(&atlas, &partial_pairs, max_timer, allow_guarded);
    Ok(json!({
        "found": res.found,
        "pid": res.pid,
        "order": res.order,
        "kind": res.kind,
        "timer": res.timer,
        "guard": res.guard,
        "counter": res.counter,
        "body_pid": res.body_pid,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
        "atlas_entries": atlas.len(),
        "limits": atlas.limits_kind(),
    }))
}

pub(crate) fn handle_reduce_l1(args: &Value) -> Result<Value, String> {
    let (ir, width, pid_str, lim_label) = parse_region_arg(args, Limits::default())?;
    let want_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let Some(red) = reduce_l1_to_l0(&ir) else {
        return Ok(json!({
            "reducible": false,
            "pid": pid_str,
            "limits": lim_label,
            "width": width,
            "depth": ir.depth,
            "has_calls": ir.has_calls,
            "regime": Value::Null,
            "flat_pid": Value::Null,
            "lean4": Value::Null,
        }));
    };
    let lean4 = want_lean4.then(|| emit_lean4_l1_reduce(&ir, &red)).flatten();
    let ops_json: Vec<Value> = red
        .flat_ops
        .iter()
        .map(|op| json!([op.src_slice(), op.guard_slice(), op.target_slice()]))
        .collect();
    Ok(json!({
        "reducible": true,
        "pid": pid_str,
        "limits": lim_label,
        "width": width,
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "regime": regime_str(red.regime),
        "is_exact_one_pass": red.is_exact_one_pass(),
        "flat_pid": red.pid_dec,
        "flat_width": red.flat_width,
        "orig_to_flat": red.orig_to_flat,
        "extra_vars": red.extra_vars,
        "phase_one_var": red.phase_one_var,
        "phase_active_var": red.phase_active_var,
        "flat_ops": ops_json,
        "lean4": lean4,
    }))
}

/// Shared report builder for MCP `blind_past_age` and Studio v4.3 `POST /api/past_age`.
pub(crate) fn past_age_report(args: &Value) -> Result<Value, String> {
    let (mut ir, raw_width, pid_str, lim_label) = parse_region_arg(args, Limits::l0())?;
    let state_val = args
        .get("state")
        .or_else(|| args.get("y"))
        .or_else(|| args.get("root"))
        .ok_or_else(|| "missing required array field 'state'".to_string())?;
    let mut state = parse_nat_arr(state_val, "state")?;
    let eff_width = if pid_str.is_none() && args.get("width").is_none() {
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
    let max_steps = args
        .get("max_steps")
        .and_then(Value::as_u64)
        .unwrap_or(64)
        .clamp(1, MAX_AGE_STEPS as u64) as usize;

    let res = compute_past_age_region(&ir, &state, max_steps);
    Ok(json!({
        "pid": pid_str,
        "limits": lim_label,
        "width": eff_width,
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "state": state.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
        "max_steps": max_steps,
        "kind": age_kind_str(res.kind),
        "age": res.age.as_ref().map(Nat::to_decimal_string),
        "primordial": res.primordial.as_ref().map(|v| v.iter().map(Nat::to_decimal_string).collect::<Vec<_>>()),
        "cycle_period": res.cycle_period,
        "accelerated_steps": res.accelerated_steps.to_decimal_string(),
        "spine_steps": res.spine_steps,
    }))
}

pub(crate) fn handle_past_age(args: &Value) -> Result<Value, String> {
    past_age_report(args)
}

/// Shared report builder for MCP `blind_phase_atlas` and Studio v4.3 `POST /api/phase_atlas`.
pub(crate) fn phase_atlas_report(args: &Value) -> Result<Value, String> {
    let (ir, width, pid_str, lim_label) = parse_region_arg(args, Limits::l0())?;
    let stop_var = args
        .get("stop_variable")
        .or_else(|| args.get("stop_var"))
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    if width == 0 || stop_var >= width {
        return Err(format!(
            "stop_variable {stop_var} out of range for program width {width}"
        ));
    }
    let Some(ops) = ir.flat_ops() else {
        return Ok(json!({
            "supported": false,
            "pid": pid_str,
            "limits": lim_label,
            "width": width,
            "stop_variable": stop_var,
            "reason": "PhaseAtlas requires a flat depth-0 L0 program (no CALL nodes)",
            "regions": [],
            "classification": Value::Null,
            "lean4": Value::Null,
            "smt2": Value::Null,
        }));
    };
    let Some(atlas) = build_phase_atlas(ops, width, stop_var) else {
        return Ok(json!({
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
        }));
    };

    let classification = if let Some(sv) = args.get("state").filter(|v| !v.is_null()) {
        let mut st = parse_nat_arr(sv, "state")?;
        if st.len() > width {
            return Err(format!("state length {} exceeds width {width}", st.len()));
        }
        st.resize(width, Nat::ZERO);
        let lookup = atlas.classify_state(&st);
        let (pname, pdet) = phase_kind_parts(lookup.phase);
        Some(json!({
            "state": st.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "phase": pname,
            "phase_detail": pdet,
            "cert_kind": cert_kind_str(lookup.cert_kind),
            "region_index": lookup.region_idx,
            "proven_never": lookup.phase.is_never_halt(),
        }))
    } else {
        None
    };

    let want_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let want_smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let target_idx = args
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
            if want_lean4 {
                if let Some(code) = emit_lean4_phase_atlas_region(ops, width, stop_var, reg) {
                    lean4_regions.push(json!({ "region_index": idx, "code": code }));
                }
            }
            if want_smt2 {
                if let Some(code) = emit_smt2_phase_atlas_region(ops, width, stop_var, reg) {
                    smt2_regions.push(json!({ "region_index": idx, "code": code }));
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
            json!({
                "index": idx,
                "phase": pname,
                "phase_detail": pdet,
                "proven_never": r.phase.is_never_halt(),
                "cert_kind": cert_kind_str(r.cert_kind),
                "density": {
                    "num": r.density_num.to_decimal_string(),
                    "den": r.density_den.to_decimal_string(),
                },
                "cone": cone_s,
            })
        })
        .collect();

    let fmt_d = |(n, d): &(Nat, Nat)| json!({ "num": n.to_decimal_string(), "den": d.to_decimal_string() });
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
        "halt_density": fmt_d(&atlas.halt_density),
        "cycle_density": fmt_d(&atlas.cycle_density),
        "div_density": fmt_d(&atlas.div_density),
        "never_density": fmt_d(&atlas.never_density),
        "open_density": fmt_d(&atlas.open_density),
        "regions": regions_json,
        "classification": classification,
        "lean4": first_lean4,
        "smt2": first_smt2,
        "lean4_regions": if want_lean4 { Value::Array(lean4_regions) } else { Value::Null },
        "smt2_regions": if want_smt2 { Value::Array(smt2_regions) } else { Value::Null },
    }))
}

pub(crate) fn handle_phase_atlas(args: &Value) -> Result<Value, String> {
    phase_atlas_report(args)
}

pub(crate) fn handle_hier_basin_prove(args: &Value) -> Result<Value, String> {
    let (ir, width, pid_str, lim_label) = parse_region_arg(args, Limits::default())?;
    let stop_var = args
        .get("stop_variable")
        .or_else(|| args.get("stop_var"))
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    if width == 0 || stop_var >= width {
        return Err(format!(
            "stop_variable {stop_var} out of range for program width {width}"
        ));
    }
    let init_val = args
        .get("initial")
        .or_else(|| args.get("input"))
        .ok_or_else(|| "missing required array field 'initial'".to_string())?;
    let mut initial = parse_nat_arr(init_val, "initial")?;
    if initial.len() > width {
        return Err(format!(
            "initial length {} exceeds program width {width}",
            initial.len()
        ));
    }
    initial.resize(width, Nat::ZERO);

    let want_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let theorem_name = args
        .get("theorem_name")
        .and_then(Value::as_str)
        .unwrap_or("hier_basin_never_zero");

    let Some(cert) = try_prove_never_hier_backward_basin(&ir, &initial, stop_var) else {
        return Ok(json!({
            "proven": false,
            "pid": pid_str,
            "limits": lim_label,
            "width": width,
            "depth": ir.depth,
            "stop_variable": stop_var,
            "initial": initial.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "path": Value::Null,
            "cone_count": 0usize,
            "certificate": Value::Null,
            "lean4": Value::Null,
        }));
    };
    if !verify_hier_backward_basin_cert(&ir, &initial, &cert) {
        return Err("internal error: Hierarchical Axiom 18 micro-verifier rejected certificate".into());
    }
    let (path, cone_count) = match &cert.kind {
        HierBackwardBasinKind::StutteringFlatBasin { flat_cert, .. } => {
            ("StutteringFlatBasin", flat_cert.cones.len())
        }
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            ("DirectCallPreservingBasin", basin_cert.cones.len())
        }
    };
    let lean4 = want_lean4
        .then(|| emit_lean4_hier_backward_basin(&ir, &initial, &cert, theorem_name))
        .flatten();
    Ok(json!({
        "proven": true,
        "pid": pid_str,
        "limits": lim_label,
        "width": width,
        "depth": ir.depth,
        "stop_variable": stop_var,
        "initial": initial.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
        "path": path,
        "cone_count": cone_count,
        "certificate": cert,
        "lean4": lean4,
    }))
}
