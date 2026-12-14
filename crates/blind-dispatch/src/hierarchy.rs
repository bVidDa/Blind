//! L1->L0 reduction, flattening, Mazurkiewicz hoisting, TIPL compiler, relay fusion, and depth-1 census dispatch.

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::l1_flatten::flatten_l1_to_l0 as core_flatten_l1_to_l0;
use blind_core::hierarchy::{
    census_depth1_frontier, emit_lean4_l1_reduce, reduce_l1_to_l0 as core_reduce_l1_to_l0,
    L1ReduceRegime,
};
use blind_core::l0::relay_fusion::{classify_ops_monotonicity, fuse_relays};
use blind_core::tipl_parse::compile_tipl_source;
use blind_ir::{analyze_hoist_plan, lower_tree, verify_hoist_soundness};
use serde_json::{json, Value};

use crate::parse::{
    hex16, ops_to_json, parse_limits_val, parse_limits_val_with_label, parse_nat_vec,
    parse_ops_array, parse_pos_pid_field, parse_region_val,
};

fn regime_str(r: L1ReduceRegime) -> &'static str {
    match r {
        L1ReduceRegime::DeadCallElim => "DeadCallElim",
        L1ReduceRegime::IdempotentPreGuard => "IdempotentPreGuard",
        L1ReduceRegime::IdempotentGuardRelay => "IdempotentGuardRelay",
        L1ReduceRegime::StutteringFlatten => "StutteringFlatten",
    }
}

/// Output schema profile for `reduce_l1_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReduceL1Profile {
    /// WASM schema: `null` if irreducible; includes `reduced_pid_width`, `is_exact_one_pass`,
    /// `phase_one_var`, `phase_active_var`.
    Wasm,
    /// FFI schema: `null` if irreducible; 6 fields (`regime`, `pid`, `flat_width`,
    /// `orig_to_flat`, `extra_vars`, `lean4`).
    Ffi,
    /// MCP schema: always returns object with `reducible`, `pid`, `limits`, `width`, `depth`,
    /// `has_calls`, `flat_pid`, `flat_ops`, etc.
    Mcp,
}

/// Exact symbolic `L1 -> L0` reduction with optional Lean 4.36.0 proof.
pub fn reduce_l1_report(req: &Value, profile: ReduceL1Profile) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let allow_obj_limits = !matches!(profile, ReduceL1Profile::Mcp);
    let (lim, lim_label) =
        parse_limits_val_with_label(req.get("limits"), Limits::default(), allow_obj_limits)?;
    let want_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let (ir, width, pid_opt) = parse_region_val(prog_v, width_opt, &lim)?;
    let pid_str = pid_opt.map(|p| p.to_decimal_string());

    let Some(red) = core_reduce_l1_to_l0(&ir) else {
        return Ok(match profile {
            ReduceL1Profile::Wasm | ReduceL1Profile::Ffi => Value::Null,
            ReduceL1Profile::Mcp => json!({
                "reducible": false,
                "pid": pid_str,
                "limits": lim_label,
                "width": width,
                "depth": ir.depth,
                "has_calls": ir.has_calls,
                "regime": Value::Null,
                "flat_pid": Value::Null,
                "lean4": Value::Null,
            }),
        });
    };

    let regime = regime_str(red.regime);
    let lean4_src = want_lean4
        .then(|| emit_lean4_l1_reduce(&ir, &red))
        .flatten();

    Ok(match profile {
        ReduceL1Profile::Wasm => {
            let reduced_pid_width = red.pid_dec.as_deref().and_then(|p| {
                let p_nat = Nat::from_decimal_str(p).ok()?;
                let p_nodes = codec_decode(&p_nat, &Limits::l0(), None).ok()?;
                lower_tree(&p_nodes).ok().map(|flat_ir| flat_ir.width)
            });
            json!({
                "regime": regime,
                "pid": red.pid_dec,
                "flat_width": red.flat_width,
                "reduced_pid_width": reduced_pid_width,
                "orig_to_flat": red.orig_to_flat,
                "extra_vars": red.extra_vars,
                "relay_var": red.relay_var(),
                "is_exact_one_pass": red.is_exact_one_pass(),
                "phase_one_var": red.phase_one_var,
                "phase_active_var": red.phase_active_var,
                "lean4": lean4_src,
            })
        }
        ReduceL1Profile::Ffi => json!({
            "regime": regime,
            "pid": red.pid_dec,
            "flat_width": red.flat_width,
            "orig_to_flat": red.orig_to_flat,
            "extra_vars": red.extra_vars,
            "relay_var": red.relay_var(),
            "lean4": lean4_src,
        }),
        ReduceL1Profile::Mcp => json!({
            "reducible": true,
            "pid": pid_str,
            "limits": lim_label,
            "width": width,
            "depth": ir.depth,
            "has_calls": ir.has_calls,
            "regime": regime,
            "is_exact_one_pass": red.is_exact_one_pass(),
            "flat_pid": red.pid_dec,
            "flat_width": red.flat_width,
            "orig_to_flat": red.orig_to_flat,
            "extra_vars": red.extra_vars,
            "relay_var": red.relay_var(),
            "phase_one_var": red.phase_one_var,
            "phase_active_var": red.phase_active_var,
            "flat_ops": ops_to_json(&red.flat_ops),
            "lean4": lean4_src,
        }),
    })
}

/// Flatten a single-CALL L1 PID into an exact 1-token JZDEC stuttering flat L0 program.
pub fn flatten_l1_to_l0_report(req: &Value) -> Result<Value, String> {
    let pid_nat = parse_pos_pid_field(req, "pid")?;
    let nodes = codec_decode(&pid_nat, &Limits::default(), None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    Ok(match core_flatten_l1_to_l0(&ir) {
        Some(flat) => json!({
            "pid": pid_nat.to_decimal_string(),
            "pid_dec": flat.pid_dec,
            "orig_width": ir.width,
            "flat_width": flat.flat_width,
            "orig_to_flat": flat.orig_to_flat,
            "phase_one_var": flat.phase_one_var,
            "phase_active_var": flat.phase_active_var,
            "flat_op_count": flat.flat_ops.len(),
            "flat_ops": ops_to_json(&flat.flat_ops),
        }),
        None => Value::Null,
    })
}

/// Analyze cross-level L1/L2/L3 Mazurkiewicz hoisting & sibling fusion plan for a PID.
pub fn hoist_hierarchy_report(req: &Value) -> Result<Value, String> {
    let pid_nat = parse_pos_pid_field(req, "pid")?;
    let nodes = codec_decode(&pid_nat, &Limits::default(), None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    let plan = analyze_hoist_plan(&ir);
    let verified_sound = verify_hoist_soundness(&ir, &plan);
    let hoisted_json: Vec<Value> = plan
        .hoisted
        .iter()
        .map(|hb| {
            json!({
                "source_depth": hb.source_depth,
                "call_path": hb.call_path,
                "local_to_root": hb.local_to_root,
                "trip_law": hb.trip_law,
                "sub_hash": hex16(&hb.sub_hash),
            })
        })
        .collect();
    Ok(json!({
        "pid": pid_nat.to_decimal_string(),
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "transformed": plan.transformed,
        "verified_sound": verified_sound,
        "hoisted_blocks": plan.hoisted_blocks,
        "fused_blocks": plan.fused_blocks,
        "original_width": plan.original_width,
        "residual_width": plan.residual_width,
        "orig_hash": hex16(&plan.orig_hash),
        "residual_hash": plan.residual_region.ir_hash.to_hex(),
        "hoisted": hoisted_json,
    }))
}

/// Parse readable TIPL source into a canonical `pid-tree-v1` compile report.
pub fn compile_tipl_report(req: &Value, max_source_bytes: Option<usize>) -> Result<Value, String> {
    let source = req
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'source'".to_string())?;
    if let Some(cap) = max_source_bytes {
        if source.len() > cap {
            return Err(format!(
                "TIPL source length {} exceeds maximum {cap} bytes",
                source.len()
            ));
        }
    }
    let lim = parse_limits_val(req.get("limits"), Limits::default())?;
    let reduce_l1 = req
        .get("reduce_l1")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let rep = compile_tipl_source(source, &lim, reduce_l1)?;
    serde_json::to_value(&rep).map_err(|e| format!("serialize failed: {e}"))
}

/// Run the internal L0 `RelayFusion` reduction pass and static monotonicity classifier.
pub fn fuse_relays_report(req: &Value) -> Result<Value, String> {
    let init_v = req
        .get("initial")
        .ok_or_else(|| "missing required array field 'initial'".to_string())?;
    let initial = parse_nat_vec(init_v, "initial")?;
    let width = initial.len();
    let ops_arr = req
        .get("ops")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'ops'".to_string())?;
    let (compact_ops, max_v) = parse_ops_array(ops_arr)?;
    if max_v > width {
        return Err(format!(
            "ops variable {} out of range for initial width {width}",
            max_v - 1
        ));
    }
    let res = fuse_relays(&compact_ops, width, &initial);
    let mono = classify_ops_monotonicity(&compact_ops, width);
    Ok(json!({
        "original_width": res.orig_width,
        "reduced_width": res.real_vars.len(),
        "relay_vars": res.relay_vars,
        "cut_zero_vars": res.cut_zero_vars,
        "ping_pong_pairs": res.ping_pong_pairs,
        "real_vars": res.real_vars,
        "core_vars": res.core_vars,
        "fused_ops": ops_to_json(&res.fused_ops),
        "monotonicity": mono.as_str(),
        "verified_parity": res.verified_parity,
    }))
}

/// Deterministic `depth >= 1` (`CALL`) frontier census over `[start, start + count)`.
pub fn census_depth1_report(req: &Value, max_count: Option<u64>) -> Result<Value, String> {
    let start = match req.get("start") {
        Some(Value::Number(n)) => n
            .as_u64()
            .filter(|&v| v >= 1)
            .ok_or_else(|| "start must be an integer >= 1".to_string())?,
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .ok()
            .filter(|&v| v >= 1)
            .ok_or_else(|| "start must be an integer >= 1".to_string())?,
        _ => return Err("missing required field 'start'".to_string()),
    };
    let count = req
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required nonnegative integer field 'count'".to_string())?;
    if let Some(cap) = max_count {
        if count > cap {
            return Err(format!("count exceeds MCP limit {cap}"));
        }
    }
    let mut seed: Vec<u64> = Vec::new();
    if let Some(arr) = req.get("sample_init").and_then(Value::as_array) {
        for (i, el) in arr.iter().enumerate() {
            seed.push(
                el.as_u64()
                    .ok_or_else(|| format!("sample_init[{i}] must be a nonnegative u64"))?,
            );
        }
    }
    let summary = census_depth1_frontier(start, count, &seed);
    serde_json::to_value(&summary).map_err(|e| format!("serialize error: {e}"))
}
