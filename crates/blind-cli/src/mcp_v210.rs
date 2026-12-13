//! Wave 64B (Blind v2.1.0) MCP v2 tools (bringing total MCP tools from 30 to 32):
//! - `blind_past_forest`
//! - `blind_prune_cone`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::l0::{past_forest_profile, prime_decompose_level3, try_prove_never_backward_basin};
use blind_core::proof_cert::{
    export_lean4_theorem, verify_proof_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::past::{inv_prog_concrete, InDegreeKind};
use blind_ir::{lower_tree, prune_cone_dead_ops, prune_cone_dead_ops_post_pass1, CompactOp};
use serde_json::{json, Value};

const MAX_MCP_PREDS: usize = 256;

pub(crate) fn v210_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_past_forest",
            "description": "Compute exact Forest-of-the-Past profile (conservative/dissipative, box & exact zero-float GoE density, backward halting basin saturation), optional 1-step concrete pre-image P^{-1}(state), and optional Axiom 18 BackwardBasinSaturation proof with Lean 4 / SMT-LIB2 export.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "width": { "type": "integer", "minimum": 0 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "state": { "type": "array", "description": "Optional target state vector y for exact 1-step pre-image P^{-1}(y)" },
                    "max_preds": { "type": "integer", "minimum": 0, "maximum": 256, "default": 64 },
                    "initial": { "type": "array", "description": "Optional initial state vector x0 for Axiom 18 BackwardBasinSaturation proof" },
                    "lean4": { "type": "boolean", "default": false },
                    "smt2": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_prune_cone",
            "description": "Run exact N^W-equivalent homogeneous-cone Pass-1 and Post-Pass-1 dead-op / dead-branch pruning on a flat L0 PID or op list (with optional Level 3 Prime Sieve summary).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "width": { "type": "integer", "minimum": 0 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "include_level3_sieve": { "type": "boolean", "default": false }
                }
            }
        }),
    ]
}

fn parse_limits_str(s: &str) -> Result<Limits, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok(Limits::l0()),
        "d0" => Ok(Limits::d0()),
        "canonical" | "full" | "default" | "unlimited" => Ok(Limits::default()),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        )),
    }
}

fn parse_program_arg(args: &Value) -> Result<(Vec<CompactOp>, usize, Option<String>), String> {
    let prog = args
        .get("program")
        .or_else(|| args.get("pid"))
        .or_else(|| args.get("ops"))
        .ok_or_else(|| "missing required field 'program' (or 'pid'/'ops')".to_string())?;
    let width_opt = args
        .get("width")
        .and_then(Value::as_u64)
        .map(|u| u as usize);
    let limits_s = args.get("limits").and_then(Value::as_str).unwrap_or("l0");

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
        return Ok((ops, eff_w, None));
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
    let lim = parse_limits_str(limits_s)?;
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let flat = ir
        .flat_ops()
        .ok_or_else(|| "program is not flat L0".to_string())?;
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
    Ok((flat.to_vec(), eff_w, Some(pid.to_decimal_string())))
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
                    "{name}[{i}] must be a nonnegative integer or string"
                ))
            }
        };
        out.push(nat);
    }
    Ok(out)
}

fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|o| {
            json!([
                o.src_slice().to_vec(),
                o.guard_slice().to_vec(),
                o.target_slice().to_vec(),
            ])
        })
        .collect()
}

pub(crate) fn handle_past_forest(args: &Value) -> Result<Value, String> {
    let (ops, raw_width, pid_str) = parse_program_arg(args)?;
    let stop_var = args
        .get("stop_variable")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let state_opt = match args.get("state") {
        Some(v) if !v.is_null() => Some(parse_nat_arr(v, "state")?),
        _ => None,
    };
    let init_opt = match args.get("initial") {
        Some(v) if !v.is_null() => Some(parse_nat_arr(v, "initial")?),
        _ => None,
    };

    let mut eff_width = raw_width;
    if pid_str.is_none() && args.get("width").is_none() {
        if let Some(ref st) = state_opt {
            eff_width = eff_width.max(st.len());
        }
        if let Some(ref iv) = init_opt {
            eff_width = eff_width.max(iv.len());
        }
    }
    if eff_width > 0 && stop_var >= eff_width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {eff_width}"
        ));
    }

    let prof = past_forest_profile(&ops, eff_width, stop_var);
    let profile_json = json!({
        "is_conservative": prof.is_conservative,
        "box_goe_permille": prof.box_goe_permille,
        "exact_goe_density": prof.exact_goe_density,
        "basin_saturated": prof.basin_saturated,
        "basin_layers": prof.basin_layers,
        "basin_cones": prof.basin_cones,
    });

    let preds_json = if let Some(mut st) = state_opt {
        if st.len() > eff_width {
            return Err(format!(
                "state length {} exceeds width {eff_width}",
                st.len()
            ));
        }
        st.resize(eff_width, Nat::ZERO);
        let max_preds = args
            .get("max_preds")
            .and_then(Value::as_u64)
            .unwrap_or(64)
            .min(MAX_MCP_PREDS as u64) as usize;
        let info = inv_prog_concrete(&ops, eff_width, &st, max_preds);
        let kind_str = match info.kind {
            InDegreeKind::GardenOfEden => "GardenOfEden",
            InDegreeKind::Finite => "Finite",
            InDegreeKind::InfiniteRay => "InfiniteRay",
            InDegreeKind::Unknown => "Unknown",
        };
        let preds: Vec<Vec<String>> = info
            .predecessors
            .iter()
            .map(|p| p.iter().map(Nat::to_decimal_string).collect())
            .collect();
        json!({
            "state": st.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "in_degree_kind": kind_str,
            "exact_count": info.exact_count,
            "truncated": info.truncated,
            "has_sink_op": info.has_sink_op,
            "predecessors": preds,
        })
    } else {
        Value::Null
    };

    let basin_proof_json = if let Some(mut init) = init_opt {
        if init.len() > eff_width {
            return Err(format!(
                "initial length {} exceeds width {eff_width}",
                init.len()
            ));
        }
        init.resize(eff_width, Nat::ZERO);
        let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let emit_smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
        if let Some(bb) = try_prove_never_backward_basin(&ops, eff_width, &init, stop_var) {
            let cert = ProofCertificate {
                pid: pid_str.clone(),
                width: eff_width,
                stop_var,
                initial: init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: ops.len(),
                axiom: ProofAxiom::BackwardBasinSaturation(bb.clone()),
            };
            verify_proof_certificate(&ops, eff_width, &init, &cert)
                .map_err(|e| format!("internal backward basin verification failed: {e}"))?;
            let lean4 = emit_lean4.then(|| export_lean4_theorem(&ops, eff_width, &init, &cert));
            let smt2 = emit_smt2.then(|| export_smt2_theorem(&ops, eff_width, &init, &cert));
            json!({
                "proven": true,
                "axiom": "BackwardBasinSaturation",
                "layers": bb.layers,
                "cone_count": bb.cones.len(),
                "certificate": cert,
                "lean4": lean4,
                "smt2": smt2,
            })
        } else {
            json!({
                "proven": false,
                "axiom": Value::Null,
                "layers": 0usize,
                "cone_count": 0usize,
                "certificate": Value::Null,
                "lean4": Value::Null,
                "smt2": Value::Null,
            })
        }
    } else {
        Value::Null
    };

    Ok(json!({
        "pid": pid_str,
        "width": eff_width,
        "ops_count": ops.len(),
        "stop_variable": stop_var,
        "profile": profile_json,
        "predecessors": preds_json,
        "backward_basin_proof": basin_proof_json,
    }))
}

pub(crate) fn handle_prune_cone(args: &Value) -> Result<Value, String> {
    let (ops, eff_width, pid_str) = parse_program_arg(args)?;
    let rep = prune_cone_dead_ops(&ops, eff_width);
    let post_p1 = prune_cone_dead_ops_post_pass1(&ops, eff_width);
    let forced: Vec<Value> = rep
        .forced_deltas
        .iter()
        .map(|&(pc, r)| json!([pc, [r.can_lt, r.can_eq, r.can_gt]]))
        .collect();
    let include_l3 = args
        .get("include_level3_sieve")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let l3_json = if include_l3 {
        let l3 = prime_decompose_level3(&ops, eff_width);
        json!({
            "level": "Level3Arithmetic",
            "cone_pruned_ops": l3.cone_pruned_ops,
            "cone_prune_complete": l3.cone_prune_complete,
            "forced_delta_count": l3.forced_delta_count,
            "is_irreducible_prime": l3.is_irreducible_prime,
            "factor_count": l3.factorization.factors.len(),
        })
    } else {
        Value::Null
    };
    Ok(json!({
        "pid": pid_str,
        "width": eff_width,
        "raw_op_count": ops.len(),
        "ops": ops_to_json(&rep.ops),
        "dead_op_indices": rep.dead_op_indices,
        "forced_deltas": forced,
        "leaves_explored": rep.leaves_explored,
        "complete": rep.complete,
        "post_pass1_ops": post_p1.map(|xs| ops_to_json(&xs)),
        "level3_sieve": l3_json,
    }))
}
