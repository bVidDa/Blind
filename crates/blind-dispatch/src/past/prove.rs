//! Axioms 17-18 (`ConeRouterLock`, `BackwardBasinSaturation`, hierarchical basin) and MCP forest dispatch.

use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::{
    past_forest_profile as core_past_forest_profile, try_prove_never_backward_basin,
    try_prove_never_cone_router, try_prove_never_hier_backward_basin,
    verify_hier_backward_basin_cert, HierBackwardBasinKind,
};
use blind_core::proof_cert::hier_past_lean4::emit_lean4_hier_backward_basin;
use blind_core::proof_cert::{
    export_lean4_call_infinite_ray as core_export_lean4_call_infinite_ray, export_lean4_theorem,
    verify_proof_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::past::inv_prog_concrete;
use blind_ir::CompactOp;
use serde_json::{json, Value};

use super::{find_program_field, in_degree_kind_str};
use crate::parse::{
    parse_flat_program_val, parse_limits_val, parse_limits_val_with_label, parse_nat_vec,
    parse_region_val,
};

const MAX_MCP_PREDS: usize = 256;

/// Combined MCP `blind_past_forest` report (profile + optional predecessors + optional Axiom 18 proof).
pub fn past_forest_mcp_report(req: &Value) -> Result<Value, String> {
    let prog = find_program_field(req)?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ops, raw_width, pid_str) = parse_flat_program_val(prog, width_opt, &lim)?;
    let stop_var = req
        .get("stop_variable")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let state_opt = match req.get("state") {
        Some(v) if !v.is_null() => Some(parse_nat_vec(v, "state")?),
        _ => None,
    };
    let init_opt = match req.get("initial") {
        Some(v) if !v.is_null() => Some(parse_nat_vec(v, "initial")?),
        _ => None,
    };
    let mut eff_width = raw_width;
    if pid_str.is_none() && width_opt.is_none() {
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

    let prof = core_past_forest_profile(&ops, eff_width, stop_var);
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
        let max_preds = req
            .get("max_preds")
            .and_then(Value::as_u64)
            .unwrap_or(64)
            .min(MAX_MCP_PREDS as u64) as usize;
        let info = inv_prog_concrete(&ops, eff_width, &st, max_preds);
        let preds: Vec<Vec<String>> = info
            .predecessors
            .iter()
            .map(|p| p.iter().map(Nat::to_decimal_string).collect())
            .collect();
        json!({
            "state": st.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "in_degree_kind": in_degree_kind_str(info.kind),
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
        let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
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

struct FlatProveArgs {
    ops: Vec<CompactOp>,
    eff_width: usize,
    pid_str: Option<String>,
    init: Vec<Nat>,
    stop_var: usize,
    emit_lean4: bool,
    emit_smt2: bool,
}

fn parse_flat_prove_args(req: &Value) -> Result<FlatProveArgs, String> {
    let prog = find_program_field(req)?;
    let iv = req
        .get("initial")
        .ok_or_else(|| "missing required field 'initial'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let stop_var = req
        .get("stop_variable")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ops, raw_width, pid_str) = parse_flat_program_val(prog, width_opt, &lim)?;
    let mut init = parse_nat_vec(iv, "initial")?;
    let eff_width = if width_opt.is_none() && pid_str.is_none() {
        raw_width.max(init.len())
    } else {
        raw_width
    };
    if init.len() > eff_width {
        return Err(format!(
            "initial length {} exceeds program width {eff_width}",
            init.len()
        ));
    }
    init.resize(eff_width, Nat::ZERO);
    if eff_width == 0 || stop_var >= eff_width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {eff_width}"
        ));
    }
    Ok(FlatProveArgs {
        ops,
        eff_width,
        pid_str,
        init,
        stop_var,
        emit_lean4,
        emit_smt2,
    })
}

/// Axiom 18 (`BackwardBasinSaturation`) non-termination prover with optional Lean 4 / SMT2.
pub fn backward_basin_prove_report(req: &Value) -> Result<Value, String> {
    let FlatProveArgs {
        ops,
        eff_width,
        pid_str,
        init,
        stop_var,
        emit_lean4,
        emit_smt2,
    } = parse_flat_prove_args(req)?;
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
        Ok(json!({
            "proven": true,
            "axiom": "BackwardBasinSaturation",
            "pid": pid_str,
            "width": eff_width,
            "stop_variable": stop_var,
            "layers": bb.layers,
            "cone_count": bb.cones.len(),
            "certificate": cert,
            "lean4": lean4,
            "smt2": smt2,
        }))
    } else {
        Ok(json!({
            "proven": false,
            "axiom": Value::Null,
            "pid": pid_str,
            "width": eff_width,
            "stop_variable": stop_var,
            "layers": 0usize,
            "cone_count": 0usize,
            "certificate": Value::Null,
            "lean4": Value::Null,
            "smt2": Value::Null,
        }))
    }
}

/// Axiom 17 (`ConeRouterLock`) non-termination prover with optional Lean 4 / SMT2.
pub fn cone_router_prove_report(req: &Value) -> Result<Value, String> {
    let FlatProveArgs {
        ops,
        eff_width,
        pid_str,
        init,
        stop_var,
        emit_lean4,
        emit_smt2,
    } = parse_flat_prove_args(req)?;
    if let Some(cr) = try_prove_never_cone_router(&ops, eff_width, &init, stop_var) {
        let cert = ProofCertificate {
            pid: pid_str.clone(),
            width: eff_width,
            stop_var,
            initial: init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom: ProofAxiom::ConeRouterLock(cr.clone()),
        };
        verify_proof_certificate(&ops, eff_width, &init, &cert)
            .map_err(|e| format!("internal cone router verification failed: {e}"))?;
        let lean4 = emit_lean4.then(|| export_lean4_theorem(&ops, eff_width, &init, &cert));
        let smt2 = emit_smt2.then(|| export_smt2_theorem(&ops, eff_width, &init, &cert));
        Ok(json!({
            "proven": true,
            "axiom": "ConeRouterLock",
            "pid": pid_str,
            "width": eff_width,
            "stop_variable": stop_var,
            "cone_count": cr.cones.len(),
            "transient_steps": cr.transient_steps,
            "certificate": cert,
            "lean4": lean4,
            "smt2": smt2,
        }))
    } else {
        Ok(json!({
            "proven": false,
            "axiom": Value::Null,
            "pid": pid_str,
            "width": eff_width,
            "stop_variable": stop_var,
            "cone_count": 0usize,
            "transient_steps": 0u64,
            "certificate": Value::Null,
            "lean4": Value::Null,
            "smt2": Value::Null,
        }))
    }
}

/// Profile controlling output shape for `hier_backward_basin_prove_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HierBasinProfile {
    /// FFI schema: returns `null` if unproven; compact 6-field object if proven.
    Ffi,
    /// MCP schema: always returns full object including `pid`, `limits`, `depth`, `initial`, `certificate`.
    Mcp,
}

/// Hierarchical Axiom 18 non-termination prover for depth-1 `CALL` programs.
pub fn hier_backward_basin_prove_report(
    req: &Value,
    profile: HierBasinProfile,
) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let init_v = req
        .get("initial")
        .or_else(|| req.get("input"))
        .ok_or_else(|| "missing required field 'initial'".to_string())?;
    let stop_var = req
        .get("stop_variable")
        .or_else(|| req.get("stop_var"))
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let want_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let allow_obj_limits = matches!(profile, HierBasinProfile::Ffi);
    let (lim, lim_label) =
        parse_limits_val_with_label(req.get("limits"), Limits::default(), allow_obj_limits)?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let (ir, width, pid_opt) = parse_region_val(prog_v, width_opt, &lim)?;
    let pid_str = pid_opt.map(|p| p.to_decimal_string());
    let mut init = parse_nat_vec(init_v, "initial")?;
    if init.len() > width {
        return Err(format!(
            "initial length {} exceeds program width {width}",
            init.len()
        ));
    }
    init.resize(width, Nat::ZERO);
    if width == 0 || stop_var >= width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {width}"
        ));
    }

    let default_thm = match profile {
        HierBasinProfile::Ffi => "hier_basin_never_halts",
        HierBasinProfile::Mcp => "hier_basin_never_zero",
    };
    let theorem_name = req
        .get("theorem_name")
        .and_then(Value::as_str)
        .unwrap_or(default_thm);

    let Some(cert) = try_prove_never_hier_backward_basin(&ir, &init, stop_var) else {
        return Ok(match profile {
            HierBasinProfile::Ffi => Value::Null,
            HierBasinProfile::Mcp => json!({
                "proven": false,
                "pid": pid_str,
                "limits": lim_label,
                "width": width,
                "depth": ir.depth,
                "stop_variable": stop_var,
                "initial": init.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
                "path": Value::Null,
                "cone_count": 0usize,
                "certificate": Value::Null,
                "lean4": Value::Null,
            }),
        });
    };

    if matches!(profile, HierBasinProfile::Mcp)
        && !verify_hier_backward_basin_cert(&ir, &init, &cert)
    {
        return Err(
            "internal error: Hierarchical Axiom 18 micro-verifier rejected certificate".into(),
        );
    }

    let (path, cone_count) = match &cert.kind {
        HierBackwardBasinKind::StutteringFlatBasin { flat_cert, .. } => {
            ("StutteringFlatBasin", flat_cert.cones.len())
        }
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            ("DirectCallPreservingBasin", basin_cert.cones.len())
        }
    };
    let lean4_src = want_lean4
        .then(|| emit_lean4_hier_backward_basin(&ir, &init, &cert, theorem_name))
        .flatten();

    Ok(match profile {
        HierBasinProfile::Ffi => json!({
            "proven": true,
            "path": path,
            "stop_variable": cert.stop_var,
            "width": cert.width,
            "cone_count": cone_count,
            "lean4": lean4_src,
        }),
        HierBasinProfile::Mcp => json!({
            "proven": true,
            "pid": pid_str,
            "limits": lim_label,
            "width": width,
            "depth": ir.depth,
            "stop_variable": stop_var,
            "initial": init.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "path": path,
            "cone_count": cone_count,
            "certificate": cert,
            "lean4": lean4_src,
        }),
    })
}

/// Export a standalone Lean 4 proof certifying an infinite backward pre-image ray for a depth-1 `CALL` program.
pub fn export_lean4_call_infinite_ray(req: &Value) -> Result<Value, String> {
    let prog = find_program_field(req)?;
    let sv = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let lim = parse_limits_val(req.get("limits"), Limits::default())?;
    let theorem_name = match req.get("theorem_name") {
        None | Some(Value::Null) => "call_infinite_ray",
        Some(Value::String(s)) => s.as_str(),
        Some(_) => return Err("theorem_name must be a string".to_string()),
    };
    let (mut ir, eff_width, _pid_opt) = parse_region_val(prog, width_opt, &lim)?;
    let mut state = parse_nat_vec(sv, "state")?;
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
    let lean4 = core_export_lean4_call_infinite_ray(&ir, &state, theorem_name);
    Ok(json!({
        "certified": lean4.is_some(),
        "lean4": lean4,
        "theorem_name": theorem_name,
        "width": ir.width,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn export_lean4_call_infinite_ray_pid19_and_validation() {
        let rep = export_lean4_call_infinite_ray(&json!({
            "program": 19,
            "state": [0, 0],
        }))
        .unwrap();
        assert_eq!(rep["certified"], true);
        assert_eq!(rep["theorem_name"], "call_infinite_ray");
        assert_eq!(rep["width"], 2);
        assert!(rep["lean4"]
            .as_str()
            .unwrap()
            .contains("theorem call_infinite_ray"));

        let named = export_lean4_call_infinite_ray(&json!({
            "program": "19",
            "state": [0],
            "limits": "canonical",
            "theorem_name": "pid19_ray",
        }))
        .unwrap();
        assert_eq!(named["certified"], true);
        assert_eq!(named["theorem_name"], "pid19_ray");
        assert!(named["lean4"]
            .as_str()
            .unwrap()
            .contains("theorem pid19_ray"));

        let flat = export_lean4_call_infinite_ray(&json!({
            "program": 1,
            "state": [0],
            "limits": "l0",
        }))
        .unwrap();
        assert_eq!(flat["certified"], false);
        assert!(flat["lean4"].is_null());

        assert!(export_lean4_call_infinite_ray(&json!({
            "program": 19,
            "state": [0, 0, 0],
        }))
        .is_err());
    }
}
