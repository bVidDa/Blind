//! Wave 56 Blind Studio v3 Rust HTTP endpoints (`ui_studio.rs`).
//!
//! Serves static Studio v3 assets (`ui_studio.html`, `ui_studio.css`, `ui_studio.js`),
//! `GET /api/health`, and the 5 v1.9.0 JSON APIs (`POST /api/prime-sieve`, `/api/prove`,
//! `/api/its`, `/api/circuit`, `/api/ehrhart`) while leaving legacy `ui.rs` endpoints untouched.

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::circuit::{
    export_gf2_wide_circuit_lean4, synthesize_gf2_xor_v2, verify_gf2_circuit_wide, Gf2SynthOptions,
};
use blind_core::its::{verify_its_report, ItsCert, ItsSpec};
use blind_core::proof_cert::{
    export_lean4_region_theorem, export_smt2_region_theorem, prove_never_region_certificate,
    verify_proof_region_certificate, ProofCertificate,
};
use blind_core::Pool;
use serde_json::{json, Value};

use crate::mcp_v180::handle_ehrhart_hrep;
use crate::mcp_v190::{parse_pos_pid_field, prime_decompose_report, verify_multiloc_its_report};
use crate::mcp_v230::{past_age_report, phase_atlas_report};

pub(crate) const STUDIO_HTML: &str = include_str!("ui_studio.html");
pub(crate) const STUDIO_CSS: &str = include_str!("ui_studio.css");
pub(crate) const STUDIO_JS: &str = include_str!("ui_studio.js");

pub(crate) fn api_health() -> String {
    json!({
        "ok": true,
        "version": env!("CARGO_PKG_VERSION"),
        "backend": "rust-cli",
        "has_discover": false,
    })
    .to_string()
}

fn parse_body_obj(body: &[u8]) -> Result<Value, String> {
    let val: Value =
        serde_json::from_slice(body).map_err(|e| format!("invalid JSON request body: {e}"))?;
    if !val.is_object() {
        return Err("request body must be a JSON object".to_string());
    }
    Ok(val)
}

fn with_ok_true(mut val: Value) -> Result<String, String> {
    if let Value::Object(ref mut map) = val {
        map.insert("ok".to_string(), Value::Bool(true));
        Ok(val.to_string())
    } else {
        Err("internal error: expected JSON object response".to_string())
    }
}

pub(crate) fn api_prime_sieve(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let pid = parse_pos_pid_field(&req, "pid")?;
    let include_asymptotic = req
        .get("include_asymptotic")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let rep = prime_decompose_report(&pid, include_asymptotic)?;
    with_ok_true(rep)
}

fn axiom_name(cert: &ProofCertificate) -> String {
    let Ok(val) = serde_json::to_value(&cert.axiom) else {
        return "ProofCertificate".to_string();
    };
    match val {
        Value::String(s) => s,
        Value::Object(map) => map
            .keys()
            .next()
            .cloned()
            .unwrap_or_else(|| "ProofCertificate".to_string()),
        _ => "ProofCertificate".to_string(),
    }
}

pub(crate) fn api_prove(pool: &mut Pool, body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let pid = parse_pos_pid_field(&req, "pid")?;
    let mode = req
        .get("mode")
        .and_then(Value::as_str)
        .unwrap_or("l0")
        .trim()
        .to_ascii_lowercase();
    let lim = match mode.as_str() {
        "l0" => Limits::l0(),
        "d0" => Limits::d0(),
        "full" => Limits::default(),
        other => {
            return Err(format!(
                "unknown mode {other:?}; expected 'l0', 'd0', or 'full'"
            ))
        }
    };
    let sv = req
        .get("stop_variable")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required nonnegative integer field 'stop_variable'".to_string())?
        as usize;
    let init_arr = req
        .get("initial")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'initial'".to_string())?;
    let mut init = Vec::with_capacity(init_arr.len());
    for (i, el) in init_arr.iter().enumerate() {
        let n = match el {
            Value::Number(num) => Nat::from_u64(
                num.as_u64()
                    .ok_or_else(|| format!("initial[{i}] must be a nonnegative integer"))?,
            ),
            Value::String(s) => Nat::from_decimal_str(s.trim())?,
            _ => return Err(format!("initial[{i}] must be a nonnegative integer")),
        };
        init.push(n);
    }
    let want_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let want_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);

    let ir = pool.analyze(&pid, &lim, None).map_err(|e| e.to_string())?;
    if sv >= ir.width {
        return Err(format!(
            "stop_variable {sv} out of range for width {}",
            ir.width
        ));
    }
    if init.len() > ir.width {
        return Err(format!(
            "initial length {} exceeds width {}",
            init.len(),
            ir.width
        ));
    }
    init.resize(ir.width, Nat::ZERO);

    let Some(cert) = prove_never_region_certificate(&ir, &init, sv, Some(&pid)) else {
        return Ok(json!({
            "ok": true,
            "proven": false,
            "pid": pid.to_decimal_string(),
            "mode": mode,
            "reason": "no exact Never-Stop certificate found (program may halt or remain open)",
            "certificate": Value::Null,
            "smt2": Value::Null,
            "lean4": Value::Null,
        })
        .to_string());
    };
    verify_proof_region_certificate(&ir, &init, &cert).map_err(|e| e.to_string())?;
    let smt2 = if want_smt2 {
        Some(export_smt2_region_theorem(&ir, &init, &cert))
    } else {
        None
    };
    let lean4 = if want_lean4 {
        Some(export_lean4_region_theorem(&ir, &init, &cert))
    } else {
        None
    };
    let ax = axiom_name(&cert);
    Ok(json!({
        "ok": true,
        "proven": true,
        "pid": pid.to_decimal_string(),
        "mode": mode,
        "axiom": ax,
        "summary": format!("Micro-verified {ax} invariant for x[{sv}] > 0 (width={}, depth={})", ir.width, ir.depth),
        "certificate": cert,
        "smt2": smt2,
        "lean4": lean4,
    })
    .to_string())
}

fn its_cert_engine(cert: &ItsCert) -> &'static str {
    match cert {
        ItsCert::Octagon { .. } => "octagon",
        ItsCert::FarkasPolyhedron { .. } => "farkas_polyhedron",
        ItsCert::ModularInvariant { .. } => "modular_invariant",
        ItsCert::RankingTermination { .. } => "ranking_termination",
        ItsCert::FiniteStepTermination { .. } => "finite_step_termination",
    }
}

fn is_multiloc_json(v: &Value) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if obj
        .get("its")
        .and_then(Value::as_object)
        .is_some_and(|inner| inner.contains_key("num_locs"))
    {
        return true;
    }
    obj.contains_key("num_locs")
}

pub(crate) fn api_its(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let want_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let want_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let spec_val = match req.get("spec") {
        Some(Value::String(s)) => {
            serde_json::from_str::<Value>(s).map_err(|e| format!("invalid spec JSON: {e}"))?
        }
        Some(v @ Value::Object(_)) => v.clone(),
        None if req.get("its").is_some()
            || req.get("num_locs").is_some()
            || req.get("vars").is_some() =>
        {
            req.clone()
        }
        _ => return Err("missing required object field 'spec'".to_string()),
    };

    if is_multiloc_json(&spec_val) {
        let mut rep = verify_multiloc_its_report(spec_val, want_smt2, want_lean4)?;
        if let Value::Object(ref mut map) = rep {
            let status = map
                .get("status")
                .and_then(Value::as_str)
                .unwrap_or("unknown")
                .to_string();
            let axiom = map
                .get("axiom")
                .and_then(Value::as_str)
                .unwrap_or("none")
                .to_string();
            map.insert(
                "summary".to_string(),
                Value::String(format!("MultiLocIts verdict: {status} ({axiom})")),
            );
        }
        return with_ok_true(rep);
    }

    let spec: ItsSpec =
        serde_json::from_value(spec_val).map_err(|e| format!("invalid ITS spec JSON: {e}"))?;
    let report = verify_its_report(&spec, want_smt2, want_lean4)?;
    let axiom = report.certificate.as_ref().map(its_cert_engine);
    Ok(json!({
        "ok": true,
        "status": report.status,
        "axiom": axiom,
        "summary": format!("NondetIts verdict: {}", report.status),
        "certificate": report.certificate,
        "counterexample": report.counterexample,
        "reason": report.reason,
        "smt2": report.smt2,
        "lean4": report.lean4,
    })
    .to_string())
}

pub(crate) fn api_circuit(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let mat_arr = req
        .get("matrix")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required 2D array field 'matrix'".to_string())?;
    let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(mat_arr.len());
    let mut cols: Option<usize> = None;
    for (r, row_val) in mat_arr.iter().enumerate() {
        let row = row_val
            .as_array()
            .ok_or_else(|| format!("matrix[{r}] must be an array"))?;
        match cols {
            None => {
                if row.len() > 128 {
                    return Err(format!(
                        "gf2_xor supports at most 128 columns (got {})",
                        row.len()
                    ));
                }
                cols = Some(row.len());
            }
            Some(c) if row.len() != c => {
                return Err(format!(
                    "matrix row {r} has len {}, expected {c}",
                    row.len()
                ));
            }
            _ => {}
        }
        let mut out_row = Vec::with_capacity(row.len());
        for (c, el) in row.iter().enumerate() {
            let bit = el
                .as_i64()
                .ok_or_else(|| format!("matrix[{r}][{c}] must be 0 or 1"))?;
            if bit != 0 && bit != 1 {
                return Err(format!("matrix[{r}][{c}] = {bit} is not in GF(2)"));
            }
            out_row.push(bit as u8);
        }
        matrix.push(out_row);
    }

    let max_depth = match req.get("max_depth") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_depth must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let num_trials = match req.get("num_trials") {
        None | Some(Value::Null) => None,
        Some(v) => {
            let t = v
                .as_u64()
                .filter(|&x| x >= 1)
                .ok_or_else(|| "num_trials must be >= 1".to_string())?;
            Some(t.min(64) as usize)
        }
    };
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);

    let mut opts = Gf2SynthOptions {
        max_depth,
        ..Gf2SynthOptions::default()
    };
    if let Some(t) = num_trials {
        opts.num_trials = t;
    }
    let circuit = synthesize_gf2_xor_v2(&matrix, opts);
    verify_gf2_circuit_wide(&matrix, &circuit)
        .map_err(|e| format!("GF(2) verification failed: {e}"))?;
    let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&matrix, &circuit));
    Ok(json!({
        "ok": true,
        "rows": circuit.rows,
        "cols": circuit.cols,
        "op_count": circuit.xor_count,
        "depth": circuit.max_depth(),
        "proved_optimal": circuit.proved_optimal,
        "verified": true,
        "ops": circuit.ops,
        "outputs": circuit.output_map,
        "lean4": lean4,
    })
    .to_string())
}

pub(crate) fn api_ehrhart(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let rep = handle_ehrhart_hrep(&req)?;
    with_ok_true(rep)
}

pub(crate) fn api_past_age(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let rep = past_age_report(&req)?;
    with_ok_true(rep)
}

pub(crate) fn api_phase_atlas(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let rep = phase_atlas_report(&req)?;
    with_ok_true(rep)
}
