//! Blind Studio v3/v4.3 Rust HTTP endpoints (`ui_studio.rs`) delegating to `blind-dispatch`.
//!
//! Serves static Studio assets (`ui_studio.html`, `ui_studio.css`, `ui_studio.js`),
//! `GET /api/health`, and `POST /api/prime-sieve`, `/api/prove`, `/api/its`,
//! `/api/circuit`, `/api/ehrhart`, `/api/past_age`, `/api/phase_atlas`.

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::its::{verify_its_report, ItsSpec};
use blind_core::proof_cert::{
    export_lean4_region_theorem, export_smt2_region_theorem, prove_never_region_certificate,
    verify_proof_region_certificate, ProofCertificate,
};
use blind_core::Pool;
use blind_dispatch::circuit::{synthesize_gf2_xor_v2_json, Gf2V2Profile};
use blind_dispatch::ehrhart::{ehrhart_hrep_report, EhrhartProfile};
use blind_dispatch::parse::parse_pos_pid_field;
use blind_dispatch::past::{past_age_report, PastAgeProfile};
use blind_dispatch::phase_atlas::{phase_atlas_report, PhaseAtlasProfile};
use blind_dispatch::prime::prime_decompose_report;
use blind_dispatch::verify::{its_cert_engine, verify_multiloc_its_value};
use serde_json::{json, Value};

use crate::ui_common::{parse_body_obj, with_ok_true};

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

pub(crate) fn api_prime_sieve(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(prime_decompose_report(&req)?)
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
    let smt2 = want_smt2.then(|| export_smt2_region_theorem(&ir, &init, &cert));
    let lean4 = want_lean4.then(|| export_lean4_region_theorem(&ir, &init, &cert));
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
        let mut rep = verify_multiloc_its_value(spec_val, want_smt2, want_lean4)?;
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
    synthesize_gf2_xor_v2_json(&req, Gf2V2Profile::studio())
}

pub(crate) fn api_ehrhart(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(ehrhart_hrep_report(&req, EhrhartProfile::mcp())?)
}

pub(crate) fn api_past_age(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(past_age_report(&req, PastAgeProfile::detailed())?)
}

pub(crate) fn api_phase_atlas(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(phase_atlas_report(&req, PhaseAtlasProfile::DetailedText)?)
}
