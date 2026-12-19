//! Verification & exact decision PyO3 bindings:
//! `decide_skolem_lrs`, `verify_multiloc_its`.

use blind_core::its::{
    verify_multiloc_its as core_verify_multiloc_its, MultiLocCert, MultiLocSpec, MultiLocVerdict,
};
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs as core_decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind,
    SkolemVerdict,
};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyDict, PyString};
use serde_json::{json, Map, Value};

use crate::py_util::{extract_i64_vec, json_dumps_fn, value_to_py};

fn run_skolem_report(
    coeffs: &[i64],
    init: &[i64],
    horizon: Option<usize>,
    emit_smt2: bool,
) -> Result<Value, String> {
    let k = coeffs.len();
    if k == 0 || k > 12 || init.len() != k {
        return Err(format!(
            "invalid LRS dimensions: order={k}, init_len={} (expected 1..=12 and equal lengths)",
            init.len()
        ));
    }
    let report = core_decide_skolem_lrs(coeffs, init, horizon);
    let verified = verify_skolem_verdict(coeffs, init, &report).is_ok();
    let smt2_out = if emit_smt2 {
        report.smt2_certificate.clone()
    } else {
        None
    };
    let resp = match report.verdict {
        SkolemVerdict::ZeroFound { index } => json!({
            "order": report.order,
            "verdict": "ZeroFound",
            "zero_index": index,
            "proof_kind": Value::Null,
            "proof_meta": Value::Null,
            "cutoff_n": Value::Null,
            "checked_horizon": Value::Null,
            "details": Value::Null,
            "verified": verified,
            "smt2": smt2_out,
        }),
        SkolemVerdict::NeverZero {
            method,
            cutoff_n,
            details,
        } => {
            let (kind, meta) = match method {
                SkolemProofKind::PositiveSemigroup => ("PositiveSemigroup", json!({})),
                SkolemProofKind::CyclotomicPeriodic { period } => {
                    ("CyclotomicPeriodic", json!({ "period": period }))
                }
                SkolemProofKind::CyclotomicQuasiPoly { period, degree } => (
                    "CyclotomicQuasiPoly",
                    json!({ "period": period, "degree": degree }),
                ),
                SkolemProofKind::RealDominantRoot {
                    bound_n,
                    root_interval_lo,
                    root_interval_hi,
                } => (
                    "RealDominantRoot",
                    json!({
                        "bound_n": bound_n,
                        "root_interval_lo": root_interval_lo,
                        "root_interval_hi": root_interval_hi,
                    }),
                ),
                SkolemProofKind::ModularNonZero { modulus, period } => (
                    "ModularNonZero",
                    json!({ "modulus": modulus, "period": period }),
                ),
                SkolemProofKind::ComplexConjugateDominant { bound_n } => {
                    ("ComplexConjugateDominant", json!({ "bound_n": bound_n }))
                }
            };
            json!({
                "order": report.order,
                "verdict": "NeverZero",
                "zero_index": Value::Null,
                "proof_kind": kind,
                "proof_meta": meta,
                "cutoff_n": cutoff_n,
                "checked_horizon": Value::Null,
                "details": details,
                "verified": verified,
                "smt2": smt2_out,
            })
        }
        SkolemVerdict::UndecidedUpTo {
            checked_horizon,
            reason,
        } => json!({
            "order": report.order,
            "verdict": "UndecidedUpTo",
            "zero_index": Value::Null,
            "proof_kind": Value::Null,
            "proof_meta": Value::Null,
            "cutoff_n": Value::Null,
            "checked_horizon": checked_horizon,
            "details": reason,
            "verified": verified,
            "smt2": smt2_out,
        }),
    };
    Ok(resp)
}

fn normalize_multiloc_mode(mode: Value) -> Value {
    match mode {
        Value::String(s) if s.eq_ignore_ascii_case("termination") => {
            json!({ "kind": "termination" })
        }
        Value::Object(mut obj) => {
            if obj.contains_key("kind") {
                return Value::Object(obj);
            }
            if let Some(Value::Object(mut inner)) =
                obj.remove("Safety").or_else(|| obj.remove("safety"))
            {
                inner.insert("kind".to_string(), Value::String("safety".to_string()));
                return Value::Object(inner);
            }
            Value::Object(obj)
        }
        other => other,
    }
}

fn parse_multiloc_spec_value(raw: &str) -> Result<MultiLocSpec, String> {
    let mut val: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid MultiLocSpec JSON: {e}"))?;
    if let Value::Object(ref mut root) = val {
        if !root.contains_key("its") && root.contains_key("num_locs") {
            let mut its_obj = Map::new();
            for k in [
                "num_locs",
                "num_vars",
                "init_loc",
                "init_constraints",
                "rules",
            ] {
                if let Some(v) = root.remove(k) {
                    its_obj.insert(k.to_string(), v);
                }
            }
            let mode = root
                .remove("mode")
                .or_else(|| root.remove("query"))
                .unwrap_or_else(|| json!({ "kind": "termination" }));
            let mut wrapped = Map::new();
            wrapped.insert("its".to_string(), Value::Object(its_obj));
            wrapped.insert("mode".to_string(), normalize_multiloc_mode(mode));
            val = Value::Object(wrapped);
        } else if let Some(mode) = root.remove("mode") {
            root.insert("mode".to_string(), normalize_multiloc_mode(mode));
        }
    }
    let spec: MultiLocSpec =
        serde_json::from_value(val).map_err(|e| format!("invalid MultiLocSpec JSON: {e}"))?;
    spec.validate()?;
    Ok(spec)
}

fn multiloc_cert_engine(cert: &MultiLocCert) -> &'static str {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { .. } => "per_loc_farkas_polyhedron",
        MultiLocCert::PerLocOctagon { .. } => "per_loc_octagon",
        MultiLocCert::PerLocModular { .. } => "per_loc_modular",
        MultiLocCert::PerLocRanking { .. } => "per_loc_ranking",
        MultiLocCert::FinitePathTermination { .. } => "finite_path_termination",
    }
}

fn extract_spec_json(py: Python<'_>, spec: &Bound<'_, PyAny>) -> PyResult<String> {
    if spec.is_instance_of::<PyString>() {
        spec.extract::<String>()
    } else if spec.is_instance_of::<PyDict>() {
        json_dumps_fn(py)?
            .bind(py)
            .call1((spec,))?
            .extract::<String>()
    } else {
        Err(PyTypeError::new_err("spec must be a dict or JSON string"))
    }
}

/// Certified zero-float Skolem & Positivity solver for signed Linear Recurrence Sequences (LRS).
#[pyfunction]
#[pyo3(signature = (coeffs, init, *, horizon=None, smt2=false))]
pub(crate) fn decide_skolem_lrs(
    py: Python<'_>,
    coeffs: &Bound<'_, PyAny>,
    init: &Bound<'_, PyAny>,
    horizon: Option<&Bound<'_, PyAny>>,
    smt2: bool,
) -> PyResult<Py<PyAny>> {
    let c_vec = extract_i64_vec(coeffs, "coeffs")?;
    let i_vec = extract_i64_vec(init, "init")?;
    let hor = match horizon.filter(|h| !h.is_none()) {
        Some(h) => {
            if h.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err("horizon must be an integer or None"));
            }
            let v: i64 = h
                .extract()
                .map_err(|_| PyTypeError::new_err("horizon must be an integer or None"))?;
            if v < 0 {
                return Err(PyValueError::new_err("horizon must be >= 0"));
            }
            Some(v as usize)
        }
        None => None,
    };

    let report = py
        .allow_threads(|| run_skolem_report(&c_vec, &i_vec, hor, smt2))
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &report)
}

/// Verify a multi-location Integer Transition System (`MultiLocIts`) for Safety or Termination.
#[pyfunction]
#[pyo3(signature = (spec, smt2=false, lean4=false))]
pub(crate) fn verify_multiloc_its(
    py: Python<'_>,
    spec: &Bound<'_, PyAny>,
    smt2: bool,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let raw_json = extract_spec_json(py, spec)?;
    let parsed = parse_multiloc_spec_value(&raw_json).map_err(PyValueError::new_err)?;
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let report = core_verify_multiloc_its(&parsed, smt2, lean4);
            let verdict_val = serde_json::to_value(&report.verdict)
                .map_err(|e| format!("serialize error: {e}"))?;
            let (status, axiom, certificate, counterexample) = match &report.verdict {
                MultiLocVerdict::Safe(cert) => (
                    "safe",
                    Some(multiloc_cert_engine(cert)),
                    Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
                    None,
                ),
                MultiLocVerdict::Terminating(cert) => (
                    "terminating",
                    Some(multiloc_cert_engine(cert)),
                    Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
                    None,
                ),
                MultiLocVerdict::Counterexample { trace, rule_names } => (
                    "counterexample",
                    None,
                    None,
                    Some(json!({ "trace": trace, "rule_names": rule_names })),
                ),
                MultiLocVerdict::Unknown => ("unknown", None, None, None),
            };
            Ok(json!({
                "status": status,
                "axiom": axiom,
                "verdict": verdict_val,
                "certificate": certificate,
                "counterexample": counterexample,
                "smt2": report.smt2,
                "lean4": report.lean4,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
