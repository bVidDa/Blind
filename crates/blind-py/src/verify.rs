//! Verification & exact decision PyO3 bindings:
//! `verify_qdq_int8`, `decide_skolem_lrs`, `ehrhart_hrep`, `verify_multiloc_its`, `decide_bb_tm`.

use blind_bb::decide_bb_tm as core_decide_bb_tm;
use blind_bigint::SignedInt;
use blind_core::d0::qdq_int8::{
    export_qdq_smt2, verify_qdq_int8 as core_verify_qdq_int8, QdqLayer, QdqLinearClause,
    QdqNetwork, QdqUnsafeProperty, QdqVerdict, INT8_CLAMP_MAX, INT8_CLAMP_MIN,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::its::{
    verify_multiloc_its as core_verify_multiloc_its, MultiLocCert, MultiLocSpec, MultiLocVerdict,
};
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs as core_decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind,
    SkolemVerdict,
};
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, parse_signed_decimal, HPolytope,
};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyDict, PyInt, PyString};
use serde_json::{json, Map, Value};

use crate::py_util::{extract_i64_vec, json_dumps_fn, value_to_py};

fn parse_i64_slice_val(v: &Value, ctx: &str) -> Result<Vec<i64>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array of integers"))?;
    arr.iter()
        .enumerate()
        .map(|(i, x)| {
            x.as_i64()
                .ok_or_else(|| format!("{ctx}[{i}] must be a signed 64-bit integer"))
        })
        .collect()
}

fn parse_qdq_layer_val(v: &Value, idx: usize) -> Result<QdqLayer, String> {
    let w_arr = v
        .get("weights")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("layers[{idx}].weights must be a 2D integer array"))?;
    let mut weights = Vec::with_capacity(w_arr.len());
    for (r, row) in w_arr.iter().enumerate() {
        weights.push(parse_i64_slice_val(
            row,
            &format!("layers[{idx}].weights[{r}]"),
        )?);
    }
    let bias = parse_i64_slice_val(
        v.get("bias")
            .ok_or_else(|| format!("layers[{idx}] missing 'bias'"))?,
        &format!("layers[{idx}].bias"),
    )?;
    let shift = v.get("shift").and_then(Value::as_u64).unwrap_or(0);
    if shift > u64::from(u32::MAX) {
        return Err(format!("layers[{idx}].shift exceeds u32"));
    }
    let round_half_up = v
        .get("round_half_up")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let apply_relu = v
        .get("apply_relu")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let clamp_min = v
        .get("clamp_min")
        .and_then(Value::as_i64)
        .unwrap_or(INT8_CLAMP_MIN);
    let clamp_max = v
        .get("clamp_max")
        .and_then(Value::as_i64)
        .unwrap_or(INT8_CLAMP_MAX);
    Ok(QdqLayer::new(
        weights,
        bias,
        shift as u32,
        round_half_up,
        apply_relu,
        clamp_min,
        clamp_max,
    ))
}

fn parse_qdq_spec(raw: &str) -> Result<(QdqNetwork, QdqUnsafeProperty), String> {
    let root: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid QDQ spec JSON: {e}"))?;
    let net_src = root.get("network").unwrap_or(&root);
    let bounds_arr = net_src
        .get("input_bounds")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'input_bounds'".to_string())?;
    let mut input_bounds = Vec::with_capacity(bounds_arr.len());
    for (i, pair) in bounds_arr.iter().enumerate() {
        let p = pair
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("input_bounds[{i}] must be [lo, hi]"))?;
        let lo = p[0]
            .as_i64()
            .ok_or_else(|| format!("input_bounds[{i}][0] must be i64"))?;
        let hi = p[1]
            .as_i64()
            .ok_or_else(|| format!("input_bounds[{i}][1] must be i64"))?;
        input_bounds.push((lo, hi));
    }
    let layers_arr = net_src
        .get("layers")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'layers'".to_string())?;
    let mut layers = Vec::with_capacity(layers_arr.len());
    for (idx, lv) in layers_arr.iter().enumerate() {
        layers.push(parse_qdq_layer_val(lv, idx)?);
    }
    let net = QdqNetwork {
        input_bounds,
        layers,
    };
    net.validate()?;

    let clauses_arr = root
        .get("unsafe_property")
        .and_then(|p| p.get("clauses"))
        .or_else(|| root.get("clauses"))
        .and_then(Value::as_array)
        .ok_or_else(|| {
            "missing required field 'unsafe_property.clauses' or 'clauses'".to_string()
        })?;
    let mut clauses = Vec::with_capacity(clauses_arr.len());
    for (idx, cv) in clauses_arr.iter().enumerate() {
        let coeffs = parse_i64_slice_val(
            cv.get("coeffs")
                .ok_or_else(|| format!("clauses[{idx}] missing 'coeffs'"))?,
            &format!("clauses[{idx}].coeffs"),
        )?;
        let rhs = cv
            .get("rhs")
            .and_then(Value::as_i64)
            .ok_or_else(|| format!("clauses[{idx}].rhs must be i64"))?;
        clauses.push(QdqLinearClause { coeffs, rhs });
    }
    let unsafe_prop = QdqUnsafeProperty { clauses };
    if unsafe_prop.clauses.is_empty() {
        return Err("unsafe_property must contain at least one clause".to_string());
    }
    let out_dim = net.output_dim();
    for (idx, c) in unsafe_prop.clauses.iter().enumerate() {
        if c.coeffs.len() != out_dim {
            return Err(format!(
                "clause {idx} coeffs len {} != network output_dim {out_dim}",
                c.coeffs.len()
            ));
        }
    }
    Ok((net, unsafe_prop))
}

fn run_qdq_report(
    raw: &str,
    max_splits: usize,
    emit_smt2: bool,
    emit_lean4: bool,
) -> Result<Value, String> {
    if max_splits == 0 {
        return Err("max_splits must be >= 1".to_string());
    }
    let (net, unsafe_prop) = parse_qdq_spec(raw)?;
    let verdict = core_verify_qdq_int8(&net, &unsafe_prop, max_splits);
    let mut resp = match verdict {
        QdqVerdict::Safe {
            visited_regions,
            proved_by_intervals,
            smt2,
        } => json!({
            "verdict": "Safe",
            "visited_regions": visited_regions,
            "proved_by_intervals": proved_by_intervals,
            "counterexample": Value::Null,
            "smt2": if emit_smt2 { smt2.or_else(|| Some(export_qdq_smt2(&net, &unsafe_prop))) } else { None },
        }),
        QdqVerdict::Counterexample { input, output } => json!({
            "verdict": "Counterexample",
            "visited_regions": 1usize,
            "proved_by_intervals": false,
            "counterexample": { "input": input, "output": output },
            "smt2": if emit_smt2 { Some(export_qdq_smt2(&net, &unsafe_prop)) } else { None },
        }),
        QdqVerdict::Unknown { visited_regions } => json!({
            "verdict": "Unknown",
            "visited_regions": visited_regions,
            "proved_by_intervals": false,
            "counterexample": Value::Null,
            "smt2": if emit_smt2 { Some(export_qdq_smt2(&net, &unsafe_prop)) } else { None },
        }),
    };
    if emit_lean4 {
        let lean_val = match export_qdq_lean4(&net, &unsafe_prop, max_splits) {
            Some(src) => Value::String(src),
            None => Value::Null,
        };
        if let Value::Object(ref mut map) = resp {
            map.insert("lean4".to_string(), lean_val);
        }
    }
    Ok(resp)
}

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

fn py_to_signed(obj: &Bound<'_, PyAny>, ctx: &str) -> PyResult<SignedInt> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{ctx} must be an integer")));
    }
    if let Ok(v) = obj.extract::<i64>() {
        return Ok(SignedInt::from_i64(v));
    }
    if let Ok(v) = obj.extract::<i128>() {
        return Ok(SignedInt::from_i128(v));
    }
    if obj.is_instance_of::<PyInt>() {
        let s: String = obj.str()?.extract()?;
        return parse_signed_decimal(&s).map_err(PyValueError::new_err);
    }
    Err(PyTypeError::new_err(format!("{ctx} must be an integer")))
}

fn py_to_signed_vec(obj: &Bound<'_, PyAny>, ctx: &str) -> PyResult<Vec<SignedInt>> {
    let mut out = Vec::new();
    for (idx, item) in obj.try_iter()?.enumerate() {
        out.push(py_to_signed(&item?, &format!("{ctx}[{idx}]"))?);
    }
    Ok(out)
}

fn py_to_signed_mat(obj: &Bound<'_, PyAny>, ctx: &str) -> PyResult<Vec<Vec<SignedInt>>> {
    let mut mat = Vec::new();
    for (r, row_res) in obj.try_iter()?.enumerate() {
        mat.push(py_to_signed_vec(&row_res?, &format!("{ctx}[{r}]"))?);
    }
    Ok(mat)
}

fn extract_pos_usize(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Option<usize>> {
    let Some(v) = obj.filter(|x| !x.is_none()) else {
        return Ok(None);
    };
    if v.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be an integer")));
    }
    let n: i64 = v
        .extract()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be an integer")))?;
    if n < 1 {
        return Err(PyValueError::new_err(format!("{name} must be >= 1")));
    }
    Ok(Some(n as usize))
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

/// Exact zero-float signed INT8 QDQ multi-layer neural network verifier.
#[pyfunction]
#[pyo3(signature = (spec, *, max_splits=256, smt2=false, lean4=false))]
pub(crate) fn verify_qdq_int8(
    py: Python<'_>,
    spec: &Bound<'_, PyAny>,
    max_splits: usize,
    smt2: bool,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let raw_json = extract_spec_json(py, spec)?;
    let report = py
        .allow_threads(|| run_qdq_report(&raw_json, max_splits, smt2, lean4))
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &report)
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

/// Exact zero-float H-representation Ehrhart polynomial / quasi-polynomial engine.
#[pyfunction]
#[pyo3(signature = (*, a=None, b=None, eq_a=None, eq_b=None, normaliz_in=None, birkhoff_n=None, magic_n=None, eval_r=None))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn ehrhart_hrep(
    py: Python<'_>,
    a: Option<&Bound<'_, PyAny>>,
    b: Option<&Bound<'_, PyAny>>,
    eq_a: Option<&Bound<'_, PyAny>>,
    eq_b: Option<&Bound<'_, PyAny>>,
    normaliz_in: Option<&str>,
    birkhoff_n: Option<&Bound<'_, PyAny>>,
    magic_n: Option<&Bound<'_, PyAny>>,
    eval_r: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let has_raw = a.is_some_and(|x| !x.is_none())
        || b.is_some_and(|x| !x.is_none())
        || eq_a.is_some_and(|x| !x.is_none())
        || eq_b.is_some_and(|x| !x.is_none());
    let bn = extract_pos_usize(birkhoff_n, "birkhoff_n")?;
    let mn = extract_pos_usize(magic_n, "magic_n")?;
    let mode_count = usize::from(has_raw)
        + usize::from(normaliz_in.is_some())
        + usize::from(bn.is_some())
        + usize::from(mn.is_some());
    if mode_count != 1 {
        return Err(PyValueError::new_err(
            "specify exactly one of (a/b/eq_a/eq_b), normaliz_in, birkhoff_n, or magic_n",
        ));
    }

    let eval_nat = match eval_r.filter(|x| !x.is_none()) {
        Some(r_obj) => Some(crate::py_to_nat(r_obj, true, "eval_r must be >= 0")?),
        None => None,
    };

    let hpoly = if let Some(n) = bn {
        birkhoff_polytope(n)
    } else if let Some(n) = mn {
        magic_square_polytope(n)
    } else if let Some(norm_src) = normaliz_in {
        parse_normaliz(norm_src).map_err(PyValueError::new_err)?
    } else {
        let ineq_a = match a.filter(|x| !x.is_none()) {
            Some(v) => py_to_signed_mat(v, "a")?,
            None => Vec::new(),
        };
        let ineq_b = match b.filter(|x| !x.is_none()) {
            Some(v) => py_to_signed_vec(v, "b")?,
            None => Vec::new(),
        };
        let eq_mat = match eq_a.filter(|x| !x.is_none()) {
            Some(v) => py_to_signed_mat(v, "eq_a")?,
            None => Vec::new(),
        };
        let eq_rhs = match eq_b.filter(|x| !x.is_none()) {
            Some(v) => py_to_signed_vec(v, "eq_b")?,
            None => Vec::new(),
        };
        let ambient_dim = ineq_a
            .first()
            .or_else(|| eq_mat.first())
            .map_or(0, Vec::len);
        if ambient_dim == 0 {
            return Err(PyValueError::new_err(
                "H-representation must contain at least one constraint with dim >= 1",
            ));
        }
        HPolytope {
            ambient_dim,
            ineq_a,
            ineq_b,
            eq_a: eq_mat,
            eq_b: eq_rhs,
        }
    };

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let report = compute_ehrhart_hrep(&hpoly)?;
            let coeffs: Vec<Vec<String>> = report
                .poly
                .constituents
                .iter()
                .map(|c| c.iter().map(ToString::to_string).collect())
                .collect();
            let mut out = json!({
                "dim": report.intrinsic_dim,
                "period": report.poly.period,
                "coeffs": coeffs,
                "volume": report.volume.to_string(),
                "orbits": report.orbit_count,
                "unimodular_cones": report.total_unimodular_cones,
                "reciprocity_ok": report.reciprocity.verified,
            });
            if let Some(ref r) = eval_nat {
                let ev = eval_ehrhart_at(&report.poly, r)?;
                if let Value::Object(ref mut map) = out {
                    map.insert(
                        "eval_value".to_string(),
                        Value::String(ev.to_decimal_string()),
                    );
                }
            }
            Ok(out)
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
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

/// Decide a standard `bbchallenge` Turing machine with exact cycle/CTL deciders & Lean 4.36.0 proofs.
#[pyfunction]
#[pyo3(signature = (tm_str, max_steps=10000, emit_lean4=true))]
pub(crate) fn decide_bb_tm(
    py: Python<'_>,
    tm_str: &str,
    max_steps: u64,
    emit_lean4: bool,
) -> PyResult<Py<PyAny>> {
    let spec = tm_str.to_string();
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let decision = core_decide_bb_tm(&spec, max_steps, emit_lean4)?;
            serde_json::to_value(&decision).map_err(|e| format!("serialize error: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
