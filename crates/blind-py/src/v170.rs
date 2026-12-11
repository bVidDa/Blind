//! Wave 47–48 PyO3 bindings (`verify_qdq_int8`, `decide_skolem_lrs`, `synthesize_mcm_shl`, `synthesize_gf2_xor`).

use blind_core::circuit::{
    export_gf2_wide_circuit_lean4, export_mcm_circuit_lean4, synthesize_gf2_xor_v2,
    synthesize_mcm_shl as core_synthesize_mcm_shl, verify_gf2_circuit_wide, verify_mcm_circuit,
    Gf2OutputWide, Gf2SynthOptions, Gf2XorOpWide,
};
use blind_core::d0::qdq_int8::{
    export_qdq_smt2, verify_qdq_int8 as core_verify_qdq_int8, QdqLayer, QdqLinearClause,
    QdqNetwork, QdqUnsafeProperty, QdqVerdict, INT8_CLAMP_MAX, INT8_CLAMP_MIN,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs as core_decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind,
    SkolemVerdict,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyDict, PyString};
use serde::Serialize;
use serde_json::{json, Value};
use std::sync::OnceLock;

static JSON_DUMPS: OnceLock<Py<PyAny>> = OnceLock::new();
static JSON_LOADS: OnceLock<Py<PyAny>> = OnceLock::new();

fn json_dumps_fn(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(f) = JSON_DUMPS.get() {
        return Ok(f);
    }
    let f = py.import("json")?.getattr("dumps")?.unbind();
    let _ = JSON_DUMPS.set(f);
    Ok(JSON_DUMPS.get().unwrap())
}

fn json_loads_fn(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(f) = JSON_LOADS.get() {
        return Ok(f);
    }
    let f = py.import("json")?.getattr("loads")?.unbind();
    let _ = JSON_LOADS.set(f);
    Ok(JSON_LOADS.get().unwrap())
}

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

fn extract_i64_vec(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<i64>> {
    let mut out = Vec::new();
    for item in obj.try_iter()? {
        let el = item?;
        if el.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(format!(
                "{name} entries must be integers"
            )));
        }
        let v: i64 = el
            .extract()
            .map_err(|_| PyValueError::new_err(format!("{name} entry must fit in i64")))?;
        out.push(v);
    }
    Ok(out)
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
    let raw_json: String = if spec.is_instance_of::<PyString>() {
        spec.extract::<String>()?
    } else if spec.is_instance_of::<PyDict>() {
        json_dumps_fn(py)?
            .bind(py)
            .call1((spec,))?
            .extract::<String>()?
    } else {
        return Err(PyTypeError::new_err("spec must be a dict or JSON string"));
    };

    let report = py
        .allow_threads(|| run_qdq_report(&raw_json, max_splits, smt2, lean4))
        .map_err(PyValueError::new_err)?;

    let out_json = serde_json::to_string(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((out_json,))?.unbind())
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

    let out_json = serde_json::to_string(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((out_json,))?.unbind())
}

fn extract_opt_usize(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Option<usize>> {
    match obj.filter(|v| !v.is_none()) {
        Some(v) => {
            if v.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err(format!(
                    "{name} must be an integer or None"
                )));
            }
            let n: i64 = v
                .extract()
                .map_err(|_| PyTypeError::new_err(format!("{name} must be an integer or None")))?;
            if n < 0 {
                return Err(PyValueError::new_err(format!("{name} must be >= 0")));
            }
            Ok(Some(n as usize))
        }
        None => Ok(None),
    }
}

fn extract_gf2_matrix(obj: &Bound<'_, PyAny>) -> PyResult<Vec<Vec<u8>>> {
    let mut mat: Vec<Vec<u8>> = Vec::new();
    for (r_idx, row_res) in obj.try_iter()?.enumerate() {
        let row_obj = row_res?;
        let mut row: Vec<u8> = Vec::new();
        for (c_idx, item_res) in row_obj.try_iter()?.enumerate() {
            let el = item_res?;
            if el.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err(format!(
                    "matrix[{r_idx}][{c_idx}] must be integer 0 or 1"
                )));
            }
            let v: i64 = el.extract().map_err(|_| {
                PyTypeError::new_err(format!("matrix[{r_idx}][{c_idx}] must be integer 0 or 1"))
            })?;
            if v != 0 && v != 1 {
                return Err(PyValueError::new_err(format!(
                    "matrix[{r_idx}][{c_idx}] = {v} is not in GF(2) ({{0, 1}})"
                )));
            }
            row.push(v as u8);
        }
        mat.push(row);
    }
    Ok(mat)
}

fn run_mcm_shl_report(
    targets: &[i64],
    max_shift: u32,
    max_ops: Option<usize>,
    emit_lean4: bool,
) -> Result<Value, String> {
    if max_shift > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift})"));
    }
    let circuit = core_synthesize_mcm_shl(targets, max_shift, max_ops);
    verify_mcm_circuit(&circuit).map_err(|e| format!("MCM verification failed: {e}"))?;
    let mut resp = json!({
        "targets": circuit.targets,
        "ops": circuit.ops,
        "output_map": circuit.output_map,
        "op_count": circuit.op_count,
        "proved_optimal": circuit.proved_optimal,
        "verified": true,
    });
    if emit_lean4 {
        if let Value::Object(ref mut map) = resp {
            map.insert(
                "lean4".to_string(),
                Value::String(export_mcm_circuit_lean4(&circuit)),
            );
        }
    }
    Ok(resp)
}

#[derive(Serialize)]
struct Gf2WideReport<'a> {
    rows: usize,
    cols: usize,
    ops: &'a [Gf2XorOpWide],
    outputs: &'a [Gf2OutputWide],
    op_count: usize,
    proved_optimal: bool,
    verified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    depth: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean4: Option<String>,
}

fn run_gf2_xor_json(
    matrix: &[Vec<u8>],
    exact_limit: Option<usize>,
    max_depth: Option<usize>,
    num_trials: Option<usize>,
    emit_lean4: bool,
) -> Result<String, String> {
    if let Some(0) = num_trials {
        return Err("num_trials must be >= 1".to_string());
    }
    if let Some(first) = matrix.first() {
        let cols = first.len();
        if cols > 128 {
            return Err(format!("gf2_xor supports at most 128 columns (got {cols})"));
        }
        for (r, row) in matrix.iter().enumerate() {
            if row.len() != cols {
                return Err(format!(
                    "matrix row {r} has len {}, expected {cols}",
                    row.len()
                ));
            }
            for (c, &bit) in row.iter().enumerate() {
                if bit > 1 {
                    return Err(format!(
                        "matrix[{r}][{c}] = {bit} is not in GF(2) ({{0, 1}})"
                    ));
                }
            }
        }
    }
    let mut opts = Gf2SynthOptions {
        exact_limit,
        max_depth,
        parallel: false,
        ..Gf2SynthOptions::default()
    };
    if let Some(trials) = num_trials {
        opts.num_trials = trials;
    }
    let circuit = synthesize_gf2_xor_v2(matrix, opts);
    verify_gf2_circuit_wide(matrix, &circuit)
        .map_err(|e| format!("GF(2) verification failed: {e}"))?;
    let depth = max_depth.map(|_| circuit.max_depth());
    let lean4 = if emit_lean4 {
        Some(export_gf2_wide_circuit_lean4(matrix, &circuit))
    } else {
        None
    };
    let report = Gf2WideReport {
        rows: circuit.rows,
        cols: circuit.cols,
        ops: &circuit.ops,
        outputs: &circuit.output_map,
        op_count: circuit.xor_count,
        proved_optimal: circuit.proved_optimal,
        verified: true,
        depth,
        lean4,
    };
    serde_json::to_string(&report).map_err(|e| format!("serialize error: {e}"))
}

/// Synthesize and independently verify a Multiple Constant Multiplication (MCM) shift-add/sub SLP circuit.
#[pyfunction]
#[pyo3(signature = (targets, *, max_shift=12, max_ops=None, lean4=false))]
pub(crate) fn synthesize_mcm_shl(
    py: Python<'_>,
    targets: &Bound<'_, PyAny>,
    max_shift: u32,
    max_ops: Option<&Bound<'_, PyAny>>,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let t_vec = extract_i64_vec(targets, "targets")?;
    let mops = extract_opt_usize(max_ops, "max_ops")?;
    let report = py
        .allow_threads(|| run_mcm_shl_report(&t_vec, max_shift, mops, lean4))
        .map_err(PyValueError::new_err)?;
    let out_json = serde_json::to_string(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((out_json,))?.unbind())
}

/// Synthesize and independently verify a GF(2) linear-layer XOR Straight-Line Program (cols <= 128).
#[pyfunction]
#[pyo3(signature = (matrix, *, exact_limit=None, max_depth=None, num_trials=None, lean4=false))]
pub(crate) fn synthesize_gf2_xor(
    py: Python<'_>,
    matrix: &Bound<'_, PyAny>,
    exact_limit: Option<&Bound<'_, PyAny>>,
    max_depth: Option<&Bound<'_, PyAny>>,
    num_trials: Option<&Bound<'_, PyAny>>,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let mat = extract_gf2_matrix(matrix)?;
    let lim = extract_opt_usize(exact_limit, "exact_limit")?;
    let mdepth = extract_opt_usize(max_depth, "max_depth")?;
    let trials = extract_opt_usize(num_trials, "num_trials")?;
    let out_json = py
        .allow_threads(|| run_gf2_xor_json(&mat, lim, mdepth, trials, lean4))
        .map_err(PyValueError::new_err)?;
    Ok(json_loads_fn(py)?.bind(py).call1((out_json,))?.unbind())
}
