//! Hardware & cryptographic circuit synthesis PyO3 bindings (`blind-circuit`):
//! `synthesize_mcm_shl`, `synthesize_cmm_shl`, `synthesize_gf2_xor`, `certify_gf2_circuit`,
//! `synthesize_gf2_v3`.

use blind_circuit::{
    certify_gf2_circuit as core_certify_gf2, compute_gf2_metrics_wide, export_cmm_circuit_lean4,
    export_gf2_wide_circuit_lean4, export_mcm_circuit_lean4,
    synthesize_cmm_shl as core_synthesize_cmm_shl, synthesize_gf2_v3 as core_synth_gf2_v3,
    synthesize_gf2_xor_v2, synthesize_mcm_shl_with_options as core_synthesize_mcm_shl_with_options,
    verify_cmm_circuit, verify_gf2_circuit_wide, verify_mcm_circuit, CmmOptions, Gf2OutputWide,
    Gf2SynthOptions, Gf2XorOpWide,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyString};
use serde::Serialize;
use serde_json::{json, Value};

use crate::py_util::{extract_i64_vec, json_str_to_py, py_to_u128, value_to_py};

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

fn extract_i64_matrix(obj: &Bound<'_, PyAny>) -> PyResult<Vec<Vec<i64>>> {
    let mut mat: Vec<Vec<i64>> = Vec::new();
    let mut expected_cols: Option<usize> = None;
    for (r_idx, row_res) in obj.try_iter()?.enumerate() {
        let row_obj = row_res?;
        let row = extract_i64_vec(&row_obj, &format!("matrix[{r_idx}]"))?;
        if let Some(cols) = expected_cols {
            if row.len() != cols {
                return Err(PyValueError::new_err(format!(
                    "matrix row {r_idx} has len {}, expected {cols}",
                    row.len()
                )));
            }
        } else {
            expected_cols = Some(row.len());
        }
        mat.push(row);
    }
    Ok(mat)
}

fn run_mcm_shl_report(
    targets: &[i64],
    max_shift: u32,
    max_ops: Option<usize>,
    max_nodes: Option<usize>,
    emit_lean4: bool,
) -> Result<Value, String> {
    if max_shift > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift})"));
    }
    let circuit =
        core_synthesize_mcm_shl_with_options(targets, max_shift, max_ops, max_nodes, true);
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

fn run_cmm_shl_report(
    matrix: &[Vec<i64>],
    max_shift: u32,
    max_depth: Option<usize>,
    emit_lean4: bool,
) -> Result<Value, String> {
    if max_shift > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift})"));
    }
    let opts = CmmOptions {
        max_shift,
        max_depth,
    };
    let circuit = core_synthesize_cmm_shl(matrix, opts);
    verify_cmm_circuit(matrix, &circuit).map_err(|e| format!("CMM verification failed: {e}"))?;
    let mut resp = json!({
        "rows": circuit.rows,
        "cols": circuit.cols,
        "matrix": circuit.matrix,
        "max_shift": circuit.max_shift,
        "ops": circuit.ops,
        "output_map": circuit.output_map,
        "op_count": circuit.op_count,
        "depth": circuit.depth,
        "verified": true,
    });
    if let Some(limit) = max_depth {
        resp["max_depth"] = json!(limit);
        resp["depth_limit_met"] = json!(circuit.depth <= limit);
    }
    if emit_lean4 {
        if let Value::Object(ref mut map) = resp {
            map.insert(
                "lean4".to_string(),
                Value::String(export_cmm_circuit_lean4(&circuit)),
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
#[pyo3(signature = (targets, *, max_shift=12, max_ops=None, max_nodes=None, lean4=false))]
pub(crate) fn synthesize_mcm_shl(
    py: Python<'_>,
    targets: &Bound<'_, PyAny>,
    max_shift: u32,
    max_ops: Option<&Bound<'_, PyAny>>,
    max_nodes: Option<&Bound<'_, PyAny>>,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let t_vec = extract_i64_vec(targets, "targets")?;
    let mops = extract_opt_usize(max_ops, "max_ops")?;
    let mnodes = extract_opt_usize(max_nodes, "max_nodes")?;
    let report = py
        .allow_threads(|| run_mcm_shl_report(&t_vec, max_shift, mops, mnodes, lean4))
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &report)
}

/// Synthesize and independently verify a multi-input Constant Matrix Multiplication (CMM) SLP circuit.
#[pyfunction]
#[pyo3(signature = (matrix, *, max_shift=12, max_depth=None, lean4=false))]
pub(crate) fn synthesize_cmm_shl(
    py: Python<'_>,
    matrix: &Bound<'_, PyAny>,
    max_shift: u32,
    max_depth: Option<&Bound<'_, PyAny>>,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let mat = extract_i64_matrix(matrix)?;
    let mdepth = extract_opt_usize(max_depth, "max_depth")?;
    let report = py
        .allow_threads(|| run_cmm_shl_report(&mat, max_shift, mdepth, lean4))
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &report)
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
    json_str_to_py(py, &out_json)
}

/// Independently verify and certify an external GF(2) XOR circuit (`cols <= 128`).
#[pyfunction]
#[pyo3(signature = (matrix_rows, cols, ops, outputs, emit_lean4=true))]
pub(crate) fn certify_gf2_circuit(
    py: Python<'_>,
    matrix_rows: &Bound<'_, PyAny>,
    cols: usize,
    ops: &Bound<'_, PyAny>,
    outputs: &Bound<'_, PyAny>,
    emit_lean4: bool,
) -> PyResult<Py<PyAny>> {
    let mut rows_u128: Vec<u128> = Vec::new();
    for (r, item_res) in matrix_rows.try_iter()?.enumerate() {
        let item = item_res?;
        if !item.is_instance_of::<PyString>() {
            if let Ok(iter) = item.try_iter() {
                let mut mask = 0u128;
                let mut cnt = 0usize;
                for (c, b_res) in iter.enumerate() {
                    let b = crate::py_to_nonneg_u64(&b_res?, "matrix bit")?;
                    if b > 1 {
                        return Err(PyValueError::new_err(format!(
                            "matrix_rows[{r}][{c}] = {b} is not in {{0, 1}}"
                        )));
                    }
                    if b == 1 && c < 128 {
                        mask |= 1u128 << c;
                    }
                    cnt += 1;
                }
                if cnt != cols {
                    return Err(PyValueError::new_err(format!(
                        "matrix_rows[{r}] len {cnt} != cols {cols}"
                    )));
                }
                rows_u128.push(mask);
                continue;
            }
        }
        rows_u128.push(py_to_u128(&item, &format!("matrix_rows[{r}]"))?);
    }

    let mut ops_vec: Vec<(usize, usize)> = Vec::new();
    for item_res in ops.try_iter()? {
        let item = item_res?;
        let mut pair = Vec::with_capacity(2);
        for x in item.try_iter()? {
            pair.push(crate::py_to_nonneg_u64(&x?, "op operand")? as usize);
        }
        if pair.len() != 2 {
            return Err(PyValueError::new_err(
                "each op must be a 2-tuple (lhs, rhs)",
            ));
        }
        ops_vec.push((pair[0], pair[1]));
    }

    let mut outputs_vec: Vec<usize> = Vec::new();
    for item_res in outputs.try_iter()? {
        outputs_vec.push(crate::py_to_nonneg_u64(&item_res?, "output wire")? as usize);
    }

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let res = core_certify_gf2(&rows_u128, cols, &ops_vec, &outputs_vec, emit_lean4);
            serde_json::to_value(&res).map_err(|e| format!("serialize error: {e}"))
        })
        .map_err(PyRuntimeError::new_err)?;
    value_to_py(py, &val)
}

/// Synthesize a GF(2) XOR circuit via the Wave 59A v3 algebraic rewriter (`cols <= 128`).
#[pyfunction]
#[pyo3(signature = (matrix, max_depth=None, num_trials=None, seed=None, parallel=true, emit_lean4=false))]
pub(crate) fn synthesize_gf2_v3(
    py: Python<'_>,
    matrix: &Bound<'_, PyAny>,
    max_depth: Option<usize>,
    num_trials: Option<usize>,
    seed: Option<u64>,
    parallel: bool,
    emit_lean4: bool,
) -> PyResult<Py<PyAny>> {
    let mut rows_mat: Vec<Vec<u8>> = Vec::new();
    let mut cols = 0usize;
    for (r, row_res) in matrix.try_iter()?.enumerate() {
        let row_obj = row_res?;
        let mut row = Vec::new();
        for (c, b_res) in row_obj.try_iter()?.enumerate() {
            let b = crate::py_to_nonneg_u64(&b_res?, "matrix bit")?;
            if b > 1 {
                return Err(PyValueError::new_err(format!(
                    "matrix[{r}][{c}] = {b} is not in {{0, 1}}"
                )));
            }
            row.push(b as u8);
        }
        if r == 0 {
            cols = row.len();
            if cols == 0 || cols > 128 {
                return Err(PyValueError::new_err(format!(
                    "matrix cols must be in 1..=128 (got {cols})"
                )));
            }
        } else if row.len() != cols {
            return Err(PyValueError::new_err(format!(
                "matrix[{r}] len {} != cols {cols}",
                row.len()
            )));
        }
        rows_mat.push(row);
    }
    if rows_mat.is_empty() {
        return Err(PyValueError::new_err("matrix must be non-empty"));
    }

    let mut opts = Gf2SynthOptions {
        max_depth,
        parallel,
        ..Gf2SynthOptions::default()
    };
    if let Some(t) = num_trials {
        opts.num_trials = t.max(1);
    }
    if let Some(s) = seed {
        opts.seed = s;
    }

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            opts.validate_depth(&rows_mat)?;
            let circuit = core_synth_gf2_v3(&rows_mat, opts);
            verify_gf2_circuit_wide(&rows_mat, &circuit)?;
            let metrics = compute_gf2_metrics_wide(&circuit);
            let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&rows_mat, &circuit));
            let ops: Vec<[usize; 3]> = circuit.ops.iter().map(|o| [o.dst, o.lhs, o.rhs]).collect();
            let outputs: Vec<Option<usize>> = circuit.output_map.iter().map(|o| o.reg).collect();
            Ok(json!({
                "rows": circuit.rows,
                "cols": circuit.cols,
                "xor_count": circuit.xor_count,
                "depth": circuit.max_depth(),
                "sxor_count": metrics.sxor_count,
                "xor3_count": metrics.xor3_count,
                "proved_optimal": circuit.proved_optimal,
                "verified": true,
                "ops": ops,
                "outputs": outputs,
                "lean4": lean4,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
