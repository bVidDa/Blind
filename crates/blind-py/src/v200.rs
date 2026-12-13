//! Wave 60B (Blind v2.0.0) PyO3 bindings with 100% parity to `blind-ffi` (`v200.rs`):
//! - `render_table_window`
//! - `inspect_table_cell`
//! - `build_prime_atlas`
//! - `inverse_search_primes`
//! - `certify_gf2_circuit`
//! - `synthesize_gf2_v3`
//! - `decide_bb_tm`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::circuit::{
    certify_gf2_circuit as core_certify_gf2, export_gf2_wide_circuit_lean4,
    synthesize_gf2_v3 as core_synth_gf2_v3, verify_gf2_circuit_wide, Gf2SynthOptions,
};
use blind_core::its::decide_bb_tm as core_decide_bb_tm;
use blind_ir::{lower_tree, prime_factorize_l0, CompactOp};
use blind_store::{
    inverse_search_primes as store_inverse_search_primes,
    inverse_search_primes_batch as store_inverse_search_primes_batch,
    inverse_search_primes_partial as store_inverse_search_primes_partial,
    inverse_search_primes_partial_batch as store_inverse_search_primes_partial_batch,
    InversePrimeResult, PrimeAtlas,
};
use blind_table::{
    inspect_table_cell as table_inspect_cell, render_table_window as table_render_window,
    TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyBytes, PyDict, PyString};
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::sync::OnceLock;

static JSON_LOADS: OnceLock<Py<PyAny>> = OnceLock::new();

fn value_to_py(py: Python<'_>, val: &Value) -> PyResult<Py<PyAny>> {
    let f = if let Some(f) = JSON_LOADS.get() {
        f
    } else {
        let loaded = py.import("json")?.getattr("loads")?.unbind();
        let _ = JSON_LOADS.set(loaded);
        JSON_LOADS.get().unwrap()
    };
    let s = serde_json::to_string(val)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(f.bind(py).call1((s,))?.unbind())
}

fn py_to_dec_string(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<String> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an integer or decimal string"
        )));
    }
    if obj.is_instance_of::<PyString>() {
        let s = obj.extract::<String>()?;
        let t = s.trim();
        let _ = Nat::from_decimal_str(t)
            .map_err(|e| PyValueError::new_err(format!("invalid {name}: {e}")))?;
        return Ok(t.to_string());
    }
    let nat = crate::py_to_nat(obj, true, &format!("{name} must be >= 0"))?;
    Ok(nat.to_decimal_string())
}

fn py_to_u128(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u128> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be an integer")));
    }
    if let Ok(v) = obj.extract::<u128>() {
        return Ok(v);
    }
    if obj.is_instance_of::<PyString>() {
        let s = obj.extract::<String>()?;
        let t = s.trim();
        let parsed = if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            u128::from_str_radix(hex, 16)
        } else {
            t.parse::<u128>()
        };
        return parsed.map_err(|e| PyValueError::new_err(format!("invalid {name}: {e}")));
    }
    Err(PyValueError::new_err(format!(
        "{name} must be a nonnegative integer fitting in u128"
    )))
}

fn parse_coord(s: &str) -> PyResult<TableCoord> {
    match s.trim().to_ascii_lowercase().as_str() {
        "godel" | "gödel" => Ok(TableCoord::Godel),
        "morton" | "zorder" | "z_order" => Ok(TableCoord::Morton),
        other => Err(PyValueError::new_err(format!(
            "unknown coord {other:?}; expected 'godel' or 'morton'"
        ))),
    }
}

fn coord_str(c: TableCoord) -> &'static str {
    match c {
        TableCoord::Godel => "godel",
        TableCoord::Morton => "morton",
    }
}

fn parse_limits_kind(s: &str) -> PyResult<TableLimitsKind> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok(TableLimitsKind::L0),
        "d0" => Ok(TableLimitsKind::D0),
        "canonical" | "full" | "default" | "unlimited" => Ok(TableLimitsKind::Canonical),
        other => Err(PyValueError::new_err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        ))),
    }
}

fn limits_str(k: TableLimitsKind) -> &'static str {
    match k {
        TableLimitsKind::L0 => "l0",
        TableLimitsKind::D0 => "d0",
        TableLimitsKind::Canonical => "canonical",
    }
}

fn parse_mode(s: &str, horizon: u64) -> PyResult<(TableMode, &'static str)> {
    match s.trim().to_ascii_lowercase().as_str() {
        "one_step" | "onestep" | "step" => Ok((TableMode::OneStep, "one_step")),
        "horizon" | "t_step" => Ok((TableMode::Horizon(horizon), "horizon")),
        "fate" => Ok((TableMode::Fate, "fate")),
        "past" | "preimage" | "goe" => Ok((TableMode::Past, "past")),
        "age" | "past_age" => Ok((TableMode::Age, "age")),
        other => Err(PyValueError::new_err(format!(
            "unknown mode {other:?}; expected 'one_step', 'horizon', 'fate', 'past', or 'age'"
        ))),
    }
}

fn encode_l0_ops_pid(ops: &[CompactOp]) -> Option<String> {
    if ops.is_empty() {
        return None;
    }
    let nodes: Vec<Node> = ops
        .iter()
        .map(|op| {
            Node::Ordinary(Row::new(
                SmallVec::from_slice(op.src_slice()),
                SmallVec::from_slice(op.guard_slice()),
                SmallVec::from_slice(op.target_slice()),
            ))
        })
        .collect();
    codec_encode(&nodes, &Limits::l0())
        .ok()
        .map(|(pid, _)| pid.to_decimal_string())
}

fn extract_prime_factor_pids(pid_str: &str, limits: TableLimitsKind) -> Vec<String> {
    let Ok(pid) = Nat::from_decimal_str(pid_str) else {
        return Vec::new();
    };
    let Ok(nodes) = codec_decode(&pid, &limits.to_limits(), None) else {
        return Vec::new();
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return Vec::new();
    };
    let Some(ops) = ir.flat_ops() else {
        return Vec::new();
    };
    if ops.is_empty() {
        return Vec::new();
    }
    let fact = prime_factorize_l0(ops, ir.width);
    fact.factors
        .iter()
        .filter_map(|f| encode_l0_ops_pid(&f.normal_form.ops))
        .collect()
}

/// Render an exact 2D window of La Gran Tabla (`blind-table`).
#[pyfunction]
#[pyo3(signature = (p0=None, s0=None, rows=64, cols=64, coord="godel", mode="one_step", horizon=1, limits="l0", prime_only=false, morton_width=4, as_bytes=false))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn render_table_window(
    py: Python<'_>,
    p0: Option<&Bound<'_, PyAny>>,
    s0: Option<&Bound<'_, PyAny>>,
    rows: usize,
    cols: usize,
    coord: &str,
    mode: &str,
    horizon: u64,
    limits: &str,
    prime_only: bool,
    morton_width: usize,
    as_bytes: bool,
) -> PyResult<Py<PyAny>> {
    let p0_s = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_dec_string(v, "p0")?,
        None => "1".to_string(),
    };
    let s0_s = match s0.filter(|v| !v.is_none()) {
        Some(v) => py_to_dec_string(v, "s0")?,
        None => "1".to_string(),
    };
    let coord_k = parse_coord(coord)?;
    let (mode_k, mode_name) = parse_mode(mode, horizon)?;
    let limits_k = parse_limits_kind(limits)?;

    let res = py
        .allow_threads(|| {
            let query = TableWindowQuery {
                p0: p0_s.clone(),
                rows,
                s0: s0_s.clone(),
                cols,
                coord: coord_k,
                mode: mode_k,
                limits: limits_k,
                prime_only,
                fate_max_steps: None,
            };
            table_render_window(&query)
        })
        .map_err(PyValueError::new_err)?;

    if as_bytes {
        let meta = json!({
            "p0": p0_s,
            "s0": s0_s,
            "rows": res.rows,
            "cols": res.cols,
            "coord": coord_str(res.coord),
            "mode": mode_name,
            "horizon": horizon,
            "limits": limits_str(res.limits),
            "prime_only": prime_only,
            "morton_width": morton_width,
            "pids": res.pids,
            "stats": res.stats,
        });
        let obj = value_to_py(py, &meta)?;
        let dict = obj.bind(py).downcast::<PyDict>()?;
        dict.set_item("codes", PyBytes::new(py, &res.codes))?;
        dict.set_item("magnitudes", PyBytes::new(py, &res.magnitudes))?;
        return Ok(obj);
    }

    let val = json!({
        "p0": p0_s,
        "s0": s0_s,
        "rows": res.rows,
        "cols": res.cols,
        "coord": coord_str(res.coord),
        "mode": mode_name,
        "horizon": horizon,
        "limits": limits_str(res.limits),
        "prime_only": prime_only,
        "morton_width": morton_width,
        "pids": res.pids,
        "codes": res.codes,
        "magnitudes": res.magnitudes,
        "stats": res.stats,
    });
    value_to_py(py, &val)
}

/// Deep exact single-cell inspection `(pid, s)` on La Gran Tabla.
#[pyfunction]
#[pyo3(signature = (pid=None, s=None, coord="godel", horizon=1, limits="l0", morton_width=4, mode=None))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn inspect_table_cell(
    py: Python<'_>,
    pid: Option<&Bound<'_, PyAny>>,
    s: Option<&Bound<'_, PyAny>>,
    coord: &str,
    horizon: u64,
    limits: &str,
    morton_width: usize,
    mode: Option<&str>,
) -> PyResult<Py<PyAny>> {
    let pid_s = match pid.filter(|v| !v.is_none()) {
        Some(v) => py_to_dec_string(v, "pid")?,
        None => "1".to_string(),
    };
    let s_s = match s.filter(|v| !v.is_none()) {
        Some(v) => py_to_dec_string(v, "s")?,
        None => "1".to_string(),
    };
    let coord_k = parse_coord(coord)?;
    let limits_k = parse_limits_kind(limits)?;
    let mode_k = if let Some(m) = mode {
        parse_mode(m, horizon)?.0
    } else if horizon != 1 {
        TableMode::Horizon(horizon)
    } else {
        TableMode::OneStep
    };

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let query = TableCellQuery {
                pid: pid_s,
                s: s_s,
                coord: coord_k,
                mode: mode_k,
                limits: limits_k,
                fate_max_steps: None,
            };
            let detail = table_inspect_cell(&query)?;
            let factor_pids = extract_prime_factor_pids(&detail.pid, limits_k);
            Ok(json!({
                "pid": detail.pid,
                "s": detail.s,
                "coord": coord_str(detail.coord),
                "horizon": horizon,
                "limits": limits_str(limits_k),
                "morton_width": morton_width,
                "tree_repr": detail.tree_repr,
                "width": detail.width,
                "ops_count": detail.ops_count,
                "is_prime": detail.is_prime,
                "prime_factor_count": detail.prime_factors,
                "prime_factors": factor_pids,
                "state_in": detail.state_in,
                "state_out": detail.state_out,
                "delta": detail.delta,
                "multiplier_num": detail.multiplier_num,
                "multiplier_den": detail.multiplier_den,
                "is_identity": detail.is_identity,
                "fate": detail.fate,
                "fate_detail": detail.fate_detail,
                "next_s_preview": detail.next_s_preview,
                "in_degree_kind": detail.in_degree_kind,
                "in_degree_count": detail.in_degree_count,
                "predecessors_sample": detail.predecessors_sample,
                "row_goe_permille": detail.row_goe_permille,
                "backward_basin_depth": detail.backward_basin_depth,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Build an irreducible `PrimeAtlas` over `[p0, p0 + count)`.
#[pyfunction]
#[pyo3(signature = (p0=None, count=10000, limits="l0"))]
pub(crate) fn build_prime_atlas(
    py: Python<'_>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let limits_s = limits_str(parse_limits_kind(limits)?);
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range(p0_u, count, limits_s);
        let st = atlas.stats();
        let entries_json: Vec<Value> = atlas
            .entries()
            .iter()
            .map(|e| {
                json!({
                    "pid": e.pid_decimal(),
                    "width": e.width,
                    "ops_count": e.ops_count,
                    "strict_hash": format!("{:016x}", e.strict_hash),
                    "behavioral_hash": format!("{:016x}", e.behavioral_hash),
                    "is_zero_test_capable": e.is_zero_test_capable,
                    "is_conservative": e.is_conservative,
                    "goe_permille": e.goe_permille,
                    "finite_basin_depth": e.finite_basin_depth,
                    "engine_class": e.engine_class,
                })
            })
            .collect();
        json!({
            "p0": p0_u.to_string(),
            "count": count,
            "limits": atlas.limits_kind(),
            "scanned_pids": st.scanned_pids,
            "entry_count": st.entry_count,
            "zero_test_capable_count": st.zero_test_capable_count,
            "monotone_count": st.monotone_count,
            "conservative_count": st.conservative_count,
            "dissipative_count": st.dissipative_count,
            "mean_goe_permille": st.mean_goe_permille,
            "saturated_basin_count": st.saturated_basin_count,
            "distinct_strict_hashes": st.distinct_strict_hashes,
            "distinct_behavioral_hashes": st.distinct_behavioral_hashes,
            "max_width": st.max_width,
            "max_ops_count": st.max_ops_count,
            "engine_class_counts": st.engine_class_counts,
            "entries": entries_json,
        })
    });
    value_to_py(py, &val)
}

type PrimePairs = Vec<(Vec<u64>, Vec<u64>)>;
type PartialPrimePairs = Vec<(Vec<u64>, Vec<Option<u64>>)>;

fn extract_prime_pairs(pairs: &Bound<'_, PyAny>) -> PyResult<(PartialPrimePairs, bool)> {
    let mut parsed_pairs: PartialPrimePairs = Vec::new();
    let mut has_wildcard = false;
    for pair_obj in pairs.try_iter()? {
        let pair = pair_obj?;
        let mut items = Vec::with_capacity(2);
        for item in pair.try_iter()? {
            items.push(item?);
        }
        if items.len() != 2 {
            return Err(PyValueError::new_err(
                "each pair must have 2 vectors (in, out)",
            ));
        }
        let mut inp = Vec::new();
        for x in items[0].try_iter()? {
            inp.push(crate::py_to_nonneg_u64(&x?, "pairs input")?);
        }
        let mut out = Vec::new();
        for x in items[1].try_iter()? {
            let elem = x?;
            if elem.is_none() {
                has_wildcard = true;
                out.push(None);
            } else {
                out.push(Some(crate::py_to_nonneg_u64(&elem, "pairs output")?));
            }
        }
        parsed_pairs.push((inp, out));
    }
    Ok((parsed_pairs, has_wildcard))
}

fn partial_to_exact_pairs(pairs: PartialPrimePairs) -> PrimePairs {
    pairs
        .into_iter()
        .map(|(inp, out)| (inp, out.into_iter().map(Option::unwrap).collect()))
        .collect()
}

fn inverse_result_to_json(res: InversePrimeResult, atlas: &PrimeAtlas) -> Value {
    json!({
        "found": res.found,
        "pid": res.pid,
        "kind": res.kind,
        "factor_pids": res.factor_pids,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
        "atlas_entries": atlas.len(),
        "limits": atlas.limits_kind(),
    })
}

/// Compositional inverse program synthesis over `PrimeAtlas` (supports `None` output wildcards).
#[pyfunction]
#[pyo3(signature = (pairs, p0=None, count=10000, limits="l0", max_compose_depth=2))]
pub(crate) fn inverse_search_primes(
    py: Python<'_>,
    pairs: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
    max_compose_depth: usize,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let limits_s = limits_str(parse_limits_kind(limits)?);
    let (parsed_pairs, has_wildcard) = extract_prime_pairs(pairs)?;
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, limits_s);
        let res = if has_wildcard {
            store_inverse_search_primes_partial(&atlas, &parsed_pairs, max_compose_depth)
        } else {
            let exact = partial_to_exact_pairs(parsed_pairs);
            store_inverse_search_primes(&atlas, &exact, max_compose_depth)
        };
        inverse_result_to_json(res, &atlas)
    });
    value_to_py(py, &val)
}

/// Ordered batch compositional inverse synthesis sharing one `PrimeAtlas` and lazy decoded ops.
#[pyfunction]
#[pyo3(signature = (queries, p0=None, count=10000, limits="l0", max_compose_depth=2))]
pub(crate) fn inverse_search_primes_batch(
    py: Python<'_>,
    queries: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
    max_compose_depth: usize,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let limits_s = limits_str(parse_limits_kind(limits)?);
    let mut parsed_queries = Vec::new();
    let mut any_wildcard = false;
    for q_obj in queries.try_iter()? {
        let (q, wc) = extract_prime_pairs(&q_obj?)?;
        any_wildcard |= wc;
        parsed_queries.push(q);
    }
    if parsed_queries.is_empty() {
        return value_to_py(py, &Value::Array(Vec::new()));
    }
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, limits_s);
        let results = if any_wildcard {
            store_inverse_search_primes_partial_batch(&atlas, &parsed_queries, max_compose_depth)
        } else {
            let exact: Vec<PrimePairs> = parsed_queries
                .into_iter()
                .map(partial_to_exact_pairs)
                .collect();
            store_inverse_search_primes_batch(&atlas, &exact, max_compose_depth)
        };
        Value::Array(
            results
                .into_iter()
                .map(|r| inverse_result_to_json(r, &atlas))
                .collect(),
        )
    });
    value_to_py(py, &val)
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
            let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&rows_mat, &circuit));
            let ops: Vec<[usize; 3]> = circuit.ops.iter().map(|o| [o.dst, o.lhs, o.rhs]).collect();
            let outputs: Vec<Option<usize>> = circuit.output_map.iter().map(|o| o.reg).collect();
            Ok(json!({
                "rows": circuit.rows,
                "cols": circuit.cols,
                "xor_count": circuit.xor_count,
                "depth": circuit.max_depth(),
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
