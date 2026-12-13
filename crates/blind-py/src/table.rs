//! La Gran Tabla 2D window, cell inspection, macro pyramid, and genealogy PyO3 bindings:
//! `render_table_window`, `inspect_table_cell`, `render_macro_pyramid`, `trace_genealogy`.

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_ir::{lower_tree, prime_factorize_l0};
use blind_table::{
    inspect_table_cell as table_inspect_cell, render_macro_pyramid as table_render_macro_pyramid,
    render_table_window as table_render_window, trace_genealogy as table_trace_genealogy,
    GenealogyQuery, MacroPyramidQuery, TableCellQuery, TableCoord, TableLimitsKind, TableMode,
    TableWindowQuery,
};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyBytes, PyDict, PyString};
use serde_json::{json, Value};

use crate::py_util::{encode_l0_ops_pid, json_str_to_py, py_to_u64_dec, value_to_py, StrictUsize};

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

#[derive(Clone, Copy)]
pub(crate) struct TableLimitsArg(TableLimitsKind);

impl<'py> FromPyObject<'py> for TableLimitsArg {
    fn extract_bound(ob: &Bound<'py, PyAny>) -> PyResult<Self> {
        if ob.is_none() {
            return Ok(Self(TableLimitsKind::Canonical));
        }
        if let Ok(s) = ob.extract::<String>() {
            return Ok(Self(parse_limits_kind(&s)?));
        }
        if let Ok(lim) = ob.extract::<PyRef<'py, crate::Limits>>() {
            if lim.inner == Limits::l0() {
                return Ok(Self(TableLimitsKind::L0));
            }
            if lim.inner == Limits::d0() {
                return Ok(Self(TableLimitsKind::D0));
            }
            if lim.inner == Limits::default() {
                return Ok(Self(TableLimitsKind::Canonical));
            }
            return Err(PyValueError::new_err(
                "genealogy limits must be 'l0', 'd0', or 'canonical'",
            ));
        }
        Err(PyTypeError::new_err(
            "limits must be 'l0', 'd0', 'canonical', Limits, or None",
        ))
    }
}

fn extract_pid_dec(pid: &Bound<'_, PyAny>) -> PyResult<String> {
    if pid.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "pid must be a positive integer or decimal string",
        ));
    }
    let nat = if pid.is_instance_of::<PyString>() {
        let s = pid.extract::<String>()?;
        Nat::from_decimal_str(s.trim())
            .map_err(|e| PyValueError::new_err(format!("invalid pid: {e}")))?
    } else {
        crate::py_to_nat(pid, true, "pid must be >= 1")?
    };
    if nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    Ok(nat.to_decimal_string())
}

fn extract_state_dec(obj: &Bound<'_, PyAny>) -> PyResult<Vec<String>> {
    if obj.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(
            "state must be an iterable of nonnegative integers or decimal strings",
        ));
    }
    let mut out = Vec::new();
    for item in obj.try_iter()? {
        let el = item?;
        if el.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(
                "state entries must be nonnegative integers",
            ));
        }
        let nat = if el.is_instance_of::<PyString>() {
            let s = el.extract::<String>()?;
            Nat::from_decimal_str(s.trim())
                .map_err(|e| PyValueError::new_err(format!("invalid state entry: {e}")))?
        } else {
            crate::py_to_nat(&el, true, "state entries must be >= 0")?
        };
        out.push(nat.to_decimal_string());
    }
    Ok(out)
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

/// Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`.
#[pyfunction]
#[pyo3(signature = (p0, total_span, num_tiles=StrictUsize(32), *, sample_per_tile=StrictUsize(64), include_phase_sample=false))]
pub(crate) fn render_macro_pyramid(
    py: Python<'_>,
    p0: &Bound<'_, PyAny>,
    total_span: &Bound<'_, PyAny>,
    num_tiles: StrictUsize,
    sample_per_tile: StrictUsize,
    include_phase_sample: bool,
) -> PyResult<Py<PyAny>> {
    let query = MacroPyramidQuery {
        p0: py_to_u64_dec(p0, "p0", 1)?,
        total_span: py_to_u64_dec(total_span, "total_span", 0)?,
        num_tiles: num_tiles.0,
        sample_per_tile: sample_per_tile.0,
        include_phase_sample,
    };
    let json_s = py
        .allow_threads(|| {
            let report = table_render_macro_pyramid(&query);
            serde_json::to_string(&report).map_err(|e| format!("serialize failed: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    json_str_to_py(py, &json_s)
}

/// Trace the unified past-age, phase-atlas, fate, and ancestor/future genealogy graph.
#[pyfunction]
#[pyo3(signature = (
    pid,
    state,
    *,
    stop_variable=StrictUsize(0),
    limits=TableLimitsArg(TableLimitsKind::L0),
    past_depth=StrictUsize(4),
    max_past_nodes=StrictUsize(32),
    future_steps=StrictUsize(8)
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn trace_genealogy(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    state: &Bound<'_, PyAny>,
    stop_variable: StrictUsize,
    limits: TableLimitsArg,
    past_depth: StrictUsize,
    max_past_nodes: StrictUsize,
    future_steps: StrictUsize,
) -> PyResult<Py<PyAny>> {
    let query = GenealogyQuery {
        pid: extract_pid_dec(pid)?,
        state: extract_state_dec(state)?,
        stop_var: stop_variable.0,
        limits: limits.0,
        past_depth: past_depth.0,
        max_past_nodes: max_past_nodes.0,
        future_steps: future_steps.0,
    };
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let report = table_trace_genealogy(&query)?;
            serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
