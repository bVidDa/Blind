//! Blind v2.4.0 PyO3 bindings with 100% parity to `blind-ffi` (`v240.rs`):
//! - Wave 73: `render_macro_pyramid`, `query_programs`, `trace_genealogy`
//! - Wave 74: `build_universal_cts_l0`, `eval_universal_cts_l0`
//! - Wave 75: `compile_tipl_source`

use std::sync::OnceLock;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::{
    build_universal_cts_l0 as core_build_universal_cts_l0, encode_cts_cursor,
    eval_universal_cts_l0 as core_eval_universal_cts_l0, export_lean4_universal_cts_soundness,
    query_programs_l0, BlindQuerySpec, CTS_REG_C, CTS_REG_D, CTS_REG_M,
};
use blind_core::tipl_parse::compile_tipl_source as core_compile_tipl_source;
use blind_table::{
    render_macro_pyramid as table_render_macro_pyramid, trace_genealogy as table_trace_genealogy,
    GenealogyQuery, MacroPyramidQuery, TableLimitsKind,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyString};
use serde_json::{json, Value};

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

fn py_to_u64_dec(obj: &Bound<'_, PyAny>, name: &str, min_val: u64) -> PyResult<u64> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an integer or decimal string"
        )));
    }
    let val = if obj.is_instance_of::<PyString>() {
        let s = obj.extract::<String>()?;
        s.trim()
            .parse::<u64>()
            .map_err(|e| PyValueError::new_err(format!("invalid {name}: {e}")))?
    } else {
        crate::py_to_nonneg_u64(obj, name)?
    };
    if val < min_val {
        return Err(PyValueError::new_err(format!("{name} must be >= {min_val}")));
    }
    Ok(val)
}

fn py_to_usize(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<usize> {
    let u = crate::py_to_nonneg_u64(obj, name)?;
    usize::try_from(u).map_err(|_| PyValueError::new_err(format!("{name} exceeds usize")))
}

fn py_to_opt_usize(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Option<usize>> {
    let Some(v) = obj.filter(|x| !x.is_none()) else {
        return Ok(None);
    };
    py_to_usize(v, name).map(Some)
}

fn py_to_opt_bool(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Option<bool>> {
    let Some(v) = obj.filter(|x| !x.is_none()) else {
        return Ok(None);
    };
    if !v.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be a bool or None")));
    }
    v.extract::<bool>().map(Some)
}

#[derive(Clone, Copy)]
pub(crate) struct StrictUsize(usize);

impl<'py> FromPyObject<'py> for StrictUsize {
    fn extract_bound(ob: &Bound<'py, PyAny>) -> PyResult<Self> {
        py_to_usize(ob, "argument").map(Self)
    }
}

fn parse_limits_str(s: &str) -> PyResult<Limits> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok(Limits::l0()),
        "d0" => Ok(Limits::d0()),
        "canonical" | "full" | "default" | "unlimited" => Ok(Limits::default()),
        other => Err(PyValueError::new_err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        ))),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LimitsArg(Limits);

impl<'py> FromPyObject<'py> for LimitsArg {
    fn extract_bound(ob: &Bound<'py, PyAny>) -> PyResult<Self> {
        if ob.is_none() {
            return Ok(Self(Limits::default()));
        }
        if let Ok(s) = ob.extract::<String>() {
            return Ok(Self(parse_limits_str(&s)?));
        }
        if let Ok(lim) = ob.extract::<PyRef<'py, crate::Limits>>() {
            return Ok(Self(lim.inner));
        }
        Err(PyTypeError::new_err(
            "limits must be 'l0', 'd0', 'canonical', Limits, or None",
        ))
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
            let kind = match s.trim().to_ascii_lowercase().as_str() {
                "l0" => TableLimitsKind::L0,
                "d0" => TableLimitsKind::D0,
                "canonical" | "full" | "default" | "unlimited" => TableLimitsKind::Canonical,
                other => {
                    return Err(PyValueError::new_err(format!(
                        "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
                    )))
                }
            };
            return Ok(Self(kind));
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
    let val = py
        .allow_threads(|| {
            let report = table_render_macro_pyramid(&query);
            serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Structured program search over L0 PIDs `[start, start + count)`.
#[pyfunction]
#[pyo3(signature = (
    start,
    count,
    *,
    prime_only=true,
    min_width=None,
    max_width=None,
    min_ops=None,
    max_ops=None,
    zero_test_only=false,
    monotone_only=false,
    require_delta=None,
    require_guard=None,
    require_phase_mixed=false,
    require_never_all=false,
    require_age_tube=false,
    stop_variable=StrictUsize(0),
    limit=StrictUsize(64)
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn query_programs(
    py: Python<'_>,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    prime_only: bool,
    min_width: Option<&Bound<'_, PyAny>>,
    max_width: Option<&Bound<'_, PyAny>>,
    min_ops: Option<&Bound<'_, PyAny>>,
    max_ops: Option<&Bound<'_, PyAny>>,
    zero_test_only: bool,
    monotone_only: bool,
    require_delta: Option<&Bound<'_, PyAny>>,
    require_guard: Option<&Bound<'_, PyAny>>,
    require_phase_mixed: bool,
    require_never_all: bool,
    require_age_tube: bool,
    stop_variable: StrictUsize,
    limit: StrictUsize,
) -> PyResult<Py<PyAny>> {
    let spec = BlindQuerySpec {
        start: py_to_u64_dec(start, "start", 1)?,
        count: py_to_u64_dec(count, "count", 0)?,
        prime_only,
        min_width: py_to_opt_usize(min_width, "min_width")?,
        max_width: py_to_opt_usize(max_width, "max_width")?,
        min_ops: py_to_opt_usize(min_ops, "min_ops")?,
        max_ops: py_to_opt_usize(max_ops, "max_ops")?,
        zero_test_only,
        monotone_only,
        require_delta: py_to_opt_bool(require_delta, "require_delta")?,
        require_guard: py_to_opt_bool(require_guard, "require_guard")?,
        require_phase_mixed,
        require_never_all,
        require_age_tube,
        stop_var: stop_variable.0,
        limit: limit.0,
    };
    let val = py
        .allow_threads(|| {
            let report = query_programs_l0(&spec);
            serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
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

/// Build the 785-bit guardless Universal Cyclic Tag System L0 record (with optional Lean 4 proof).
#[pyfunction]
#[pyo3(signature = (*, lean4=false))]
pub(crate) fn build_universal_cts_l0(py: Python<'_>, lean4: bool) -> PyResult<Py<PyAny>> {
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let univ = core_build_universal_cts_l0()?;
            let lean4_src = if lean4 {
                Some(export_lean4_universal_cts_soundness()?)
            } else {
                None
            };
            Ok(json!({
                "pid": univ.compiled.pid_dec,
                "pid_bits": univ.compiled.pid_bits,
                "pid_digits": univ.compiled.pid_dec.len(),
                "width": univ.compiled.width,
                "ops_count": univ.compiled.ops_count,
                "guard_count": univ.compiled.guard_count,
                "num_regs": univ.num_regs,
                "num_states": univ.program.len(),
                "lean4": lean4_src,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Evaluate a Cyclic Tag System `(productions, init_bits)` on the fixed Universal CTS L0 PID.
#[pyfunction]
#[pyo3(signature = (productions, init_bits, *, max_steps=StrictUsize(50000)))]
pub(crate) fn eval_universal_cts_l0(
    py: Python<'_>,
    productions: &Bound<'_, PyAny>,
    init_bits: &str,
    max_steps: StrictUsize,
) -> PyResult<Py<PyAny>> {
    if productions.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(
            "productions must be an iterable of binary strings",
        ));
    }
    let mut prod_owned = Vec::new();
    for item in productions.try_iter()? {
        let el = item?;
        if !el.is_instance_of::<PyString>() {
            return Err(PyTypeError::new_err("productions entries must be strings"));
        }
        prod_owned.push(el.extract::<String>()?);
    }
    let init_owned = init_bits.to_owned();
    let max_passes = max_steps.0;

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let prod_refs: Vec<&str> = prod_owned.iter().map(String::as_str).collect();
            let res = core_eval_universal_cts_l0(&prod_refs, &init_owned, max_passes)?;
            let exact_match = res.pool_agreed
                && res.halted == res.reference.halted
                && res.control_token_sum == Nat::ONE
                && res.shadow_token_sum.is_zero()
                && if res.halted {
                    res.final_regs[CTS_REG_D].is_zero()
                        && res.final_regs[CTS_REG_M].is_zero()
                        && encode_cts_cursor(&prod_refs, res.reference.prod_idx)
                            .is_ok_and(|exp_c| res.final_regs[CTS_REG_C] == exp_c)
                } else {
                    true
                };
            Ok(json!({
                "halted": res.halted,
                "final_d": res.final_regs[CTS_REG_D].to_decimal_string(),
                "final_m": res.final_regs[CTS_REG_M].to_decimal_string(),
                "ref_halted": res.reference.halted,
                "ref_steps": res.reference.steps,
                "passes_used": res.tipl_passes,
                "exact_match": exact_match,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Compile readable TIPL source into a canonical `pid-tree-v1` program report.
#[pyfunction]
#[pyo3(signature = (source, *, limits=LimitsArg(Limits::default()), reduce_l1=false))]
pub(crate) fn compile_tipl_source(
    py: Python<'_>,
    source: &str,
    limits: LimitsArg,
    reduce_l1: bool,
) -> PyResult<Py<PyAny>> {
    let lim = limits.0;
    let src_owned = source.to_owned();
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let rep = core_compile_tipl_source(&src_owned, &lim, reduce_l1)?;
            serde_json::to_value(&rep).map_err(|e| format!("serialize failed: {e}"))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
