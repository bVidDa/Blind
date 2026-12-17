//! Shared PyO3 argument-parsing, JSON conversion, and IR helpers for `blind-py`.

use std::sync::{Arc, OnceLock};

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PySequence, PyString};
use serde_json::{json, Value};
use smallvec::SmallVec;

static JSON_DUMPS: OnceLock<Py<PyAny>> = OnceLock::new();
static JSON_LOADS: OnceLock<Py<PyAny>> = OnceLock::new();

pub(crate) fn json_dumps_fn(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(f) = JSON_DUMPS.get() {
        return Ok(f);
    }
    let f = py.import("json")?.getattr("dumps")?.unbind();
    let _ = JSON_DUMPS.set(f);
    Ok(JSON_DUMPS.get().unwrap())
}

pub(crate) fn json_loads_fn(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(f) = JSON_LOADS.get() {
        return Ok(f);
    }
    let f = py.import("json")?.getattr("loads")?.unbind();
    let _ = JSON_LOADS.set(f);
    Ok(JSON_LOADS.get().unwrap())
}

pub(crate) fn json_str_to_py(py: Python<'_>, s: &str) -> PyResult<Py<PyAny>> {
    Ok(json_loads_fn(py)?.bind(py).call1((s,))?.unbind())
}

pub(crate) fn value_to_py(py: Python<'_>, val: &Value) -> PyResult<Py<PyAny>> {
    let s = serde_json::to_string(val)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    json_str_to_py(py, &s)
}

pub(crate) fn parse_limits_str(s: &str) -> PyResult<(Limits, &'static str)> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok((Limits::l0(), "l0")),
        "l1" => Ok((Limits::l1(), "l1")),
        "d0" => Ok((Limits::d0(), "d0")),
        "l1h1_d0" | "l1h1d0" | "l1_d0" => Ok((Limits::l1h1_d0(), "l1h1_d0")),
        "canonical" | "full" | "default" | "unlimited" => Ok((Limits::default(), "canonical")),
        other => Err(PyValueError::new_err(format!(
            "unknown limits {other:?}; expected 'l0', 'l1', 'd0', 'l1h1_d0', or 'canonical'"
        ))),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LimitsArg(pub(crate) Limits);

impl<'py> FromPyObject<'py> for LimitsArg {
    fn extract_bound(ob: &Bound<'py, PyAny>) -> PyResult<Self> {
        if ob.is_none() {
            return Ok(Self(Limits::default()));
        }
        if let Ok(s) = ob.extract::<String>() {
            return Ok(Self(parse_limits_str(&s)?.0));
        }
        if let Ok(lim) = ob.extract::<PyRef<'py, crate::Limits>>() {
            return Ok(Self(lim.inner));
        }
        Err(PyTypeError::new_err(
            "limits must be 'l0', 'l1', 'd0', 'l1h1_d0', 'canonical', Limits, or None",
        ))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct StrictUsize(pub(crate) usize);

impl<'py> FromPyObject<'py> for StrictUsize {
    fn extract_bound(ob: &Bound<'py, PyAny>) -> PyResult<Self> {
        py_to_usize(ob, "argument").map(Self)
    }
}

pub(crate) fn py_to_u128(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u128> {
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

pub(crate) fn py_to_u64_dec(obj: &Bound<'_, PyAny>, name: &str, min_val: u64) -> PyResult<u64> {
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
        return Err(PyValueError::new_err(format!(
            "{name} must be >= {min_val}"
        )));
    }
    Ok(val)
}

pub(crate) fn py_to_usize(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<usize> {
    let u = crate::py_to_nonneg_u64(obj, name)?;
    usize::try_from(u).map_err(|_| PyValueError::new_err(format!("{name} exceeds usize")))
}

pub(crate) fn py_to_opt_usize(
    obj: Option<&Bound<'_, PyAny>>,
    name: &str,
) -> PyResult<Option<usize>> {
    let Some(v) = obj.filter(|x| !x.is_none()) else {
        return Ok(None);
    };
    py_to_usize(v, name).map(Some)
}

pub(crate) fn py_to_opt_bool(obj: Option<&Bound<'_, PyAny>>, name: &str) -> PyResult<Option<bool>> {
    let Some(v) = obj.filter(|x| !x.is_none()) else {
        return Ok(None);
    };
    if !v.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a bool or None"
        )));
    }
    v.extract::<bool>().map(Some)
}

pub(crate) fn extract_i64_vec(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<i64>> {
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

pub(crate) fn extract_pid_nat(pid: &Bound<'_, PyAny>) -> PyResult<Nat> {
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
    Ok(nat)
}

pub(crate) fn extract_u32_seq(obj: &Bound<'_, PyAny>) -> PyResult<Vec<u32>> {
    let seq = obj.downcast::<PySequence>()?;
    let len = seq.len()?;
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let item = seq.get_item(i)?;
        if item.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err("variable index must be an integer"));
        }
        out.push(item.extract::<u32>()?);
    }
    Ok(out)
}

pub(crate) fn extract_nat_vec(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<Nat>> {
    let mut out = Vec::new();
    for item_res in obj.try_iter()? {
        let item = item_res?;
        if item.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(format!(
                "{name} entries must be nonnegative integers"
            )));
        }
        let nat = if item.is_instance_of::<PyString>() {
            let s = item.extract::<String>()?;
            Nat::from_decimal_str(s.trim())
                .map_err(|e| PyValueError::new_err(format!("invalid {name} entry: {e}")))?
        } else {
            crate::py_to_nat(&item, true, &format!("{name} entries must be >= 0"))?
        };
        out.push(nat);
    }
    Ok(out)
}

pub(crate) fn extract_region(
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
    lim: &Limits,
) -> PyResult<(Arc<RegionIr>, usize, Option<String>)> {
    if program.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "program must be a positive PID or a sequence of (sources, guards, targets) ops",
        ));
    }
    if !program.is_instance_of::<PyString>() {
        if let Ok(seq) = program.downcast::<PySequence>() {
            let len = seq.len()?;
            let mut ops = Vec::with_capacity(len);
            let mut max_v = 0usize;
            for i in 0..len {
                let row = seq.get_item(i)?;
                let rseq = row.downcast::<PySequence>()?;
                if rseq.len()? != 3 {
                    return Err(PyValueError::new_err(
                        "each op must be a (sources, guards, targets) triple",
                    ));
                }
                let s = extract_u32_seq(&rseq.get_item(0)?)?;
                let g = extract_u32_seq(&rseq.get_item(1)?)?;
                let t = extract_u32_seq(&rseq.get_item(2)?)?;
                for &v in s.iter().chain(&g).chain(&t) {
                    max_v = max_v.max(v as usize + 1);
                }
                ops.push(CompactOp::from_slices(&s, &g, &t));
            }
            let eff_w = match width {
                Some(w) if w < max_v => {
                    return Err(PyValueError::new_err(format!(
                        "width {w} is smaller than maximum variable index + 1 ({max_v})"
                    )));
                }
                Some(w) => w,
                None => max_v,
            };
            return Ok((region_from_flat_ops(ops, eff_w), eff_w, None));
        }
    }

    let pid_nat = extract_pid_nat(program)?;
    let nodes = codec_decode(&pid_nat, lim, None)
        .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
    let ir = lower_tree(&nodes).map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
    let eff_w = match width {
        Some(w) if w < ir.width => {
            return Err(PyValueError::new_err(format!(
                "width {w} is smaller than decoded program width {}",
                ir.width
            )));
        }
        Some(w) => w,
        None => ir.width,
    };
    Ok((ir, eff_w, Some(pid_nat.to_decimal_string())))
}

pub(crate) fn extract_program(
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
    limits_str: &str,
) -> PyResult<(Vec<CompactOp>, usize, Option<String>)> {
    let lim = parse_limits_str(limits_str)?.0;
    let (ir, eff_w, pid_str) = extract_region(program, width, &lim)?;
    let flat = ir
        .flat_ops()
        .ok_or_else(|| PyValueError::new_err("program is not flat L0"))?;
    Ok((flat.to_vec(), eff_w, pid_str))
}

pub(crate) fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|op| {
            json!([
                op.src_slice().to_vec(),
                op.guard_slice().to_vec(),
                op.target_slice().to_vec(),
            ])
        })
        .collect()
}

pub(crate) fn encode_l0_ops_pid(ops: &[CompactOp]) -> Option<String> {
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
