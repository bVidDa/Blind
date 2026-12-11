//! Wave 49–52 PyO3 bindings (`build_universal_l0`, `fuse_relays`,
//! `census_depth1_frontier`, `ehrhart_hrep`).

use blind_bigint::{Nat, SignedInt};
use blind_codec::Row;
use blind_core::hierarchy::census_depth1_frontier as core_census_depth1;
use blind_core::l0::relay_fusion::{classify_ops_monotonicity, fuse_relays as core_fuse_relays};
use blind_core::l0::universal_l0::{
    build_universal_l0 as core_build_universal_l0, compile_minsky_to_l0,
    export_lean4_jzdec_soundness, minsky_add_machine, minsky_double_machine,
};
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, parse_signed_decimal, HPolytope,
};
use blind_ir::CompactOp;
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool};
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::sync::OnceLock;

static JSON_LOADS: OnceLock<Py<PyAny>> = OnceLock::new();

fn json_loads_fn(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(f) = JSON_LOADS.get() {
        return Ok(f);
    }
    let f = py.import("json")?.getattr("loads")?.unbind();
    let _ = JSON_LOADS.set(f);
    Ok(JSON_LOADS.get().unwrap())
}

fn value_to_py(py: Python<'_>, val: &Value) -> PyResult<Py<PyAny>> {
    let s = serde_json::to_string(val)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((s,))?.unbind())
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
    if obj.is_instance_of::<pyo3::types::PyInt>() {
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

/// Build the constructive Universal Guardless L0 Machine (`PID_universal(L0)`) or Minsky preset.
#[pyfunction]
#[pyo3(signature = (*, lean4=false, preset="universal"))]
pub(crate) fn build_universal_l0(py: Python<'_>, lean4: bool, preset: &str) -> PyResult<Py<PyAny>> {
    let preset_owned = preset.to_owned();
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let (num_regs, program, compiled) = match preset_owned.as_str() {
                "universal" => {
                    let u = core_build_universal_l0()?;
                    (u.num_regs, u.program, u.compiled)
                }
                "minsky_add" => {
                    let (r, p) = minsky_add_machine();
                    let c = compile_minsky_to_l0(r, &p)?;
                    (r, p, c)
                }
                "minsky_double" => {
                    let (r, p) = minsky_double_machine();
                    let c = compile_minsky_to_l0(r, &p)?;
                    (r, p, c)
                }
                other => {
                    return Err(format!(
                        "unknown preset {other:?}; expected 'universal', 'minsky_add', or 'minsky_double'"
                    ))
                }
            };
            let mut out = json!({
                "pid": compiled.pid_dec,
                "pid_bits": compiled.pid_bits,
                "ops_count": compiled.ops_count,
                "width": compiled.width,
                "guard_count": compiled.guard_count,
                "minsky_states": program.len(),
                "minsky_regs": num_regs,
                "reg_vars": compiled.reg_vars,
                "state_vars": compiled.state_vars,
                "halt_var": compiled.halt_var,
            });
            if lean4 {
                let src = export_lean4_jzdec_soundness(num_regs, &program)?;
                if let Value::Object(ref mut map) = out {
                    map.insert("lean4".to_string(), Value::String(src));
                }
            }
            Ok(out)
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

fn extract_u32_role(obj: &Bound<'_, PyAny>, ctx: &str) -> PyResult<SmallVec<[u32; 2]>> {
    let mut out = SmallVec::new();
    for item in obj.try_iter()? {
        let el = item?;
        if el.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(format!(
                "{ctx} entries must be integers"
            )));
        }
        let v: i64 = el
            .extract()
            .map_err(|_| PyTypeError::new_err(format!("{ctx} entries must be integers")))?;
        if v < 0 || v > i64::from(u32::MAX) {
            return Err(PyValueError::new_err(format!(
                "{ctx} entry {v} out of u32 range"
            )));
        }
        out.push(v as u32);
    }
    Ok(out)
}

/// Pure internal L0 RelayFusion analysis & reduction pass + static monotonicity classification.
#[pyfunction]
#[pyo3(signature = (ops, initial))]
pub(crate) fn fuse_relays(
    py: Python<'_>,
    ops: &Bound<'_, PyAny>,
    initial: &Bound<'_, PyAny>,
) -> PyResult<Py<PyAny>> {
    let mut init_vec: Vec<Nat> = Vec::new();
    for item in initial.try_iter()? {
        init_vec.push(crate::py_to_nat(
            &item?,
            true,
            "initial values must be >= 0",
        )?);
    }
    let width = init_vec.len();

    let mut compact_ops: Vec<CompactOp> = Vec::new();
    for (idx, row_res) in ops.try_iter()?.enumerate() {
        let row_obj = row_res?;
        let mut parts: SmallVec<[Bound<'_, PyAny>; 3]> = SmallVec::new();
        for p in row_obj.try_iter()? {
            parts.push(p?);
        }
        if parts.len() != 3 {
            return Err(PyValueError::new_err(format!(
                "ops[{idx}] must be a 3-tuple (sources, guards, targets)"
            )));
        }
        let srcs = extract_u32_role(&parts[0], &format!("ops[{idx}].sources"))?;
        let guards = extract_u32_role(&parts[1], &format!("ops[{idx}].guards"))?;
        let tgts = extract_u32_role(&parts[2], &format!("ops[{idx}].targets"))?;
        if srcs.is_empty() || srcs.len() > 2 || guards.len() > 2 || tgts.len() > 2 {
            return Err(PyValueError::new_err(format!(
                "ops[{idx}] role arity invalid (1<=src<=2, guard<=2, target<=2)"
            )));
        }
        for &v in srcs.iter().chain(guards.iter()).chain(tgts.iter()) {
            if (v as usize) >= width {
                return Err(PyValueError::new_err(format!(
                    "ops[{idx}] variable {v} out of range for initial width {width}"
                )));
            }
        }
        let row = Row::new(srcs.clone(), guards.clone(), tgts.clone());
        row.validate_disjoint()
            .map_err(|e| PyValueError::new_err(format!("ops[{idx}]: {e}")))?;
        compact_ops.push(CompactOp::from_slices(&srcs, &guards, &tgts));
    }

    let val = py.allow_threads(|| {
        let res = core_fuse_relays(&compact_ops, width, &init_vec);
        let mono = classify_ops_monotonicity(&compact_ops, width);
        let fused_json: Vec<Value> = res
            .fused_ops
            .iter()
            .map(|op| {
                json!([
                    op.src_slice().to_vec(),
                    op.guard_slice().to_vec(),
                    op.target_slice().to_vec(),
                ])
            })
            .collect();
        json!({
            "original_width": res.orig_width,
            "reduced_width": res.real_vars.len(),
            "relay_vars": res.relay_vars,
            "cut_zero_vars": res.cut_zero_vars,
            "ping_pong_pairs": res.ping_pong_pairs,
            "real_vars": res.real_vars,
            "core_vars": res.core_vars,
            "fused_ops": fused_json,
            "monotonicity": mono.as_str(),
            "verified_parity": res.verified_parity,
        })
    });
    value_to_py(py, &val)
}

/// Deterministic `depth >= 1` (`CALL`) compositional frontier census over `[start, start + count)`.
#[pyfunction]
#[pyo3(signature = (start, count, *, sample_init=None))]
pub(crate) fn census_depth1_frontier(
    py: Python<'_>,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    sample_init: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let start_u = crate::py_to_nonneg_u64(start, "start")?;
    if start_u == 0 {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u = crate::py_to_nonneg_u64(count, "count")?;
    let mut seed: Vec<u64> = Vec::new();
    if let Some(si) = sample_init.filter(|x| !x.is_none()) {
        for (i, item) in si.try_iter()?.enumerate() {
            seed.push(crate::py_to_nonneg_u64(
                &item?,
                &format!("sample_init[{i}]"),
            )?);
        }
    }
    let summary = py.allow_threads(|| core_census_depth1(start_u, count_u, &seed));
    let val = serde_json::to_value(&summary)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    value_to_py(py, &val)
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
