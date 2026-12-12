//! Wave 53–56 PyO3 bindings (`prime_decompose`, `hunt_prime_frontier`,
//! `verify_multiloc_its`, `flatten_l1_to_l0`, `hoist_hierarchy_info`).

use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::hierarchy::l1_flatten::flatten_l1_to_l0 as core_flatten_l1_to_l0;
use blind_core::its::{
    verify_multiloc_its as core_verify_multiloc_its, MultiLocCert, MultiLocSpec, MultiLocVerdict,
};
use blind_core::l0::prime_frontier::hunt_prime_frontier as core_hunt_prime_frontier;
use blind_ir::{
    analyze_hoist_plan, asymptotic_conjugacy_l0, lower_tree, prime_factorize_l0,
    verify_hoist_soundness, CompactOp,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyDict, PyString};
use serde_json::{json, Map, Value};
use smallvec::SmallVec;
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

fn value_to_py(py: Python<'_>, val: &Value) -> PyResult<Py<PyAny>> {
    let s = serde_json::to_string(val)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((s,))?.unbind())
}

fn hex16(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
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

/// 3-level Prime PID Sieve decomposition (Level 1 StrictEq, Level 2 PrimeFactorization,
/// optional Level 3 AsymptoticConjugacy) for a flat L0 PID.
#[pyfunction]
#[pyo3(signature = (pid, include_asymptotic=false))]
pub(crate) fn prime_decompose(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    include_asymptotic: bool,
) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let nodes = codec_decode(&pid_nat, &Limits::l0(), None).map_err(|e| e.to_string())?;
            let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
            let raw_ops = ir
                .flat_ops()
                .ok_or_else(|| "prime_decompose requires a flat L0 PID".to_string())?;
            let fact = prime_factorize_l0(raw_ops, ir.width);
            let strict_pid = encode_l0_ops_pid(&fact.strict.ops);
            let factors_json: Vec<Value> = fact
                .factors
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    json!({
                        "index": idx,
                        "vars": f.orig_vars,
                        "op_count": f.normal_form.ops.len(),
                        "strict_hash": hex16(&f.normal_form.strict_hash),
                        "canonical_pid": encode_l0_ops_pid(&f.normal_form.ops),
                        "ops": ops_to_json(&f.normal_form.ops),
                    })
                })
                .collect();
            let guards_json: Vec<Value> = fact
                .const_guards
                .iter()
                .map(|g| {
                    json!({
                        "var": g.guard_var,
                        "branch_if_zero": {
                            "op_count": g.branch_if_zero.ops.len(),
                            "strict_hash": hex16(&g.branch_if_zero.strict_hash),
                            "canonical_pid": encode_l0_ops_pid(&g.branch_if_zero.ops),
                        },
                        "branch_if_pos": {
                            "op_count": g.branch_if_pos.ops.len(),
                            "strict_hash": hex16(&g.branch_if_pos.strict_hash),
                            "canonical_pid": encode_l0_ops_pid(&g.branch_if_pos.ops),
                        },
                    })
                })
                .collect();
            let asymp_json = if include_asymptotic {
                let a = asymptotic_conjugacy_l0(raw_ops, ir.width);
                json!({
                    "asymptotic_min_rotation_hash": a.asymptotic_min_rotation_hash.as_ref().map(hex16),
                    "best_rotation": a.best_rotation,
                    "rotations_checked": a.rotations_checked,
                    "warning": "Asymptotic conjugacy only — NEVER valid for direct STOP or single-pass apply equivalence.",
                })
            } else {
                Value::Null
            };
            Ok(json!({
                "pid": pid_nat.to_decimal_string(),
                "width": ir.width,
                "raw_op_count": raw_ops.len(),
                "raw_ops": ops_to_json(raw_ops),
                "strict": {
                    "strict_hash": hex16(&fact.strict.strict_hash),
                    "canonical_pid": strict_pid,
                    "op_count": fact.strict.ops.len(),
                    "active_width": fact.strict.active_width,
                    "canonical_to_orig": fact.strict.canonical_to_orig,
                    "ops": ops_to_json(&fact.strict.ops),
                    "removed_dead_ops": fact.strict.removed_dead_ops,
                    "removed_dead_targets": fact.strict.removed_dead_targets,
                    "commuted_swaps": fact.strict.commuted_swaps,
                    "fixpoint_iters": fact.strict.fixpoint_iters,
                    "is_strictly_reduced": fact.strict.is_strictly_reduced(),
                },
                "factorization": {
                    "is_irreducible_prime": fact.is_irreducible_prime,
                    "factors": factors_json,
                    "passive_sinks": fact.passive_sinks,
                    "const_guards": guards_json,
                },
                "asymptotic": asymp_json,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Fast exact L0 Prime PID Frontier scanner over `[start, start + count)`.
#[pyfunction]
#[pyo3(signature = (start, count, prove_primes=false))]
pub(crate) fn hunt_prime_frontier(
    py: Python<'_>,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    prove_primes: bool,
) -> PyResult<Py<PyAny>> {
    let start_u = crate::py_to_nonneg_u64(start, "start")?;
    if start_u == 0 {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u = crate::py_to_nonneg_u64(count, "count")?;
    let report = py.allow_threads(|| core_hunt_prime_frontier(start_u, count_u, prove_primes));
    let val = serde_json::to_value(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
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

/// Flatten a single-CALL L1 PID into an exact 1-token JZDEC stuttering flat L0 program.
#[pyfunction]
#[pyo3(signature = (pid))]
pub(crate) fn flatten_l1_to_l0(py: Python<'_>, pid: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let val = py
        .allow_threads(|| -> Result<Option<Value>, String> {
            let nodes =
                codec_decode(&pid_nat, &Limits::default(), None).map_err(|e| e.to_string())?;
            let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
            let Some(flat) = core_flatten_l1_to_l0(&ir) else {
                return Ok(None);
            };
            Ok(Some(json!({
                "pid": pid_nat.to_decimal_string(),
                "pid_dec": flat.pid_dec,
                "orig_width": ir.width,
                "flat_width": flat.flat_width,
                "orig_to_flat": flat.orig_to_flat,
                "phase_one_var": flat.phase_one_var,
                "phase_active_var": flat.phase_active_var,
                "flat_op_count": flat.flat_ops.len(),
                "flat_ops": ops_to_json(&flat.flat_ops),
            })))
        })
        .map_err(PyValueError::new_err)?;
    match val {
        Some(v) => value_to_py(py, &v),
        None => Ok(py.None()),
    }
}

/// Analyze cross-level L1/L2/L3 Mazurkiewicz hoisting & sibling fusion plan for a PID.
#[pyfunction]
#[pyo3(signature = (pid))]
pub(crate) fn hoist_hierarchy_info(py: Python<'_>, pid: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let nodes =
                codec_decode(&pid_nat, &Limits::default(), None).map_err(|e| e.to_string())?;
            let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
            let plan = analyze_hoist_plan(&ir);
            let verified_sound = verify_hoist_soundness(&ir, &plan);
            let hoisted_json: Vec<Value> = plan
                .hoisted
                .iter()
                .map(|hb| {
                    json!({
                        "source_depth": hb.source_depth,
                        "call_path": hb.call_path,
                        "local_to_root": hb.local_to_root,
                        "trip_law": hb.trip_law,
                        "sub_hash": hex16(&hb.sub_hash),
                    })
                })
                .collect();
            Ok(json!({
                "pid": pid_nat.to_decimal_string(),
                "depth": ir.depth,
                "has_calls": ir.has_calls,
                "transformed": plan.transformed,
                "verified_sound": verified_sound,
                "hoisted_blocks": plan.hoisted_blocks,
                "fused_blocks": plan.fused_blocks,
                "original_width": plan.original_width,
                "residual_width": plan.residual_width,
                "orig_hash": hex16(&plan.orig_hash),
                "residual_hash": plan.residual_region.ir_hash.to_hex(),
                "hoisted": hoisted_json,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
