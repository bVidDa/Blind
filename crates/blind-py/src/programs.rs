//! Program analysis, universality, hierarchy reduction, TIPL compiler, and structured query PyO3 bindings:
//! `build_universal_l0`, `build_universal_cts_l0`, `eval_universal_cts_l0`, `compile_tipl_source`,
//! `fuse_relays`, `census_depth1_frontier`, `flatten_l1_to_l0`, `hoist_hierarchy_info`,
//! `reduce_l1_to_l0`, `query_programs`.

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits, Row};
use blind_core::hierarchy::l1_flatten::flatten_l1_to_l0 as core_flatten_l1_to_l0;
use blind_core::hierarchy::{
    census_depth1_frontier as core_census_depth1, emit_lean4_l1_reduce,
    reduce_l1_to_l0 as core_reduce_l1_to_l0, L1ReduceRegime,
};
use blind_core::l0::relay_fusion::{classify_ops_monotonicity, fuse_relays as core_fuse_relays};
use blind_core::l0::universal_l0::{
    build_universal_l0 as core_build_universal_l0, compile_minsky_to_l0,
    export_lean4_jzdec_soundness, minsky_add_machine, minsky_double_machine,
};
use blind_core::l0::{
    build_universal_cts_l0 as core_build_universal_cts_l0,
    eval_universal_cts_l0 as core_eval_universal_cts_l0, export_lean4_universal_cts_soundness,
    query_programs_l0, BlindQuerySpec, CTS_REG_D, CTS_REG_M,
};
use blind_core::tipl_parse::compile_tipl_source as core_compile_tipl_source;
use blind_dispatch::universal::{
    champion_catalog_report, l1h1_d0_decidable_lean4_report, two_op_decidable_lean4_report,
    universal_bct_build_report, universal_bct_eval_report, universal_rc2cm_build_report,
    universal_rc2cm_eval_report, universal_rc2cm_lean4_report,
};
use blind_ir::{analyze_hoist_plan, lower_tree, verify_hoist_soundness, CompactOp};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyDict, PyString};
use serde_json::{json, Value};
use smallvec::SmallVec;

use crate::py_util::{
    extract_pid_nat, ops_to_json, py_to_opt_bool, py_to_opt_usize, py_to_u64_dec, value_to_py,
    LimitsArg, StrictUsize,
};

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

/// Build the 340-bit guarded native Bitwise Cyclic Tag (BCT) Universal L0 record.
#[pyfunction]
#[pyo3(signature = (*, lean4=false, one_op_bound_lean4=false))]
pub(crate) fn build_universal_bct_l0(
    py: Python<'_>,
    lean4: bool,
    one_op_bound_lean4: bool,
) -> PyResult<Py<PyAny>> {
    let val = py
        .allow_threads(|| {
            universal_bct_build_report(&json!({
                "lean4": lean4,
                "one_op_bound_lean4": one_op_bound_lean4,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Evaluate a Bitwise Cyclic Tag program `(prog_bits, init_data)` on the Universal BCT L0 PID.
#[pyfunction]
#[pyo3(signature = (prog_bits, init_data, *, max_steps=StrictUsize(50000)))]
pub(crate) fn eval_universal_bct_l0(
    py: Python<'_>,
    prog_bits: &str,
    init_data: &str,
    max_steps: StrictUsize,
) -> PyResult<Py<PyAny>> {
    let prog_owned = prog_bits.to_owned();
    let init_owned = init_data.to_owned();
    let max_bct_steps = max_steps.0;
    let val = py
        .allow_threads(|| {
            universal_bct_eval_report(&json!({
                "prog_bits": prog_owned,
                "init_data": init_owned,
                "max_steps": max_bct_steps,
            }))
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
            Ok(json!({
                "halted": res.halted,
                "at_cts_boundary": res.at_cts_boundary,
                "cts_steps_completed": res.cts_steps_completed,
                "final_d": res.final_regs[CTS_REG_D].to_decimal_string(),
                "final_m": res.final_regs[CTS_REG_M].to_decimal_string(),
                "final_data": res.final_data,
                "ref_halted": res.reference.halted,
                "ref_steps": res.reference.steps,
                "passes_used": res.tipl_passes,
                "pool_agreed": res.pool_agreed,
                "exact_match": res.exact_match,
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
        json!({
            "original_width": res.orig_width,
            "reduced_width": res.real_vars.len(),
            "relay_vars": res.relay_vars,
            "cut_zero_vars": res.cut_zero_vars,
            "ping_pong_pairs": res.ping_pong_pairs,
            "real_vars": res.real_vars,
            "core_vars": res.core_vars,
            "fused_ops": ops_to_json(&res.fused_ops),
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
                        "sub_hash": crate::hex16(&hb.sub_hash),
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
                "orig_hash": crate::hex16(&plan.orig_hash),
                "residual_hash": plan.residual_region.ir_hash.to_hex(),
                "hoisted": hoisted_json,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Exact symbolic `L1 -> L0` reduction with optional zero-axiom Lean 4.37.0 equivalence proof.
#[pyfunction]
#[pyo3(signature = (pid, *, lean4=false, limits=LimitsArg(Limits::default())))]
pub(crate) fn reduce_l1_to_l0(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    lean4: bool,
    limits: LimitsArg,
) -> PyResult<Option<Py<PyAny>>> {
    let pid_nat = extract_pid_nat(pid)?;
    let lim = limits.0;
    let nodes = codec_decode(&pid_nat, &lim, None)
        .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
    let ir = lower_tree(&nodes).map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;

    let opt_val = py.allow_threads(|| {
        let red = core_reduce_l1_to_l0(&ir)?;
        let regime = match red.regime {
            L1ReduceRegime::DeadCallElim => "DeadCallElim",
            L1ReduceRegime::IdempotentPreGuard => "IdempotentPreGuard",
            L1ReduceRegime::IdempotentGuardRelay => "IdempotentGuardRelay",
            L1ReduceRegime::StutteringFlatten => "StutteringFlatten",
        };
        let lean4_src = if lean4 {
            emit_lean4_l1_reduce(&ir, &red)
        } else {
            None
        };
        Some(json!({
            "regime": regime,
            "pid": red.pid_dec,
            "flat_width": red.flat_width,
            "orig_to_flat": red.orig_to_flat,
            "extra_vars": red.extra_vars,
            "relay_var": red.relay_var(),
            "lean4": lean4_src,
        }))
    });
    opt_val.map(|v| value_to_py(py, &v)).transpose()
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

fn py_minsky_instr_to_json(obj: &Bound<'_, PyAny>, idx: usize) -> PyResult<Value> {
    if obj.is_instance_of::<PyString>() {
        return Ok(Value::String(obj.extract::<String>()?));
    }
    if let Ok(dict) = obj.downcast::<PyDict>() {
        let mut map = serde_json::Map::new();
        for (k, v) in dict.iter() {
            let key: String = k.extract().map_err(|_| {
                PyTypeError::new_err(format!("program[{idx}] keys must be strings"))
            })?;
            let jv = if v.is_instance_of::<PyString>() {
                Value::String(v.extract::<String>()?)
            } else {
                let u = crate::py_to_nonneg_u64(&v, &format!("program[{idx}].{key}"))?;
                json!(u)
            };
            map.insert(key, jv);
        }
        return Ok(Value::Object(map));
    }
    let mut arr: Vec<Value> = Vec::new();
    for (j, item_res) in obj.try_iter()?.enumerate() {
        let el = item_res?;
        if j == 0 && el.is_instance_of::<PyString>() {
            arr.push(Value::String(el.extract::<String>()?));
        } else {
            let u = crate::py_to_nonneg_u64(&el, &format!("program[{idx}][{j}]"))?;
            arr.push(json!(u));
        }
    }
    Ok(Value::Array(arr))
}

/// Build a verified `U-RC2CM` `L1` universal machine (`"canon"`, `"tight"`, or `"d0"`).
#[pyfunction]
#[pyo3(signature = (variant="canon", *, lean4=false))]
pub(crate) fn build_universal_rc2cm(
    py: Python<'_>,
    variant: &str,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let variant_owned = variant.to_owned();
    let val = py
        .allow_threads(|| {
            universal_rc2cm_build_report(&json!({
                "variant": variant_owned,
                "lean4": lean4,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Evaluate a 2-counter Minsky machine program on `U-RC2CM` (`"canon"`, `"tight"`, or `"d0"`).
#[pyfunction]
#[pyo3(signature = (program, init_c1=0, init_c2=0, *, variant="canon", max_steps=StrictUsize(1000)))]
pub(crate) fn eval_universal_rc2cm(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    init_c1: u64,
    init_c2: u64,
    variant: &str,
    max_steps: StrictUsize,
) -> PyResult<Py<PyAny>> {
    if program.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(
            "program must be an iterable of Minsky instructions",
        ));
    }
    let mut prog_json = Vec::new();
    for (idx, item_res) in program.try_iter()?.enumerate() {
        prog_json.push(py_minsky_instr_to_json(&item_res?, idx)?);
    }
    let variant_owned = variant.to_owned();
    let max_s = max_steps.0;
    let val = py
        .allow_threads(|| {
            universal_rc2cm_eval_report(&json!({
                "variant": variant_owned,
                "program": prog_json,
                "init_c1": init_c1,
                "init_c2": init_c2,
                "max_steps": max_s,
            }))
        })
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}

/// Export standalone Lean 4.37.0 soundness proof for `U-RC2CM` (`"canon"` or `"d0"`).
#[pyfunction]
#[pyo3(signature = (variant="canon"))]
pub(crate) fn export_universal_rc2cm_lean4(py: Python<'_>, variant: &str) -> PyResult<String> {
    let variant_owned = variant.to_owned();
    let rep = py
        .allow_threads(|| universal_rc2cm_lean4_report(&json!({ "variant": variant_owned })))
        .map_err(PyValueError::new_err)?;
    rep.get("lean4")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| PyRuntimeError::new_err("missing 'lean4' field in report"))
}

/// Return the verified catalog of 13 minimal Blind TIPL champion programs.
#[pyfunction]
pub(crate) fn champion_catalog(py: Python<'_>) -> PyResult<Py<PyAny>> {
    let val = py
        .allow_threads(champion_catalog_report)
        .map_err(PyRuntimeError::new_err)?;
    value_to_py(py, &val)
}

/// Export the standalone Lean 4.37.0 `k >= 3` theorem discharging all 771 `k = 2` L0 primes.
#[pyfunction]
pub(crate) fn export_two_op_decidable_lean4(py: Python<'_>) -> PyResult<String> {
    let rep = py
        .allow_threads(two_op_decidable_lean4_report)
        .map_err(PyRuntimeError::new_err)?;
    rep.get("lean4")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| PyRuntimeError::new_err("missing 'lean4' field in report"))
}

/// Export the standalone Lean 4.37.0 `L1H1-D0` `|B| = 1` decidability dichotomy module.
#[pyfunction]
pub(crate) fn export_l1h1_d0_decidable_lean4(py: Python<'_>) -> PyResult<String> {
    let rep = py
        .allow_threads(l1h1_d0_decidable_lean4_report)
        .map_err(PyRuntimeError::new_err)?;
    rep.get("lean4")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| PyRuntimeError::new_err("missing 'lean4' field in report"))
}
