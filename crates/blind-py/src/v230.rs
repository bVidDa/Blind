//! Blind v2.3.0 PyO3 bindings with 100% parity to `blind-ffi` (`v230.rs`):
//! - Wave 69: `inverse_search_hier`, `reduce_l1_to_l0`
//! - Wave 70: `past_age`, `hier_backward_basin_prove`
//! - Wave 71: `build_phase_atlas`, `phase_atlas_classify`
//! - Wave 72: `save_prime_atlas_disk`, `load_prime_atlas_disk`, `save_phase_atlas_disk`,
//!   `load_phase_atlas_disk`, `save_quotient_disk`, `lookup_quotient_disk`

use std::path::PathBuf;
use std::sync::{Arc, OnceLock};

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::{
    emit_lean4_l1_reduce, reduce_l1_to_l0 as core_reduce_l1_to_l0, L1ReduceRegime,
};
use blind_core::l0::{
    build_phase_atlas as core_build_phase_atlas, emit_lean4_phase_atlas_region,
    emit_smt2_phase_atlas_region, try_prove_never_hier_backward_basin, HierBackwardBasinKind,
    PhaseAtlas, PhaseCertKind, PhaseKind,
};
use blind_core::proof_cert::hier_past_lean4::emit_lean4_hier_backward_basin;
use blind_core::Pool;
use blind_ir::past::{compute_past_age_region, AgeKind};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use blind_store::{
    behavioral_hash_ir, inverse_search_hier as store_inverse_search_hier, DiskStore, PartialIoPair,
    PrimeAtlas, QuotientRecord,
};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PySequence, PyString};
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

fn parse_limits_str(s: &str) -> PyResult<(Limits, &'static str)> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok((Limits::l0(), "l0")),
        "d0" => Ok((Limits::d0(), "d0")),
        "canonical" | "full" | "default" | "unlimited" => Ok((Limits::default(), "canonical")),
        other => Err(PyValueError::new_err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        ))),
    }
}

fn limits_to_tag(lim: &Limits) -> u8 {
    if *lim == Limits::default() {
        0
    } else if *lim == Limits::l0() {
        1
    } else if *lim == Limits::d0() {
        2
    } else {
        3
    }
}

pub(crate) struct LimitsArg(Limits);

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
            "limits must be 'l0', 'd0', 'canonical', Limits, or None",
        ))
    }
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

fn extract_pid_nat(pid: &Bound<'_, PyAny>) -> PyResult<Nat> {
    if pid.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err("pid must be a positive integer or decimal string"));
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

fn extract_u32_vec(obj: &Bound<'_, PyAny>) -> PyResult<Vec<u32>> {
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

fn extract_region(program: &Bound<'_, PyAny>, lim: &Limits) -> PyResult<(Arc<RegionIr>, Option<Nat>)> {
    if program.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "pid must be a positive integer, decimal string, or sequence of ops",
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
                let s = extract_u32_vec(&rseq.get_item(0)?)?;
                let g = extract_u32_vec(&rseq.get_item(1)?)?;
                let t = extract_u32_vec(&rseq.get_item(2)?)?;
                for &v in s.iter().chain(&g).chain(&t) {
                    max_v = max_v.max(v as usize + 1);
                }
                ops.push(CompactOp::from_slices(&s, &g, &t));
            }
            return Ok((region_from_flat_ops(ops, max_v), None));
        }
    }
    let pid_nat = extract_pid_nat(program)?;
    let nodes = codec_decode(&pid_nat, lim, None)
        .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
    let ir = lower_tree(&nodes).map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
    Ok((ir, Some(pid_nat)))
}

fn extract_nat_vec(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<Nat>> {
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

fn phase_label(phase: PhaseKind) -> &'static str {
    match phase {
        PhaseKind::Halts { .. } => "Halts",
        PhaseKind::Periodic { .. } => "Periodic",
        PhaseKind::Diverges { .. } => "Diverges",
        PhaseKind::NeverHalt => "NeverHalt",
        PhaseKind::Open => "Open",
    }
}

fn phase_param_json(phase: PhaseKind) -> Value {
    match phase {
        PhaseKind::Halts { exact_bound } => json!(exact_bound),
        PhaseKind::Periodic { period } => json!(period),
        PhaseKind::Diverges { growth_degree } => json!(growth_degree),
        PhaseKind::NeverHalt | PhaseKind::Open => Value::Null,
    }
}

fn cert_kind_label(kind: PhaseCertKind) -> &'static str {
    match kind {
        PhaseCertKind::LinearMatrix => "LinearMatrix",
        PhaseCertKind::CyclicCone => "CyclicCone",
        PhaseCertKind::TransientSubCone => "TransientSubCone",
        PhaseCertKind::EuclideanReflect => "EuclideanReflect",
        PhaseCertKind::BackwardBasin => "BackwardBasin",
        PhaseCertKind::Open => "Open",
    }
}

fn rat_json(pair: &(Nat, Nat)) -> Value {
    json!({
        "num": pair.0.to_decimal_string(),
        "den": pair.1.to_decimal_string(),
    })
}

fn phase_atlas_to_json(
    atlas: &PhaseAtlas,
    lean4: Option<Vec<String>>,
    smt2: Option<Vec<String>>,
) -> Value {
    let regions: Vec<Value> = atlas
        .regions
        .iter()
        .map(|r| {
            let ineqs: Vec<Value> = r
                .cone
                .ineqs
                .iter()
                .map(|(expr, strict)| {
                    json!({
                        "coeffs": &expr.c[..r.cone.k],
                        "strict": *strict,
                    })
                })
                .collect();
            json!({
                "phase": phase_label(r.phase),
                "phase_param": phase_param_json(r.phase),
                "cert_kind": cert_kind_label(r.cert_kind),
                "zero_mask": r.cone.zero_mask,
                "pos_mask": r.cone.pos_mask,
                "ineqs": ineqs,
                "density": {
                    "num": r.density_num.to_decimal_string(),
                    "den": r.density_den.to_decimal_string(),
                },
            })
        })
        .collect();
    json!({
        "width": atlas.width,
        "stop_variable": atlas.stop_var,
        "region_count": atlas.regions.len(),
        "regions": regions,
        "halt_density": rat_json(&atlas.halt_density),
        "cycle_density": rat_json(&atlas.cycle_density),
        "div_density": rat_json(&atlas.div_density),
        "never_density": rat_json(&atlas.never_density),
        "open_density": rat_json(&atlas.open_density),
        "has_backward_basin": atlas.backward_basin.is_some(),
        "lean4": lean4,
        "smt2": smt2,
    })
}

fn prime_atlas_to_json(atlas: &PrimeAtlas, p0_u: u128, count: u64) -> Value {
    let st = atlas.stats();
    let entries: Vec<Value> = atlas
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
        "entries": entries,
    })
}

/// Hierarchical `CALL`-Lift Inverse Program Synthesis over `PrimeAtlas` (supports `None` wildcards).
#[pyfunction]
#[pyo3(signature = (pairs, *, p0=None, count=10000, max_timer=64, allow_guarded=true))]
pub(crate) fn inverse_search_hier(
    py: Python<'_>,
    pairs: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    max_timer: u64,
    allow_guarded: bool,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let mut parsed_pairs: Vec<PartialIoPair> = Vec::new();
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
        let mut input = Vec::new();
        for x in items[0].try_iter()? {
            input.push(crate::py_to_nonneg_u64(&x?, "pairs input")?);
        }
        let mut output = Vec::new();
        for x in items[1].try_iter()? {
            let elem = x?;
            if elem.is_none() {
                output.push(None);
            } else {
                output.push(Some(crate::py_to_nonneg_u64(&elem, "pairs output")?));
            }
        }
        parsed_pairs.push(PartialIoPair { input, output });
    }
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, "l0");
        let res = store_inverse_search_hier(&atlas, &parsed_pairs, max_timer, allow_guarded);
        json!({
            "found": res.found,
            "pid": res.pid,
            "kind": res.kind,
            "timer": res.timer,
            "counter": res.counter,
            "guard": res.guard,
            "body_pid": res.body_pid,
            "order": res.order,
            "verified_pairs": res.verified_pairs,
            "candidates_checked": res.candidates_checked,
        })
    });
    value_to_py(py, &val)
}

/// Exact symbolic `L1 -> L0` reduction with optional zero-axiom Lean 4.36.0 equivalence proof.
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
            "lean4": lean4_src,
        }))
    });
    opt_val.map(|v| value_to_py(py, &v)).transpose()
}

/// Exact backward age computation (`P^{-T}(state)`) with affine spine acceleration up to `10^18+`.
#[pyfunction]
#[pyo3(signature = (pid, state, *, limits=LimitsArg(Limits::l0()), max_steps=64))]
pub(crate) fn past_age(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    state: &Bound<'_, PyAny>,
    limits: LimitsArg,
    max_steps: usize,
) -> PyResult<Py<PyAny>> {
    let (ir, _) = extract_region(pid, &limits.0)?;
    let mut state_nat = extract_nat_vec(state, "state")?;
    if state_nat.len() > ir.width {
        return Err(PyValueError::new_err(format!(
            "state length {} exceeds program width {}",
            state_nat.len(),
            ir.width
        )));
    }
    state_nat.resize(ir.width, Nat::ZERO);

    let val = py.allow_threads(|| {
        let res = compute_past_age_region(&ir, &state_nat, max_steps);
        let kind = match res.kind {
            AgeKind::GardenOfEden => "GardenOfEden",
            AgeKind::ExactFinite => "ExactFinite",
            AgeKind::InfiniteCycle => "InfiniteCycle",
            AgeKind::InfiniteRay => "InfiniteRay",
            AgeKind::Unknown => "Unknown",
        };
        let age = res.age.map(|n| n.to_decimal_string());
        let primordial = res
            .primordial
            .map(|v| v.iter().map(Nat::to_decimal_string).collect::<Vec<_>>());
        json!({
            "kind": kind,
            "age": age,
            "primordial": primordial,
            "cycle_period": res.cycle_period,
            "accelerated_steps": res.accelerated_steps.to_decimal_string(),
            "spine_steps": res.spine_steps,
        })
    });
    value_to_py(py, &val)
}

/// Hierarchical Axiom 18 (`HierBackwardBasinCert`) non-termination prover for depth-1 `CALL` programs.
#[pyfunction]
#[pyo3(signature = (pid, initial, stop_variable=0, *, lean4=false))]
pub(crate) fn hier_backward_basin_prove(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    initial: &Bound<'_, PyAny>,
    stop_variable: usize,
    lean4: bool,
) -> PyResult<Option<Py<PyAny>>> {
    let pid_nat = extract_pid_nat(pid)?;
    let nodes = codec_decode(&pid_nat, &Limits::default(), None)
        .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
    let ir = lower_tree(&nodes).map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
    let mut init_nat = extract_nat_vec(initial, "initial")?;
    if init_nat.len() > ir.width {
        return Err(PyValueError::new_err(format!(
            "initial length {} exceeds program width {}",
            init_nat.len(),
            ir.width
        )));
    }
    init_nat.resize(ir.width, Nat::ZERO);
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }

    let opt_val = py.allow_threads(|| {
        let cert = try_prove_never_hier_backward_basin(&ir, &init_nat, stop_variable)?;
        let (path, cone_count) = match &cert.kind {
            HierBackwardBasinKind::StutteringFlatBasin { flat_cert, .. } => {
                ("StutteringFlatBasin", flat_cert.cones.len())
            }
            HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
                ("DirectCallPreservingBasin", basin_cert.cones.len())
            }
        };
        let lean4_src = if lean4 {
            emit_lean4_hier_backward_basin(&ir, &init_nat, &cert, "hier_basin_never_halts")
        } else {
            None
        };
        Some(json!({
            "proven": true,
            "path": path,
            "stop_variable": cert.stop_var,
            "width": cert.width,
            "cone_count": cone_count,
            "lean4": lean4_src,
        }))
    });
    opt_val.map(|v| value_to_py(py, &v)).transpose()
}

/// Build the global zero-float `PhaseAtlas` over `N^width` with optional Lean 4 / QF_LIA SMT2 exports.
#[pyfunction]
#[pyo3(signature = (pid, stop_variable=0, *, limits=LimitsArg(Limits::l0()), lean4=false, smt2=false))]
pub(crate) fn build_phase_atlas(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    stop_variable: usize,
    limits: LimitsArg,
    lean4: bool,
    smt2: bool,
) -> PyResult<Option<Py<PyAny>>> {
    let (ir, _) = extract_region(pid, &limits.0)?;
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }
    let opt_val = py.allow_threads(|| {
        let ops = ir.flat_ops()?;
        let atlas = core_build_phase_atlas(ops, ir.width, stop_variable)?;
        let lean4_list = lean4.then(|| {
            atlas
                .regions
                .iter()
                .filter(|r| r.phase.is_never_halt())
                .filter_map(|r| emit_lean4_phase_atlas_region(ops, ir.width, stop_variable, r))
                .collect::<Vec<_>>()
        });
        let smt2_list = smt2.then(|| {
            atlas
                .regions
                .iter()
                .filter(|r| r.phase.is_never_halt())
                .filter_map(|r| emit_smt2_phase_atlas_region(ops, ir.width, stop_variable, r))
                .collect::<Vec<_>>()
        });
        Some(phase_atlas_to_json(&atlas, lean4_list, smt2_list))
    });
    opt_val.map(|v| value_to_py(py, &v)).transpose()
}

/// Classify a concrete state in `N^width` against the program's exact `PhaseAtlas`.
#[pyfunction]
#[pyo3(signature = (pid, state, stop_variable=0, *, limits=LimitsArg(Limits::l0())))]
pub(crate) fn phase_atlas_classify(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    state: &Bound<'_, PyAny>,
    stop_variable: usize,
    limits: LimitsArg,
) -> PyResult<Py<PyAny>> {
    let (ir, _) = extract_region(pid, &limits.0)?;
    let mut state_nat = extract_nat_vec(state, "state")?;
    if state_nat.len() > ir.width {
        return Err(PyValueError::new_err(format!(
            "state length {} exceeds program width {}",
            state_nat.len(),
            ir.width
        )));
    }
    state_nat.resize(ir.width, Nat::ZERO);
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }
    let val = py.allow_threads(|| {
        if let Some(atlas) = ir
            .flat_ops()
            .and_then(|ops| core_build_phase_atlas(ops, ir.width, stop_variable))
        {
            let res = atlas.classify_state(&state_nat);
            json!({
                "phase": phase_label(res.phase),
                "region_index": res.region_idx,
                "cert_kind": cert_kind_label(res.cert_kind),
                "proven_never": res.phase.is_never_halt(),
            })
        } else {
            json!({
                "phase": "Open",
                "region_index": Value::Null,
                "cert_kind": "Open",
                "proven_never": false,
            })
        }
    });
    value_to_py(py, &val)
}

/// Build and persist a `PrimeAtlas` into `DiskStore v5` slot `114`.
#[pyfunction]
#[pyo3(signature = (db_path, *, p0=None, count=10000, limits="l0"))]
pub(crate) fn save_prime_atlas_disk(
    py: Python<'_>,
    db_path: PathBuf,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (lim, lim_str) = parse_limits_str(limits)?;
    let val = py
        .allow_threads(|| -> Result<Value, blind_store::StoreError> {
            let atlas = PrimeAtlas::build_range(p0_u, count, lim_str);
            let mut store = DiskStore::open(&db_path)?;
            let bytes = store.save_prime_atlas(&lim, &Nat::from_u128(p0_u), count, &atlas)?;
            Ok(json!({
                "saved": true,
                "bytes_written": bytes,
                "p0": p0_u.to_string(),
                "count": count,
                "limits": lim_str,
                "entry_count": atlas.len(),
            }))
        })
        .map_err(crate::store_err_to_py)?;
    value_to_py(py, &val)
}

/// Load a persisted `PrimeAtlas` from `DiskStore v5` slot `114` (`None` if absent).
#[pyfunction]
#[pyo3(signature = (db_path, *, p0=None, count=10000, limits="l0"))]
pub(crate) fn load_prime_atlas_disk(
    py: Python<'_>,
    db_path: PathBuf,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
) -> PyResult<Option<Py<PyAny>>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (lim, _) = parse_limits_str(limits)?;
    let opt_val = py
        .allow_threads(|| -> Result<Option<Value>, blind_store::StoreError> {
            if !db_path.exists() {
                return Ok(None);
            }
            let store = DiskStore::open_readonly(&db_path)?;
            let opt = store.load_prime_atlas(&lim, &Nat::from_u128(p0_u), count)?;
            Ok(opt.map(|atlas| prime_atlas_to_json(&atlas, p0_u, count)))
        })
        .map_err(crate::store_err_to_py)?;
    opt_val.map(|v| value_to_py(py, &v)).transpose()
}

/// Build and persist a typed `PhaseAtlas` for `(pid, stop_variable)` into `DiskStore v5` slot `111`.
#[pyfunction]
#[pyo3(signature = (db_path, pid, stop_variable=0, *, limits=LimitsArg(Limits::l0())))]
pub(crate) fn save_phase_atlas_disk(
    py: Python<'_>,
    db_path: PathBuf,
    pid: &Bound<'_, PyAny>,
    stop_variable: usize,
    limits: LimitsArg,
) -> PyResult<Py<PyAny>> {
    let (ir, _) = extract_region(pid, &limits.0)?;
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }
    let val = py
        .allow_threads(|| -> Result<Value, blind_store::StoreError> {
            let Some(atlas) = ir
                .flat_ops()
                .and_then(|ops| core_build_phase_atlas(ops, ir.width, stop_variable))
            else {
                return Ok(json!({
                    "saved": false,
                    "bytes_written": 0usize,
                    "ir_hash": ir.ir_hash.to_hex(),
                    "stop_variable": stop_variable,
                    "width": ir.width,
                    "region_count": 0usize,
                }));
            };
            let mut store = DiskStore::open(&db_path)?;
            let bytes = store.save_phase_atlas_typed(&ir.ir_hash, &atlas)?;
            Ok(json!({
                "saved": true,
                "bytes_written": bytes,
                "ir_hash": ir.ir_hash.to_hex(),
                "stop_variable": stop_variable,
                "width": atlas.width,
                "region_count": atlas.regions.len(),
            }))
        })
        .map_err(crate::store_err_to_py)?;
    value_to_py(py, &val)
}

/// Load a persisted typed `PhaseAtlas` for `(pid, stop_variable)` from `DiskStore v5` slot `111`.
#[pyfunction]
#[pyo3(signature = (db_path, pid, stop_variable=0, *, limits=LimitsArg(Limits::l0())))]
pub(crate) fn load_phase_atlas_disk(
    py: Python<'_>,
    db_path: PathBuf,
    pid: &Bound<'_, PyAny>,
    stop_variable: usize,
    limits: LimitsArg,
) -> PyResult<Option<Py<PyAny>>> {
    let (ir, _) = extract_region(pid, &limits.0)?;
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }
    let opt_val = py
        .allow_threads(|| -> Result<Option<Value>, blind_store::StoreError> {
            if !db_path.exists() {
                return Ok(None);
            }
            let store = DiskStore::open_readonly(&db_path)?;
            let opt = store.load_phase_atlas_typed(&ir.ir_hash, stop_variable as u32)?;
            Ok(opt.map(|atlas| phase_atlas_to_json(&atlas, None, None)))
        })
        .map_err(crate::store_err_to_py)?;
    opt_val.map(|v| value_to_py(py, &v)).transpose()
}

/// Compute and persist a behavioral quotient record into `DiskStore v5` slots `112` & `113`.
#[pyfunction]
#[pyo3(signature = (db_path, pid, *, limits=LimitsArg(Limits::default())))]
pub(crate) fn save_quotient_disk(
    py: Python<'_>,
    db_path: PathBuf,
    pid: &Bound<'_, PyAny>,
    limits: LimitsArg,
) -> PyResult<Py<PyAny>> {
    let pid_nat = extract_pid_nat(pid)?;
    let lim = limits.0;
    let val = py
        .allow_threads(|| -> Result<Value, blind_store::StoreError> {
            let mut pool = Pool::default();
            let ir = pool
                .analyze(&pid_nat, &lim, None)
                .map_err(|e| blind_store::StoreError::Decode(e.to_string()))?;
            let bhash = behavioral_hash_ir(&mut pool, &ir)?;
            let rec = QuotientRecord {
                behavioral_hash: bhash,
                level: 1,
                width: ir.width as u32,
                pid_dec: pid_nat.to_decimal_string(),
                limits_tag: limits_to_tag(&lim),
            };
            let mut store = DiskStore::open(&db_path)?;
            let bytes = store.save_quotient(&ir.ir_hash, &rec)?;
            Ok(json!({
                "saved": true,
                "bytes_written": bytes,
                "ir_hash": ir.ir_hash.to_hex(),
                "behavioral_hash": crate::hex16(&bhash),
                "pid": rec.pid_dec,
                "width": rec.width,
                "level": rec.level,
                "limits_tag": rec.limits_tag,
            }))
        })
        .map_err(crate::store_err_to_py)?;
    value_to_py(py, &val)
}

/// Lookup all `QuotientRecord`s sharing `behavioral_hash_hex` from `DiskStore v5` slot `113`.
#[pyfunction]
#[pyo3(signature = (db_path, behavioral_hash_hex))]
pub(crate) fn lookup_quotient_disk(
    py: Python<'_>,
    db_path: PathBuf,
    behavioral_hash_hex: &str,
) -> PyResult<Py<PyAny>> {
    let bhash = crate::parse_hex16(behavioral_hash_hex)?;
    let val = py
        .allow_threads(|| -> Result<Value, blind_store::StoreError> {
            if !db_path.exists() {
                return Ok(Value::Array(Vec::new()));
            }
            let store = DiskStore::open_readonly(&db_path)?;
            let recs = store.lookup_quotient_by_hash(bhash)?;
            Ok(Value::Array(
                recs.into_iter()
                    .map(|r| {
                        json!({
                            "behavioral_hash": crate::hex16(&r.behavioral_hash),
                            "level": r.level,
                            "width": r.width,
                            "pid": r.pid_dec,
                            "limits_tag": r.limits_tag,
                        })
                    })
                    .collect(),
            ))
        })
        .map_err(crate::store_err_to_py)?;
    value_to_py(py, &val)
}
