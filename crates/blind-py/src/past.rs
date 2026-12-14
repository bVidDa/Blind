//! Forest-of-the-Past, backward age, Axioms 17-18, and PhaseAtlas PyO3 bindings:
//! `past_predecessors`, `past_ancestor_tree`, `past_forest_profile`, `past_age`,
//! `backward_basin_prove`, `cone_router_prove`, `hier_backward_basin_prove`,
//! `build_phase_atlas`, `phase_atlas_classify`.

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::build_l1_phase_atlas;
use blind_core::l0::{
    build_phase_atlas as core_build_phase_atlas, emit_lean4_phase_atlas_region,
    emit_smt2_phase_atlas_region, past_forest_profile as core_past_forest_profile,
    try_prove_never_backward_basin, try_prove_never_cone_router,
    try_prove_never_hier_backward_basin, HierBackwardBasinKind, PhaseAtlas, PhaseCertKind,
    PhaseKind,
};
use blind_core::proof_cert::hier_past_lean4::emit_lean4_hier_backward_basin;
use blind_core::proof_cert::{
    export_lean4_theorem, verify_proof_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_dispatch::past::{
    age_kind_str, compute_region_past_tree, count_region_ops,
    export_lean4_call_infinite_ray as dispatch_export_lean4_call_infinite_ray, in_degree_kind_str,
};
use blind_ir::lower_tree;
use blind_ir::past::{compute_past_age_region, inv_prog_concrete, inv_region_concrete};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PySequence, PyString};
use serde_json::{json, Value};

use crate::py_util::{
    extract_nat_vec, extract_pid_nat, extract_program, extract_region, extract_u32_seq,
    value_to_py, LimitsArg,
};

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

pub(crate) fn phase_atlas_to_json(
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

/// Exact 1-step concrete backward pre-image `P^{-1}(state)` for flat L0 or hierarchical `CALL` regions.
#[pyfunction]
#[pyo3(signature = (program, state, width=None, max_preds=64, limits=LimitsArg(Limits::l0())))]
pub(crate) fn past_predecessors(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    state: &Bound<'_, PyAny>,
    width: Option<usize>,
    max_preds: usize,
    limits: LimitsArg,
) -> PyResult<Py<PyAny>> {
    let (mut ir, eff_width, pid_str) = extract_region(program, width, &limits.0)?;
    let mut state_nat = extract_nat_vec(state, "state")?;
    if state_nat.len() > eff_width {
        return Err(PyValueError::new_err(format!(
            "state length {} exceeds program width {eff_width}",
            state_nat.len()
        )));
    }
    state_nat.resize(eff_width, Nat::ZERO);

    let val = py.allow_threads(|| {
        let ops_count = count_region_ops(&ir);
        let info = if let Some(ops) = ir.flat_ops() {
            inv_prog_concrete(ops, eff_width, &state_nat, max_preds)
        } else {
            if ir.width != eff_width {
                Arc::make_mut(&mut ir).width = eff_width;
            }
            inv_region_concrete(&ir, &state_nat, max_preds)
        };
        let kind_str = in_degree_kind_str(info.kind);
        let preds: Vec<Vec<String>> = info
            .predecessors
            .iter()
            .map(|p| p.iter().map(Nat::to_decimal_string).collect())
            .collect();
        json!({
            "pid": pid_str,
            "width": eff_width,
            "ops_count": ops_count,
            "state": state_nat.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "in_degree_kind": kind_str,
            "exact_count": info.exact_count,
            "truncated": info.truncated,
            "has_sink_op": info.has_sink_op,
            "predecessors": preds,
        })
    });
    value_to_py(py, &val)
}

/// Bounded BFS backward ancestor tree `P^{-k}(root)` for flat L0 or hierarchical `CALL` regions.
#[pyfunction]
#[pyo3(signature = (prog, root, *, max_depth=4, max_nodes=256, stop_variable=None, limits=LimitsArg(Limits::default())))]
pub(crate) fn past_ancestor_tree(
    py: Python<'_>,
    prog: &Bound<'_, PyAny>,
    root: &Bound<'_, PyAny>,
    max_depth: usize,
    max_nodes: usize,
    stop_variable: Option<usize>,
    limits: LimitsArg,
) -> PyResult<Py<PyAny>> {
    let (mut ir, raw_width, pid_str) = extract_region(prog, None, &limits.0)?;
    let mut root_nat = extract_nat_vec(root, "root")?;
    let eff_width = if pid_str.is_none() {
        raw_width.max(root_nat.len())
    } else {
        raw_width
    };
    if root_nat.len() > eff_width {
        return Err(PyValueError::new_err(format!(
            "root length {} exceeds program width {eff_width}",
            root_nat.len()
        )));
    }
    root_nat.resize(eff_width, Nat::ZERO);
    if let Some(sv) = stop_variable {
        if eff_width == 0 || sv >= eff_width {
            return Err(PyValueError::new_err(format!(
                "stop_variable {sv} out of range for width {eff_width}"
            )));
        }
    }
    if ir.width != eff_width {
        Arc::make_mut(&mut ir).width = eff_width;
    }

    let val = py.allow_threads(|| {
        let (kind_str, tree) =
            compute_region_past_tree(&ir, &root_nat, max_depth, max_nodes, stop_variable);
        json!({
            "pid": pid_str,
            "width": eff_width,
            "depth": ir.depth,
            "has_calls": ir.has_calls,
            "root": root_nat.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "max_depth": max_depth,
            "max_nodes": max_nodes,
            "stop_variable": stop_variable,
            "in_degree_kind": kind_str,
            "layer_counts": tree.layer_counts,
            "saturated": tree.saturated,
            "hit_infinite_ray": tree.hit_infinite_ray,
            "total_nodes": tree.total_nodes,
        })
    });
    value_to_py(py, &val)
}

/// Complete Forest-of-the-Past profile (`is_conservative`, `box_goe_permille`,
/// `exact_goe_density`, `basin_saturated`, `basin_layers`, `basin_cones`).
#[pyfunction]
#[pyo3(signature = (program, width=None, stop_variable=0, limits="l0"))]
pub(crate) fn past_forest_profile(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
    stop_variable: usize,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let (ops, eff_width, pid_str) = extract_program(program, width, limits)?;
    if eff_width > 0 && stop_variable >= eff_width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {eff_width}"
        )));
    }
    let val = py.allow_threads(|| {
        let prof = core_past_forest_profile(&ops, eff_width, stop_variable);
        json!({
            "pid": pid_str,
            "width": eff_width,
            "ops_count": ops.len(),
            "stop_variable": stop_variable,
            "is_conservative": prof.is_conservative,
            "box_goe_permille": prof.box_goe_permille,
            "exact_goe_density": prof.exact_goe_density,
            "basin_saturated": prof.basin_saturated,
            "basin_layers": prof.basin_layers,
            "basin_cones": prof.basin_cones,
        })
    });
    value_to_py(py, &val)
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
    let (ir, _, _) = extract_region(pid, None, &limits.0)?;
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
        let kind = age_kind_str(res.kind);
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

/// Axiom 18 (`BackwardBasinSaturation`) non-termination prover with optional Lean 4 / SMT-LIB2.
#[pyfunction]
#[pyo3(signature = (program, initial, stop_variable=0, lean4=false, smt2=false, limits="l0"))]
pub(crate) fn backward_basin_prove(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    initial: &Bound<'_, PyAny>,
    stop_variable: usize,
    lean4: bool,
    smt2: bool,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let (ops, raw_width, pid_str) = extract_program(program, None, limits)?;
    let mut init_nat = extract_nat_vec(initial, "initial")?;
    let eff_width = if pid_str.is_none() {
        raw_width.max(init_nat.len())
    } else {
        raw_width
    };
    if init_nat.len() > eff_width {
        return Err(PyValueError::new_err(format!(
            "initial length {} exceeds program width {eff_width}",
            init_nat.len()
        )));
    }
    init_nat.resize(eff_width, Nat::ZERO);
    if eff_width == 0 || stop_variable >= eff_width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {eff_width}"
        )));
    }

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            if let Some(bb) =
                try_prove_never_backward_basin(&ops, eff_width, &init_nat, stop_variable)
            {
                let cert = ProofCertificate {
                    pid: pid_str.clone(),
                    width: eff_width,
                    stop_var: stop_variable,
                    initial: init_nat.iter().map(Nat::to_decimal_string).collect(),
                    ops_count: ops.len(),
                    axiom: ProofAxiom::BackwardBasinSaturation(bb.clone()),
                };
                verify_proof_certificate(&ops, eff_width, &init_nat, &cert)
                    .map_err(|e| format!("internal backward basin verification failed: {e}"))?;
                let lean4_src =
                    lean4.then(|| export_lean4_theorem(&ops, eff_width, &init_nat, &cert));
                let smt2_src = smt2.then(|| export_smt2_theorem(&ops, eff_width, &init_nat, &cert));
                Ok(json!({
                    "proven": true,
                    "axiom": "BackwardBasinSaturation",
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_variable,
                    "layers": bb.layers,
                    "cone_count": bb.cones.len(),
                    "certificate": cert,
                    "lean4": lean4_src,
                    "smt2": smt2_src,
                }))
            } else {
                Ok(json!({
                    "proven": false,
                    "axiom": Value::Null,
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_variable,
                    "layers": 0usize,
                    "cone_count": 0usize,
                    "certificate": Value::Null,
                    "lean4": Value::Null,
                    "smt2": Value::Null,
                }))
            }
        })
        .map_err(PyRuntimeError::new_err)?;
    value_to_py(py, &val)
}

/// Axiom 17 (`ConeRouterLock`) non-termination prover with optional Lean 4 / SMT-LIB2.
#[pyfunction]
#[pyo3(signature = (program, initial, stop_variable=0, lean4=false, smt2=false, limits="l0"))]
pub(crate) fn cone_router_prove(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    initial: &Bound<'_, PyAny>,
    stop_variable: usize,
    lean4: bool,
    smt2: bool,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let (ops, raw_width, pid_str) = extract_program(program, None, limits)?;
    let mut init_nat = extract_nat_vec(initial, "initial")?;
    let eff_width = if pid_str.is_none() {
        raw_width.max(init_nat.len())
    } else {
        raw_width
    };
    if init_nat.len() > eff_width {
        return Err(PyValueError::new_err(format!(
            "initial length {} exceeds program width {eff_width}",
            init_nat.len()
        )));
    }
    init_nat.resize(eff_width, Nat::ZERO);
    if eff_width == 0 || stop_variable >= eff_width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {eff_width}"
        )));
    }

    let val = py
        .allow_threads(|| -> Result<Value, String> {
            if let Some(cr) = try_prove_never_cone_router(&ops, eff_width, &init_nat, stop_variable)
            {
                let cert = ProofCertificate {
                    pid: pid_str.clone(),
                    width: eff_width,
                    stop_var: stop_variable,
                    initial: init_nat.iter().map(Nat::to_decimal_string).collect(),
                    ops_count: ops.len(),
                    axiom: ProofAxiom::ConeRouterLock(cr.clone()),
                };
                verify_proof_certificate(&ops, eff_width, &init_nat, &cert)
                    .map_err(|e| format!("internal cone router verification failed: {e}"))?;
                let lean4_src =
                    lean4.then(|| export_lean4_theorem(&ops, eff_width, &init_nat, &cert));
                let smt2_src = smt2.then(|| export_smt2_theorem(&ops, eff_width, &init_nat, &cert));
                Ok(json!({
                    "proven": true,
                    "axiom": "ConeRouterLock",
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_variable,
                    "cone_count": cr.cones.len(),
                    "transient_steps": cr.transient_steps,
                    "certificate": cert,
                    "lean4": lean4_src,
                    "smt2": smt2_src,
                }))
            } else {
                Ok(json!({
                    "proven": false,
                    "axiom": Value::Null,
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_variable,
                    "cone_count": 0usize,
                    "transient_steps": 0u64,
                    "certificate": Value::Null,
                    "lean4": Value::Null,
                    "smt2": Value::Null,
                }))
            }
        })
        .map_err(PyRuntimeError::new_err)?;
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
    let (ir, _, _) = extract_region(pid, None, &limits.0)?;
    if ir.width == 0 || stop_variable >= ir.width {
        return Err(PyValueError::new_err(format!(
            "stop_variable {stop_variable} out of range for width {}",
            ir.width
        )));
    }
    let opt_val = py.allow_threads(|| {
        let ops_opt = ir.flat_ops();
        let atlas = if let Some(ops) = ops_opt {
            core_build_phase_atlas(ops, ir.width, stop_variable)?
        } else if ir.depth == 1 {
            build_l1_phase_atlas(&ir, stop_variable, &BitBudget::default())?
        } else {
            return None;
        };
        let lean4_list = lean4.then(|| {
            ops_opt
                .map(|ops| {
                    atlas
                        .regions
                        .iter()
                        .filter(|r| r.phase.is_never_halt())
                        .filter_map(|r| {
                            emit_lean4_phase_atlas_region(ops, ir.width, stop_variable, r)
                        })
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default()
        });
        let smt2_list = smt2.then(|| {
            ops_opt
                .map(|ops| {
                    atlas
                        .regions
                        .iter()
                        .filter(|r| r.phase.is_never_halt())
                        .filter_map(|r| {
                            emit_smt2_phase_atlas_region(ops, ir.width, stop_variable, r)
                        })
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default()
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
    let (ir, _, _) = extract_region(pid, None, &limits.0)?;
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
        let atlas_opt = if let Some(ops) = ir.flat_ops() {
            core_build_phase_atlas(ops, ir.width, stop_variable)
        } else if ir.depth == 1 {
            build_l1_phase_atlas(&ir, stop_variable, &BitBudget::default())
        } else {
            None
        };
        if let Some(atlas) = atlas_opt {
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

/// Export a standalone Lean 4 proof certifying an infinite backward pre-image ray for a depth-1 `CALL` program.
#[pyfunction]
#[pyo3(signature = (program, state, *, limits=None, theorem_name="call_infinite_ray"))]
pub(crate) fn export_lean4_call_infinite_ray(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    state: &Bound<'_, PyAny>,
    limits: Option<LimitsArg>,
    theorem_name: &str,
) -> PyResult<Py<PyAny>> {
    let prog_val = if program.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "program must be a positive PID or a sequence of (sources, guards, targets) ops",
        ));
    } else if !program.is_instance_of::<PyString>() {
        if let Ok(seq) = program.downcast::<PySequence>() {
            let len = seq.len()?;
            let mut ops_json = Vec::with_capacity(len);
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
                ops_json.push(json!([s, g, t]));
            }
            Value::Array(ops_json)
        } else {
            Value::String(extract_pid_nat(program)?.to_decimal_string())
        }
    } else {
        Value::String(extract_pid_nat(program)?.to_decimal_string())
    };
    if state.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(
            "state must be an iterable of nonnegative integers or decimal strings",
        ));
    }
    let state_nat = extract_nat_vec(state, "state")?;
    let state_json: Vec<String> = state_nat.iter().map(Nat::to_decimal_string).collect();
    let lim = limits.map_or_else(Limits::default, |l| l.0);
    let req = json!({
        "program": prog_val,
        "state": state_json,
        "limits": {
            "max_depth": lim.max_depth,
            "max_deltas": lim.max_deltas,
            "max_variables": lim.max_variables,
            "max_children": lim.max_children,
        },
        "theorem_name": theorem_name,
    });
    let val = py
        .allow_threads(|| dispatch_export_lean4_call_infinite_ray(&req))
        .map_err(PyValueError::new_err)?;
    value_to_py(py, &val)
}
