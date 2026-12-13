//! Wave 64B (Blind v2.1.0) PyO3 bindings with 100% parity to `blind-ffi` (`v210.rs`):
//! - `past_predecessors`
//! - `past_forest_profile`
//! - `backward_basin_prove`
//! - `prime_decompose_level3`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::l0::{
    past_forest_profile as core_past_forest_profile,
    prime_decompose_level3 as core_prime_decompose_level3, try_prove_never_backward_basin,
    try_prove_never_cone_router,
};
use blind_core::proof_cert::{
    export_lean4_theorem, verify_proof_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::past::{
    inv_prog_concrete, inv_region_concrete, past_ancestor_tree as core_past_ancestor_tree,
    InDegreeKind, PastTreeResult,
};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PySequence, PyString};
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::collections::HashSet;
use std::sync::{Arc, OnceLock};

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

fn in_degree_kind_str(kind: InDegreeKind) -> &'static str {
    match kind {
        InDegreeKind::GardenOfEden => "GardenOfEden",
        InDegreeKind::Finite => "Finite",
        InDegreeKind::InfiniteRay => "InfiniteRay",
        InDegreeKind::Unknown => "Unknown",
    }
}

fn count_region_ops(ir: &RegionIr) -> usize {
    ir.items
        .iter()
        .map(|item| match item {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_region_ops(child),
        })
        .sum()
}

fn extract_region(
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
                let s = extract_u32_vec(&rseq.get_item(0)?)?;
                let g = extract_u32_vec(&rseq.get_item(1)?)?;
                let t = extract_u32_vec(&rseq.get_item(2)?)?;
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

    let pid_nat = if program.is_instance_of::<PyString>() {
        let s = program.extract::<String>()?;
        Nat::from_decimal_str(s.trim())
            .map_err(|e| PyValueError::new_err(format!("invalid PID: {e}")))?
    } else {
        crate::py_to_nat(program, true, "program PID must be >= 1")?
    };
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("program PID must be >= 1"));
    }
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

fn compute_region_past_tree(
    ir: &RegionIr,
    root: &[Nat],
    max_depth: usize,
    max_nodes: usize,
    stop_var: Option<usize>,
) -> (&'static str, PastTreeResult) {
    if let Some(ops) = ir.flat_ops() {
        let root_info = inv_prog_concrete(ops, ir.width, root, 16);
        let tree = core_past_ancestor_tree(ops, ir.width, root, max_depth, max_nodes, stop_var);
        return (in_degree_kind_str(root_info.kind), tree);
    }
    let root_req = max_nodes.clamp(16, 256);
    let root_info = inv_region_concrete(ir, root, root_req);
    let root_kind = in_degree_kind_str(root_info.kind);
    if max_nodes == 0 {
        return (
            root_kind,
            PastTreeResult {
                layer_counts: Vec::new(),
                saturated: false,
                hit_infinite_ray: false,
                total_nodes: 0,
            },
        );
    }
    let mut visited: HashSet<Vec<Nat>> = HashSet::new();
    let root_vec = root.to_vec();
    visited.insert(root_vec.clone());
    let mut frontier = vec![root_vec];
    let mut layer_counts = vec![1usize];
    let mut total_nodes = 1usize;
    let mut hit_infinite_ray = false;
    let mut saturated = false;
    let mut cached_root = Some(root_info);

    for _depth in 1..=max_depth {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        let mut any_truncated = false;
        let mut hit_budget = false;

        for node in &frontier {
            let remaining = max_nodes.saturating_sub(total_nodes);
            let req = remaining.saturating_add(4).min(max_nodes.max(16));
            let info = match cached_root.take() {
                Some(ri) => ri,
                None => inv_region_concrete(ir, node, req),
            };
            if info.kind == InDegreeKind::Unknown {
                any_truncated = true;
                continue;
            }
            if info.kind == InDegreeKind::InfiniteRay {
                let ray_runs = match stop_var {
                    None => true,
                    Some(sv) => info.predecessors.iter().any(|p| !p[sv].is_zero()),
                };
                if ray_runs {
                    hit_infinite_ray = true;
                }
            }
            if info.truncated {
                any_truncated = true;
            }
            for pred in info.predecessors {
                if let Some(sv) = stop_var {
                    if pred[sv].is_zero() {
                        continue;
                    }
                }
                if total_nodes >= max_nodes {
                    hit_budget = true;
                    break;
                }
                if visited.insert(pred.clone()) {
                    total_nodes += 1;
                    next_frontier.push(pred);
                }
            }
            if hit_budget {
                break;
            }
        }

        if next_frontier.is_empty() {
            if !hit_infinite_ray && !any_truncated && !hit_budget {
                saturated = true;
            }
            break;
        }
        layer_counts.push(next_frontier.len());
        frontier = next_frontier;
        if hit_budget || total_nodes >= max_nodes {
            break;
        }
    }

    (
        root_kind,
        PastTreeResult {
            layer_counts,
            saturated,
            hit_infinite_ray,
            total_nodes,
        },
    )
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

fn extract_program(
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
    limits_str: &str,
) -> PyResult<(Vec<CompactOp>, usize, Option<String>)> {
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
                let s = extract_u32_vec(&rseq.get_item(0)?)?;
                let g = extract_u32_vec(&rseq.get_item(1)?)?;
                let t = extract_u32_vec(&rseq.get_item(2)?)?;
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
            return Ok((ops, eff_w, None));
        }
    }

    let pid_nat = if program.is_instance_of::<PyString>() {
        let s = program.extract::<String>()?;
        Nat::from_decimal_str(s.trim())
            .map_err(|e| PyValueError::new_err(format!("invalid PID: {e}")))?
    } else {
        crate::py_to_nat(program, true, "program PID must be >= 1")?
    };
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("program PID must be >= 1"));
    }
    let lim = parse_limits_str(limits_str)?;
    let nodes = codec_decode(&pid_nat, &lim, None)
        .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
    let ir = lower_tree(&nodes).map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
    let flat = ir
        .flat_ops()
        .ok_or_else(|| PyValueError::new_err("program is not flat L0"))?;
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
    Ok((flat.to_vec(), eff_w, Some(pid_nat.to_decimal_string())))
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

fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|o| {
            json!([
                o.src_slice().to_vec(),
                o.guard_slice().to_vec(),
                o.target_slice().to_vec(),
            ])
        })
        .collect()
}

fn hex16(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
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

/// Level 3 Prime Sieve decomposition (Pass-1 exact homogeneous-cone arithmetic pruning + Level 1+2).
#[pyfunction]
#[pyo3(signature = (program, width=None, limits="l0"))]
pub(crate) fn prime_decompose_level3(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let (ops, eff_width, pid_str) = extract_program(program, width, limits)?;
    let val = py.allow_threads(|| {
        let res = core_prime_decompose_level3(&ops, eff_width);
        let fact = &res.factorization;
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
        json!({
            "pid": pid_str,
            "width": eff_width,
            "raw_op_count": ops.len(),
            "level": "Level3Arithmetic",
            "cone_pruned_ops": res.cone_pruned_ops,
            "cone_prune_complete": res.cone_prune_complete,
            "forced_delta_count": res.forced_delta_count,
            "is_irreducible_prime": res.is_irreducible_prime,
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
            },
        })
    });
    value_to_py(py, &val)
}
