use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits as RustLimits};
use blind_core::census::{run_census_with_options, QuotientClass};
use blind_core::d0::edge_dd::{
    compile_edge_dd, count_relevant_guard_vars, format_edge_dd, parse_edge_dd,
    resynthesize_edge_dd, EdgeDd,
};
use blind_core::d0::edge_dd_v3::{leaf_matrix_v3, synthesize_v3, EdgeDdV3, MAX_EDGE_DD_V3_GUARDS};
use blind_core::d0::{
    canonical_search_matrix, canonical_search_signed, compile_leaf_matrix, format_leaf_matrix,
    parse_leaf_matrix, shortest_matrix_word, synthesize_leaf_matrix as core_synth_leaf,
    synthesize_matrix_dag as core_synth_matrix_dag, synthesize_signed_matrix as core_synth_signed,
    LeafMatrix, MatrixSynthesis, NatMatrix,
};
use blind_core::l0::simd_census::hunt_frontier_batch_filtered as core_hunt_frontier_batch_filtered;
use blind_core::PoolStats;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};
use blind_store::LoadStats;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyBytes, PyDict, PyList, PyTuple};
use smallvec::SmallVec;
use std::path::PathBuf;

use crate::{
    codec_err_to_py, eval_err_to_py, extract_limits_arg, hex16, nat_to_py, py_to_nat,
    py_to_nonneg_u64, resolve_limits, Limits,
};

const MAX_FFI_LEAF_REL_VARS: usize = 12;
const MAX_FFI_EDGE_DD_REL_VARS: usize = 64;
const MAX_FFI_EDGE_DD_V3_REL_VARS: usize = MAX_EDGE_DD_V3_GUARDS;
const SHORTEST_MAX_STATES: usize = 200_000;
const CANONICAL_MAX_BRANCHES: usize = 200_000;

enum CompiledLeafOrEdgeDd {
    LeafV1(LeafMatrix),
    EdgeV2 {
        ed: EdgeDd,
        relevant_vars: usize,
        op_count: usize,
    },
    EdgeV3 {
        ed: EdgeDdV3,
        relevant_vars: usize,
        op_count: usize,
    },
}

fn pow2_decimal(exp: usize) -> String {
    Nat::from_u64(2)
        .pow_u64_budget(exp as u64, &BitBudget::unbounded())
        .map_or_else(|_| "0".to_string(), |n| n.to_decimal_string())
}

pub(crate) type ParsedBatchInputs = (Vec<SmallVec<[Nat; 16]>>, Vec<Nat>, Option<Nat>);

fn synthesis_to_dict<'py>(py: Python<'py>, syn: &MatrixSynthesis) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("pid", nat_to_py(py, &syn.pid)?)?;
    d.set_item("width", syn.width)?;
    d.set_item("auxiliaries", syn.auxiliaries)?;
    d.set_item("indexmap", &syn.indexmap)?;
    let ops = PyList::empty(py);
    for op in &syn.ops {
        let triple = PyList::empty(py);
        triple.append(op.src_slice().to_vec())?;
        triple.append(op.guard_slice().to_vec())?;
        triple.append(op.target_slice().to_vec())?;
        ops.append(triple)?;
    }
    d.set_item("ops", ops)?;
    Ok(d)
}

fn parse_nat_square_matrix(matrix: &Bound<'_, PyAny>) -> PyResult<NatMatrix> {
    let mut rows: Vec<Vec<Nat>> = Vec::new();
    for row_obj in matrix.try_iter()? {
        let mut row = Vec::new();
        for entry_obj in row_obj?.try_iter()? {
            let entry = entry_obj?;
            if entry.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err("matrix entries must be integers"));
            }
            row.push(py_to_nat(
                &entry,
                true,
                "matrix entries must be nonnegative",
            )?);
        }
        rows.push(row);
    }
    let n = rows.len();
    if n == 0 {
        return Err(PyValueError::new_err("matrix must be nonempty"));
    }
    let mut data = Vec::with_capacity(n * n);
    for (r_idx, row) in rows.into_iter().enumerate() {
        if row.len() != n {
            return Err(PyValueError::new_err(format!(
                "matrix must be square ({n}x{n}), row {r_idx} has len {}",
                row.len()
            )));
        }
        data.extend(row);
    }
    Ok(NatMatrix::from_dense(n, n, data))
}

fn parse_signed_square_matrix(matrix: &Bound<'_, PyAny>) -> PyResult<(usize, Vec<i64>)> {
    let mut rows: Vec<Vec<i64>> = Vec::new();
    for row_obj in matrix.try_iter()? {
        let mut row = Vec::new();
        for entry_obj in row_obj?.try_iter()? {
            let entry = entry_obj?;
            if entry.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err("matrix entries must be integers"));
            }
            let val: i64 = entry
                .extract()
                .map_err(|_| PyValueError::new_err("signed matrix entry must fit in i64"))?;
            row.push(val);
        }
        rows.push(row);
    }
    let n = rows.len();
    if n == 0 {
        return Err(PyValueError::new_err("matrix must be nonempty"));
    }
    let mut data = Vec::with_capacity(n * n);
    for (r_idx, row) in rows.into_iter().enumerate() {
        if row.len() != n {
            return Err(PyValueError::new_err(format!(
                "matrix must be square ({n}x{n}), row {r_idx} has len {}",
                row.len()
            )));
        }
        data.extend(row);
    }
    Ok((n, data))
}

#[pyfunction]
#[pyo3(signature = (matrix, shortest=false, canonical=false))]
pub(crate) fn synthesize_matrix(
    py: Python<'_>,
    matrix: &Bound<'_, PyAny>,
    shortest: bool,
    canonical: bool,
) -> PyResult<Py<PyDict>> {
    let mat = parse_nat_square_matrix(matrix)?;
    let hash_hex = hex16(&mat.hash.0);
    if canonical {
        let res = py
            .allow_threads(|| canonical_search_matrix(&mat, None, CANONICAL_MAX_BRANCHES))
            .map_err(eval_err_to_py)?;
        let d = synthesis_to_dict(py, &res.synthesis)?;
        d.set_item("matrix_hash", hash_hex)?;
        d.set_item("canonical", true)?;
        d.set_item("proved", res.proved)?;
        d.set_item("branches", res.branches)?;
        return Ok(d.unbind());
    }
    let (syn, used_shortest) = py
        .allow_threads(|| {
            if shortest {
                if let Some(s_syn) = shortest_matrix_word(&mat, SHORTEST_MAX_STATES, None) {
                    return Ok((s_syn, true));
                }
            }
            core_synth_matrix_dag(&mat, None).map(|s| (s, false))
        })
        .map_err(eval_err_to_py)?;
    let d = synthesis_to_dict(py, &syn)?;
    d.set_item("matrix_hash", hash_hex)?;
    d.set_item("shortest", used_shortest)?;
    Ok(d.unbind())
}

#[pyfunction]
#[pyo3(signature = (matrix, canonical=false))]
pub(crate) fn synthesize_signed_matrix(
    py: Python<'_>,
    matrix: &Bound<'_, PyAny>,
    canonical: bool,
) -> PyResult<Py<PyDict>> {
    let (n, data) = parse_signed_square_matrix(matrix)?;
    let (syn, proved, branches) = py
        .allow_threads(|| {
            if canonical {
                canonical_search_signed(n, &data, None, CANONICAL_MAX_BRANCHES)
                    .map(|r| (r.synthesis, r.proved, Some(r.branches)))
            } else {
                core_synth_signed(n, &data, None).map(|s| (s, false, None))
            }
        })
        .map_err(eval_err_to_py)?;
    let d = synthesis_to_dict(py, &syn)?;
    d.set_item("signed", true)?;
    d.set_item("limits", "l0")?;
    d.set_item("canonical", canonical)?;
    d.set_item("proved", proved)?;
    if let Some(b) = branches {
        d.set_item("branches", b)?;
    }
    Ok(d.unbind())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LeafCompileMode {
    Auto,
    EdgeDdV2,
    EdgeDdV3,
    LeafMatrixV1,
}

fn resynth_leaf_fast(
    lm: &LeafMatrix,
    ops: &[CompactOp],
    width: usize,
) -> PyResult<MatrixSynthesis> {
    if lm.nodes.len() > 32 {
        if let Some(ed) = compile_edge_dd(ops, width, None) {
            if let Ok(syn) = resynthesize_edge_dd(&ed, None) {
                return Ok(syn);
            }
        }
    }
    core_synth_leaf(lm, None).map_err(eval_err_to_py)
}

#[pyfunction]
#[pyo3(signature = (pid, limits=None, resynth=false, synthesize=false, mode="auto"))]
pub(crate) fn leaf_matrix_info(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
    resynth: bool,
    synthesize: bool,
    mode: &str,
) -> PyResult<Py<PyDict>> {
    let compile_mode = match mode {
        "auto" => LeafCompileMode::Auto,
        "edge_dd_v2" => LeafCompileMode::EdgeDdV2,
        "edge_dd_v3" => LeafCompileMode::EdgeDdV3,
        "leaf_matrix_v1" => LeafCompileMode::LeafMatrixV1,
        _ => {
            return Err(PyValueError::new_err(
                "mode must be 'auto', 'edge_dd_v2', 'edge_dd_v3', or 'leaf_matrix_v1'",
            ))
        }
    };
    let pid_nat = py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let lim = match limits.filter(|l| !l.is_none()) {
        Some(l) => {
            l.extract::<PyRef<'_, Limits>>()
                .map_err(|_| PyTypeError::new_err("limits must be Limits or None"))?
                .inner
        }
        None => RustLimits::default(),
    };
    let do_resynth = resynth || synthesize;
    let (compiled, syn_opt) = py.allow_threads(|| -> PyResult<_> {
        let nodes = decode(&pid_nat, &lim, None).map_err(codec_err_to_py)?;
        let ir = lower_tree(&nodes).map_err(codec_err_to_py)?;
        if ir.depth > 0 || ir.has_calls {
            return Err(PyValueError::new_err(
                "leaf_matrix requires a flat depth-0 program without calls",
            ));
        }
        let raw_ops = ir.flat_ops().unwrap_or(&[]);
        let pruned;
        let ops = if ir.has_deltas {
            pruned = prune_dead_at_cut(raw_ops, ir.width);
            if pruned.iter().any(CompactOp::is_delta) {
                return Err(PyValueError::new_err(
                    "leaf_matrix does not support programs with live deltas",
                ));
            }
            &pruned[..]
        } else {
            raw_ops
        };
        let rel_vars = count_relevant_guard_vars(ops, ir.width);
        if compile_mode == LeafCompileMode::EdgeDdV3 {
            if rel_vars <= MAX_FFI_EDGE_DD_V3_REL_VARS {
                if let Some(ed) = leaf_matrix_v3(ops, ir.width, None) {
                    let syn = if do_resynth {
                        Some(synthesize_v3(&ed, None).map_err(eval_err_to_py)?)
                    } else {
                        None
                    };
                    return Ok((
                        CompiledLeafOrEdgeDd::EdgeV3 {
                            ed,
                            relevant_vars: rel_vars,
                            op_count: ops.len(),
                        },
                        syn,
                    ));
                }
            }
            return Err(PyValueError::new_err(
                "failed to compile EdgeDd v3 (too many guard variables or nodes)",
            ));
        }
        if compile_mode == LeafCompileMode::EdgeDdV2 {
            if rel_vars <= MAX_FFI_EDGE_DD_REL_VARS {
                if let Some(ed) = compile_edge_dd(ops, ir.width, None) {
                    let syn = if do_resynth {
                        Some(resynthesize_edge_dd(&ed, None).map_err(eval_err_to_py)?)
                    } else {
                        None
                    };
                    return Ok((
                        CompiledLeafOrEdgeDd::EdgeV2 {
                            ed,
                            relevant_vars: rel_vars,
                            op_count: ops.len(),
                        },
                        syn,
                    ));
                }
            }
            return Err(PyValueError::new_err(
                "failed to compile EdgeDd (too many guard variables or nodes)",
            ));
        }
        if compile_mode == LeafCompileMode::LeafMatrixV1
            || (compile_mode == LeafCompileMode::Auto && rel_vars <= 8)
        {
            let cap = if compile_mode == LeafCompileMode::LeafMatrixV1 {
                MAX_FFI_LEAF_REL_VARS
            } else {
                8
            };
            let lm = compile_leaf_matrix(ops, ir.width, cap).ok_or_else(|| {
                PyValueError::new_err("failed to compile LeafMatrix (too many guard variables)")
            })?;
            let syn = if do_resynth {
                Some(resynth_leaf_fast(&lm, ops, ir.width)?)
            } else {
                None
            };
            return Ok((CompiledLeafOrEdgeDd::LeafV1(lm), syn));
        }
        if rel_vars <= MAX_FFI_EDGE_DD_REL_VARS {
            if let Some(ed) = compile_edge_dd(ops, ir.width, None) {
                let syn = if do_resynth {
                    Some(resynthesize_edge_dd(&ed, None).map_err(eval_err_to_py)?)
                } else {
                    None
                };
                return Ok((
                    CompiledLeafOrEdgeDd::EdgeV2 {
                        ed,
                        relevant_vars: rel_vars,
                        op_count: ops.len(),
                    },
                    syn,
                ));
            }
            if rel_vars <= MAX_FFI_LEAF_REL_VARS {
                if let Some(lm) = compile_leaf_matrix(ops, ir.width, MAX_FFI_LEAF_REL_VARS) {
                    let syn = if do_resynth {
                        Some(resynth_leaf_fast(&lm, ops, ir.width)?)
                    } else {
                        None
                    };
                    return Ok((CompiledLeafOrEdgeDd::LeafV1(lm), syn));
                }
            }
        } else if rel_vars <= MAX_FFI_EDGE_DD_V3_REL_VARS {
            if let Some(ed) = leaf_matrix_v3(ops, ir.width, None) {
                let syn = if do_resynth {
                    Some(synthesize_v3(&ed, None).map_err(eval_err_to_py)?)
                } else {
                    None
                };
                return Ok((
                    CompiledLeafOrEdgeDd::EdgeV3 {
                        ed,
                        relevant_vars: rel_vars,
                        op_count: ops.len(),
                    },
                    syn,
                ));
            }
        }
        Err(PyValueError::new_err(
            "failed to compile LeafMatrix/EdgeDd (too many guard variables)",
        ))
    })?;
    let d = PyDict::new(py);
    let mut is_edge_v3 = false;
    match compiled {
        CompiledLeafOrEdgeDd::LeafV1(lm) => {
            d.set_item("width", lm.width)?;
            d.set_item("hash_hex", hex16(&lm.hash.0))?;
            d.set_item("node_count", lm.nodes.len())?;
            d.set_item("root", lm.root)?;
            d.set_item("formatted", format_leaf_matrix(&lm))?;
        }
        CompiledLeafOrEdgeDd::EdgeV2 {
            ed,
            relevant_vars,
            op_count,
        } => {
            let qhash = hex16(&ed.hash.0);
            let regions_bound = (1u128 << relevant_vars).to_string();
            d.set_item("mode", "edge_dd_v2")?;
            d.set_item("width", ed.width)?;
            d.set_item("op_count", op_count)?;
            d.set_item("relevant_vars", relevant_vars)?;
            d.set_item("edge_dd_nodes", ed.node_count())?;
            d.set_item("edge_dd_edges", ed.edge_count())?;
            d.set_item("edge_dd_terminals", 1usize)?;
            d.set_item("node_count", ed.node_count())?;
            d.set_item("quotient_hash", &qhash)?;
            d.set_item("hash_hex", &qhash)?;
            d.set_item("linear_regions_bound", regions_bound)?;
            d.set_item("formatted", format_edge_dd(&ed))?;
        }
        CompiledLeafOrEdgeDd::EdgeV3 {
            ed,
            relevant_vars,
            op_count,
        } => {
            is_edge_v3 = true;
            let qhash = ed.quotient_hash();
            let rel_guards = ed.relevant_guards();
            d.set_item("mode", "edge_dd_v3")?;
            d.set_item("width", ed.width)?;
            d.set_item("op_count", op_count)?;
            d.set_item("relevant_guards", rel_guards)?;
            d.set_item("relevant_vars", relevant_vars)?;
            d.set_item("edge_dd_nodes", ed.node_count())?;
            d.set_item("edge_dd_edges", ed.edge_count())?;
            d.set_item("edge_dd_terminals", 1usize)?;
            d.set_item("node_count", ed.node_count())?;
            d.set_item("quotient_hash", &qhash)?;
            d.set_item("hash_hex", &qhash)?;
            d.set_item("supports_256", true)?;
            d.set_item("linear_regions_bound", pow2_decimal(rel_guards))?;
        }
    }
    if let Some(syn) = syn_opt {
        let syn_d = synthesis_to_dict(py, &syn)?;
        if is_edge_v3 {
            syn_d.set_item("ops_count", syn.ops.len())?;
        }
        d.set_item("synthesis", syn_d)?;
    }
    Ok(d.unbind())
}

#[pyfunction]
#[pyo3(signature = (pid, limits=None, resynth=false, synthesize=false, mode="auto"))]
pub(crate) fn leaf_matrix(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
    resynth: bool,
    synthesize: bool,
    mode: &str,
) -> PyResult<Py<PyDict>> {
    leaf_matrix_info(py, pid, limits, resynth, synthesize, mode)
}

#[pyfunction]
pub(crate) fn synthesize_leaf_matrix(py: Python<'_>, expr: &str) -> PyResult<Py<PyDict>> {
    if expr.trim_start().starts_with("edgedd(") {
        let (ed, syn) = py.allow_threads(|| -> PyResult<_> {
            let ed = parse_edge_dd(expr).map_err(eval_err_to_py)?;
            let syn = resynthesize_edge_dd(&ed, None).map_err(eval_err_to_py)?;
            Ok((ed, syn))
        })?;
        let d = synthesis_to_dict(py, &syn)?;
        let qhash = hex16(&ed.hash.0);
        d.set_item("mode", "edge_dd_v2")?;
        d.set_item("principal_width", ed.width)?;
        d.set_item("hash_hex", &qhash)?;
        d.set_item("quotient_hash", &qhash)?;
        d.set_item("node_count", ed.node_count())?;
        d.set_item("edge_dd_nodes", ed.node_count())?;
        d.set_item("edge_dd_edges", ed.edge_count())?;
        d.set_item("formatted", format_edge_dd(&ed))?;
        return Ok(d.unbind());
    }
    let (lm, syn) = py.allow_threads(|| -> PyResult<_> {
        let lm = parse_leaf_matrix(expr).map_err(eval_err_to_py)?;
        let syn = core_synth_leaf(&lm, None).map_err(eval_err_to_py)?;
        Ok((lm, syn))
    })?;
    let d = synthesis_to_dict(py, &syn)?;
    d.set_item("principal_width", lm.width)?;
    d.set_item("hash_hex", hex16(&lm.hash.0))?;
    d.set_item("node_count", lm.nodes.len())?;
    d.set_item("formatted", format_leaf_matrix(&lm))?;
    Ok(d.unbind())
}

fn quotient_classes_py<'py>(
    py: Python<'py>,
    classes: &[QuotientClass],
) -> PyResult<Bound<'py, PyList>> {
    let list = PyList::empty(py);
    for c in classes {
        let d = PyDict::new(py);
        d.set_item("hash_hex", &c.hash_hex)?;
        d.set_item("count", c.count)?;
        d.set_item("min_pid", &c.min_pid)?;
        list.append(d)?;
    }
    Ok(list)
}

#[pyfunction]
#[pyo3(signature = (start=None, count=None, limits=None, samples=None, threads=None, quotient=false, *, max_depth=None, max_deltas=None, max_variables=None, max_children=None))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn census(
    py: Python<'_>,
    start: Option<&Bound<'_, PyAny>>,
    count: Option<&Bound<'_, PyAny>>,
    limits: Option<&Bound<'_, PyAny>>,
    samples: Option<&Bound<'_, PyAny>>,
    threads: Option<&Bound<'_, PyAny>>,
    quotient: bool,
    max_depth: Option<&Bound<'_, PyAny>>,
    max_deltas: Option<&Bound<'_, PyAny>>,
    max_variables: Option<&Bound<'_, PyAny>>,
    max_children: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyDict>> {
    let start_nat = match start {
        Some(s) => py_to_nat(s, true, "start must be >= 1")?,
        None => Nat::ONE,
    };
    if start_nat.is_zero() {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u64 = count.map_or(Ok(10_000), |c| py_to_nonneg_u64(c, "count"))?;
    let samples_u64 = samples.map_or(Ok(5), |s| py_to_nonneg_u64(s, "samples"))?;
    let threads_opt = match threads.filter(|t| !t.is_none()) {
        Some(t) => {
            if t.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err("threads must be an integer"));
            }
            let ti: i64 = t.extract()?;
            if ti < 1 {
                return Err(PyValueError::new_err("threads must be >= 1"));
            }
            if ti > u32::MAX as i64 {
                return Err(PyValueError::new_err("threads must fit in u32"));
            }
            Some(ti as usize)
        }
        None => None,
    };
    let lim = resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)?;
    let report = py.allow_threads(|| {
        run_census_with_options(
            &start_nat,
            count_u64,
            &lim,
            samples_u64 as usize,
            threads_opt,
            quotient,
        )
    });
    let out = PyDict::new(py);
    out.set_item("start", report.start.to_decimal_string())?;
    out.set_item("count", report.count)?;
    out.set_item("total_decoded", report.total_decoded)?;
    out.set_item("decode_errors", report.decode_errors)?;
    out.set_item("elapsed_ms", report.elapsed_ms)?;
    out.set_item("pids_per_sec", report.pids_per_sec)?;
    let classes = PyList::empty(py);
    for c in &report.classes {
        let cd = PyDict::new(py);
        cd.set_item("class", &c.label)?;
        cd.set_item("count", c.count)?;
        cd.set_item("percentage", c.percentage)?;
        cd.set_item("samples", &c.samples)?;
        classes.append(cd)?;
    }
    out.set_item("classes", classes)?;
    macro_rules! push_bd {
        ($key:literal, $nk:literal, $slice:expr, $nf:ident) => {
            if !$slice.is_empty() {
                let list = PyList::empty(py);
                for e in &$slice {
                    let d = PyDict::new(py);
                    d.set_item($nk, &e.$nf)?;
                    d.set_item("count", e.count)?;
                    d.set_item("percentage", e.percentage)?;
                    d.set_item("total_percentage", e.total_percentage)?;
                    d.set_item("samples", &e.samples)?;
                    list.append(d)?;
                }
                out.set_item($key, list)?;
            }
        };
    }
    push_bd!(
        "hierarchy_breakdown",
        "class",
        report.hierarchy_breakdown,
        label
    );
    push_bd!("l0_frontier", "class", report.l0_frontier, label);
    push_bd!(
        "l1h1_d0_breakdown",
        "regime",
        report.l1h1_d0_breakdown,
        regime
    );
    if let Some(q) = &report.quotient {
        let qd = PyDict::new(py);
        let ratio = |tot: u64, uniq: u64| {
            if uniq > 0 {
                tot as f64 / uniq as f64
            } else {
                0.0
            }
        };
        qd.set_item("d0_total", q.d0_total)?;
        qd.set_item("d0_unique_matrices", q.d0_unique_matrices)?;
        qd.set_item(
            "d0_compression_ratio",
            ratio(q.d0_total, q.d0_unique_matrices),
        )?;
        qd.set_item(
            "d0_top_classes",
            quotient_classes_py(py, &q.d0_top_classes)?,
        )?;
        qd.set_item("guard_flow_total", q.guard_flow_total)?;
        qd.set_item("guard_flow_unique_classes", q.guard_flow_unique_classes)?;
        qd.set_item(
            "guard_flow_compression_ratio",
            ratio(q.guard_flow_total, q.guard_flow_unique_classes),
        )?;
        qd.set_item(
            "guard_flow_top_classes",
            quotient_classes_py(py, &q.guard_flow_top_classes)?,
        )?;
        out.set_item("quotient", qd)?;
    }
    Ok(out.unbind())
}

pub(crate) fn path_from_py(obj: &Bound<'_, PyAny>) -> PyResult<PathBuf> {
    if let Ok(s) = obj.extract::<String>() {
        return Ok(PathBuf::from(s));
    }
    let fspath = obj.py().import("os")?.getattr("fspath")?.call1((obj,))?;
    Ok(PathBuf::from(fspath.extract::<String>()?))
}

pub(crate) fn extract_nat_row(
    obj: &Bound<'_, PyAny>,
    width: usize,
) -> PyResult<SmallVec<[Nat; 16]>> {
    let mut vals = SmallVec::new();
    fill_nat_row(obj, width, &mut vals)?;
    Ok(vals)
}

/// Fill the caller's state buffer directly on the single-evaluation path.
pub(crate) fn fill_nat_row(
    obj: &Bound<'_, PyAny>,
    width: usize,
    vals: &mut SmallVec<[Nat; 16]>,
) -> PyResult<()> {
    debug_assert!(vals.is_empty());
    vals.reserve_exact(width.min(64));
    if let Ok(tup) = obj.downcast::<PyTuple>() {
        for item in tup.iter_borrowed() {
            vals.push(py_to_nat(&item, false, "state values must be nonnegative")?);
        }
    } else if let Ok(lst) = obj.downcast::<PyList>() {
        for item in lst.iter() {
            vals.push(py_to_nat(&item, false, "state values must be nonnegative")?);
        }
    } else {
        for item in obj.try_iter()? {
            vals.push(py_to_nat(
                &item?,
                false,
                "state values must be nonnegative",
            )?);
        }
    }
    if vals.len() != width {
        return Err(PyValueError::new_err(format!(
            "expected {width} values, got {}",
            vals.len()
        )));
    }
    Ok(())
}

pub(crate) fn extract_stop_var(
    obj: Option<&Bound<'_, PyAny>>,
    width: usize,
) -> PyResult<Option<usize>> {
    let Some(sv_obj) = obj.filter(|v| !v.is_none()) else {
        return Ok(None);
    };
    let sv: isize = sv_obj.extract()?;
    if sv < 0 || (sv as usize) >= width {
        return Err(PyValueError::new_err("stop_variable out of range"));
    }
    Ok(Some(sv as usize))
}

// Convert straight into the result tuple, without a temporary vector of Python objects.
struct StateValue<'a>(&'a Nat);

impl<'py> IntoPyObject<'py> for StateValue<'_> {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        Ok(nat_to_py(py, self.0)?.into_bound(py))
    }
}

pub(crate) fn eval_result_tuple(py: Python<'_>, values: &[Nat]) -> PyResult<Py<PyTuple>> {
    Ok(PyTuple::new(py, values.iter().map(StateValue))?.unbind())
}

pub(crate) fn extract_u64_2d_buffer(
    obj: &Bound<'_, PyAny>,
    width: usize,
) -> PyResult<Option<(usize, Vec<u64>)>> {
    if !obj.hasattr("ndim")? {
        return Ok(None);
    }
    let (is_mv, is_nd) = (obj.hasattr("format")?, obj.hasattr("dtype")?);
    if !is_mv && !is_nd {
        return Ok(None);
    }
    let ndim: usize = obj.getattr("ndim")?.extract()?;
    if ndim != 2 {
        return Err(PyValueError::new_err(format!(
            "expected 2D u64 buffer, got {ndim}D"
        )));
    }
    let shape: (usize, usize) = obj.getattr("shape")?.extract()?;
    if shape.1 != width {
        return Err(PyValueError::new_err(format!(
            "expected buffer width {width}, got {}",
            shape.1
        )));
    }
    if is_mv {
        let itemsize: usize = obj.getattr("itemsize")?.extract()?;
        let fmt: String = obj.getattr("format")?.extract()?;
        if itemsize != 8 || !matches!(fmt.as_str(), "Q" | "<Q" | "=Q" | "L" | "<L" | "=L") {
            return Err(PyTypeError::new_err(format!(
                "expected uint64 memoryview ('Q'/'L', itemsize=8), got format={fmt:?} itemsize={itemsize}"
            )));
        }
    } else {
        let dtype = obj.getattr("dtype")?;
        let kind: String = dtype.getattr("kind")?.extract()?;
        let itemsize: usize = dtype.getattr("itemsize")?.extract()?;
        if kind != "u" || itemsize != 8 {
            return Err(PyTypeError::new_err(format!(
                "expected uint64 array (kind='u', itemsize=8), got kind={kind:?} itemsize={itemsize}"
            )));
        }
        if dtype.getattr("byteorder")?.extract::<String>()? == ">" {
            return Err(PyTypeError::new_err(
                "big-endian u64 arrays are not supported",
            ));
        }
    }
    let raw_obj = obj.call_method0("tobytes")?;
    let raw_bytes = raw_obj.downcast::<PyBytes>()?.as_bytes();
    if raw_bytes.len() != shape.0 * width * 8 {
        return Err(PyValueError::new_err("unexpected buffer byte length"));
    }
    Ok(Some((
        shape.0,
        raw_bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| u64::from_le_bytes(*c))
            .collect(),
    )))
}

fn kv_dict_u64(py: Python<'_>, pairs: &[(&str, u64)]) -> PyResult<Py<PyDict>> {
    let d = PyDict::new(py);
    for &(k, v) in pairs {
        d.set_item(k, v)?;
    }
    Ok(d.unbind())
}

pub(crate) fn pool_stats_to_dict(py: Python<'_>, s: &PoolStats) -> PyResult<Py<PyDict>> {
    kv_dict_u64(
        py,
        &[
            ("tracked_bytes", s.tracked_bytes as u64),
            ("max_ram_bytes", s.max_ram_bytes as u64),
            ("ir_entries", s.ir_entries as u64),
            ("matrix_entries", s.matrix_entries as u64),
            ("support_entries", s.support_entries as u64),
            ("guard_face_entries", s.guard_face_entries as u64),
            ("summary_entries", s.summary_entries as u64),
            ("ir_hits", s.ir_hits),
            ("ir_misses", s.ir_misses),
            ("matrix_hits", s.matrix_hits),
            ("matrix_misses", s.matrix_misses),
            ("support_hits", s.support_hits),
            ("support_misses", s.support_misses),
            ("guard_face_hits", s.guard_face_hits),
            ("guard_face_misses", s.guard_face_misses),
            ("summary_hits", s.summary_hits),
            ("summary_misses", s.summary_misses),
            ("evictions", s.evictions),
            ("disk_loads", s.disk_loads),
            ("disk_saves", s.disk_saves),
        ],
    )
}

pub(crate) fn parse_select_requests(
    requests: &Bound<'_, PyAny>,
) -> PyResult<Vec<(Nat, RustLimits)>> {
    let mut parsed = Vec::new();
    for item in requests.try_iter()? {
        let item = item?;
        let (raw_pid, lim_opt) =
            if item.is_instance_of::<PyTuple>() || item.is_instance_of::<PyList>() {
                let mut parts: SmallVec<[Bound<'_, PyAny>; 2]> = SmallVec::new();
                for sub in item.try_iter()? {
                    parts.push(sub?);
                }
                if parts.len() != 2 {
                    return Err(PyValueError::new_err(
                        "each request must be pid or (pid, limits)",
                    ));
                }
                (parts[0].clone(), Some(parts[1].clone()))
            } else {
                (item, None)
            };
        let pid_nat = py_to_nat(&raw_pid, true, "pid must be >= 1")?;
        if pid_nat.is_zero() {
            return Err(PyValueError::new_err("pid must be >= 1"));
        }
        parsed.push((
            pid_nat,
            extract_limits_arg(lim_opt.as_ref(), "limits must be Limits or None")?,
        ));
    }
    Ok(parsed)
}

pub(crate) fn load_stats_to_dict(py: Python<'_>, st: &LoadStats) -> PyResult<Py<PyDict>> {
    kv_dict_u64(
        py,
        &[
            ("loaded", st.total_loaded() as u64),
            ("requested_pids", st.requested_pids as u64),
            ("matched_pids", st.matched_pids as u64),
            ("ir_loaded", st.ir_loaded as u64),
            ("summary_loaded", st.summary_loaded as u64),
            ("d0_links_loaded", st.d0_links_loaded as u64),
            ("matrix_loaded", st.matrix_loaded as u64),
            ("support_loaded", st.support_loaded as u64),
            ("entries_loaded", st.entries_loaded as u64),
        ],
    )
}

pub(crate) fn parse_batch_inputs(
    py: Python<'_>,
    states: &Bound<'_, PyAny>,
    steps: Option<&Bound<'_, PyAny>>,
    width: usize,
) -> PyResult<ParsedBatchInputs> {
    let single_step = match steps {
        None => Some(Nat::ONE),
        Some(s) if !s.is_instance_of::<PyList>() && !s.is_instance_of::<PyTuple>() => {
            match py_to_nat(s, false, "steps must be >= 0") {
                Ok(n) => Some(n),
                Err(e) if e.is_instance_of::<PyValueError>(py) => return Err(e),
                Err(_) => None,
            }
        }
        _ => None,
    };
    let mut per_row_steps = Vec::new();
    if single_step.is_none() {
        for item in steps.unwrap().try_iter()? {
            per_row_steps.push(py_to_nat(&item?, false, "steps must be >= 0")?);
        }
    }
    let rows_nat: Vec<SmallVec<[Nat; 16]>> =
        if let Some((rows, flat_u64)) = extract_u64_2d_buffer(states, width)? {
            (0..rows)
                .map(|r| {
                    let mut row: SmallVec<[Nat; 16]> = SmallVec::with_capacity(width);
                    if width > 0 {
                        row.extend(
                            flat_u64[r * width..(r + 1) * width]
                                .iter()
                                .copied()
                                .map(Nat::from_u64),
                        );
                    }
                    row
                })
                .collect()
        } else {
            let mut v = Vec::new();
            for item in states.try_iter()? {
                v.push(extract_nat_row(&item?, width)?);
            }
            v
        };
    if single_step.is_none() && per_row_steps.len() != rows_nat.len() {
        return Err(PyValueError::new_err("states and steps length mismatch"));
    }
    Ok((rows_nat, per_row_steps, single_step))
}

#[pyfunction]
#[pyo3(signature = (start, count, *, probe_inputs=None, max_steps=None, threads=None, primes_only=false))]
pub(crate) fn hunt_frontier_batch(
    py: Python<'_>,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    probe_inputs: Option<&Bound<'_, PyAny>>,
    max_steps: Option<&Bound<'_, PyAny>>,
    threads: Option<&Bound<'_, PyAny>>,
    primes_only: bool,
) -> PyResult<Py<PyAny>> {
    let start_u64 = py_to_nonneg_u64(start, "start")?;
    if start_u64 == 0 {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u64 = py_to_nonneg_u64(count, "count")?;
    let max_steps_u64 = match max_steps.filter(|m| !m.is_none()) {
        Some(m) => py_to_nonneg_u64(m, "max_steps")?,
        None => 5000,
    };
    let threads_usize = match threads.filter(|t| !t.is_none()) {
        Some(t) => {
            let v = py_to_nonneg_u64(t, "threads")?;
            if v > u32::MAX as u64 {
                return Err(PyValueError::new_err("threads must fit in u32"));
            }
            v as usize
        }
        None => 0,
    };
    let mut probes: Vec<Vec<u64>> = Vec::new();
    if let Some(pin) = probe_inputs.filter(|p| !p.is_none()) {
        for row_obj in pin.try_iter()? {
            let mut row = Vec::new();
            for item in row_obj?.try_iter()? {
                row.push(py_to_nonneg_u64(&item?, "probe value")?);
            }
            probes.push(row);
        }
    }
    let report = py.allow_threads(|| {
        core_hunt_frontier_batch_filtered(
            start_u64,
            count_u64,
            &probes,
            max_steps_u64,
            threads_usize,
            primes_only,
        )
    });
    let s = serde_json::to_string(&report)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    let loads = py.import("json")?.getattr("loads")?;
    Ok(loads.call1((s,))?.unbind())
}
