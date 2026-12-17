use blind_core::ProgramCertificate;
use pyo3::exceptions::{PyRuntimeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyDict};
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

fn parse_json_exact(py: Python<'_>, json_str: &str) -> PyResult<Py<PyAny>> {
    Ok(json_loads_fn(py)?.bind(py).call1((json_str,))?.unbind())
}

pub(crate) fn extract_quotient_budget(val: Option<&Bound<'_, PyAny>>) -> PyResult<Option<usize>> {
    match val.filter(|v| !v.is_none()) {
        None => Ok(None),
        Some(v) => {
            if v.is_instance_of::<pyo3::types::PyBool>() {
                return Err(pyo3::exceptions::PyTypeError::new_err(
                    "quotient_budget must be an integer",
                ));
            }
            let n: i64 = v.extract()?;
            if n < 0 {
                return Err(PyValueError::new_err("quotient_budget must be >= 0"));
            }
            Ok(Some(n as usize))
        }
    }
}

pub(crate) fn cert_to_py_dict(py: Python<'_>, cert: &ProgramCertificate) -> PyResult<Py<PyDict>> {
    let s = serde_json::to_string(cert)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    let obj = parse_json_exact(py, &s)?;
    Ok(obj.downcast_bound::<PyDict>(py)?.clone().unbind())
}

#[pyfunction]
#[pyo3(signature = (pid, initial, stop_variable, *, limits=None, lean4=false, smt2=false, parametric=false, split_spec=false))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_never(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    initial: &Bound<'_, PyAny>,
    stop_variable: usize,
    limits: Option<&Bound<'_, PyAny>>,
    lean4: bool,
    smt2: bool,
    parametric: bool,
    split_spec: bool,
) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let lim = crate::extract_limits_arg(limits, "limits must be Limits or None")?;
    let mut init = Vec::new();
    for item in initial.try_iter()? {
        init.push(crate::py_to_nat(
            &item?,
            true,
            "initial values must be >= 0",
        )?);
    }
    let result = py.allow_threads(move || -> PyResult<_> {
        let nodes = blind_codec::decode(&pid_nat, &lim, None).map_err(crate::codec_err_to_py)?;
        let ir = blind_ir::lower_tree(&nodes).map_err(|e| PyValueError::new_err(e.to_string()))?;
        if init.len() > ir.width {
            return Err(PyValueError::new_err(
                "initial length exceeds program width",
            ));
        }
        init.resize(ir.width, blind_bigint::Nat::ZERO);
        let Some(cert) = blind_core::proof_cert::prove_never_region_certificate(
            &ir,
            &init,
            stop_variable,
            Some(&pid_nat),
        ) else {
            return Ok(None);
        };
        let param_src = if parametric {
            ir.flat_ops().and_then(|ops| {
                blind_core::lean4_export::export_lean4_parametric_theorem(
                    ops, ir.width, &init, &cert,
                )
            })
        } else {
            None
        };
        let is_parametric = param_src.is_some();
        let lean_src = if lean4 {
            Some(param_src.unwrap_or_else(|| {
                blind_core::proof_cert::export_lean4_region_theorem(&ir, &init, &cert)
            }))
        } else {
            None
        };
        let smt2_src = if smt2 {
            blind_core::smt2_export::export_smt2_region_theorem(&ir, &init, &cert)
        } else {
            None
        };
        let cert_json = serde_json::to_string(&cert)
            .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
        let split_bundle = split_spec.then(|| {
            let bundle =
                blind_core::lean4_export::export_lean4_split_bundle(&ir, &init, &cert, parametric);
            (bundle.spec_lean, bundle.proof_lean)
        });
        Ok(Some((
            cert_json,
            lean_src,
            smt2_src,
            is_parametric,
            split_bundle,
        )))
    })?;
    let Some((cert_json, lean_src, smt2_src, is_parametric, split_bundle)) = result else {
        return Ok(py.None());
    };
    let out = PyDict::new(py);
    out.set_item("certificate", parse_json_exact(py, &cert_json)?)?;
    out.set_item("lean4", lean_src)?;
    out.set_item("smt2", smt2_src)?;
    if parametric || split_spec {
        out.set_item("parametric", is_parametric)?;
    }
    if let Some((spec_lean, proof_lean)) = split_bundle {
        out.set_item("lean4_spec", spec_lean)?;
        out.set_item("lean4_proof", proof_lean)?;
    }
    Ok(out.into_any().unbind())
}

fn sequence_terms(sequence: &Bound<'_, PyAny>) -> PyResult<Vec<blind_bigint::Nat>> {
    let mut seq = Vec::new();
    for item in sequence.try_iter()? {
        seq.push(crate::py_to_nat(
            &item?,
            true,
            "sequence terms must be >= 0",
        )?);
    }
    Ok(seq)
}

#[pyfunction]
#[pyo3(signature = (sequence, *, max_order=5, max_ops=None))]
pub(crate) fn synthesize_sequence(
    py: Python<'_>,
    sequence: &Bound<'_, PyAny>,
    max_order: usize,
    max_ops: Option<usize>,
) -> PyResult<Py<PyAny>> {
    let seq = sequence_terms(sequence)?;
    let res = py.allow_threads(|| {
        blind_core::l0::synthesize_program_for_sequence(&seq, max_order, max_ops)
    });
    match res {
        Some(prog) => {
            let s = serde_json::to_string(&prog)
                .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
            parse_json_exact(py, &s)
        }
        None => Ok(py.None()),
    }
}

#[pyfunction]
#[pyo3(signature = (sequences, max_order, max_ops, max_cache_bytes))]
pub(crate) fn synthesize_sequences(
    py: Python<'_>,
    sequences: &Bound<'_, PyAny>,
    max_order: usize,
    max_ops: Option<usize>,
    max_cache_bytes: usize,
) -> PyResult<Py<PyAny>> {
    let rows = sequences
        .try_iter()?
        .map(|row| sequence_terms(&row?))
        .collect::<PyResult<Vec<_>>>()?;
    let json = py
        .allow_threads(move || {
            let programs = blind_core::l0::synthesize_programs_for_sequences(
                &rows,
                max_order,
                max_ops,
                max_cache_bytes,
            );
            serde_json::to_string(&programs)
        })
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    parse_json_exact(py, &json)
}

#[pyfunction]
#[pyo3(signature = (pid, *, stop_variable=None, limits=None))]
pub(crate) fn cone_densities(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    stop_variable: Option<usize>,
    limits: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let lim = crate::extract_limits_arg(limits, "limits must be Limits or None")?;
    let nodes = blind_codec::decode(&pid_nat, &lim, None).map_err(crate::codec_err_to_py)?;
    let ir = blind_ir::lower_tree(&nodes).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let Some(ops) = ir.flat_ops() else {
        return Ok(py.None());
    };
    let res =
        py.allow_threads(|| blind_core::l0::compute_cone_densities(ops, ir.width, stop_variable));
    match res {
        Some(rep) => {
            let s = serde_json::to_string(&rep)
                .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
            parse_json_exact(py, &s)
        }
        None => Ok(py.None()),
    }
}

#[pyfunction]
#[pyo3(signature = (start, count, *, threads=None, collect_frontier=false))]
pub(crate) fn simd_census_l0(
    py: Python<'_>,
    start: u64,
    count: u64,
    threads: Option<usize>,
    collect_frontier: bool,
) -> PyResult<Py<PyAny>> {
    let summary = py.allow_threads(|| {
        blind_core::l0::run_l0_simd_census(start, count, threads, collect_frontier)
    });
    let s = serde_json::to_string(&summary)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    parse_json_exact(py, &s)
}

fn extract_arc_pairs(obj: &Bound<'_, PyAny>) -> PyResult<Vec<(String, u64)>> {
    let mut out = Vec::new();
    if let Ok(d) = obj.downcast::<PyDict>() {
        for (k, v) in d.iter() {
            let name: String = k.extract()?;
            let w = crate::py_to_nonneg_u64(&v, "arc weight")?;
            out.push((name, w));
        }
        return Ok(out);
    }
    for item in obj.try_iter()? {
        let pair = item?;
        let mut it = pair.try_iter()?;
        let name: String = it
            .next()
            .ok_or_else(|| PyValueError::new_err("arc entry must be (place, weight)"))??
            .extract()?;
        let w_obj = it
            .next()
            .ok_or_else(|| PyValueError::new_err("arc entry must be (place, weight)"))??;
        if it.next().is_some() {
            return Err(PyValueError::new_err("arc entry must be (place, weight)"));
        }
        out.push((name, crate::py_to_nonneg_u64(&w_obj, "arc weight")?));
    }
    Ok(out)
}

#[pyfunction]
#[pyo3(signature = (places, transitions))]
pub(crate) fn lower_petri_net(
    py: Python<'_>,
    places: &Bound<'_, PyAny>,
    transitions: &Bound<'_, PyAny>,
) -> PyResult<Py<PyAny>> {
    let mut parsed_places: Vec<(String, blind_bigint::Nat)> = Vec::new();
    if let Ok(d) = places.downcast::<PyDict>() {
        for (k, v) in d.iter() {
            let name: String = k.extract()?;
            let mark = crate::py_to_nat(&v, true, "place marking must be >= 0")?;
            parsed_places.push((name, mark));
        }
    } else {
        for item in places.try_iter()? {
            let pair = item?;
            let mut it = pair.try_iter()?;
            let name: String = it
                .next()
                .ok_or_else(|| PyValueError::new_err("place entry must be (name, marking)"))??
                .extract()?;
            let mark_obj = it
                .next()
                .ok_or_else(|| PyValueError::new_err("place entry must be (name, marking)"))??;
            if it.next().is_some() {
                return Err(PyValueError::new_err("place entry must be (name, marking)"));
            }
            let mark = crate::py_to_nat(&mark_obj, true, "place marking must be >= 0")?;
            parsed_places.push((name, mark));
        }
    }

    let mut parsed_tr: Vec<blind_core::l0::PetriTransition> = Vec::new();
    for (idx, item) in transitions.try_iter()?.enumerate() {
        let obj = item?;
        if let Ok(d) = obj.downcast::<PyDict>() {
            let name: String = match d.get_item("name")? {
                Some(n) if !n.is_none() => n.extract()?,
                _ => format!("T{idx}"),
            };
            let ins = match d.get_item("inputs")? {
                Some(v) => extract_arc_pairs(&v)?,
                None => Vec::new(),
            };
            let outs = match d.get_item("outputs")? {
                Some(v) => extract_arc_pairs(&v)?,
                None => Vec::new(),
            };
            parsed_tr.push(blind_core::l0::PetriTransition {
                name,
                inputs: ins,
                outputs: outs,
            });
        } else {
            let mut it = obj.try_iter()?;
            let name: String = it
                .next()
                .ok_or_else(|| {
                    PyValueError::new_err("transition must be (name, inputs, outputs) or dict")
                })??
                .extract()?;
            let ins_obj = it.next().ok_or_else(|| {
                PyValueError::new_err("transition must be (name, inputs, outputs) or dict")
            })??;
            let outs_obj = it.next().ok_or_else(|| {
                PyValueError::new_err("transition must be (name, inputs, outputs) or dict")
            })??;
            if it.next().is_some() {
                return Err(PyValueError::new_err(
                    "transition must be (name, inputs, outputs) or dict",
                ));
            }
            parsed_tr.push(blind_core::l0::PetriTransition {
                name,
                inputs: extract_arc_pairs(&ins_obj)?,
                outputs: extract_arc_pairs(&outs_obj)?,
            });
        }
    }

    let lowered = py
        .allow_threads(|| blind_core::l0::lower_petri_net_to_tipl(&parsed_places, &parsed_tr))
        .map_err(PyValueError::new_err)?;
    let s = serde_json::to_string(&lowered)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    parse_json_exact(py, &s)
}
