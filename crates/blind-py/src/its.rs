//! Wave 46 PyO3 binding (`verify_its`) for Nondeterministic Integer Transition Systems.

use blind_core::its::{verify_its_report, ItsSpec};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyString};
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

/// Verify a nondeterministic integer transition system (`NondetIts`) against a Safety or Termination query.
#[pyfunction]
#[pyo3(signature = (spec, *, smt2=false, lean4=false))]
pub(crate) fn verify_its(
    py: Python<'_>,
    spec: &Bound<'_, PyAny>,
    smt2: bool,
    lean4: bool,
) -> PyResult<Py<PyAny>> {
    let raw_json: String = if spec.is_instance_of::<PyString>() {
        spec.extract::<String>()?
    } else if spec.is_instance_of::<pyo3::types::PyDict>() {
        json_dumps_fn(py)?
            .bind(py)
            .call1((spec,))?
            .extract::<String>()?
    } else {
        return Err(PyTypeError::new_err(
            "spec must be a dict or JSON string",
        ));
    };

    let parsed: ItsSpec = serde_json::from_str(&raw_json)
        .map_err(|e| PyValueError::new_err(format!("invalid ITS spec JSON: {e}")))?;

    let report = py
        .allow_threads(|| verify_its_report(&parsed, smt2, lean4))
        .map_err(PyValueError::new_err)?;

    let out_json = serde_json::to_string(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    Ok(json_loads_fn(py)?.bind(py).call1((out_json,))?.unbind())
}
