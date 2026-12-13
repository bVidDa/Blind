//! Persistent `DiskStore v5` atlas & behavioral quotient PyO3 bindings:
//! `save_prime_atlas_disk`, `load_prime_atlas_disk`, `save_phase_atlas_disk`,
//! `load_phase_atlas_disk`, `save_quotient_disk`, `lookup_quotient_disk`.

use std::path::PathBuf;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::build_phase_atlas as core_build_phase_atlas;
use blind_core::Pool;
use blind_store::{behavioral_hash_ir, DiskStore, PrimeAtlas, QuotientRecord};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyAny;
use serde_json::{json, Value};

use crate::past::phase_atlas_to_json;
use crate::prime::prime_atlas_to_json;
use crate::py_util::{
    extract_pid_nat, extract_region, parse_limits_str, py_to_u128, value_to_py, LimitsArg,
};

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
    let (ir, _, _) = extract_region(pid, None, &limits.0)?;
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
    let (ir, _, _) = extract_region(pid, None, &limits.0)?;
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
