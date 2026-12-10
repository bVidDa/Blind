use std::path::PathBuf;

use blind_store::{
    behavioral_hash_program, build_succinct_store_from_range, engine_tag_name, SuccinctCluster,
    SuccinctQuotientStore,
};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyDict};

use crate::{
    extract_limits_arg, hex16, parse_hex16, py_to_nat, py_to_nonneg_u64, store_err_to_py,
    BlindError,
};

fn cluster_to_py(py: Python<'_>, c: &SuccinctCluster) -> PyResult<Py<PyAny>> {
    let d = PyDict::new(py);
    d.set_item("quotient_hash", hex16(&c.quotient_hash))?;
    d.set_item("min_pid", c.min_pid)?;
    d.set_item("pid_count", c.pid_count)?;
    d.set_item("weight_mantissa", c.weight.weight_mantissa)?;
    d.set_item("weight_exp_shift", c.weight.weight_exp_shift)?;
    d.set_item("weight_ratio", c.weight.to_ratio_string())?;
    d.set_item("width", c.width)?;
    d.set_item("engine_tag", c.engine_tag)?;
    d.set_item("engine_class", engine_tag_name(c.engine_tag))?;
    Ok(d.into_any().unbind())
}

#[pyclass(module = "blind_tipl._core")]
pub struct SuccinctStore {
    inner: Option<SuccinctQuotientStore>,
    path: String,
}

impl SuccinctStore {
    fn store_ref(&self) -> PyResult<&SuccinctQuotientStore> {
        self.inner
            .as_ref()
            .ok_or_else(|| BlindError::new_err("SuccinctStore is closed"))
    }
}

#[pymethods]
impl SuccinctStore {
    #[new]
    fn new(py: Python<'_>, path: PathBuf) -> PyResult<Self> {
        Self::open(py, path)
    }

    #[staticmethod]
    fn open(py: Python<'_>, path: PathBuf) -> PyResult<Self> {
        let path_str = path.to_string_lossy().into_owned();
        let store = py
            .allow_threads(|| SuccinctQuotientStore::open(&path))
            .map_err(store_err_to_py)?;
        Ok(Self {
            inner: Some(store),
            path: path_str,
        })
    }

    fn len(&self) -> PyResult<usize> {
        Ok(self.store_ref()?.len())
    }

    fn __len__(&self) -> PyResult<usize> {
        self.len()
    }

    fn file_bytes(&self) -> PyResult<usize> {
        Ok(self.store_ref()?.file_bytes())
    }

    fn get(&self, py: Python<'_>, cid: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        let idx = py_to_nonneg_u64(cid, "cid")?;
        let store = self.store_ref()?;
        let Ok(idx_usize) = usize::try_from(idx) else {
            return Ok(py.None());
        };
        match store.get(idx_usize) {
            Some(c) => cluster_to_py(py, &c),
            None => Ok(py.None()),
        }
    }

    fn lookup_hash(&self, py: Python<'_>, hash_hex: &str) -> PyResult<Py<PyAny>> {
        let key = parse_hex16(hash_hex)?;
        let store = self.store_ref()?;
        match store.lookup_hash(&key) {
            Some(c) => cluster_to_py(py, &c),
            None => Ok(py.None()),
        }
    }

    fn close(&mut self) {
        self.inner = None;
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    #[pyo3(signature = (_exc_type=None, _exc_val=None, _exc_tb=None))]
    fn __exit__(
        &mut self,
        _exc_type: Option<&Bound<'_, PyAny>>,
        _exc_val: Option<&Bound<'_, PyAny>>,
        _exc_tb: Option<&Bound<'_, PyAny>>,
    ) -> bool {
        self.close();
        false
    }

    fn __repr__(&self) -> String {
        match &self.inner {
            Some(s) => format!(
                "SuccinctStore(path={:?}, clusters={}, file_bytes={})",
                self.path,
                s.len(),
                s.file_bytes()
            ),
            None => format!("SuccinctStore(path={:?}, closed=True)", self.path),
        }
    }
}

#[pyfunction]
#[pyo3(signature = (path, start, count, *, limits=None, mode="behavioral"))]
pub(crate) fn build_succinct_store(
    py: Python<'_>,
    path: PathBuf,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
    mode: &str,
) -> PyResult<Py<PyDict>> {
    let start_nat = py_to_nat(start, true, "start must be >= 1")?;
    if start_nat.is_zero() {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u64 = py_to_nonneg_u64(count, "count")?;
    let lim = extract_limits_arg(limits, "limits must be Limits or None")?;
    let mode_owned = mode.to_owned();
    let path_str = path.to_string_lossy().into_owned();

    let stats = py
        .allow_threads(|| {
            build_succinct_store_from_range(&path, &start_nat, count_u64, &lim, &mode_owned)
        })
        .map_err(store_err_to_py)?;

    let d = PyDict::new(py);
    d.set_item("path", path_str)?;
    d.set_item("indexed_pids", stats.indexed_pids)?;
    d.set_item("skipped_pids", stats.skipped_pids)?;
    d.set_item("clusters", stats.clusters)?;
    d.set_item("file_bytes", stats.file_bytes)?;
    d.set_item("mode", stats.mode.as_str())?;
    Ok(d.unbind())
}

#[pyfunction]
#[pyo3(signature = (pid, *, limits=None))]
pub(crate) fn behavioral_hash(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
) -> PyResult<String> {
    let pid_nat = py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let lim = extract_limits_arg(limits, "limits must be Limits or None")?;
    let hash = py
        .allow_threads(|| behavioral_hash_program(&pid_nat, &lim))
        .map_err(store_err_to_py)?;
    Ok(hex16(&hash))
}
