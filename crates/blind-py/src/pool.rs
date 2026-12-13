use blind_bigint::{BitBudget, Nat};
use blind_core::pool::programs::ProgramRegistry;
use blind_core::{
    EvalResult as CoreEvalResult, Pool as CorePool, PoolConfig, StopResult as CoreStopResult,
};
use blind_ir::RegionIr;
use blind_store::{DiskStore, SyncMode};
use pyo3::exceptions::{PyRuntimeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyDict, PyList, PyTuple};
use smallvec::SmallVec;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

use crate::inspect_py::{cert_to_py_dict, extract_quotient_budget};
use crate::synth::{
    eval_result_tuple, extract_nat_row, extract_stop_var, fill_nat_row, load_stats_to_dict,
    parse_batch_inputs, parse_select_requests, path_from_py, pool_stats_to_dict,
};
use crate::{
    eval_err_to_py, extract_limits_arg, nat_to_py, parse_hex16, py_to_nat, py_to_nonneg_u64,
    store_err_to_py, EvalResult, StopResult,
};

type CompatEvalJson = (Vec<String>, String, String, Option<String>, bool);

struct PoolInner {
    pool: Option<CorePool>,
    programs: ProgramRegistry,
    attached_disk: Option<(PathBuf, DiskStore)>,
    wide_widths: Vec<usize>,
}

impl PoolInner {
    fn pool_and_programs(&mut self) -> PyResult<(&mut CorePool, &mut ProgramRegistry)> {
        let pool = self
            .pool
            .as_mut()
            .ok_or_else(|| PyRuntimeError::new_err("Pool is closed"))?;
        Ok((pool, &mut self.programs))
    }
    fn pool_mut(&mut self) -> PyResult<&mut CorePool> {
        Ok(self.pool_and_programs()?.0)
    }
    fn pool_ref(&self) -> PyResult<&CorePool> {
        self.pool
            .as_ref()
            .ok_or_else(|| PyRuntimeError::new_err("Pool is closed"))
    }
}

fn lock_inner(arc: &Mutex<PoolInner>) -> MutexGuard<'_, PoolInner> {
    arc.lock().unwrap_or_else(|e| e.into_inner())
}

fn disk_rt_err(ctx: &str, err: impl core::fmt::Display) -> PyErr {
    PyRuntimeError::new_err(format!("{ctx}: {err}"))
}

#[pyclass(dict, weakref, module = "blind_tipl._core")]
pub struct Pool {
    inner: Arc<Mutex<PoolInner>>,
    is_open: AtomicBool,
}

#[pymethods]
impl Pool {
    #[new]
    #[pyo3(signature = (*, max_ram_bytes=None, max_value_bits=Some(1 << 20)))]
    fn new(max_ram_bytes: Option<usize>, max_value_bits: Option<u64>) -> Self {
        let mut cfg = PoolConfig::default();
        if let Some(ram) = max_ram_bytes.filter(|&r| r > 0) {
            cfg.max_ram_bytes = ram;
        }
        cfg.bit_budget = match max_value_bits {
            None | Some(0) => BitBudget {
                max_value_bits: None,
                ..BitBudget::default()
            },
            Some(bits) => BitBudget {
                max_value_bits: Some(bits),
                ..BitBudget::default()
            },
        };
        Self {
            inner: Arc::new(Mutex::new(PoolInner {
                pool: Some(CorePool::new(cfg)),
                programs: ProgramRegistry::default(),
                attached_disk: None,
                wide_widths: Vec::new(),
            })),
            is_open: AtomicBool::new(true),
        }
    }

    fn close(&self) {
        self.is_open.store(false, Ordering::Release);
        let mut g = lock_inner(&self.inner);
        g.attached_disk = None;
        g.programs = ProgramRegistry::default();
        g.pool = None;
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    #[pyo3(signature = (*_exc))]
    fn __exit__(&self, _exc: &Bound<'_, PyTuple>) {
        self.close();
    }

    #[pyo3(signature = (pid, *, limits=None, max_instructions=None))]
    fn analyze(
        &self,
        py: Python<'_>,
        pid: &Bound<'_, PyAny>,
        limits: Option<&Bound<'_, PyAny>>,
        max_instructions: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<AnalyzedProgram> {
        let pid_nat = py_to_nat(pid, false, "pid must be >= 1")?;
        if pid_nat.is_zero() {
            return Err(PyValueError::new_err("pid must be >= 1"));
        }
        let lim = extract_limits_arg(limits, "limits must be Limits or None")?;
        let max_inst = match max_instructions.filter(|m| !m.is_none()) {
            Some(mi) => {
                let v: i64 = mi.extract()?;
                if v < 0 {
                    return Err(PyValueError::new_err("max_instructions must be >= 0"));
                }
                Some(v as usize)
            }
            None => None,
        };
        let analyze = |mut guard: MutexGuard<'_, PoolInner>| -> PyResult<(Arc<RegionIr>, u64)> {
            let (pool, programs) = guard.pool_and_programs()?;
            let (id, ir) = programs
                .analyze_tracked(pool, &pid_nat, &lim, max_inst)
                .map_err(eval_err_to_py)?;
            if ir.width > 64 && !guard.wide_widths.contains(&ir.width) {
                guard.wide_widths.push(ir.width);
            }
            Ok((ir, id))
        };
        // Small PIDs have shallow decodes. Avoid a GIL round trip on an
        // uncontended pool, but never wait for the pool with the GIL held.
        let fast = pid_nat.bit_len() <= 16 && max_inst.is_none();
        let (ir, program_id) = match fast.then(|| self.inner.try_lock().ok()).flatten() {
            Some(guard) => analyze(guard),
            None => py.allow_threads(|| analyze(lock_inner(&self.inner))),
        }?;
        let (width, depth) = (ir.width, ir.depth);
        let (has_deltas, has_guards, has_calls) = (ir.has_deltas, ir.has_guards, ir.has_calls);
        Ok(AnalyzedProgram {
            inner: Arc::clone(&self.inner),
            ir,
            program_id,
            width,
            depth,
            has_deltas,
            has_guards,
            has_calls,
            needs_bigint: AtomicBool::new(false),
            prefer_bin_steps: Mutex::new(None),
        })
    }

    #[pyo3(signature = (pid, *, limits=None, quotient_budget=None))]
    fn inspect(
        &self,
        py: Python<'_>,
        pid: &Bound<'_, PyAny>,
        limits: Option<&Bound<'_, PyAny>>,
        quotient_budget: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyDict>> {
        let pid_nat = py_to_nat(pid, false, "pid must be >= 1")?;
        if pid_nat.is_zero() {
            return Err(PyValueError::new_err("pid must be >= 1"));
        }
        let lim = extract_limits_arg(limits, "limits must be Limits or None")?;
        let qb = extract_quotient_budget(quotient_budget)?;
        let cert = py.allow_threads(|| {
            lock_inner(&self.inner)
                .pool_mut()?
                .inspect(&pid_nat, &lim, qb)
                .map_err(eval_err_to_py)
        })?;
        cert_to_py_dict(py, &cert)
    }

    fn stats(&self, py: Python<'_>) -> PyResult<Py<PyDict>> {
        let s = lock_inner(&self.inner).pool_ref()?.stats();
        pool_stats_to_dict(py, &s)
    }

    fn shrink_to_fit(&self, py: Python<'_>) -> PyResult<()> {
        py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let (pool, programs) = guard.pool_and_programs()?;
            pool.shrink_to_fit();
            programs.prune_and_shrink(pool);
            Ok(())
        })
    }

    #[pyo3(signature = (path, full_sync=false))]
    fn save(
        &self,
        py: Python<'_>,
        path: &Bound<'_, PyAny>,
        full_sync: bool,
    ) -> PyResult<Py<PyDict>> {
        let req_path = path_from_py(path)?;
        let (written, d0_rows, written_bytes, payload_bytes) = py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let inner = &mut *guard;
            let pool = inner
                .pool
                .as_mut()
                .ok_or_else(|| PyRuntimeError::new_err("Pool is closed"))?;
            if full_sync {
                let mut st = DiskStore::open_with_sync(&req_path, SyncMode::Full)
                    .map_err(store_err_to_py)?;
                let delta = st.save_pool_delta_stats(pool).map_err(store_err_to_py)?;
                let payload_b = st.payload_bytes().map_err(store_err_to_py)?;
                return Ok::<_, PyErr>((
                    delta.total_rows,
                    Some(delta.d0_entry_rows),
                    Some(delta.written_bytes),
                    payload_b,
                ));
            }
            let (w, payload_b) = match inner.attached_disk.as_mut() {
                Some((ap, store)) if ap.as_path() == req_path.as_path() => (
                    store.save_pool_delta(pool).map_err(store_err_to_py)?,
                    store.payload_bytes().map_err(store_err_to_py)?,
                ),
                _ => {
                    let (delta, payload_b) =
                        DiskStore::save_pool_delta_to_path(&req_path, SyncMode::Normal, pool)
                            .map_err(store_err_to_py)?;
                    (delta.total_rows, payload_b)
                }
            };
            Ok((w, None, None, payload_b))
        })?;
        let d = PyDict::new(py);
        d.set_item("written", written)?;
        d.set_item("disk_payload_bytes", payload_bytes)?;
        if full_sync {
            d.set_item("d0_entry_rows", d0_rows.unwrap_or(0))?;
            d.set_item("written_bytes", written_bytes.unwrap_or(0))?;
            d.set_item("sync_mode", "full")?;
        }
        Ok(d.unbind())
    }

    #[pyo3(signature = (path, full_sync=false))]
    fn save_disk(
        &self,
        py: Python<'_>,
        path: &Bound<'_, PyAny>,
        full_sync: bool,
    ) -> PyResult<Py<PyDict>> {
        self.save(py, path, full_sync)
    }

    fn load(&self, py: Python<'_>, path: &Bound<'_, PyAny>) -> PyResult<Py<PyDict>> {
        let req_path = path_from_py(path)?;
        let loaded = py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let pool = guard.pool_mut()?;
            DiskStore::open_readonly(&req_path)
                .and_then(|st| st.load_into_pool(pool))
                .map_err(store_err_to_py)
        })?;
        let d = PyDict::new(py);
        d.set_item("loaded", loaded)?;
        Ok(d.unbind())
    }

    fn load_selected_disk(
        &self,
        py: Python<'_>,
        path: &Bound<'_, PyAny>,
        requests: &Bound<'_, PyAny>,
    ) -> PyResult<Py<PyDict>> {
        let req_path = path_from_py(path)?;
        let parsed = parse_select_requests(requests)?;
        let st = py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let pool = guard.pool_mut()?;
            DiskStore::open_readonly(&req_path)
                .and_then(|s| s.load_selected(pool, &parsed))
                .map_err(store_err_to_py)
        })?;
        load_stats_to_dict(py, &st)
    }

    fn attach_disk(&self, py: Python<'_>, path: &Bound<'_, PyAny>) -> PyResult<u64> {
        let req_path = path_from_py(path)?;
        let msg = format!("failed to attach disk store '{}'", req_path.display());
        py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let inner = &mut *guard;
            let pool = inner
                .pool
                .as_mut()
                .ok_or_else(|| PyRuntimeError::new_err("Pool is closed"))?;
            inner.attached_disk = None;
            let store = DiskStore::open(&req_path).map_err(|e| disk_rt_err(&msg, e))?;
            let loaded = store
                .load_into_pool(pool)
                .map_err(|e| disk_rt_err(&msg, e))?;
            inner.attached_disk = Some((req_path, store));
            Ok(loaded as u64)
        })
    }

    #[pyo3(signature = (full_sync=false))]
    fn flush_disk(&self, py: Python<'_>, full_sync: bool) -> PyResult<u64> {
        py.allow_threads(|| {
            let mut guard = lock_inner(&self.inner);
            let inner = &mut *guard;
            let pool = inner
                .pool
                .as_mut()
                .ok_or_else(|| PyRuntimeError::new_err("Pool is closed"))?;
            let Some((ref path, ref mut store)) = inner.attached_disk else {
                return Err(PyRuntimeError::new_err("no disk store attached to Pool"));
            };
            let ctx = "failed to flush attached disk store";
            if full_sync {
                let mut fs = DiskStore::open_with_sync(path, SyncMode::Full)
                    .map_err(|e| disk_rt_err(ctx, e))?;
                let delta = fs
                    .save_pool_delta_stats(pool)
                    .map_err(|e| disk_rt_err(ctx, e))?;
                return Ok(delta.total_rows as u64);
            }
            Ok(store
                .save_pool_delta(pool)
                .map_err(|e| disk_rt_err(ctx, e))? as u64)
        })
    }

    fn prune_disk(
        &self,
        py: Python<'_>,
        path: &Bound<'_, PyAny>,
        max_bytes: &Bound<'_, PyAny>,
    ) -> PyResult<usize> {
        let _ = lock_inner(&self.inner).pool_ref()?;
        let req_path = path_from_py(path)?;
        let mb = py_to_nonneg_u64(max_bytes, "max_bytes")? as usize;
        py.allow_threads(|| {
            DiskStore::open(&req_path)
                .and_then(|mut st| {
                    let deleted = st.prune_lru(mb)?;
                    st.checkpoint_truncate()?;
                    Ok(deleted)
                })
                .map_err(store_err_to_py)
        })
    }

    fn lookup_matrix_pid(&self, py: Python<'_>, hash_hex: &str) -> PyResult<Option<Py<PyAny>>> {
        let bytes = parse_hex16(hash_hex)?;
        let found = lock_inner(&self.inner)
            .pool_ref()?
            .lookup_matrix_pid(&blind_core::d0::MatrixHash(bytes))
            .cloned();
        found.map(|n| nat_to_py(py, &n)).transpose()
    }

    fn lookup_leaf_matrix_pid(
        &self,
        py: Python<'_>,
        hash_hex: &str,
    ) -> PyResult<Option<Py<PyAny>>> {
        let bytes = parse_hex16(hash_hex)?;
        let found = lock_inner(&self.inner)
            .pool_ref()?
            .lookup_leaf_matrix_pid(&blind_core::d0::LeafMatrixHash(bytes))
            .cloned();
        found.map(|n| nat_to_py(py, &n)).transpose()
    }

    #[getter]
    fn _ptr(&self) -> Option<usize> {
        self.is_open.load(Ordering::Relaxed).then_some(1)
    }

    #[getter]
    fn _wide_bufs(&self, py: Python<'_>) -> PyResult<Py<PyDict>> {
        let guard = lock_inner(&self.inner);
        let d = PyDict::new(py);
        for &w in &guard.wide_widths {
            d.set_item(w, py.None())?;
        }
        Ok(d.unbind())
    }

    #[getter]
    fn _nat(slf: Py<Self>, py: Python<'_>) -> PyResult<Py<PyAny>> {
        Ok(py
            .import("blind_tipl._bridge")?
            .getattr("_CoreCompatNative")?
            .call1((slf,))?
            .unbind())
    }

    fn _eval_json_compat(
        &self,
        program_id: u64,
        inputs: Vec<String>,
        steps_dec: &str,
        stop_var: i64,
    ) -> PyResult<CompatEvalJson> {
        let mut initial = Vec::with_capacity(inputs.len());
        for s in inputs {
            initial.push(Nat::from_decimal_str(&s).map_err(PyValueError::new_err)?);
        }
        let steps = Nat::from_decimal_str(steps_dec).map_err(PyValueError::new_err)?;
        let sv = (stop_var >= 0).then_some(stop_var as usize);
        let mut guard = lock_inner(&self.inner);
        let (pool, programs) = guard.pool_and_programs()?;
        let ir = programs
            .resolve(pool, program_id)
            .ok_or_else(|| PyValueError::new_err("unknown program_id"))?;
        let res = pool
            .evaluate(&ir, &initial, &steps, sv)
            .map_err(eval_err_to_py)?;
        let vals = res.values.iter().map(Nat::to_decimal_string).collect();
        let (kind, fz) = match res.first_zero {
            CoreStopResult::Found(t) => ("found".to_owned(), Some(t.to_decimal_string())),
            CoreStopResult::UpTo(t) => ("up_to".to_owned(), Some(t.to_decimal_string())),
            CoreStopResult::Never => ("never".to_owned(), None),
        };
        Ok((
            vals,
            res.steps.to_decimal_string(),
            kind,
            fz,
            res.terminated,
        ))
    }
}

#[pyclass(frozen, module = "blind_tipl._core")]
pub struct AnalyzedProgram {
    inner: Arc<Mutex<PoolInner>>,
    ir: Arc<RegionIr>,
    #[pyo3(get)]
    program_id: u64,
    #[pyo3(get)]
    width: usize,
    #[pyo3(get)]
    depth: usize,
    #[pyo3(get)]
    has_deltas: bool,
    #[pyo3(get)]
    has_guards: bool,
    #[pyo3(get)]
    has_calls: bool,
    needs_bigint: AtomicBool,
    prefer_bin_steps: Mutex<Option<u64>>,
}

impl Drop for AnalyzedProgram {
    fn drop(&mut self) {
        let mut guard = lock_inner(&self.inner);
        if guard.pool.is_some() {
            guard.programs.release(self.program_id);
        }
    }
}

impl AnalyzedProgram {
    fn note_bigint_if_needed(&self, steps_nat: &Nat, res: &CoreEvalResult) {
        let Some(steps_u64) = steps_nat.to_u64() else {
            return;
        };
        let overflow = res.steps.to_u64().is_none()
            || res.values.iter().any(|v| v.to_u64().is_none())
            || matches!(&res.first_zero, CoreStopResult::Found(t) | CoreStopResult::UpTo(t) if t.to_u64().is_none());
        if overflow {
            self.needs_bigint.store(true, Ordering::Relaxed);
            let mut pref = self
                .prefer_bin_steps
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if pref.is_none_or(|p| steps_u64 < p) {
                *pref = Some(steps_u64);
            }
        }
    }

    fn eval_inner(
        &self,
        py: Python<'_>,
        values: &Bound<'_, PyAny>,
        steps: Option<&Bound<'_, PyAny>>,
        sv: Option<usize>,
    ) -> PyResult<CoreEvalResult> {
        let steps_nat = steps.map_or_else(
            || Ok(Nat::ONE),
            |s| py_to_nat(s, false, "steps must be >= 0"),
        )?;
        let mut initial = SmallVec::new();
        fill_nat_row(values, self.ir.width, &mut initial)?;
        let res = if steps_nat.to_u64().is_none_or(|t| t > 1000) {
            py.allow_threads(|| {
                lock_inner(&self.inner)
                    .pool_mut()?
                    .evaluate(&self.ir, &initial, &steps_nat, sv)
                    .map_err(eval_err_to_py)
            })?
        } else {
            lock_inner(&self.inner)
                .pool_mut()?
                .evaluate(&self.ir, &initial, &steps_nat, sv)
                .map_err(eval_err_to_py)?
        };
        self.note_bigint_if_needed(&steps_nat, &res);
        Ok(res)
    }

    fn run_batch_rows(
        &self,
        py: Python<'_>,
        rows: &[SmallVec<[Nat; 16]>],
        steps: &[Nat],
        single: Option<&Nat>,
    ) -> PyResult<Py<PyList>> {
        if rows.is_empty() {
            return Ok(PyList::empty(py).unbind());
        }
        let outputs = py.allow_threads(|| -> PyResult<Vec<Vec<Nat>>> {
            let mut guard = lock_inner(&self.inner);
            let pool = guard.pool_mut()?;
            let mut out = Vec::with_capacity(rows.len());
            for (r, row) in rows.iter().enumerate() {
                let st = single.unwrap_or_else(|| &steps[r]);
                out.push(
                    pool.evaluate(&self.ir, row, st, None)
                        .map_err(eval_err_to_py)?
                        .values,
                );
            }
            Ok(out)
        })?;
        let list = PyList::empty(py);
        for vals in outputs {
            list.append(eval_result_tuple(py, &vals)?)?;
        }
        Ok(list.unbind())
    }
}

#[pymethods]
impl AnalyzedProgram {
    /// Stream existing Python quotient classes. Never hold a pool lock while
    /// advancing a Python iterator or extracting its objects.
    fn _query_orbit_batch(
        &self,
        rows: &Bound<'_, PyAny>,
        seed: Vec<u64>,
        var_index: usize,
        prefixes: Vec<Vec<u64>>,
        max_results: usize,
    ) -> PyResult<Option<Vec<blind_store::orbit_bridge::OrbitRow>>> {
        use blind_store::orbit_bridge::{ClusterPrior, IndexedOrbit};
        let Some(mut batch) = IndexedOrbit::new(seed, var_index, prefixes, max_results) else {
            return Ok(None);
        };
        for row in rows.try_iter()? {
            let (program, prior): (PyRef<'_, Self>, ClusterPrior) = row?.extract()?;
            let mut guard = lock_inner(&program.inner);
            let Ok(pool) = guard.pool_mut() else {
                return Ok(None);
            };
            if !batch.push(pool, Arc::clone(&program.ir), prior) {
                return Ok(None);
            }
        }
        Ok(Some(batch.finish()))
    }

    #[getter]
    fn ir_hash(&self) -> String {
        self.ir.ir_hash.to_hex()
    }
    #[getter]
    fn _needs_bigint(&self) -> bool {
        self.needs_bigint.load(Ordering::Relaxed)
    }
    #[getter]
    fn _prefer_bin_steps(&self) -> Option<u64> {
        *self
            .prefer_bin_steps
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }

    #[pyo3(signature = (values, steps=None, stop_variable=None))]
    fn evaluate(
        &self,
        py: Python<'_>,
        values: &Bound<'_, PyAny>,
        steps: Option<&Bound<'_, PyAny>>,
        stop_variable: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<EvalResult> {
        let sv = extract_stop_var(stop_variable, self.ir.width)?;
        Ok(EvalResult::from_rust(
            self.eval_inner(py, values, steps, sv)?,
        ))
    }

    #[pyo3(signature = (values, steps=None))]
    fn apply(
        &self,
        py: Python<'_>,
        values: &Bound<'_, PyAny>,
        steps: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyTuple>> {
        let res = self.eval_inner(py, values, steps, None)?;
        eval_result_tuple(py, &res.values)
    }

    fn first_zero_until(
        &self,
        py: Python<'_>,
        values: &Bound<'_, PyAny>,
        steps: &Bound<'_, PyAny>,
        stop_variable: &Bound<'_, PyAny>,
    ) -> PyResult<StopResult> {
        if stop_variable.is_none() {
            return Err(PyTypeError::new_err("stop_variable must be an integer"));
        }
        let sv_idx = extract_stop_var(Some(stop_variable), self.ir.width)?
            .ok_or_else(|| PyTypeError::new_err("stop_variable must be an integer"))?;
        let steps_nat = py_to_nat(steps, false, "steps must be >= 0")?;
        let mut initial = SmallVec::new();
        fill_nat_row(values, self.ir.width, &mut initial)?;
        let res = py.allow_threads(|| {
            lock_inner(&self.inner)
                .pool_mut()?
                .first_zero_until(&self.ir, &initial, &steps_nat, sv_idx)
                .map_err(eval_err_to_py)
        })?;
        Ok(StopResult::from_rust(res))
    }

    fn evaluate_batch(&self, py: Python<'_>, queries: &Bound<'_, PyAny>) -> PyResult<Py<PyList>> {
        let width = self.ir.width;
        let mut parsed = Vec::new();
        for q in queries.try_iter()? {
            let mut parts: SmallVec<[Bound<'_, PyAny>; 3]> = SmallVec::new();
            for item in q?.try_iter()? {
                parts.push(item?);
            }
            if parts.len() != 2 && parts.len() != 3 {
                return Err(PyValueError::new_err(
                    "each batch query must be (values, steps[, stop_variable])",
                ));
            }
            parsed.push((
                extract_nat_row(&parts[0], width)?,
                py_to_nat(&parts[1], false, "steps must be >= 0")?,
                extract_stop_var(parts.get(2), width)?,
            ));
        }
        if parsed.is_empty() {
            return Ok(PyList::empty(py).unbind());
        }
        let results = py.allow_threads(|| -> PyResult<Vec<CoreEvalResult>> {
            let mut guard = lock_inner(&self.inner);
            let pool = guard.pool_mut()?;
            parsed
                .iter()
                .map(|(vals, st, sv)| {
                    pool.evaluate(&self.ir, vals, st, *sv)
                        .map_err(eval_err_to_py)
                })
                .collect()
        })?;
        let list = PyList::empty(py);
        for ((_, st, _), res) in parsed.iter().zip(results) {
            self.note_bigint_if_needed(st, &res);
            list.append(Py::new(py, EvalResult::from_rust(res))?)?;
        }
        Ok(list.unbind())
    }

    #[pyo3(signature = (states, steps=None))]
    fn batch_apply(
        &self,
        py: Python<'_>,
        states: &Bound<'_, PyAny>,
        steps: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyList>> {
        let (rows_nat, per_row_steps, single_step) =
            parse_batch_inputs(py, states, steps, self.ir.width)?;
        self.run_batch_rows(py, &rows_nat, &per_row_steps, single_step.as_ref())
    }

    #[pyo3(signature = (*, quotient_budget=None))]
    fn inspect(
        &self,
        py: Python<'_>,
        quotient_budget: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyDict>> {
        let qb = extract_quotient_budget(quotient_budget)?;
        let cert = py.allow_threads(|| {
            lock_inner(&self.inner)
                .pool_mut()?
                .inspect_ir(&self.ir, None, qb)
                .map_err(eval_err_to_py)
        })?;
        cert_to_py_dict(py, &cert)
    }

    #[pyo3(signature = (states, steps=None))]
    fn apply_batch(
        &self,
        py: Python<'_>,
        states: &Bound<'_, PyAny>,
        steps: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyList>> {
        self.batch_apply(py, states, steps)
    }
}

#[pyfunction]
#[pyo3(signature = (program, states, steps=None))]
pub(crate) fn batch_apply(
    py: Python<'_>,
    program: &AnalyzedProgram,
    states: &Bound<'_, PyAny>,
    steps: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyList>> {
    program.batch_apply(py, states, steps)
}
