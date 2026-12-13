//! Thin zero-overhead PyO3 bindings for `blind-cone` (stateless delta-path resolver + stateful `PathCone`).

use blind_cone::{
    path_is_feasible as rust_path_is_feasible,
    query_sign_possibilities as rust_query_sign_possibilities,
    resolve_delta_sign as rust_resolve_delta_sign, Branch, DeltaSign, PathCone as RustPathCone,
    PathConstraint, ResolveOptions, DEFAULT_MAX_RAYS,
};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyAny, PySequence, PyTuple};
use smallvec::SmallVec;

type DeltaVec = SmallVec<[i128; 16]>;
type OwnedPath = Vec<(DeltaVec, Branch)>;

#[inline]
fn extract_i128_vec(obj: &Bound<'_, PyAny>) -> PyResult<DeltaVec> {
    if let Ok(tup) = obj.downcast::<PyTuple>() {
        let mut out = SmallVec::with_capacity(tup.len());
        for item in tup.iter() {
            out.push(item.extract::<i128>()?);
        }
        return Ok(out);
    }
    let seq = obj.downcast::<PySequence>()?;
    let len = seq.len()?;
    let mut out = SmallVec::with_capacity(len);
    for i in 0..len {
        out.push(seq.get_item(i)?.extract::<i128>()?);
    }
    Ok(out)
}

#[inline]
fn extract_branch(obj: &Bound<'_, PyAny>) -> PyResult<Branch> {
    if let Ok(code) = obj.extract::<u8>() {
        return Branch::from_u8(code)
            .ok_or_else(|| PyValueError::new_err(format!("branch must be 1 (LT), 2 (EQ), or 3 (GT), got {code}")));
    }
    if let Ok(s) = obj.extract::<&str>() {
        return match s {
            "lt" | "LT" | "<" => Ok(Branch::Lt),
            "eq" | "EQ" | "=" | "==" => Ok(Branch::Eq),
            "gt" | "GT" | ">" => Ok(Branch::Gt),
            _ => Err(PyValueError::new_err(format!("unsupported branch: {s}"))),
        };
    }
    Err(PyValueError::new_err("branch must be 1/2/3 or 'lt'/'eq'/'gt'"))
}

fn extract_path(path_obj: &Bound<'_, PyAny>, expected_dim: usize) -> PyResult<OwnedPath> {
    let seq = path_obj.downcast::<PySequence>()?;
    let len = seq.len()?;
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let pair = seq.get_item(i)?;
        let pseq = pair.downcast::<PySequence>()?;
        if pseq.len()? != 2 {
            return Err(PyValueError::new_err("each path item must be a (delta, branch) pair"));
        }
        let d = extract_i128_vec(&pseq.get_item(0)?)?;
        if d.len() != expected_dim {
            return Err(PyValueError::new_err(format!(
                "path constraint {} has dimension {}, expected {}",
                i,
                d.len(),
                expected_dim
            )));
        }
        let b = extract_branch(&pseq.get_item(1)?)?;
        out.push((d, b));
    }
    Ok(out)
}

/// Stateless drop-in replacement for `legacy_pid_system.analyze._delta_sign(delta_key, path)`.
///
/// Returns:
/// - `1` (`LT`), `2` (`EQ`), `3` (`GT`) when forced,
/// - `None` when unforced (all three signs possible),
/// - `0` when the path itself is strictly infeasible (detected when `assume_path_feasible=False`
///   or when the connected component of `delta` is infeasible).
#[pyfunction]
#[pyo3(signature = (delta, path, assume_path_feasible=true, max_rays=DEFAULT_MAX_RAYS))]
pub fn resolve_delta_sign(
    delta: &Bound<'_, PyAny>,
    path: &Bound<'_, PyAny>,
    assume_path_feasible: bool,
    max_rays: usize,
) -> PyResult<Option<u8>> {
    let d = extract_i128_vec(delta)?;
    let stored = extract_path(path, d.len())?;
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    Ok(match rust_resolve_delta_sign(&d, &pcs, opts) {
        DeltaSign::Forced(b) => Some(b as u8),
        DeltaSign::Unforced => None,
        DeltaSign::InfeasiblePath => Some(0),
    })
}

/// Batch version of `resolve_delta_sign` over a sequence of `(delta, path)` queries,
/// returning `(results, elapsed_ns)` to measure pure Rust engine speed without per-call Python overhead.
#[pyfunction]
#[pyo3(signature = (queries, assume_path_feasible=true, max_rays=DEFAULT_MAX_RAYS))]
pub fn resolve_delta_sign_batch(
    queries: &Bound<'_, PyAny>,
    assume_path_feasible: bool,
    max_rays: usize,
) -> PyResult<(Vec<Option<u8>>, u64)> {
    let seq = queries.downcast::<PySequence>()?;
    let nq = seq.len()?;
    let mut parsed: Vec<(DeltaVec, OwnedPath)> = Vec::with_capacity(nq);
    for i in 0..nq {
        let item = seq.get_item(i)?;
        let pair = item.downcast::<PySequence>()?;
        if pair.len()? != 2 {
            return Err(PyValueError::new_err("each query must be (delta, path)"));
        }
        let d = extract_i128_vec(&pair.get_item(0)?)?;
        let p = extract_path(&pair.get_item(1)?, d.len())?;
        parsed.push((d, p));
    }

    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    let t0 = std::time::Instant::now();
    let mut results: Vec<Option<u8>> = Vec::with_capacity(nq);
    let mut pcs: SmallVec<[PathConstraint<'_>; 32]> = SmallVec::new();
    for (d, p) in &parsed {
        pcs.clear();
        for (v, b) in p {
            pcs.push(PathConstraint::new(v.as_slice(), *b));
        }
        let code = match rust_resolve_delta_sign(d, &pcs, opts) {
            DeltaSign::Forced(b) => Some(b as u8),
            DeltaSign::Unforced => None,
            DeltaSign::InfeasiblePath => Some(0),
        };
        results.push(code);
    }
    let elapsed_ns = t0.elapsed().as_nanos() as u64;
    Ok((results, elapsed_ns))
}

/// Exact `(can_lt, can_eq, can_gt)` sign possibilities for `delta · x` given `path`.
#[pyfunction]
#[pyo3(signature = (delta, path, assume_path_feasible=true, max_rays=DEFAULT_MAX_RAYS))]
pub fn query_sign_possibilities(
    delta: &Bound<'_, PyAny>,
    path: &Bound<'_, PyAny>,
    assume_path_feasible: bool,
    max_rays: usize,
) -> PyResult<(bool, bool, bool)> {
    let d = extract_i128_vec(delta)?;
    let stored = extract_path(path, d.len())?;
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    Ok(rust_query_sign_possibilities(&d, &pcs, opts).as_tuple())
}

/// Exact strict feasibility check for a homogeneous `path` on `x ∈ R^dim_{> 0}`.
#[pyfunction]
#[pyo3(signature = (dim, path, max_rays=DEFAULT_MAX_RAYS))]
pub fn path_is_feasible(
    dim: usize,
    path: &Bound<'_, PyAny>,
    max_rays: usize,
) -> PyResult<bool> {
    let stored = extract_path(path, dim)?;
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    Ok(rust_path_is_feasible(dim, &pcs, max_rays))
}

/// Stateful incremental homogeneous cone (`PathCone`) for tree-walking without re-solving.
#[pyclass(module = "blind_tipl._core")]
#[derive(Clone, Debug)]
pub struct PathCone {
    inner: RustPathCone,
}

#[pymethods]
impl PathCone {
    #[staticmethod]
    #[pyo3(signature = (dim, max_rays=DEFAULT_MAX_RAYS))]
    fn positive_orthant(dim: usize, max_rays: usize) -> Self {
        Self {
            inner: RustPathCone::positive_orthant_with_max_rays(dim, max_rays),
        }
    }

    #[staticmethod]
    fn empty_cone(dim: usize) -> Self {
        Self {
            inner: RustPathCone::empty_cone(dim),
        }
    }

    #[getter]
    fn dim(&self) -> usize {
        self.inner.dim()
    }

    #[getter]
    fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[getter]
    fn num_rays(&self) -> Option<usize> {
        self.inner.num_rays()
    }

    fn query_sign(&self, delta: &Bound<'_, PyAny>) -> PyResult<(bool, bool, bool)> {
        let d = extract_i128_vec(delta)?;
        if d.len() != self.inner.dim() {
            return Err(PyValueError::new_err(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                self.inner.dim()
            )));
        }
        Ok(self.inner.query_sign(&d).as_tuple())
    }

    fn intersect(&self, delta: &Bound<'_, PyAny>, branch: &Bound<'_, PyAny>) -> PyResult<Self> {
        let d = extract_i128_vec(delta)?;
        if d.len() != self.inner.dim() {
            return Err(PyValueError::new_err(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                self.inner.dim()
            )));
        }
        let b = extract_branch(branch)?;
        Ok(Self {
            inner: self.inner.intersect(&d, b),
        })
    }

    fn intersect_path(&self, path: &Bound<'_, PyAny>) -> PyResult<Self> {
        let stored = extract_path(path, self.inner.dim())?;
        let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
            .iter()
            .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
            .collect();
        Ok(Self {
            inner: self.inner.intersect_path(&pcs),
        })
    }

    fn split_ternary(&self, delta: &Bound<'_, PyAny>) -> PyResult<(Self, Self, Self)> {
        let d = extract_i128_vec(delta)?;
        if d.len() != self.inner.dim() {
            return Err(PyValueError::new_err(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                self.inner.dim()
            )));
        }
        let (lt, eq, gt) = self.inner.split_ternary(&d);
        Ok((Self { inner: lt }, Self { inner: eq }, Self { inner: gt }))
    }

    fn rays(&self, py: Python<'_>) -> PyResult<Option<Vec<Py<PyTuple>>>> {
        let Some(rays) = self.inner.rays_big() else {
            return Ok(None);
        };
        let mut out = Vec::with_capacity(rays.len());
        for ray in rays {
            let items: Vec<Py<PyAny>> = ray
                .into_iter()
                .map(|x| x.into_pyobject(py).map(|v| v.into_any().unbind()))
                .collect::<PyResult<_>>()?;
            out.push(PyTuple::new(py, items)?.unbind());
        }
        Ok(Some(out))
    }

    fn __repr__(&self) -> String {
        format!(
            "PathCone(dim={}, empty={}, num_rays={:?})",
            self.inner.dim(),
            self.inner.is_empty(),
            self.inner.num_rays()
        )
    }
}
