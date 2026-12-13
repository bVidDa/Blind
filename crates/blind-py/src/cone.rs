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
        return Branch::from_u8(code).ok_or_else(|| {
            PyValueError::new_err(format!(
                "branch must be 1 (LT), 2 (EQ), or 3 (GT), got {code}"
            ))
        });
    }
    if let Ok(s) = obj.extract::<&str>() {
        return match s {
            "lt" | "LT" | "<" => Ok(Branch::Lt),
            "eq" | "EQ" | "=" | "==" => Ok(Branch::Eq),
            "gt" | "GT" | ">" => Ok(Branch::Gt),
            _ => Err(PyValueError::new_err(format!("unsupported branch: {s}"))),
        };
    }
    Err(PyValueError::new_err(
        "branch must be 1/2/3 or 'lt'/'eq'/'gt'",
    ))
}

fn extract_path(path_obj: &Bound<'_, PyAny>, expected_dim: usize) -> PyResult<OwnedPath> {
    let seq = path_obj.downcast::<PySequence>()?;
    let len = seq.len()?;
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let pair = seq.get_item(i)?;
        let pseq = pair.downcast::<PySequence>()?;
        if pseq.len()? != 2 {
            return Err(PyValueError::new_err(
                "each path item must be a (delta, branch) pair",
            ));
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
pub fn path_is_feasible(dim: usize, path: &Bound<'_, PyAny>, max_rays: usize) -> PyResult<bool> {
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

    /// Exact linear image `M * C` of this cone's extreme rays under integer matrix `M` (`out_dim × dim`),
    /// returning reduced canonical primitive rays (or `None` if this cone is not ray-backed).
    fn linear_image(
        &self,
        py: Python<'_>,
        matrix: &Bound<'_, PyAny>,
    ) -> PyResult<Option<Vec<Py<PyTuple>>>> {
        let seq = matrix.downcast::<PySequence>()?;
        let nrows = seq.len()?;
        let mut rows: Vec<DeltaVec> = Vec::with_capacity(nrows);
        for i in 0..nrows {
            let row = extract_i128_vec(&seq.get_item(i)?)?;
            if row.len() != self.inner.dim() {
                return Err(PyValueError::new_err(format!(
                    "matrix row {i} has length {}, expected cone dim {}",
                    row.len(),
                    self.inner.dim()
                )));
            }
            rows.push(row);
        }
        let row_slices: SmallVec<[&[i128]; 16]> = rows.iter().map(|r| r.as_slice()).collect();
        let Some(rays) = self.inner.linear_image_rays(&row_slices) else {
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

    /// Free strictly-interior primitive integer witness `x* = (1/g) * sum r_i ∈ Z^dim_{> 0}`
    /// (or `None` if the cone is empty).
    fn interior_witness(&self, py: Python<'_>) -> PyResult<Option<Py<PyTuple>>> {
        let Some(wit) = self.inner.interior_point_big() else {
            return Ok(None);
        };
        let items: Vec<Py<PyAny>> = wit
            .into_iter()
            .map(|x| x.into_pyobject(py).map(|v| v.into_any().unbind()))
            .collect::<PyResult<_>>()?;
        Ok(Some(PyTuple::new(py, items)?.unbind()))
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

/// Exact `N^W`-equivalent homogeneous-cone dead-op & dead-branch pruning pass on a flat L0 program
/// (accepts either a PID integer/string or a sequence of `(sources, guards, targets)` op tuples).
#[pyfunction]
#[pyo3(signature = (program, width=None))]
pub fn prune_cone_dead_ops(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    width: Option<usize>,
) -> PyResult<Py<PyAny>> {
    use pyo3::types::PyDict;

    let (ops, eff_width): (Vec<blind_ir::CompactOp>, usize) =
        if let Ok(seq) = program.downcast::<PySequence>() {
            if program.downcast::<pyo3::types::PyString>().is_ok() {
                let s = program.extract::<String>()?;
                let pid = blind_bigint::Nat::from_decimal_str(&s)
                    .map_err(|e| PyValueError::new_err(format!("invalid PID: {e}")))?;
                let nodes = blind_codec::decode(&pid, &blind_codec::Limits::l0(), None)
                    .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
                let ir = blind_ir::lower_tree(&nodes)
                    .map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
                let flat = ir
                    .flat_ops()
                    .ok_or_else(|| PyValueError::new_err("program is not flat L0"))?;
                (flat.to_vec(), width.unwrap_or(ir.width))
            } else {
                let mut out = Vec::with_capacity(seq.len()?);
                let mut max_v = 0usize;
                for i in 0..seq.len()? {
                    let row = seq.get_item(i)?;
                    let rseq = row.downcast::<PySequence>()?;
                    if rseq.len()? != 3 {
                        return Err(PyValueError::new_err(
                            "each op must be a (sources, guards, targets) triple",
                        ));
                    }
                    let extract_u32s = |obj: &Bound<'_, PyAny>| -> PyResult<Vec<u32>> {
                        let s = obj.downcast::<PySequence>()?;
                        let mut v = Vec::with_capacity(s.len()?);
                        for j in 0..s.len()? {
                            v.push(s.get_item(j)?.extract::<u32>()?);
                        }
                        Ok(v)
                    };
                    let s = extract_u32s(&rseq.get_item(0)?)?;
                    let g = extract_u32s(&rseq.get_item(1)?)?;
                    let t = extract_u32s(&rseq.get_item(2)?)?;
                    for &v in s.iter().chain(&g).chain(&t) {
                        max_v = max_v.max(v as usize + 1);
                    }
                    out.push(blind_ir::CompactOp::from_slices(&s, &g, &t));
                }
                (out, width.unwrap_or(max_v))
            }
        } else {
            let pid_str: String = program.str()?.extract()?;
            let pid = blind_bigint::Nat::from_decimal_str(&pid_str)
                .map_err(|e| PyValueError::new_err(format!("invalid PID: {e}")))?;
            let nodes = blind_codec::decode(&pid, &blind_codec::Limits::l0(), None)
                .map_err(|e| PyValueError::new_err(format!("decode failed: {e}")))?;
            let ir = blind_ir::lower_tree(&nodes)
                .map_err(|e| PyValueError::new_err(format!("lower failed: {e}")))?;
            let flat = ir
                .flat_ops()
                .ok_or_else(|| PyValueError::new_err("program is not flat L0"))?;
            (flat.to_vec(), width.unwrap_or(ir.width))
        };

    let rep = blind_ir::prune_cone_dead_ops(&ops, eff_width);
    let post_p1 = blind_ir::prune_cone_dead_ops_post_pass1(&ops, eff_width);
    let d = PyDict::new(py);
    let ops_py: Vec<(Vec<u32>, Vec<u32>, Vec<u32>)> = rep
        .ops
        .iter()
        .map(|o| {
            (
                o.src_slice().to_vec(),
                o.guard_slice().to_vec(),
                o.target_slice().to_vec(),
            )
        })
        .collect();
    let forced_py: Vec<(usize, (bool, bool, bool))> = rep
        .forced_deltas
        .iter()
        .map(|&(pc, r)| (pc, (r.can_lt, r.can_eq, r.can_gt)))
        .collect();
    d.set_item("ops", ops_py)?;
    d.set_item("dead_op_indices", rep.dead_op_indices)?;
    d.set_item("forced_deltas", forced_py)?;
    d.set_item("leaves_explored", rep.leaves_explored)?;
    d.set_item("complete", rep.complete)?;
    d.set_item(
        "post_pass1_ops",
        post_p1.map(|xs| {
            xs.iter()
                .map(|o| {
                    (
                        o.src_slice().to_vec(),
                        o.guard_slice().to_vec(),
                        o.target_slice().to_vec(),
                    )
                })
                .collect::<Vec<_>>()
        }),
    )?;
    Ok(d.into_any().unbind())
}
