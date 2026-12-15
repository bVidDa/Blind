use blind_bigint::Nat;
use blind_codec::{
    decode as codec_decode, encode as codec_encode, translate as codec_translate, CodecError,
    Limits as RustLimits, Node, Row,
};
use blind_core::{EvalError, StopResult as RustStopResult};
use blind_store::StoreError;
use num_bigint::{BigInt, BigUint, Sign};
use pyo3::basic::CompareOp;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyAny, PyBool, PyBytes, PyDict, PyTuple};
use smallvec::SmallVec;
use std::sync::OnceLock;

mod atlas_disk;
mod circuit;
mod cone;
mod inspect_py;
mod its;
mod past;
mod pool;
mod prime;
mod programs;
mod py_util;
mod succinct_py;
mod synth;
mod table;
mod verify;

pyo3::create_exception!(_core, BlindError, PyValueError);
pyo3::create_exception!(_core, BudgetError, BlindError);
pyo3::create_exception!(_core, DecodeError, BlindError);

static CALL_CLS: OnceLock<Py<PyAny>> = OnceLock::new();

#[inline]
pub(crate) fn nat_to_py(py: Python<'_>, n: &Nat) -> PyResult<Py<PyAny>> {
    if let Some(v) = n.to_u64() {
        return Ok(v.into_pyobject(py)?.into_any().unbind());
    }
    if let Some(v) = n.to_u128() {
        return Ok(v.into_pyobject(py)?.into_any().unbind());
    }
    if let Some(bu) = n.as_biguint() {
        return Ok(bu.into_pyobject(py)?.into_any().unbind());
    }
    unreachable!()
}

#[inline]
pub(crate) fn py_to_nat(obj: &Bound<'_, PyAny>, reject_bool: bool, neg_msg: &str) -> PyResult<Nat> {
    if reject_bool && obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err("expected an integer, got bool"));
    }
    if let Ok(v) = obj.extract::<u64>() {
        return Ok(Nat::from_u64(v));
    }
    py_to_large_nat(obj, neg_msg)
}

// Keep the conversion for wider inputs out of the per-coordinate u64 path.
#[inline(never)]
fn py_to_large_nat(obj: &Bound<'_, PyAny>, neg_msg: &str) -> PyResult<Nat> {
    if let Ok(v) = obj.extract::<u128>() {
        return Ok(Nat::from_u128(v));
    }
    if let Ok(bu) = obj.extract::<BigUint>() {
        return Ok(Nat::from_biguint(bu));
    }
    let bi: BigInt = obj.extract()?;
    if bi.sign() == Sign::Minus {
        return Err(PyValueError::new_err(neg_msg.to_owned()));
    }
    Ok(Nat::from_biguint(bi.into_parts().1))
}

#[inline]
pub(crate) fn py_to_nonneg_u64(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u64> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be an integer")));
    }
    if let Ok(v) = obj.extract::<u64>() {
        return Ok(v);
    }
    let bi: BigInt = obj
        .extract()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be an integer")))?;
    if bi.sign() == Sign::Minus {
        return Err(PyValueError::new_err(format!("{name} must be >= 0")));
    }
    u64::try_from(&bi).map_err(|_| PyValueError::new_err(format!("{name} exceeds u64")))
}

fn extract_opt_bound(
    obj: Option<&Bound<'_, PyAny>>,
    name: &str,
    min_val: u64,
) -> PyResult<Option<u64>> {
    let Some(val) = obj.filter(|v| !v.is_none()) else {
        return Ok(None);
    };
    if val.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be an integer")));
    }
    let bi: BigInt = val
        .extract()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be an integer")))?;
    if bi < BigInt::from(min_val) {
        return Err(PyValueError::new_err(format!(
            "{name} must be >= {min_val}"
        )));
    }
    u64::try_from(&bi)
        .map(Some)
        .map_err(|_| PyValueError::new_err(format!("{name} exceeds u64")))
}

pub(crate) fn eval_err_to_py(err: EvalError) -> PyErr {
    match err {
        EvalError::Budget(e) => BudgetError::new_err(e.to_string()),
        EvalError::Codec(e) => DecodeError::new_err(e.to_string()),
        EvalError::InvalidInput(m) => BlindError::new_err(format!("invalid input: {m}")),
    }
}

pub(crate) fn codec_err_to_py(err: CodecError) -> PyErr {
    DecodeError::new_err(err.to_string())
}

pub(crate) fn store_err_to_py(err: StoreError) -> PyErr {
    BlindError::new_err(err.to_string())
}

#[inline]
pub(crate) fn hex16(bytes: &[u8; 16]) -> String {
    let mut s = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write;
        let _ = write!(s, "{b:02x}");
    }
    s
}

#[inline]
pub(crate) fn parse_hex16(s: &str) -> PyResult<[u8; 16]> {
    let s = s.trim();
    if s.len() != 32 {
        return Err(PyValueError::new_err(format!(
            "expected 32 hex chars, got {}",
            s.len()
        )));
    }
    let mut out = [0u8; 16];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| {
            PyValueError::new_err(format!("invalid hex byte at offset {}: {e}", 2 * i))
        })?;
    }
    Ok(out)
}

#[pyclass(frozen, eq, hash, module = "blind_tipl._core")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Limits {
    pub(crate) inner: RustLimits,
    #[pyo3(get)]
    pub max_depth: Option<u64>,
    #[pyo3(get)]
    pub max_deltas: Option<u64>,
    #[pyo3(get)]
    pub max_variables: Option<u64>,
    #[pyo3(get)]
    pub max_children: Option<u64>,
}

#[pymethods]
impl Limits {
    #[new]
    #[pyo3(signature = (max_depth=None, max_deltas=None, max_variables=None, max_children=None))]
    fn new(
        max_depth: Option<&Bound<'_, PyAny>>,
        max_deltas: Option<&Bound<'_, PyAny>>,
        max_variables: Option<&Bound<'_, PyAny>>,
        max_children: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let md = extract_opt_bound(max_depth, "max_depth", 0)?;
        let mdl = extract_opt_bound(max_deltas, "max_deltas", 0)?;
        let mv = extract_opt_bound(max_variables, "max_variables", 1)?;
        let mc = extract_opt_bound(max_children, "max_children", 0)?;
        let inner = RustLimits {
            max_depth: md,
            max_deltas: mdl,
            max_variables: mv,
            max_children: mc,
        };
        inner
            .validate()
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner,
            max_depth: md,
            max_deltas: mdl,
            max_variables: mv,
            max_children: mc,
        })
    }

    #[allow(clippy::wrong_self_convention)]
    fn to_json_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let opt = |v: Option<u64>| v.map_or_else(|| "null".to_owned(), |x| x.to_string());
        let s = format!(
            "{{\"max_depth\":{},\"max_deltas\":{},\"max_variables\":{},\"max_children\":{}}}",
            opt(self.inner.max_depth),
            opt(self.inner.max_deltas),
            opt(self.inner.max_variables),
            opt(self.inner.max_children),
        );
        PyBytes::new(py, s.as_bytes())
    }

    fn __repr__(&self) -> String {
        let opt = |v: Option<u64>| v.map_or_else(|| "None".to_owned(), |x| x.to_string());
        format!(
            "Limits(max_depth={}, max_deltas={}, max_variables={}, max_children={})",
            opt(self.inner.max_depth),
            opt(self.inner.max_deltas),
            opt(self.inner.max_variables),
            opt(self.inner.max_children),
        )
    }
}

pub(crate) fn extract_limits_arg(
    limits: Option<&Bound<'_, PyAny>>,
    err_msg: &str,
) -> PyResult<RustLimits> {
    match limits.filter(|l| !l.is_none()) {
        Some(l) => Ok(l
            .extract::<PyRef<'_, Limits>>()
            .map_err(|_| PyTypeError::new_err(err_msg.to_owned()))?
            .inner),
        None => Ok(RustLimits::default()),
    }
}

pub(crate) fn resolve_limits(
    limits: Option<&Bound<'_, PyAny>>,
    max_depth: Option<&Bound<'_, PyAny>>,
    max_deltas: Option<&Bound<'_, PyAny>>,
    max_variables: Option<&Bound<'_, PyAny>>,
    max_children: Option<&Bound<'_, PyAny>>,
) -> PyResult<RustLimits> {
    let any_bound = [max_depth, max_deltas, max_variables, max_children]
        .into_iter()
        .flatten()
        .any(|b| !b.is_none());
    if let Some(lim_obj) = limits.filter(|l| !l.is_none()) {
        let lim = extract_limits_arg(Some(lim_obj), "limits must be Limits or None")?;
        if any_bound {
            return Err(PyTypeError::new_err(
                "use limits or individual bounds, not both",
            ));
        }
        return Ok(lim);
    }
    Ok(Limits::new(max_depth, max_deltas, max_variables, max_children)?.inner)
}

#[pyclass(frozen, eq, hash, module = "blind_tipl._core")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StopResult {
    pub(crate) kind_code: u8,
    pub(crate) step: Option<Nat>,
}

impl StopResult {
    pub(crate) fn from_rust(r: RustStopResult) -> Self {
        match r {
            RustStopResult::Found(t) => Self {
                kind_code: 0,
                step: Some(t),
            },
            RustStopResult::UpTo(t) => Self {
                kind_code: 1,
                step: Some(t),
            },
            RustStopResult::Never => Self {
                kind_code: 2,
                step: None,
            },
        }
    }
}

#[pymethods]
impl StopResult {
    #[new]
    #[pyo3(signature = (kind, step=None))]
    fn new(kind: &str, step: Option<&Bound<'_, PyAny>>) -> PyResult<Self> {
        let kind_code = match kind {
            "found" => 0,
            "up_to" => 1,
            "never" => 2,
            _ => {
                return Err(PyValueError::new_err(format!(
                    "invalid StopResult kind: {kind:?}"
                )))
            }
        };
        let step_nat = match step.filter(|s| !s.is_none()) {
            Some(s) => Some(py_to_nat(s, false, "step must be >= 0")?),
            None => None,
        };
        Ok(Self {
            kind_code,
            step: step_nat,
        })
    }

    #[getter]
    fn kind(&self) -> &'static str {
        match self.kind_code {
            0 => "found",
            1 => "up_to",
            _ => "never",
        }
    }

    #[getter]
    fn step(&self, py: Python<'_>) -> PyResult<Option<Py<PyAny>>> {
        self.step.as_ref().map(|n| nat_to_py(py, n)).transpose()
    }

    fn __repr__(&self) -> String {
        let step_s = self
            .step
            .as_ref()
            .map_or_else(|| "None".to_owned(), Nat::to_decimal_string);
        format!("StopResult(kind={:?}, step={step_s})", self.kind())
    }
}

#[pyclass(frozen, module = "blind_tipl._core")]
pub struct EvalResult {
    pub(crate) values: Vec<Nat>,
    pub(crate) steps: Nat,
    pub(crate) first_zero: StopResult,
    pub(crate) terminated: bool,
    cached_values: OnceLock<Py<PyTuple>>,
}

impl EvalResult {
    pub(crate) fn from_rust(res: blind_core::EvalResult) -> Self {
        Self {
            values: res.values,
            steps: res.steps,
            first_zero: StopResult::from_rust(res.first_zero),
            terminated: res.terminated,
            cached_values: OnceLock::new(),
        }
    }
}

#[pymethods]
impl EvalResult {
    #[new]
    fn new(
        values: &Bound<'_, PyAny>,
        steps: &Bound<'_, PyAny>,
        first_zero: StopResult,
        terminated: bool,
    ) -> PyResult<Self> {
        let mut vec = Vec::new();
        for item in values.try_iter()? {
            vec.push(py_to_nat(&item?, false, "values must be nonnegative")?);
        }
        Ok(Self {
            values: vec,
            steps: py_to_nat(steps, false, "steps must be >= 0")?,
            first_zero,
            terminated,
            cached_values: OnceLock::new(),
        })
    }

    #[getter]
    fn values(&self, py: Python<'_>) -> PyResult<Py<PyTuple>> {
        if let Some(cached) = self.cached_values.get() {
            return Ok(cached.clone_ref(py));
        }
        let tup = synth::eval_result_tuple(py, &self.values)?;
        let _ = self.cached_values.set(tup.clone_ref(py));
        Ok(tup)
    }

    #[getter]
    fn steps(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        nat_to_py(py, &self.steps)
    }
    #[getter]
    fn first_zero(&self, py: Python<'_>) -> PyResult<Py<StopResult>> {
        Py::new(py, self.first_zero.clone())
    }
    #[getter]
    fn terminated(&self) -> bool {
        self.terminated
    }

    fn __richcmp__(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        op: CompareOp,
    ) -> PyResult<Py<PyAny>> {
        let Ok(rhs) = other.downcast::<EvalResult>() else {
            return Ok(py.NotImplemented());
        };
        let r = rhs.get();
        let eq = self.terminated == r.terminated
            && self.steps == r.steps
            && self.first_zero == r.first_zero
            && self.values == r.values;
        match op {
            CompareOp::Eq => Ok(eq.into_pyobject(py)?.to_owned().into_any().unbind()),
            CompareOp::Ne => Ok((!eq).into_pyobject(py)?.to_owned().into_any().unbind()),
            _ => Ok(py.NotImplemented()),
        }
    }

    fn __repr__(&self) -> String {
        let vals: Vec<String> = self.values.iter().map(Nat::to_decimal_string).collect();
        format!(
            "EvalResult(values=({}), steps={}, first_zero={}, terminated={})",
            vals.join(", "),
            self.steps.to_decimal_string(),
            self.first_zero.__repr__(),
            if self.terminated { "True" } else { "False" }
        )
    }
}

fn call_class(py: Python<'_>) -> PyResult<&Py<PyAny>> {
    if let Some(cls) = CALL_CLS.get() {
        return Ok(cls);
    }
    let cls = py.import("blind_tipl")?.getattr("Call")?.unbind();
    let _ = CALL_CLS.set(cls);
    Ok(CALL_CLS.get().unwrap())
}

fn row_to_py<'py>(py: Python<'py>, r: &Row) -> PyResult<Bound<'py, PyTuple>> {
    PyTuple::new(
        py,
        [
            PyTuple::new(py, r.sources.iter().copied())?,
            PyTuple::new(py, r.guards.iter().copied())?,
            PyTuple::new(py, r.targets.iter().copied())?,
        ],
    )
}

fn nodes_to_py<'py>(py: Python<'py>, nodes: &[Node]) -> PyResult<Bound<'py, PyTuple>> {
    let mut out: Vec<Py<PyAny>> = Vec::with_capacity(nodes.len());
    for node in nodes {
        match node {
            Node::Ordinary(r) => out.push(row_to_py(py, r)?.into_any().unbind()),
            Node::Call { header, body } => {
                let hdr = row_to_py(py, header)?;
                let bd = nodes_to_py(py, body)?;
                out.push(call_class(py)?.bind(py).call1((hdr, bd))?.unbind());
            }
        }
    }
    PyTuple::new(py, out)
}

fn extract_u32_vec(obj: &Bound<'_, PyAny>) -> PyResult<SmallVec<[u32; 2]>> {
    let mut out = SmallVec::new();
    for item in obj.try_iter()? {
        out.push(item?.extract::<u32>()?);
    }
    Ok(out)
}

fn py_to_row(obj: &Bound<'_, PyAny>) -> PyResult<Row> {
    let mut items: SmallVec<[Bound<'_, PyAny>; 3]> = SmallVec::new();
    for x in obj.try_iter()? {
        items.push(x?);
    }
    if items.len() != 3 {
        return Err(PyValueError::new_err(
            "row must have 3 tuples: (sources, guards, targets)",
        ));
    }
    Ok(Row::new(
        extract_u32_vec(&items[0])?,
        extract_u32_vec(&items[1])?,
        extract_u32_vec(&items[2])?,
    ))
}

fn py_to_nodes(obj: &Bound<'_, PyAny>) -> PyResult<Vec<Node>> {
    let mut out = Vec::new();
    for item in obj.try_iter()? {
        let node = item?;
        if let (Ok(hdr), Ok(bd)) = (node.getattr("header"), node.getattr("body")) {
            out.push(Node::Call {
                header: py_to_row(&hdr)?,
                body: py_to_nodes(&bd)?,
            });
        } else {
            out.push(Node::Ordinary(py_to_row(&node)?));
        }
    }
    Ok(out)
}

#[pyfunction]
#[pyo3(signature = (pid, *, limits=None, max_depth=None, max_deltas=None, max_variables=None, max_children=None, max_instructions=None))]
#[allow(clippy::too_many_arguments)]
fn decode(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
    max_depth: Option<&Bound<'_, PyAny>>,
    max_deltas: Option<&Bound<'_, PyAny>>,
    max_variables: Option<&Bound<'_, PyAny>>,
    max_children: Option<&Bound<'_, PyAny>>,
    max_instructions: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyTuple>> {
    let pid_nat = py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let lim = resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)?;
    let max_inst = match max_instructions.filter(|m| !m.is_none()) {
        Some(mi) => {
            if mi.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err("max_instructions must be an integer"));
            }
            let v: i64 = mi.extract()?;
            if v < 0 {
                return Err(PyValueError::new_err("max_instructions must be >= 0"));
            }
            Some(v as usize)
        }
        None => None,
    };
    let nodes = py
        .allow_threads(|| codec_decode(&pid_nat, &lim, max_inst))
        .map_err(codec_err_to_py)?;
    Ok(nodes_to_py(py, &nodes)?.unbind())
}

#[pyfunction]
#[pyo3(signature = (program, *, limits=None, max_depth=None, max_deltas=None, max_variables=None, max_children=None, index_to_name=false))]
#[allow(clippy::too_many_arguments)]
fn encode(
    py: Python<'_>,
    program: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyAny>>,
    max_depth: Option<&Bound<'_, PyAny>>,
    max_deltas: Option<&Bound<'_, PyAny>>,
    max_variables: Option<&Bound<'_, PyAny>>,
    max_children: Option<&Bound<'_, PyAny>>,
    index_to_name: bool,
) -> PyResult<Py<PyTuple>> {
    let lim = resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)?;
    let nodes = py_to_nodes(program)?;
    let (pid, order) = py
        .allow_threads(|| codec_encode(&nodes, &lim))
        .map_err(codec_err_to_py)?;
    let py_pid = nat_to_py(py, &pid)?;
    let second: Py<PyAny> = if index_to_name {
        PyTuple::new(py, order.iter().copied())?.into_any().unbind()
    } else {
        let d = PyDict::new(py);
        for (idx, label) in order.iter().enumerate() {
            d.set_item(*label, idx)?;
        }
        d.into_any().unbind()
    };
    Ok(PyTuple::new(py, [py_pid, second])?.unbind())
}

#[pyfunction]
#[pyo3(signature = (pid, source=None, target=None))]
fn translate(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    source: Option<&Bound<'_, PyAny>>,
    target: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let pid_nat = py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let src = extract_limits_arg(source, "source must be Limits or None")?;
    let dst = extract_limits_arg(target, "target must be Limits or None")?;
    let out = py
        .allow_threads(|| codec_translate(&pid_nat, &src, &dst))
        .map_err(codec_err_to_py)?;
    nat_to_py(py, &out)
}

#[pymodule]
fn _core(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("BlindError", m.py().get_type::<BlindError>())?;
    m.add("BudgetError", m.py().get_type::<BudgetError>())?;
    m.add("DecodeError", m.py().get_type::<DecodeError>())?;
    m.add_class::<Limits>()?;
    m.add_class::<StopResult>()?;
    m.add_class::<EvalResult>()?;
    m.add_class::<pool::Pool>()?;
    m.getattr("Pool")?.setattr("_eval_u64_fn", m.py().None())?;
    m.add_class::<pool::AnalyzedProgram>()?;
    m.add_class::<succinct_py::SuccinctStore>()?;
    m.add_class::<cone::PathCone>()?;
    m.add_function(wrap_pyfunction!(cone::resolve_delta_sign, m)?)?;
    m.add_function(wrap_pyfunction!(cone::resolve_delta_sign_batch, m)?)?;
    m.add_function(wrap_pyfunction!(cone::query_sign_possibilities, m)?)?;
    m.add_function(wrap_pyfunction!(cone::path_is_feasible, m)?)?;
    m.add_function(wrap_pyfunction!(cone::prune_cone_dead_ops, m)?)?;
    m.add_function(wrap_pyfunction!(decode, m)?)?;
    m.add_function(wrap_pyfunction!(encode, m)?)?;
    m.add_function(wrap_pyfunction!(translate, m)?)?;
    m.add_function(wrap_pyfunction!(synth::census, m)?)?;
    m.add_function(wrap_pyfunction!(pool::batch_apply, m)?)?;
    m.add_function(wrap_pyfunction!(synth::synthesize_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(synth::synthesize_signed_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(synth::synthesize_leaf_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(synth::leaf_matrix_info, m)?)?;
    m.add_function(wrap_pyfunction!(synth::leaf_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::prove_never, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::synthesize_sequence, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::synthesize_sequences, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::cone_densities, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::simd_census_l0, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_py::lower_petri_net, m)?)?;
    m.add_function(wrap_pyfunction!(its::verify_its, m)?)?;
    m.add_function(wrap_pyfunction!(verify::verify_qdq_int8, m)?)?;
    m.add_function(wrap_pyfunction!(verify::decide_skolem_lrs, m)?)?;
    m.add_function(wrap_pyfunction!(verify::ehrhart_hrep, m)?)?;
    m.add_function(wrap_pyfunction!(verify::verify_multiloc_its, m)?)?;
    m.add_function(wrap_pyfunction!(verify::decide_bb_tm, m)?)?;
    m.add_function(wrap_pyfunction!(circuit::synthesize_mcm_shl, m)?)?;
    m.add_function(wrap_pyfunction!(circuit::synthesize_cmm_shl, m)?)?;
    m.add_function(wrap_pyfunction!(circuit::synthesize_gf2_xor, m)?)?;
    m.add_function(wrap_pyfunction!(circuit::certify_gf2_circuit, m)?)?;
    m.add_function(wrap_pyfunction!(circuit::synthesize_gf2_v3, m)?)?;
    m.add_function(wrap_pyfunction!(programs::build_universal_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::build_universal_bct_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::eval_universal_bct_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::build_universal_cts_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::eval_universal_cts_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::build_universal_rc2cm, m)?)?;
    m.add_function(wrap_pyfunction!(programs::eval_universal_rc2cm, m)?)?;
    m.add_function(wrap_pyfunction!(programs::export_universal_rc2cm_lean4, m)?)?;
    m.add_function(wrap_pyfunction!(programs::champion_catalog, m)?)?;
    m.add_function(wrap_pyfunction!(
        programs::export_two_op_decidable_lean4,
        m
    )?)?;
    m.add_function(wrap_pyfunction!(programs::compile_tipl_source, m)?)?;
    m.add_function(wrap_pyfunction!(programs::fuse_relays, m)?)?;
    m.add_function(wrap_pyfunction!(programs::census_depth1_frontier, m)?)?;
    m.add_function(wrap_pyfunction!(programs::flatten_l1_to_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::hoist_hierarchy_info, m)?)?;
    m.add_function(wrap_pyfunction!(programs::reduce_l1_to_l0, m)?)?;
    m.add_function(wrap_pyfunction!(programs::query_programs, m)?)?;
    m.add_function(wrap_pyfunction!(prime::prime_decompose, m)?)?;
    m.add_function(wrap_pyfunction!(prime::prime_decompose_level3, m)?)?;
    m.add_function(wrap_pyfunction!(prime::hunt_prime_frontier, m)?)?;
    m.add_function(wrap_pyfunction!(prime::build_prime_atlas, m)?)?;
    m.add_function(wrap_pyfunction!(prime::inverse_search_primes, m)?)?;
    m.add_function(wrap_pyfunction!(prime::inverse_search_primes_batch, m)?)?;
    m.add_function(wrap_pyfunction!(prime::inverse_search_hier, m)?)?;
    m.add_function(wrap_pyfunction!(table::render_table_window, m)?)?;
    m.add_function(wrap_pyfunction!(table::inspect_table_cell, m)?)?;
    m.add_function(wrap_pyfunction!(table::render_macro_pyramid, m)?)?;
    m.add_function(wrap_pyfunction!(table::trace_genealogy, m)?)?;
    m.add_function(wrap_pyfunction!(past::past_predecessors, m)?)?;
    m.add_function(wrap_pyfunction!(past::past_ancestor_tree, m)?)?;
    m.add_function(wrap_pyfunction!(past::past_forest_profile, m)?)?;
    m.add_function(wrap_pyfunction!(past::past_age, m)?)?;
    m.add_function(wrap_pyfunction!(past::backward_basin_prove, m)?)?;
    m.add_function(wrap_pyfunction!(past::cone_router_prove, m)?)?;
    m.add_function(wrap_pyfunction!(past::hier_backward_basin_prove, m)?)?;
    m.add_function(wrap_pyfunction!(past::export_lean4_call_infinite_ray, m)?)?;
    m.add_function(wrap_pyfunction!(past::build_phase_atlas, m)?)?;
    m.add_function(wrap_pyfunction!(past::phase_atlas_classify, m)?)?;
    m.add_function(wrap_pyfunction!(synth::hunt_frontier_batch, m)?)?;
    m.add_function(wrap_pyfunction!(succinct_py::build_succinct_store, m)?)?;
    m.add_function(wrap_pyfunction!(succinct_py::behavioral_hash, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::save_prime_atlas_disk, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::load_prime_atlas_disk, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::save_phase_atlas_disk, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::load_phase_atlas_disk, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::save_quotient_disk, m)?)?;
    m.add_function(wrap_pyfunction!(atlas_disk::lookup_quotient_disk, m)?)?;
    Ok(())
}
