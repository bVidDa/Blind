//! Prime PID Sieve, PrimeAtlas, and compositional inverse synthesis PyO3 bindings:
//! `prime_decompose`, `prime_decompose_level3`, `hunt_prime_frontier`, `build_prime_atlas`,
//! `inverse_search_primes`, `inverse_search_primes_batch`, `inverse_search_hier`.

use blind_codec::{decode as codec_decode, Limits};
use blind_core::l0::prime_decompose_level3 as core_prime_decompose_level3;
use blind_core::l0::prime_frontier::hunt_prime_frontier as core_hunt_prime_frontier;
use blind_ir::{asymptotic_conjugacy_l0, lower_tree, prime_factorize_l0};
use blind_store::{
    inverse_search_hier as store_inverse_search_hier,
    inverse_search_primes as store_inverse_search_primes,
    inverse_search_primes_batch as store_inverse_search_primes_batch,
    inverse_search_primes_partial as store_inverse_search_primes_partial,
    inverse_search_primes_partial_batch as store_inverse_search_primes_partial_batch,
    InversePrimeResult, PartialIoPair, PrimeAtlas,
};
use pyo3::exceptions::{PyRuntimeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyAny;
use serde_json::{json, Value};

use crate::py_util::{
    encode_l0_ops_pid, extract_program, ops_to_json, parse_limits_str, py_to_u128, value_to_py,
};

type PrimePairs = Vec<(Vec<u64>, Vec<u64>)>;
type PartialPrimePairs = Vec<(Vec<u64>, Vec<Option<u64>>)>;

pub(crate) fn prime_atlas_to_json(atlas: &PrimeAtlas, p0_u: u128, count: u64) -> Value {
    let st = atlas.stats();
    let entries: Vec<Value> = atlas
        .entries()
        .iter()
        .map(|e| {
            json!({
                "pid": e.pid_decimal(),
                "width": e.width,
                "ops_count": e.ops_count,
                "strict_hash": format!("{:016x}", e.strict_hash),
                "behavioral_hash": format!("{:016x}", e.behavioral_hash),
                "is_zero_test_capable": e.is_zero_test_capable,
                "is_conservative": e.is_conservative,
                "goe_permille": e.goe_permille,
                "finite_basin_depth": e.finite_basin_depth,
                "engine_class": e.engine_class,
            })
        })
        .collect();
    json!({
        "p0": p0_u.to_string(),
        "count": count,
        "limits": atlas.limits_kind(),
        "scanned_pids": st.scanned_pids,
        "entry_count": st.entry_count,
        "zero_test_capable_count": st.zero_test_capable_count,
        "monotone_count": st.monotone_count,
        "conservative_count": st.conservative_count,
        "dissipative_count": st.dissipative_count,
        "mean_goe_permille": st.mean_goe_permille,
        "saturated_basin_count": st.saturated_basin_count,
        "distinct_strict_hashes": st.distinct_strict_hashes,
        "distinct_behavioral_hashes": st.distinct_behavioral_hashes,
        "max_width": st.max_width,
        "max_ops_count": st.max_ops_count,
        "engine_class_counts": st.engine_class_counts,
        "entries": entries,
    })
}

fn extract_prime_pairs(pairs: &Bound<'_, PyAny>) -> PyResult<(PartialPrimePairs, bool)> {
    let mut parsed_pairs: PartialPrimePairs = Vec::new();
    let mut has_wildcard = false;
    for pair_obj in pairs.try_iter()? {
        let pair = pair_obj?;
        let mut items = Vec::with_capacity(2);
        for item in pair.try_iter()? {
            items.push(item?);
        }
        if items.len() != 2 {
            return Err(PyValueError::new_err(
                "each pair must have 2 vectors (in, out)",
            ));
        }
        let mut inp = Vec::new();
        for x in items[0].try_iter()? {
            inp.push(crate::py_to_nonneg_u64(&x?, "pairs input")?);
        }
        let mut out = Vec::new();
        for x in items[1].try_iter()? {
            let elem = x?;
            if elem.is_none() {
                has_wildcard = true;
                out.push(None);
            } else {
                out.push(Some(crate::py_to_nonneg_u64(&elem, "pairs output")?));
            }
        }
        parsed_pairs.push((inp, out));
    }
    Ok((parsed_pairs, has_wildcard))
}

fn partial_to_exact_pairs(pairs: PartialPrimePairs) -> PrimePairs {
    pairs
        .into_iter()
        .map(|(inp, out)| (inp, out.into_iter().map(Option::unwrap).collect()))
        .collect()
}

fn inverse_result_to_json(res: InversePrimeResult, atlas: &PrimeAtlas) -> Value {
    json!({
        "found": res.found,
        "pid": res.pid,
        "kind": res.kind,
        "factor_pids": res.factor_pids,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
        "atlas_entries": atlas.len(),
        "limits": atlas.limits_kind(),
    })
}

/// 3-level Prime PID Sieve decomposition (Level 1 StrictEq, Level 2 PrimeFactorization,
/// optional Level 3 AsymptoticConjugacy) for a flat L0 PID.
#[pyfunction]
#[pyo3(signature = (pid, include_asymptotic=false))]
pub(crate) fn prime_decompose(
    py: Python<'_>,
    pid: &Bound<'_, PyAny>,
    include_asymptotic: bool,
) -> PyResult<Py<PyAny>> {
    let pid_nat = crate::py_to_nat(pid, true, "pid must be >= 1")?;
    if pid_nat.is_zero() {
        return Err(PyValueError::new_err("pid must be >= 1"));
    }
    let val = py
        .allow_threads(|| -> Result<Value, String> {
            let nodes = codec_decode(&pid_nat, &Limits::l0(), None).map_err(|e| e.to_string())?;
            let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
            let raw_ops = ir
                .flat_ops()
                .ok_or_else(|| "prime_decompose requires a flat L0 PID".to_string())?;
            let fact = prime_factorize_l0(raw_ops, ir.width);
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
                        "strict_hash": crate::hex16(&f.normal_form.strict_hash),
                        "canonical_pid": encode_l0_ops_pid(&f.normal_form.ops),
                        "ops": ops_to_json(&f.normal_form.ops),
                    })
                })
                .collect();
            let guards_json: Vec<Value> = fact
                .const_guards
                .iter()
                .map(|g| {
                    json!({
                        "var": g.guard_var,
                        "branch_if_zero": {
                            "op_count": g.branch_if_zero.ops.len(),
                            "strict_hash": crate::hex16(&g.branch_if_zero.strict_hash),
                            "canonical_pid": encode_l0_ops_pid(&g.branch_if_zero.ops),
                        },
                        "branch_if_pos": {
                            "op_count": g.branch_if_pos.ops.len(),
                            "strict_hash": crate::hex16(&g.branch_if_pos.strict_hash),
                            "canonical_pid": encode_l0_ops_pid(&g.branch_if_pos.ops),
                        },
                    })
                })
                .collect();
            let asymp_json = if include_asymptotic {
                let a = asymptotic_conjugacy_l0(raw_ops, ir.width);
                json!({
                    "asymptotic_min_rotation_hash": a.asymptotic_min_rotation_hash.as_ref().map(crate::hex16),
                    "best_rotation": a.best_rotation,
                    "rotations_checked": a.rotations_checked,
                    "warning": "Asymptotic conjugacy only — NEVER valid for direct STOP or single-pass apply equivalence.",
                })
            } else {
                Value::Null
            };
            Ok(json!({
                "pid": pid_nat.to_decimal_string(),
                "width": ir.width,
                "raw_op_count": raw_ops.len(),
                "raw_ops": ops_to_json(raw_ops),
                "strict": {
                    "strict_hash": crate::hex16(&fact.strict.strict_hash),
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
                    "const_guards": guards_json,
                },
                "asymptotic": asymp_json,
            }))
        })
        .map_err(PyValueError::new_err)?;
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
                    "strict_hash": crate::hex16(&f.normal_form.strict_hash),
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
                "strict_hash": crate::hex16(&fact.strict.strict_hash),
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

/// Fast exact L0 Prime PID Frontier scanner over `[start, start + count)`.
#[pyfunction]
#[pyo3(signature = (start, count, prove_primes=false))]
pub(crate) fn hunt_prime_frontier(
    py: Python<'_>,
    start: &Bound<'_, PyAny>,
    count: &Bound<'_, PyAny>,
    prove_primes: bool,
) -> PyResult<Py<PyAny>> {
    let start_u = crate::py_to_nonneg_u64(start, "start")?;
    if start_u == 0 {
        return Err(PyValueError::new_err("start must be >= 1"));
    }
    let count_u = crate::py_to_nonneg_u64(count, "count")?;
    let report = py.allow_threads(|| core_hunt_prime_frontier(start_u, count_u, prove_primes));
    let val = serde_json::to_value(&report)
        .map_err(|e| PyRuntimeError::new_err(format!("serialize error: {e}")))?;
    value_to_py(py, &val)
}

/// Build an irreducible `PrimeAtlas` over `[p0, p0 + count)`.
#[pyfunction]
#[pyo3(signature = (p0=None, count=10000, limits="l0"))]
pub(crate) fn build_prime_atlas(
    py: Python<'_>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (_, limits_s) = parse_limits_str(limits)?;
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range(p0_u, count, limits_s);
        prime_atlas_to_json(&atlas, p0_u, count)
    });
    value_to_py(py, &val)
}

/// Compositional inverse program synthesis over `PrimeAtlas` (supports `None` output wildcards).
#[pyfunction]
#[pyo3(signature = (pairs, p0=None, count=10000, limits="l0", max_compose_depth=2))]
pub(crate) fn inverse_search_primes(
    py: Python<'_>,
    pairs: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
    max_compose_depth: usize,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (_, limits_s) = parse_limits_str(limits)?;
    let (parsed_pairs, has_wildcard) = extract_prime_pairs(pairs)?;
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, limits_s);
        let res = if has_wildcard {
            store_inverse_search_primes_partial(&atlas, &parsed_pairs, max_compose_depth)
        } else {
            let exact = partial_to_exact_pairs(parsed_pairs);
            store_inverse_search_primes(&atlas, &exact, max_compose_depth)
        };
        inverse_result_to_json(res, &atlas)
    });
    value_to_py(py, &val)
}

/// Ordered batch compositional inverse synthesis sharing one `PrimeAtlas` and lazy decoded ops.
#[pyfunction]
#[pyo3(signature = (queries, p0=None, count=10000, limits="l0", max_compose_depth=2))]
pub(crate) fn inverse_search_primes_batch(
    py: Python<'_>,
    queries: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    limits: &str,
    max_compose_depth: usize,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (_, limits_s) = parse_limits_str(limits)?;
    let mut parsed_queries = Vec::new();
    let mut any_wildcard = false;
    for q_obj in queries.try_iter()? {
        let (q, wc) = extract_prime_pairs(&q_obj?)?;
        any_wildcard |= wc;
        parsed_queries.push(q);
    }
    if parsed_queries.is_empty() {
        return value_to_py(py, &Value::Array(Vec::new()));
    }
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, limits_s);
        let results = if any_wildcard {
            store_inverse_search_primes_partial_batch(&atlas, &parsed_queries, max_compose_depth)
        } else {
            let exact: Vec<PrimePairs> = parsed_queries
                .into_iter()
                .map(partial_to_exact_pairs)
                .collect();
            store_inverse_search_primes_batch(&atlas, &exact, max_compose_depth)
        };
        Value::Array(
            results
                .into_iter()
                .map(|r| inverse_result_to_json(r, &atlas))
                .collect(),
        )
    });
    value_to_py(py, &val)
}

/// Hierarchical `CALL`-Lift Inverse Program Synthesis over `PrimeAtlas` (supports `None` wildcards).
#[pyfunction]
#[pyo3(signature = (pairs, *, p0=None, count=10000, max_timer=64, allow_guarded=true))]
pub(crate) fn inverse_search_hier(
    py: Python<'_>,
    pairs: &Bound<'_, PyAny>,
    p0: Option<&Bound<'_, PyAny>>,
    count: u64,
    max_timer: u64,
    allow_guarded: bool,
) -> PyResult<Py<PyAny>> {
    let p0_u = match p0.filter(|v| !v.is_none()) {
        Some(v) => py_to_u128(v, "p0")?,
        None => 1u128,
    };
    PrimeAtlas::validate_range(p0_u, count).map_err(PyValueError::new_err)?;
    let (raw_pairs, _) = extract_prime_pairs(pairs)?;
    let parsed_pairs: Vec<PartialIoPair> = raw_pairs
        .into_iter()
        .map(|(input, output)| PartialIoPair { input, output })
        .collect();
    let val = py.allow_threads(|| {
        let atlas = PrimeAtlas::build_range_for_inverse(p0_u, count, "l0");
        let res = store_inverse_search_hier(&atlas, &parsed_pairs, max_timer, allow_guarded);
        json!({
            "found": res.found,
            "pid": res.pid,
            "kind": res.kind,
            "timer": res.timer,
            "counter": res.counter,
            "guard": res.guard,
            "body_pid": res.body_pid,
            "order": res.order,
            "verified_pairs": res.verified_pairs,
            "candidates_checked": res.candidates_checked,
        })
    });
    value_to_py(py, &val)
}
