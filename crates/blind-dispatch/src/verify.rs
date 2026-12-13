//! Verification JSON dispatch: NondetIts, MultiLocIts, INT8 QDQ, Skolem LRS, and Busy Beaver TMs.

use blind_bb::decide_bb_tm;
use blind_core::d0::qdq_int8::{
    export_qdq_smt2, verify_qdq_int8, QdqLayer, QdqLinearClause, QdqNetwork, QdqUnsafeProperty,
    QdqVerdict, INT8_CLAMP_MAX, INT8_CLAMP_MIN,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::its::{
    verify_its_report as core_verify_its_report, verify_multiloc_its as core_verify_multiloc_its,
    ItsCert, ItsSpec, MultiLocCert, MultiLocSpec, MultiLocVerdict,
};
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind, SkolemVerdict,
};
use serde_json::{json, Map, Value};

use crate::parse::{parse_i64_array_field, parse_i64_slice};

/// Engine label for a single-location [`ItsCert`].
#[must_use]
pub const fn its_cert_engine(cert: &ItsCert) -> &'static str {
    match cert {
        ItsCert::Octagon { .. } => "octagon",
        ItsCert::FarkasPolyhedron { .. } => "farkas_polyhedron",
        ItsCert::ModularInvariant { .. } => "modular_invariant",
        ItsCert::RankingTermination { .. } => "ranking_termination",
        ItsCert::FiniteStepTermination { .. } => "finite_step_termination",
    }
}

/// Engine label for a [`MultiLocCert`].
#[must_use]
pub const fn multiloc_cert_engine(cert: &MultiLocCert) -> &'static str {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { .. } => "per_loc_farkas_polyhedron",
        MultiLocCert::PerLocOctagon { .. } => "per_loc_octagon",
        MultiLocCert::PerLocModular { .. } => "per_loc_modular",
        MultiLocCert::PerLocRanking { .. } => "per_loc_ranking",
        MultiLocCert::FinitePathTermination { .. } => "finite_path_termination",
    }
}

/// Verify a JSON-encoded single-location [`ItsSpec`].
pub fn verify_its_report(req: &Value) -> Result<Value, String> {
    let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let spec_val = match req.get("spec") {
        Some(Value::String(s)) => {
            serde_json::from_str::<Value>(s).map_err(|e| format!("invalid ITS spec JSON: {e}"))?
        }
        Some(v @ Value::Object(_)) => v.clone(),
        None => req.clone(),
        _ => return Err("invalid field 'spec'".to_string()),
    };
    let spec: ItsSpec =
        serde_json::from_value(spec_val).map_err(|e| format!("invalid ITS spec JSON: {e}"))?;
    let report = core_verify_its_report(&spec, emit_smt2, emit_lean4)?;
    serde_json::to_value(&report).map_err(|e| format!("serialize error: {e}"))
}

fn normalize_multiloc_mode(mode: Value) -> Value {
    match mode {
        Value::String(s) if s.eq_ignore_ascii_case("termination") => {
            json!({ "kind": "termination" })
        }
        Value::Object(mut obj) => {
            if obj.contains_key("kind") {
                return Value::Object(obj);
            }
            if let Some(Value::Object(mut inner)) =
                obj.remove("Safety").or_else(|| obj.remove("safety"))
            {
                inner.insert("kind".to_string(), Value::String("safety".to_string()));
                return Value::Object(inner);
            }
            Value::Object(obj)
        }
        other => other,
    }
}

/// Parse and validate a [`MultiLocSpec`] from either `{its, mode}` or flat `{num_locs, ...}` JSON.
pub fn parse_multiloc_spec_value(mut val: Value) -> Result<MultiLocSpec, String> {
    if let Value::Object(ref mut root) = val {
        if !root.contains_key("its") && root.contains_key("num_locs") {
            let mut its_obj = Map::new();
            for k in [
                "num_locs",
                "num_vars",
                "init_loc",
                "init_constraints",
                "rules",
            ] {
                if let Some(v) = root.remove(k) {
                    its_obj.insert(k.to_string(), v);
                }
            }
            let mode = root
                .remove("mode")
                .or_else(|| root.remove("query"))
                .unwrap_or_else(|| json!({ "kind": "termination" }));
            let mut wrapped = Map::new();
            wrapped.insert("its".to_string(), Value::Object(its_obj));
            wrapped.insert("mode".to_string(), normalize_multiloc_mode(mode));
            val = Value::Object(wrapped);
        } else if let Some(mode) = root.remove("mode") {
            root.insert("mode".to_string(), normalize_multiloc_mode(mode));
        }
    }
    let spec: MultiLocSpec =
        serde_json::from_value(val).map_err(|e| format!("invalid MultiLocSpec JSON: {e}"))?;
    spec.validate()?;
    Ok(spec)
}

/// Verify a [`MultiLocSpec`] JSON value with optional SMT-LIB2 and Lean 4.36.0 proofs.
pub fn verify_multiloc_its_value(
    spec_val: Value,
    emit_smt2: bool,
    emit_lean4: bool,
) -> Result<Value, String> {
    let spec = parse_multiloc_spec_value(spec_val)?;
    let report = core_verify_multiloc_its(&spec, emit_smt2, emit_lean4);
    let verdict_val =
        serde_json::to_value(&report.verdict).map_err(|e| format!("serialize error: {e}"))?;
    let (status, axiom, certificate, counterexample) = match &report.verdict {
        MultiLocVerdict::Safe(cert) => (
            "safe",
            Some(multiloc_cert_engine(cert)),
            Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
            None,
        ),
        MultiLocVerdict::Terminating(cert) => (
            "terminating",
            Some(multiloc_cert_engine(cert)),
            Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
            None,
        ),
        MultiLocVerdict::Counterexample { trace, rule_names } => (
            "counterexample",
            None,
            None,
            Some(json!({ "trace": trace, "rule_names": rule_names })),
        ),
        MultiLocVerdict::Unknown => ("unknown", None, None, None),
    };
    Ok(json!({
        "status": status,
        "axiom": axiom,
        "verdict": verdict_val,
        "certificate": certificate,
        "counterexample": counterexample,
        "smt2": report.smt2,
        "lean4": report.lean4,
    }))
}

/// Verify a multi-location ITS from a request object `{spec, smt2?, lean4?}`.
pub fn verify_multiloc_its_report(req: &Value) -> Result<Value, String> {
    let spec_val = match req.get("spec") {
        Some(Value::String(s)) => {
            serde_json::from_str::<Value>(s).map_err(|e| format!("invalid spec JSON: {e}"))?
        }
        Some(v @ Value::Object(_)) => v.clone(),
        None if req.get("its").is_some() || req.get("num_locs").is_some() => req.clone(),
        _ => return Err("missing required object/string field 'spec'".to_string()),
    };
    let smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    verify_multiloc_its_value(spec_val, smt2, lean4)
}

fn parse_qdq_layer_val(v: &Value, idx: usize) -> Result<QdqLayer, String> {
    let w_arr = v
        .get("weights")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("layers[{idx}].weights must be a 2D integer array"))?;
    let mut weights = Vec::with_capacity(w_arr.len());
    for (r, row) in w_arr.iter().enumerate() {
        weights.push(parse_i64_slice(
            row,
            &format!("layers[{idx}].weights[{r}]"),
        )?);
    }
    let bias = parse_i64_slice(
        v.get("bias")
            .ok_or_else(|| format!("layers[{idx}] missing 'bias'"))?,
        &format!("layers[{idx}].bias"),
    )?;
    let shift = v.get("shift").and_then(Value::as_u64).unwrap_or(0);
    if shift > u64::from(u32::MAX) {
        return Err(format!("layers[{idx}].shift exceeds u32"));
    }
    let round_half_up = v
        .get("round_half_up")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let apply_relu = v
        .get("apply_relu")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let clamp_min = v
        .get("clamp_min")
        .and_then(Value::as_i64)
        .unwrap_or(INT8_CLAMP_MIN);
    let clamp_max = v
        .get("clamp_max")
        .and_then(Value::as_i64)
        .unwrap_or(INT8_CLAMP_MAX);
    Ok(QdqLayer::new(
        weights,
        bias,
        shift as u32,
        round_half_up,
        apply_relu,
        clamp_min,
        clamp_max,
    ))
}

/// Verify a signed INT8 QDQ multi-layer neural network against an unsafe linear property.
pub fn verify_qdq_int8_report(req: &Value, default_max_splits: usize) -> Result<Value, String> {
    let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let max_splits = req
        .get("max_splits")
        .and_then(Value::as_u64)
        .map_or(default_max_splits, |v| v as usize);
    if max_splits == 0 {
        return Err("max_splits must be >= 1".to_string());
    }
    let spec_val = req.get("spec").unwrap_or(req);
    let net_src = spec_val.get("network").unwrap_or(spec_val);
    let bounds_arr = net_src
        .get("input_bounds")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'input_bounds'".to_string())?;
    let mut input_bounds = Vec::with_capacity(bounds_arr.len());
    for (i, pair) in bounds_arr.iter().enumerate() {
        let p = pair
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("input_bounds[{i}] must be [lo, hi]"))?;
        let lo = p[0]
            .as_i64()
            .ok_or_else(|| format!("input_bounds[{i}][0] must be i64"))?;
        let hi = p[1]
            .as_i64()
            .ok_or_else(|| format!("input_bounds[{i}][1] must be i64"))?;
        input_bounds.push((lo, hi));
    }
    let layers_arr = net_src
        .get("layers")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'layers'".to_string())?;
    let mut layers = Vec::with_capacity(layers_arr.len());
    for (idx, lv) in layers_arr.iter().enumerate() {
        layers.push(parse_qdq_layer_val(lv, idx)?);
    }
    let net = QdqNetwork {
        input_bounds,
        layers,
    };
    net.validate()?;
    let clauses_arr = spec_val
        .get("unsafe_property")
        .and_then(|p| p.get("clauses"))
        .or_else(|| spec_val.get("clauses"))
        .and_then(Value::as_array)
        .ok_or_else(|| {
            "missing required field 'unsafe_property.clauses' or 'clauses'".to_string()
        })?;
    let mut clauses = Vec::with_capacity(clauses_arr.len());
    for (idx, cv) in clauses_arr.iter().enumerate() {
        let coeffs = parse_i64_slice(
            cv.get("coeffs")
                .ok_or_else(|| format!("clauses[{idx}] missing 'coeffs'"))?,
            &format!("clauses[{idx}].coeffs"),
        )?;
        let rhs = cv
            .get("rhs")
            .and_then(Value::as_i64)
            .ok_or_else(|| format!("clauses[{idx}].rhs must be i64"))?;
        clauses.push(QdqLinearClause { coeffs, rhs });
    }
    let unsafe_prop = QdqUnsafeProperty { clauses };
    if unsafe_prop.clauses.is_empty() {
        return Err("unsafe_property must contain at least one clause".to_string());
    }
    let out_dim = net.output_dim();
    for (idx, c) in unsafe_prop.clauses.iter().enumerate() {
        if c.coeffs.len() != out_dim {
            return Err(format!(
                "clause {idx} coeffs len {} != network output_dim {out_dim}",
                c.coeffs.len()
            ));
        }
    }

    let verdict = verify_qdq_int8(&net, &unsafe_prop, max_splits);
    let mut resp = match verdict {
        QdqVerdict::Safe {
            visited_regions,
            proved_by_intervals,
            smt2,
        } => json!({
            "verdict": "Safe",
            "visited_regions": visited_regions,
            "proved_by_intervals": proved_by_intervals,
            "counterexample": Value::Null,
            "smt2": if emit_smt2 { smt2.or_else(|| Some(export_qdq_smt2(&net, &unsafe_prop))) } else { None },
        }),
        QdqVerdict::Counterexample { input, output } => json!({
            "verdict": "Counterexample",
            "visited_regions": 1usize,
            "proved_by_intervals": false,
            "counterexample": { "input": input, "output": output },
            "smt2": if emit_smt2 { Some(export_qdq_smt2(&net, &unsafe_prop)) } else { None },
        }),
        QdqVerdict::Unknown { visited_regions } => json!({
            "verdict": "Unknown",
            "visited_regions": visited_regions,
            "proved_by_intervals": false,
            "counterexample": Value::Null,
            "smt2": if emit_smt2 { Some(export_qdq_smt2(&net, &unsafe_prop)) } else { None },
        }),
    };
    if emit_lean4 {
        let lean_val = match export_qdq_lean4(&net, &unsafe_prop, max_splits) {
            Some(src) => Value::String(src),
            None => Value::Null,
        };
        if let Value::Object(ref mut map) = resp {
            map.insert("lean4".to_string(), lean_val);
        }
    }
    Ok(resp)
}

/// Decide the Skolem problem for a signed integer LRS (`order 1..=12`).
pub fn decide_skolem_lrs_report(req: &Value) -> Result<Value, String> {
    let coeffs = parse_i64_array_field(req, "coeffs")?;
    let init = parse_i64_array_field(req, "init")?;
    let k = coeffs.len();
    if k == 0 || k > 12 || init.len() != k {
        return Err(format!(
            "invalid LRS dimensions: order={k}, init_len={} (expected 1..=12 and equal lengths)",
            init.len()
        ));
    }
    let horizon = match req.get("horizon") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "horizon must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let report = decide_skolem_lrs(&coeffs, &init, horizon);
    let verified = verify_skolem_verdict(&coeffs, &init, &report).is_ok();
    let smt2_out = if emit_smt2 {
        report.smt2_certificate.clone()
    } else {
        None
    };
    Ok(match report.verdict {
        SkolemVerdict::ZeroFound { index } => json!({
            "order": report.order,
            "verdict": "ZeroFound",
            "zero_index": index,
            "proof_kind": Value::Null,
            "proof_meta": Value::Null,
            "cutoff_n": Value::Null,
            "checked_horizon": Value::Null,
            "details": Value::Null,
            "verified": verified,
            "smt2": smt2_out,
        }),
        SkolemVerdict::NeverZero {
            method,
            cutoff_n,
            details,
        } => {
            let (kind, meta) = match method {
                SkolemProofKind::PositiveSemigroup => ("PositiveSemigroup", json!({})),
                SkolemProofKind::CyclotomicPeriodic { period } => {
                    ("CyclotomicPeriodic", json!({ "period": period }))
                }
                SkolemProofKind::CyclotomicQuasiPoly { period, degree } => (
                    "CyclotomicQuasiPoly",
                    json!({ "period": period, "degree": degree }),
                ),
                SkolemProofKind::RealDominantRoot {
                    bound_n,
                    root_interval_lo,
                    root_interval_hi,
                } => (
                    "RealDominantRoot",
                    json!({
                        "bound_n": bound_n,
                        "root_interval_lo": root_interval_lo,
                        "root_interval_hi": root_interval_hi,
                    }),
                ),
                SkolemProofKind::ModularNonZero { modulus, period } => (
                    "ModularNonZero",
                    json!({ "modulus": modulus, "period": period }),
                ),
                SkolemProofKind::ComplexConjugateDominant { bound_n } => {
                    ("ComplexConjugateDominant", json!({ "bound_n": bound_n }))
                }
            };
            json!({
                "order": report.order,
                "verdict": "NeverZero",
                "zero_index": Value::Null,
                "proof_kind": kind,
                "proof_meta": meta,
                "cutoff_n": cutoff_n,
                "checked_horizon": Value::Null,
                "details": details,
                "verified": verified,
                "smt2": smt2_out,
            })
        }
        SkolemVerdict::UndecidedUpTo {
            checked_horizon,
            reason,
        } => json!({
            "order": report.order,
            "verdict": "UndecidedUpTo",
            "zero_index": Value::Null,
            "proof_kind": Value::Null,
            "proof_meta": Value::Null,
            "cutoff_n": Value::Null,
            "checked_horizon": checked_horizon,
            "details": reason,
            "verified": verified,
            "smt2": smt2_out,
        }),
    })
}

/// Decide a standard `bbchallenge` Turing machine via `blind_bb::decide_bb_tm`.
pub fn decide_bb_tm_report(req: &Value, max_steps_cap: Option<u64>) -> Result<Value, String> {
    let tm_str = req
        .get("tm_str")
        .or_else(|| req.get("tm"))
        .or_else(|| req.get("spec"))
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'tm_str'".to_string())?;
    let max_steps = req
        .get("max_steps")
        .and_then(Value::as_u64)
        .unwrap_or(10_000);
    if let Some(cap) = max_steps_cap {
        if max_steps > cap {
            return Err(format!("max_steps exceeds limit {cap}"));
        }
    }
    let emit_lean4 = req
        .get("emit_lean4")
        .or_else(|| req.get("lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let decision = decide_bb_tm(tm_str, max_steps, emit_lean4)?;
    serde_json::to_value(&decision).map_err(|e| format!("serialize error: {e}"))
}
