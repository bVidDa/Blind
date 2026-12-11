//! Wave 47–48 MCP tools (`blind_verify_qdq_int8`, `blind_decide_skolem`,
//! `blind_synthesize_mcm_shl`, `blind_synthesize_gf2_xor`).

use blind_core::circuit::{
    export_gf2_wide_circuit_lean4, export_mcm_circuit_lean4, synthesize_gf2_xor_v2,
    synthesize_mcm_shl, verify_gf2_circuit_wide, verify_mcm_circuit, Gf2OutputWide,
    Gf2SynthOptions, Gf2XorOpWide,
};
use blind_core::d0::qdq_int8::{
    export_qdq_smt2, verify_qdq_int8, QdqLayer, QdqLinearClause, QdqNetwork, QdqUnsafeProperty,
    QdqVerdict, INT8_CLAMP_MAX, INT8_CLAMP_MIN,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind, SkolemVerdict,
};
use serde::Serialize;
use serde_json::{json, Value};

pub(crate) fn v170_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_verify_qdq_int8",
            "description": "Zero-float exact verification of signed INT8 QDQ multi-layer neural networks (IBP + symbolic linear relaxation + FBBT + branch-and-bound) with optional pure QF_LIA SMT-LIB2 export.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "input_bounds": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "items": { "type": "integer" },
                            "minItems": 2,
                            "maxItems": 2
                        }
                    },
                    "layers": { "type": "array", "items": { "type": "object" } },
                    "network": { "type": "object", "description": "Optional nested {input_bounds, layers} object" },
                    "unsafe_property": { "type": "object", "description": "{clauses: [{coeffs, rhs}]}" },
                    "clauses": { "type": "array", "items": { "type": "object" } },
                    "spec": { "type": "object", "description": "Optional nested full QDQ specification object" },
                    "max_splits": { "type": "integer", "minimum": 1, "default": 256 },
                    "smt2": { "type": "boolean", "default": false },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_decide_skolem",
            "description": "Certified zero-float Skolem & Positivity decision procedure for signed integer Linear Recurrence Sequences (orders 1..=12) with independent micro-verification and optional pure-LIA SMT-LIB2 certificate.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "coeffs": { "type": "array", "items": { "type": "integer" }, "minItems": 1, "maxItems": 12 },
                    "init": { "type": "array", "items": { "type": "integer" }, "minItems": 1, "maxItems": 12 },
                    "horizon": { "type": "integer", "minimum": 0 },
                    "smt2": { "type": "boolean", "default": false }
                },
                "required": ["coeffs", "init"]
            }
        }),
        json!({
            "name": "blind_synthesize_mcm_shl",
            "description": "Synthesize and independently verify an exact/Hcub Multiple Constant Multiplication (MCM) shift-add/sub Straight-Line Program (0-cost SHL, 1-cost ADD/SUB).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "targets": { "type": "array", "items": { "type": "integer" } },
                    "max_shift": { "type": "integer", "minimum": 0, "maximum": 61, "default": 12 },
                    "max_ops": { "type": "integer", "minimum": 0 },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["targets"]
            }
        }),
        json!({
            "name": "blind_synthesize_gf2_xor",
            "description": "Synthesize and independently verify a GF(2) linear-layer XOR Straight-Line Program (cols <= 128, depth bound, optional Lean 4.36.0 equivalence proof).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "matrix": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "items": { "type": "integer", "minimum": 0, "maximum": 1 }
                        }
                    },
                    "exact_limit": { "type": "integer", "minimum": 0 },
                    "max_depth": { "type": "integer", "minimum": 0 },
                    "num_trials": { "type": "integer", "minimum": 1 },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["matrix"]
            }
        }),
    ]
}

fn parse_i64_slice_val(v: &Value, ctx: &str) -> Result<Vec<i64>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array of integers"))?;
    arr.iter()
        .enumerate()
        .map(|(i, x)| {
            x.as_i64()
                .ok_or_else(|| format!("{ctx}[{i}] must be a signed 64-bit integer"))
        })
        .collect()
}

fn parse_qdq_layer_val(v: &Value, idx: usize) -> Result<QdqLayer, String> {
    let w_arr = v
        .get("weights")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("layers[{idx}].weights must be a 2D integer array"))?;
    let mut weights = Vec::with_capacity(w_arr.len());
    for (r, row) in w_arr.iter().enumerate() {
        weights.push(parse_i64_slice_val(
            row,
            &format!("layers[{idx}].weights[{r}]"),
        )?);
    }
    let bias = parse_i64_slice_val(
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

pub(crate) fn handle_verify_qdq_int8(args: &Value) -> Result<Value, String> {
    let emit_smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let max_splits = args
        .get("max_splits")
        .and_then(Value::as_u64)
        .unwrap_or(256) as usize;
    if max_splits == 0 {
        return Err("max_splits must be >= 1".to_string());
    }
    let spec_val = args.get("spec").unwrap_or(args);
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
        let coeffs = parse_i64_slice_val(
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

fn parse_i64_array(args: &Value, key: &str) -> Result<Vec<i64>, String> {
    let arr = args
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| format!("missing required integer array field '{key}'"))?;
    arr.iter()
        .enumerate()
        .map(|(i, v)| {
            v.as_i64()
                .ok_or_else(|| format!("{key}[{i}] must be a signed 64-bit integer"))
        })
        .collect()
}

pub(crate) fn handle_decide_skolem(args: &Value) -> Result<Value, String> {
    let coeffs = parse_i64_array(args, "coeffs")?;
    let init = parse_i64_array(args, "init")?;
    let k = coeffs.len();
    if k == 0 || k > 12 || init.len() != k {
        return Err(format!(
            "invalid LRS dimensions: order={k}, init_len={} (expected 1..=12 and equal lengths)",
            init.len()
        ));
    }
    let horizon = match args.get("horizon") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "horizon must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let emit_smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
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

pub(crate) fn handle_synthesize_mcm_shl(args: &Value) -> Result<Value, String> {
    let targets = parse_i64_array(args, "targets")?;
    let max_shift_u64 = match args.get("max_shift") {
        None | Some(Value::Null) => 12u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "max_shift must be an integer in 0..=61".to_string())?,
    };
    if max_shift_u64 > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift_u64})"));
    }
    let max_ops = match args.get("max_ops") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_ops must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let circuit = synthesize_mcm_shl(&targets, max_shift_u64 as u32, max_ops);
    verify_mcm_circuit(&circuit).map_err(|e| format!("MCM verification failed: {e}"))?;
    let mut resp = json!({
        "targets": circuit.targets,
        "ops": circuit.ops,
        "output_map": circuit.output_map,
        "op_count": circuit.op_count,
        "proved_optimal": circuit.proved_optimal,
        "verified": true,
    });
    if emit_lean4 {
        if let Value::Object(ref mut map) = resp {
            map.insert(
                "lean4".to_string(),
                Value::String(export_mcm_circuit_lean4(&circuit)),
            );
        }
    }
    Ok(resp)
}

#[derive(Serialize)]
struct Gf2WideReport<'a> {
    rows: usize,
    cols: usize,
    ops: &'a [Gf2XorOpWide],
    outputs: &'a [Gf2OutputWide],
    op_count: usize,
    proved_optimal: bool,
    verified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    depth: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean4: Option<String>,
}

pub(crate) fn handle_synthesize_gf2_xor_raw(args: &Value) -> Result<String, String> {
    let rows_arr = args
        .get("matrix")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required 2D binary array field 'matrix'".to_string())?;
    let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(rows_arr.len());
    let mut expected_cols: Option<usize> = None;
    for (r, rv) in rows_arr.iter().enumerate() {
        let row_arr = rv
            .as_array()
            .ok_or_else(|| format!("matrix[{r}] must be an array of 0/1 integers"))?;
        let cols = match expected_cols {
            Some(c) => {
                if row_arr.len() != c {
                    return Err(format!(
                        "matrix row {r} has len {}, expected {c}",
                        row_arr.len()
                    ));
                }
                c
            }
            None => {
                if row_arr.len() > 128 {
                    return Err(format!(
                        "gf2_xor supports at most 128 columns (got {})",
                        row_arr.len()
                    ));
                }
                expected_cols = Some(row_arr.len());
                row_arr.len()
            }
        };
        let mut row = Vec::with_capacity(cols);
        for (c, bv) in row_arr.iter().enumerate() {
            let bit = bv
                .as_i64()
                .ok_or_else(|| format!("matrix[{r}][{c}] must be integer 0 or 1"))?;
            if bit != 0 && bit != 1 {
                return Err(format!(
                    "matrix[{r}][{c}] = {bit} is not in GF(2) ({{0, 1}})"
                ));
            }
            row.push(bit as u8);
        }
        matrix.push(row);
    }
    let exact_limit = match args.get("exact_limit") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "exact_limit must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let max_depth = match args.get("max_depth") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_depth must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let num_trials = match args.get("num_trials") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .filter(|&n| n >= 1)
                .ok_or_else(|| "num_trials must be >= 1".to_string())? as usize,
        ),
    };
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let mut opts = Gf2SynthOptions {
        exact_limit,
        max_depth,
        parallel: false,
        ..Gf2SynthOptions::default()
    };
    if let Some(t) = num_trials {
        opts.num_trials = t;
    }
    let circuit = synthesize_gf2_xor_v2(&matrix, opts);
    verify_gf2_circuit_wide(&matrix, &circuit)
        .map_err(|e| format!("GF(2) verification failed: {e}"))?;
    let report = Gf2WideReport {
        rows: circuit.rows,
        cols: circuit.cols,
        ops: &circuit.ops,
        outputs: &circuit.output_map,
        op_count: circuit.xor_count,
        proved_optimal: circuit.proved_optimal,
        verified: true,
        depth: max_depth.map(|_| circuit.max_depth()),
        lean4: if emit_lean4 {
            Some(export_gf2_wide_circuit_lean4(&matrix, &circuit))
        } else {
            None
        },
    };
    serde_json::to_string(&report).map_err(|e| format!("serialize error: {e}"))
}
