//! Hardware & cryptographic SLP circuit synthesis and certification JSON dispatch.

use blind_circuit::{
    certify_aes_mixcolumns_92_xor, certify_gf2_circuit, compute_gf2_metrics_wide,
    export_cmm_circuit_lean4, export_gf2_wide_circuit_lean4, export_mcm_circuit_lean4,
    synthesize_cmm_shl, synthesize_gf2_v3, synthesize_gf2_xor, synthesize_gf2_xor_v2,
    synthesize_mcm_shl_with_options, verify_cmm_circuit, verify_gf2_circuit,
    verify_gf2_circuit_wide, verify_mcm_circuit, CmmOptions, Gf2OutputWide, Gf2SynthOptions,
    Gf2XorOpWide,
};
use serde::Serialize;
use serde_json::{json, Value};

use crate::parse::{parse_gf2_matrix, parse_i64_array_field, parse_matrix_rows_u128};

/// Synthesize and verify a Multiple Constant Multiplication (MCM) shift-add/sub SLP (v1, no Lean 4).
pub fn synthesize_mcm_shl_report(req: &Value) -> Result<Value, String> {
    let mut cloned = req.clone();
    if let Value::Object(ref mut map) = cloned {
        map.insert("lean4".to_string(), Value::Bool(false));
    }
    synthesize_mcm_shl_v2_report(&cloned)
}

/// Synthesize and verify an MCM shift-add/sub SLP with optional standalone Lean 4.37.0 proof.
pub fn synthesize_mcm_shl_v2_report(req: &Value) -> Result<Value, String> {
    let targets = parse_i64_array_field(req, "targets")?;
    let max_shift_u64 = match req.get("max_shift") {
        None | Some(Value::Null) => 12u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "max_shift must be an integer in 0..=61".to_string())?,
    };
    if max_shift_u64 > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift_u64})"));
    }
    let max_ops = match req.get("max_ops") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_ops must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let max_nodes = match req.get("max_nodes") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_nodes must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let circuit =
        synthesize_mcm_shl_with_options(&targets, max_shift_u64 as u32, max_ops, max_nodes, true);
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

fn parse_cmm_matrix(val: &Value) -> Result<Vec<Vec<i64>>, String> {
    let rows = val
        .as_array()
        .ok_or_else(|| "matrix must be a 2D array of i64 integers".to_string())?;
    let mut mat = Vec::with_capacity(rows.len());
    let mut expected_cols: Option<usize> = None;
    for (r_idx, row_v) in rows.iter().enumerate() {
        let row_arr = row_v
            .as_array()
            .ok_or_else(|| format!("matrix[{r_idx}] must be an array of i64 integers"))?;
        if let Some(cols) = expected_cols {
            if row_arr.len() != cols {
                return Err(format!(
                    "matrix row {r_idx} has len {}, expected {cols}",
                    row_arr.len()
                ));
            }
        } else {
            expected_cols = Some(row_arr.len());
        }
        let mut row = Vec::with_capacity(row_arr.len());
        for (c_idx, item) in row_arr.iter().enumerate() {
            let v = item
                .as_i64()
                .ok_or_else(|| format!("matrix[{r_idx}][{c_idx}] must be an i64 integer"))?;
            row.push(v);
        }
        mat.push(row);
    }
    Ok(mat)
}

/// Synthesize and verify a multi-input Constant Matrix Multiplication (CMM) shift-add/sub SLP
/// with optional standalone O(k) Lean 4.37.0 equivalence proof.
pub fn synthesize_cmm_shl_report(req: &Value) -> Result<Value, String> {
    let mat_v = req
        .get("matrix")
        .ok_or_else(|| "missing required 2D i64 array field 'matrix'".to_string())?;
    let matrix = parse_cmm_matrix(mat_v)?;
    let max_shift_u64 = match req.get("max_shift") {
        None | Some(Value::Null) => 12u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "max_shift must be an integer in 0..=61".to_string())?,
    };
    if max_shift_u64 > 61 {
        return Err(format!("max_shift must be <= 61 (got {max_shift_u64})"));
    }
    let max_depth = match req.get("max_depth") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_depth must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let emit_lean4 = req
        .get("lean4")
        .or_else(|| req.get("emit_lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let opts = CmmOptions {
        max_shift: max_shift_u64 as u32,
        max_depth,
    };
    let circuit = synthesize_cmm_shl(&matrix, opts);
    verify_cmm_circuit(&matrix, &circuit).map_err(|e| format!("CMM verification failed: {e}"))?;
    let mut resp = json!({
        "rows": circuit.rows,
        "cols": circuit.cols,
        "matrix": circuit.matrix,
        "max_shift": circuit.max_shift,
        "ops": circuit.ops,
        "output_map": circuit.output_map,
        "op_count": circuit.op_count,
        "depth": circuit.depth,
        "verified": true,
    });
    if let Some(limit) = max_depth {
        resp["max_depth"] = json!(limit);
        resp["depth_limit_met"] = json!(circuit.depth <= limit);
    }
    if emit_lean4 {
        if let Value::Object(ref mut map) = resp {
            map.insert(
                "lean4".to_string(),
                Value::String(export_cmm_circuit_lean4(&circuit)),
            );
        }
    }
    Ok(resp)
}

/// Synthesize and verify a `GF(2)` linear-layer XOR SLP (`cols <= 64`, v1 schema).
pub fn synthesize_gf2_xor_report(req: &Value) -> Result<Value, String> {
    let mat_v = req
        .get("matrix")
        .ok_or_else(|| "missing required 2D binary array field 'matrix'".to_string())?;
    let matrix = parse_gf2_matrix(mat_v, 64, false)?;
    let exact_limit = match req.get("exact_limit") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "exact_limit must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let circuit = synthesize_gf2_xor(&matrix, exact_limit);
    verify_gf2_circuit(&matrix, &circuit).map_err(|e| format!("GF(2) verification failed: {e}"))?;
    Ok(json!({
        "rows": circuit.rows,
        "cols": circuit.cols,
        "ops": circuit.ops,
        "outputs": circuit.output_map,
        "op_count": circuit.xor_count,
        "proved_optimal": circuit.proved_optimal,
        "verified": true,
    }))
}

/// Profile controlling optional fields and trial caps for `synthesize_gf2_xor_v2_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Gf2V2Profile {
    /// When `false` (FFI/MCP), `depth` is emitted only if `max_depth` was requested, and `lean4`
    /// is omitted if `lean4 == false`. When `true` (Studio), both `depth` and `lean4` are always emitted.
    pub always_include_depth_and_lean4: bool,
    /// Optional cap on `num_trials` (Studio clamps to 64).
    pub max_trials: Option<usize>,
}

impl Gf2V2Profile {
    /// FFI / MCP profile (sparse `depth`/`lean4`, unbounded `num_trials`).
    #[must_use]
    pub const fn standard() -> Self {
        Self {
            always_include_depth_and_lean4: false,
            max_trials: None,
        }
    }

    /// Studio HTTP profile (always emits `depth` & `lean4`, clamps `num_trials <= 64`).
    #[must_use]
    pub const fn studio() -> Self {
        Self {
            always_include_depth_and_lean4: true,
            max_trials: Some(64),
        }
    }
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

#[derive(Serialize)]
struct Gf2StudioReport<'a> {
    ok: bool,
    rows: usize,
    cols: usize,
    op_count: usize,
    depth: usize,
    proved_optimal: bool,
    verified: bool,
    ops: &'a [Gf2XorOpWide],
    outputs: &'a [Gf2OutputWide],
    lean4: Option<String>,
}

/// Wave 51 `GF(2)` XOR SLP synthesizer (`cols <= 128`), serialized directly to a JSON string so
/// wide `u128` row/op bitmasks above `u64::MAX` serialize without `serde_json::Value` overflow.
pub fn synthesize_gf2_xor_v2_json(req: &Value, profile: Gf2V2Profile) -> Result<String, String> {
    let mat_v = req
        .get("matrix")
        .ok_or_else(|| "missing required 2D binary array field 'matrix'".to_string())?;
    let matrix = parse_gf2_matrix(mat_v, 128, false)?;
    let exact_limit = match req.get("exact_limit") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "exact_limit must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let max_depth = match req.get("max_depth") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "max_depth must be a nonnegative integer".to_string())?
                as usize,
        ),
    };
    let num_trials = match req.get("num_trials") {
        None | Some(Value::Null) => None,
        Some(v) => {
            let t = v
                .as_u64()
                .filter(|&n| n >= 1)
                .ok_or_else(|| "num_trials must be >= 1".to_string())? as usize;
            Some(match profile.max_trials {
                Some(cap) => t.min(cap),
                None => t,
            })
        }
    };
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let mut opts = Gf2SynthOptions {
        exact_limit,
        max_depth,
        ..Gf2SynthOptions::default()
    };
    if let Some(t) = num_trials {
        opts.num_trials = t;
    }
    let circuit = synthesize_gf2_xor_v2(&matrix, opts);
    verify_gf2_circuit_wide(&matrix, &circuit)
        .map_err(|e| format!("GF(2) verification failed: {e}"))?;
    let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&matrix, &circuit));

    if profile.always_include_depth_and_lean4 {
        let rep = Gf2StudioReport {
            ok: true,
            rows: circuit.rows,
            cols: circuit.cols,
            op_count: circuit.xor_count,
            depth: circuit.max_depth(),
            proved_optimal: circuit.proved_optimal,
            verified: true,
            ops: &circuit.ops,
            outputs: &circuit.output_map,
            lean4,
        };
        serde_json::to_string(&rep).map_err(|e| format!("serialize error: {e}"))
    } else {
        let rep = Gf2WideReport {
            rows: circuit.rows,
            cols: circuit.cols,
            ops: &circuit.ops,
            outputs: &circuit.output_map,
            op_count: circuit.xor_count,
            proved_optimal: circuit.proved_optimal,
            verified: true,
            depth: max_depth.map(|_| circuit.max_depth()),
            lean4,
        };
        serde_json::to_string(&rep).map_err(|e| format!("serialize error: {e}"))
    }
}

/// Wave 51 `GF(2)` XOR SLP synthesizer (`cols <= 128`) returning `Value` (for `cols <= 64`).
pub fn synthesize_gf2_xor_v2_report(req: &Value, profile: Gf2V2Profile) -> Result<Value, String> {
    let raw = synthesize_gf2_xor_v2_json(req, profile)?;
    serde_json::from_str(&raw).map_err(|e| format!("serialize error: {e}"))
}

/// Wave 59A `GF(2)` XOR v3 algebraic rewriter (`cols <= 128`).
pub fn synthesize_gf2_v3_report(req: &Value) -> Result<Value, String> {
    let mat_v = req
        .get("matrix")
        .ok_or_else(|| "missing required 2D array field 'matrix'".to_string())?;
    let matrix = parse_gf2_matrix(mat_v, 128, true)?;
    let mut opts = Gf2SynthOptions::default();
    if let Some(d) = req.get("max_depth").and_then(Value::as_u64) {
        opts.max_depth = Some(d as usize);
    }
    if let Some(t) = req.get("num_trials").and_then(Value::as_u64) {
        opts.num_trials = (t as usize).max(1);
    }
    if let Some(s) = req.get("seed").and_then(Value::as_u64) {
        opts.seed = s;
    }
    if let Some(p) = req.get("parallel").and_then(Value::as_bool) {
        opts.parallel = p;
    }
    let emit_lean4 = req
        .get("emit_lean4")
        .or_else(|| req.get("lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(false);

    opts.validate_depth(&matrix)?;
    let circuit = synthesize_gf2_v3(&matrix, opts);
    verify_gf2_circuit_wide(&matrix, &circuit)
        .map_err(|e| format!("internal circuit verification failed: {e}"))?;
    let metrics = compute_gf2_metrics_wide(&circuit);
    let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&matrix, &circuit));
    let ops: Vec<[usize; 3]> = circuit.ops.iter().map(|o| [o.dst, o.lhs, o.rhs]).collect();
    let outputs: Vec<Option<usize>> = circuit.output_map.iter().map(|o| o.reg).collect();
    Ok(json!({
        "rows": circuit.rows,
        "cols": circuit.cols,
        "xor_count": circuit.xor_count,
        "depth": circuit.max_depth(),
        "sxor_count": metrics.sxor_count,
        "xor3_count": metrics.xor3_count,
        "proved_optimal": circuit.proved_optimal,
        "verified": true,
        "ops": ops,
        "outputs": outputs,
        "lean4": lean4,
    }))
}

/// Independently verify and optionally emit a Lean 4.37.0 proof for an external `GF(2)` circuit.
pub fn certify_gf2_circuit_report(req: &Value) -> Result<Value, String> {
    let emit_lean4 = req
        .get("emit_lean4")
        .or_else(|| req.get("lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    if req.get("preset").and_then(Value::as_str) == Some("aes_mixcolumns_92") {
        let res = certify_aes_mixcolumns_92_xor(emit_lean4);
        return serde_json::to_value(&res).map_err(|e| format!("serialize error: {e}"));
    }
    let cols =
        req.get("cols")
            .and_then(Value::as_u64)
            .ok_or_else(|| "missing required integer field 'cols'".to_string())? as usize;
    let rows_val = req
        .get("matrix_rows")
        .ok_or_else(|| "missing required array field 'matrix_rows'".to_string())?;
    let matrix_rows = parse_matrix_rows_u128(rows_val, cols)?;
    let ops_arr = req
        .get("ops")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'ops'".to_string())?;
    let mut ops: Vec<(usize, usize)> = Vec::with_capacity(ops_arr.len());
    for (i, item) in ops_arr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("ops[{i}] must be a 2-element array [lhs, rhs]"))?;
        let lhs = pair[0]
            .as_u64()
            .ok_or_else(|| format!("ops[{i}][0] must be a nonnegative integer"))?
            as usize;
        let rhs = pair[1]
            .as_u64()
            .ok_or_else(|| format!("ops[{i}][1] must be a nonnegative integer"))?
            as usize;
        ops.push((lhs, rhs));
    }
    let outs_arr = req
        .get("outputs")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'outputs'".to_string())?;
    let mut outputs: Vec<usize> = Vec::with_capacity(outs_arr.len());
    for (i, item) in outs_arr.iter().enumerate() {
        let w = item
            .as_u64()
            .ok_or_else(|| format!("outputs[{i}] must be a nonnegative integer"))?
            as usize;
        outputs.push(w);
    }
    let res = certify_gf2_circuit(&matrix_rows, cols, &ops, &outputs, emit_lean4);
    serde_json::to_value(&res).map_err(|e| format!("serialize error: {e}"))
}
