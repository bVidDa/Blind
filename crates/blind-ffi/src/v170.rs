//! Wave 47–48 FFI surface (`blind_verify_qdq_int8_json`, `blind_decide_skolem_lrs_json`,
//! `blind_synthesize_mcm_shl_json`, `blind_synthesize_gf2_xor_json`).

use blind_core::circuit::{
    synthesize_gf2_xor, synthesize_mcm_shl, verify_gf2_circuit, verify_mcm_circuit,
};
use blind_core::d0::qdq_int8::{
    export_qdq_smt2, verify_qdq_int8, QdqLayer, QdqLinearClause, QdqNetwork, QdqUnsafeProperty,
    QdqVerdict, INT8_CLAMP_MAX, INT8_CLAMP_MIN,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::l0::skolem_signed::{
    decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind, SkolemVerdict,
};
use core::ffi::c_char;
use serde::Deserialize;
use serde_json::{json, Value};
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string};

fn default_clamp_min() -> i64 {
    INT8_CLAMP_MIN
}

fn default_clamp_max() -> i64 {
    INT8_CLAMP_MAX
}

#[derive(Deserialize)]
struct QdqLayerIn {
    weights: Vec<Vec<i64>>,
    bias: Vec<i64>,
    #[serde(default)]
    shift: u32,
    #[serde(default)]
    round_half_up: bool,
    #[serde(default)]
    apply_relu: bool,
    #[serde(default = "default_clamp_min")]
    clamp_min: i64,
    #[serde(default = "default_clamp_max")]
    clamp_max: i64,
}

#[derive(Deserialize)]
struct QdqNetIn {
    input_bounds: Vec<(i64, i64)>,
    layers: Vec<QdqLayerIn>,
}

#[derive(Deserialize)]
struct QdqSpecIn {
    network: Option<QdqNetIn>,
    input_bounds: Option<Vec<(i64, i64)>>,
    layers: Option<Vec<QdqLayerIn>>,
    unsafe_property: Option<QdqUnsafeProperty>,
    clauses: Option<Vec<QdqLinearClause>>,
}

fn parse_qdq_spec(raw: &str) -> Result<(QdqNetwork, QdqUnsafeProperty), String> {
    let parsed: QdqSpecIn =
        serde_json::from_str(raw).map_err(|e| format!("invalid QDQ spec JSON: {e}"))?;
    let (input_bounds, raw_layers) = match parsed.network {
        Some(n) => (n.input_bounds, n.layers),
        None => (
            parsed
                .input_bounds
                .ok_or_else(|| "missing required field 'input_bounds'".to_string())?,
            parsed
                .layers
                .ok_or_else(|| "missing required field 'layers'".to_string())?,
        ),
    };
    let layers = raw_layers
        .into_iter()
        .map(|l| {
            QdqLayer::new(
                l.weights,
                l.bias,
                l.shift,
                l.round_half_up,
                l.apply_relu,
                l.clamp_min,
                l.clamp_max,
            )
        })
        .collect();
    let net = QdqNetwork {
        input_bounds,
        layers,
    };
    net.validate()?;
    let unsafe_prop = match (parsed.unsafe_property, parsed.clauses) {
        (Some(prop), _) => prop,
        (None, Some(clauses)) => QdqUnsafeProperty { clauses },
        (None, None) => {
            return Err("missing required field 'unsafe_property' or 'clauses'".to_string())
        }
    };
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
    Ok((net, unsafe_prop))
}

/// Verify a JSON-encoded signed INT8 QDQ network and unsafe linear property with zero-float BaB.
///
/// `flags`: bit 0 (`1`) emits pure `(set-logic QF_LIA)` SMT-LIB2 (`smt2`).
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_verify_qdq_int8_json(
    spec_json: *const c_char,
    max_splits: u64,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if max_splits == 0 {
            return err_json("max_splits must be >= 1");
        }
        let raw = match read_cstr(spec_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let (net, unsafe_prop) = match parse_qdq_spec(raw) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let emit_smt2 = (flags & 1) != 0;
        let emit_lean4 = (flags & 2) != 0;
        let verdict = verify_qdq_int8(&net, &unsafe_prop, max_splits as usize);
        let mut report = match verdict {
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
            let lean_val = match export_qdq_lean4(&net, &unsafe_prop, max_splits as usize) {
                Some(src) => Value::String(src),
                None => Value::Null,
            };
            if let Value::Object(ref mut map) = report {
                map.insert("lean4".to_string(), lean_val);
            }
        }
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_verify_qdq_int8_json"))
}

/// Decide the Skolem problem for a signed integer LRS (`order 1..=12`) with independent micro-verification.
///
/// `horizon`: `< 0` uses default horizon (512); `>= 0` sets explicit horizon.
/// `flags`: bit 0 (`1`) includes optional pure-LIA SMT-LIB2 certificate (`smt2`).
///
/// # Safety
/// `coeffs_json` and `init_json` must be valid NUL-terminated UTF-8 JSON arrays of `i64`.
#[no_mangle]
pub unsafe extern "C" fn blind_decide_skolem_lrs_json(
    coeffs_json: *const c_char,
    init_json: *const c_char,
    horizon: i64,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let c_raw = match read_cstr(coeffs_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let i_raw = match read_cstr(init_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let coeffs: Vec<i64> = match serde_json::from_str(c_raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid coeffs JSON: {e}")),
        };
        let init: Vec<i64> = match serde_json::from_str(i_raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid init JSON: {e}")),
        };
        let k = coeffs.len();
        if k == 0 || k > 12 || init.len() != k {
            return err_json(format!(
                "invalid LRS dimensions: order={k}, init_len={} (expected 1..=12 and equal lengths)",
                init.len()
            ));
        }
        let hor = (horizon >= 0).then_some(horizon as usize);
        let emit_smt2 = (flags & 1) != 0;
        let report = decide_skolem_lrs(&coeffs, &init, hor);
        let verified = verify_skolem_verdict(&coeffs, &init, &report).is_ok();
        let smt2_out = if emit_smt2 {
            report.smt2_certificate.clone()
        } else {
            None
        };
        let out = match report.verdict {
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
        };
        to_c_string(json!({ "ok": true, "report": out }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_decide_skolem_lrs_json"))
}

/// Synthesize and independently verify a Multiple Constant Multiplication (MCM) shift-add/sub SLP circuit.
///
/// `max_ops`: `< 0` disables explicit exact-search cap; `>= 0` sets an explicit cap.
///
/// # Safety
/// `targets_json` must be a valid NUL-terminated UTF-8 JSON array of `i64`.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_mcm_shl_json(
    targets_json: *const c_char,
    max_shift: u32,
    max_ops: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if max_shift > 61 {
            return err_json(format!("max_shift must be <= 61 (got {max_shift})"));
        }
        let raw = match read_cstr(targets_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let targets: Vec<i64> = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid targets JSON: {e}")),
        };
        let mops = (max_ops >= 0).then_some(max_ops as usize);
        let circuit = synthesize_mcm_shl(&targets, max_shift, mops);
        if let Err(e) = verify_mcm_circuit(&circuit) {
            return err_json(format!("MCM verification failed: {e}"));
        }
        let report = json!({
            "targets": circuit.targets,
            "ops": circuit.ops,
            "output_map": circuit.output_map,
            "op_count": circuit.op_count,
            "proved_optimal": circuit.proved_optimal,
            "verified": true,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_mcm_shl_json"))
}

/// Synthesize and independently verify a `GF(2)` linear-layer XOR Straight-Line Program (`cols <= 64`).
///
/// `exact_limit`: `< 0` uses automatic exact-search threshold; `>= 0` sets an explicit exact-search cap.
///
/// # Safety
/// `matrix_json` must be a valid NUL-terminated UTF-8 JSON 2D array of `{0, 1}` integers.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_gf2_xor_json(
    matrix_json: *const c_char,
    exact_limit: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(matrix_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let raw_mat: Vec<Vec<i64>> = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid matrix JSON: {e}")),
        };
        let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(raw_mat.len());
        let cols = raw_mat.first().map_or(0, Vec::len);
        if cols > 64 {
            return err_json(format!("gf2_xor supports at most 64 columns (got {cols})"));
        }
        for (r, row) in raw_mat.iter().enumerate() {
            if row.len() != cols {
                return err_json(format!(
                    "matrix row {r} has len {}, expected {cols}",
                    row.len()
                ));
            }
            let mut out_row = Vec::with_capacity(cols);
            for (c, &bit) in row.iter().enumerate() {
                if bit != 0 && bit != 1 {
                    return err_json(format!(
                        "matrix[{r}][{c}] = {bit} is not in GF(2) ({{0, 1}})"
                    ));
                }
                out_row.push(bit as u8);
            }
            matrix.push(out_row);
        }
        let lim = (exact_limit >= 0).then_some(exact_limit as usize);
        let circuit = synthesize_gf2_xor(&matrix, lim);
        if let Err(e) = verify_gf2_circuit(&matrix, &circuit) {
            return err_json(format!("GF(2) verification failed: {e}"));
        }
        let report = json!({
            "rows": circuit.rows,
            "cols": circuit.cols,
            "ops": circuit.ops,
            "outputs": circuit.output_map,
            "op_count": circuit.xor_count,
            "proved_optimal": circuit.proved_optimal,
            "verified": true,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_gf2_xor_json"))
}
