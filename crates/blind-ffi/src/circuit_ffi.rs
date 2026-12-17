//! Hardware & cryptographic SLP circuit synthesis and certification C ABI surface.

use blind_dispatch::circuit::{
    certify_gf2_circuit_report, synthesize_cmm_shl_report, synthesize_gf2_v3_report,
    synthesize_gf2_xor_report, synthesize_gf2_xor_v2_json, synthesize_mcm_shl_report,
    synthesize_mcm_shl_v2_report, Gf2V2Profile,
};
use core::ffi::c_char;
use serde_json::{json, Value};
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{dispatch_cstr_report, dispatch_report, err_json, read_cstr, to_c_string};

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
    dispatch_report("blind_synthesize_mcm_shl_json", || {
        let raw = read_cstr(targets_json)?;
        let targets: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid targets JSON: {e}"))?;
        let req = json!({
            "targets": targets,
            "max_shift": max_shift,
            "max_ops": (max_ops >= 0).then_some(max_ops as u64),
        });
        synthesize_mcm_shl_report(&req)
    })
}

/// MCM/SHL SLP synthesizer with optional standalone Lean 4.37.0 equivalence proof (`lean4`).
///
/// `max_ops`: `< 0` disables explicit exact-search cap.
/// `flags`: bit 0 (`1`) emits standalone Lean 4.37.0 equivalence proof (`lean4`).
///
/// # Safety
/// `targets_json` must be a valid NUL-terminated UTF-8 JSON array of `i64`.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_mcm_shl_v2_json(
    targets_json: *const c_char,
    max_shift: u32,
    max_ops: i64,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_synthesize_mcm_shl_v2_json", || {
        let raw = read_cstr(targets_json)?;
        let targets: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid targets JSON: {e}"))?;
        let req = json!({
            "targets": targets,
            "max_shift": max_shift,
            "max_ops": (max_ops >= 0).then_some(max_ops as u64),
            "lean4": (flags & 1) != 0,
        });
        synthesize_mcm_shl_v2_report(&req)
    })
}

/// Query-JSON MCM/SHL SLP synthesizer supporting `targets`, `max_shift`, `max_ops`,
/// `max_nodes`, and `lean4`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_mcm_shl_query_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_synthesize_mcm_shl_query_json",
        synthesize_mcm_shl_v2_report,
    )
}

/// Synthesize and independently verify a multi-input Constant Matrix Multiplication (CMM) SLP.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_cmm_shl_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_synthesize_cmm_shl_json",
        synthesize_cmm_shl_report,
    )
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
    dispatch_report("blind_synthesize_gf2_xor_json", || {
        let raw = read_cstr(matrix_json)?;
        let matrix: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid matrix JSON: {e}"))?;
        let req = json!({
            "matrix": matrix,
            "exact_limit": (exact_limit >= 0).then_some(exact_limit as u64),
        });
        synthesize_gf2_xor_report(&req)
    })
}

/// Wide `GF(2)` XOR SLP synthesizer (`cols <= 128`) with `max_depth`, `num_trials`, and `lean4`.
///
/// `exact_limit`, `max_depth`, `num_trials`: `< 0` uses default / unset.
/// `flags`: bit 0 (`1`) emits standalone Lean 4.37.0 equivalence proof (`lean4`).
///
/// # Safety
/// `matrix_json` must be a valid NUL-terminated UTF-8 JSON 2D array of `{0, 1}` integers.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_gf2_xor_v2_json(
    matrix_json: *const c_char,
    exact_limit: i64,
    max_depth: i64,
    num_trials: i64,
    flags: u32,
) -> *mut c_char {
    let res = catch_unwind(AssertUnwindSafe(|| {
        if num_trials == 0 {
            return Err("num_trials must be >= 1".to_string());
        }
        let raw = read_cstr(matrix_json)?;
        let matrix: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid matrix JSON: {e}"))?;
        let req = json!({
            "matrix": matrix,
            "exact_limit": (exact_limit >= 0).then_some(exact_limit as u64),
            "max_depth": (max_depth >= 0).then_some(max_depth as u64),
            "num_trials": (num_trials >= 0).then_some(num_trials as u64),
            "lean4": (flags & 1) != 0,
        });
        synthesize_gf2_xor_v2_json(&req, Gf2V2Profile::standard())
    }));
    match res {
        Ok(Ok(report_json)) => to_c_string(format!(r#"{{"ok":true,"report":{report_json}}}"#)),
        Ok(Err(msg)) => err_json(&msg),
        Err(_) => err_json("internal panic in blind_synthesize_gf2_xor_v2_json"),
    }
}

/// Synthesize a `GF(2)` XOR circuit via v3 algebraic rewriter (`cols <= 128`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_gf2_v3_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_synthesize_gf2_v3_json",
        synthesize_gf2_v3_report,
    )
}

/// Independently verify and optionally emit a Lean 4.37.0 proof for an external GF(2) XOR circuit.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_certify_gf2_circuit_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_certify_gf2_circuit_json",
        certify_gf2_circuit_report,
    )
}
