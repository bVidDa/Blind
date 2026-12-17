//! Verification C ABI surface: NondetIts, MultiLocIts, INT8 QDQ, Skolem LRS, Busy Beaver, Ehrhart.

use blind_dispatch::ehrhart::{ehrhart_hrep_report, EhrhartProfile};
use blind_dispatch::verify::{
    decide_bb_tm_report, decide_skolem_lrs_report, verify_its_report, verify_multiloc_its_value,
    verify_qdq_int8_report,
};
use core::ffi::c_char;
use serde_json::{json, Value};

use crate::{dispatch_cstr_report, dispatch_report, read_cstr};

/// Verify a JSON-encoded `ItsSpec` (`NondetIts` + `ItsSafetyQuery`) with zero-float exact engines.
///
/// `flags`: bit 0 (`1`) emits pure-LIA SMT-LIB2 (`smt2`); bit 1 (`2`) emits zero-axiom Lean 4 (`lean4`).
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_verify_its_json(
    spec_json: *const c_char,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_verify_its_json", || {
        let raw = read_cstr(spec_json)?;
        let req = json!({
            "spec": raw,
            "smt2": (flags & 1) != 0,
            "lean4": (flags & 2) != 0,
        });
        verify_its_report(&req)
    })
}

/// Verify a JSON-encoded `MultiLocSpec` (`MultiLocIts` + `MultiLocMode`).
///
/// `flags`: bit 0 (`1`) emits pure-LIA SMT-LIB2 (`smt2`); bit 1 (`2`) emits Lean 4.37.0 (`lean4`).
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 JSON object string.
#[no_mangle]
pub unsafe extern "C" fn blind_verify_multiloc_its_json(
    spec_json: *const c_char,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_verify_multiloc_its_json", || {
        let raw = read_cstr(spec_json)?;
        let spec_val: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid MultiLocSpec JSON: {e}"))?;
        verify_multiloc_its_value(spec_val, (flags & 1) != 0, (flags & 2) != 0)
    })
}

/// Verify a JSON-encoded signed INT8 QDQ network and unsafe linear property with zero-float BaB.
///
/// `flags`: bit 0 (`1`) emits pure `(set-logic QF_LIA)` SMT-LIB2 (`smt2`);
/// bit 1 (`2`) emits standalone Lean 4 (`lean4`).
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_verify_qdq_int8_json(
    spec_json: *const c_char,
    max_splits: u64,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_verify_qdq_int8_json", || {
        if max_splits == 0 {
            return Err("max_splits must be >= 1".to_string());
        }
        let raw = read_cstr(spec_json)?;
        let spec_val: Value =
            serde_json::from_str(raw).map_err(|e| format!("invalid QDQ spec JSON: {e}"))?;
        let req = json!({
            "spec": spec_val,
            "max_splits": max_splits,
            "smt2": (flags & 1) != 0,
            "lean4": (flags & 2) != 0,
        });
        verify_qdq_int8_report(&req, max_splits as usize)
    })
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
    dispatch_report("blind_decide_skolem_lrs_json", || {
        let c_raw = read_cstr(coeffs_json)?;
        let i_raw = read_cstr(init_json)?;
        let coeffs: Value =
            serde_json::from_str(c_raw).map_err(|e| format!("invalid coeffs JSON: {e}"))?;
        let init: Value =
            serde_json::from_str(i_raw).map_err(|e| format!("invalid init JSON: {e}"))?;
        let req = json!({
            "coeffs": coeffs,
            "init": init,
            "horizon": (horizon >= 0).then_some(horizon as u64),
            "smt2": (flags & 1) != 0,
        });
        decide_skolem_lrs_report(&req)
    })
}

/// Decide a standard `bbchallenge` Turing machine and optionally emit a Lean 4.37.0 proof.
///
/// # Safety
/// `tm_cstr` must be a valid NUL-terminated UTF-8 string.
#[no_mangle]
pub unsafe extern "C" fn blind_decide_bb_tm_json(
    tm_cstr: *const c_char,
    max_steps: u64,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_decide_bb_tm_json", || {
        let tm_str = read_cstr(tm_cstr)?;
        let req = json!({
            "tm_str": tm_str,
            "max_steps": max_steps,
            "emit_lean4": (flags & 1) != 0,
        });
        decide_bb_tm_report(&req, None)
    })
}

/// Exact zero-float H-representation Ehrhart polynomial / quasi-polynomial engine.
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 JSON object string.
#[no_mangle]
pub unsafe extern "C" fn blind_ehrhart_hrep_json(spec_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(spec_json, "blind_ehrhart_hrep_json", |req| {
        ehrhart_hrep_report(req, EhrhartProfile::unbounded())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit_ffi::{
        blind_certify_gf2_circuit_json, blind_synthesize_gf2_v3_json,
        blind_synthesize_gf2_xor_json, blind_synthesize_gf2_xor_v2_json,
        blind_synthesize_mcm_shl_json, blind_synthesize_mcm_shl_v2_json,
    };
    use crate::cone_ffi::{
        blind_cone_path_is_feasible_json, blind_path_cone_free, blind_path_cone_info_json,
        blind_path_cone_positive_orthant,
    };
    use crate::prime_ffi::{blind_build_prime_atlas_json, blind_prime_decompose_json};
    use crate::program_ffi::{blind_build_universal_l0_json, blind_fuse_relays_json};
    use crate::table_ffi::{blind_inspect_table_cell_json, blind_render_table_window_b64_json};
    use core::ffi::CStr;
    use std::ffi::CString;

    unsafe fn take_report(ptr: *mut c_char) -> Value {
        assert!(!ptr.is_null());
        let s = CStr::from_ptr(ptr).to_str().unwrap().to_owned();
        crate::blind_free_cstr(ptr);
        let v: Value = serde_json::from_str(&s).unwrap();
        assert_eq!(v["ok"], true, "FFI call failed: {s}");
        v["report"].clone()
    }

    #[test]
    fn domain_ffi_delegated_smoke_and_envelopes() {
        unsafe {
            let tm = CString::new("1RB1LB_1LA1RH").unwrap();
            let bb = take_report(blind_decide_bb_tm_json(tm.as_ptr(), 1000, 0));
            assert_eq!(bb["status"], "halted");

            let ehr_q = CString::new(r#"{"birkhoff_n":2}"#).unwrap();
            let ehr = take_report(blind_ehrhart_hrep_json(ehr_q.as_ptr()));
            assert_eq!(ehr["reciprocity_ok"], true);

            let c_str = CString::new("[1, 1]").unwrap();
            let i_str = CString::new("[1, 1]").unwrap();
            let sk = take_report(blind_decide_skolem_lrs_json(
                c_str.as_ptr(),
                i_str.as_ptr(),
                -1,
                0,
            ));
            assert_eq!(sk["verdict"], "NeverZero");
            assert_eq!(sk["verified"], true);

            let mcm_t = CString::new("[7, 13]").unwrap();
            let mcm = take_report(blind_synthesize_mcm_shl_json(mcm_t.as_ptr(), 8, -1));
            assert_eq!(mcm["verified"], true);
            assert!(mcm.get("lean4").is_none());

            let mcm2 = take_report(blind_synthesize_mcm_shl_v2_json(mcm_t.as_ptr(), 8, -1, 1));
            assert_eq!(mcm2["verified"], true);
            assert!(mcm2["lean4"].is_string());

            let mat = CString::new("[[1,1],[0,1]]").unwrap();
            let gf1 = take_report(blind_synthesize_gf2_xor_json(mat.as_ptr(), -1));
            assert_eq!(gf1["verified"], true);

            let gf2 = take_report(blind_synthesize_gf2_xor_v2_json(
                mat.as_ptr(),
                -1,
                -1,
                -1,
                0,
            ));
            assert_eq!(gf2["verified"], true);
            assert!(gf2.get("depth").is_none());
            assert!(gf2.get("lean4").is_none());

            let v3_q = CString::new(r#"{"matrix":[[1,1],[0,1]]}"#).unwrap();
            let gf3 = take_report(blind_synthesize_gf2_v3_json(v3_q.as_ptr()));
            assert_eq!(gf3["verified"], true);

            let cert_q =
                CString::new(r#"{"preset":"aes_mixcolumns_92","emit_lean4":false}"#).unwrap();
            let cert = take_report(blind_certify_gf2_circuit_json(cert_q.as_ptr()));
            assert_eq!(cert["verified"], true);

            let u_l0 = take_report(blind_build_universal_l0_json(core::ptr::null(), 0));
            assert_eq!(u_l0["guard_count"], 0);

            let ops = CString::new("[[[0],[],[1]]]").unwrap();
            let init = CString::new(r#"["5","0"]"#).unwrap();
            let fuse = take_report(blind_fuse_relays_json(ops.as_ptr(), init.as_ptr()));
            assert_eq!(fuse["verified_parity"], true);

            let pid7 = CString::new("7").unwrap();
            let dec = take_report(blind_prime_decompose_json(pid7.as_ptr(), 0));
            assert_eq!(dec["pid"], "7");

            let atlas_q = CString::new(r#"{"p0":1,"count":50,"limits":"l0"}"#).unwrap();
            let atlas = take_report(blind_build_prime_atlas_json(atlas_q.as_ptr()));
            assert!(atlas["entries"].is_array());

            let cell_q = CString::new(r#"{"pid":"7","s":"6","limits":"canonical"}"#).unwrap();
            let cell = take_report(blind_inspect_table_cell_json(cell_q.as_ptr()));
            assert!(cell["prime_factor_count"].is_u64());
            assert!(cell["prime_factors"].is_array());

            let b64_q = CString::new(r#"{"p0":"1","s0":"1","rows":2,"cols":2}"#).unwrap();
            let b64 = take_report(blind_render_table_window_b64_json(b64_q.as_ptr()));
            assert!(b64["codes_b64"].is_string());
            assert!(b64["magnitudes_b64"].is_string());

            let cone_q = CString::new(r#"{"dim":2,"path":[[[1,-1],"gt"]]}"#).unwrap();
            let feas = take_report(blind_cone_path_is_feasible_json(cone_q.as_ptr()));
            assert_eq!(feas, true);

            let handle = blind_path_cone_positive_orthant(2, 64);
            assert!(!handle.is_null());
            let info = take_report(blind_path_cone_info_json(handle));
            assert_eq!(info["dim"], 2);
            assert_eq!(info["is_empty"], false);
            blind_path_cone_free(handle);
        }
    }
}
