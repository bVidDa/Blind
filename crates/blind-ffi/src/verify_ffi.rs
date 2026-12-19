//! Verification C ABI surface: NondetIts, MultiLocIts, and Skolem LRS.

use blind_dispatch::verify::{
    decide_skolem_lrs_report, verify_its_report, verify_multiloc_its_value,
};
use core::ffi::c_char;
use serde_json::{json, Value};

use crate::{dispatch_report, read_cstr};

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

#[cfg(test)]
mod tests {
    use super::*;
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
