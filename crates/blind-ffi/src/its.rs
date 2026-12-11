//! Wave 46 FFI surface (`blind_verify_its_json`) for Nondeterministic Integer Transition Systems.

use blind_core::its::{verify_its_report, ItsReport, ItsSpec};
use core::ffi::c_char;
use serde::Serialize;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string};

#[derive(Serialize)]
struct ItsResp<'a> {
    ok: bool,
    report: &'a ItsReport,
}

/// Verify a JSON-encoded [`ItsSpec`] (`NondetIts` + `ItsSafetyQuery`) with zero-float exact engines.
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
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(spec_json) {
            Ok(s) => s,
            Err(e) => return err_json(&e),
        };
        let spec: ItsSpec = match serde_json::from_str(raw) {
            Ok(s) => s,
            Err(e) => return err_json(format!("invalid ITS spec JSON: {e}")),
        };
        let emit_smt2 = (flags & 1) != 0;
        let emit_lean4 = (flags & 2) != 0;
        match verify_its_report(&spec, emit_smt2, emit_lean4) {
            Ok(report) => {
                let resp = ItsResp {
                    ok: true,
                    report: &report,
                };
                match serde_json::to_string(&resp) {
                    Ok(s) => to_c_string(s),
                    Err(e) => err_json(format!("serialize error: {e}")),
                }
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_verify_its_json"))
}
