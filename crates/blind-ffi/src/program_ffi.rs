//! Program construction, compilation, hierarchy reduction, relay fusion, and query C ABI surface.

use blind_dispatch::hierarchy::{
    census_depth1_report, compile_tipl_report, flatten_l1_to_l0_report, fuse_relays_report,
    hoist_hierarchy_report, reduce_l1_report, ReduceL1Profile,
};
use blind_dispatch::query::{query_programs_report, QueryProgramsProfile};
use blind_dispatch::universal::{
    champion_catalog_report, l1h1_d0_decidable_lean4_report, two_op_decidable_lean4_report,
    universal_bct_build_report, universal_bct_eval_report, universal_cts_build_report,
    universal_cts_eval_report, universal_l0_report, universal_rc2cm_build_report,
    universal_rc2cm_eval_report, universal_rc2cm_lean4_report,
};
use core::ffi::c_char;
use serde_json::{json, Value};

use crate::{dispatch_cstr_report, dispatch_report, read_cstr};

/// Build the constructive Universal Guardless L0 Machine (`PID_universal(L0)`) or Minsky preset.
///
/// `flags`: bit 0 (`1`) emits standalone Lean 4.37.0 soundness module (`lean4`).
///
/// # Safety
/// `preset_cstr` may be null (defaults to `"universal"`) or a valid UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_l0_json(
    preset_cstr: *const c_char,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_build_universal_l0_json", || {
        let preset = if preset_cstr.is_null() {
            "universal"
        } else {
            let s = read_cstr(preset_cstr)?;
            if s.trim().is_empty() {
                "universal"
            } else {
                s.trim()
            }
        };
        let req = json!({
            "preset": preset,
            "lean4": (flags & 1) != 0,
        });
        universal_l0_report(&req)
    })
}

/// Build the 340-bit guarded native Bitwise Cyclic Tag (BCT) Universal L0 record.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_bct_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_build_universal_bct_l0_json",
        universal_bct_build_report,
    )
}

/// Evaluate a Bitwise Cyclic Tag program `(prog_bits, init_data)` on the Universal BCT L0 PID.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_eval_universal_bct_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_eval_universal_bct_l0_json",
        universal_bct_eval_report,
    )
}

/// Build the 785-bit guardless Universal Cyclic Tag System L0 record.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_cts_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_build_universal_cts_l0_json",
        universal_cts_build_report,
    )
}

/// Evaluate a Cyclic Tag System `(productions, init_bits)` on the Universal CTS L0 PID.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_eval_universal_cts_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_eval_universal_cts_l0_json",
        universal_cts_eval_report,
    )
}

/// Compile readable TIPL source into a canonical `pid-tree-v1` program report.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_compile_tipl_source_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_compile_tipl_source_json", |req| {
        compile_tipl_report(req, None)
    })
}

/// Run the internal L0 `RelayFusion` reduction pass and static monotonicity classifier.
///
/// # Safety
/// `ops_json` and `initial_json` must be valid NUL-terminated UTF-8 JSON strings.
#[no_mangle]
pub unsafe extern "C" fn blind_fuse_relays_json(
    ops_json: *const c_char,
    initial_json: *const c_char,
) -> *mut c_char {
    dispatch_report("blind_fuse_relays_json", || {
        let ops_raw = read_cstr(ops_json)?;
        let init_raw = read_cstr(initial_json)?;
        let ops: Value =
            serde_json::from_str(ops_raw).map_err(|e| format!("invalid ops JSON: {e}"))?;
        let initial: Value =
            serde_json::from_str(init_raw).map_err(|e| format!("invalid initial JSON: {e}"))?;
        let req = json!({ "ops": ops, "initial": initial });
        fuse_relays_report(&req)
    })
}

/// Deterministic `depth >= 1` (`CALL`) frontier census over `[start, start + count)`.
///
/// # Safety
/// `sample_init_json` may be null or a valid UTF-8 JSON array of `u64` (or `"null"`).
#[no_mangle]
pub unsafe extern "C" fn blind_census_depth1_frontier_json(
    start: u64,
    count: u64,
    sample_init_json: *const c_char,
) -> *mut c_char {
    dispatch_report("blind_census_depth1_frontier_json", || {
        let seed: Vec<u64> = if sample_init_json.is_null() {
            Vec::new()
        } else {
            let s = read_cstr(sample_init_json)?.trim();
            if s.is_empty() || s == "null" {
                Vec::new()
            } else {
                serde_json::from_str::<Vec<u64>>(s)
                    .map_err(|e| format!("invalid sample_init JSON: {e}"))?
            }
        };
        let req = json!({
            "start": start,
            "count": count,
            "sample_init": seed,
        });
        census_depth1_report(&req, None)
    })
}

/// Flatten a single-CALL L1 PID into an exact 1-token JZDEC stuttering flat L0 program.
///
/// # Safety
/// `pid_cstr` must be a valid NUL-terminated decimal string (`>= 1`).
#[no_mangle]
pub unsafe extern "C" fn blind_flatten_l1_to_l0_json(pid_cstr: *const c_char) -> *mut c_char {
    dispatch_report("blind_flatten_l1_to_l0_json", || {
        let raw = read_cstr(pid_cstr)?;
        flatten_l1_to_l0_report(&json!({ "pid": raw }))
    })
}

/// Analyze cross-level L1/L2/L3 Mazurkiewicz hoisting & sibling fusion plan for a PID.
///
/// # Safety
/// `pid_cstr` must be a valid NUL-terminated decimal string (`>= 1`).
#[no_mangle]
pub unsafe extern "C" fn blind_hoist_hierarchy_info_json(pid_cstr: *const c_char) -> *mut c_char {
    dispatch_report("blind_hoist_hierarchy_info_json", || {
        let raw = read_cstr(pid_cstr)?;
        hoist_hierarchy_report(&json!({ "pid": raw }))
    })
}

/// Exact symbolic `L1 -> L0` reduction with optional zero-axiom Lean 4.37.0 proof.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_reduce_l1_to_l0_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_reduce_l1_to_l0_json", |req| {
        reduce_l1_report(req, ReduceL1Profile::Ffi)
    })
}

/// Structured program search over L0 PIDs `[start, start + count)`.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_query_programs_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_query_programs_json", |req| {
        query_programs_report(req, QueryProgramsProfile::ffi())
    })
}

/// Build a verified `U-RC2CM` `L1` universal machine (`"canon"`, `"tight"`, or `"d0"`).
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_rc2cm_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_build_universal_rc2cm_json",
        universal_rc2cm_build_report,
    )
}

/// Evaluate a 2-counter Minsky machine on `U-RC2CM` (`"canon"`, `"tight"`, or `"d0"`).
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_eval_universal_rc2cm_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_eval_universal_rc2cm_json",
        universal_rc2cm_eval_report,
    )
}

/// Export standalone Lean 4.37.0 soundness proof for `U-RC2CM` (`"canon"` or `"d0"`).
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_export_universal_rc2cm_lean4_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_export_universal_rc2cm_lean4_json",
        universal_rc2cm_lean4_report,
    )
}

/// Return the verified catalog of 13 minimal Blind TIPL champion programs.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_champion_catalog_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_champion_catalog_json", |_| {
        champion_catalog_report()
    })
}

/// Export the standalone Lean 4.37.0 `k >= 3` theorem discharging all 771 `k = 2` L0 primes.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_export_two_op_decidable_lean4_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_export_two_op_decidable_lean4_json",
        |_| two_op_decidable_lean4_report(),
    )
}

/// Export the standalone Lean 4.37.0 `L1H1-D0` `|B| = 1` decidability dichotomy module.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_export_l1h1_d0_decidable_lean4_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_export_l1h1_d0_decidable_lean4_json",
        |_| l1h1_d0_decidable_lean4_report(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::table_ffi::{blind_render_macro_pyramid_json, blind_trace_genealogy_json};
    use core::ffi::CStr;
    use std::ffi::CString;

    fn call_ffi(f: unsafe extern "C" fn(*const c_char) -> *mut c_char, payload: Value) -> Value {
        let c = CString::new(payload.to_string()).unwrap();
        let ptr = unsafe { f(c.as_ptr()) };
        assert!(!ptr.is_null());
        let s = unsafe { CStr::from_ptr(ptr).to_str().unwrap().to_owned() };
        unsafe { crate::blind_free_cstr(ptr) };
        let v: Value = serde_json::from_str(&s).unwrap();
        assert_eq!(v["ok"], true, "FFI call failed: {s}");
        v["report"].clone()
    }

    #[test]
    fn v240_ffi_roundtrip_all_six_symbols() {
        let pyr = call_ffi(
            blind_render_macro_pyramid_json,
            json!({"p0": 1, "total_span": 1000, "num_tiles": 4, "sample_per_tile": 16, "include_phase_sample": true}),
        );
        assert_eq!(pyr["total_scanned"], 1000);
        assert_eq!(pyr["num_tiles"], 4);

        let qry = call_ffi(
            blind_query_programs_json,
            json!({"start": 6000, "count": 2000, "prime_only": true, "require_age_tube": true, "limit": 16}),
        );
        assert_eq!(qry["scanned"], 2000);
        assert!(qry["hits"].as_array().unwrap().len() >= 3);

        let gen = call_ffi(
            blind_trace_genealogy_json,
            json!({"pid": "6399", "state": ["3", "1000000000000000000", "0"], "limits": "l0"}),
        );
        assert_eq!(gen["exact_age"], "333333333333333334");
        assert_eq!(gen["primordial"], json!(["2", "0", "1"]));
        assert_eq!(gen["phase"], "Diverges");

        let cts = call_ffi(blind_build_universal_cts_l0_json, json!({"lean4": false}));
        assert_eq!(cts["pid_bits"], 785);
        assert_eq!(cts["guard_count"], 0);
        assert_eq!(cts["ops_count"], 52);
        assert_eq!(cts["width"], 38);

        let ev = call_ffi(
            blind_eval_universal_cts_l0_json,
            json!({"productions": ["0", ""], "init_bits": "1", "max_steps": 50000}),
        );
        assert_eq!(ev["halted"], true);
        assert_eq!(ev["exact_match"], true);

        let comp = call_ffi(
            blind_compile_tipl_source_json,
            json!({"source": "CALL (0) { (1) -> () }", "limits": "canonical", "reduce_l1": true}),
        );
        assert_eq!(comp["pid"], "19");
        assert_eq!(comp["l1_reduction"]["regime"], "IdempotentPreGuard");

        let bct = call_ffi(
            blind_build_universal_bct_l0_json,
            json!({"lean4": false, "one_op_bound_lean4": true}),
        );
        assert_eq!(bct["pid_bits"], 340);
        assert_eq!(bct["ops_count"], 24);
        assert_eq!(bct["width"], 12);
        assert_eq!(bct["guard_count"], 29);
        assert!(bct["one_op_bound_lean4"]
            .as_str()
            .unwrap()
            .contains("one_op_l0_idempotent"));

        let bct_ev = call_ffi(
            blind_eval_universal_bct_l0_json,
            json!({"prog_bits": "101100", "init_data": "10", "max_steps": 50}),
        );
        assert_eq!(bct_ev["halted"], true);
        assert_eq!(bct_ev["pool_agreed"], true);
        assert_eq!(bct_ev["exact_match"], true);

        let rc = call_ffi(
            blind_build_universal_rc2cm_json,
            json!({"variant": "canon"}),
        );
        assert_eq!(rc["pid_bits"], 222);
        assert_eq!(rc["ops_count"], 19);

        let rc_ev = call_ffi(
            blind_eval_universal_rc2cm_json,
            json!({
                "variant": "d0",
                "program": [["jzdec", 1, 2, 1], ["inc", 0, 0], "halt"],
                "init_c1": 4,
                "init_c2": 6,
                "max_steps": 100,
            }),
        );
        assert_eq!(rc_ev["halted"], true);
        assert_eq!(rc_ev["batch_agreed"], true);
        assert_eq!(rc_ev["exact_match"], true);
        assert_eq!(rc_ev["final_c1"], "10");

        let rc_lean = call_ffi(
            blind_export_universal_rc2cm_lean4_json,
            json!({"variant": "canon"}),
        );
        assert!(rc_lean["lean4"]
            .as_str()
            .unwrap()
            .contains("rc2cm_canon_step_simulates"));

        let cat = call_ffi(blind_champion_catalog_json, json!({}));
        assert_eq!(cat.as_array().unwrap().len(), 22);

        let k2 = call_ffi(blind_export_two_op_decidable_lean4_json, json!({}));
        assert_eq!(k2["total_primes"], 771);
        assert!(k2["lean4"]
            .as_str()
            .unwrap()
            .contains("all_771_k2_primes_decidable"));

        let l1h1 = call_ffi(blind_export_l1h1_d0_decidable_lean4_json, json!({}));
        assert_eq!(l1h1["namespace"], "BlindL1H1D0Decidable");
        assert!(l1h1["lean4"]
            .as_str()
            .unwrap()
            .contains("l1h1_d0_single_op_body_decidable"));
    }
}
