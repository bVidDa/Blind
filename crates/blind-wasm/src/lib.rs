//! Zero-dependency `cdylib` WebAssembly linear-memory ABI for Blind.
//!
//! Exports 5 raw C ABI symbols (`blind_wasm_alloc`, `blind_wasm_dealloc`,
//! `blind_wasm_version_ptr`, `blind_wasm_version_len`, `blind_wasm_dispatch`)
//! with zero `wasm-bindgen` and zero JS build tooling.

use std::alloc::{alloc, dealloc, Layout};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub use blind_dispatch::{
    dispatch_wasm_json as dispatch_json, SUPPORTED_WASM_ACTIONS, WASM_VERSION,
};

/// Allocate `len` bytes with alignment 1 inside linear memory.
#[no_mangle]
pub extern "C" fn blind_wasm_alloc(len: usize) -> *mut u8 {
    if len == 0 {
        return core::ptr::NonNull::<u8>::dangling().as_ptr();
    }
    let Ok(layout) = Layout::from_size_align(len, 1) else {
        return core::ptr::null_mut();
    };
    // SAFETY: `len > 0` and alignment 1 is always a valid power of two.
    unsafe { alloc(layout) }
}

/// Free a buffer previously returned by `blind_wasm_alloc` or `blind_wasm_dispatch`.
///
/// # Safety
/// `ptr` must have been allocated by `blind_wasm_alloc(len)` (or returned by
/// `blind_wasm_dispatch`) and must not be freed more than once.
#[no_mangle]
pub unsafe extern "C" fn blind_wasm_dealloc(ptr: *mut u8, len: usize) {
    if len == 0 || ptr.is_null() {
        return;
    }
    if let Ok(layout) = Layout::from_size_align(len, 1) {
        dealloc(ptr, layout);
    }
}

/// Pointer to static UTF-8 version string (`WASM_VERSION`).
#[no_mangle]
pub extern "C" fn blind_wasm_version_ptr() -> *const u8 {
    WASM_VERSION.as_ptr()
}

/// Byte length of static UTF-8 version string (`WASM_VERSION`).
#[no_mangle]
pub extern "C" fn blind_wasm_version_len() -> usize {
    WASM_VERSION.len()
}

/// Dispatch a UTF-8 JSON request stored at `[req_ptr..req_ptr + req_len)`.
///
/// Returns `((out_ptr as u64) << 32) | (out_len as u64)` pointing to a newly
/// allocated UTF-8 JSON response buffer that the caller must free via
/// `blind_wasm_dealloc(out_ptr, out_len)`.
///
/// # Safety
/// If `req_len > 0`, `req_ptr` must be valid for reads of `req_len` bytes.
#[no_mangle]
pub unsafe extern "C" fn blind_wasm_dispatch(req_ptr: *const u8, req_len: usize) -> u64 {
    let response = catch_unwind(AssertUnwindSafe(|| {
        if req_len > 0 && req_ptr.is_null() {
            return r#"{"ok":false,"error":"null request pointer"}"#.to_string();
        }
        let slice = if req_len == 0 {
            &[]
        } else {
            core::slice::from_raw_parts(req_ptr, req_len)
        };
        match core::str::from_utf8(slice) {
            Ok(req_str) => dispatch_json(req_str),
            Err(e) => serde_json::json!({
                "ok": false,
                "error": format!("invalid UTF-8 request: {e}"),
            })
            .to_string(),
        }
    }))
    .unwrap_or_else(|_| r#"{"ok":false,"error":"internal panic in blind_wasm_dispatch"}"#.into());

    let bytes = response.as_bytes();
    let out_len = bytes.len();
    let out_ptr = blind_wasm_alloc(out_len);
    if out_ptr.is_null() && out_len > 0 {
        return 0;
    }
    if out_len > 0 {
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), out_ptr, out_len);
    }
    ((out_ptr as usize as u64) << 32) | (out_len as u64)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    fn call(req: Value) -> Value {
        let raw = dispatch_json(&req.to_string());
        let val: Value = serde_json::from_str(&raw).expect("valid JSON response");
        assert_eq!(val["ok"], true, "dispatch failed: {raw}");
        val["report"].clone()
    }

    #[test]
    fn abi_alloc_dealloc_and_version_work() {
        let ptr = blind_wasm_alloc(64);
        assert!(!ptr.is_null());
        unsafe {
            core::ptr::write_bytes(ptr, 0xAB, 64);
            blind_wasm_dealloc(ptr, 64);
        }
        let ver_bytes = unsafe {
            core::slice::from_raw_parts(blind_wasm_version_ptr(), blind_wasm_version_len())
        };
        assert_eq!(core::str::from_utf8(ver_bytes).unwrap(), WASM_VERSION);
    }

    #[test]
    fn dispatch_health_and_errors() {
        let rep = call(json!({ "action": "health" }));
        assert_eq!(rep["version"], WASM_VERSION);
        assert_eq!(rep["actions"].as_array().unwrap().len(), 19);

        let err: Value = serde_json::from_str(&dispatch_json("{bad")).unwrap();
        assert_eq!(err["ok"], false);
        let unknown: Value = serde_json::from_str(&dispatch_json(r#"{"action":"nope"}"#)).unwrap();
        assert_eq!(unknown["ok"], false);
    }

    #[test]
    fn dispatch_table_window_and_cell() {
        let win = call(json!({
            "action": "table_window",
            "p0": "1",
            "rows": 4,
            "s0": "1",
            "cols": 8,
            "coord": "godel",
            "mode": "fate",
            "limits": "l0",
        }));
        assert_eq!(win["rows"], 4);
        assert_eq!(win["cols"], 8);
        assert_eq!(win["codes"].as_array().unwrap().len(), 32);

        let cell = call(json!({
            "action": "table_cell",
            "pid": "7",
            "s": "6",
            "coord": "godel",
            "mode": "fate",
            "limits": "canonical",
        }));
        assert_eq!(cell["pid"], "7");
        assert_eq!(cell["width"], 2);
    }

    #[test]
    fn dispatch_phase_atlas_and_classify() {
        let atlas = call(json!({
            "action": "phase_atlas",
            "pid": "1771",
            "stop_variable": 0,
            "limits": "l0",
        }));
        assert!(atlas["region_count"].as_u64().unwrap() >= 1);

        let cls = call(json!({
            "action": "phase_atlas_classify",
            "pid": "1771",
            "state": [5, 3, 2],
            "stop_variable": 0,
            "limits": "l0",
        }));
        assert!(cls["phase"].is_string());
    }

    #[test]
    fn dispatch_past_age_10_pow_18() {
        let age = call(json!({
            "action": "past_age",
            "pid": "6399",
            "state": ["3", "1000000000000000000", "0"],
            "limits": "l0",
            "max_steps": 64,
        }));
        assert_eq!(age["kind"], "ExactFinite");
        assert!(age["age"].as_str().unwrap().len() >= 18);
    }

    #[test]
    fn dispatch_inverse_hier_multiplication_without_k1() {
        let res = call(json!({
            "action": "inverse_hier",
            "p0": 1,
            "count": 2048,
            "max_timer": 32,
            "allow_guarded": false,
            "pairs": [
                [[2, 3, 0, 0], [0, 3, 6, null]],
                [[4, 5, 0, 0], [0, 5, 20, null]],
                [[3, 7, 1, 0], [0, 7, 22, null]]
            ]
        }));
        assert_eq!(res["found"], true);
        assert!(res["pid"].is_string());
        assert_eq!(res["verified_pairs"], 3);
    }

    #[test]
    fn dispatch_reduce_l1_compile_tipl_and_prime_sieve() {
        let red = call(json!({
            "action": "reduce_l1",
            "pid": "19",
            "limits": "canonical",
            "lean4": false,
        }));
        assert_eq!(red["regime"], "IdempotentPreGuard");
        assert_eq!(red["extra_vars"], 0);

        let compiled = call(json!({
            "action": "compile_tipl",
            "source": "CALL (0) { (1) -> () }",
            "limits": "canonical",
            "reduce_l1": true,
        }));
        assert_eq!(compiled["pid"], "19");
        assert_eq!(compiled["l1_reduction"]["regime"], "IdempotentPreGuard");

        let sieve = call(json!({
            "action": "prime_sieve",
            "pid": "1771",
            "limits": "l0",
        }));
        assert_eq!(sieve["pid"], "1771");
        assert!(sieve["class"].is_string());
        assert_eq!(sieve["strict_hash"].as_str().unwrap().len(), 32);
    }

    #[test]
    fn dispatch_macro_pyramid_and_query_programs() {
        let pyr = call(json!({
            "action": "macro_pyramid",
            "p0": 1,
            "total_span": 10000,
            "num_tiles": 16,
            "sample_per_tile": 64,
            "include_phase_sample": true,
        }));
        assert_eq!(pyr["p0"], "1");
        assert_eq!(pyr["total_span"], "10000");
        assert_eq!(pyr["num_tiles"], 16);
        assert_eq!(pyr["total_scanned"], "10000");
        assert_eq!(pyr["total_primes"], "176");
        assert_eq!(pyr["tiles"].as_array().unwrap().len(), 16);

        let qry = call(json!({
            "action": "query_programs",
            "start": 6000,
            "count": 2000,
            "prime_only": true,
            "require_age_tube": true,
            "limit": 16,
        }));
        assert_eq!(qry["scanned"], "2000");
        let hit_pids: Vec<u64> = qry["hits"]
            .as_array()
            .unwrap()
            .iter()
            .map(|h| h["pid"].as_str().unwrap().parse::<u64>().unwrap())
            .collect();
        assert!(
            hit_pids.contains(&6399),
            "expected PID 6399 in {hit_pids:?}"
        );
        assert!(
            hit_pids.contains(&7303),
            "expected PID 7303 in {hit_pids:?}"
        );
        assert!(
            hit_pids.contains(&7627),
            "expected PID 7627 in {hit_pids:?}"
        );
    }

    #[test]
    fn dispatch_genealogy() {
        let gen = call(json!({
            "action": "genealogy",
            "pid": "6399",
            "state": ["3", "1000000000000000000", "0"],
            "stop_variable": 0,
            "limits": "l0",
            "past_depth": 4,
            "max_past_nodes": 32,
            "future_steps": 8,
        }));
        assert_eq!(gen["pid"], "6399");
        assert_eq!(gen["age_kind"], "ExactFinite");
        assert_eq!(gen["exact_age"], "333333333333333334");
        assert_eq!(gen["primordial"], json!(["2", "0", "1"]));
        assert_eq!(gen["phase"], "Diverges");
        assert_eq!(gen["proven_never"], true);
    }

    #[test]
    fn dispatch_universal_cts() {
        let cts = call(json!({
            "action": "universal_cts",
            "lean4": false,
            "productions": ["0", ""],
            "init_bits": "1",
            "max_steps": 50000,
        }));
        assert_eq!(cts["pid_bits"], 785);
        assert_eq!(cts["width"], 38);
        assert_eq!(cts["ops_count"], 52);
        assert_eq!(cts["guard_count"], 0);
        assert_eq!(cts["num_regs"], 6);
        assert_eq!(cts["num_states"], 25);
        assert!(cts["lean4"].is_null());
        assert_eq!(cts["eval"]["halted"], true);
        assert_eq!(cts["eval"]["ref_halted"], true);
        assert_eq!(cts["eval"]["exact_match"], true);
        assert_eq!(cts["eval"]["final_d"], "0");
        assert_eq!(cts["eval"]["final_m"], "0");
    }

    #[test]
    fn dispatch_universal_bct_and_l1_phase_atlas() {
        let bct = call(json!({
            "action": "universal_bct",
            "lean4": false,
            "one_op_bound_lean4": true,
            "prog_bits": "101100",
            "init_data": "10",
            "max_steps": 50,
        }));
        assert_eq!(bct["pid_bits"], 340);
        assert_eq!(bct["width"], 12);
        assert_eq!(bct["ops_count"], 24);
        assert_eq!(bct["guard_count"], 29);
        assert!(bct["lean4"].is_null());
        assert!(bct["one_op_bound_lean4"]
            .as_str()
            .unwrap()
            .contains("one_op_l0_idempotent"));
        assert_eq!(bct["eval"]["halted"], true);
        assert_eq!(bct["eval"]["ref_halted"], true);
        assert_eq!(bct["eval"]["pool_agreed"], true);
        assert_eq!(bct["eval"]["exact_match"], true);

        let l1_atlas = call(json!({
            "action": "phase_atlas",
            "pid": "107",
            "stop_variable": 0,
            "limits": "canonical",
        }));
        assert!(l1_atlas["region_count"].as_u64().unwrap() >= 1);
        assert_eq!(l1_atlas["open_density"]["num"], "0");

        let l1_cls = call(json!({
            "action": "phase_atlas_classify",
            "pid": "107",
            "state": [3, 2, 1],
            "stop_variable": 0,
            "limits": "canonical",
        }));
        assert!(l1_cls["phase"].is_string());
    }

    #[test]
    fn dispatch_v270_rc2cm_catalog_and_k2_theorem() {
        let rc = call(json!({
            "action": "universal_rc2cm",
            "variant": "d0",
            "lean4": false,
            "program": [["jzdec", 1, 2, 1], ["inc", 0, 0], "halt"],
            "init_c1": 4,
            "init_c2": 6,
            "max_steps": 100,
        }));
        assert_eq!(rc["pid_bits"], 254);
        assert_eq!(rc["canonical_pid_bits"], 281);
        assert_eq!(rc["eval"]["halted"], true);
        assert_eq!(rc["eval"]["batch_agreed"], true);
        assert_eq!(rc["eval"]["exact_match"], true);
        assert_eq!(rc["eval"]["final_c1"], "10");

        let lean = call(json!({
            "action": "universal_rc2cm_lean4",
            "variant": "canon",
        }));
        assert!(lean["lean4"]
            .as_str()
            .unwrap()
            .contains("rc2cm_canon_step_simulates"));

        let cat = call(json!({ "action": "champion_catalog" }));
        assert_eq!(cat.as_array().unwrap().len(), 13);

        let k2 = call(json!({ "action": "two_op_decidable_lean4" }));
        assert_eq!(k2["total_primes"], 771);
        assert!(k2["lean4"]
            .as_str()
            .unwrap()
            .contains("all_771_k2_primes_decidable"));
    }

    #[test]
    fn wasm_64bit_pids_serialized_as_strings_and_bad_arity_rejected() {
        let start = (1u64 << 53) + 1;
        let q_raw = dispatch_json(
            &json!({
                "action": "query_programs",
                "start": start.to_string(),
                "count": 1000,
                "prime_only": true,
                "zero_test_only": true,
                "limit": 4
            })
            .to_string(),
        );
        let q_val: Value = serde_json::from_str(&q_raw).unwrap();
        assert_eq!(q_val["ok"], Value::Bool(true));
        assert_eq!(q_val["report"]["start"], Value::String(start.to_string()));
        for hit in q_val["report"]["hits"].as_array().unwrap() {
            assert!(
                hit["pid"].is_string(),
                "WASM hit.pid must be a decimal string"
            );
        }

        let p_raw = dispatch_json(
            &json!({
                "action": "macro_pyramid",
                "p0": u64::MAX.to_string(),
                "total_span": 1,
                "num_tiles": 1
            })
            .to_string(),
        );
        let p_val: Value = serde_json::from_str(&p_raw).unwrap();
        assert_eq!(p_val["ok"], Value::Bool(true));
        let tile = &p_val["report"]["tiles"][0];
        assert_eq!(tile["start_pid"], Value::String(u64::MAX.to_string()));
        assert_eq!(
            tile["end_pid"],
            Value::String((u128::from(u64::MAX) + 1).to_string())
        );

        // Arity > 2 in ops must be rejected, never silently truncated.
        let bad_raw = dispatch_json(
            &json!({
                "action": "past_age",
                "program": [[[0, 1, 2], [], [3]]],
                "state": [0, 0, 0, 0]
            })
            .to_string(),
        );
        let bad_val: Value = serde_json::from_str(&bad_raw).unwrap();
        assert_eq!(bad_val["ok"], Value::Bool(false));
    }
}
