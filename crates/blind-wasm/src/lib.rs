//! Zero-dependency `cdylib` WebAssembly linear-memory ABI for Blind v2.4.0.
//!
//! Exports 5 raw C ABI symbols (`blind_wasm_alloc`, `blind_wasm_dealloc`,
//! `blind_wasm_version_ptr`, `blind_wasm_version_len`, `blind_wasm_dispatch`)
//! with zero `wasm-bindgen` and zero JS build tooling.

pub mod dispatch;

use std::alloc::{alloc, dealloc, Layout};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub use dispatch::{dispatch_json, WASM_VERSION};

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
        let ver_bytes =
            unsafe { core::slice::from_raw_parts(blind_wasm_version_ptr(), blind_wasm_version_len()) };
        assert_eq!(core::str::from_utf8(ver_bytes).unwrap(), WASM_VERSION);
    }

    #[test]
    fn dispatch_health_and_errors() {
        let rep = call(json!({ "action": "health" }));
        assert_eq!(rep["version"], WASM_VERSION);
        assert!(rep["actions"].as_array().unwrap().len() >= 10);

        let err: Value = serde_json::from_str(&dispatch_json("{bad")).unwrap();
        assert_eq!(err["ok"], false);
        let unknown: Value =
            serde_json::from_str(&dispatch_json(r#"{"action":"nope"}"#)).unwrap();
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
        // Multiplication a * b with NO k = 1 pair and wildcard scratch coordinate!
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
}
