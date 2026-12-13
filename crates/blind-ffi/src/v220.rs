//! Wave 67-68 (Blind v2.2.0) C ABI FFI helpers:
//! - `blind_pool_shrink_to_fit`: reclaim unused hash-table capacity inside a `BlindPool`
//! - `blind_render_table_window_b64_json`: compact base64 binary path for `render_table_window(..., as_bytes=True)`

use blind_table::render_table_window as table_render_window;
use core::ffi::{c_char, c_int};
use serde_json::json;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::v200::{parse_table_window_request, table_coord_label, table_limits_label};
use crate::{err_json, read_cstr, to_c_string, BlindPool};

const B64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn encode_base64(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = if chunk.len() > 1 {
            u32::from(chunk[1])
        } else {
            0
        };
        let b2 = if chunk.len() > 2 {
            u32::from(chunk[2])
        } else {
            0
        };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64_TABLE[((n >> 18) & 0x3f) as usize] as char);
        out.push(B64_TABLE[((n >> 12) & 0x3f) as usize] as char);
        out.push(if chunk.len() > 1 {
            B64_TABLE[((n >> 6) & 0x3f) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            B64_TABLE[(n & 0x3f) as usize] as char
        } else {
            '='
        });
    }
    out
}

/// Reclaim unused hash-table capacity inside an existing `BlindPool`.
///
/// Returns `0` on success, `-1` on null pointer or panic.
///
/// # Safety
/// `pool` must be a valid pointer returned by `blind_pool_new` (or null).
#[no_mangle]
pub unsafe extern "C" fn blind_pool_shrink_to_fit(pool: *mut BlindPool) -> c_int {
    catch_unwind(AssertUnwindSafe(|| {
        if pool.is_null() {
            return -1;
        }
        let bp = &mut *pool;
        bp.pool.shrink_to_fit();
        bp.programs.prune_and_shrink(&bp.pool);
        0
    }))
    .unwrap_or(-1)
}

/// Increment the live-handle refcount for `program_id` in `pool`.
///
/// # Safety
/// `pool` must be a valid pointer returned by `blind_pool_new` (or null).
#[no_mangle]
pub unsafe extern "C" fn blind_pool_acquire_program(pool: *mut BlindPool, program_id: u64) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if !pool.is_null() {
            (&mut *pool).programs.acquire(program_id);
        }
    }));
}

/// Decrement the live-handle refcount for `program_id` in `pool`.
///
/// # Safety
/// `pool` must be a valid pointer returned by `blind_pool_new` (or null).
#[no_mangle]
pub unsafe extern "C" fn blind_pool_release_program(pool: *mut BlindPool, program_id: u64) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if !pool.is_null() {
            (&mut *pool).programs.release(program_id);
        }
    }));
}

/// Render an exact 2D window of La Gran Tabla returning compact base64-encoded `codes_b64`
/// and `magnitudes_b64` bytes (zero JSON integer-array overhead for `as_bytes=True`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_render_table_window_b64_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let (query, mode_name, horizon, morton_width) = match parse_table_window_request(raw) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let p0 = query.p0.clone();
        let s0 = query.s0.clone();
        let prime_only = query.prime_only;
        let res = match table_render_window(&query) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        let report = json!({
            "p0": p0,
            "s0": s0,
            "rows": res.rows,
            "cols": res.cols,
            "coord": table_coord_label(res.coord),
            "mode": mode_name,
            "horizon": horizon,
            "limits": table_limits_label(res.limits),
            "prime_only": prime_only,
            "morton_width": morton_width,
            "pids": res.pids,
            "codes_b64": encode_base64(&res.codes),
            "magnitudes_b64": encode_base64(&res.magnitudes),
            "stats": res.stats,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_render_table_window_b64_json"))
}
