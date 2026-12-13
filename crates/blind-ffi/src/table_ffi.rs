//! Grand Table window (JSON + base64 binary), cell inspection, macro pyramid, and genealogy C ABI surface.

use blind_dispatch::table::{
    genealogy_report, macro_pyramid_report, parse_table_window_request, table_cell_report,
    table_coord_label, table_limits_label, table_window_report, GenealogyProfile,
    MacroPyramidProfile, TableCellProfile, TableWindowProfile,
};
use blind_table::render_table_window as table_render_window;
use core::ffi::c_char;
use serde_json::json;

use crate::dispatch_cstr_report;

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

/// Render an exact 2D window of La Gran Tabla from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_render_table_window_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_render_table_window_json", |req| {
        table_window_report(req, TableWindowProfile::ffi())
    })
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
    dispatch_cstr_report(query_json, "blind_render_table_window_b64_json", |req| {
        let parsed = parse_table_window_request(req, TableWindowProfile::ffi())?;
        let p0 = parsed.query.p0.clone();
        let s0 = parsed.query.s0.clone();
        let prime_only = parsed.query.prime_only;
        let res = table_render_window(&parsed.query)?;
        Ok(json!({
            "p0": p0,
            "s0": s0,
            "rows": res.rows,
            "cols": res.cols,
            "coord": table_coord_label(res.coord),
            "mode": parsed.mode_name,
            "horizon": parsed.horizon,
            "limits": table_limits_label(res.limits),
            "prime_only": prime_only,
            "morton_width": parsed.morton_width,
            "pids": res.pids,
            "codes_b64": encode_base64(&res.codes),
            "magnitudes_b64": encode_base64(&res.magnitudes),
            "stats": res.stats,
        }))
    })
}

/// Inspect a single cell `(pid, s)` of La Gran Tabla from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inspect_table_cell_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_inspect_table_cell_json", |req| {
        table_cell_report(req, TableCellProfile::enriched())
    })
}

/// Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_render_macro_pyramid_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_render_macro_pyramid_json", |req| {
        macro_pyramid_report(req, MacroPyramidProfile::ffi())
    })
}

/// Trace the unified past-age, phase-atlas, fate, and ancestor/future genealogy graph.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_trace_genealogy_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_trace_genealogy_json", |req| {
        genealogy_report(req, GenealogyProfile::unbounded())
    })
}
