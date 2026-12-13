//! `DiskStore v5` SQLite persistence C ABI surface (`PrimeAtlas`, `PhaseAtlas`, `Quotient`).

use core::ffi::c_char;
use std::path::Path;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::build_phase_atlas as core_build_phase_atlas;
use blind_core::Pool;
use blind_dispatch::parse::{
    hex16, parse_limits_str, parse_limits_val, parse_pid_val, parse_region_val, parse_u128_val,
};
use blind_dispatch::phase_atlas::phase_atlas_to_compact_json;
use blind_dispatch::prime::{prime_atlas_to_json, PrimeAtlasProfile};
use blind_store::{behavioral_hash_ir, parse_hash16_hex, DiskStore, PrimeAtlas, QuotientRecord};
use serde_json::{json, Value};

use crate::dispatch_cstr_report;

fn limits_to_tag(lim: &Limits) -> u8 {
    if *lim == Limits::default() {
        0
    } else if *lim == Limits::l0() {
        1
    } else if *lim == Limits::d0() {
        2
    } else {
        3
    }
}

fn parse_atlas_args(req: &Value) -> Result<(u128, u64, Limits, &'static str), String> {
    let p0 = match req.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_val(v, "p0")?,
    };
    let count = match req.get("count") {
        None | Some(Value::Null) => 10_000u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?,
    };
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    let lim_raw = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
    let (lim, lim_str) = parse_limits_str(lim_raw)?;
    Ok((p0, count, lim, lim_str))
}

/// Build and persist a `PrimeAtlas` into `DiskStore v5` slot `114`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_save_prime_atlas_disk_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_save_prime_atlas_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let (p0, count, lim, lim_str) = parse_atlas_args(req)?;
        let atlas = PrimeAtlas::build_range(p0, count, lim_str);
        let mut store = DiskStore::open(db_path).map_err(|e| e.to_string())?;
        let bytes = store
            .save_prime_atlas(&lim, &Nat::from_u128(p0), count, &atlas)
            .map_err(|e| e.to_string())?;
        Ok(json!({
            "saved": true,
            "bytes_written": bytes,
            "p0": p0.to_string(),
            "count": count,
            "limits": lim_str,
            "entry_count": atlas.len(),
        }))
    })
}

/// Load a persisted `PrimeAtlas` from `DiskStore v5` slot `114`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_load_prime_atlas_disk_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_load_prime_atlas_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let (p0, count, lim, _) = parse_atlas_args(req)?;
        if !Path::new(db_path).exists() {
            return Ok(Value::Null);
        }
        let store = DiskStore::open_readonly(db_path).map_err(|e| e.to_string())?;
        let opt = store
            .load_prime_atlas(&lim, &Nat::from_u128(p0), count)
            .map_err(|e| e.to_string())?;
        Ok(match opt {
            None => Value::Null,
            Some(atlas) => prime_atlas_to_json(&atlas, p0, count, PrimeAtlasProfile::ffi()),
        })
    })
}

/// Build and persist a typed `PhaseAtlas` into `DiskStore v5` slot `111`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_save_phase_atlas_disk_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_save_phase_atlas_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let prog_v = req
            .get("pid")
            .or_else(|| req.get("program"))
            .ok_or_else(|| "missing required field 'pid'".to_string())?;
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
        let (ir, width, _) = parse_region_val(prog_v, None, &lim)?;
        if width == 0 || stop_var >= width {
            return Err(format!(
                "stop_variable {stop_var} out of range for width {width}"
            ));
        }
        let Some(atlas) = ir
            .flat_ops()
            .and_then(|ops| core_build_phase_atlas(ops, width, stop_var))
        else {
            return Ok(json!({
                "saved": false,
                "bytes_written": 0usize,
                "ir_hash": ir.ir_hash.to_hex(),
                "stop_variable": stop_var,
                "width": width,
                "region_count": 0usize,
            }));
        };
        let mut store = DiskStore::open(db_path).map_err(|e| e.to_string())?;
        let bytes = store
            .save_phase_atlas_typed(&ir.ir_hash, &atlas)
            .map_err(|e| e.to_string())?;
        Ok(json!({
            "saved": true,
            "bytes_written": bytes,
            "ir_hash": ir.ir_hash.to_hex(),
            "stop_variable": stop_var,
            "width": atlas.width,
            "region_count": atlas.regions.len(),
        }))
    })
}

/// Load a persisted typed `PhaseAtlas` from `DiskStore v5` slot `111`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_load_phase_atlas_disk_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_load_phase_atlas_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let prog_v = req
            .get("pid")
            .or_else(|| req.get("program"))
            .ok_or_else(|| "missing required field 'pid'".to_string())?;
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
        let (ir, width, _) = parse_region_val(prog_v, None, &lim)?;
        if width == 0 || stop_var >= width {
            return Err(format!(
                "stop_variable {stop_var} out of range for width {width}"
            ));
        }
        if !Path::new(db_path).exists() {
            return Ok(Value::Null);
        }
        let store = DiskStore::open_readonly(db_path).map_err(|e| e.to_string())?;
        let opt = store
            .load_phase_atlas_typed(&ir.ir_hash, stop_var as u32)
            .map_err(|e| e.to_string())?;
        Ok(match opt {
            None => Value::Null,
            Some(atlas) => phase_atlas_to_compact_json(&atlas, None, None),
        })
    })
}

/// Compute and persist a behavioral quotient record into `DiskStore v5` slots `112` & `113`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_save_quotient_disk_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_save_quotient_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let pid_v = req
            .get("pid")
            .ok_or_else(|| "missing required field 'pid'".to_string())?;
        let pid = parse_pid_val(pid_v)?;
        let lim = parse_limits_val(req.get("limits"), Limits::default())?;
        let mut pool = Pool::default();
        let ir = pool.analyze(&pid, &lim, None).map_err(|e| e.to_string())?;
        let bhash = behavioral_hash_ir(&mut pool, &ir).map_err(|e| e.to_string())?;
        let rec = QuotientRecord {
            behavioral_hash: bhash,
            level: 1,
            width: ir.width as u32,
            pid_dec: pid.to_decimal_string(),
            limits_tag: limits_to_tag(&lim),
        };
        let mut store = DiskStore::open(db_path).map_err(|e| e.to_string())?;
        let bytes = store
            .save_quotient(&ir.ir_hash, &rec)
            .map_err(|e| e.to_string())?;
        Ok(json!({
            "saved": true,
            "bytes_written": bytes,
            "ir_hash": ir.ir_hash.to_hex(),
            "behavioral_hash": hex16(&bhash),
            "pid": rec.pid_dec,
            "width": rec.width,
            "level": rec.level,
            "limits_tag": rec.limits_tag,
        }))
    })
}

/// Lookup all `QuotientRecord`s sharing `behavioral_hash_hex` from `DiskStore v5` slot `113`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_lookup_quotient_disk_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_lookup_quotient_disk_json", |req| {
        let db_path = req
            .get("db_path")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'db_path'".to_string())?;
        let hex_s = req
            .get("behavioral_hash_hex")
            .or_else(|| req.get("behavioral_hash"))
            .and_then(Value::as_str)
            .ok_or_else(|| "missing required string field 'behavioral_hash_hex'".to_string())?;
        let bhash = parse_hash16_hex(hex_s).map_err(|e| e.to_string())?;
        if !Path::new(db_path).exists() {
            return Ok(json!([]));
        }
        let store = DiskStore::open_readonly(db_path).map_err(|e| e.to_string())?;
        let recs = store
            .lookup_quotient_by_hash(bhash)
            .map_err(|e| e.to_string())?;
        let report: Vec<Value> = recs
            .into_iter()
            .map(|r| {
                json!({
                    "behavioral_hash": hex16(&r.behavioral_hash),
                    "level": r.level,
                    "width": r.width,
                    "pid": r.pid_dec,
                    "limits_tag": r.limits_tag,
                })
            })
            .collect();
        Ok(Value::Array(report))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::past_ffi::{
        blind_build_phase_atlas_json, blind_past_age_json, blind_phase_atlas_classify_json,
    };
    use crate::table_ffi::blind_render_table_window_json;
    use core::ffi::CStr;
    use std::ffi::CString;
    use std::time::{SystemTime, UNIX_EPOCH};

    unsafe fn call_json(f: unsafe extern "C" fn(*const c_char) -> *mut c_char, q: Value) -> Value {
        let c = CString::new(q.to_string()).unwrap();
        let ptr = f(c.as_ptr());
        assert!(!ptr.is_null());
        let s = CStr::from_ptr(ptr).to_str().unwrap().to_string();
        crate::blind_free_cstr(ptr);
        let parsed: Value = serde_json::from_str(&s).unwrap();
        assert_eq!(parsed["ok"], true, "FFI call failed: {parsed}");
        parsed["report"].clone()
    }

    #[test]
    fn ffi_v230_age_phase_atlas_and_disk_roundtrips() {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let db_path = std::env::temp_dir().join(format!("blind_ffi_v230_{stamp}.sqlite"));
        let db_s = db_path.to_str().unwrap();

        unsafe {
            let age = call_json(
                blind_past_age_json,
                json!({"pid": "6399", "state": ["3", "1000000000000000000", "0"], "limits": "l0"}),
            );
            assert_eq!(age["kind"], "ExactFinite");
            assert_eq!(age["age"], "333333333333333334");

            let pa = call_json(
                blind_build_phase_atlas_json,
                json!({"pid": [[[0, 1], [], [2]]], "stop_variable": 0, "limits": "l0", "lean4": true, "smt2": true}),
            );
            assert!(pa["region_count"].as_u64().unwrap() >= 1);
            assert!(pa["lean4"].is_array());
            assert!(pa["smt2"].is_array());
            assert_eq!(pa["halt_density"], json!({"num": "1", "den": "2"}));
            assert_eq!(pa["cycle_density"], json!({"num": "1", "den": "2"}));

            let cls = call_json(
                blind_phase_atlas_classify_json,
                json!({"pid": [[[0, 1], [], [2]]], "state": ["7", "3", "1"], "stop_variable": 0, "limits": "l0"}),
            );
            assert_eq!(cls["proven_never"], true);
            assert_eq!(cls["phase"], "Periodic");

            let saved_pa = call_json(
                blind_save_phase_atlas_disk_json,
                json!({"db_path": db_s, "pid": "1771", "stop_variable": 0, "limits": "l0"}),
            );
            assert_eq!(saved_pa["saved"], true);
            let loaded_pa = call_json(
                blind_load_phase_atlas_disk_json,
                json!({"db_path": db_s, "pid": "1771", "stop_variable": 0, "limits": "l0"}),
            );
            assert_eq!(loaded_pa["region_count"], saved_pa["region_count"]);

            let saved_pr = call_json(
                blind_save_prime_atlas_disk_json,
                json!({"db_path": db_s, "p0": "1", "count": 200, "limits": "l0"}),
            );
            assert_eq!(saved_pr["saved"], true);
            let loaded_pr = call_json(
                blind_load_prime_atlas_disk_json,
                json!({"db_path": db_s, "p0": "1", "count": 200, "limits": "l0"}),
            );
            assert_eq!(loaded_pr["entry_count"], saved_pr["entry_count"]);

            let saved_q = call_json(
                blind_save_quotient_disk_json,
                json!({"db_path": db_s, "pid": "7", "limits": "canonical"}),
            );
            let bh = saved_q["behavioral_hash"].as_str().unwrap();
            let hits = call_json(
                blind_lookup_quotient_disk_json,
                json!({"db_path": db_s, "behavioral_hash_hex": bh}),
            );
            assert_eq!(hits.as_array().unwrap().len(), 1);
            assert_eq!(hits[0]["pid"], "7");

            let win = call_json(
                blind_render_table_window_json,
                json!({"p0": "1", "s0": "1", "rows": 4, "cols": 4, "coord": "godel", "mode": "age", "limits": "l0"}),
            );
            assert_eq!(win["mode"], "age");
            assert_eq!(win["stats"]["age_counts"].as_array().unwrap().len(), 5);
        }

        for ext in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{ext}", db_path.display()));
        }
    }
}
