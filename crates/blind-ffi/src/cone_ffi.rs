//! `blind-cone` stateless (delegated to `blind-dispatch`), stateful `BlindPathCone`,
//! and `prune_cone_dead_ops` C ABI FFI.

use blind_cone::{PathCone as RustPathCone, PathConstraint};
use blind_dispatch::cone::{
    cone_path_is_feasible_report, cone_prune_dead_ops_report, cone_query_sign_possibilities_report,
    cone_resolve_delta_sign_batch_report, cone_resolve_delta_sign_report, parse_branch_val,
    parse_path_val, DeltaVec,
};
use blind_dispatch::parse::{parse_i128_vec, parse_req_object};
use core::ffi::c_char;
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{dispatch_cstr_report, dispatch_report, err_json, read_cstr, to_c_string};

/// Opaque heap-allocated `blind_cone::PathCone` handle for `ctypes` parity.
pub struct BlindPathCone(RustPathCone);

/// Stateless `resolve_delta_sign` over JSON `{delta, path, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_resolve_delta_sign_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_cone_resolve_delta_sign_json",
        cone_resolve_delta_sign_report,
    )
}

/// Batch `resolve_delta_sign_batch` over JSON `{queries, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_resolve_delta_sign_batch_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_cone_resolve_delta_sign_batch_json",
        cone_resolve_delta_sign_batch_report,
    )
}

/// Exact `query_sign_possibilities` over JSON `{delta, path, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_query_sign_possibilities_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_cone_query_sign_possibilities_json",
        cone_query_sign_possibilities_report,
    )
}

/// Exact `path_is_feasible` over JSON `{dim, path, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_path_is_feasible_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_cone_path_is_feasible_json",
        cone_path_is_feasible_report,
    )
}

/// Exact `N^W`-equivalent homogeneous-cone Pass-1 + Post-Pass-1 dead-op pruning over JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_prune_dead_ops_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_cone_prune_dead_ops_json", |req| {
        cone_prune_dead_ops_report(req, false)
    })
}

/// Allocate a strictly positive orthant `BlindPathCone`.
#[no_mangle]
pub extern "C" fn blind_path_cone_positive_orthant(
    dim: usize,
    max_rays: usize,
) -> *mut BlindPathCone {
    catch_unwind(AssertUnwindSafe(|| {
        Box::into_raw(Box::new(BlindPathCone(
            RustPathCone::positive_orthant_with_max_rays(dim, max_rays),
        )))
    }))
    .unwrap_or(core::ptr::null_mut())
}

/// Allocate an empty `BlindPathCone`.
#[no_mangle]
pub extern "C" fn blind_path_cone_empty(dim: usize) -> *mut BlindPathCone {
    catch_unwind(AssertUnwindSafe(|| {
        Box::into_raw(Box::new(BlindPathCone(RustPathCone::empty_cone(dim))))
    }))
    .unwrap_or(core::ptr::null_mut())
}

/// Free a `BlindPathCone` handle.
///
/// # Safety
/// `ptr` must be null or a pointer returned by a `blind_path_cone_*` constructor.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_free(ptr: *mut BlindPathCone) {
    if !ptr.is_null() {
        drop(Box::from_raw(ptr));
    }
}

/// Return `{dim, is_empty, num_rays}` for a `BlindPathCone`.
///
/// # Safety
/// `ptr` must be a valid non-null `BlindPathCone` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_info_json(ptr: *const BlindPathCone) -> *mut c_char {
    dispatch_report("blind_path_cone_info_json", || {
        if ptr.is_null() {
            return Err("null PathCone handle".to_string());
        }
        let c = &(*ptr).0;
        Ok(json!({
            "dim": c.dim(),
            "is_empty": c.is_empty(),
            "num_rays": c.num_rays(),
        }))
    })
}

/// Query `(can_lt, can_eq, can_gt)` for `delta` on `BlindPathCone`.
///
/// # Safety
/// `ptr` must be valid; `delta_json` must be a NUL-terminated JSON array string.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_query_sign_json(
    ptr: *const BlindPathCone,
    delta_json: *const c_char,
) -> *mut c_char {
    dispatch_report("blind_path_cone_query_sign_json", || {
        if ptr.is_null() {
            return Err("null PathCone handle".to_string());
        }
        let c = &(*ptr).0;
        let raw = read_cstr(delta_json)?;
        let v: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
        let d = parse_i128_vec(&v, "delta")?;
        if d.len() != c.dim() {
            return Err(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                c.dim()
            ));
        }
        let (lt, eq, gt) = c.query_sign(&d).as_tuple();
        Ok(json!([lt, eq, gt]))
    })
}

/// Intersect `BlindPathCone` with `{delta, branch}`, writing new handle to `out_handle`.
///
/// # Safety
/// `ptr` and `out_handle` must be valid pointers; `query_json` must be NUL-terminated UTF-8 JSON.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_intersect_json(
    ptr: *const BlindPathCone,
    query_json: *const c_char,
    out_handle: *mut *mut BlindPathCone,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() || out_handle.is_null() {
            return err_json("null PathCone pointer");
        }
        *out_handle = core::ptr::null_mut();
        let c = &(*ptr).0;
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req = match parse_req_object(raw) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(dv) = req.get("delta") else {
            return err_json("missing required field 'delta'");
        };
        let d = match parse_i128_vec(dv, "delta") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if d.len() != c.dim() {
            return err_json(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                c.dim()
            ));
        }
        let Some(bv) = req.get("branch") else {
            return err_json("missing required field 'branch'");
        };
        let b = match parse_branch_val(bv) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        *out_handle = Box::into_raw(Box::new(BlindPathCone(c.intersect(&d, b))));
        to_c_string(json!({ "ok": true }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_intersect_json"))
}

/// Intersect `BlindPathCone` with a JSON `path` array, writing new handle to `out_handle`.
///
/// # Safety
/// `ptr` and `out_handle` must be valid pointers; `path_json` must be NUL-terminated UTF-8 JSON.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_intersect_path_json(
    ptr: *const BlindPathCone,
    path_json: *const c_char,
    out_handle: *mut *mut BlindPathCone,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() || out_handle.is_null() {
            return err_json("null PathCone pointer");
        }
        *out_handle = core::ptr::null_mut();
        let c = &(*ptr).0;
        let raw = match read_cstr(path_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let v: Value = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let stored = match parse_path_val(&v, c.dim()) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
            .iter()
            .map(|(d, b)| PathConstraint::new(d.as_slice(), *b))
            .collect();
        *out_handle = Box::into_raw(Box::new(BlindPathCone(c.intersect_path(&pcs))));
        to_c_string(json!({ "ok": true }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_intersect_path_json"))
}

/// Ternary-split `BlindPathCone` along `delta`, writing `(lt, eq, gt)` handles.
///
/// # Safety
/// All output pointers and `ptr` must be valid; `delta_json` must be NUL-terminated UTF-8 JSON.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_split_ternary_json(
    ptr: *const BlindPathCone,
    delta_json: *const c_char,
    out_lt: *mut *mut BlindPathCone,
    out_eq: *mut *mut BlindPathCone,
    out_gt: *mut *mut BlindPathCone,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() || out_lt.is_null() || out_eq.is_null() || out_gt.is_null() {
            return err_json("null PathCone pointer");
        }
        *out_lt = core::ptr::null_mut();
        *out_eq = core::ptr::null_mut();
        *out_gt = core::ptr::null_mut();
        let c = &(*ptr).0;
        let raw = match read_cstr(delta_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let v: Value = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let d = match parse_i128_vec(&v, "delta") {
            Ok(d) => d,
            Err(e) => return err_json(e),
        };
        if d.len() != c.dim() {
            return err_json(format!(
                "delta dimension {} does not match cone dimension {}",
                d.len(),
                c.dim()
            ));
        }
        let (lt, eq, gt) = c.split_ternary(&d);
        *out_lt = Box::into_raw(Box::new(BlindPathCone(lt)));
        *out_eq = Box::into_raw(Box::new(BlindPathCone(eq)));
        *out_gt = Box::into_raw(Box::new(BlindPathCone(gt)));
        to_c_string(json!({ "ok": true }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_split_ternary_json"))
}

/// Return extreme rays as decimal-string arrays (or null if not ray-backed).
///
/// # Safety
/// `ptr` must be a valid non-null `BlindPathCone` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_rays_json(ptr: *const BlindPathCone) -> *mut c_char {
    dispatch_report("blind_path_cone_rays_json", || {
        if ptr.is_null() {
            return Err("null PathCone handle".to_string());
        }
        Ok(match (*ptr).0.rays_big() {
            Some(rays) => json!(rays
                .into_iter()
                .map(|r| r.into_iter().map(|x| x.to_string()).collect::<Vec<_>>())
                .collect::<Vec<_>>()),
            None => Value::Null,
        })
    })
}

/// Return exact linear image `M * C` rays as decimal-string arrays (or null if not ray-backed).
///
/// # Safety
/// `ptr` must be valid; `matrix_json` must be a NUL-terminated UTF-8 JSON 2D array string.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_linear_image_json(
    ptr: *const BlindPathCone,
    matrix_json: *const c_char,
) -> *mut c_char {
    dispatch_report("blind_path_cone_linear_image_json", || {
        if ptr.is_null() {
            return Err("null PathCone handle".to_string());
        }
        let c = &(*ptr).0;
        let raw = read_cstr(matrix_json)?;
        let v: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
        let arr = v
            .as_array()
            .ok_or_else(|| "matrix must be a 2D array".to_string())?;
        let mut rows: Vec<DeltaVec> = Vec::with_capacity(arr.len());
        for (i, r) in arr.iter().enumerate() {
            let row = parse_i128_vec(r, &format!("matrix[{i}]"))?;
            if row.len() != c.dim() {
                return Err(format!(
                    "matrix row {i} has length {}, expected cone dim {}",
                    row.len(),
                    c.dim()
                ));
            }
            rows.push(row);
        }
        let slices: SmallVec<[&[i128]; 16]> = rows.iter().map(|r| r.as_slice()).collect();
        Ok(match c.linear_image_rays(&slices) {
            Some(rays) => json!(rays
                .into_iter()
                .map(|r| r.into_iter().map(|x| x.to_string()).collect::<Vec<_>>())
                .collect::<Vec<_>>()),
            None => Value::Null,
        })
    })
}

/// Return a strictly interior primitive witness vector as decimal strings (or null if empty).
///
/// # Safety
/// `ptr` must be a valid non-null `BlindPathCone` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_interior_witness_json(
    ptr: *const BlindPathCone,
) -> *mut c_char {
    dispatch_report("blind_path_cone_interior_witness_json", || {
        if ptr.is_null() {
            return Err("null PathCone handle".to_string());
        }
        Ok(match (*ptr).0.interior_point_big() {
            Some(wit) => json!(wit.into_iter().map(|x| x.to_string()).collect::<Vec<_>>()),
            None => Value::Null,
        })
    })
}
