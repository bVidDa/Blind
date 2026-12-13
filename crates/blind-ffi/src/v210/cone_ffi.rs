//! `blind-cone` stateless, stateful `BlindPathCone`, and `prune_cone_dead_ops` C ABI FFI.

use blind_cone::{
    path_is_feasible as rust_path_is_feasible,
    query_sign_possibilities as rust_query_sign_possibilities,
    resolve_delta_sign as rust_resolve_delta_sign, Branch, DeltaSign, PathCone as RustPathCone,
    PathConstraint, ResolveOptions, DEFAULT_MAX_RAYS,
};
use blind_ir::{
    prune_cone_dead_ops as ir_prune_cone_dead_ops,
    prune_cone_dead_ops_post_pass1 as ir_prune_cone_dead_ops_post_pass1,
};
use core::ffi::c_char;
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};

use super::{ops_to_json, parse_program_val, parse_req_obj};
use crate::{err_json, read_cstr, to_c_string};

type DeltaVec = SmallVec<[i128; 16]>;
type OwnedPath = Vec<(DeltaVec, Branch)>;

/// Opaque heap-allocated `blind_cone::PathCone` handle for `ctypes` parity.
pub struct BlindPathCone(RustPathCone);

fn parse_i128_val(v: &Value, ctx: &str) -> Result<i128, String> {
    match v {
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(i128::from(i))
            } else if let Some(u) = n.as_u64() {
                Ok(i128::from(u))
            } else {
                Err(format!("{ctx} must be an integer"))
            }
        }
        Value::String(s) => s
            .trim()
            .parse::<i128>()
            .map_err(|e| format!("invalid i128 for {ctx}: {e}")),
        _ => Err(format!("{ctx} must be an integer or decimal string")),
    }
}

fn parse_i128_vec(v: &Value, ctx: &str) -> Result<DeltaVec, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
    let mut out = SmallVec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        out.push(parse_i128_val(item, &format!("{ctx}[{i}]"))?);
    }
    Ok(out)
}

fn parse_branch_val(v: &Value) -> Result<Branch, String> {
    if let Some(u) = v.as_u64() {
        let code = u8::try_from(u)
            .map_err(|_| format!("branch must be 1 (LT), 2 (EQ), or 3 (GT), got {u}"))?;
        return Branch::from_u8(code)
            .ok_or_else(|| format!("branch must be 1 (LT), 2 (EQ), or 3 (GT), got {code}"));
    }
    if let Some(s) = v.as_str() {
        return match s {
            "lt" | "LT" | "<" => Ok(Branch::Lt),
            "eq" | "EQ" | "=" | "==" => Ok(Branch::Eq),
            "gt" | "GT" | ">" => Ok(Branch::Gt),
            _ => Err(format!("unsupported branch: {s}")),
        };
    }
    Err("branch must be 1/2/3 or 'lt'/'eq'/'gt'".to_string())
}

fn parse_path_val(v: &Value, expected_dim: usize) -> Result<OwnedPath, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| "path must be an array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| "each path item must be a (delta, branch) pair".to_string())?;
        let d = parse_i128_vec(&pair[0], &format!("path[{i}].delta"))?;
        if d.len() != expected_dim {
            return Err(format!(
                "path constraint {} has dimension {}, expected {}",
                i,
                d.len(),
                expected_dim
            ));
        }
        let b = parse_branch_val(&pair[1])?;
        out.push((d, b));
    }
    Ok(out)
}

/// Stateless `resolve_delta_sign` over JSON `{delta, path, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_resolve_delta_sign_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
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
        let Some(pv) = req.get("path") else {
            return err_json("missing required field 'path'");
        };
        let stored = match parse_path_val(pv, d.len()) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let assume_path_feasible = req
            .get("assume_path_feasible")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let max_rays = req
            .get("max_rays")
            .and_then(Value::as_u64)
            .map(|u| u as usize)
            .unwrap_or(DEFAULT_MAX_RAYS);
        let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
            .iter()
            .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
            .collect();
        let opts = ResolveOptions {
            assume_path_feasible,
            max_rays,
        };
        let report: Value = match rust_resolve_delta_sign(&d, &pcs, opts) {
            DeltaSign::Forced(b) => json!(b as u8),
            DeltaSign::Unforced => Value::Null,
            DeltaSign::InfeasiblePath => json!(0u8),
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_resolve_delta_sign_json"))
}

/// Batch `resolve_delta_sign_batch` over JSON `{queries, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_resolve_delta_sign_batch_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(qarr) = req.get("queries").and_then(Value::as_array) else {
            return err_json("missing required array field 'queries'");
        };
        let assume_path_feasible = req
            .get("assume_path_feasible")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let max_rays = req
            .get("max_rays")
            .and_then(Value::as_u64)
            .map(|u| u as usize)
            .unwrap_or(DEFAULT_MAX_RAYS);
        let mut parsed: Vec<(DeltaVec, OwnedPath)> = Vec::with_capacity(qarr.len());
        for (i, item) in qarr.iter().enumerate() {
            let Some(pair) = item.as_array().filter(|a| a.len() == 2) else {
                return err_json(format!("queries[{i}] must be a (delta, path) pair"));
            };
            let d = match parse_i128_vec(&pair[0], &format!("queries[{i}].delta")) {
                Ok(v) => v,
                Err(e) => return err_json(e),
            };
            let p = match parse_path_val(&pair[1], d.len()) {
                Ok(v) => v,
                Err(e) => return err_json(e),
            };
            parsed.push((d, p));
        }
        let opts = ResolveOptions {
            assume_path_feasible,
            max_rays,
        };
        let t0 = std::time::Instant::now();
        let mut results: Vec<Value> = Vec::with_capacity(parsed.len());
        let mut pcs: SmallVec<[PathConstraint<'_>; 32]> = SmallVec::new();
        for (d, p) in &parsed {
            pcs.clear();
            for (v, b) in p {
                pcs.push(PathConstraint::new(v.as_slice(), *b));
            }
            let code = match rust_resolve_delta_sign(d, &pcs, opts) {
                DeltaSign::Forced(b) => json!(b as u8),
                DeltaSign::Unforced => Value::Null,
                DeltaSign::InfeasiblePath => json!(0u8),
            };
            results.push(code);
        }
        let elapsed_ns = t0.elapsed().as_nanos() as u64;
        to_c_string(
            json!({ "ok": true, "report": { "results": results, "elapsed_ns": elapsed_ns } })
                .to_string(),
        )
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_resolve_delta_sign_batch_json"))
}

/// Exact `query_sign_possibilities` over JSON `{delta, path, assume_path_feasible, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_query_sign_possibilities_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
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
        let Some(pv) = req.get("path") else {
            return err_json("missing required field 'path'");
        };
        let stored = match parse_path_val(pv, d.len()) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let assume_path_feasible = req
            .get("assume_path_feasible")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let max_rays = req
            .get("max_rays")
            .and_then(Value::as_u64)
            .map(|u| u as usize)
            .unwrap_or(DEFAULT_MAX_RAYS);
        let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
            .iter()
            .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
            .collect();
        let opts = ResolveOptions {
            assume_path_feasible,
            max_rays,
        };
        let (lt, eq, gt) = rust_query_sign_possibilities(&d, &pcs, opts).as_tuple();
        to_c_string(json!({ "ok": true, "report": [lt, eq, gt] }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_query_sign_possibilities_json"))
}

/// Exact `path_is_feasible` over JSON `{dim, path, max_rays}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_path_is_feasible_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(dim) = req.get("dim").and_then(Value::as_u64).map(|u| u as usize) else {
            return err_json("missing required integer field 'dim'");
        };
        let Some(pv) = req.get("path") else {
            return err_json("missing required field 'path'");
        };
        let stored = match parse_path_val(pv, dim) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let max_rays = req
            .get("max_rays")
            .and_then(Value::as_u64)
            .map(|u| u as usize)
            .unwrap_or(DEFAULT_MAX_RAYS);
        let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
            .iter()
            .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
            .collect();
        let feas = rust_path_is_feasible(dim, &pcs, max_rays);
        to_c_string(json!({ "ok": true, "report": feas }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_path_is_feasible_json"))
}

/// Exact `N^W`-equivalent homogeneous-cone Pass-1 + Post-Pass-1 dead-op pruning over JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_prune_dead_ops_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
        let (ops, eff_width, _) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let rep = ir_prune_cone_dead_ops(&ops, eff_width);
        let post_p1 = ir_prune_cone_dead_ops_post_pass1(&ops, eff_width);
        let forced: Vec<Value> = rep
            .forced_deltas
            .iter()
            .map(|&(pc, r)| json!([pc, [r.can_lt, r.can_eq, r.can_gt]]))
            .collect();
        let report = json!({
            "ops": ops_to_json(&rep.ops),
            "dead_op_indices": rep.dead_op_indices,
            "forced_deltas": forced,
            "leaves_explored": rep.leaves_explored,
            "complete": rep.complete,
            "post_pass1_ops": post_p1.map(|xs| ops_to_json(&xs)),
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_prune_dead_ops_json"))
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
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() {
            return err_json("null PathCone handle");
        }
        let c = &(*ptr).0;
        to_c_string(
            json!({
                "ok": true,
                "report": {
                    "dim": c.dim(),
                    "is_empty": c.is_empty(),
                    "num_rays": c.num_rays(),
                }
            })
            .to_string(),
        )
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_info_json"))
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
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() {
            return err_json("null PathCone handle");
        }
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
        let (lt, eq, gt) = c.query_sign(&d).as_tuple();
        to_c_string(json!({ "ok": true, "report": [lt, eq, gt] }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_query_sign_json"))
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
        let req = match parse_req_obj(query_json) {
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
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() {
            return err_json("null PathCone handle");
        }
        let report: Value = match (*ptr).0.rays_big() {
            Some(rays) => json!(rays
                .into_iter()
                .map(|r| r.into_iter().map(|x| x.to_string()).collect::<Vec<_>>())
                .collect::<Vec<_>>()),
            None => Value::Null,
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_rays_json"))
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
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() {
            return err_json("null PathCone handle");
        }
        let c = &(*ptr).0;
        let raw = match read_cstr(matrix_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let v: Value = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let Some(arr) = v.as_array() else {
            return err_json("matrix must be a 2D array");
        };
        let mut rows: Vec<DeltaVec> = Vec::with_capacity(arr.len());
        for (i, r) in arr.iter().enumerate() {
            let row = match parse_i128_vec(r, &format!("matrix[{i}]")) {
                Ok(rv) => rv,
                Err(e) => return err_json(e),
            };
            if row.len() != c.dim() {
                return err_json(format!(
                    "matrix row {i} has length {}, expected cone dim {}",
                    row.len(),
                    c.dim()
                ));
            }
            rows.push(row);
        }
        let slices: SmallVec<[&[i128]; 16]> = rows.iter().map(|r| r.as_slice()).collect();
        let report: Value = match c.linear_image_rays(&slices) {
            Some(rays) => json!(rays
                .into_iter()
                .map(|r| r.into_iter().map(|x| x.to_string()).collect::<Vec<_>>())
                .collect::<Vec<_>>()),
            None => Value::Null,
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_linear_image_json"))
}

/// Return a strictly interior primitive witness vector as decimal strings (or null if empty).
///
/// # Safety
/// `ptr` must be a valid non-null `BlindPathCone` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_path_cone_interior_witness_json(
    ptr: *const BlindPathCone,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if ptr.is_null() {
            return err_json("null PathCone handle");
        }
        let report: Value = match (*ptr).0.interior_point_big() {
            Some(wit) => json!(wit.into_iter().map(|x| x.to_string()).collect::<Vec<_>>()),
            None => Value::Null,
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_path_cone_interior_witness_json"))
}
