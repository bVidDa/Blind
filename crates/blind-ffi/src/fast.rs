use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{EvalError, EvalResult, StopResult};
use blind_store::{DiskStore, SyncMode};
use core::ffi::{c_char, c_int};
use serde::Deserialize;
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;

use crate::{err_json, read_cstr, to_c_string, BlindPool};

const ERR_KIND_BUDGET: u8 = 1;
const ERR_KIND_CODEC: u8 = 2;
const ERR_KIND_INVALID_INPUT: u8 = 3;
const ERR_KIND_BAD_ARGS: u8 = 4;
const ERR_KIND_PANIC: u8 = 255;

const STOP_STATUS_FOUND: i32 = 0;
const STOP_STATUS_UP_TO: i32 = 1;
const STOP_STATUS_NEVER: i32 = 2;
const STOP_STATUS_OVERFLOW: i32 = 3;
const STOP_STATUS_ERROR: i32 = -1;

#[inline]
fn push_nat(buf: &mut Vec<u8>, n: &Nat) {
    match n {
        Nat::Small(0) => buf.extend_from_slice(&0u32.to_le_bytes()),
        Nat::Small(v) => {
            let bytes = v.to_le_bytes();
            let len = 8 - (v.leading_zeros() as usize / 8);
            buf.extend_from_slice(&(len as u32).to_le_bytes());
            buf.extend_from_slice(&bytes[..len]);
        }
        Nat::Big(_) => {
            let bytes = n.to_le_bytes();
            buf.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            buf.extend_from_slice(&bytes);
        }
    }
}

#[inline]
fn read_u32(data: &[u8], pos: &mut usize) -> Result<u32, String> {
    if *pos + 4 > data.len() {
        return Err("truncated binary request (u32)".into());
    }
    let val = u32::from_le_bytes([data[*pos], data[*pos + 1], data[*pos + 2], data[*pos + 3]]);
    *pos += 4;
    Ok(val)
}

#[inline]
fn read_nat(data: &[u8], pos: &mut usize) -> Result<Nat, String> {
    let len = read_u32(data, pos)? as usize;
    if *pos + len > data.len() {
        return Err("truncated binary request (nat)".into());
    }
    let nat = Nat::from_le_bytes(&data[*pos..*pos + len]);
    *pos += len;
    Ok(nat)
}

#[inline]
unsafe fn into_raw_bytes(buf: Vec<u8>, out_len: *mut usize) -> *mut u8 {
    let boxed: Box<[u8]> = buf.into_boxed_slice();
    *out_len = boxed.len();
    Box::into_raw(boxed) as *mut u8
}

#[inline]
unsafe fn error_frame(kind: u8, msg: &str, out_len: *mut usize) -> *mut u8 {
    let msg_bytes = msg.as_bytes();
    let mut buf = Vec::with_capacity(7 + msg_bytes.len());
    buf.push(0); // ok = 0
    buf.push(kind);
    buf.push(0); // reserved
    buf.extend_from_slice(&(msg_bytes.len() as u32).to_le_bytes());
    buf.extend_from_slice(msg_bytes);
    into_raw_bytes(buf, out_len)
}

#[inline]
fn eval_error_kind(err: &EvalError) -> u8 {
    match err {
        EvalError::Budget(_) => ERR_KIND_BUDGET,
        EvalError::Codec(_) => ERR_KIND_CODEC,
        EvalError::InvalidInput(_) => ERR_KIND_INVALID_INPUT,
    }
}

fn encode_eval_result(res: &EvalResult) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + res.values.len() * 12);
    buf.push(1); // ok = 1
    let (fz_kind, fz_val) = match &res.first_zero {
        StopResult::Found(t) => (0u8, Some(t)),
        StopResult::UpTo(t) => (1u8, Some(t)),
        StopResult::Never => (2u8, None),
    };
    buf.push(fz_kind);
    buf.push(u8::from(res.terminated));
    push_nat(&mut buf, &res.steps);
    match fz_val {
        Some(t) => push_nat(&mut buf, t),
        None => buf.extend_from_slice(&0u32.to_le_bytes()),
    }
    buf.extend_from_slice(&(res.values.len() as u32).to_le_bytes());
    for v in &res.values {
        push_nat(&mut buf, v);
    }
    buf
}

fn decode_bin_request(req: &[u8]) -> Result<(SmallVec<[Nat; 16]>, Nat), String> {
    let mut pos = 0usize;
    let steps = read_nat(req, &mut pos)?;
    let width = read_u32(req, &mut pos)? as usize;
    let mut initial = SmallVec::with_capacity(width.min(64));
    for _ in 0..width {
        initial.push(read_nat(req, &mut pos)?);
    }
    if pos != req.len() {
        return Err("trailing bytes in binary evaluation request".into());
    }
    Ok((initial, steps))
}

/// Free a byte buffer previously returned by `blind_pool_evaluate_bin`.
///
/// # Safety
/// `ptr` must be either null or a pointer returned by `blind_pool_evaluate_bin` with matching `len`
/// and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn blind_free_bytes(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        let slice = core::ptr::slice_from_raw_parts_mut(ptr, len);
        let _ = Box::from_raw(slice);
    }
}

/// Single-pass binary buffer evaluation FFI supporting arbitrary-precision inputs, steps, and outputs.
///
/// Request wire layout (all integers little-endian):
/// `[steps_len:u32, steps_le..., width:u32, (val_len:u32, val_le...)...]`
///
/// Response wire layout:
/// - Success: `[ok=1:u8, fz_kind:u8, terminated:u8, steps_len:u32, steps_le..., fz_len:u32, fz_le..., width:u32, (val_len:u32, val_le...)...]`
/// - Error: `[ok=0:u8, err_kind:u8, 0:u8, msg_len:u32, msg_utf8...]`
///
/// Caller must free the returned non-null buffer using `blind_free_bytes(ptr, *out_len)`.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer, `req_ptr` must be valid for `req_len` bytes,
/// and `out_len` must be a valid writable pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_evaluate_bin(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    req_ptr: *const u8,
    req_len: usize,
    stop_var: i64,
    out_len: *mut usize,
) -> *mut u8 {
    if out_len.is_null() {
        return core::ptr::null_mut();
    }
    *out_len = 0;
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || (req_len > 0 && req_ptr.is_null()) {
            return error_frame(ERR_KIND_BAD_ARGS, "null pool or request pointer", out_len);
        }
        let bp = &mut *pool_ptr;
        let Some(ir) = bp.programs.resolve(&bp.pool, program_id) else {
            return error_frame(ERR_KIND_BAD_ARGS, "unknown program_id", out_len);
        };
        let req = if req_len == 0 {
            &[]
        } else {
            core::slice::from_raw_parts(req_ptr, req_len)
        };
        let (initial, steps) = match decode_bin_request(req) {
            Ok(parsed) => parsed,
            Err(msg) => return error_frame(ERR_KIND_BAD_ARGS, &msg, out_len),
        };
        let sv = if stop_var < -1 {
            return error_frame(ERR_KIND_INVALID_INPUT, "negative stop_variable", out_len);
        } else if stop_var == -1 {
            None
        } else {
            Some(stop_var as usize)
        };
        match bp.pool.evaluate(&ir, &initial, &steps, sv) {
            Ok(res) => into_raw_bytes(encode_eval_result(&res), out_len),
            Err(err) => error_frame(eval_error_kind(&err), &err.to_string(), out_len),
        }
    }))
    .unwrap_or_else(|_| error_frame(ERR_KIND_PANIC, "panic in blind_pool_evaluate_bin", out_len))
}

/// Direct `first_zero_until` binary FFI bypassing full state materialization.
///
/// Fast path: writes `*out_status` (`0=found`, `1=up_to`, `2=never`), `*out_step`, `*out_len = 0`,
/// and returns null with zero heap allocation when the result step fits in `u64` (or `Never`).
/// Overflow/Error path: returns a heap buffer freed via `blind_free_bytes(ptr, *out_len)`:
/// - BigInt step: `[ok=1:u8, fz_kind:u8, 0:u8, len:u32, step_le...]` (`*out_status = 3`)
/// - Error: `[ok=0:u8, err_kind:u8, 0:u8, msg_len:u32, msg_utf8...]` (`*out_status = -1`)
///
/// # Safety
/// `pool_ptr`, `req_ptr` (for `req_len` bytes), `out_status`, `out_step`, and `out_len` must be valid.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_first_zero_bin(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    req_ptr: *const u8,
    req_len: usize,
    stop_var: i64,
    out_status: *mut i32,
    out_step: *mut u64,
    out_len: *mut usize,
) -> *mut u8 {
    if out_status.is_null() || out_step.is_null() || out_len.is_null() {
        return core::ptr::null_mut();
    }
    (*out_status, *out_step, *out_len) = (STOP_STATUS_ERROR, 0, 0);
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || (req_len > 0 && req_ptr.is_null()) {
            return error_frame(ERR_KIND_BAD_ARGS, "null pool or request pointer", out_len);
        }
        let bp = &mut *pool_ptr;
        let Some(ir) = bp.programs.resolve(&bp.pool, program_id) else {
            return error_frame(ERR_KIND_BAD_ARGS, "unknown program_id", out_len);
        };
        let req = if req_len == 0 {
            &[]
        } else {
            core::slice::from_raw_parts(req_ptr, req_len)
        };
        let (initial, steps) = match decode_bin_request(req) {
            Ok(parsed) => parsed,
            Err(msg) => return error_frame(ERR_KIND_BAD_ARGS, &msg, out_len),
        };
        if stop_var < 0 || (stop_var as usize) >= ir.width {
            return error_frame(
                ERR_KIND_INVALID_INPUT,
                "stop_variable out of range",
                out_len,
            );
        }
        match bp
            .pool
            .first_zero_until(&ir, &initial, &steps, stop_var as usize)
        {
            Ok(StopResult::Never) => {
                *out_status = STOP_STATUS_NEVER;
                core::ptr::null_mut()
            }
            Ok(StopResult::Found(t)) => match t.to_u64() {
                Some(u) => {
                    (*out_status, *out_step) = (STOP_STATUS_FOUND, u);
                    core::ptr::null_mut()
                }
                None => {
                    *out_status = STOP_STATUS_OVERFLOW;
                    let mut buf = Vec::with_capacity(24);
                    buf.extend_from_slice(&[1, 0, 0]);
                    push_nat(&mut buf, &t);
                    into_raw_bytes(buf, out_len)
                }
            },
            Ok(StopResult::UpTo(t)) => match t.to_u64() {
                Some(u) => {
                    (*out_status, *out_step) = (STOP_STATUS_UP_TO, u);
                    core::ptr::null_mut()
                }
                None => {
                    *out_status = STOP_STATUS_OVERFLOW;
                    let mut buf = Vec::with_capacity(24);
                    buf.extend_from_slice(&[1, 1, 0]);
                    push_nat(&mut buf, &t);
                    into_raw_bytes(buf, out_len)
                }
            },
            Err(err) => error_frame(eval_error_kind(&err), &err.to_string(), out_len),
        }
    }))
    .unwrap_or_else(|_| {
        error_frame(
            ERR_KIND_PANIC,
            "panic in blind_pool_first_zero_bin",
            out_len,
        )
    })
}

/// Evaluate a batch of `count` `u64` queries against a single analyzed program to amortize
/// `ctypes` boundary crossings.
///
/// Returns `0` if every item fits in `u64`, `1` if at least one item overflowed `u64`
/// (marked with `out_stop_status[i] == 3` while non-overflowing items are still populated),
/// or `-1` on invalid arguments / evaluation error.
///
/// # Safety
/// All non-null pointers must be valid for `count` items (`count * width` for `inputs` and `out_values`).
/// `stop_vars` may be null (meaning `None` for all items).
#[no_mangle]
pub unsafe extern "C" fn blind_pool_evaluate_batch_u64(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    count: usize,
    inputs: *const u64,
    width: usize,
    steps: *const u64,
    stop_vars: *const i64,
    out_values: *mut u64,
    out_steps: *mut u64,
    out_stop_status: *mut i32,
    out_first_zero: *mut u64,
) -> i32 {
    catch_unwind(AssertUnwindSafe(|| {
        if count == 0 {
            return if pool_ptr.is_null() { -1 } else { 0 };
        }
        if pool_ptr.is_null()
            || (width > 0 && (inputs.is_null() || out_values.is_null()))
            || steps.is_null()
            || out_steps.is_null()
            || out_stop_status.is_null()
            || out_first_zero.is_null()
        {
            return -1;
        }
        let bp = &mut *pool_ptr;
        let Some(ir) = bp.programs.resolve(&bp.pool, program_id) else {
            return -1;
        };
        if ir.width != width {
            return -1;
        }

        let mut any_overflow = false;
        let mut initial: SmallVec<[Nat; 16]> = SmallVec::with_capacity(width);

        for i in 0..count {
            initial.clear();
            if width > 0 {
                let row = core::slice::from_raw_parts(inputs.add(i * width), width);
                initial.extend(row.iter().copied().map(Nat::from_u64));
            }
            let st = *steps.add(i);
            let sv = if stop_vars.is_null() {
                None
            } else {
                let raw = *stop_vars.add(i);
                if raw < -1 {
                    *out_stop_status.add(i) = STOP_STATUS_ERROR;
                    return -1;
                }
                (raw >= 0).then_some(raw as usize)
            };

            let Ok(res) = bp.pool.evaluate(&ir, &initial, &Nat::from_u64(st), sv) else {
                *out_stop_status.add(i) = STOP_STATUS_ERROR;
                return -1;
            };

            let mut item_overflow = res.steps.to_u64().is_none();
            if !item_overflow {
                for v in &res.values {
                    if v.to_u64().is_none() {
                        item_overflow = true;
                        break;
                    }
                }
            }
            let stop_pair = if item_overflow {
                None
            } else {
                match &res.first_zero {
                    StopResult::Found(t) => t.to_u64().map(|tu| (STOP_STATUS_FOUND, tu)),
                    StopResult::UpTo(t) => t.to_u64().map(|tu| (STOP_STATUS_UP_TO, tu)),
                    StopResult::Never => Some((STOP_STATUS_NEVER, 0)),
                }
            };

            let (Some(s_u64), Some((status_code, fz_u64))) = (res.steps.to_u64(), stop_pair) else {
                any_overflow = true;
                *out_steps.add(i) = 0;
                *out_stop_status.add(i) = STOP_STATUS_OVERFLOW;
                *out_first_zero.add(i) = 0;
                continue;
            };

            for (j, v) in res.values.iter().enumerate() {
                *out_values.add(i * width + j) = v.to_u64().unwrap_or(0);
            }
            *out_steps.add(i) = s_u64;
            *out_stop_status.add(i) = status_code;
            *out_first_zero.add(i) = fz_u64;
        }

        i32::from(any_overflow)
    }))
    .unwrap_or(-1)
}

#[derive(Deserialize, Default)]
struct LimitsJsonReq {
    max_depth: Option<u64>,
    max_deltas: Option<u64>,
    max_variables: Option<u64>,
    max_children: Option<u64>,
}

impl LimitsJsonReq {
    fn into_limits(self) -> Result<Limits, String> {
        let lim = Limits {
            max_depth: self.max_depth,
            max_deltas: self.max_deltas,
            max_variables: self.max_variables,
            max_children: self.max_children,
        };
        lim.validate().map_err(|e| e.to_string())?;
        Ok(lim)
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum PidAtomJson {
    U64(u64),
    Str(String),
}

impl PidAtomJson {
    fn into_nat(self) -> Result<Nat, String> {
        let nat = match self {
            Self::U64(v) => Nat::from_u64(v),
            Self::Str(s) => Nat::from_decimal_str(&s)?,
        };
        if nat.is_zero() {
            return Err("pid must be >= 1".into());
        }
        Ok(nat)
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum SelectReqJson {
    Obj {
        pid: PidAtomJson,
        #[serde(default)]
        limits: Option<LimitsJsonReq>,
    },
    Pair(PidAtomJson, Option<LimitsJsonReq>),
    Bare(PidAtomJson),
}

fn parse_select_requests(json_str: &str) -> Result<Vec<(Nat, Limits)>, String> {
    let items: Vec<SelectReqJson> =
        serde_json::from_str(json_str).map_err(|e| format!("invalid requests json: {e}"))?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let (pid_atom, lim_opt) = match item {
            SelectReqJson::Obj { pid, limits } => (pid, limits),
            SelectReqJson::Pair(pid, limits) => (pid, limits),
            SelectReqJson::Bare(pid) => (pid, None),
        };
        let pid = pid_atom.into_nat()?;
        let limits = match lim_opt {
            Some(l) => l.into_limits()?,
            None => Limits::default(),
        };
        out.push((pid, limits));
    }
    Ok(out)
}

/// Selectively hydrate ONLY the transitive closure of `pids_limits_json` from a SQLite WAL cache.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and `db_path` / `pids_limits_json` must be valid
/// null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_load_selected_disk(
    pool_ptr: *mut BlindPool,
    db_path: *const c_char,
    pids_limits_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let path = match read_cstr(db_path) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req_str = match read_cstr(pids_limits_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let requests = match parse_select_requests(req_str) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        let bp = &mut *pool_ptr;
        match DiskStore::open_readonly(path)
            .and_then(|st| st.load_selected(&mut bp.pool, &requests))
        {
            Ok(st) => to_c_string(
                serde_json::json!({
                    "ok": true,
                    "loaded": st.total_loaded(),
                    "requested_pids": st.requested_pids,
                    "matched_pids": st.matched_pids,
                    "ir_loaded": st.ir_loaded,
                    "summary_loaded": st.summary_loaded,
                    "d0_links_loaded": st.d0_links_loaded,
                    "matrix_loaded": st.matrix_loaded,
                    "support_loaded": st.support_loaded,
                    "entries_loaded": st.entries_loaded,
                })
                .to_string(),
            ),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_load_selected_disk"))
}

/// Incrementally persist dirty facts from `pool_ptr` to `db_path` with selectable `SyncMode`.
/// `full_sync != 0` uses `SyncMode::Full` (`PRAGMA synchronous = FULL`), `0` uses `SyncMode::Normal`.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and `db_path` must be a valid UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_save_disk_ex(
    pool_ptr: *mut BlindPool,
    db_path: *const c_char,
    full_sync: i32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let path = match read_cstr(db_path) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let sync_mode = if full_sync != 0 {
            SyncMode::Full
        } else {
            SyncMode::Normal
        };
        let bp = &mut *pool_ptr;
        let res = DiskStore::save_pool_delta_to_path(path, sync_mode, &mut bp.pool);
        match res {
            Ok((delta, payload_bytes)) => to_c_string(
                serde_json::json!({
                    "ok": true,
                    "written": delta.total_rows,
                    "d0_entry_rows": delta.d0_entry_rows,
                    "written_bytes": delta.written_bytes,
                    "disk_payload_bytes": payload_bytes,
                    "sync_mode": if full_sync != 0 { "full" } else { "normal" },
                })
                .to_string(),
            ),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_save_disk_ex"))
}

/// Attach a persistent SQLite WAL cache to `pool_ptr` with explicit `sync_mode` (`0 = Normal`, `1 = Full`),
/// hydrate cached entries into RAM, and keep the `DiskStore` connection open for zero-reopen delta flushes.
/// Returns `0` on success, `-1` on null/invalid pointers, invalid `sync_mode`, or panic, `-2` on invalid UTF-8 path,
/// and `-3` on SQLite store errors.
///
/// # Safety
/// `pool_ptr` must be a valid non-null `BlindPool` pointer, `path_utf8` must be a valid
/// null-terminated UTF-8 C string, and `out_loaded` must be a valid writable `u64` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_attach_disk_ex(
    pool_ptr: *mut BlindPool,
    path_utf8: *const c_char,
    sync_mode: u32,
    out_loaded: *mut u64,
) -> c_int {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || path_utf8.is_null() || out_loaded.is_null() {
            return -1;
        }
        let mode = match sync_mode {
            0 => SyncMode::Normal,
            1 => SyncMode::Full,
            _ => return -1,
        };
        let Ok(path_str) = read_cstr(path_utf8) else {
            return -2;
        };
        let bp = &mut *pool_ptr;
        bp.attached_disk = None;
        let path_buf = PathBuf::from(path_str);
        let Ok(store) = DiskStore::open_with_sync(&path_buf, mode) else {
            return -3;
        };
        let Ok(loaded) = store.load_into_pool(&mut bp.pool) else {
            return -3;
        };
        *out_loaded = loaded as u64;
        bp.attached_disk = Some((path_buf, store));
        0
    }))
    .unwrap_or(-1)
}

unsafe fn hunt_frontier_batch_impl(
    start: u64,
    count: u64,
    probes_json: *const c_char,
    max_steps: u64,
    threads: u32,
    primes_only: bool,
) -> *mut c_char {
    if start == 0 {
        return err_json("start must be >= 1");
    }
    let probes: Vec<Vec<u64>> = if probes_json.is_null() {
        Vec::new()
    } else {
        let s = match read_cstr(probes_json) {
            Ok(v) => v.trim(),
            Err(e) => return err_json(e),
        };
        if s.is_empty() || s == "null" {
            Vec::new()
        } else {
            match serde_json::from_str::<Vec<Vec<u64>>>(s) {
                Ok(v) => v,
                Err(e) => return err_json(format!("invalid probes_json: {e}")),
            }
        }
    };
    let report = blind_core::l0::simd_census::hunt_frontier_batch_filtered(
        start,
        count,
        &probes,
        max_steps,
        threads as usize,
        primes_only,
    );
    match serde_json::to_string(&serde_json::json!({ "ok": true, "report": report })) {
        Ok(s) => to_c_string(s),
        Err(e) => err_json(format!("serialize error: {e}")),
    }
}

/// OPT-11: Run multithreaded SIMD L0 census + parallel Rust frontier hunter over `[start, start + count)`.
/// `probes_json` may be null/empty/`"null"` for default probes, or a JSON array of `u64` arrays.
/// `threads == 0` auto-detects available parallelism.
///
/// # Safety
/// `probes_json` (if non-null) must be a valid NUL-terminated UTF-8 C string.
/// Caller must free the returned non-null C string with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_hunt_frontier_batch_json(
    start: u64,
    count: u64,
    probes_json: *const c_char,
    max_steps: u64,
    threads: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        hunt_frontier_batch_impl(start, count, probes_json, max_steps, threads, false)
    }))
    .unwrap_or_else(|_| err_json("panic in blind_hunt_frontier_batch_json"))
}

/// v2.8.0: Run multithreaded SIMD L0 census + parallel Rust frontier hunter with optional
/// `primes_only` (`classify_prime_sieve_l0`) filter.
///
/// # Safety
/// `probes_json` (if non-null) must be a valid NUL-terminated UTF-8 C string.
/// Caller must free the returned non-null C string with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_hunt_frontier_batch_filtered_json(
    start: u64,
    count: u64,
    probes_json: *const c_char,
    max_steps: u64,
    threads: u32,
    primes_only: u8,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        hunt_frontier_batch_impl(
            start,
            count,
            probes_json,
            max_steps,
            threads,
            primes_only != 0,
        )
    }))
    .unwrap_or_else(|_| err_json("panic in blind_hunt_frontier_batch_filtered_json"))
}

#[cfg(test)]
#[path = "fast_tests.rs"]
mod tests;
