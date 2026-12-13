use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, translate, Limits, Node, Row};
use blind_core::pool::programs::ProgramRegistry;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_store::DiskStore;
use core::ffi::{c_char, c_int, CStr};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};

pub mod fast;
pub use fast::*;
pub mod inspect_ffi;
pub use inspect_ffi::*;
mod orbit;
pub use orbit::*;
pub mod its;
pub use its::*;
pub mod succinct_ffi;
pub use succinct_ffi::*;
pub mod synth;
pub use synth::*;
pub mod v170;
pub use v170::*;
pub mod v180;
pub use v180::*;
pub mod v190;
pub use v190::*;
pub mod v200;
pub use v200::*;
pub mod v210;
pub use v210::*;
pub mod v220;
pub use v220::*;

pub struct BlindPool {
    pub(crate) pool: Pool,
    pub(crate) programs: ProgramRegistry,
    attached_disk: Option<(PathBuf, DiskStore)>,
}

#[derive(Debug, Deserialize, Default)]
struct LimitsJson {
    max_depth: Option<u64>,
    max_deltas: Option<u64>,
    max_variables: Option<u64>,
    max_children: Option<u64>,
}

impl From<LimitsJson> for Limits {
    fn from(j: LimitsJson) -> Self {
        Self {
            max_depth: j.max_depth,
            max_deltas: j.max_deltas,
            max_variables: j.max_variables,
            max_children: j.max_children,
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(untagged)]
enum TreeNodeJson {
    Ordinary([Vec<u32>; 3]),
    Call {
        header: [Vec<u32>; 3],
        body: Vec<TreeNodeJson>,
    },
}

fn node_to_json(n: &Node) -> TreeNodeJson {
    match n {
        Node::Ordinary(r) => {
            TreeNodeJson::Ordinary([r.sources.to_vec(), r.guards.to_vec(), r.targets.to_vec()])
        }
        Node::Call { header, body } => TreeNodeJson::Call {
            header: [
                header.sources.to_vec(),
                header.guards.to_vec(),
                header.targets.to_vec(),
            ],
            body: body.iter().map(node_to_json).collect(),
        },
    }
}

fn json_to_node(j: &TreeNodeJson) -> Node {
    match j {
        TreeNodeJson::Ordinary([s, g, t]) => Node::Ordinary(Row::new(
            SmallVec::from_slice(s),
            SmallVec::from_slice(g),
            SmallVec::from_slice(t),
        )),
        TreeNodeJson::Call { header, body } => Node::Call {
            header: Row::new(
                SmallVec::from_slice(&header[0]),
                SmallVec::from_slice(&header[1]),
                SmallVec::from_slice(&header[2]),
            ),
            body: body.iter().map(json_to_node).collect(),
        },
    }
}

pub(crate) unsafe fn read_cstr<'a>(ptr: *const c_char) -> Result<&'a str, String> {
    if ptr.is_null() {
        return Err("null C string pointer".into());
    }
    CStr::from_ptr(ptr)
        .to_str()
        .map_err(|e| format!("invalid UTF-8: {e}"))
}

pub(crate) fn to_c_string(s: String) -> *mut c_char {
    match std::ffi::CString::new(s) {
        Ok(cs) => cs.into_raw(),
        Err(_) => std::ffi::CString::new("{\"ok\":false,\"error\":\"interior nul\"}")
            .unwrap()
            .into_raw(),
    }
}

pub(crate) fn err_json(msg: impl core::fmt::Display) -> *mut c_char {
    let val = serde_json::json!({ "ok": false, "error": msg.to_string() });
    to_c_string(val.to_string())
}

pub(crate) fn parse_limits(ptr: *const c_char) -> Result<Limits, String> {
    if ptr.is_null() {
        return Ok(Limits::default());
    }
    let s = unsafe { read_cstr(ptr) }?;
    if s.trim().is_empty() || s.trim() == "null" {
        return Ok(Limits::default());
    }
    let j: LimitsJson = serde_json::from_str(s).map_err(|e| format!("invalid limits json: {e}"))?;
    let lim: Limits = j.into();
    lim.validate().map_err(|e| e.to_string())?;
    Ok(lim)
}

/// Free a C string previously returned by `blind_*` FFI functions.
///
/// # Safety
/// `ptr` must be either null or a pointer returned by a `blind_*` FFI function and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn blind_free_cstr(ptr: *mut c_char) {
    if !ptr.is_null() {
        let _ = std::ffi::CString::from_raw(ptr);
    }
}

/// Legacy C API. Every returned program ID remains valid until the pool is freed.
#[no_mangle]
pub extern "C" fn blind_pool_new(max_ram_bytes: u64, max_value_bits: u64) -> *mut BlindPool {
    new_pool(
        max_ram_bytes,
        max_value_bits,
        ProgramRegistry::with_pool_lifetime_ids(),
    )
}

/// Managed C API. Each successful analyze call owns one reference, including
/// repeated IDs. Balance each with blind_pool_release_program. Additional owners
/// must call blind_pool_acquire_program before the original reference is released.
#[no_mangle]
pub extern "C" fn blind_pool_new_managed(
    max_ram_bytes: u64,
    max_value_bits: u64,
) -> *mut BlindPool {
    new_pool(max_ram_bytes, max_value_bits, ProgramRegistry::default())
}

fn new_pool(max_ram_bytes: u64, max_value_bits: u64, programs: ProgramRegistry) -> *mut BlindPool {
    let res = catch_unwind(|| {
        let mut cfg = PoolConfig::default();
        if max_ram_bytes > 0 {
            cfg.max_ram_bytes = max_ram_bytes as usize;
        }
        cfg.bit_budget = if max_value_bits == 0 {
            BitBudget {
                max_value_bits: None,
                ..BitBudget::default()
            }
        } else {
            BitBudget {
                max_value_bits: Some(max_value_bits),
                ..BitBudget::default()
            }
        };
        Box::into_raw(Box::new(BlindPool {
            pool: Pool::new(cfg),
            programs,
            attached_disk: None,
        }))
    });
    res.unwrap_or(core::ptr::null_mut())
}

/// Free a `BlindPool` previously created by `blind_pool_new`.
///
/// # Safety
/// `ptr` must be either null or a valid pointer returned by `blind_pool_new` and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_free(ptr: *mut BlindPool) {
    if !ptr.is_null() {
        let _ = Box::from_raw(ptr);
    }
}

/// Decode a decimal PID into JSON AST.
///
/// # Safety
/// `pid_dec` and `limits_json` (if non-null) must be valid null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_decode_json(
    pid_dec: *const c_char,
    limits_json: *const c_char,
    max_instructions: i64,
) -> *mut c_char {
    catch_unwind(|| {
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let limits = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let max_inst = (max_instructions >= 0).then_some(max_instructions as usize);
        match decode(&pid, &limits, max_inst) {
            Ok(nodes) => {
                let tree: Vec<TreeNodeJson> = nodes.iter().map(node_to_json).collect();
                to_c_string(serde_json::json!({ "ok": true, "tree": tree }).to_string())
            }
            Err(e) => err_json(e),
        }
    })
    .unwrap_or_else(|_| err_json("panic in blind_decode_json"))
}

/// Encode a JSON AST into a decimal PID.
///
/// # Safety
/// `tree_json` and `limits_json` (if non-null) must be valid null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_encode_json(
    tree_json: *const c_char,
    limits_json: *const c_char,
) -> *mut c_char {
    catch_unwind(|| {
        let s = match read_cstr(tree_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let parsed: Vec<TreeNodeJson> = match serde_json::from_str(s) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid tree json: {e}")),
        };
        let limits = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let nodes: Vec<Node> = parsed.iter().map(json_to_node).collect();
        match encode(&nodes, &limits) {
            Ok((pid, order)) => to_c_string(
                serde_json::json!({
                    "ok": true,
                    "pid": pid.to_decimal_string(),
                    "index_to_name": order,
                })
                .to_string(),
            ),
            Err(e) => err_json(e),
        }
    })
    .unwrap_or_else(|_| err_json("panic in blind_encode_json"))
}

/// Translate a decimal PID between sublanguage limits.
///
/// # Safety
/// All non-null string pointers must be valid null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_translate_decimal(
    pid_dec: *const c_char,
    src_limits_json: *const c_char,
    dst_limits_json: *const c_char,
) -> *mut c_char {
    catch_unwind(|| {
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let src = match parse_limits(src_limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let dst = match parse_limits(dst_limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        match translate(&pid, &src, &dst) {
            Ok(out) => to_c_string(
                serde_json::json!({ "ok": true, "pid": out.to_decimal_string() }).to_string(),
            ),
            Err(e) => err_json(e),
        }
    })
    .unwrap_or_else(|_| err_json("panic in blind_translate_decimal"))
}

#[repr(C)]
pub struct BlindProgramMetaC {
    pub program_id: u64,
    pub ir_hash_lo: u64,
    pub ir_hash_hi: u64,
    pub width: u32,
    pub depth: u32,
    pub flags: u32,
}

/// Zero-JSON fast path for analyzing a `u64` PID into a `Pool`.
/// Returns `0` on success, `-1` on error (caller may fall back to `blind_pool_analyze` for error details).
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and `out_meta` must be a valid writable pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_analyze_u64(
    pool_ptr: *mut BlindPool,
    pid: u64,
    max_depth: i64,
    max_deltas: i64,
    max_variables: i64,
    max_children: i64,
    max_instructions: i64,
    out_meta: *mut BlindProgramMetaC,
) -> i32 {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || out_meta.is_null() || pid == 0 {
            return -1;
        }
        let limits = Limits {
            max_depth: (max_depth >= 0).then_some(max_depth as u64),
            max_deltas: (max_deltas >= 0).then_some(max_deltas as u64),
            max_variables: (max_variables >= 0).then_some(max_variables as u64),
            max_children: (max_children >= 0).then_some(max_children as u64),
        };
        if limits.validate().is_err() {
            return -1;
        }
        let bp = &mut *pool_ptr;
        let max_inst = (max_instructions >= 0).then_some(max_instructions as usize);
        let Ok((id, ir)) =
            bp.programs
                .analyze_handle(&mut bp.pool, &Nat::from_u64(pid), &limits, max_inst)
        else {
            return -1;
        };
        let h = ir.ir_hash.0;
        let lo = u64::from_le_bytes([h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]]);
        let hi = u64::from_le_bytes([h[8], h[9], h[10], h[11], h[12], h[13], h[14], h[15]]);
        let flags = u32::from(ir.has_deltas)
            | (u32::from(ir.has_guards) << 1)
            | (u32::from(ir.has_calls) << 2);
        *out_meta = BlindProgramMetaC {
            program_id: id,
            ir_hash_lo: lo,
            ir_hash_hi: hi,
            width: ir.width as u32,
            depth: ir.depth as u32,
            flags,
        };
        0
    }))
    .unwrap_or(-1)
}

/// Analyze (cook) a PID into a `Pool` and return a `program_id` handle.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and string pointers must be valid UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_analyze(
    pool_ptr: *mut BlindPool,
    pid_dec: *const c_char,
    limits_json: *const c_char,
    max_instructions: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let bp = &mut *pool_ptr;
        let pid_str = match read_cstr(pid_dec) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let pid = match Nat::from_decimal_str(pid_str) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let limits = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let max_inst = (max_instructions >= 0).then_some(max_instructions as usize);
        match bp
            .programs
            .analyze_handle(&mut bp.pool, &pid, &limits, max_inst)
        {
            Ok((id, ir)) => {
                let resp = serde_json::json!({
                    "ok": true,
                    "program_id": id,
                    "ir_hash": ir.ir_hash.to_hex(),
                    "width": ir.width,
                    "depth": ir.depth,
                    "has_deltas": ir.has_deltas,
                    "has_guards": ir.has_guards,
                    "has_calls": ir.has_calls,
                });
                to_c_string(resp.to_string())
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_analyze"))
}

/// Evaluate an analyzed program using decimal JSON strings (arbitrary precision).
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and string pointers must be valid UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_evaluate_json(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    inputs_json: *const c_char,
    steps_dec: *const c_char,
    stop_var: i64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let bp = &mut *pool_ptr;
        let Some(ir) = bp.programs.resolve(&bp.pool, program_id) else {
            return err_json("unknown program_id");
        };
        let in_str = match read_cstr(inputs_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let raw_inputs: Vec<String> = match serde_json::from_str(in_str) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid inputs json: {e}")),
        };
        let mut initial = Vec::with_capacity(raw_inputs.len());
        for s in raw_inputs {
            match Nat::from_decimal_str(&s) {
                Ok(n) => initial.push(n),
                Err(e) => return err_json(e),
            }
        }
        let steps_str = match read_cstr(steps_dec) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let steps = match Nat::from_decimal_str(steps_str) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let sv = (stop_var >= 0).then_some(stop_var as usize);
        match bp.pool.evaluate(&ir, &initial, &steps, sv) {
            Ok(res) => {
                let vals: Vec<String> = res.values.iter().map(Nat::to_decimal_string).collect();
                let (fz_kind, fz_val) = match res.first_zero {
                    StopResult::Found(t) => ("found", Some(t.to_decimal_string())),
                    StopResult::UpTo(t) => ("up_to", Some(t.to_decimal_string())),
                    StopResult::Never => ("never", None),
                };
                to_c_string(
                    serde_json::json!({
                        "ok": true,
                        "values": vals,
                        "steps": res.steps.to_decimal_string(),
                        "first_zero_kind": fz_kind,
                        "first_zero": fz_val,
                        "terminated": res.terminated,
                    })
                    .to_string(),
                )
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_evaluate_json"))
}

/// Zero-JSON fast path for `u64` inputs/outputs.
/// Returns: `0` on success, `1` if any output exceeds `u64` (caller falls back to JSON), `-1` on error.
///
/// # Safety
/// `pool_ptr`, input/output slices (for `input_len` elements), and scalar out-pointers must be valid.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_evaluate_u64(
    pool_ptr: *mut BlindPool,
    program_id: u64,
    inputs: *const u64,
    input_len: usize,
    steps: u64,
    stop_var: i64,
    out_values: *mut u64,
    out_steps: *mut u64,
    out_stop_status: *mut i32,
    out_first_zero: *mut u64,
) -> i32 {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null()
            || (input_len > 0 && (inputs.is_null() || out_values.is_null()))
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
        let slice = if input_len == 0 {
            &[]
        } else {
            core::slice::from_raw_parts(inputs, input_len)
        };
        let initial: SmallVec<[Nat; 16]> = slice.iter().copied().map(Nat::from_u64).collect();
        let sv = (stop_var >= 0).then_some(stop_var as usize);
        let res = match bp.pool.evaluate(&ir, &initial, &Nat::from_u64(steps), sv) {
            Ok(r) => r,
            Err(_) => return -1,
        };
        let Some(s_u64) = res.steps.to_u64() else {
            return 1;
        };
        for (i, v) in res.values.iter().enumerate() {
            let Some(u) = v.to_u64() else {
                return 1;
            };
            *out_values.add(i) = u;
        }
        *out_steps = s_u64;
        match res.first_zero {
            StopResult::Found(t) => {
                let Some(tu) = t.to_u64() else { return 1 };
                *out_stop_status = 0;
                *out_first_zero = tu;
            }
            StopResult::UpTo(t) => {
                let Some(tu) = t.to_u64() else { return 1 };
                *out_stop_status = 1;
                *out_first_zero = tu;
            }
            StopResult::Never => {
                *out_stop_status = 2;
                *out_first_zero = 0;
            }
        }
        0
    }))
    .unwrap_or(-1)
}

/// Return `PoolStats` as JSON.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_stats_json(pool_ptr: *mut BlindPool) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let s = (&*pool_ptr).pool.stats();
        to_c_string(
            serde_json::json!({
                "ok": true,
                "tracked_bytes": s.tracked_bytes,
                "max_ram_bytes": s.max_ram_bytes,
                "ir_entries": s.ir_entries,
                "matrix_entries": s.matrix_entries,
                "support_entries": s.support_entries,
                "guard_face_entries": s.guard_face_entries,
                "summary_entries": s.summary_entries,
                "ir_hits": s.ir_hits,
                "ir_misses": s.ir_misses,
                "matrix_hits": s.matrix_hits,
                "matrix_misses": s.matrix_misses,
                "support_hits": s.support_hits,
                "support_misses": s.support_misses,
                "guard_face_hits": s.guard_face_hits,
                "guard_face_misses": s.guard_face_misses,
                "summary_hits": s.summary_hits,
                "summary_misses": s.summary_misses,
                "evictions": s.evictions,
                "disk_loads": s.disk_loads,
                "disk_saves": s.disk_saves,
            })
            .to_string(),
        )
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_stats_json"))
}

/// Persist canonical facts from `pool_ptr` into a SQLite WAL file.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and `db_path` a valid UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_save_disk(
    pool_ptr: *mut BlindPool,
    db_path: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let path = match read_cstr(db_path) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let bp = &mut *pool_ptr;
        let req_path = Path::new(path);
        let res = match bp.attached_disk.as_mut() {
            Some((attached_path, store)) if attached_path.as_path() == req_path => store
                .save_pool_delta(&mut bp.pool)
                .and_then(|n| store.payload_bytes().map(|b| (n, b))),
            _ => DiskStore::save_pool_delta_to_path(
                req_path,
                blind_store::SyncMode::Normal,
                &mut bp.pool,
            )
            .map(|(d, b)| (d.total_rows, b)),
        };
        match res {
            Ok((written, payload_bytes)) => to_c_string(
                serde_json::json!({
                    "ok": true,
                    "written": written,
                    "disk_payload_bytes": payload_bytes,
                })
                .to_string(),
            ),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_save_disk"))
}

/// Hydrate canonical facts from a SQLite WAL file into `pool_ptr`.
///
/// # Safety
/// `pool_ptr` must be a valid `BlindPool` pointer and `db_path` a valid UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_load_disk(
    pool_ptr: *mut BlindPool,
    db_path: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() {
            return err_json("null pool pointer");
        }
        let path = match read_cstr(db_path) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let bp = &mut *pool_ptr;
        match DiskStore::open_readonly(path).and_then(|st| st.load_into_pool(&mut bp.pool)) {
            Ok(loaded) => {
                to_c_string(serde_json::json!({ "ok": true, "loaded": loaded }).to_string())
            }
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_load_disk"))
}

/// Attach a persistent SQLite WAL cache to `pool_ptr`, hydrate cached entries into RAM,
/// and keep the `DiskStore` connection open for zero-reopen delta flushes.
/// Returns `0` on success, `-1` on null/invalid pointers or panic, `-2` on invalid UTF-8 path,
/// and `-3` on SQLite store errors.
///
/// # Safety
/// `pool_ptr` must be a valid non-null `BlindPool` pointer, `path_utf8` must be a valid
/// null-terminated UTF-8 C string, and `out_loaded` must be a valid writable `u64` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_attach_disk(
    pool_ptr: *mut BlindPool,
    path_utf8: *const c_char,
    out_loaded: *mut u64,
) -> c_int {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || path_utf8.is_null() || out_loaded.is_null() {
            return -1;
        }
        let Ok(path_str) = read_cstr(path_utf8) else {
            return -2;
        };
        let bp = &mut *pool_ptr;
        bp.attached_disk = None;
        let path_buf = PathBuf::from(path_str);
        let Ok(store) = DiskStore::open(&path_buf) else {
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

/// Incrementally flush dirty entries from `pool_ptr` to its currently attached `DiskStore`
/// without reopening the connection or running schema DDL.
/// Returns `0` on success, `-1` on null pointers or panic, `-2` if no disk store is attached,
/// and `-3` on SQLite store errors.
///
/// # Safety
/// `pool_ptr` must be a valid non-null `BlindPool` pointer and `out_written` must be a valid
/// writable `u64` pointer.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_flush_disk(
    pool_ptr: *mut BlindPool,
    out_written: *mut u64,
) -> c_int {
    catch_unwind(AssertUnwindSafe(|| {
        if pool_ptr.is_null() || out_written.is_null() {
            return -1;
        }
        let bp = &mut *pool_ptr;
        let Some((_, ref mut store)) = bp.attached_disk else {
            return -2;
        };
        match store.save_pool_delta(&mut bp.pool) {
            Ok(written) => {
                *out_written = written as u64;
                0
            }
            Err(_) => -3,
        }
    }))
    .unwrap_or(-1)
}

/// Prune cold LRU entries in a SQLite WAL cache down to `max_payload_bytes` and truncate WAL.
///
/// # Safety
/// `db_path` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_prune_disk(
    db_path: *const c_char,
    max_payload_bytes: u64,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let path = match read_cstr(db_path) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        match DiskStore::open(path).and_then(|mut st| {
            let deleted = st.prune_lru(max_payload_bytes as usize)?;
            st.checkpoint_truncate()?;
            let ds = st.stats()?;
            Ok((deleted, ds))
        }) {
            Ok((deleted, ds)) => to_c_string(
                serde_json::json!({
                    "ok": true,
                    "deleted": deleted,
                    "disk_payload_bytes": ds.total_payload_bytes,
                })
                .to_string(),
            ),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_pool_prune_disk"))
}

fn quotient_classes_json(classes: &[blind_core::census::QuotientClass]) -> Vec<serde_json::Value> {
    classes
        .iter()
        .map(|c| {
            serde_json::json!({
                "hash_hex": c.hash_hex,
                "count": c.count,
                "min_pid": c.min_pid,
            })
        })
        .collect()
}

/// Run a structural engine coverage census over `count` consecutive PIDs from `start_dec`.
///
/// # Safety
/// `start_dec` and `limits_json` (if non-null) must be valid null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_census_json(
    start_dec: *const c_char,
    count: u64,
    limits_json: *const c_char,
    sample_cap: u32,
) -> *mut c_char {
    blind_census_json_ext(start_dec, count, limits_json, sample_cap, 0, 0)
}

/// Run a structural engine coverage census with explicit thread count (`0` = auto) and quotient flag.
///
/// # Safety
/// `start_dec` and `limits_json` (if non-null) must be valid null-terminated UTF-8 C strings.
#[no_mangle]
pub unsafe extern "C" fn blind_census_json_ext(
    start_dec: *const c_char,
    count: u64,
    limits_json: *const c_char,
    sample_cap: u32,
    threads: u32,
    with_quotient: u8,
) -> *mut c_char {
    catch_unwind(|| {
        let start_str = match read_cstr(start_dec) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let start = match Nat::from_decimal_str(start_str) {
            Ok(n) => n,
            Err(e) => return err_json(e),
        };
        let limits = match parse_limits(limits_json) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let threads_opt = (threads > 0).then_some(threads as usize);
        let report = blind_core::census::run_census_with_options(
            &start,
            count,
            &limits,
            sample_cap as usize,
            threads_opt,
            with_quotient != 0,
        );
        let classes: Vec<serde_json::Value> = report
            .classes
            .into_iter()
            .map(|c| {
                serde_json::json!({
                    "class": c.label,
                    "count": c.count,
                    "percentage": c.percentage,
                    "samples": c.samples,
                })
            })
            .collect();
        let mut resp = serde_json::json!({
            "ok": true,
            "start": report.start.to_decimal_string(),
            "count": report.count,
            "total_decoded": report.total_decoded,
            "decode_errors": report.decode_errors,
            "elapsed_ms": report.elapsed_ms,
            "pids_per_sec": report.pids_per_sec,
            "classes": classes,
        });
        if let Some(q) = report.quotient {
            let d0_ratio = if q.d0_unique_matrices > 0 {
                (q.d0_total as f64) / (q.d0_unique_matrices as f64)
            } else {
                0.0
            };
            let gf_ratio = if q.guard_flow_unique_classes > 0 {
                (q.guard_flow_total as f64) / (q.guard_flow_unique_classes as f64)
            } else {
                0.0
            };
            resp["quotient"] = serde_json::json!({
                "d0_total": q.d0_total,
                "d0_unique_matrices": q.d0_unique_matrices,
                "d0_compression_ratio": d0_ratio,
                "d0_top_classes": quotient_classes_json(&q.d0_top_classes),
                "guard_flow_total": q.guard_flow_total,
                "guard_flow_unique_classes": q.guard_flow_unique_classes,
                "guard_flow_compression_ratio": gf_ratio,
                "guard_flow_top_classes": quotient_classes_json(&q.guard_flow_top_classes),
            });
        }
        to_c_string(resp.to_string())
    })
    .unwrap_or_else(|_| err_json("panic in blind_census_json_ext"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CString;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn attached_disk_session_roundtrip_and_errors() {
        let mut path = std::env::temp_dir();
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        path.push(format!("blind_ffi_attach_{stamp}.sqlite"));
        let c_path = CString::new(path.to_str().unwrap()).unwrap();

        unsafe {
            let p1 = blind_pool_new(0, 0);
            assert!(!p1.is_null());

            // Flushing before attaching must return -2.
            let mut written = 999u64;
            assert_eq!(blind_pool_flush_disk(p1, &mut written), -2);

            let mut loaded = 999u64;
            assert_eq!(blind_pool_attach_disk(p1, c_path.as_ptr(), &mut loaded), 0);
            assert_eq!(loaded, 0);

            let mut meta = BlindProgramMetaC {
                program_id: 0,
                ir_hash_lo: 0,
                ir_hash_hi: 0,
                width: 0,
                depth: 0,
                flags: 0,
            };
            assert_eq!(
                blind_pool_analyze_u64(p1, 1771, 0, -1, -1, -1, -1, &mut meta),
                0
            );

            assert_eq!(blind_pool_flush_disk(p1, &mut written), 0);
            assert!(written >= 2);
            // Second flush is a clean no-op.
            assert_eq!(blind_pool_flush_disk(p1, &mut written), 0);
            assert_eq!(written, 0);

            // blind_pool_save_disk on same attached path reuses attached store cleanly.
            assert_eq!(
                blind_pool_analyze_u64(p1, 7, -1, -1, -1, -1, -1, &mut meta),
                0
            );
            let save_ptr = blind_pool_save_disk(p1, c_path.as_ptr());
            let save_str = CStr::from_ptr(save_ptr).to_str().unwrap().to_string();
            blind_free_cstr(save_ptr);
            assert!(save_str.contains("\"ok\":true"));

            blind_pool_free(p1);

            let p2 = blind_pool_new(0, 0);
            assert_eq!(blind_pool_attach_disk(p2, c_path.as_ptr(), &mut loaded), 0);
            assert!(loaded >= 4);
            assert_eq!(
                blind_pool_analyze_u64(p2, 1771, 0, -1, -1, -1, -1, &mut meta),
                0
            );
            let st = (&*p2).pool.stats();
            assert_eq!(st.ir_hits, 1);
            assert_eq!(st.ir_misses, 0);
            blind_pool_free(p2);
        }

        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(format!("{}-wal", path.display()));
        let _ = std::fs::remove_file(format!("{}-shm", path.display()));
    }
}
