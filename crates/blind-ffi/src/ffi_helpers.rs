use blind_bigint::Nat;
use blind_codec::{decode, encode, translate, Limits, Node, Row};
use blind_store::DiskStore;
use core::ffi::{c_char, c_int, CStr};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};

use crate::BlindPool;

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

fn ok_report_json(report: serde_json::Value) -> *mut c_char {
    to_c_string(serde_json::json!({ "ok": true, "report": report }).to_string())
}

pub(crate) fn dispatch_report(
    fn_name: &str,
    handler: impl FnOnce() -> Result<serde_json::Value, String>,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| match handler() {
        Ok(report) => ok_report_json(report),
        Err(e) => err_json(e),
    }))
    .unwrap_or_else(|_| err_json(format!("internal panic in {fn_name}")))
}

pub(crate) unsafe fn dispatch_cstr_report(
    query_json: *const c_char,
    fn_name: &str,
    handler: impl FnOnce(&serde_json::Value) -> Result<serde_json::Value, String>,
) -> *mut c_char {
    dispatch_report(fn_name, || {
        let raw = read_cstr(query_json)?;
        let req = blind_dispatch::parse::parse_req_object(raw)?;
        handler(&req)
    })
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
