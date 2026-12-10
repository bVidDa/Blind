use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::d0::edge_dd::{
    compile_edge_dd, count_relevant_guard_vars, format_edge_dd, parse_edge_dd, resynthesize_edge_dd,
};
use blind_core::d0::edge_dd_v3::{
    leaf_matrix_v3, synthesize_v3, EdgeDdV3, MAX_EDGE_DD_V3_GUARDS,
};
use blind_core::d0::{
    canonical_search_matrix, canonical_search_signed, compile_leaf_matrix, format_leaf_matrix,
    parse_leaf_matrix, shortest_matrix_word, synthesize_leaf_matrix, synthesize_matrix_dag,
    synthesize_signed_matrix, LeafMatrixHash, MatrixHash, MatrixSynthesis, NatMatrix,
};
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};
use core::ffi::{c_char, c_int};
use serde::Deserialize;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string, BlindPool};

pub type PoolHandle = BlindPool;

const MAX_FFI_LEAF_REL_VARS: usize = 12;
const MAX_FFI_EDGE_DD_REL_VARS: usize = 64;
const MAX_FFI_EDGE_DD_V3_REL_VARS: usize = MAX_EDGE_DD_V3_GUARDS;
const SHORTEST_MAX_STATES: usize = 200_000;
const CANONICAL_MAX_BRANCHES: usize = 200_000;

fn pow2_decimal(exp: usize) -> String {
    Nat::from_u64(2)
        .pow_u64_budget(exp as u64, &BitBudget::unbounded())
        .map_or_else(|_| "0".to_string(), |n| n.to_decimal_string())
}

#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct BlindLimitsC {
    pub max_depth: i64,
    pub max_deltas: i64,
    pub max_variables: i64,
    pub max_children: i64,
}

impl Default for BlindLimitsC {
    fn default() -> Self {
        Self {
            max_depth: -1,
            max_deltas: -1,
            max_variables: -1,
            max_children: -1,
        }
    }
}

impl BlindLimitsC {
    fn to_limits(self) -> Result<Limits, String> {
        let lim = Limits {
            max_depth: (self.max_depth >= 0).then_some(self.max_depth as u64),
            max_deltas: (self.max_deltas >= 0).then_some(self.max_deltas as u64),
            max_variables: (self.max_variables >= 0).then_some(self.max_variables as u64),
            max_children: (self.max_children >= 0).then_some(self.max_children as u64),
        };
        lim.validate().map_err(|e| e.to_string())?;
        Ok(lim)
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum NatEntryJson {
    U64(u64),
    Str(String),
}

fn hex16(bytes: &[u8; 16]) -> String {
    let mut s = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn parse_hex16(s: &str) -> Result<[u8; 16], String> {
    let s = s.trim();
    if s.len() != 32 {
        return Err(format!("expected 32 hex chars, got {}", s.len()));
    }
    let mut out = [0u8; 16];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("invalid hex byte at offset {}: {e}", 2 * i))?;
    }
    Ok(out)
}

fn ops_to_json(ops: &[CompactOp]) -> Vec<[Vec<u32>; 3]> {
    ops.iter()
        .map(|op| {
            [
                op.src_slice().to_vec(),
                op.guard_slice().to_vec(),
                op.target_slice().to_vec(),
            ]
        })
        .collect()
}

fn synthesis_json_fields(syn: &MatrixSynthesis) -> serde_json::Value {
    serde_json::json!({
        "pid": syn.pid.to_decimal_string(),
        "width": syn.width,
        "auxiliaries": syn.auxiliaries,
        "indexmap": syn.indexmap,
        "ops": ops_to_json(&syn.ops),
    })
}

fn parse_matrix_json(s: &str) -> Result<NatMatrix, String> {
    let rows: Vec<Vec<NatEntryJson>> =
        serde_json::from_str(s).map_err(|e| format!("invalid matrix json: {e}"))?;
    let n = rows.len();
    if n == 0 {
        return Err("matrix must be nonempty".to_string());
    }
    let mut data = Vec::with_capacity(n * n);
    for (r_idx, row) in rows.into_iter().enumerate() {
        if row.len() != n {
            return Err(format!(
                "matrix must be square ({n}x{n}), row {r_idx} has length {}",
                row.len()
            ));
        }
        for entry in row {
            let val = match entry {
                NatEntryJson::U64(v) => Nat::from_u64(v),
                NatEntryJson::Str(st) => Nat::from_decimal_str(&st)?,
            };
            data.push(val);
        }
    }
    Ok(NatMatrix::from_dense(n, n, data))
}

fn parse_signed_matrix_json(s: &str) -> Result<(usize, Vec<i64>), String> {
    let rows: Vec<Vec<i64>> =
        serde_json::from_str(s).map_err(|e| format!("invalid signed matrix json: {e}"))?;
    let n = rows.len();
    if n == 0 {
        return Err("matrix must be nonempty".to_string());
    }
    let mut data = Vec::with_capacity(n * n);
    for (r_idx, row) in rows.into_iter().enumerate() {
        if row.len() != n {
            return Err(format!(
                "matrix must be square ({n}x{n}), row {r_idx} has length {}",
                row.len()
            ));
        }
        data.extend(row);
    }
    Ok((n, data))
}

unsafe fn run_matrix_ffi(
    out_json: *mut *mut c_char,
    panic_msg: &str,
    work: impl FnOnce() -> Result<serde_json::Value, String>,
) -> c_int {
    if out_json.is_null() {
        return -1;
    }
    *out_json = core::ptr::null_mut();
    catch_unwind(AssertUnwindSafe(|| match work() {
        Ok(val) => {
            *out_json = to_c_string(val.to_string());
            0
        }
        Err(e) => {
            *out_json = err_json(e);
            -1
        }
    }))
    .unwrap_or_else(|_| {
        *out_json = err_json(panic_msg);
        -1
    })
}

/// Synthesize a D0 PID realizing a JSON square matrix, optionally proving/searching canonical PID.
///
/// # Safety
/// `matrix_json` must be a valid null-terminated UTF-8 C string, and `out_json` must be a
/// non-null writable pointer. When `*out_json` is non-null, caller must free it with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_matrix(
    matrix_json: *const c_char,
    canonical: u8,
    out_json: *mut *mut c_char,
) -> c_int {
    run_matrix_ffi(out_json, "panic in blind_synthesize_matrix", || {
        let s = read_cstr(matrix_json)?;
        let mat = parse_matrix_json(s)?;
        let (syn, proved, branches) = if canonical != 0 {
            let res = canonical_search_matrix(&mat, None, CANONICAL_MAX_BRANCHES)
                .map_err(|e| e.to_string())?;
            (res.synthesis, res.proved, Some(res.branches))
        } else {
            (
                synthesize_matrix_dag(&mat, None).map_err(|e| e.to_string())?,
                false,
                None,
            )
        };
        let mut val = synthesis_json_fields(&syn);
        val["ok"] = serde_json::json!(true);
        val["matrix_hash"] = serde_json::json!(hex16(&mat.hash.0));
        val["canonical"] = serde_json::json!(canonical != 0);
        val["proved"] = serde_json::json!(proved);
        if let Some(b) = branches {
            val["branches"] = serde_json::json!(b);
        }
        Ok(val)
    })
}

/// Synthesize an L0 PID realizing exact 1-step `max(0, A*x)` for a signed `i64` JSON square matrix.
///
/// # Safety
/// `matrix_json` must be a valid null-terminated UTF-8 C string, and `out_json` must be a
/// non-null writable pointer. When `*out_json` is non-null, caller must free it with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_signed_matrix(
    matrix_json: *const c_char,
    canonical: u8,
    out_json: *mut *mut c_char,
) -> c_int {
    run_matrix_ffi(out_json, "panic in blind_synthesize_signed_matrix", || {
        let s = read_cstr(matrix_json)?;
        let (n, data) = parse_signed_matrix_json(s)?;
        let (syn, proved, branches) = if canonical != 0 {
            let res = canonical_search_signed(n, &data, None, CANONICAL_MAX_BRANCHES)
                .map_err(|e| e.to_string())?;
            (res.synthesis, res.proved, Some(res.branches))
        } else {
            (
                synthesize_signed_matrix(n, &data, None).map_err(|e| e.to_string())?,
                false,
                None,
            )
        };
        let mut val = synthesis_json_fields(&syn);
        val["ok"] = serde_json::json!(true);
        val["signed"] = serde_json::json!(true);
        val["limits"] = serde_json::json!("l0");
        val["canonical"] = serde_json::json!(canonical != 0);
        val["proved"] = serde_json::json!(proved);
        if let Some(b) = branches {
            val["branches"] = serde_json::json!(b);
        }
        Ok(val)
    })
}

/// Synthesize a canonical D0 PID realizing a JSON square matrix of nonnegative integers.
///
/// # Safety
/// `matrix_json` must be a valid null-terminated UTF-8 C string, and `out_json` must be a
/// non-null writable pointer. When `*out_json` is non-null, caller must free it with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_synth_matrix_json(
    matrix_json: *const c_char,
    shortest: u8,
    out_json: *mut *mut c_char,
) -> c_int {
    if out_json.is_null() {
        return -1;
    }
    *out_json = core::ptr::null_mut();
    catch_unwind(AssertUnwindSafe(|| {
        let s = match read_cstr(matrix_json) {
            Ok(v) => v,
            Err(e) => {
                *out_json = err_json(e);
                return -1;
            }
        };
        let mat = match parse_matrix_json(s) {
            Ok(m) => m,
            Err(e) => {
                *out_json = err_json(e);
                return -1;
            }
        };
        let mut used_shortest = false;
        let syn = if shortest != 0 {
            if let Some(s_syn) = shortest_matrix_word(&mat, SHORTEST_MAX_STATES, None) {
                used_shortest = true;
                Ok(s_syn)
            } else {
                synthesize_matrix_dag(&mat, None)
            }
        } else {
            synthesize_matrix_dag(&mat, None)
        };
        match syn {
            Ok(syn) => {
                let mut val = synthesis_json_fields(&syn);
                val["ok"] = serde_json::json!(true);
                val["matrix_hash"] = serde_json::json!(hex16(&mat.hash.0));
                val["shortest"] = serde_json::json!(used_shortest);
                *out_json = to_c_string(val.to_string());
                0
            }
            Err(e) => {
                *out_json = err_json(e);
                -1
            }
        }
    }))
    .unwrap_or_else(|_| {
        *out_json = err_json("panic in blind_synth_matrix_json");
        -1
    })
}

fn resynth_leaf_fast_ffi(
    lm: &blind_core::d0::LeafMatrix,
    ops: &[CompactOp],
    width: usize,
) -> Result<MatrixSynthesis, String> {
    if lm.nodes.len() > 32 {
        if let Some(ed) = compile_edge_dd(ops, width, None) {
            if let Ok(syn) = resynthesize_edge_dd(&ed, None) {
                return Ok(syn);
            }
        }
    }
    synthesize_leaf_matrix(lm, None).map_err(|e| e.to_string())
}

fn leaf_v1_json_resp(
    lm: &blind_core::d0::LeafMatrix,
    ops: &[CompactOp],
    do_resynth: bool,
) -> Result<serde_json::Value, String> {
    let mut resp = serde_json::json!({
        "ok": true,
        "width": lm.width,
        "hash_hex": hex16(&lm.hash.0),
        "node_count": lm.nodes.len(),
        "root": lm.root,
        "formatted": format_leaf_matrix(lm),
    });
    if do_resynth {
        resp["synthesis"] = synthesis_json_fields(&resynth_leaf_fast_ffi(lm, ops, lm.width)?);
    }
    Ok(resp)
}

fn edge_v2_json_resp(
    ed: &blind_core::d0::edge_dd::EdgeDd,
    op_count: usize,
    rel_vars: usize,
    do_resynth: bool,
) -> Result<serde_json::Value, String> {
    let qhash = hex16(&ed.hash.0);
    let regions_bound = (1u128 << rel_vars).to_string();
    let mut resp = serde_json::json!({
        "ok": true,
        "mode": "edge_dd_v2",
        "width": ed.width,
        "op_count": op_count,
        "relevant_vars": rel_vars,
        "edge_dd_nodes": ed.node_count(),
        "edge_dd_edges": ed.edge_count(),
        "edge_dd_terminals": 1usize,
        "node_count": ed.node_count(),
        "quotient_hash": qhash,
        "hash_hex": qhash,
        "linear_regions_bound": regions_bound,
        "formatted": format_edge_dd(ed),
    });
    if do_resynth {
        let syn = resynthesize_edge_dd(ed, None).map_err(|e| e.to_string())?;
        resp["synthesis"] = synthesis_json_fields(&syn);
    }
    Ok(resp)
}

fn edge_v3_json_resp(
    ed: &EdgeDdV3,
    op_count: usize,
    rel_vars: usize,
    do_resynth: bool,
) -> Result<serde_json::Value, String> {
    let qhash = ed.quotient_hash();
    let rel_guards = ed.relevant_guards();
    let mut resp = serde_json::json!({
        "ok": true,
        "mode": "edge_dd_v3",
        "width": ed.width,
        "op_count": op_count,
        "relevant_guards": rel_guards,
        "relevant_vars": rel_vars,
        "edge_dd_nodes": ed.node_count(),
        "edge_dd_edges": ed.edge_count(),
        "edge_dd_terminals": 1usize,
        "node_count": ed.node_count(),
        "quotient_hash": qhash,
        "hash_hex": qhash,
        "supports_256": true,
        "linear_regions_bound": pow2_decimal(rel_guards),
    });
    if do_resynth {
        let syn = synthesize_v3(ed, None).map_err(|e| e.to_string())?;
        let mut syn_val = synthesis_json_fields(&syn);
        syn_val["ops_count"] = serde_json::json!(syn.ops.len());
        resp["synthesis"] = syn_val;
    }
    Ok(resp)
}

/// Compile the canonical `LeafMatrix` ROBDD (or `EdgeDd` v2 / `EdgeDd` v3) for a flat D0 PID and
/// optionally resynthesize it.
///
/// `resynth` bitflags (ABI-compatible with `0`/`1`):
/// - bit 0 (`0x01`): resynthesize
/// - bits 1..2 (`(resynth >> 1) & 3`): `0` = `"auto"`, `1` = `"edge_dd_v2"`, `2` = `"leaf_matrix_v1"`, `3` = `"edge_dd_v3"`
///
/// # Safety
/// `pid_dec` must be a valid null-terminated UTF-8 C string, `limits_ptr` must be null or a valid
/// readable `BlindLimitsC`, and `out_json` must be a non-null writable pointer. When `*out_json` is
/// non-null, caller must free it with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_leaf_matrix_json(
    pid_dec: *const c_char,
    limits_ptr: *const BlindLimitsC,
    resynth: u8,
    out_json: *mut *mut c_char,
) -> c_int {
    run_matrix_ffi(out_json, "panic in blind_leaf_matrix_json", || {
        let do_resynth = (resynth & 1) != 0;
        let mode_bits = (resynth >> 1) & 0x03;
        if (resynth >> 3) != 0 {
            return Err(
                "mode must be 'auto', 'edge_dd_v2', 'edge_dd_v3', or 'leaf_matrix_v1'".to_string(),
            );
        }
        let pid_str = read_cstr(pid_dec)?;
        let pid = Nat::from_decimal_str(pid_str)?;
        let limits = if limits_ptr.is_null() {
            Limits::default()
        } else {
            (*limits_ptr).to_limits()?
        };
        let nodes = decode(&pid, &limits, None).map_err(|e| e.to_string())?;
        let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
        if ir.depth > 0 || ir.has_calls {
            return Err("leaf_matrix requires a flat depth-0 program without calls".to_string());
        }
        let raw_ops = ir.flat_ops().unwrap_or(&[]);
        let pruned;
        let ops = if ir.has_deltas {
            pruned = prune_dead_at_cut(raw_ops, ir.width);
            if pruned.iter().any(CompactOp::is_delta) {
                return Err("leaf_matrix does not support programs with live deltas".to_string());
            }
            &pruned[..]
        } else {
            raw_ops
        };
        let rel_vars = count_relevant_guard_vars(ops, ir.width);
        if mode_bits == 3 {
            if rel_vars <= MAX_FFI_EDGE_DD_V3_REL_VARS {
                if let Some(ed) = leaf_matrix_v3(ops, ir.width, None) {
                    return edge_v3_json_resp(&ed, ops.len(), rel_vars, do_resynth);
                }
            }
            return Err(
                "failed to compile EdgeDd v3 (too many guard variables or nodes)".to_string(),
            );
        }
        if mode_bits == 1 {
            if rel_vars <= MAX_FFI_EDGE_DD_REL_VARS {
                if let Some(ed) = compile_edge_dd(ops, ir.width, None) {
                    return edge_v2_json_resp(&ed, ops.len(), rel_vars, do_resynth);
                }
            }
            return Err("failed to compile EdgeDd (too many guard variables or nodes)".to_string());
        }
        if mode_bits == 2 || (mode_bits == 0 && rel_vars <= 8) {
            let cap = if mode_bits == 2 {
                MAX_FFI_LEAF_REL_VARS
            } else {
                8
            };
            let lm = compile_leaf_matrix(ops, ir.width, cap).ok_or_else(|| {
                "failed to compile LeafMatrix (too many guard variables)".to_string()
            })?;
            return leaf_v1_json_resp(&lm, ops, do_resynth);
        }
        if rel_vars <= MAX_FFI_EDGE_DD_REL_VARS {
            if let Some(ed) = compile_edge_dd(ops, ir.width, None) {
                return edge_v2_json_resp(&ed, ops.len(), rel_vars, do_resynth);
            }
            if rel_vars <= MAX_FFI_LEAF_REL_VARS {
                if let Some(lm) = compile_leaf_matrix(ops, ir.width, MAX_FFI_LEAF_REL_VARS) {
                    return leaf_v1_json_resp(&lm, ops, do_resynth);
                }
            }
        } else if rel_vars <= MAX_FFI_EDGE_DD_V3_REL_VARS {
            if let Some(ed) = leaf_matrix_v3(ops, ir.width, None) {
                return edge_v3_json_resp(&ed, ops.len(), rel_vars, do_resynth);
            }
        }
        Err("failed to compile LeafMatrix/EdgeDd (too many guard variables)".to_string())
    })
}

/// Parse a closed-language `LeafMatrix` expression and synthesize a canonical guarded D0 PID.
///
/// # Safety
/// `expr` must be a valid null-terminated UTF-8 C string, and `out_json` must be a non-null
/// writable pointer. When `*out_json` is non-null, caller must free it with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_synth_leaf_matrix_json(
    expr: *const c_char,
    out_json: *mut *mut c_char,
) -> c_int {
    if out_json.is_null() {
        return -1;
    }
    *out_json = core::ptr::null_mut();
    catch_unwind(AssertUnwindSafe(|| {
        let expr_str = match read_cstr(expr) {
            Ok(v) => v,
            Err(e) => {
                *out_json = err_json(e);
                return -1;
            }
        };
        if expr_str.trim_start().starts_with("edgedd(") {
            let ed = match parse_edge_dd(expr_str) {
                Ok(e) => e,
                Err(e) => {
                    *out_json = err_json(e);
                    return -1;
                }
            };
            return match resynthesize_edge_dd(&ed, None) {
                Ok(syn) => {
                    let qhash = hex16(&ed.hash.0);
                    let mut val = synthesis_json_fields(&syn);
                    val["ok"] = serde_json::json!(true);
                    val["mode"] = serde_json::json!("edge_dd_v2");
                    val["principal_width"] = serde_json::json!(ed.width);
                    val["hash_hex"] = serde_json::json!(qhash);
                    val["quotient_hash"] = serde_json::json!(qhash);
                    val["node_count"] = serde_json::json!(ed.node_count());
                    val["edge_dd_nodes"] = serde_json::json!(ed.node_count());
                    val["edge_dd_edges"] = serde_json::json!(ed.edge_count());
                    val["formatted"] = serde_json::json!(format_edge_dd(&ed));
                    *out_json = to_c_string(val.to_string());
                    0
                }
                Err(e) => {
                    *out_json = err_json(e);
                    -1
                }
            };
        }
        let lm = match parse_leaf_matrix(expr_str) {
            Ok(l) => l,
            Err(e) => {
                *out_json = err_json(e);
                return -1;
            }
        };
        match synthesize_leaf_matrix(&lm, None) {
            Ok(syn) => {
                let mut val = synthesis_json_fields(&syn);
                val["ok"] = serde_json::json!(true);
                val["principal_width"] = serde_json::json!(lm.width);
                val["hash_hex"] = serde_json::json!(hex16(&lm.hash.0));
                val["node_count"] = serde_json::json!(lm.nodes.len());
                val["formatted"] = serde_json::json!(format_leaf_matrix(&lm));
                *out_json = to_c_string(val.to_string());
                0
            }
            Err(e) => {
                *out_json = err_json(e);
                -1
            }
        }
    }))
    .unwrap_or_else(|_| {
        *out_json = err_json("panic in blind_synth_leaf_matrix_json");
        -1
    })
}

/// Look up the minimum canonical PID seen in `handle` for a `MatrixHash` (`kind = 1`) or
/// `LeafMatrixHash` (`kind = 2`). Returns `1` if found (`*out_pid_dec` set), `0` if not found,
/// or `-1` on invalid arguments.
///
/// # Safety
/// `handle` must be a valid `PoolHandle` pointer, `hash_hex` must be a valid null-terminated
/// UTF-8 C string, and `out_pid_dec` must be a non-null writable pointer. Caller must free
/// `*out_pid_dec` with `blind_free_cstr` when the return value is `1`.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_lookup_reverse_pid(
    handle: *mut PoolHandle,
    kind: u8,
    hash_hex: *const c_char,
    out_pid_dec: *mut *mut c_char,
) -> c_int {
    if out_pid_dec.is_null() {
        return -1;
    }
    *out_pid_dec = core::ptr::null_mut();
    catch_unwind(AssertUnwindSafe(|| {
        if handle.is_null() {
            return -1;
        }
        let Ok(hex_str) = read_cstr(hash_hex) else {
            return -1;
        };
        let Ok(bytes) = parse_hex16(hex_str) else {
            return -1;
        };
        let bp = &*handle;
        let found = match kind {
            1 => bp.pool.lookup_matrix_pid(&MatrixHash(bytes)),
            2 => bp.pool.lookup_leaf_matrix_pid(&LeafMatrixHash(bytes)),
            _ => return -1,
        };
        match found {
            Some(pid) => {
                *out_pid_dec = to_c_string(pid.to_decimal_string());
                1
            }
            None => 0,
        }
    }))
    .unwrap_or(-1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        blind_free_cstr, blind_pool_analyze_u64, blind_pool_free, blind_pool_new, BlindProgramMetaC,
    };
    use core::ffi::CStr;
    use std::ffi::CString;

    unsafe fn take_and_free(ptr: *mut c_char) -> serde_json::Value {
        assert!(!ptr.is_null());
        let s = CStr::from_ptr(ptr).to_str().unwrap().to_owned();
        blind_free_cstr(ptr);
        serde_json::from_str(&s).unwrap()
    }

    #[test]
    fn synth_leaf_matrix_and_reverse_lookup_ffi_roundtrip() {
        unsafe {
            let mut out: *mut c_char = core::ptr::null_mut();
            let mat = CString::new("[[1,1],[1,0]]").unwrap();
            assert_eq!(blind_synth_matrix_json(mat.as_ptr(), 0, &mut out), 0);
            let v = take_and_free(out);
            assert_eq!(v["ok"], true);
            assert!(v["pid"].as_str().unwrap().parse::<u128>().is_ok());

            let short_mat = CString::new("[[0,1,0],[1,1,1],[0,0,0]]").unwrap();
            assert_eq!(blind_synth_matrix_json(short_mat.as_ptr(), 1, &mut out), 0);
            let vs = take_and_free(out);
            assert_eq!(vs["auxiliaries"], 0);
            assert_eq!(vs["ops"].as_array().unwrap().len(), 3);

            let expr =
                CString::new("lm(width=2) { if v0 ? [[0,1],[1,1]] : [[0,0],[0,0]] }").unwrap();
            assert_eq!(blind_synth_leaf_matrix_json(expr.as_ptr(), &mut out), 0);
            let vl = take_and_free(out);
            assert_eq!(vl["ok"], true);
            let resynth_pid = CString::new(vl["pid"].as_str().unwrap()).unwrap();
            let d0_lim = BlindLimitsC {
                max_depth: -1,
                max_deltas: 0,
                max_variables: -1,
                max_children: -1,
            };
            let rc = blind_leaf_matrix_json(resynth_pid.as_ptr(), &d0_lim, 1, &mut out);
            let vlm = take_and_free(out);
            assert_eq!(rc, 0, "leaf_matrix failed: {vlm}");
            assert_eq!(vlm["ok"], true);
            assert_eq!(vlm["width"], vl["width"]);
            assert!(vlm["synthesis"]["pid"].as_str().is_some());

            let pool = blind_pool_new(0, 0);
            let mut meta = BlindProgramMetaC {
                program_id: 0,
                ir_hash_lo: 0,
                ir_hash_hi: 0,
                width: 0,
                depth: 0,
                flags: 0,
            };
            assert_eq!(
                blind_pool_analyze_u64(pool, 7, -1, -1, -1, -1, -1, &mut meta),
                0
            );
            let pid7_c = CString::new("7").unwrap();
            assert_eq!(
                blind_leaf_matrix_json(pid7_c.as_ptr(), core::ptr::null(), 0, &mut out),
                0
            );
            let _ = take_and_free(out);

            let m_zeros = CString::new("0".repeat(32)).unwrap();
            let mut rev_pid: *mut c_char = core::ptr::null_mut();
            assert_eq!(
                blind_pool_lookup_reverse_pid(pool, 1, m_zeros.as_ptr(), &mut rev_pid),
                0
            );
            assert!(rev_pid.is_null());

            let mhash_hex = {
                let mat7 = NatMatrix::from_d0_ops(
                    blind_ir::lower_tree(
                        &decode(&Nat::from_u64(7), &Limits::default(), None).unwrap(),
                    )
                    .unwrap()
                    .flat_ops()
                    .unwrap(),
                    2,
                );
                CString::new(hex16(&mat7.hash.0)).unwrap()
            };
            assert_eq!(
                blind_pool_lookup_reverse_pid(pool, 1, mhash_hex.as_ptr(), &mut rev_pid),
                1
            );
            let got = CStr::from_ptr(rev_pid).to_str().unwrap().to_owned();
            blind_free_cstr(rev_pid);
            assert_eq!(got, "7");
            blind_pool_free(pool);

            let nat_c = CString::new("[[0,1],[1,1]]").unwrap();
            assert_eq!(blind_synthesize_matrix(nat_c.as_ptr(), 0, &mut out), 0);
            let vn0 = take_and_free(out);
            assert_eq!(
                (vn0["ok"].as_bool(), vn0["canonical"].as_bool()),
                (Some(true), Some(false))
            );

            assert_eq!(blind_synthesize_matrix(nat_c.as_ptr(), 1, &mut out), 0);
            let vn1 = take_and_free(out);
            assert_eq!(
                (vn1["ok"].as_bool(), vn1["canonical"].as_bool()),
                (Some(true), Some(true))
            );
            assert!(vn1["branches"].as_u64().is_some());

            let diff_c = CString::new("[[1,-1],[-1,1]]").unwrap();
            assert_eq!(
                blind_synthesize_signed_matrix(diff_c.as_ptr(), 1, &mut out),
                0
            );
            let vs1 = take_and_free(out);
            assert_eq!(
                (
                    vs1["ok"].as_bool(),
                    vs1["signed"].as_bool(),
                    vs1["limits"].as_str(),
                    vs1["proved"].as_bool(),
                    vs1["auxiliaries"].as_u64()
                ),
                (Some(true), Some(true), Some("l0"), Some(true), Some(0))
            );
            assert_eq!(vs1["ops"].as_array().unwrap().len(), 1);
            assert_eq!(
                blind_synthesize_signed_matrix(diff_c.as_ptr(), 0, &mut out),
                0
            );
            let vs0 = take_and_free(out);
            assert_eq!(
                (vs0["ok"].as_bool(), vs0["canonical"].as_bool()),
                (Some(true), Some(false))
            );
        }
    }
}
