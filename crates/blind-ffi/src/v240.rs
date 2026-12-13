//! Blind v2.4.0 C ABI FFI surface with 100% PyO3 parity:
//! - Wave 73: `blind_render_macro_pyramid_json`, `blind_query_programs_json`,
//!   `blind_trace_genealogy_json`
//! - Wave 74: `blind_build_universal_cts_l0_json`, `blind_eval_universal_cts_l0_json`
//! - Wave 75: `blind_compile_tipl_source_json`

use core::ffi::c_char;
use std::panic::{catch_unwind, AssertUnwindSafe};

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::{
    build_universal_cts_l0 as core_build_universal_cts_l0, encode_cts_cursor,
    eval_universal_cts_l0 as core_eval_universal_cts_l0, export_lean4_universal_cts_soundness,
    query_programs_l0, BlindQuerySpec, CTS_REG_C, CTS_REG_D, CTS_REG_M, DEFAULT_QUERY_LIMIT,
};
use blind_core::tipl_parse::compile_tipl_source as core_compile_tipl_source;
use blind_table::{
    render_macro_pyramid as table_render_macro_pyramid, trace_genealogy as table_trace_genealogy,
    GenealogyQuery, MacroPyramidQuery, TableLimitsKind, DEFAULT_SAMPLE_PER_TILE,
};
use serde_json::{json, Value};

use crate::{err_json, read_cstr, to_c_string};

fn parse_req_obj(cstr: *const c_char) -> Result<Value, String> {
    let raw = unsafe { read_cstr(cstr) }?;
    let val: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if !val.is_object() {
        return Err("query must be a JSON object".to_string());
    }
    Ok(val)
}

fn parse_u64_field(v: Option<&Value>, default_val: u64, name: &str) -> Result<u64, String> {
    match v {
        None | Some(Value::Null) => Ok(default_val),
        Some(Value::Number(n)) => n
            .as_u64()
            .ok_or_else(|| format!("{name} must be a nonnegative u64")),
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .map_err(|e| format!("invalid {name}: {e}")),
        _ => Err(format!("{name} must be a nonnegative integer or decimal string")),
    }
}

fn parse_opt_usize_field(v: Option<&Value>, name: &str) -> Result<Option<usize>, String> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => {
            let u = n
                .as_u64()
                .ok_or_else(|| format!("{name} must be a nonnegative integer"))?;
            usize::try_from(u)
                .map(Some)
                .map_err(|_| format!("{name} exceeds usize"))
        }
        _ => Err(format!("{name} must be a nonnegative integer or null")),
    }
}

fn parse_usize_field(v: Option<&Value>, default_val: usize, name: &str) -> Result<usize, String> {
    Ok(parse_opt_usize_field(v, name)?.unwrap_or(default_val))
}

fn parse_opt_bool_field(v: Option<&Value>, name: &str) -> Result<Option<bool>, String> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        _ => Err(format!("{name} must be a boolean or null")),
    }
}

fn parse_limits_val(v: Option<&Value>, default_limits: Limits) -> Result<Limits, String> {
    match v {
        None => Ok(default_limits),
        Some(Value::Null) => Ok(Limits::default()),
        Some(Value::String(s)) => match s.trim().to_ascii_lowercase().as_str() {
            "l0" => Ok(Limits::l0()),
            "d0" => Ok(Limits::d0()),
            "canonical" | "full" | "default" | "unlimited" => Ok(Limits::default()),
            other => Err(format!(
                "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
            )),
        },
        Some(Value::Object(map)) => {
            let opt_u64 = |k: &str| -> Result<Option<u64>, String> {
                match map.get(k) {
                    None | Some(Value::Null) => Ok(None),
                    Some(x) => x
                        .as_u64()
                        .map(Some)
                        .ok_or_else(|| format!("limits.{k} must be a nonnegative integer")),
                }
            };
            let lim = Limits {
                max_depth: opt_u64("max_depth")?,
                max_deltas: opt_u64("max_deltas")?,
                max_variables: opt_u64("max_variables")?,
                max_children: opt_u64("max_children")?,
            };
            lim.validate().map_err(|e| e.to_string())?;
            Ok(lim)
        }
        Some(_) => Err("limits must be 'l0', 'd0', 'canonical', a Limits object, or null".into()),
    }
}

fn parse_table_limits_val(v: Option<&Value>) -> Result<TableLimitsKind, String> {
    let lim = parse_limits_val(v, Limits::l0())?;
    if lim == Limits::l0() {
        Ok(TableLimitsKind::L0)
    } else if lim == Limits::d0() {
        Ok(TableLimitsKind::D0)
    } else if lim == Limits::default() {
        Ok(TableLimitsKind::Canonical)
    } else {
        Err("genealogy limits must be 'l0', 'd0', or 'canonical'".to_string())
    }
}

fn parse_pid_dec(v: &Value) -> Result<String, String> {
    let s = match v {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "pid must be a positive integer".to_string())?,
        _ => return Err("pid must be a positive integer or decimal string".to_string()),
    };
    let pid = Nat::from_decimal_str(&s).map_err(|e| format!("invalid pid: {e}"))?;
    if pid.is_zero() {
        return Err("pid must be >= 1".to_string());
    }
    Ok(pid.to_decimal_string())
}

fn parse_state_dec(v: &Value) -> Result<Vec<String>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| "state must be an array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let nat = match item {
            Value::Number(n) => n
                .as_u64()
                .map(Nat::from_u64)
                .ok_or_else(|| format!("state[{i}] must be a nonnegative integer"))?,
            Value::String(s) => Nat::from_decimal_str(s.trim())
                .map_err(|e| format!("invalid state[{i}]: {e}"))?,
            _ => return Err(format!("state[{i}] must be a nonnegative integer or string")),
        };
        out.push(nat.to_decimal_string());
    }
    Ok(out)
}

fn ok_report(report: Value) -> *mut c_char {
    to_c_string(json!({ "ok": true, "report": report }).to_string())
}

/// Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_render_macro_pyramid_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let p0 = match parse_u64_field(req.get("p0"), 1, "p0") {
            Ok(v) if v >= 1 => v,
            Ok(_) => return err_json("p0 must be >= 1"),
            Err(e) => return err_json(e),
        };
        let total_span = match parse_u64_field(req.get("total_span"), 10_000, "total_span") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let num_tiles = match parse_usize_field(req.get("num_tiles"), 32, "num_tiles") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let sample_per_tile = match parse_usize_field(
            req.get("sample_per_tile"),
            DEFAULT_SAMPLE_PER_TILE,
            "sample_per_tile",
        ) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let include_phase_sample = req
            .get("include_phase_sample")
            .and_then(Value::as_bool)
            .unwrap_or(false);

        let query = MacroPyramidQuery {
            p0,
            total_span,
            num_tiles,
            sample_per_tile,
            include_phase_sample,
        };
        let report = table_render_macro_pyramid(&query);
        match serde_json::to_value(&report) {
            Ok(v) => ok_report(v),
            Err(e) => err_json(format!("serialize failed: {e}")),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_render_macro_pyramid_json"))
}

/// Structured program search over L0 PIDs `[start, start + count)`.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_query_programs_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let start = match parse_u64_field(req.get("start"), 1, "start") {
            Ok(v) if v >= 1 => v,
            Ok(_) => return err_json("start must be >= 1"),
            Err(e) => return err_json(e),
        };
        let count = match parse_u64_field(req.get("count"), 1_000, "count") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let prime_only = req
            .get("prime_only")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let min_width = match parse_opt_usize_field(req.get("min_width"), "min_width") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let max_width = match parse_opt_usize_field(req.get("max_width"), "max_width") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let min_ops = match parse_opt_usize_field(req.get("min_ops"), "min_ops") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let max_ops = match parse_opt_usize_field(req.get("max_ops"), "max_ops") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let require_delta = match parse_opt_bool_field(req.get("require_delta"), "require_delta") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let require_guard = match parse_opt_bool_field(req.get("require_guard"), "require_guard") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
        let stop_var = match parse_usize_field(stop_val, 0, "stop_variable") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let limit = match parse_usize_field(req.get("limit"), DEFAULT_QUERY_LIMIT, "limit") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };

        let spec = BlindQuerySpec {
            start,
            count,
            prime_only,
            min_width,
            max_width,
            min_ops,
            max_ops,
            zero_test_only: req
                .get("zero_test_only")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            monotone_only: req
                .get("monotone_only")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            require_delta,
            require_guard,
            require_phase_mixed: req
                .get("require_phase_mixed")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            require_never_all: req
                .get("require_never_all")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            require_age_tube: req
                .get("require_age_tube")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            stop_var,
            limit,
        };
        let report = query_programs_l0(&spec);
        match serde_json::to_value(&report) {
            Ok(v) => ok_report(v),
            Err(e) => err_json(format!("serialize failed: {e}")),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_query_programs_json"))
}

/// Trace the unified past-age, phase-atlas, fate, and ancestor/future genealogy graph.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_trace_genealogy_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(pid_v) = req.get("pid") else {
            return err_json("missing required field 'pid'");
        };
        let pid = match parse_pid_dec(pid_v) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let Some(st_v) = req.get("state") else {
            return err_json("missing required field 'state'");
        };
        let state = match parse_state_dec(st_v) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
        let stop_var = match parse_usize_field(stop_val, 0, "stop_variable") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let limits = match parse_table_limits_val(req.get("limits")) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let past_depth = match parse_usize_field(req.get("past_depth"), 4, "past_depth") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let max_past_nodes =
            match parse_usize_field(req.get("max_past_nodes"), 32, "max_past_nodes") {
                Ok(v) => v,
                Err(e) => return err_json(e),
            };
        let future_steps = match parse_usize_field(req.get("future_steps"), 8, "future_steps") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };

        let query = GenealogyQuery {
            pid,
            state,
            stop_var,
            limits,
            past_depth,
            max_past_nodes,
            future_steps,
        };
        match table_trace_genealogy(&query) {
            Ok(report) => match serde_json::to_value(&report) {
                Ok(v) => ok_report(v),
                Err(e) => err_json(format!("serialize failed: {e}")),
            },
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_trace_genealogy_json"))
}

/// Build the 785-bit guardless Universal Cyclic Tag System L0 record.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_cts_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let univ = match core_build_universal_cts_l0() {
            Ok(u) => u,
            Err(e) => return err_json(e),
        };
        let lean4_src = if lean4 {
            match export_lean4_universal_cts_soundness() {
                Ok(s) => Some(s),
                Err(e) => return err_json(e),
            }
        } else {
            None
        };
        ok_report(json!({
            "pid": univ.compiled.pid_dec,
            "pid_bits": univ.compiled.pid_bits,
            "pid_digits": univ.compiled.pid_dec.len(),
            "width": univ.compiled.width,
            "ops_count": univ.compiled.ops_count,
            "guard_count": univ.compiled.guard_count,
            "num_regs": univ.num_regs,
            "num_states": univ.program.len(),
            "lean4": lean4_src,
        }))
    }))
    .unwrap_or_else(|_| err_json("panic in blind_build_universal_cts_l0_json"))
}

/// Evaluate a Cyclic Tag System `(productions, init_bits)` on the Universal CTS L0 PID.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_eval_universal_cts_l0_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prods_arr) = req.get("productions").and_then(Value::as_array) else {
            return err_json("missing required array field 'productions'");
        };
        let mut prods = Vec::with_capacity(prods_arr.len());
        for (i, item) in prods_arr.iter().enumerate() {
            let Some(s) = item.as_str() else {
                return err_json(format!("productions[{i}] must be a string"));
            };
            prods.push(s);
        }
        let Some(init_bits) = req.get("init_bits").and_then(Value::as_str) else {
            return err_json("missing required string field 'init_bits'");
        };
        let max_steps = match parse_usize_field(req.get("max_steps"), 50_000, "max_steps") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let res = match core_eval_universal_cts_l0(&prods, init_bits, max_steps) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        let exact_match = res.pool_agreed
            && res.halted == res.reference.halted
            && res.control_token_sum == Nat::ONE
            && res.shadow_token_sum.is_zero()
            && if res.halted {
                res.final_regs[CTS_REG_D].is_zero()
                    && res.final_regs[CTS_REG_M].is_zero()
                    && encode_cts_cursor(&prods, res.reference.prod_idx)
                        .is_ok_and(|exp_c| res.final_regs[CTS_REG_C] == exp_c)
            } else {
                true
            };
        ok_report(json!({
            "halted": res.halted,
            "final_d": res.final_regs[CTS_REG_D].to_decimal_string(),
            "final_m": res.final_regs[CTS_REG_M].to_decimal_string(),
            "ref_halted": res.reference.halted,
            "ref_steps": res.reference.steps,
            "passes_used": res.tipl_passes,
            "exact_match": exact_match,
        }))
    }))
    .unwrap_or_else(|_| err_json("panic in blind_eval_universal_cts_l0_json"))
}

/// Compile readable TIPL source into a canonical `pid-tree-v1` program report.
///
/// # Safety
/// `query_json` must be a valid null-terminated UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_compile_tipl_source_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(source) = req.get("source").and_then(Value::as_str) else {
            return err_json("missing required string field 'source'");
        };
        let lim = match parse_limits_val(req.get("limits"), Limits::default()) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let reduce_l1 = req
            .get("reduce_l1")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        match core_compile_tipl_source(source, &lim, reduce_l1) {
            Ok(rep) => match serde_json::to_value(&rep) {
                Ok(v) => ok_report(v),
                Err(e) => err_json(format!("serialize failed: {e}")),
            },
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in blind_compile_tipl_source_json"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ffi::CStr;
    use std::ffi::CString;

    fn call_ffi(
        f: unsafe extern "C" fn(*const c_char) -> *mut c_char,
        payload: Value,
    ) -> Value {
        let c = CString::new(payload.to_string()).unwrap();
        let ptr = unsafe { f(c.as_ptr()) };
        assert!(!ptr.is_null());
        let s = unsafe { CStr::from_ptr(ptr).to_str().unwrap().to_owned() };
        unsafe { crate::blind_free_cstr(ptr) };
        let v: Value = serde_json::from_str(&s).unwrap();
        assert_eq!(v["ok"], true, "FFI call failed: {s}");
        v["report"].clone()
    }

    #[test]
    fn v240_ffi_roundtrip_all_six_symbols() {
        let pyr = call_ffi(
            blind_render_macro_pyramid_json,
            json!({"p0": 1, "total_span": 1000, "num_tiles": 4, "sample_per_tile": 16, "include_phase_sample": true}),
        );
        assert_eq!(pyr["total_scanned"], 1000);
        assert_eq!(pyr["num_tiles"], 4);

        let qry = call_ffi(
            blind_query_programs_json,
            json!({"start": 6000, "count": 2000, "prime_only": true, "require_age_tube": true, "limit": 16}),
        );
        assert_eq!(qry["scanned"], 2000);
        assert!(qry["hits"].as_array().unwrap().len() >= 3);

        let gen = call_ffi(
            blind_trace_genealogy_json,
            json!({"pid": "6399", "state": ["3", "1000000000000000000", "0"], "limits": "l0"}),
        );
        assert_eq!(gen["exact_age"], "333333333333333334");
        assert_eq!(gen["primordial"], json!(["2", "0", "1"]));
        assert_eq!(gen["phase"], "Diverges");

        let cts = call_ffi(blind_build_universal_cts_l0_json, json!({"lean4": false}));
        assert_eq!(cts["pid_bits"], 785);
        assert_eq!(cts["guard_count"], 0);
        assert_eq!(cts["ops_count"], 52);
        assert_eq!(cts["width"], 38);

        let ev = call_ffi(
            blind_eval_universal_cts_l0_json,
            json!({"productions": ["0", ""], "init_bits": "1", "max_steps": 50000}),
        );
        assert_eq!(ev["halted"], true);
        assert_eq!(ev["exact_match"], true);

        let comp = call_ffi(
            blind_compile_tipl_source_json,
            json!({"source": "CALL (0) { (1) -> () }", "limits": "canonical", "reduce_l1": true}),
        );
        assert_eq!(comp["pid"], "19");
        assert_eq!(comp["l1_reduction"]["regime"], "IdempotentPreGuard");
    }
}
