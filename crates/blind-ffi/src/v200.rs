//! Wave 60B (Blind v2.0.0) C ABI FFI surface returning exact PyO3-parity JSON:
//! - `blind_render_table_window_json`
//! - `blind_inspect_table_cell_json`
//! - `blind_build_prime_atlas_json`
//! - `blind_inverse_search_primes_json`
//! - `blind_certify_gf2_circuit_json`
//! - `blind_synthesize_gf2_v3_json`
//! - `blind_decide_bb_tm_json`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::circuit::{
    certify_gf2_circuit as core_certify_gf2, export_gf2_wide_circuit_lean4,
    synthesize_gf2_v3 as core_synth_gf2_v3, verify_gf2_circuit_wide, Gf2SynthOptions,
};
use blind_core::its::decide_bb_tm as core_decide_bb_tm;
use blind_ir::{lower_tree, prime_factorize_l0, CompactOp};
use blind_store::{
    inverse_search_primes as store_inverse_search_primes,
    inverse_search_primes_batch as store_inverse_search_primes_batch,
    inverse_search_primes_partial as store_inverse_search_primes_partial,
    inverse_search_primes_partial_batch as store_inverse_search_primes_partial_batch,
    InversePrimeResult, PrimeAtlas,
};
use blind_table::{
    inspect_table_cell as table_inspect_cell, render_table_window as table_render_window,
    TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
};
use core::ffi::c_char;
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string};

fn parse_coord(s: &str) -> Result<TableCoord, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "godel" | "gödel" => Ok(TableCoord::Godel),
        "morton" | "zorder" | "z_order" => Ok(TableCoord::Morton),
        other => Err(format!(
            "unknown coord {other:?}; expected 'godel' or 'morton'"
        )),
    }
}

fn coord_str(c: TableCoord) -> &'static str {
    match c {
        TableCoord::Godel => "godel",
        TableCoord::Morton => "morton",
    }
}

fn parse_limits_kind(s: &str) -> Result<TableLimitsKind, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok(TableLimitsKind::L0),
        "d0" => Ok(TableLimitsKind::D0),
        "canonical" | "full" | "default" | "unlimited" => Ok(TableLimitsKind::Canonical),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        )),
    }
}

fn limits_str(k: TableLimitsKind) -> &'static str {
    match k {
        TableLimitsKind::L0 => "l0",
        TableLimitsKind::D0 => "d0",
        TableLimitsKind::Canonical => "canonical",
    }
}

fn parse_mode(s: &str, horizon: u64) -> Result<(TableMode, &'static str), String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "one_step" | "onestep" | "step" => Ok((TableMode::OneStep, "one_step")),
        "horizon" | "t_step" => Ok((TableMode::Horizon(horizon), "horizon")),
        "fate" => Ok((TableMode::Fate, "fate")),
        "past" | "preimage" | "goe" => Ok((TableMode::Past, "past")),
        "age" | "past_age" => Ok((TableMode::Age, "age")),
        other => Err(format!(
            "unknown mode {other:?}; expected 'one_step', 'horizon', 'fate', 'past', or 'age'"
        )),
    }
}

fn parse_decimal_string_field(val: &Value, key: &str, default: &str) -> Result<String, String> {
    match val.get(key) {
        None | Some(Value::Null) => Ok(default.to_string()),
        Some(Value::String(s)) => Ok(s.trim().to_string()),
        Some(Value::Number(n)) => Ok(n.to_string()),
        Some(_) => Err(format!(
            "{key} must be a nonnegative integer or decimal string"
        )),
    }
}

fn parse_u128_str(s: &str) -> Result<u128, String> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).map_err(|e| format!("invalid hex u128 {t:?}: {e}"))
    } else {
        t.parse::<u128>()
            .map_err(|e| format!("invalid decimal u128 {t:?}: {e}"))
    }
}

fn parse_u128_value(v: &Value, ctx: &str) -> Result<u128, String> {
    match v {
        Value::Number(n) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| format!("{ctx} must be a nonnegative integer")),
        Value::String(s) => parse_u128_str(s),
        _ => Err(format!("{ctx} must be an integer or numeric string")),
    }
}

fn encode_l0_ops_pid(ops: &[CompactOp]) -> Option<String> {
    if ops.is_empty() {
        return None;
    }
    let nodes: Vec<Node> = ops
        .iter()
        .map(|op| {
            Node::Ordinary(Row::new(
                SmallVec::from_slice(op.src_slice()),
                SmallVec::from_slice(op.guard_slice()),
                SmallVec::from_slice(op.target_slice()),
            ))
        })
        .collect();
    codec_encode(&nodes, &Limits::l0())
        .ok()
        .map(|(pid, _)| pid.to_decimal_string())
}

fn extract_prime_factor_pids(pid_str: &str, limits: TableLimitsKind) -> Vec<String> {
    let Ok(pid) = Nat::from_decimal_str(pid_str) else {
        return Vec::new();
    };
    let Ok(nodes) = codec_decode(&pid, &limits.to_limits(), None) else {
        return Vec::new();
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return Vec::new();
    };
    let Some(ops) = ir.flat_ops() else {
        return Vec::new();
    };
    if ops.is_empty() {
        return Vec::new();
    }
    let fact = prime_factorize_l0(ops, ir.width);
    fact.factors
        .iter()
        .filter_map(|f| encode_l0_ops_pid(&f.normal_form.ops))
        .collect()
}

fn parse_matrix_rows_u128(rows_val: &Value, cols: usize) -> Result<Vec<u128>, String> {
    let arr = rows_val
        .as_array()
        .ok_or_else(|| "matrix_rows must be an array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for (r, item) in arr.iter().enumerate() {
        if let Some(bits) = item.as_array() {
            if bits.len() != cols {
                return Err(format!(
                    "matrix_rows[{r}] length {} != cols {cols}",
                    bits.len()
                ));
            }
            let mut mask = 0u128;
            for (c, b) in bits.iter().enumerate() {
                let v = b
                    .as_u64()
                    .ok_or_else(|| format!("matrix_rows[{r}][{c}] must be 0 or 1"))?;
                if v > 1 {
                    return Err(format!("matrix_rows[{r}][{c}] = {v} is not in {{0, 1}}"));
                }
                if v == 1 && c < 128 {
                    mask |= 1u128 << c;
                }
            }
            out.push(mask);
        } else {
            out.push(parse_u128_value(item, &format!("matrix_rows[{r}]"))?);
        }
    }
    Ok(out)
}

pub(crate) fn parse_table_window_request(
    raw: &str,
) -> Result<(TableWindowQuery, &'static str, u64, usize), String> {
    let req: Value = match serde_json::from_str::<Value>(raw) {
        Ok(v) if v.is_object() => v,
        Ok(_) => return Err("query must be a JSON object".to_string()),
        Err(e) => return Err(format!("invalid JSON: {e}")),
    };
    let p0 = parse_decimal_string_field(&req, "p0", "1")?;
    let s0 = parse_decimal_string_field(&req, "s0", "1")?;
    let rows = req.get("rows").and_then(Value::as_u64).unwrap_or(64) as usize;
    let cols = req.get("cols").and_then(Value::as_u64).unwrap_or(64) as usize;
    let coord = parse_coord(req.get("coord").and_then(Value::as_str).unwrap_or("godel"))?;
    let horizon = match req.get("horizon") {
        None | Some(Value::Null) => 1u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "horizon must be a nonnegative integer fitting in u64".to_string())?,
    };
    let (mode, mode_name) = parse_mode(
        req.get("mode")
            .and_then(Value::as_str)
            .unwrap_or("one_step"),
        horizon,
    )?;
    let limits = parse_limits_kind(req.get("limits").and_then(Value::as_str).unwrap_or("l0"))?;
    let prime_only = req
        .get("prime_only")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let morton_width = req.get("morton_width").and_then(Value::as_u64).unwrap_or(4) as usize;
    let fate_max_steps = req
        .get("fate_max_steps")
        .and_then(Value::as_u64)
        .map(|v| v.min(u64::from(u32::MAX)) as u32);

    let query = TableWindowQuery {
        p0,
        rows,
        s0,
        cols,
        coord,
        mode,
        limits,
        prime_only,
        fate_max_steps,
    };
    Ok((query, mode_name, horizon, morton_width))
}

pub(crate) fn table_coord_label(c: TableCoord) -> &'static str {
    coord_str(c)
}

pub(crate) fn table_limits_label(k: TableLimitsKind) -> &'static str {
    limits_str(k)
}

/// Render an exact 2D window of La Gran Tabla from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_render_table_window_json(query_json: *const c_char) -> *mut c_char {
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
            "coord": coord_str(res.coord),
            "mode": mode_name,
            "horizon": horizon,
            "limits": limits_str(res.limits),
            "prime_only": prime_only,
            "morton_width": morton_width,
            "pids": res.pids,
            "codes": res.codes,
            "magnitudes": res.magnitudes,
            "stats": res.stats,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_render_table_window_json"))
}

/// Inspect a single cell `(pid, s)` of La Gran Tabla from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inspect_table_cell_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let pid = match parse_decimal_string_field(&req, "pid", "1") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let s = match parse_decimal_string_field(&req, "s", "1") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let coord = match parse_coord(req.get("coord").and_then(Value::as_str).unwrap_or("godel")) {
            Ok(c) => c,
            Err(e) => return err_json(e),
        };
        let horizon = match req.get("horizon") {
            None | Some(Value::Null) => 1u64,
            Some(v) => match v.as_u64() {
                Some(h) => h,
                None => return err_json("horizon must be a nonnegative integer fitting in u64"),
            },
        };
        let mode = if let Some(m_str) = req.get("mode").and_then(Value::as_str) {
            match parse_mode(m_str, horizon) {
                Ok((m, _)) => m,
                Err(e) => return err_json(e),
            }
        } else if horizon != 1 {
            TableMode::Horizon(horizon)
        } else {
            TableMode::OneStep
        };
        let limits =
            match parse_limits_kind(req.get("limits").and_then(Value::as_str).unwrap_or("l0")) {
                Ok(l) => l,
                Err(e) => return err_json(e),
            };
        let morton_width = req.get("morton_width").and_then(Value::as_u64).unwrap_or(4) as usize;
        let fate_max_steps = req
            .get("fate_max_steps")
            .and_then(Value::as_u64)
            .map(|v| v.min(u64::from(u32::MAX)) as u32);

        let query = TableCellQuery {
            pid,
            s,
            coord,
            mode,
            limits,
            fate_max_steps,
        };
        let detail = match table_inspect_cell(&query) {
            Ok(d) => d,
            Err(e) => return err_json(e),
        };
        let factor_pids = extract_prime_factor_pids(&detail.pid, limits);
        let report = json!({
            "pid": detail.pid,
            "s": detail.s,
            "coord": coord_str(detail.coord),
            "horizon": horizon,
            "limits": limits_str(limits),
            "morton_width": morton_width,
            "tree_repr": detail.tree_repr,
            "width": detail.width,
            "ops_count": detail.ops_count,
            "is_prime": detail.is_prime,
            "prime_factor_count": detail.prime_factors,
            "prime_factors": factor_pids,
            "state_in": detail.state_in,
            "state_out": detail.state_out,
            "delta": detail.delta,
            "multiplier_num": detail.multiplier_num,
            "multiplier_den": detail.multiplier_den,
            "is_identity": detail.is_identity,
            "fate": detail.fate,
            "fate_detail": detail.fate_detail,
            "next_s_preview": detail.next_s_preview,
            "in_degree_kind": detail.in_degree_kind,
            "in_degree_count": detail.in_degree_count,
            "predecessors_sample": detail.predecessors_sample,
            "row_goe_permille": detail.row_goe_permille,
            "backward_basin_depth": detail.backward_basin_depth,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_inspect_table_cell_json"))
}

/// Build an exact irreducible `PrimeAtlas` over `[p0, p0 + count)` and return stats + entries JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_prime_atlas_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let (p0, count, limits) = match parse_atlas_range(&req) {
            Ok(range) => range,
            Err(e) => return err_json(e),
        };

        let atlas = PrimeAtlas::build_range(p0, count, limits);
        let st = atlas.stats();
        let entries_json: Vec<Value> = atlas
            .entries()
            .iter()
            .map(|e| {
                json!({
                    "pid": e.pid_decimal(),
                    "width": e.width,
                    "ops_count": e.ops_count,
                    "strict_hash": format!("{:016x}", e.strict_hash),
                    "behavioral_hash": format!("{:016x}", e.behavioral_hash),
                    "is_zero_test_capable": e.is_zero_test_capable,
                    "is_conservative": e.is_conservative,
                    "goe_permille": e.goe_permille,
                    "finite_basin_depth": e.finite_basin_depth,
                    "engine_class": e.engine_class,
                })
            })
            .collect();
        let report = json!({
            "p0": p0.to_string(),
            "count": count,
            "limits": atlas.limits_kind(),
            "scanned_pids": st.scanned_pids,
            "entry_count": st.entry_count,
            "zero_test_capable_count": st.zero_test_capable_count,
            "monotone_count": st.monotone_count,
            "conservative_count": st.conservative_count,
            "dissipative_count": st.dissipative_count,
            "mean_goe_permille": st.mean_goe_permille,
            "saturated_basin_count": st.saturated_basin_count,
            "distinct_strict_hashes": st.distinct_strict_hashes,
            "distinct_behavioral_hashes": st.distinct_behavioral_hashes,
            "max_width": st.max_width,
            "max_ops_count": st.max_ops_count,
            "engine_class_counts": st.engine_class_counts,
            "entries": entries_json,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_build_prime_atlas_json"))
}

type PrimePairs = Vec<(Vec<u64>, Vec<u64>)>;
type PartialPrimePairs = Vec<(Vec<u64>, Vec<Option<u64>>)>;

fn parse_atlas_range(req: &Value) -> Result<(u128, u64, &'static str), String> {
    let p0 = match req.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_value(v, "p0")?,
    };
    let count = match req.get("count") {
        None | Some(Value::Null) => 10_000u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?,
    };
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    let limits_raw = match req.get("limits") {
        None | Some(Value::Null) => "l0",
        Some(v) => v
            .as_str()
            .ok_or_else(|| "limits must be a string".to_string())?,
    };
    let limits = limits_str(parse_limits_kind(limits_raw)?);
    Ok((p0, count, limits))
}

fn parse_prime_pairs(value: &Value, field: &str) -> Result<(PartialPrimePairs, bool), String> {
    let arr = value
        .as_array()
        .ok_or_else(|| format!("missing required array field '{field}'"))?;
    let mut pairs = Vec::with_capacity(arr.len());
    let mut has_wildcard = false;
    for (idx, p) in arr.iter().enumerate() {
        let Some(pair_arr) = p.as_array().filter(|a| a.len() == 2) else {
            return Err(format!(
                "{field}[{idx}] must be a 2-element array [in, out]"
            ));
        };
        let in_arr = pair_arr[0]
            .as_array()
            .ok_or_else(|| format!("{field}[{idx}].in must be an array"))?;
        let inp: Vec<u64> = in_arr
            .iter()
            .enumerate()
            .map(|(j, x)| {
                x.as_u64()
                    .ok_or_else(|| format!("{field}[{idx}].in[{j}] must be a nonnegative u64"))
            })
            .collect::<Result<_, _>>()?;
        let out_arr = pair_arr[1]
            .as_array()
            .ok_or_else(|| format!("{field}[{idx}].out must be an array"))?;
        let mut out = Vec::with_capacity(out_arr.len());
        for (j, x) in out_arr.iter().enumerate() {
            if x.is_null() {
                has_wildcard = true;
                out.push(None);
            } else {
                let u = x.as_u64().ok_or_else(|| {
                    format!("{field}[{idx}].out[{j}] must be a nonnegative u64 or null")
                })?;
                out.push(Some(u));
            }
        }
        pairs.push((inp, out));
    }
    Ok((pairs, has_wildcard))
}

fn partial_to_exact_pairs(pairs: PartialPrimePairs) -> PrimePairs {
    pairs
        .into_iter()
        .map(|(inp, out)| (inp, out.into_iter().map(Option::unwrap).collect()))
        .collect()
}

fn inverse_result_json(res: InversePrimeResult, atlas: &PrimeAtlas) -> Value {
    json!({
        "found": res.found,
        "pid": res.pid,
        "kind": res.kind,
        "factor_pids": res.factor_pids,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
        "atlas_entries": atlas.len(),
        "limits": atlas.limits_kind(),
    })
}

/// Compositional inverse program synthesis over `PrimeAtlas` from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_primes_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let (p0, count, limits) = match parse_atlas_range(&req) {
            Ok(range) => range,
            Err(e) => return err_json(e),
        };
        let max_compose_depth = req
            .get("max_compose_depth")
            .and_then(Value::as_u64)
            .unwrap_or(2) as usize;
        let Some(pairs_val) = req.get("pairs") else {
            return err_json("missing required array field 'pairs'");
        };
        let (pairs, has_wildcard) = match parse_prime_pairs(pairs_val, "pairs") {
            Ok(p) => p,
            Err(e) => return err_json(e),
        };

        let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
        let res = if has_wildcard {
            store_inverse_search_primes_partial(&atlas, &pairs, max_compose_depth)
        } else {
            let exact = partial_to_exact_pairs(pairs);
            store_inverse_search_primes(&atlas, &exact, max_compose_depth)
        };
        let report = inverse_result_json(res, &atlas);
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_inverse_search_primes_json"))
}

/// Ordered batch compositional inverse program synthesis sharing one `PrimeAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_primes_batch_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let (p0, count, limits) = match parse_atlas_range(&req) {
            Ok(range) => range,
            Err(e) => return err_json(e),
        };
        let max_compose_depth = req
            .get("max_compose_depth")
            .and_then(Value::as_u64)
            .unwrap_or(2) as usize;
        let Some(queries_arr) = req.get("queries").and_then(Value::as_array) else {
            return err_json("missing required array field 'queries'");
        };
        let mut queries = Vec::with_capacity(queries_arr.len());
        let mut any_wildcard = false;
        for (qi, qv) in queries_arr.iter().enumerate() {
            match parse_prime_pairs(qv, &format!("queries[{qi}]")) {
                Ok((p, wc)) => {
                    any_wildcard |= wc;
                    queries.push(p);
                }
                Err(e) => return err_json(e),
            }
        }
        if queries.is_empty() {
            return to_c_string(json!({ "ok": true, "report": [] }).to_string());
        }
        let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
        let results = if any_wildcard {
            store_inverse_search_primes_partial_batch(&atlas, &queries, max_compose_depth)
        } else {
            let exact: Vec<PrimePairs> = queries.into_iter().map(partial_to_exact_pairs).collect();
            store_inverse_search_primes_batch(&atlas, &exact, max_compose_depth)
        };
        let report: Vec<Value> = results
            .into_iter()
            .map(|r| inverse_result_json(r, &atlas))
            .collect();
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_inverse_search_primes_batch_json"))
}

/// Independently verify and optionally emit a Lean 4.36.0 proof for an external GF(2) XOR circuit.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_certify_gf2_circuit_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let Some(cols) = req.get("cols").and_then(Value::as_u64).map(|v| v as usize) else {
            return err_json("missing required integer field 'cols'");
        };
        let Some(rows_val) = req.get("matrix_rows") else {
            return err_json("missing required array field 'matrix_rows'");
        };
        let matrix_rows = match parse_matrix_rows_u128(rows_val, cols) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(ops_arr) = req.get("ops").and_then(Value::as_array) else {
            return err_json("missing required array field 'ops'");
        };
        let mut ops: Vec<(usize, usize)> = Vec::with_capacity(ops_arr.len());
        for (i, item) in ops_arr.iter().enumerate() {
            let Some(pair) = item.as_array().filter(|a| a.len() == 2) else {
                return err_json(format!("ops[{i}] must be a 2-element array [lhs, rhs]"));
            };
            let (Some(lhs), Some(rhs)) = (pair[0].as_u64(), pair[1].as_u64()) else {
                return err_json(format!("ops[{i}] operands must be nonnegative integers"));
            };
            ops.push((lhs as usize, rhs as usize));
        }
        let Some(outs_arr) = req.get("outputs").and_then(Value::as_array) else {
            return err_json("missing required array field 'outputs'");
        };
        let mut outputs: Vec<usize> = Vec::with_capacity(outs_arr.len());
        for (i, item) in outs_arr.iter().enumerate() {
            let Some(w) = item.as_u64() else {
                return err_json(format!("outputs[{i}] must be a nonnegative integer"));
            };
            outputs.push(w as usize);
        }
        let emit_lean4 = req
            .get("emit_lean4")
            .and_then(Value::as_bool)
            .unwrap_or(true);

        let res = core_certify_gf2(&matrix_rows, cols, &ops, &outputs, emit_lean4);
        let report = match serde_json::to_value(&res) {
            Ok(v) => v,
            Err(e) => return err_json(format!("serialize error: {e}")),
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_certify_gf2_circuit_json"))
}

/// Synthesize a `GF(2)` XOR circuit via Wave 59A v3 algebraic rewriter (`cols <= 128`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_gf2_v3_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(query_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let req: Value = match serde_json::from_str::<Value>(raw) {
            Ok(v) if v.is_object() => v,
            Ok(_) => return err_json("query must be a JSON object"),
            Err(e) => return err_json(format!("invalid JSON: {e}")),
        };
        let Some(mat_arr) = req.get("matrix").and_then(Value::as_array) else {
            return err_json("missing required 2D array field 'matrix'");
        };
        if mat_arr.is_empty() {
            return err_json("matrix must be non-empty");
        }
        let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(mat_arr.len());
        let mut cols = 0usize;
        for (r, row_v) in mat_arr.iter().enumerate() {
            let Some(bits) = row_v.as_array() else {
                return err_json(format!("matrix[{r}] must be an array"));
            };
            if r == 0 {
                cols = bits.len();
                if cols == 0 || cols > 128 {
                    return err_json(format!("matrix cols must be in 1..=128 (got {cols})"));
                }
            } else if bits.len() != cols {
                return err_json(format!("matrix[{r}] len {} != cols {cols}", bits.len()));
            }
            let mut row = Vec::with_capacity(cols);
            for (c, b) in bits.iter().enumerate() {
                let Some(v) = b.as_u64().filter(|&x| x <= 1) else {
                    return err_json(format!("matrix[{r}][{c}] must be 0 or 1"));
                };
                row.push(v as u8);
            }
            matrix.push(row);
        }
        let mut opts = Gf2SynthOptions::default();
        if let Some(d) = req.get("max_depth").and_then(Value::as_u64) {
            opts.max_depth = Some(d as usize);
        }
        if let Some(t) = req.get("num_trials").and_then(Value::as_u64) {
            opts.num_trials = (t as usize).max(1);
        }
        if let Some(s) = req.get("seed").and_then(Value::as_u64) {
            opts.seed = s;
        }
        if let Some(p) = req.get("parallel").and_then(Value::as_bool) {
            opts.parallel = p;
        }
        let emit_lean4 = req
            .get("emit_lean4")
            .or_else(|| req.get("lean4"))
            .and_then(Value::as_bool)
            .unwrap_or(false);

        if let Err(e) = opts.validate_depth(&matrix) {
            return err_json(e);
        }
        let circuit = core_synth_gf2_v3(&matrix, opts);
        if let Err(e) = verify_gf2_circuit_wide(&matrix, &circuit) {
            return err_json(format!("internal circuit verification failed: {e}"));
        }
        let lean4 = emit_lean4.then(|| export_gf2_wide_circuit_lean4(&matrix, &circuit));
        let ops: Vec<[usize; 3]> = circuit.ops.iter().map(|o| [o.dst, o.lhs, o.rhs]).collect();
        let outputs: Vec<Option<usize>> = circuit.output_map.iter().map(|o| o.reg).collect();
        let report = json!({
            "rows": circuit.rows,
            "cols": circuit.cols,
            "xor_count": circuit.xor_count,
            "depth": circuit.max_depth(),
            "proved_optimal": circuit.proved_optimal,
            "verified": true,
            "ops": ops,
            "outputs": outputs,
            "lean4": lean4,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_gf2_v3_json"))
}

/// Decide a standard `bbchallenge` Turing machine and optionally emit a Lean 4.36.0 proof.
///
/// # Safety
/// `tm_cstr` must be a valid NUL-terminated UTF-8 string.
#[no_mangle]
pub unsafe extern "C" fn blind_decide_bb_tm_json(
    tm_cstr: *const c_char,
    max_steps: u64,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let tm_str = match read_cstr(tm_cstr) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let emit_lean4 = (flags & 1) != 0;
        let decision = match core_decide_bb_tm(tm_str, max_steps, emit_lean4) {
            Ok(d) => d,
            Err(e) => return err_json(e),
        };
        let report = match serde_json::to_value(&decision) {
            Ok(v) => v,
            Err(e) => return err_json(format!("serialize error: {e}")),
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_decide_bb_tm_json"))
}
