//! Phase 2 JSON action handlers for `blind-wasm` (zero floats, `wasm32`-clean):
//! - `"macro_pyramid"` -> `blind_table::render_macro_pyramid`
//! - `"query_programs"` -> `blind_core::l0::query_programs_l0`
//! - `"genealogy"` -> `blind_table::trace_genealogy`
//! - `"universal_cts"` -> `blind_core::l0::build_universal_cts_l0` (+ optional live `eval_universal_cts_l0`)

use blind_bigint::Nat;
use blind_core::l0::{
    build_universal_cts_l0, encode_cts_cursor, eval_universal_cts_l0,
    export_lean4_universal_cts_soundness, query_programs_l0, BlindQuerySpec, CTS_REG_C, CTS_REG_D,
    CTS_REG_M, DEFAULT_QUERY_LIMIT,
};
use blind_table::{
    render_macro_pyramid, trace_genealogy, GenealogyQuery, MacroPyramidQuery,
    DEFAULT_SAMPLE_PER_TILE,
};
use serde_json::{json, Value};

use crate::dispatch::{parse_decimal_field, parse_nat_vec, parse_table_limits};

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

pub(crate) fn handle_macro_pyramid(req: &Value) -> Result<Value, String> {
    let p0 = parse_u64_field(req.get("p0"), 1, "p0")?;
    if p0 == 0 {
        return Err("p0 must be >= 1".to_string());
    }
    let total_span = parse_u64_field(req.get("total_span"), 10_000, "total_span")?;
    let num_tiles = parse_usize_field(req.get("num_tiles"), 32, "num_tiles")?;
    let sample_per_tile = parse_usize_field(
        req.get("sample_per_tile"),
        DEFAULT_SAMPLE_PER_TILE,
        "sample_per_tile",
    )?;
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
    let report = render_macro_pyramid(&query);
    serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
}

pub(crate) fn handle_query_programs(req: &Value) -> Result<Value, String> {
    let start = parse_u64_field(req.get("start"), 1, "start")?;
    if start == 0 {
        return Err("start must be >= 1".to_string());
    }
    let count = parse_u64_field(req.get("count"), 1_000, "count")?;
    let prime_only = req
        .get("prime_only")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
    let stop_var = parse_usize_field(stop_val, 0, "stop_variable")?;
    let limit = parse_usize_field(req.get("limit"), DEFAULT_QUERY_LIMIT, "limit")?;

    let spec = BlindQuerySpec {
        start,
        count,
        prime_only,
        min_width: parse_opt_usize_field(req.get("min_width"), "min_width")?,
        max_width: parse_opt_usize_field(req.get("max_width"), "max_width")?,
        min_ops: parse_opt_usize_field(req.get("min_ops"), "min_ops")?,
        max_ops: parse_opt_usize_field(req.get("max_ops"), "max_ops")?,
        zero_test_only: req
            .get("zero_test_only")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        monotone_only: req
            .get("monotone_only")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_delta: parse_opt_bool_field(req.get("require_delta"), "require_delta")?,
        require_guard: parse_opt_bool_field(req.get("require_guard"), "require_guard")?,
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
    serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
}

pub(crate) fn handle_genealogy(req: &Value) -> Result<Value, String> {
    let pid_v = req
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let pid = parse_decimal_field(Some(pid_v), "1", "pid")?;
    let st_v = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let state_nats = parse_nat_vec(st_v, "state")?;
    let state: Vec<String> = state_nats.iter().map(Nat::to_decimal_string).collect();
    let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
    let stop_var = parse_usize_field(stop_val, 0, "stop_variable")?;
    let limits = parse_table_limits(req.get("limits"))?;
    let past_depth = parse_usize_field(req.get("past_depth"), 4, "past_depth")?;
    let max_past_nodes = parse_usize_field(req.get("max_past_nodes"), 32, "max_past_nodes")?;
    let future_steps = parse_usize_field(req.get("future_steps"), 8, "future_steps")?;

    let query = GenealogyQuery {
        pid,
        state,
        stop_var,
        limits,
        past_depth,
        max_past_nodes,
        future_steps,
    };
    let report = trace_genealogy(&query)?;
    serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
}

pub(crate) fn handle_universal_cts(req: &Value) -> Result<Value, String> {
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let univ = build_universal_cts_l0()?;
    let lean4_src = if lean4 {
        Some(export_lean4_universal_cts_soundness()?)
    } else {
        None
    };

    let has_prods = req.get("productions").is_some_and(|v| !v.is_null());
    let has_init = req.get("init_bits").is_some_and(|v| !v.is_null());

    let eval_val = if has_prods || has_init {
        let prods_arr = req
            .get("productions")
            .and_then(Value::as_array)
            .ok_or_else(|| "productions must be an array of binary strings".to_string())?;
        let mut prods = Vec::with_capacity(prods_arr.len());
        for (i, item) in prods_arr.iter().enumerate() {
            let s = item
                .as_str()
                .ok_or_else(|| format!("productions[{i}] must be a string"))?;
            prods.push(s);
        }
        let init_bits = req
            .get("init_bits")
            .and_then(Value::as_str)
            .ok_or_else(|| "init_bits must be a binary string".to_string())?;
        let max_steps = parse_usize_field(req.get("max_steps"), 50_000, "max_steps")?;
        let res = eval_universal_cts_l0(&prods, init_bits, max_steps)?;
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
        Some(json!({
            "halted": res.halted,
            "final_d": res.final_regs[CTS_REG_D].to_decimal_string(),
            "final_m": res.final_regs[CTS_REG_M].to_decimal_string(),
            "ref_halted": res.reference.halted,
            "ref_steps": res.reference.steps,
            "passes_used": res.tipl_passes,
            "exact_match": exact_match,
        }))
    } else {
        None
    };

    Ok(json!({
        "pid": univ.compiled.pid_dec,
        "pid_bits": univ.compiled.pid_bits,
        "pid_digits": univ.compiled.pid_dec.len(),
        "width": univ.compiled.width,
        "ops_count": univ.compiled.ops_count,
        "guard_count": univ.compiled.guard_count,
        "num_regs": univ.num_regs,
        "num_states": univ.program.len(),
        "lean4": lean4_src,
        "eval": eval_val,
    }))
}
