//! Waves 73-75 (Blind v2.4.0) MCP v2 tools (bringing total MCP tools from 39 to 44) plus
//! shared JSON report builders reused by Blind Studio v5 (`ui_lab.rs`):
//! - `blind_macro_pyramid`
//! - `blind_query_programs`
//! - `blind_trace_genealogy`
//! - `blind_universal_cts`
//! - `blind_compile_tipl`

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::l0::{
    build_universal_cts_l0, export_lean4_universal_cts_soundness, query_programs_l0,
    BlindQuerySpec, DEFAULT_QUERY_LIMIT, MAX_QUERY_LIMIT,
};
use blind_core::tipl_parse::compile_tipl_source;
use blind_table::{
    render_macro_pyramid, trace_genealogy, GenealogyQuery, MacroPyramidQuery, TableLimitsKind,
    DEFAULT_SAMPLE_PER_TILE, MAX_GENEALOGY_FUTURE_STEPS, MAX_GENEALOGY_PAST_DEPTH,
    MAX_GENEALOGY_PAST_NODES, MAX_PYRAMID_TILES,
};
use serde_json::{json, Value};

const MAX_PYRAMID_SPAN: u64 = 10_000_000;
const MAX_QUERY_COUNT: u64 = 5_000_000;
const MAX_CTS_PASSES: usize = 500_000;
const MAX_TIPL_SOURCE_BYTES: usize = 256 * 1024;

pub(crate) fn v240_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_macro_pyramid",
            "description": "Render a macro-scale Grand Table pyramid (1x -> 10^6x) over L0 PIDs [p0, p0 + total_span) partitioned into 1..=512 tiles with prime-sieve topology, zero-test density, and optional PhaseAtlas/age-tube samples.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": ["string", "integer"], "default": "1", "description": "Starting positive L0 PID" },
                    "total_span": { "type": "integer", "minimum": 1, "maximum": 10000000, "default": 10000 },
                    "span": { "type": "integer", "minimum": 1, "maximum": 10000000, "description": "Alias for total_span" },
                    "num_tiles": { "type": "integer", "minimum": 1, "maximum": 512, "default": 16 },
                    "sample_per_tile": { "type": "integer", "minimum": 0, "maximum": 1024, "default": 64 },
                    "include_phase_sample": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_query_programs",
            "description": "Structured multi-stage Blind Query search over L0 PIDs [start, start + count) with prime-sieve, width/ops, monotonicity/zero-test, delta/guard, PhaseAtlas density, and age-tube predicates.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": ["string", "integer"], "default": "1" },
                    "p0": { "type": ["string", "integer"], "description": "Alias for start" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 5000000, "default": 10000 },
                    "prime_only": { "type": "boolean", "default": false },
                    "min_width": { "type": ["integer", "null"], "minimum": 0 },
                    "max_width": { "type": ["integer", "null"], "minimum": 0 },
                    "min_ops": { "type": ["integer", "null"], "minimum": 0 },
                    "max_ops": { "type": ["integer", "null"], "minimum": 0 },
                    "zero_test_only": { "type": "boolean", "default": false },
                    "monotone_only": { "type": "boolean", "default": false },
                    "require_delta": { "type": ["boolean", "null"] },
                    "require_guard": { "type": ["boolean", "null"] },
                    "require_phase_mixed": { "type": "boolean", "default": false },
                    "require_never_all": { "type": "boolean", "default": false },
                    "require_age_tube": { "type": "boolean", "default": false },
                    "stop_var": { "type": "integer", "minimum": 0, "default": 0 },
                    "limit": { "type": "integer", "minimum": 1, "maximum": 1024, "default": 64 }
                }
            }
        }),
        json!({
            "name": "blind_trace_genealogy",
            "description": "Trace unified causal genealogy for (pid, state): exact backward age (with 10^18 affine spine acceleration), concrete ancestor DAG, global PhaseAtlas densities, formal non-termination status, and forward orbit graph.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": ["string", "integer"], "description": "Positive decimal PID" },
                    "state": { "type": "array", "description": "Target state vector in N^W (nonnegative integers or decimal strings)" },
                    "stop_var": { "type": "integer", "minimum": 0, "default": 0 },
                    "stop_variable": { "type": "integer", "minimum": 0, "description": "Alias for stop_var" },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical", "full"], "default": "l0" },
                    "past_depth": { "type": "integer", "minimum": 0, "maximum": 6, "default": 4 },
                    "max_past_nodes": { "type": "integer", "minimum": 1, "maximum": 48, "default": 24 },
                    "future_steps": { "type": "integer", "minimum": 0, "maximum": 16, "default": 8 }
                },
                "required": ["pid", "state"]
            }
        }),
        json!({
            "name": "blind_universal_cts",
            "description": "Construct the 785-bit guardless L0 Universal Cyclic Tag System machine (25 states, 52 ops, 38 vars, 0 guards), optionally evaluate a live CTS program (productions, init_bits) via literal step_ops_nat + Pool cross-check, and optionally export its standalone zero-axiom Lean 4.36.0 soundness proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "productions": {
                        "type": ["array", "null"],
                        "items": { "type": "string" },
                        "description": "Optional CTS production bitstrings (e.g. [\"010\", \"11\"]) to execute live"
                    },
                    "init_bits": { "type": ["string", "null"], "description": "Initial binary data word for live CTS evaluation (alias: init_data)" },
                    "init_data": { "type": ["string", "null"], "description": "Alias for init_bits" },
                    "max_passes": { "type": "integer", "minimum": 1, "maximum": 500000, "default": 5000 },
                    "max_cts_steps": { "type": "integer", "minimum": 1, "maximum": 500000, "default": 5000 },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_compile_tipl",
            "description": "Parse readable TIPL source (arrow, x-prefixed, tuple, or nested CALL syntax), compile to canonical pid-tree-v1 PID with verified decode roundtrip, and optionally perform exact L1 -> L0 symbolic reduction.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "source": { "type": "string", "description": "Readable TIPL source program" },
                    "limits": { "type": "string", "enum": ["canonical", "full", "l0", "d0"], "default": "canonical" },
                    "reduce_l1": { "type": "boolean", "default": false }
                },
                "required": ["source"]
            }
        }),
    ]
}

fn parse_u64_field(args: &Value, keys: &[&str], default: u64, min: u64, max: u64) -> Result<u64, String> {
    let raw = keys.iter().find_map(|k| args.get(*k)).filter(|v| !v.is_null());
    let val = match raw {
        None => default,
        Some(Value::Number(n)) => n
            .as_u64()
            .ok_or_else(|| format!("{} must be a nonnegative integer fitting in u64", keys[0]))?,
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .map_err(|_| format!("{} must be a nonnegative integer fitting in u64", keys[0]))?,
        Some(_) => return Err(format!("{} must be a nonnegative integer or decimal string", keys[0])),
    };
    if val < min || val > max {
        return Err(format!("{}={val} out of range [{min}, {max}]", keys[0]));
    }
    Ok(val)
}

fn parse_opt_usize(args: &Value, key: &str, max: usize) -> Result<Option<usize>, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => {
            let u = n
                .as_u64()
                .ok_or_else(|| format!("{key} must be a nonnegative integer"))?;
            let v = usize::try_from(u).map_err(|_| format!("{key} exceeds platform usize"))?;
            if v > max {
                return Err(format!("{key}={v} exceeds maximum {max}"));
            }
            Ok(Some(v))
        }
        Some(_) => Err(format!("{key} must be a nonnegative integer or null")),
    }
}

fn parse_opt_bool(args: &Value, key: &str) -> Result<Option<bool>, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(format!("{key} must be a boolean or null")),
    }
}

fn parse_table_limits(v: Option<&Value>, default: TableLimitsKind) -> Result<TableLimitsKind, String> {
    match v {
        None | Some(Value::Null) => Ok(default),
        Some(Value::String(s)) => match s.trim().to_ascii_lowercase().as_str() {
            "l0" => Ok(TableLimitsKind::L0),
            "d0" => Ok(TableLimitsKind::D0),
            "canonical" | "full" | "default" | "unlimited" => Ok(TableLimitsKind::Canonical),
            other => Err(format!(
                "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
            )),
        },
        Some(_) => Err("limits must be 'l0', 'd0', or 'canonical'".to_string()),
    }
}

fn parse_codec_limits(v: Option<&Value>, default: Limits) -> Result<Limits, String> {
    match v {
        None | Some(Value::Null) => Ok(default),
        Some(Value::String(s)) => match s.trim().to_ascii_lowercase().as_str() {
            "l0" => Ok(Limits::l0()),
            "d0" => Ok(Limits::d0()),
            "canonical" | "full" | "default" | "unlimited" => Ok(Limits::default()),
            other => Err(format!(
                "unknown limits {other:?}; expected 'canonical', 'l0', or 'd0'"
            )),
        },
        Some(_) => Err("limits must be 'canonical', 'l0', or 'd0'".to_string()),
    }
}

fn parse_pos_pid_dec(args: &Value) -> Result<String, String> {
    let raw = args
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let dec = match raw {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "pid must be a positive integer".to_string())?,
        _ => return Err("pid must be a positive integer or decimal string".to_string()),
    };
    let nat = Nat::from_decimal_str(&dec).map_err(|e| format!("invalid pid: {e}"))?;
    if nat.is_zero() {
        return Err("pid must be >= 1".to_string());
    }
    Ok(nat.to_decimal_string())
}

fn parse_state_strings(args: &Value) -> Result<Vec<String>, String> {
    let arr = args
        .get("state")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'state'".to_string())?;
    if arr.is_empty() {
        return Err("state must be a nonempty array of nonnegative integers".to_string());
    }
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let s = match item {
            Value::Number(n) => n
                .as_u64()
                .map(|u| u.to_string())
                .ok_or_else(|| format!("state[{i}] must be a nonnegative integer"))?,
            Value::String(st) => {
                let nat = Nat::from_decimal_str(st.trim())
                    .map_err(|e| format!("invalid state[{i}]: {e}"))?;
                nat.to_decimal_string()
            }
            _ => return Err(format!("state[{i}] must be a nonnegative integer or decimal string")),
        };
        out.push(s);
    }
    Ok(out)
}

pub(crate) fn macro_pyramid_report(args: &Value) -> Result<Value, String> {
    let p0 = parse_u64_field(args, &["p0", "start"], 1, 1, u64::MAX)?;
    let total_span = parse_u64_field(args, &["total_span", "span"], 10_000, 1, MAX_PYRAMID_SPAN)?;
    let num_tiles = parse_u64_field(args, &["num_tiles"], 16, 1, MAX_PYRAMID_TILES as u64)? as usize;
    let sample_per_tile = parse_u64_field(
        args,
        &["sample_per_tile"],
        DEFAULT_SAMPLE_PER_TILE as u64,
        0,
        1024,
    )? as usize;
    let include_phase_sample = args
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
    let tiles_json: Vec<Value> = report
        .tiles
        .iter()
        .map(|t| {
            let end_val = u64::try_from(t.end_pid)
                .map(Value::from)
                .unwrap_or_else(|_| Value::String(t.end_pid.to_string()));
            json!({
                "tile_index": t.tile_index,
                "start_pid": t.start_pid,
                "end_pid": end_val,
                "scanned": t.scanned,
                "prime_count": t.prime_count,
                "prime_permille": t.prime_permille,
                "strict_reducible_permille": t.strict_reducible_permille,
                "composite_permille": t.composite_permille,
                "passive_sink_permille": t.passive_sink_permille,
                "const_guard_permille": t.const_guard_permille,
                "zero_test_permille": t.zero_test_permille,
                "phase_sampled": t.phase_sampled,
                "phase_halt_permille": t.phase_halt_permille,
                "phase_mixed_permille": t.phase_mixed_permille,
                "phase_never_permille": t.phase_never_permille,
                "age_tube_count": t.age_tube_count,
                "exemplar_prime_pid": t.exemplar_prime_pid,
            })
        })
        .collect();
    Ok(json!({
        "p0": report.p0,
        "total_span": report.total_span,
        "num_tiles": report.num_tiles,
        "total_scanned": report.total_scanned,
        "total_primes": report.total_primes,
        "elapsed_us": report.elapsed_us,
        "tiles": tiles_json,
    }))
}

pub(crate) fn query_programs_report(args: &Value) -> Result<Value, String> {
    let start = parse_u64_field(args, &["start", "p0"], 1, 1, u64::MAX)?;
    let count = parse_u64_field(args, &["count"], 10_000, 0, MAX_QUERY_COUNT)?;
    let limit = parse_u64_field(
        args,
        &["limit"],
        DEFAULT_QUERY_LIMIT as u64,
        1,
        MAX_QUERY_LIMIT as u64,
    )? as usize;
    let stop_var = parse_u64_field(args, &["stop_var", "stop_variable"], 0, 0, 64)? as usize;
    let spec = BlindQuerySpec {
        start,
        count,
        prime_only: args.get("prime_only").and_then(Value::as_bool).unwrap_or(false),
        min_width: parse_opt_usize(args, "min_width", 64)?,
        max_width: parse_opt_usize(args, "max_width", 64)?,
        min_ops: parse_opt_usize(args, "min_ops", 64)?,
        max_ops: parse_opt_usize(args, "max_ops", 64)?,
        zero_test_only: args.get("zero_test_only").and_then(Value::as_bool).unwrap_or(false),
        monotone_only: args.get("monotone_only").and_then(Value::as_bool).unwrap_or(false),
        require_delta: parse_opt_bool(args, "require_delta")?,
        require_guard: parse_opt_bool(args, "require_guard")?,
        require_phase_mixed: args
            .get("require_phase_mixed")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_never_all: args
            .get("require_never_all")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_age_tube: args
            .get("require_age_tube")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        stop_var,
        limit,
    };
    let report = query_programs_l0(&spec);
    serde_json::to_value(&report).map_err(|e| format!("failed to serialize query report: {e}"))
}

pub(crate) fn trace_genealogy_report(args: &Value) -> Result<Value, String> {
    let pid = parse_pos_pid_dec(args)?;
    let state = parse_state_strings(args)?;
    let stop_var = parse_u64_field(args, &["stop_var", "stop_variable"], 0, 0, 64)? as usize;
    let limits = parse_table_limits(args.get("limits"), TableLimitsKind::L0)?;
    let past_depth =
        parse_u64_field(args, &["past_depth"], 4, 0, MAX_GENEALOGY_PAST_DEPTH as u64)? as usize;
    let max_past_nodes =
        parse_u64_field(args, &["max_past_nodes"], 24, 1, MAX_GENEALOGY_PAST_NODES as u64)?
            as usize;
    let future_steps =
        parse_u64_field(args, &["future_steps"], 8, 0, MAX_GENEALOGY_FUTURE_STEPS as u64)? as usize;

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
    serde_json::to_value(&report).map_err(|e| format!("failed to serialize genealogy report: {e}"))
}

pub(crate) fn universal_cts_report(args: &Value) -> Result<Value, String> {
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let univ = build_universal_cts_l0()?;
    let compiled = &univ.compiled;

    let mut out = json!({
        "pid": compiled.pid_dec,
        "pid_bits": compiled.pid_bits,
        "ops_count": compiled.ops_count,
        "width": compiled.width,
        "guard_count": compiled.guard_count,
        "num_states": univ.program.len(),
        "num_regs": univ.num_regs,
        "halt_state": univ.halt_state,
        "reg_vars": compiled.reg_vars,
        "state_vars": compiled.state_vars,
        "halt_var": compiled.halt_var,
    });

    if let Some(prod_val) = args.get("productions").filter(|v| !v.is_null()) {
        let arr = prod_val
            .as_array()
            .ok_or_else(|| "productions must be an array of binary strings".to_string())?;
        let mut prods = Vec::with_capacity(arr.len());
        for (i, item) in arr.iter().enumerate() {
            let s = item
                .as_str()
                .ok_or_else(|| format!("productions[{i}] must be a binary string"))?;
            prods.push(s);
        }
        let init_bits = args
            .get("init_bits")
            .or_else(|| args.get("init_data"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let max_passes = parse_u64_field(args, &["max_passes"], 5_000, 1, MAX_CTS_PASSES as u64)?
            as usize;
        let max_cts_steps = parse_u64_field(
            args,
            &["max_cts_steps"],
            max_passes as u64,
            1,
            MAX_CTS_PASSES as u64,
        )? as usize;

        let ev = univ.eval_cts(&prods, init_bits, max_passes, max_cts_steps)?;
        let regs_dec: Vec<String> = ev.final_regs.iter().map(Nat::to_decimal_string).collect();
        if let Value::Object(ref mut map) = out {
            map.insert(
                "eval".to_string(),
                json!({
                    "halted": ev.halted,
                    "at_cts_boundary": ev.at_cts_boundary,
                    "cts_steps_completed": ev.cts_steps_completed,
                    "tipl_passes": ev.tipl_passes,
                    "final_regs": regs_dec,
                    "final_data": ev.final_data,
                    "control_token_sum": ev.control_token_sum.to_decimal_string(),
                    "shadow_token_sum": ev.shadow_token_sum.to_decimal_string(),
                    "pool_agreed": ev.pool_agreed,
                    "exact_match": ev.exact_match,
                    "reference": {
                        "final_data": ev.reference.final_data,
                        "prod_idx": ev.reference.prod_idx,
                        "steps": ev.reference.steps,
                        "halted": ev.reference.halted,
                    }
                }),
            );
        }
    }

    if emit_lean4 {
        let src = export_lean4_universal_cts_soundness()?;
        if let Value::Object(ref mut map) = out {
            map.insert("lean4".to_string(), Value::String(src));
        }
    }

    Ok(out)
}

pub(crate) fn compile_tipl_report(args: &Value) -> Result<Value, String> {
    let source = args
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'source'".to_string())?;
    if source.len() > MAX_TIPL_SOURCE_BYTES {
        return Err(format!(
            "TIPL source length {} exceeds maximum {} bytes",
            source.len(),
            MAX_TIPL_SOURCE_BYTES
        ));
    }
    let limits = parse_codec_limits(args.get("limits"), Limits::default())?;
    let reduce_l1 = args.get("reduce_l1").and_then(Value::as_bool).unwrap_or(false);
    let report = compile_tipl_source(source, &limits, reduce_l1)?;
    serde_json::to_value(&report).map_err(|e| format!("failed to serialize compile report: {e}"))
}

pub(crate) fn handle_macro_pyramid(args: &Value) -> Result<Value, String> {
    macro_pyramid_report(args)
}

pub(crate) fn handle_query_programs(args: &Value) -> Result<Value, String> {
    query_programs_report(args)
}

pub(crate) fn handle_trace_genealogy(args: &Value) -> Result<Value, String> {
    trace_genealogy_report(args)
}

pub(crate) fn handle_universal_cts(args: &Value) -> Result<Value, String> {
    universal_cts_report(args)
}

pub(crate) fn handle_compile_tipl(args: &Value) -> Result<Value, String> {
    compile_tipl_report(args)
}
