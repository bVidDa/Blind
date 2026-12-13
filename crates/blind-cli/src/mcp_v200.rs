//! Wave 60B (Blind v2.0.0) MCP v2 tools (bringing total MCP tools from 26 to 30) plus shared
//! JSON helpers reused by Blind Studio v4 (`ui_table.rs`):
//! - `blind_render_table_window`
//! - `blind_prime_atlas_search`
//! - `blind_certify_gf2_circuit`
//! - `blind_decide_bb_tm`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::circuit::{certify_aes_mixcolumns_92_xor, certify_gf2_circuit};
use blind_core::its::decide_bb_tm;
use blind_ir::{lower_tree, prime_factorize_l0, CompactOp};
use blind_store::{inverse_search_primes, PrimeAtlas};
use blind_table::{
    inspect_table_cell, render_table_window, TableCellQuery, TableCoord, TableLimitsKind,
    TableMode, TableWindowQuery,
};
use serde_json::{json, Value};
use smallvec::SmallVec;

const MAX_TABLE_DIM: usize = 512;
const MAX_ATLAS_COUNT: u64 = 100_000;
const MAX_BB_STEPS: u64 = 5_000_000;

pub(crate) fn v200_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_render_table_window",
            "description": "Render an exact 2D window [p0, p0 + rows) x [s0, s0 + cols) of La Gran Tabla (Godel p-adic or Morton Z-order; 1-step, T-step horizon, or asymptotic Fate G^inf).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID" },
                    "s0": { "type": "string", "default": "1", "description": "Starting arbitrary-precision decimal state s" },
                    "rows": { "type": "integer", "minimum": 1, "maximum": 512, "default": 32 },
                    "cols": { "type": "integer", "minimum": 1, "maximum": 512, "default": 32 },
                    "coord": { "type": "string", "enum": ["godel", "morton"], "default": "godel" },
                    "mode": { "type": "string", "enum": ["one_step", "horizon", "fate", "past"], "default": "one_step" },
                    "horizon": { "type": "integer", "minimum": 1, "maximum": 256, "default": 1 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "prime_only": { "type": "boolean", "default": false },
                    "morton_width": { "type": "integer", "minimum": 1, "maximum": 32, "default": 4 }
                }
            }
        }),
        json!({
            "name": "blind_prime_atlas_search",
            "description": "Build an irreducible PrimeAtlas over [p0, p0 + count) and optionally perform compositional inverse program synthesis (DirectPrime, TensorProduct, Composition2) matching exact (input, output) state pairs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "pairs": {
                        "type": "array",
                        "description": "Optional list of [[in_vec], [out_vec]] integer state pairs for inverse synthesis"
                    },
                    "max_compose_depth": { "type": "integer", "minimum": 1, "maximum": 3, "default": 2 }
                }
            }
        }),
        json!({
            "name": "blind_certify_gf2_circuit",
            "description": "Independently verify any external GF(2) XOR Straight-Line Program (cols <= 128) against a target binary matrix and optionally emit a standalone zero-axiom Lean 4.36.0 proof (supports preset='aes_mixcolumns_92').",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "preset": { "type": "string", "enum": ["aes_mixcolumns_92"] },
                    "matrix_rows": { "type": "array", "description": "Row bitmasks (int/decimal/0x hex) or 0/1 bit arrays" },
                    "cols": { "type": "integer", "minimum": 1, "maximum": 128 },
                    "ops": { "type": "array", "description": "List of [lhs, rhs] XOR gate wire pairs" },
                    "outputs": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                    "emit_lean4": { "type": "boolean", "default": true }
                }
            }
        }),
        json!({
            "name": "blind_decide_bb_tm",
            "description": "Decide a standard bbchallenge Turing machine via exact simulation, PeriodicCycler, TranslatedCycler, or Closed Tape Language (CTL), emitting standalone zero-axiom Lean 4.36.0 proofs directly over tmStep.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "tm_str": { "type": "string", "description": "Standard bbchallenge TM string (e.g. '1RB1LB_1LA1RH')" },
                    "max_steps": { "type": "integer", "minimum": 0, "maximum": 5000000, "default": 10000 },
                    "emit_lean4": { "type": "boolean", "default": true }
                },
                "required": ["tm_str"]
            }
        }),
    ]
}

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

fn parse_horizon(args: &Value) -> Result<u64, String> {
    args.get("horizon")
        .map_or(Some(1), Value::as_u64)
        .ok_or_else(|| "horizon must be a nonnegative integer fitting in u64".to_string())
}

fn parse_mode(s: &str, horizon: u64) -> Result<(TableMode, &'static str), String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "one_step" | "onestep" | "step" => Ok((TableMode::OneStep, "one_step")),
        "horizon" | "t_step" => Ok((TableMode::Horizon(horizon), "horizon")),
        "fate" => Ok((TableMode::Fate, "fate")),
        "past" | "preimage" | "goe" => Ok((TableMode::Past, "past")),
        other => Err(format!(
            "unknown mode {other:?}; expected 'one_step', 'horizon', 'fate', or 'past'"
        )),
    }
}

fn parse_dec_field(args: &Value, key: &str, default: &str) -> Result<String, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(default.to_string()),
        Some(Value::String(s)) => Ok(s.trim().to_string()),
        Some(Value::Number(n)) => Ok(n.to_string()),
        Some(_) => Err(format!(
            "{key} must be a nonnegative integer or decimal string"
        )),
    }
}

fn parse_u128_value(v: &Value, ctx: &str) -> Result<u128, String> {
    match v {
        Value::Number(n) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| format!("{ctx} must be a nonnegative integer")),
        Value::String(s) => {
            let t = s.trim();
            if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                u128::from_str_radix(hex, 16).map_err(|e| format!("invalid hex {ctx}: {e}"))
            } else {
                t.parse::<u128>()
                    .map_err(|e| format!("invalid decimal {ctx}: {e}"))
            }
        }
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

pub(crate) fn render_table_window_report(args: &Value) -> Result<Value, String> {
    let p0 = parse_dec_field(args, "p0", "1")?;
    let s0 = parse_dec_field(args, "s0", "1")?;
    let rows = args.get("rows").and_then(Value::as_u64).unwrap_or(64) as usize;
    let cols = args.get("cols").and_then(Value::as_u64).unwrap_or(64) as usize;
    if rows == 0 || rows > MAX_TABLE_DIM || cols == 0 || cols > MAX_TABLE_DIM {
        return Err(format!(
            "rows and cols must be in 1..={MAX_TABLE_DIM} (got {rows}x{cols})"
        ));
    }
    let coord = parse_coord(args.get("coord").and_then(Value::as_str).unwrap_or("godel"))?;
    let horizon = parse_horizon(args)?;
    let (mode, mode_name) = parse_mode(
        args.get("mode")
            .and_then(Value::as_str)
            .unwrap_or("one_step"),
        horizon,
    )?;
    let limits = parse_limits_kind(args.get("limits").and_then(Value::as_str).unwrap_or("l0"))?;
    let prime_only = args
        .get("prime_only")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let morton_width = args
        .get("morton_width")
        .and_then(Value::as_u64)
        .unwrap_or(4) as usize;
    let fate_max_steps = args
        .get("fate_max_steps")
        .and_then(Value::as_u64)
        .map(|v| v.min(u64::from(u32::MAX)) as u32);

    let query = TableWindowQuery {
        p0: p0.clone(),
        rows,
        s0: s0.clone(),
        cols,
        coord,
        mode,
        limits,
        prime_only,
        fate_max_steps,
    };
    let res = render_table_window(&query)?;
    Ok(json!({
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
    }))
}

pub(crate) fn inspect_table_cell_report(args: &Value) -> Result<Value, String> {
    let pid = parse_dec_field(args, "pid", "1")?;
    let s = parse_dec_field(args, "s", "1")?;
    let coord = parse_coord(args.get("coord").and_then(Value::as_str).unwrap_or("godel"))?;
    let horizon = parse_horizon(args)?;
    let mode = if let Some(m) = args.get("mode").and_then(Value::as_str) {
        parse_mode(m, horizon)?.0
    } else if horizon != 1 {
        TableMode::Horizon(horizon)
    } else {
        TableMode::OneStep
    };
    let limits = parse_limits_kind(args.get("limits").and_then(Value::as_str).unwrap_or("l0"))?;
    let morton_width = args
        .get("morton_width")
        .and_then(Value::as_u64)
        .unwrap_or(4) as usize;
    let fate_max_steps = args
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
    let detail = inspect_table_cell(&query)?;
    let factor_pids = extract_prime_factor_pids(&detail.pid, limits);
    Ok(json!({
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
    }))
}

pub(crate) fn certify_gf2_circuit_report(args: &Value) -> Result<Value, String> {
    let emit_lean4 = args
        .get("emit_lean4")
        .or_else(|| args.get("lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    if args.get("preset").and_then(Value::as_str) == Some("aes_mixcolumns_92") {
        let res = certify_aes_mixcolumns_92_xor(emit_lean4);
        return serde_json::to_value(&res).map_err(|e| format!("serialize error: {e}"));
    }
    let cols =
        args.get("cols")
            .and_then(Value::as_u64)
            .ok_or_else(|| "missing required integer field 'cols'".to_string())? as usize;
    let rows_arr = args
        .get("matrix_rows")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'matrix_rows'".to_string())?;
    let mut matrix_rows = Vec::with_capacity(rows_arr.len());
    for (r, item) in rows_arr.iter().enumerate() {
        if let Some(bits) = item.as_array() {
            if bits.len() != cols {
                return Err(format!(
                    "matrix_rows[{r}] len {} != cols {cols}",
                    bits.len()
                ));
            }
            let mut mask = 0u128;
            for (c, b) in bits.iter().enumerate() {
                let v = b
                    .as_u64()
                    .filter(|&x| x <= 1)
                    .ok_or_else(|| format!("matrix_rows[{r}][{c}] must be 0 or 1"))?;
                if v == 1 && c < 128 {
                    mask |= 1u128 << c;
                }
            }
            matrix_rows.push(mask);
        } else {
            matrix_rows.push(parse_u128_value(item, &format!("matrix_rows[{r}]"))?);
        }
    }
    let ops_arr = args
        .get("ops")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'ops'".to_string())?;
    let mut ops = Vec::with_capacity(ops_arr.len());
    for (i, item) in ops_arr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("ops[{i}] must be a 2-element array [lhs, rhs]"))?;
        let lhs = pair[0]
            .as_u64()
            .ok_or_else(|| format!("ops[{i}][0] must be a nonnegative integer"))?
            as usize;
        let rhs = pair[1]
            .as_u64()
            .ok_or_else(|| format!("ops[{i}][1] must be a nonnegative integer"))?
            as usize;
        ops.push((lhs, rhs));
    }
    let outs_arr = args
        .get("outputs")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'outputs'".to_string())?;
    let mut outputs = Vec::with_capacity(outs_arr.len());
    for (i, item) in outs_arr.iter().enumerate() {
        let w = item
            .as_u64()
            .ok_or_else(|| format!("outputs[{i}] must be a nonnegative integer"))?
            as usize;
        outputs.push(w);
    }
    let res = certify_gf2_circuit(&matrix_rows, cols, &ops, &outputs, emit_lean4);
    serde_json::to_value(&res).map_err(|e| format!("serialize error: {e}"))
}

pub(crate) fn decide_bb_tm_report(args: &Value) -> Result<Value, String> {
    let tm_str = args
        .get("tm_str")
        .or_else(|| args.get("tm"))
        .or_else(|| args.get("spec"))
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'tm_str'".to_string())?;
    let max_steps = args
        .get("max_steps")
        .and_then(Value::as_u64)
        .unwrap_or(10_000);
    if max_steps > MAX_BB_STEPS {
        return Err(format!("max_steps exceeds limit {MAX_BB_STEPS}"));
    }
    let emit_lean4 = args
        .get("emit_lean4")
        .or_else(|| args.get("lean4"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let decision = decide_bb_tm(tm_str, max_steps, emit_lean4)?;
    serde_json::to_value(&decision).map_err(|e| format!("serialize error: {e}"))
}

pub(crate) fn handle_render_table_window(args: &Value) -> Result<Value, String> {
    render_table_window_report(args)
}

pub(crate) fn handle_prime_atlas_search(args: &Value) -> Result<Value, String> {
    let p0 = match args.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_value(v, "p0")?,
    };
    let count = args
        .get("count")
        .map_or(Some(10_000), Value::as_u64)
        .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?;
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    if count > MAX_ATLAS_COUNT {
        return Err(format!("count exceeds MCP limit {MAX_ATLAS_COUNT}"));
    }
    let limits = limits_str(parse_limits_kind(
        args.get("limits").and_then(Value::as_str).unwrap_or("l0"),
    )?);
    let atlas = PrimeAtlas::build_range(p0, count, limits);

    if let Some(pairs_arr) = args.get("pairs").and_then(Value::as_array) {
        let mut pairs: Vec<(Vec<u64>, Vec<u64>)> = Vec::with_capacity(pairs_arr.len());
        for (idx, p) in pairs_arr.iter().enumerate() {
            let pair_arr = p
                .as_array()
                .filter(|a| a.len() == 2)
                .ok_or_else(|| format!("pairs[{idx}] must be [in_vec, out_vec]"))?;
            let parse_v = |v: &Value, lbl: &str| -> Result<Vec<u64>, String> {
                v.as_array()
                    .ok_or_else(|| format!("pairs[{idx}].{lbl} must be an array"))?
                    .iter()
                    .enumerate()
                    .map(|(j, x)| {
                        x.as_u64().ok_or_else(|| {
                            format!("pairs[{idx}].{lbl}[{j}] must be a nonnegative u64")
                        })
                    })
                    .collect()
            };
            pairs.push((parse_v(&pair_arr[0], "in")?, parse_v(&pair_arr[1], "out")?));
        }
        let max_depth = args
            .get("max_compose_depth")
            .and_then(Value::as_u64)
            .unwrap_or(2) as usize;
        let res = inverse_search_primes(&atlas, &pairs, max_depth);
        return Ok(json!({
            "mode": "inverse_search",
            "found": res.found,
            "pid": res.pid,
            "kind": res.kind,
            "factor_pids": res.factor_pids,
            "verified_pairs": res.verified_pairs,
            "candidates_checked": res.candidates_checked,
            "atlas_entries": atlas.len(),
            "limits": atlas.limits_kind(),
        }));
    }

    let st = atlas.stats();
    let sample: Vec<Value> = atlas
        .entries()
        .iter()
        .take(50)
        .map(|e| {
            json!({
                "pid": e.pid_decimal(),
                "width": e.width,
                "ops_count": e.ops_count,
                "is_zero_test_capable": e.is_zero_test_capable,
                "is_conservative": e.is_conservative,
                "goe_permille": e.goe_permille,
                "finite_basin_depth": e.finite_basin_depth,
                "engine_class": e.engine_class,
            })
        })
        .collect();
    Ok(json!({
        "mode": "atlas_stats",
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
        "sample_entries": sample,
    }))
}

pub(crate) fn handle_certify_gf2_circuit(args: &Value) -> Result<Value, String> {
    certify_gf2_circuit_report(args)
}

pub(crate) fn handle_decide_bb_tm(args: &Value) -> Result<Value, String> {
    decide_bb_tm_report(args)
}
