//! Zero-extra-dependency JSON-RPC 2.0 stdio MCP v2 server (`blind mcp`).
//!
//! Maintains a persistent warm `Pool` + optional WAL v5 `DiskStore` across tool calls and serves
//! bounded, paginated JSON responses for all 44 Blind MCP tools plus 5 read-only MCP resources.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, run_census_with_options};
use blind_core::l0::synthesize_program_for_sequence;
use blind_core::proof_cert::{
    export_lean4_region_theorem, prove_never_region_certificate, verify_proof_region_certificate,
};
use blind_core::{Pool, PoolConfig, StopResult};
use blind_store::{DiskStore, SequenceAtlas};
use clap::Args;
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};
use std::path::PathBuf;

use crate::mcp_atlas::{
    atlas_tools_schema, handle_inverse_hier, handle_inverse_search_batch, handle_macro_pyramid,
    handle_prime_atlas_search, handle_render_table_window, handle_trace_genealogy,
};
use crate::mcp_past::{
    handle_hier_basin_prove, handle_past_age, handle_past_ancestor_tree, handle_past_forest,
    handle_phase_atlas, handle_prune_cone, past_tools_schema,
};
use crate::mcp_programs::{
    handle_build_universal_l0, handle_census_depth1, handle_compile_tipl, handle_fuse_relays,
    handle_hoist_hierarchy, handle_hunt_prime_frontier, handle_prime_decompose,
    handle_query_programs, handle_reduce_l1, handle_universal_cts, programs_tools_schema,
};
use crate::mcp_research::{
    handle_compile_xd, handle_conjecture_check, handle_export_formal, handle_hunt_frontier,
    handle_verify_its, research_tools_schema,
};
use crate::mcp_resources::{handle_resources_list, handle_resources_read};
use crate::mcp_verify::{
    handle_certify_gf2_circuit, handle_decide_bb_tm, handle_decide_skolem, handle_ehrhart_hrep,
    handle_synthesize_gf2_xor_raw, handle_synthesize_mcm_shl, handle_verify_multiloc_its,
    handle_verify_qdq_int8, verify_tools_schema,
};
use crate::search_cmd::{io_result_to_json, orbit_result_to_json, parse_io_pairs, parse_nat_list};
use crate::store_cmd::lookup_succinct_query;
use crate::{format_nodes, hex16, parse_matrix_tokens, synth_nat_core, synth_signed_core};

const DEFAULT_MAX_DIGITS: usize = 256;
const MAX_SEARCH_COUNT: u64 = 50_000;
const MAX_CENSUS_COUNT: u64 = 250_000;
const MAX_PAGE_LIMIT: usize = 100;

#[derive(Args)]
pub(crate) struct McpArgs {
    /// Optional SQLite WAL v5 cache path loaded on startup and flushed on shutdown
    #[arg(long)]
    pub(crate) db: Option<PathBuf>,
    /// Maximum RAM budget in MiB for the persistent evaluation Pool
    #[arg(long, default_value_t = 256)]
    pub(crate) max_ram_mb: usize,
}

pub(crate) struct McpState {
    pub(crate) pool: Pool,
    store: Option<DiskStore>,
}

impl McpState {
    fn open(args: &McpArgs) -> Result<Self, Box<dyn std::error::Error>> {
        let cfg = PoolConfig {
            max_ram_bytes: args.max_ram_mb.max(1) * 1024 * 1024,
            ..PoolConfig::default()
        };
        let mut pool = Pool::new(cfg);
        let store = if let Some(ref db_path) = args.db {
            let st = DiskStore::open(db_path)?;
            let _ = st.load_into_pool(&mut pool)?;
            Some(st)
        } else {
            None
        };
        Ok(Self { pool, store })
    }

    fn flush(&mut self) {
        if let Some(ref mut st) = self.store {
            let _ = st.save_pool_delta(&mut self.pool);
        }
    }
}

pub(crate) fn run_mcp(args: McpArgs) -> Result<(), Box<dyn std::error::Error>> {
    let mut state = McpState::open(&args)?;
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line_res in stdin.lock().lines() {
        let line = line_res?;
        if line.trim().is_empty() {
            continue;
        }
        if let Some(resp) = handle_jsonrpc_line(&mut state, &line) {
            writeln!(out, "{resp}")?;
            out.flush()?;
        }
    }
    state.flush();
    Ok(())
}

fn rpc_ok(id: Value, result: Value) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "result": result })
}

fn rpc_err(id: Value, code: i64, message: impl Into<String>) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message.into() }
    })
}

fn handle_jsonrpc_line(state: &mut McpState, line: &str) -> Option<Value> {
    let req: Value = match serde_json::from_str(line) {
        Ok(v) => v,
        Err(e) => return Some(rpc_err(Value::Null, -32700, format!("parse error: {e}"))),
    };
    let id = req.get("id").cloned();
    let Some(method) = req.get("method").and_then(Value::as_str) else {
        return id.map(|i| rpc_err(i, -32600, "invalid request: missing method"));
    };
    let params = req.get("params").cloned().unwrap_or(Value::Null);

    // JSON-RPC 2.0 notifications omit `id` and expect no response.
    let req_id = id?;

    let resp = match method {
        "initialize" => rpc_ok(
            req_id,
            json!({
                "protocolVersion": "2024-11-05",
                "capabilities": { "tools": {}, "resources": {} },
                "serverInfo": {
                    "name": "blind",
                    "version": env!("CARGO_PKG_VERSION"),
                }
            }),
        ),
        "ping" => rpc_ok(req_id, json!({})),
        "resources/list" => rpc_ok(req_id, handle_resources_list()),
        "resources/read" => match handle_resources_read(&params) {
            Ok(res) => rpc_ok(req_id, res),
            Err((code, msg)) => rpc_err(req_id, code, msg),
        },
        "tools/list" => rpc_ok(req_id, json!({ "tools": tools_schema() })),
        "tools/call" => handle_tool_call(state, req_id, &params),
        _ => rpc_err(req_id, -32601, format!("method not found: {method}")),
    };
    Some(resp)
}

fn tools_schema() -> Value {
    let mut val = json!([
        {
            "name": "blind_evaluate",
            "description": "Evaluate a Blind PID on a nonnegative integer input vector for `steps` passes with optional `stop` variable.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID" },
                    "input": { "type": "array", "items": { "type": "string" }, "description": "Nonnegative integer inputs (padded with 0 to width)" },
                    "steps": { "type": "string", "default": "1" },
                    "stop": { "type": "integer", "minimum": 0 },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "max_digits": { "type": "integer", "minimum": 16, "default": 256 }
                },
                "required": ["pid"]
            }
        },
        {
            "name": "blind_first_zero",
            "description": "Find the earliest step <= `steps` at which variable `stop` becomes zero (`found`, `up_to`, or `never`).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string" },
                    "input": { "type": "array", "items": { "type": "string" } },
                    "steps": { "type": "string", "default": "1000" },
                    "stop": { "type": "integer", "minimum": 0 },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "max_digits": { "type": "integer", "minimum": 16, "default": 256 }
                },
                "required": ["pid", "stop"]
            }
        },
        {
            "name": "blind_inspect",
            "description": "Inspect a PID's canonical IR structure, width, depth, ports, engine classification, and formatted tree.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string" },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "max_ops": { "type": "integer", "minimum": 1, "default": 1000 }
                },
                "required": ["pid"]
            }
        },
        {
            "name": "blind_search_sequence",
            "description": "Search quotient clusters over a PID range by orbit prefix or I/O pairs with exact zero-float dyadic Solomonoff prior weights and divergence predictions.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "string", "default": "1" },
                    "count": { "type": "integer", "minimum": 1, "maximum": 50000, "default": 500 },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "seed": { "type": "array", "items": { "type": "string" } },
                    "var": { "type": "integer", "minimum": 0, "default": 0 },
                    "prefix": { "type": "array", "items": { "type": "string" } },
                    "io": { "type": "string", "description": "Semicolon-separated 'in->out' pairs" },
                    "steps": { "type": "string", "default": "1" },
                    "probe": { "type": "array", "items": { "type": "string" } },
                    "limit": { "type": "integer", "minimum": 1, "maximum": 100, "default": 10 },
                    "offset": { "type": "integer", "minimum": 0, "default": 0 }
                }
            }
        },
        {
            "name": "blind_census",
            "description": "Run a bounded structural engine coverage census over `[start, start + count)` with paginated class breakdown.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "string", "default": "1" },
                    "count": { "type": "integer", "minimum": 1, "maximum": 250000, "default": 1000 },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "samples": { "type": "integer", "minimum": 0, "maximum": 20, "default": 3 },
                    "quotient": { "type": "boolean", "default": false },
                    "limit": { "type": "integer", "minimum": 1, "maximum": 100, "default": 20 },
                    "offset": { "type": "integer", "minimum": 0, "default": 0 }
                }
            }
        },
        {
            "name": "blind_synth_matrix",
            "description": "Synthesize a canonical D0/L0 PID realizing an integer square transition matrix.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "matrix": { "type": "string", "description": "Square matrix e.g. '[[1,1],[1,0]]'" },
                    "signed": { "type": "boolean", "default": false },
                    "shortest": { "type": "boolean", "default": false },
                    "canonical": { "type": "boolean", "default": false },
                    "max_ops": { "type": "integer", "minimum": 1 }
                },
                "required": ["matrix"]
            }
        },
        {
            "name": "blind_prove_never",
            "description": "Emit and independently verify a formal StopResult::Never certificate for flat L0/D0 OR hierarchical depth>=1 CALL programs with optional Lean 4 export.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string" },
                    "input": { "type": "array", "items": { "type": "string" } },
                    "stop_variable": { "type": "integer", "minimum": 0 },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["pid", "input", "stop_variable"]
            }
        },
        {
            "name": "blind_synthesize_sequence",
            "description": "Algebraically synthesize and verify a compact Blind PID reproducing an observed integer sequence.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "sequence": { "type": "array", "items": { "type": "string" } },
                    "max_order": { "type": "integer", "minimum": 1, "maximum": 5, "default": 5 },
                    "max_ops": { "type": "integer", "minimum": 1 }
                },
                "required": ["sequence"]
            }
        },
        {
            "name": "lookup_succinct_store",
            "description": "Open an immutable BLNDSUCC v1 snapshot via zero-copy mmap (< 1 ms) and look up a cluster in O(1) by 128-bit hex hash, PID behavioral hash, or cluster index.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Path to a .blndsucc snapshot file" },
                    "hash": { "type": "string", "description": "32-character hex 128-bit quotient/behavioral hash" },
                    "pid": { "type": "string", "description": "Optional decimal PID to hash behaviorally and look up" },
                    "cid": { "type": "integer", "minimum": 0, "description": "Optional 0-based cluster index" },
                    "l0": { "type": "boolean" },
                    "d0": { "type": "boolean" },
                    "depth": { "type": "integer", "minimum": 0 },
                    "deltas": { "type": "integer", "minimum": 0 }
                },
                "required": ["path"]
            }
        }
    ]);
    if let Value::Array(ref mut items) = val {
        items.extend(research_tools_schema());
        items.extend(verify_tools_schema());
        items.extend(programs_tools_schema());
        items.extend(atlas_tools_schema());
        items.extend(past_tools_schema());
    }
    val
}

fn handle_tool_call(state: &mut McpState, req_id: Value, params: &Value) -> Value {
    let Some(name) = params.get("name").and_then(Value::as_str) else {
        return rpc_err(req_id, -32602, "tools/call requires params.name");
    };
    let args = params
        .get("arguments")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let res = match name {
        "blind_evaluate" => handle_evaluate(state, &args),
        "blind_first_zero" => handle_first_zero(state, &args),
        "blind_inspect" => handle_inspect(state, &args),
        "blind_search_sequence" => handle_search_sequence(state, &args),
        "blind_census" => handle_census(&args),
        "blind_synth_matrix" => handle_synth_matrix(&args),
        "blind_prove_never" => handle_prove_never(state, &args),
        "blind_synthesize_sequence" => handle_synthesize_sequence(&args),
        "lookup_succinct_store" => handle_lookup_succinct_store(&args),
        "blind_compile_xd" => handle_compile_xd(&args),
        "blind_conjecture_check" => handle_conjecture_check(state, &args),
        "blind_hunt_frontier" => handle_hunt_frontier(&args),
        "blind_export_formal" => handle_export_formal(state, &args),
        "blind_verify_its" => handle_verify_its(&args),
        "blind_verify_qdq_int8" => handle_verify_qdq_int8(&args),
        "blind_decide_skolem" => handle_decide_skolem(&args),
        "blind_synthesize_mcm_shl" => handle_synthesize_mcm_shl(&args),
        "blind_synthesize_gf2_xor" => {
            return match handle_synthesize_gf2_xor_raw(&args) {
                Ok(text) => rpc_ok(
                    req_id,
                    json!({
                        "content": [{ "type": "text", "text": text }],
                        "isError": false
                    }),
                ),
                Err(msg) => rpc_ok(
                    req_id,
                    json!({
                        "content": [{ "type": "text", "text": json!({ "error": msg }).to_string() }],
                        "isError": true
                    }),
                ),
            };
        }
        "blind_build_universal_l0" => handle_build_universal_l0(&args),
        "blind_ehrhart_hrep" => handle_ehrhart_hrep(&args),
        "blind_census_depth1" => handle_census_depth1(&args),
        "blind_fuse_relays" => handle_fuse_relays(&args),
        "blind_prime_decompose" => handle_prime_decompose(&args),
        "blind_hunt_prime_frontier" => handle_hunt_prime_frontier(&args),
        "blind_verify_multiloc_its" => handle_verify_multiloc_its(&args),
        "blind_hoist_hierarchy" => handle_hoist_hierarchy(&args),
        "blind_render_table_window" => handle_render_table_window(&args),
        "blind_prime_atlas_search" => handle_prime_atlas_search(&args),
        "blind_certify_gf2_circuit" => handle_certify_gf2_circuit(&args),
        "blind_decide_bb_tm" => handle_decide_bb_tm(&args),
        "blind_past_forest" => handle_past_forest(&args),
        "blind_prune_cone" => handle_prune_cone(&args),
        "blind_past_ancestor_tree" => handle_past_ancestor_tree(&args),
        "blind_inverse_search_batch" => handle_inverse_search_batch(&args),
        "blind_inverse_hier" => handle_inverse_hier(&args),
        "blind_reduce_l1" => handle_reduce_l1(&args),
        "blind_past_age" => handle_past_age(&args),
        "blind_phase_atlas" => handle_phase_atlas(&args),
        "blind_hier_basin_prove" => handle_hier_basin_prove(&args),
        "blind_macro_pyramid" => handle_macro_pyramid(&args),
        "blind_query_programs" => handle_query_programs(&args),
        "blind_trace_genealogy" => handle_trace_genealogy(&args),
        "blind_universal_cts" => handle_universal_cts(&args),
        "blind_compile_tipl" => handle_compile_tipl(&args),
        _ => return rpc_err(req_id, -32602, format!("unknown tool: {name}")),
    };
    match res {
        Ok(payload) => rpc_ok(
            req_id,
            json!({
                "content": [{ "type": "text", "text": serde_json::to_string(&payload).unwrap_or_default() }],
                "isError": false
            }),
        ),
        Err(msg) => rpc_ok(
            req_id,
            json!({
                "content": [{ "type": "text", "text": json!({ "error": msg }).to_string() }],
                "isError": true
            }),
        ),
    }
}

pub(crate) fn parse_nat_field(
    args: &Value,
    key: &str,
    default: Option<&str>,
) -> Result<Nat, String> {
    match args.get(key) {
        Some(Value::String(s)) => Nat::from_decimal_str(s.trim()),
        Some(Value::Number(n)) => n
            .as_u64()
            .map(Nat::from_u64)
            .ok_or_else(|| format!("{key} must be a nonnegative integer")),
        None => match default {
            Some(d) => Nat::from_decimal_str(d),
            None => Err(format!("missing required field '{key}'")),
        },
        _ => Err(format!("{key} must be a decimal string or integer")),
    }
}

pub(crate) fn parse_nat_array(args: &Value, key: &str) -> Result<Vec<Nat>, String> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::String(s)) => parse_nat_list(s),
        Some(Value::Array(items)) => items
            .iter()
            .map(|v| match v {
                Value::String(s) => Nat::from_decimal_str(s.trim()),
                Value::Number(n) => n
                    .as_u64()
                    .map(Nat::from_u64)
                    .ok_or_else(|| format!("{key} entries must be nonnegative integers")),
                _ => Err(format!("{key} entries must be strings or integers")),
            })
            .collect(),
        _ => Err(format!("{key} must be an array or comma-separated string")),
    }
}

pub(crate) fn parse_limits(args: &Value) -> Result<Limits, String> {
    let l0 = args.get("l0").and_then(Value::as_bool).unwrap_or(false);
    let d0 = args.get("d0").and_then(Value::as_bool).unwrap_or(false);
    let depth = args
        .get("depth")
        .and_then(Value::as_u64)
        .or_else(|| l0.then_some(0));
    let deltas = args
        .get("deltas")
        .and_then(Value::as_u64)
        .or_else(|| d0.then_some(0));
    let lim = Limits {
        max_depth: depth,
        max_deltas: deltas,
        ..Limits::default()
    };
    lim.validate().map_err(|e| e.to_string())?;
    Ok(lim)
}

fn format_bounded_nat(n: &Nat, max_digits: usize) -> Value {
    let bits = n.bit_len();
    let max_d = max_digits.max(16);
    if bits > (max_d as u64).saturating_mul(4).saturating_add(64) {
        return json!({ "truncated": true, "bit_len": bits });
    }
    let s = n.to_decimal_string();
    if s.len() <= max_d {
        Value::String(s)
    } else {
        let keep = (max_d / 2).max(8);
        json!({
            "truncated": true,
            "bit_len": bits,
            "digits": s.len(),
            "prefix": &s[..keep],
            "suffix": &s[s.len() - keep..],
        })
    }
}

fn format_stop(sr: &StopResult, max_digits: usize) -> Value {
    match sr {
        StopResult::Found(t) => {
            json!({ "kind": "found", "step": format_bounded_nat(t, max_digits) })
        }
        StopResult::UpTo(t) => {
            json!({ "kind": "up_to", "step": format_bounded_nat(t, max_digits) })
        }
        StopResult::Never => json!({ "kind": "never" }),
    }
}

fn handle_evaluate(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let pid = parse_nat_field(args, "pid", None)?;
    let lim = parse_limits(args)?;
    let steps = parse_nat_field(args, "steps", Some("1"))?;
    let stop = args.get("stop").and_then(Value::as_u64).map(|v| v as usize);
    let max_digits = args
        .get("max_digits")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_DIGITS, |v| (v as usize).max(16));
    let raw_in = parse_nat_array(args, "input")?;

    let ir = state
        .pool
        .analyze(&pid, &lim, None)
        .map_err(|e| e.to_string())?;
    if raw_in.len() > ir.width {
        return Err(format!(
            "input length {} exceeds program width {}",
            raw_in.len(),
            ir.width
        ));
    }
    let mut initial = raw_in;
    initial.resize(ir.width, Nat::ZERO);
    let res = state
        .pool
        .evaluate(&ir, &initial, &steps, stop)
        .map_err(|e| e.to_string())?;
    let vals: Vec<Value> = res
        .values
        .iter()
        .map(|v| format_bounded_nat(v, max_digits))
        .collect();
    Ok(json!({
        "pid": pid.to_decimal_string(),
        "width": ir.width,
        "values": vals,
        "steps": format_bounded_nat(&res.steps, max_digits),
        "first_zero": format_stop(&res.first_zero, max_digits),
        "terminated": res.terminated,
    }))
}

fn handle_first_zero(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let pid = parse_nat_field(args, "pid", None)?;
    let lim = parse_limits(args)?;
    let steps = parse_nat_field(args, "steps", Some("1000"))?;
    let stop = args
        .get("stop")
        .and_then(Value::as_u64)
        .ok_or("missing required integer field 'stop'")? as usize;
    let max_digits = args
        .get("max_digits")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_DIGITS, |v| (v as usize).max(16));
    let raw_in = parse_nat_array(args, "input")?;

    let ir = state
        .pool
        .analyze(&pid, &lim, None)
        .map_err(|e| e.to_string())?;
    if stop >= ir.width {
        return Err(format!(
            "stop variable {stop} out of range for width {}",
            ir.width
        ));
    }
    if raw_in.len() > ir.width {
        return Err(format!(
            "input length {} exceeds program width {}",
            raw_in.len(),
            ir.width
        ));
    }
    let mut initial = raw_in;
    initial.resize(ir.width, Nat::ZERO);
    let sr = state
        .pool
        .first_zero_until(&ir, &initial, &steps, stop)
        .map_err(|e| e.to_string())?;
    Ok(json!({
        "pid": pid.to_decimal_string(),
        "width": ir.width,
        "stop": stop,
        "first_zero": format_stop(&sr, max_digits),
    }))
}

/// Inspect a PID via simulation-free `Pool::inspect` (`ProgramCertificate`).
fn handle_inspect(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let pid = parse_nat_field(args, "pid", None)?;
    let lim = parse_limits(args)?;
    let max_ops = args
        .get("max_ops")
        .and_then(Value::as_u64)
        .map(|v| (v as usize).clamp(1, 10_000));
    let cert = state
        .pool
        .inspect(&pid, &lim, max_ops)
        .map_err(|e| e.to_string())?;
    let ir = state
        .pool
        .analyze(&pid, &lim, max_ops)
        .map_err(|e| e.to_string())?;
    let engine = classify_region_engine(&ir);
    let nodes = decode(&pid, &lim, max_ops).map_err(|e| e.to_string())?;
    let mut val = serde_json::to_value(&cert).map_err(|e| e.to_string())?;
    if let Some(obj) = val.as_object_mut() {
        obj.insert("pid".into(), Value::String(pid.to_decimal_string()));
        obj.insert("engine_class".into(), Value::String(engine.label()));
        obj.insert("tree".into(), Value::String(format_nodes(&nodes, 0)));
    }
    Ok(val)
}

fn handle_search_sequence(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let start = parse_nat_field(args, "start", Some("1"))?;
    let count = args
        .get("count")
        .and_then(Value::as_u64)
        .unwrap_or(500)
        .clamp(1, MAX_SEARCH_COUNT);
    let lim = parse_limits(args)?;
    let limit = args
        .get("limit")
        .and_then(Value::as_u64)
        .map_or(10, |v| (v as usize).clamp(1, MAX_PAGE_LIMIT));
    let offset = args.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;
    let fetch = offset.saturating_add(limit);

    let mut atlas = SequenceAtlas::new(lim);
    atlas.index_range(&mut state.pool, &start, count);

    let mut out = if let Some(io_raw) = args.get("io").and_then(Value::as_str) {
        let pairs = parse_io_pairs(io_raw)?;
        let steps = parse_nat_field(args, "steps", Some("1"))?;
        let probe = if args.get("probe").is_some() {
            Some(parse_nat_array(args, "probe")?)
        } else {
            None
        };
        let res = atlas.query_io(&mut state.pool, &pairs, &steps, probe.as_deref(), fetch);
        io_result_to_json(&res)
    } else {
        let seed = if args.get("seed").is_some() {
            parse_nat_array(args, "seed")?
        } else {
            vec![Nat::ONE, Nat::ONE]
        };
        let var = args.get("var").and_then(Value::as_u64).unwrap_or(0) as usize;
        let prefix = parse_nat_array(args, "prefix")?;
        let res = atlas.query_orbit(&mut state.pool, &seed, var, &prefix, fetch);
        orbit_result_to_json(&res)
    };

    if let Some(obj) = out.as_object_mut() {
        for field in ["matches", "next_predictions", "probe_predictions"] {
            if let Some(Value::Array(arr)) = obj.get_mut(field) {
                let page: Vec<Value> = arr.iter().skip(offset).take(limit).cloned().collect();
                *arr = page;
            }
        }
        obj.insert("offset".to_string(), json!(offset));
        obj.insert("limit".to_string(), json!(limit));
    }
    Ok(out)
}

fn handle_census(args: &Value) -> Result<Value, String> {
    let start = parse_nat_field(args, "start", Some("1"))?;
    let count = args
        .get("count")
        .and_then(Value::as_u64)
        .unwrap_or(1000)
        .clamp(1, MAX_CENSUS_COUNT);
    let lim = parse_limits(args)?;
    let samples = args
        .get("samples")
        .and_then(Value::as_u64)
        .map_or(3, |v| (v as usize).min(20));
    let quotient = args
        .get("quotient")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let limit = args
        .get("limit")
        .and_then(Value::as_u64)
        .map_or(20, |v| (v as usize).clamp(1, MAX_PAGE_LIMIT));
    let offset = args.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;

    let report = run_census_with_options(&start, count, &lim, samples, None, quotient);
    let total_classes = report.classes.len();
    let classes: Vec<Value> = report
        .classes
        .iter()
        .skip(offset)
        .take(limit)
        .map(|c| {
            json!({
                "class": c.label,
                "count": c.count,
                "percentage": c.percentage,
                "samples": c.samples,
            })
        })
        .collect();
    let mut resp = json!({
        "start": report.start.to_decimal_string(),
        "count": report.count,
        "total_decoded": report.total_decoded,
        "decode_errors": report.decode_errors,
        "elapsed_ms": report.elapsed_ms,
        "pids_per_sec": report.pids_per_sec,
        "total_classes": total_classes,
        "offset": offset,
        "limit": limit,
        "classes": classes,
    });
    let fmt_bd = |name_key: &str, rows: Vec<(&str, u64, f64, f64, &[String])>| -> Value {
        Value::Array(
            rows.into_iter()
                .map(|(n, c, p, tp, s)| {
                    json!({ name_key: n, "count": c, "percentage": p, "total_percentage": tp, "samples": s })
                })
                .collect(),
        )
    };
    if !report.hierarchy_breakdown.is_empty() {
        resp["hierarchy_breakdown"] = fmt_bd(
            "class",
            report
                .hierarchy_breakdown
                .iter()
                .map(|h| {
                    (
                        h.label.as_str(),
                        h.count,
                        h.percentage,
                        h.total_percentage,
                        h.samples.as_slice(),
                    )
                })
                .collect(),
        );
    }
    if !report.l0_frontier.is_empty() {
        resp["l0_frontier"] = fmt_bd(
            "class",
            report
                .l0_frontier
                .iter()
                .map(|f| {
                    (
                        f.label.as_str(),
                        f.count,
                        f.percentage,
                        f.total_percentage,
                        f.samples.as_slice(),
                    )
                })
                .collect(),
        );
    }
    if !report.l1h1_d0_breakdown.is_empty() {
        resp["l1h1_d0_breakdown"] = fmt_bd(
            "regime",
            report
                .l1h1_d0_breakdown
                .iter()
                .map(|r| {
                    (
                        r.regime.as_str(),
                        r.count,
                        r.percentage,
                        r.total_percentage,
                        r.samples.as_slice(),
                    )
                })
                .collect(),
        );
    }
    if let Some(ref q) = report.quotient {
        let ratio = |tot: u64, uniq: u64| {
            if uniq > 0 {
                (tot as f64) / (uniq as f64)
            } else {
                0.0
            }
        };
        let fmt_top = |xs: &[blind_core::census::QuotientClass]| -> Value {
            Value::Array(xs.iter().map(|c| json!({ "hash_hex": c.hash_hex, "count": c.count, "min_pid": c.min_pid })).collect())
        };
        resp["quotient"] = json!({
            "d0_total": q.d0_total,
            "d0_unique_matrices": q.d0_unique_matrices,
            "d0_compression_ratio": ratio(q.d0_total, q.d0_unique_matrices),
            "d0_top_classes": fmt_top(&q.d0_top_classes),
            "guard_flow_total": q.guard_flow_total,
            "guard_flow_unique_classes": q.guard_flow_unique_classes,
            "guard_flow_compression_ratio": ratio(q.guard_flow_total, q.guard_flow_unique_classes),
            "guard_flow_top_classes": fmt_top(&q.guard_flow_top_classes),
        });
    }
    Ok(resp)
}

fn handle_synth_matrix(args: &Value) -> Result<Value, String> {
    let matrix = args
        .get("matrix")
        .and_then(Value::as_str)
        .ok_or("missing required string field 'matrix'")?;
    let signed = args.get("signed").and_then(Value::as_bool).unwrap_or(false);
    let shortest = args
        .get("shortest")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let canonical = args
        .get("canonical")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let max_ops = args
        .get("max_ops")
        .and_then(Value::as_u64)
        .map(|v| v as usize);

    let (n, tokens) = parse_matrix_tokens(matrix, signed).map_err(|e| e.to_string())?;
    let (syn, mat_hash, _, proved, _, _) = if signed {
        let data = tokens
            .iter()
            .map(|t| t.parse::<i64>().map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        synth_signed_core(n, &data, canonical, max_ops)?
    } else {
        let data = tokens
            .iter()
            .map(|t| Nat::from_decimal_str(t))
            .collect::<Result<Vec<_>, _>>()?;
        synth_nat_core(n, data, shortest, canonical, max_ops)?
    };
    let ops: Vec<Value> = syn
        .ops
        .iter()
        .map(|op| json!([op.src_slice(), op.guard_slice(), op.target_slice()]))
        .collect();
    Ok(json!({
        "pid": syn.pid.to_decimal_string(),
        "width": syn.width,
        "auxiliaries": syn.auxiliaries,
        "indexmap": syn.indexmap,
        "ops": ops,
        "matrix_hash": mat_hash.as_ref().map(hex16),
        "signed": signed,
        "proved": proved,
    }))
}

fn handle_prove_never(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let pid_str = args
        .get("pid")
        .and_then(Value::as_str)
        .ok_or("missing required string field 'pid'")?;
    let pid = Nat::from_decimal_str(pid_str).map_err(|e| format!("invalid pid: {e}"))?;
    let sv = args
        .get("stop_variable")
        .and_then(Value::as_u64)
        .ok_or("missing required integer field 'stop_variable'")? as usize;
    let arr = args
        .get("input")
        .and_then(Value::as_array)
        .ok_or("missing required array field 'input'")?;
    let mut init = Vec::with_capacity(arr.len());
    for item in arr {
        let tok = item
            .as_str()
            .ok_or("input elements must be decimal strings")?;
        init.push(Nat::from_decimal_str(tok).map_err(|e| format!("invalid input: {e}"))?);
    }
    let lim = parse_limits(args)?;
    let ir = state
        .pool
        .analyze(&pid, &lim, None)
        .map_err(|e| e.to_string())?;
    if sv >= ir.width {
        return Err(format!(
            "stop_variable {sv} out of range for width {}",
            ir.width
        ));
    }
    if init.len() > ir.width {
        return Err(format!(
            "input length {} exceeds width {}",
            init.len(),
            ir.width
        ));
    }
    init.resize(ir.width, Nat::ZERO);
    let Some(cert) = prove_never_region_certificate(&ir, &init, sv, Some(&pid)) else {
        return Ok(json!({ "proven": false, "certificate": Value::Null }));
    };
    verify_proof_region_certificate(&ir, &init, &cert).map_err(|e| e.to_string())?;
    let want_lean = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let lean4 = want_lean.then(|| export_lean4_region_theorem(&ir, &init, &cert));
    Ok(json!({
        "proven": true,
        "certificate": cert,
        "lean4": lean4,
    }))
}

fn handle_synthesize_sequence(args: &Value) -> Result<Value, String> {
    let arr = args
        .get("sequence")
        .and_then(Value::as_array)
        .ok_or("missing required array field 'sequence'")?;
    let mut seq = Vec::with_capacity(arr.len());
    for item in arr {
        let tok = item
            .as_str()
            .ok_or("sequence elements must be decimal strings")?;
        seq.push(Nat::from_decimal_str(tok).map_err(|e| format!("invalid term: {e}"))?);
    }
    let max_order = args
        .get("max_order")
        .and_then(Value::as_u64)
        .unwrap_or(5)
        .clamp(1, 5) as usize;
    let max_ops = args
        .get("max_ops")
        .and_then(Value::as_u64)
        .map(|v| v as usize);
    let Some(res) = synthesize_program_for_sequence(&seq, max_order, max_ops) else {
        return Ok(json!({ "synthesized": false, "program": Value::Null }));
    };
    Ok(json!({ "synthesized": true, "program": res }))
}

fn handle_lookup_succinct_store(args: &Value) -> Result<Value, String> {
    let path_str = args
        .get("path")
        .and_then(Value::as_str)
        .ok_or("missing required string field 'path'")?;
    let hash = args.get("hash").and_then(Value::as_str);
    let pid = match args.get("pid") {
        Some(Value::String(s)) => Some(s.clone()),
        Some(Value::Number(n)) => Some(n.to_string()),
        _ => None,
    };
    let cid = args.get("cid").and_then(Value::as_u64).map(|v| v as usize);
    let lim = parse_limits(args)?;
    lookup_succinct_query(
        std::path::Path::new(path_str),
        hash,
        pid.as_deref(),
        cid,
        &lim,
    )
}
