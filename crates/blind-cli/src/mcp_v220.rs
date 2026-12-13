//! Wave 67-68 (Blind v2.2.0) MCP v2 tools (bringing total MCP tools from 32 to 34) plus
//! shared JSON report builder reused by Blind Studio v4.2 (`POST /api/past_tree`):
//! - `blind_past_ancestor_tree`
//! - `blind_inverse_search_batch`

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_ir::past::{
    inv_prog_concrete, inv_region_concrete, past_ancestor_tree as core_past_ancestor_tree,
    InDegreeKind, PastTreeResult,
};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use blind_store::{inverse_search_primes_batch, inverse_search_primes_partial_batch, PrimeAtlas};
use serde_json::{json, Value};
use std::collections::HashSet;
use std::sync::Arc;

const MAX_TREE_DEPTH: usize = 16;
const MAX_TREE_NODES: usize = 4096;
const MAX_ATLAS_COUNT: u64 = 100_000;
const MAX_BATCH_QUERIES: usize = 256;

type ExactPairs = Vec<(Vec<u64>, Vec<u64>)>;
type PartialPairs = Vec<(Vec<u64>, Vec<Option<u64>>)>;

pub(crate) fn v220_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_past_ancestor_tree",
            "description": "Compute bounded BFS backward ancestor tree P^{-k}(root) for flat L0 or hierarchical CALL programs (uses exact past_ancestor_tree on flat regions and inv_region_concrete on CALL regions, soundly reporting Unknown for depth >= 2).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "root": { "type": "array", "description": "Root state vector y in N^W (nonnegative integers or decimal strings)" },
                    "state": { "type": "array", "description": "Alias for `root`" },
                    "max_depth": { "type": "integer", "minimum": 0, "maximum": 16, "default": 4 },
                    "max_nodes": { "type": "integer", "minimum": 0, "maximum": 4096, "default": 256 },
                    "stop_variable": { "type": ["integer", "null"], "minimum": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "l0", "d0", null], "default": "canonical" },
                    "width": { "type": "integer", "minimum": 0 }
                },
                "required": ["root"]
            }
        }),
        json!({
            "name": "blind_inverse_search_batch",
            "description": "Ordered batch compositional inverse program synthesis sharing one inverse-optimized PrimeAtlas (build_range_for_inverse). Output vectors may include null wildcards for unobserved scratch registers.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "canonical"], "default": "l0" },
                    "max_compose_depth": { "type": "integer", "minimum": 1, "maximum": 3, "default": 2 },
                    "queries": {
                        "type": "array",
                        "description": "Ordered list of inverse queries, each an array of [[in_vec], [out_vec_with_optional_nulls]] pairs"
                    }
                },
                "required": ["queries"]
            }
        }),
    ]
}

fn parse_limits_str(s: &str) -> Result<Limits, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok(Limits::l0()),
        "d0" => Ok(Limits::d0()),
        "canonical" | "full" | "default" | "unlimited" => Ok(Limits::default()),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        )),
    }
}

fn parse_limits_val(v: Option<&Value>, default_limits: Limits) -> Result<Limits, String> {
    match v {
        None => Ok(default_limits),
        Some(Value::Null) => Ok(Limits::default()),
        Some(Value::String(s)) => parse_limits_str(s),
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

fn parse_limits_kind_label(s: &str) -> Result<&'static str, String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok("l0"),
        "d0" => Ok("d0"),
        "canonical" | "full" | "default" | "unlimited" => Ok("canonical"),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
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

fn in_degree_kind_str(kind: InDegreeKind) -> &'static str {
    match kind {
        InDegreeKind::GardenOfEden => "GardenOfEden",
        InDegreeKind::Finite => "Finite",
        InDegreeKind::InfiniteRay => "InfiniteRay",
        InDegreeKind::Unknown => "Unknown",
    }
}

fn parse_region_arg(args: &Value) -> Result<(Arc<RegionIr>, usize, Option<String>), String> {
    let prog = args
        .get("program")
        .or_else(|| args.get("pid"))
        .or_else(|| args.get("ops"))
        .ok_or_else(|| "missing required field 'program' (or 'pid'/'ops')".to_string())?;
    let width_opt = args
        .get("width")
        .and_then(Value::as_u64)
        .map(|u| u as usize);
    let lim = parse_limits_val(args.get("limits"), Limits::default())?;

    if let Some(arr) = prog.as_array() {
        let mut ops = Vec::with_capacity(arr.len());
        let mut max_v = 0usize;
        for (i, row) in arr.iter().enumerate() {
            let triple = row.as_array().filter(|a| a.len() == 3).ok_or_else(|| {
                format!("ops[{i}] must be a 3-element array [sources, guards, targets]")
            })?;
            let parse_u32s = |val: &Value, lbl: &str| -> Result<Vec<u32>, String> {
                val.as_array()
                    .ok_or_else(|| format!("ops[{i}].{lbl} must be an array"))?
                    .iter()
                    .map(|x| {
                        let u = x
                            .as_u64()
                            .ok_or_else(|| format!("ops[{i}].{lbl} entries must be u32"))?;
                        u32::try_from(u).map_err(|_| format!("ops[{i}].{lbl} entry exceeds u32"))
                    })
                    .collect()
            };
            let s = parse_u32s(&triple[0], "sources")?;
            let g = parse_u32s(&triple[1], "guards")?;
            let t = parse_u32s(&triple[2], "targets")?;
            for &v in s.iter().chain(&g).chain(&t) {
                max_v = max_v.max(v as usize + 1);
            }
            ops.push(CompactOp::from_slices(&s, &g, &t));
        }
        let eff_w = match width_opt {
            Some(w) if w < max_v => {
                return Err(format!(
                    "width {w} is smaller than maximum variable index + 1 ({max_v})"
                ));
            }
            Some(w) => w,
            None => max_v,
        };
        return Ok((region_from_flat_ops(ops, eff_w), eff_w, None));
    }

    let pid_str = match prog {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "program PID must be a positive integer".to_string())?,
        _ => {
            return Err(
                "program must be a positive PID or a list of [sources, guards, targets] ops"
                    .to_string(),
            );
        }
    };
    let pid = Nat::from_decimal_str(&pid_str).map_err(|e| format!("invalid PID: {e}"))?;
    if pid.is_zero() {
        return Err("program PID must be >= 1".to_string());
    }
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let eff_w = match width_opt {
        Some(w) if w < ir.width => {
            return Err(format!(
                "width {w} is smaller than decoded program width {}",
                ir.width
            ));
        }
        Some(w) => w,
        None => ir.width,
    };
    Ok((ir, eff_w, Some(pid.to_decimal_string())))
}

fn parse_nat_arr(v: &Value, name: &str) -> Result<Vec<Nat>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{name} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let nat = match item {
            Value::Number(n) => n
                .as_u64()
                .map(Nat::from_u64)
                .ok_or_else(|| format!("{name}[{i}] must be a nonnegative integer"))?,
            Value::String(s) => {
                Nat::from_decimal_str(s.trim()).map_err(|e| format!("invalid {name}[{i}]: {e}"))?
            }
            _ => {
                return Err(format!(
                    "{name}[{i}] must be a nonnegative integer or string"
                ))
            }
        };
        out.push(nat);
    }
    Ok(out)
}

fn compute_region_past_tree(
    ir: &RegionIr,
    root: &[Nat],
    max_depth: usize,
    max_nodes: usize,
    stop_var: Option<usize>,
) -> (&'static str, PastTreeResult) {
    if let Some(ops) = ir.flat_ops() {
        let root_info = inv_prog_concrete(ops, ir.width, root, 16);
        let tree = core_past_ancestor_tree(ops, ir.width, root, max_depth, max_nodes, stop_var);
        return (in_degree_kind_str(root_info.kind), tree);
    }
    let root_req = max_nodes.clamp(16, 256);
    let root_info = inv_region_concrete(ir, root, root_req);
    let root_kind = in_degree_kind_str(root_info.kind);
    if max_nodes == 0 {
        return (
            root_kind,
            PastTreeResult {
                layer_counts: Vec::new(),
                saturated: false,
                hit_infinite_ray: false,
                total_nodes: 0,
            },
        );
    }
    let mut visited: HashSet<Vec<Nat>> = HashSet::new();
    let root_vec = root.to_vec();
    visited.insert(root_vec.clone());
    let mut frontier = vec![root_vec];
    let mut layer_counts = vec![1usize];
    let mut total_nodes = 1usize;
    let mut hit_infinite_ray = false;
    let mut saturated = false;
    let mut cached_root = Some(root_info);

    for _depth in 1..=max_depth {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        let mut any_truncated = false;
        let mut hit_budget = false;

        for node in &frontier {
            let remaining = max_nodes.saturating_sub(total_nodes);
            let req = remaining.saturating_add(4).min(max_nodes.max(16));
            let info = match cached_root.take() {
                Some(ri) => ri,
                None => inv_region_concrete(ir, node, req),
            };
            if info.kind == InDegreeKind::Unknown {
                any_truncated = true;
                continue;
            }
            if info.kind == InDegreeKind::InfiniteRay {
                let ray_runs = match stop_var {
                    None => true,
                    Some(sv) => info.predecessors.iter().any(|p| !p[sv].is_zero()),
                };
                if ray_runs {
                    hit_infinite_ray = true;
                }
            }
            if info.truncated {
                any_truncated = true;
            }
            for pred in info.predecessors {
                if let Some(sv) = stop_var {
                    if pred[sv].is_zero() {
                        continue;
                    }
                }
                if total_nodes >= max_nodes {
                    hit_budget = true;
                    break;
                }
                if visited.insert(pred.clone()) {
                    total_nodes += 1;
                    next_frontier.push(pred);
                }
            }
            if hit_budget {
                break;
            }
        }

        if next_frontier.is_empty() {
            if !hit_infinite_ray && !any_truncated && !hit_budget {
                saturated = true;
            }
            break;
        }
        layer_counts.push(next_frontier.len());
        frontier = next_frontier;
        if hit_budget || total_nodes >= max_nodes {
            break;
        }
    }

    (
        root_kind,
        PastTreeResult {
            layer_counts,
            saturated,
            hit_infinite_ray,
            total_nodes,
        },
    )
}

/// Shared report builder for MCP `blind_past_ancestor_tree` and Studio v4.2 `POST /api/past_tree`.
pub(crate) fn past_ancestor_tree_report(args: &Value) -> Result<Value, String> {
    let (mut ir, raw_width, pid_str) = parse_region_arg(args)?;
    let root_val = args
        .get("root")
        .or_else(|| args.get("state"))
        .ok_or_else(|| "missing required array field 'root' (or 'state')".to_string())?;
    let mut root = parse_nat_arr(root_val, "root")?;
    let eff_width = if pid_str.is_none() && args.get("width").is_none() {
        raw_width.max(root.len())
    } else {
        raw_width
    };
    if root.len() > eff_width {
        return Err(format!(
            "root length {} exceeds program width {eff_width}",
            root.len()
        ));
    }
    root.resize(eff_width, Nat::ZERO);

    let max_depth = args
        .get("max_depth")
        .and_then(Value::as_u64)
        .unwrap_or(4)
        .min(MAX_TREE_DEPTH as u64) as usize;
    let max_nodes = args
        .get("max_nodes")
        .and_then(Value::as_u64)
        .unwrap_or(256)
        .min(MAX_TREE_NODES as u64) as usize;
    let stop_var = match args.get("stop_variable") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| "stop_variable must be a nonnegative integer or null".to_string())?
                as usize,
        ),
    };
    if let Some(sv) = stop_var {
        if eff_width == 0 || sv >= eff_width {
            return Err(format!(
                "stop_variable {sv} out of range for width {eff_width}"
            ));
        }
    }

    if ir.width != eff_width {
        Arc::make_mut(&mut ir).width = eff_width;
    }
    let (kind_str, tree) = compute_region_past_tree(&ir, &root, max_depth, max_nodes, stop_var);
    Ok(json!({
        "pid": pid_str,
        "width": eff_width,
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "root": root.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
        "max_depth": max_depth,
        "max_nodes": max_nodes,
        "stop_variable": stop_var,
        "in_degree_kind": kind_str,
        "layer_counts": tree.layer_counts,
        "saturated": tree.saturated,
        "hit_infinite_ray": tree.hit_infinite_ray,
        "total_nodes": tree.total_nodes,
    }))
}

pub(crate) fn handle_past_ancestor_tree(args: &Value) -> Result<Value, String> {
    past_ancestor_tree_report(args)
}

pub(crate) fn parse_partial_pairs(
    val: &Value,
    field: &str,
) -> Result<(PartialPairs, bool), String> {
    let arr = val
        .as_array()
        .ok_or_else(|| format!("missing required array field '{field}'"))?;
    let mut pairs = Vec::with_capacity(arr.len());
    let mut has_wildcard = false;
    for (idx, p) in arr.iter().enumerate() {
        let pair_arr = p
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("{field}[{idx}] must be [in_vec, out_vec]"))?;
        let inp: Vec<u64> = pair_arr[0]
            .as_array()
            .ok_or_else(|| format!("{field}[{idx}].in must be an array"))?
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

pub(crate) fn partial_to_exact_pairs(pairs: PartialPairs) -> ExactPairs {
    pairs
        .into_iter()
        .map(|(inp, out)| (inp, out.into_iter().map(Option::unwrap).collect()))
        .collect()
}

pub(crate) fn handle_inverse_search_batch(args: &Value) -> Result<Value, String> {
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
    let limits =
        parse_limits_kind_label(args.get("limits").and_then(Value::as_str).unwrap_or("l0"))?;
    let max_depth = args
        .get("max_compose_depth")
        .and_then(Value::as_u64)
        .unwrap_or(2)
        .clamp(1, 3) as usize;
    let queries_arr = args
        .get("queries")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'queries'".to_string())?;
    if queries_arr.len() > MAX_BATCH_QUERIES {
        return Err(format!(
            "queries length {} exceeds MCP limit {MAX_BATCH_QUERIES}",
            queries_arr.len()
        ));
    }

    let mut queries = Vec::with_capacity(queries_arr.len());
    let mut any_wildcard = false;
    for (qi, qv) in queries_arr.iter().enumerate() {
        let (q, wc) = parse_partial_pairs(qv, &format!("queries[{qi}]"))?;
        any_wildcard |= wc;
        queries.push(q);
    }

    if queries.is_empty() {
        return Ok(json!({
            "p0": p0.to_string(),
            "count": count,
            "limits": limits,
            "atlas_entries": 0usize,
            "query_count": 0usize,
            "results": [],
        }));
    }

    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
    let results = if any_wildcard {
        inverse_search_primes_partial_batch(&atlas, &queries, max_depth)
    } else {
        let exact: Vec<ExactPairs> = queries.into_iter().map(partial_to_exact_pairs).collect();
        inverse_search_primes_batch(&atlas, &exact, max_depth)
    };
    let rows: Vec<Value> = results
        .into_iter()
        .map(|res| {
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
        })
        .collect();
    Ok(json!({
        "p0": p0.to_string(),
        "count": count,
        "limits": atlas.limits_kind(),
        "atlas_entries": atlas.len(),
        "query_count": rows.len(),
        "results": rows,
    }))
}
