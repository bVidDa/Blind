//! Pure-Rust JSON action dispatcher for `blind-wasm` (zero floats, `wasm32`-clean).

use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::{
    emit_lean4_l1_reduce, reduce_l1_to_l0 as core_reduce_l1_to_l0, L1ReduceRegime,
};
use blind_core::l0::{
    build_phase_atlas as core_build_phase_atlas, emit_lean4_phase_atlas_region,
    emit_smt2_phase_atlas_region, PhaseAtlas, PhaseCertKind, PhaseKind,
};
use blind_core::tipl_parse::compile_tipl_source;
use blind_ir::past::{compute_past_age_region, AgeKind};
use blind_ir::{
    classify_prime_sieve_l0, lower_tree, prime_factorize_l0, region_from_flat_ops, CompactOp,
    PrimeSieveClass, RegionIr,
};
use blind_store::{hash16_hex, inverse_search_hier, PartialIoPair, PrimeAtlas};
use blind_table::{
    inspect_table_cell, render_table_window, TableCellQuery, TableCoord, TableLimitsKind,
    TableMode, TableWindowQuery,
};
use serde_json::{json, Value};

pub const WASM_VERSION: &str = "2.4.0";

const SUPPORTED_ACTIONS: &[&str] = &[
    "health",
    "table_window",
    "table_cell",
    "phase_atlas",
    "phase_atlas_classify",
    "past_age",
    "inverse_hier",
    "reduce_l1",
    "compile_tipl",
    "prime_sieve",
    "macro_pyramid",
    "query_programs",
    "genealogy",
    "universal_cts",
];

fn err_str(msg: impl Into<String>) -> String {
    json!({ "ok": false, "error": msg.into() }).to_string()
}

fn ok_report(report: Value) -> String {
    json!({ "ok": true, "report": report }).to_string()
}

/// Dispatch a UTF-8 JSON request `{"action": "...", ...}` and return UTF-8 JSON
/// `{"ok": true, "report": ...}` or `{"ok": false, "error": "..."}`.
#[must_use]
pub fn dispatch_json(req_str: &str) -> String {
    let req: Value = match serde_json::from_str(req_str) {
        Ok(v) => v,
        Err(e) => return err_str(format!("invalid JSON: {e}")),
    };
    let Some(obj) = req.as_object() else {
        return err_str("request must be a JSON object");
    };
    let Some(action) = obj.get("action").and_then(Value::as_str) else {
        return err_str("missing required string field 'action'");
    };
    let res = match action {
        "health" => handle_health(),
        "table_window" => handle_table_window(&req),
        "table_cell" => handle_table_cell(&req),
        "phase_atlas" => handle_phase_atlas(&req),
        "phase_atlas_classify" => handle_phase_atlas_classify(&req),
        "past_age" => handle_past_age(&req),
        "inverse_hier" => handle_inverse_hier(&req),
        "reduce_l1" => handle_reduce_l1(&req),
        "compile_tipl" => handle_compile_tipl(&req),
        "prime_sieve" => handle_prime_sieve(&req),
        "macro_pyramid" => crate::dispatch_ext::handle_macro_pyramid(&req),
        "query_programs" => crate::dispatch_ext::handle_query_programs(&req),
        "genealogy" => crate::dispatch_ext::handle_genealogy(&req),
        "universal_cts" => crate::dispatch_ext::handle_universal_cts(&req),
        other => Err(format!("unknown action {other:?}")),
    };
    match res {
        Ok(report) => ok_report(report),
        Err(msg) => err_str(msg),
    }
}

fn handle_health() -> Result<Value, String> {
    let target = if cfg!(target_arch = "wasm32") {
        "wasm32-unknown-unknown"
    } else {
        "native"
    };
    Ok(json!({
        "version": WASM_VERSION,
        "target": target,
        "actions": SUPPORTED_ACTIONS,
    }))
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

fn parse_table_coord(v: Option<&Value>) -> Result<TableCoord, String> {
    match v.and_then(Value::as_str).unwrap_or("godel").to_ascii_lowercase().as_str() {
        "godel" | "gödel" => Ok(TableCoord::Godel),
        "morton" => Ok(TableCoord::Morton),
        other => Err(format!("unknown coord {other:?}; expected 'godel' or 'morton'")),
    }
}

pub(crate) fn parse_table_limits(v: Option<&Value>) -> Result<TableLimitsKind, String> {
    match v.and_then(Value::as_str).unwrap_or("l0").to_ascii_lowercase().as_str() {
        "l0" => Ok(TableLimitsKind::L0),
        "d0" => Ok(TableLimitsKind::D0),
        "canonical" | "full" | "default" => Ok(TableLimitsKind::Canonical),
        other => Err(format!("unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'")),
    }
}

fn parse_table_mode(req: &Value) -> Result<TableMode, String> {
    match req.get("mode").and_then(Value::as_str).unwrap_or("fate").to_ascii_lowercase().as_str() {
        "one_step" | "onestep" | "step" => Ok(TableMode::OneStep),
        "fate" => Ok(TableMode::Fate),
        "past" => Ok(TableMode::Past),
        "age" => Ok(TableMode::Age),
        "horizon" => {
            let h = req.get("horizon").and_then(Value::as_u64).unwrap_or(10);
            Ok(TableMode::Horizon(h))
        }
        other => Err(format!(
            "unknown mode {other:?}; expected 'one_step', 'horizon', 'fate', 'past', or 'age'"
        )),
    }
}

pub(crate) fn parse_decimal_field(v: Option<&Value>, default_val: &str, name: &str) -> Result<String, String> {
    match v {
        None | Some(Value::Null) => Ok(default_val.to_string()),
        Some(Value::String(s)) => Ok(s.trim().to_string()),
        Some(Value::Number(n)) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| format!("{name} must be a nonnegative integer or decimal string")),
        _ => Err(format!("{name} must be a nonnegative integer or decimal string")),
    }
}

fn parse_u128_val(v: &Value, ctx: &str) -> Result<u128, String> {
    match v {
        Value::Number(n) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| format!("{ctx} must be a nonnegative integer")),
        Value::String(s) => s
            .trim()
            .parse::<u128>()
            .map_err(|e| format!("invalid {ctx}: {e}")),
        _ => Err(format!("{ctx} must be an integer or numeric string")),
    }
}

fn parse_pid_val(v: &Value) -> Result<Nat, String> {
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
    Ok(pid)
}

pub(crate) fn parse_nat_vec(v: &Value, ctx: &str) -> Result<Vec<Nat>, String> {
    let arr = v.as_array().ok_or_else(|| format!("{ctx} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let nat = match item {
            Value::Number(n) => n
                .as_u64()
                .map(Nat::from_u64)
                .ok_or_else(|| format!("{ctx}[{i}] must be a nonnegative integer"))?,
            Value::String(s) => {
                Nat::from_decimal_str(s.trim()).map_err(|e| format!("invalid {ctx}[{i}]: {e}"))?
            }
            _ => return Err(format!("{ctx}[{i}] must be a nonnegative integer or string")),
        };
        out.push(nat);
    }
    Ok(out)
}

fn parse_region_val(prog: &Value, lim: &Limits) -> Result<(Arc<RegionIr>, Option<Nat>), String> {
    if let Some(arr) = prog.as_array() {
        let mut ops = Vec::with_capacity(arr.len());
        let mut max_v = 0usize;
        for (i, row) in arr.iter().enumerate() {
            let triple = row
                .as_array()
                .filter(|a| a.len() == 3)
                .ok_or_else(|| format!("ops[{i}] must be [sources, guards, targets]"))?;
            let parse_u32s = |val: &Value, lbl: &str| -> Result<Vec<u32>, String> {
                let items = val
                    .as_array()
                    .ok_or_else(|| format!("ops[{i}].{lbl} must be an array"))?;
                items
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
            if s.is_empty() || s.len() > 2 {
                return Err(format!(
                    "ops[{i}].sources must have 1 or 2 variables (got {})",
                    s.len()
                ));
            }
            if g.len() > 2 {
                return Err(format!(
                    "ops[{i}].guards must have at most 2 variables (got {})",
                    g.len()
                ));
            }
            if t.len() > 2 {
                return Err(format!(
                    "ops[{i}].targets must have at most 2 variables (got {})",
                    t.len()
                ));
            }
            let mut seen_vars: Vec<u32> = Vec::with_capacity(s.len() + g.len() + t.len());
            for &v in s.iter().chain(&g).chain(&t) {
                if seen_vars.contains(&v) {
                    return Err(format!(
                        "ops[{i}] repeats variable {v} across sources/guards/targets (roles must be disjoint)"
                    ));
                }
                seen_vars.push(v);
                max_v = max_v.max(v as usize + 1);
            }
            ops.push(CompactOp::from_slices(&s, &g, &t));
        }
        return Ok((region_from_flat_ops(ops, max_v), None));
    }
    let pid = parse_pid_val(prog)?;
    let nodes = codec_decode(&pid, lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    Ok((ir, Some(pid)))
}

fn handle_table_window(req: &Value) -> Result<Value, String> {
    let query = TableWindowQuery {
        p0: parse_decimal_field(req.get("p0"), "1", "p0")?,
        rows: req.get("rows").and_then(Value::as_u64).unwrap_or(16) as usize,
        s0: parse_decimal_field(req.get("s0"), "1", "s0")?,
        cols: req.get("cols").and_then(Value::as_u64).unwrap_or(32) as usize,
        coord: parse_table_coord(req.get("coord"))?,
        mode: parse_table_mode(req)?,
        limits: parse_table_limits(req.get("limits"))?,
        prime_only: req.get("prime_only").and_then(Value::as_bool).unwrap_or(false),
        fate_max_steps: req
            .get("fate_max_steps")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok()),
    };
    let res = render_table_window(&query)?;
    serde_json::to_value(&res).map_err(|e| format!("serialize failed: {e}"))
}

fn handle_table_cell(req: &Value) -> Result<Value, String> {
    let pid = parse_decimal_field(req.get("pid"), "1", "pid")?;
    let s = parse_decimal_field(req.get("s"), "1", "s")?;
    let query = TableCellQuery {
        pid,
        s,
        coord: parse_table_coord(req.get("coord"))?,
        mode: parse_table_mode(req)?,
        limits: parse_table_limits(req.get("limits"))?,
        fate_max_steps: req
            .get("fate_max_steps")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok()),
    };
    let detail = inspect_table_cell(&query)?;
    serde_json::to_value(&detail).map_err(|e| format!("serialize failed: {e}"))
}

fn phase_label(phase: PhaseKind) -> &'static str {
    match phase {
        PhaseKind::Halts { .. } => "Halts",
        PhaseKind::Periodic { .. } => "Periodic",
        PhaseKind::Diverges { .. } => "Diverges",
        PhaseKind::NeverHalt => "NeverHalt",
        PhaseKind::Open => "Open",
    }
}

fn phase_param_json(phase: PhaseKind) -> Value {
    match phase {
        PhaseKind::Halts { exact_bound } => json!(exact_bound),
        PhaseKind::Periodic { period } => json!(period),
        PhaseKind::Diverges { growth_degree } => json!(growth_degree),
        PhaseKind::NeverHalt | PhaseKind::Open => Value::Null,
    }
}

fn cert_kind_label(kind: PhaseCertKind) -> &'static str {
    match kind {
        PhaseCertKind::LinearMatrix => "LinearMatrix",
        PhaseCertKind::CyclicCone => "CyclicCone",
        PhaseCertKind::TransientSubCone => "TransientSubCone",
        PhaseCertKind::EuclideanReflect => "EuclideanReflect",
        PhaseCertKind::BackwardBasin => "BackwardBasin",
        PhaseCertKind::Open => "Open",
    }
}

fn rat_json(pair: &(Nat, Nat)) -> Value {
    json!({
        "num": pair.0.to_decimal_string(),
        "den": pair.1.to_decimal_string(),
    })
}

fn phase_atlas_to_json(
    atlas: &PhaseAtlas,
    lean4: Option<Vec<String>>,
    smt2: Option<Vec<String>>,
) -> Value {
    let regions: Vec<Value> = atlas
        .regions
        .iter()
        .map(|r| {
            let ineqs: Vec<Value> = r
                .cone
                .ineqs
                .iter()
                .map(|(expr, strict)| {
                    json!({
                        "coeffs": &expr.c[..r.cone.k],
                        "strict": *strict,
                    })
                })
                .collect();
            json!({
                "phase": phase_label(r.phase),
                "phase_param": phase_param_json(r.phase),
                "cert_kind": cert_kind_label(r.cert_kind),
                "zero_mask": r.cone.zero_mask,
                "pos_mask": r.cone.pos_mask,
                "ineqs": ineqs,
                "density": {
                    "num": r.density_num.to_decimal_string(),
                    "den": r.density_den.to_decimal_string(),
                },
            })
        })
        .collect();
    json!({
        "width": atlas.width,
        "stop_variable": atlas.stop_var,
        "region_count": atlas.regions.len(),
        "regions": regions,
        "halt_density": rat_json(&atlas.halt_density),
        "cycle_density": rat_json(&atlas.cycle_density),
        "div_density": rat_json(&atlas.div_density),
        "never_density": rat_json(&atlas.never_density),
        "open_density": rat_json(&atlas.open_density),
        "has_backward_basin": atlas.backward_basin.is_some(),
        "lean4": lean4,
        "smt2": smt2,
    })
}

fn handle_phase_atlas(req: &Value) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let stop_var = req.get("stop_variable").and_then(Value::as_u64).unwrap_or(0) as usize;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let (ir, _) = parse_region_val(prog_v, &lim)?;
    if ir.width == 0 || stop_var >= ir.width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {}",
            ir.width
        ));
    }
    let Some(ops) = ir.flat_ops() else {
        return Ok(Value::Null);
    };
    let Some(atlas) = core_build_phase_atlas(ops, ir.width, stop_var) else {
        return Ok(Value::Null);
    };
    let lean4_list = lean4.then(|| {
        atlas
            .regions
            .iter()
            .filter(|r| r.phase.is_never_halt())
            .filter_map(|r| emit_lean4_phase_atlas_region(ops, ir.width, stop_var, r))
            .collect::<Vec<_>>()
    });
    let smt2_list = smt2.then(|| {
        atlas
            .regions
            .iter()
            .filter(|r| r.phase.is_never_halt())
            .filter_map(|r| emit_smt2_phase_atlas_region(ops, ir.width, stop_var, r))
            .collect::<Vec<_>>()
    });
    Ok(phase_atlas_to_json(&atlas, lean4_list, smt2_list))
}

fn handle_phase_atlas_classify(req: &Value) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let st_v = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let stop_var = req.get("stop_variable").and_then(Value::as_u64).unwrap_or(0) as usize;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ir, _) = parse_region_val(prog_v, &lim)?;
    let mut state = parse_nat_vec(st_v, "state")?;
    if state.len() > ir.width {
        return Err(format!(
            "state length {} exceeds program width {}",
            state.len(),
            ir.width
        ));
    }
    state.resize(ir.width, Nat::ZERO);
    if ir.width == 0 || stop_var >= ir.width {
        return Err(format!(
            "stop_variable {stop_var} out of range for width {}",
            ir.width
        ));
    }
    if let Some(atlas) = ir
        .flat_ops()
        .and_then(|ops| core_build_phase_atlas(ops, ir.width, stop_var))
    {
        let res = atlas.classify_state(&state);
        Ok(json!({
            "phase": phase_label(res.phase),
            "region_index": res.region_idx,
            "cert_kind": cert_kind_label(res.cert_kind),
            "proven_never": res.phase.is_never_halt(),
        }))
    } else {
        Ok(json!({
            "phase": "Open",
            "region_index": Value::Null,
            "cert_kind": "Open",
            "proven_never": false,
        }))
    }
}

fn handle_past_age(req: &Value) -> Result<Value, String> {
    let prog_v = req
        .get("pid")
        .or_else(|| req.get("program"))
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let st_v = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let max_steps = req.get("max_steps").and_then(Value::as_u64).unwrap_or(64) as usize;
    let (ir, _) = parse_region_val(prog_v, &lim)?;
    let mut state = parse_nat_vec(st_v, "state")?;
    if state.len() > ir.width {
        return Err(format!(
            "state length {} exceeds program width {}",
            state.len(),
            ir.width
        ));
    }
    state.resize(ir.width, Nat::ZERO);
    let res = compute_past_age_region(&ir, &state, max_steps);
    let kind = match res.kind {
        AgeKind::GardenOfEden => "GardenOfEden",
        AgeKind::ExactFinite => "ExactFinite",
        AgeKind::InfiniteCycle => "InfiniteCycle",
        AgeKind::InfiniteRay => "InfiniteRay",
        AgeKind::Unknown => "Unknown",
    };
    Ok(json!({
        "kind": kind,
        "age": res.age.map(|n| n.to_decimal_string()),
        "primordial": res.primordial.map(|v| v.iter().map(Nat::to_decimal_string).collect::<Vec<_>>()),
        "cycle_period": res.cycle_period,
        "accelerated_steps": res.accelerated_steps.to_decimal_string(),
        "spine_steps": res.spine_steps,
    }))
}

fn handle_inverse_hier(req: &Value) -> Result<Value, String> {
    let p0 = match req.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_val(v, "p0")?,
    };
    let count = match req.get("count") {
        None | Some(Value::Null) => 2048u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "count must be a nonnegative u64".to_string())?,
    };
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    let max_timer = req.get("max_timer").and_then(Value::as_u64).unwrap_or(64);
    let allow_guarded = req
        .get("allow_guarded")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let pairs_arr = req
        .get("pairs")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'pairs'".to_string())?;
    let mut pairs = Vec::with_capacity(pairs_arr.len());
    for (idx, p) in pairs_arr.iter().enumerate() {
        let pair = p
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("pairs[{idx}] must be [in, out]"))?;
        let in_arr = pair[0]
            .as_array()
            .ok_or_else(|| format!("pairs[{idx}].in must be an array"))?;
        let mut input = Vec::with_capacity(in_arr.len());
        for (j, x) in in_arr.iter().enumerate() {
            let u = x
                .as_u64()
                .ok_or_else(|| format!("pairs[{idx}].in[{j}] must be a u64"))?;
            input.push(u);
        }
        let out_arr = pair[1]
            .as_array()
            .ok_or_else(|| format!("pairs[{idx}].out must be an array"))?;
        let mut output = Vec::with_capacity(out_arr.len());
        for (j, x) in out_arr.iter().enumerate() {
            if x.is_null() {
                output.push(None);
            } else {
                let u = x
                    .as_u64()
                    .ok_or_else(|| format!("pairs[{idx}].out[{j}] must be u64 or null"))?;
                output.push(Some(u));
            }
        }
        pairs.push(PartialIoPair { input, output });
    }
    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, "l0");
    let res = inverse_search_hier(&atlas, &pairs, max_timer, allow_guarded);
    Ok(json!({
        "found": res.found,
        "pid": res.pid,
        "kind": res.kind,
        "timer": res.timer,
        "counter": res.counter,
        "guard": res.guard,
        "body_pid": res.body_pid,
        "order": res.order,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
    }))
}

fn handle_reduce_l1(req: &Value) -> Result<Value, String> {
    let pid_v = req
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let pid = parse_pid_val(pid_v)?;
    let lim = parse_limits_val(req.get("limits"), Limits::default())?;
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let Some(red) = core_reduce_l1_to_l0(&ir) else {
        return Ok(Value::Null);
    };
    let regime = match red.regime {
        L1ReduceRegime::DeadCallElim => "DeadCallElim",
        L1ReduceRegime::IdempotentPreGuard => "IdempotentPreGuard",
        L1ReduceRegime::StutteringFlatten => "StutteringFlatten",
    };
    let lean4_src = if lean4 {
        emit_lean4_l1_reduce(&ir, &red)
    } else {
        None
    };
    let reduced_pid_width = red.pid_dec.as_deref().and_then(|p| {
        let p_nat = Nat::from_decimal_str(p).ok()?;
        let p_nodes = codec_decode(&p_nat, &Limits::l0(), None).ok()?;
        lower_tree(&p_nodes).ok().map(|flat_ir| flat_ir.width)
    });
    Ok(json!({
        "regime": regime,
        "pid": red.pid_dec,
        "flat_width": red.flat_width,
        "reduced_pid_width": reduced_pid_width,
        "orig_to_flat": red.orig_to_flat,
        "extra_vars": red.extra_vars,
        "is_exact_one_pass": red.is_exact_one_pass(),
        "phase_one_var": red.phase_one_var,
        "phase_active_var": red.phase_active_var,
        "lean4": lean4_src,
    }))
}

fn handle_compile_tipl(req: &Value) -> Result<Value, String> {
    let source = req
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'source'".to_string())?;
    let lim = parse_limits_val(req.get("limits"), Limits::default())?;
    let reduce_l1 = req.get("reduce_l1").and_then(Value::as_bool).unwrap_or(false);
    let rep = compile_tipl_source(source, &lim, reduce_l1)?;
    serde_json::to_value(&rep).map_err(|e| format!("serialize failed: {e}"))
}

fn handle_prime_sieve(req: &Value) -> Result<Value, String> {
    let pid_v = req
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let pid = parse_pid_val(pid_v)?;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let Some(ops) = ir.flat_ops() else {
        return Err("prime_sieve requires a flat L0 program without CALL".to_string());
    };
    let (cls, strict_hash) = classify_prime_sieve_l0(ops, ir.width);
    let fact = prime_factorize_l0(ops, ir.width);
    let class_name = match cls {
        PrimeSieveClass::IrreduciblePrime => "IrreduciblePrime",
        PrimeSieveClass::StrictReducible => "StrictReducible",
        PrimeSieveClass::Composite => "Composite",
        PrimeSieveClass::PassiveSink => "PassiveSink",
        PrimeSieveClass::ConstGuard => "ConstGuard",
    };
    Ok(json!({
        "pid": pid.to_decimal_string(),
        "width": ir.width,
        "ops_count": ops.len(),
        "class": class_name,
        "is_irreducible_prime": fact.is_irreducible_prime,
        "strict_hash": hash16_hex(&strict_hash),
        "factor_count": fact.factors.len(),
        "passive_sinks": fact.passive_sinks,
        "const_guards_count": fact.const_guards.len(),
    }))
}
