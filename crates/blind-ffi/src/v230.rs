//! Blind v2.3.0 C ABI FFI surface with 100% PyO3 parity:
//! - Wave 69: `blind_inverse_search_hier_json`, `blind_reduce_l1_to_l0_json`
//! - Wave 70: `blind_past_age_json`, `blind_hier_backward_basin_prove_json`
//! - Wave 71: `blind_build_phase_atlas_json`, `blind_phase_atlas_classify_json`
//! - Wave 72: `blind_save_prime_atlas_disk_json`, `blind_load_prime_atlas_disk_json`,
//!   `blind_save_phase_atlas_disk_json`, `blind_load_phase_atlas_disk_json`,
//!   `blind_save_quotient_disk_json`, `blind_lookup_quotient_disk_json`

use core::ffi::c_char;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::hierarchy::{
    emit_lean4_l1_reduce, reduce_l1_to_l0 as core_reduce_l1_to_l0, L1ReduceRegime,
};
use blind_core::l0::{
    build_phase_atlas as core_build_phase_atlas, emit_lean4_phase_atlas_region,
    emit_smt2_phase_atlas_region, try_prove_never_hier_backward_basin, HierBackwardBasinKind,
    PhaseAtlas, PhaseCertKind, PhaseKind,
};
use blind_core::proof_cert::hier_past_lean4::emit_lean4_hier_backward_basin;
use blind_ir::past::{compute_past_age_region, AgeKind};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use blind_store::{inverse_search_hier as store_inverse_search_hier, PartialIoPair, PrimeAtlas};
use serde_json::{json, Value};

use crate::{err_json, read_cstr, to_c_string};

#[path = "v230_disk.rs"]
mod v230_disk;
pub use v230_disk::*;

pub(super) fn parse_req_obj(cstr: *const c_char) -> Result<Value, String> {
    let raw = unsafe { read_cstr(cstr) }?;
    let val: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if !val.is_object() {
        return Err("query must be a JSON object".to_string());
    }
    Ok(val)
}

fn parse_limits_str(s: &str) -> Result<(Limits, &'static str), String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok((Limits::l0(), "l0")),
        "d0" => Ok((Limits::d0(), "d0")),
        "canonical" | "full" | "default" | "unlimited" => Ok((Limits::default(), "canonical")),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'd0', or 'canonical'"
        )),
    }
}

pub(super) fn parse_limits_val(v: Option<&Value>, default_limits: Limits) -> Result<Limits, String> {
    match v {
        None => Ok(default_limits),
        Some(Value::Null) => Ok(Limits::default()),
        Some(Value::String(s)) => Ok(parse_limits_str(s)?.0),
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

pub(super) fn limits_to_tag(lim: &Limits) -> u8 {
    if *lim == Limits::default() {
        0
    } else if *lim == Limits::l0() {
        1
    } else if *lim == Limits::d0() {
        2
    } else {
        3
    }
}

fn parse_u128_val(v: &Value, ctx: &str) -> Result<u128, String> {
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

pub(super) fn parse_pid_val(v: &Value) -> Result<Nat, String> {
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

pub(super) fn parse_region_val(prog: &Value, lim: &Limits) -> Result<(Arc<RegionIr>, Option<Nat>), String> {
    if let Some(arr) = prog.as_array() {
        let mut ops = Vec::with_capacity(arr.len());
        let mut max_v = 0usize;
        for (i, row) in arr.iter().enumerate() {
            let triple = row.as_array().filter(|a| a.len() == 3).ok_or_else(|| {
                format!("ops[{i}] must be a 3-element array [sources, guards, targets]")
            })?;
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
            for &v in s.iter().chain(&g).chain(&t) {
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

fn parse_nat_vec(v: &Value, ctx: &str) -> Result<Vec<Nat>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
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
            _ => {
                return Err(format!(
                    "{ctx}[{i}] must be a nonnegative integer or string"
                ))
            }
        };
        out.push(nat);
    }
    Ok(out)
}

pub(super) fn hex16(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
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

pub(super) fn phase_atlas_to_json(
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

pub(super) fn prime_atlas_to_json(atlas: &PrimeAtlas, p0_u: u128, count: u64) -> Value {
    let st = atlas.stats();
    let entries: Vec<Value> = atlas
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
    json!({
        "p0": p0_u.to_string(),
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
        "entries": entries,
    })
}

pub(super) fn parse_atlas_args(req: &Value) -> Result<(u128, u64, Limits, &'static str), String> {
    let p0 = match req.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_val(v, "p0")?,
    };
    let count = match req.get("count") {
        None | Some(Value::Null) => 10_000u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?,
    };
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    let lim_raw = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
    let (lim, lim_str) = parse_limits_str(lim_raw)?;
    Ok((p0, count, lim, lim_str))
}

/// Hierarchical `CALL`-Lift Inverse Program Synthesis over `PrimeAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_hier_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let p0 = match req.get("p0") {
            None | Some(Value::Null) => 1u128,
            Some(v) => match parse_u128_val(v, "p0") {
                Ok(x) => x,
                Err(e) => return err_json(e),
            },
        };
        let count = match req.get("count") {
            None | Some(Value::Null) => 10_000u64,
            Some(v) => match v.as_u64() {
                Some(x) => x,
                None => return err_json("count must be a nonnegative u64"),
            },
        };
        if let Err(e) = PrimeAtlas::validate_range(p0, count) {
            return err_json(e);
        }
        let max_timer = req
            .get("max_timer")
            .and_then(Value::as_u64)
            .unwrap_or(64);
        let allow_guarded = req
            .get("allow_guarded")
            .and_then(Value::as_bool)
            .unwrap_or(true);
        let Some(pairs_arr) = req.get("pairs").and_then(Value::as_array) else {
            return err_json("missing required array field 'pairs'");
        };
        let mut pairs = Vec::with_capacity(pairs_arr.len());
        for (idx, p) in pairs_arr.iter().enumerate() {
            let Some(pair) = p.as_array().filter(|a| a.len() == 2) else {
                return err_json(format!("pairs[{idx}] must be a 2-element array [in, out]"));
            };
            let Some(in_arr) = pair[0].as_array() else {
                return err_json(format!("pairs[{idx}].in must be an array"));
            };
            let mut input = Vec::with_capacity(in_arr.len());
            for (j, x) in in_arr.iter().enumerate() {
                let Some(u) = x.as_u64() else {
                    return err_json(format!("pairs[{idx}].in[{j}] must be a nonnegative u64"));
                };
                input.push(u);
            }
            let Some(out_arr) = pair[1].as_array() else {
                return err_json(format!("pairs[{idx}].out must be an array"));
            };
            let mut output = Vec::with_capacity(out_arr.len());
            for (j, x) in out_arr.iter().enumerate() {
                if x.is_null() {
                    output.push(None);
                } else {
                    let Some(u) = x.as_u64() else {
                        return err_json(format!(
                            "pairs[{idx}].out[{j}] must be a nonnegative u64 or null"
                        ));
                    };
                    output.push(Some(u));
                }
            }
            pairs.push(PartialIoPair { input, output });
        }
        let atlas = PrimeAtlas::build_range_for_inverse(p0, count, "l0");
        let res = store_inverse_search_hier(&atlas, &pairs, max_timer, allow_guarded);
        let report = json!({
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
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_inverse_search_hier_json"))
}

/// Exact symbolic `L1 -> L0` reduction with optional zero-axiom Lean 4.36.0 proof.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_reduce_l1_to_l0_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(pid_v) = req.get("pid") else {
            return err_json("missing required field 'pid'");
        };
        let pid = match parse_pid_val(pid_v) {
            Ok(p) => p,
            Err(e) => return err_json(e),
        };
        let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let lim = match parse_limits_val(req.get("limits"), Limits::default()) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let nodes = match codec_decode(&pid, &lim, None) {
            Ok(n) => n,
            Err(e) => return err_json(format!("decode failed: {e}")),
        };
        let ir = match lower_tree(&nodes) {
            Ok(r) => r,
            Err(e) => return err_json(format!("lower failed: {e}")),
        };
        let report = match core_reduce_l1_to_l0(&ir) {
            None => Value::Null,
            Some(red) => {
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
                json!({
                    "regime": regime,
                    "pid": red.pid_dec,
                    "flat_width": red.flat_width,
                    "orig_to_flat": red.orig_to_flat,
                    "extra_vars": red.extra_vars,
                    "lean4": lean4_src,
                })
            }
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_reduce_l1_to_l0_json"))
}

/// Exact backward age computation (`P^{-T}(state)`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_age_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog_v) = req.get("pid").or_else(|| req.get("program")) else {
            return err_json("missing required field 'pid'");
        };
        let Some(st_v) = req.get("state") else {
            return err_json("missing required field 'state'");
        };
        let lim = match parse_limits_val(req.get("limits"), Limits::l0()) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let max_steps = req.get("max_steps").and_then(Value::as_u64).unwrap_or(64) as usize;
        let (ir, _) = match parse_region_val(prog_v, &lim) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut state = match parse_nat_vec(st_v, "state") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if state.len() > ir.width {
            return err_json(format!(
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
        let report = json!({
            "kind": kind,
            "age": res.age.map(|n| n.to_decimal_string()),
            "primordial": res.primordial.map(|v| v.iter().map(Nat::to_decimal_string).collect::<Vec<_>>()),
            "cycle_period": res.cycle_period,
            "accelerated_steps": res.accelerated_steps.to_decimal_string(),
            "spine_steps": res.spine_steps,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_past_age_json"))
}

/// Hierarchical Axiom 18 non-termination prover for depth-1 `CALL` programs.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_hier_backward_basin_prove_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(pid_v) = req.get("pid") else {
            return err_json("missing required field 'pid'");
        };
        let Some(init_v) = req.get("initial") else {
            return err_json("missing required field 'initial'");
        };
        let pid = match parse_pid_val(pid_v) {
            Ok(p) => p,
            Err(e) => return err_json(e),
        };
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let nodes = match codec_decode(&pid, &Limits::default(), None) {
            Ok(n) => n,
            Err(e) => return err_json(format!("decode failed: {e}")),
        };
        let ir = match lower_tree(&nodes) {
            Ok(r) => r,
            Err(e) => return err_json(format!("lower failed: {e}")),
        };
        let mut init = match parse_nat_vec(init_v, "initial") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if init.len() > ir.width {
            return err_json(format!(
                "initial length {} exceeds program width {}",
                init.len(),
                ir.width
            ));
        }
        init.resize(ir.width, Nat::ZERO);
        if ir.width == 0 || stop_var >= ir.width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {}",
                ir.width
            ));
        }
        let report = match try_prove_never_hier_backward_basin(&ir, &init, stop_var) {
            None => Value::Null,
            Some(cert) => {
                let (path, cone_count) = match &cert.kind {
                    HierBackwardBasinKind::StutteringFlatBasin { flat_cert, .. } => {
                        ("StutteringFlatBasin", flat_cert.cones.len())
                    }
                    HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
                        ("DirectCallPreservingBasin", basin_cert.cones.len())
                    }
                };
                let lean4_src = if lean4 {
                    emit_lean4_hier_backward_basin(&ir, &init, &cert, "hier_basin_never_halts")
                } else {
                    None
                };
                json!({
                    "proven": true,
                    "path": path,
                    "stop_variable": cert.stop_var,
                    "width": cert.width,
                    "cone_count": cone_count,
                    "lean4": lean4_src,
                })
            }
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_hier_backward_basin_prove_json"))
}

/// Build global zero-float `PhaseAtlas` over `N^width` with optional Lean 4 / SMT2 exports.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_phase_atlas_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog_v) = req.get("pid").or_else(|| req.get("program")) else {
            return err_json("missing required field 'pid'");
        };
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let lim = match parse_limits_val(req.get("limits"), Limits::l0()) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
        let (ir, _) = match parse_region_val(prog_v, &lim) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if ir.width == 0 || stop_var >= ir.width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {}",
                ir.width
            ));
        }
        let report = match ir
            .flat_ops()
            .and_then(|ops| core_build_phase_atlas(ops, ir.width, stop_var).map(|a| (ops, a)))
        {
            None => Value::Null,
            Some((ops, atlas)) => {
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
                phase_atlas_to_json(&atlas, lean4_list, smt2_list)
            }
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_build_phase_atlas_json"))
}

/// Classify a concrete state in `N^width` against the program's exact `PhaseAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_phase_atlas_classify_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog_v) = req.get("pid").or_else(|| req.get("program")) else {
            return err_json("missing required field 'pid'");
        };
        let Some(st_v) = req.get("state") else {
            return err_json("missing required field 'state'");
        };
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let lim = match parse_limits_val(req.get("limits"), Limits::l0()) {
            Ok(l) => l,
            Err(e) => return err_json(e),
        };
        let (ir, _) = match parse_region_val(prog_v, &lim) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut state = match parse_nat_vec(st_v, "state") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if state.len() > ir.width {
            return err_json(format!(
                "state length {} exceeds program width {}",
                state.len(),
                ir.width
            ));
        }
        state.resize(ir.width, Nat::ZERO);
        if ir.width == 0 || stop_var >= ir.width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {}",
                ir.width
            ));
        }
        let report = if let Some(atlas) = ir
            .flat_ops()
            .and_then(|ops| core_build_phase_atlas(ops, ir.width, stop_var))
        {
            let res = atlas.classify_state(&state);
            json!({
                "phase": phase_label(res.phase),
                "region_index": res.region_idx,
                "cert_kind": cert_kind_label(res.cert_kind),
                "proven_never": res.phase.is_never_halt(),
            })
        } else {
            json!({
                "phase": "Open",
                "region_index": Value::Null,
                "cert_kind": "Open",
                "proven_never": false,
            })
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_phase_atlas_classify_json"))
}
