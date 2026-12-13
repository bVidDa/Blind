//! Wave 64B (Blind v2.1.0) C ABI FFI surface with 100% PyO3 parity:
//! - `cone_ffi`: Full `blind-cone` stateless + stateful (`BlindPathCone`) + `prune_cone_dead_ops`
//! - Forest of the Past & Axioms 17–18: `past_predecessors`, `past_forest_profile`,
//!   `backward_basin_prove`, `cone_router_prove`
//! - Prime Sieve Level 3: `prime_decompose_level3`

mod cone_ffi;
pub use cone_ffi::*;

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::l0::{
    past_forest_profile as core_past_forest_profile,
    prime_decompose_level3 as core_prime_decompose_level3, try_prove_never_backward_basin,
    try_prove_never_cone_router,
};
use blind_core::proof_cert::{
    export_lean4_theorem, verify_proof_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::past::{inv_prog_concrete, InDegreeKind};
use blind_ir::{lower_tree, CompactOp};
use core::ffi::c_char;
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string};

pub(super) fn parse_req_obj(cstr: *const c_char) -> Result<Value, String> {
    let raw = unsafe { read_cstr(cstr) }?;
    let val: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if !val.is_object() {
        return Err("query must be a JSON object".to_string());
    }
    Ok(val)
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

pub(super) fn parse_program_val(
    prog: &Value,
    width_opt: Option<usize>,
    limits_str: &str,
) -> Result<(Vec<CompactOp>, usize, Option<String>), String> {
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
        let eff_w = match width_opt {
            Some(w) if w < max_v => {
                return Err(format!(
                    "width {w} is smaller than maximum variable index + 1 ({max_v})"
                ));
            }
            Some(w) => w,
            None => max_v,
        };
        return Ok((ops, eff_w, None));
    }

    let pid_str = match prog {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "program PID must be a positive integer".to_string())?,
        _ => {
            return Err(
                "program must be a positive PID (int/str) or a list of (sources, guards, targets)"
                    .to_string(),
            );
        }
    };
    let pid = Nat::from_decimal_str(&pid_str).map_err(|e| format!("invalid PID: {e}"))?;
    if pid.is_zero() {
        return Err("program PID must be >= 1".to_string());
    }
    let lim = parse_limits_str(limits_str)?;
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    let flat = ir
        .flat_ops()
        .ok_or_else(|| "program is not flat L0".to_string())?;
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
    Ok((flat.to_vec(), eff_w, Some(pid.to_decimal_string())))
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

pub(super) fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|o| {
            json!([
                o.src_slice().to_vec(),
                o.guard_slice().to_vec(),
                o.target_slice().to_vec(),
            ])
        })
        .collect()
}

fn hex16(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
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

/// Compute exact 1-step concrete backward pre-image `P^{-1}(state)` over JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_predecessors_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let Some(sv) = req.get("state") else {
            return err_json("missing required field 'state'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let max_preds = req.get("max_preds").and_then(Value::as_u64).unwrap_or(64) as usize;
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
        let (ops, eff_width, pid_str) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut state = match parse_nat_vec(sv, "state") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if state.len() > eff_width {
            return err_json(format!(
                "state length {} exceeds program width {eff_width}",
                state.len()
            ));
        }
        state.resize(eff_width, Nat::ZERO);
        let info = inv_prog_concrete(&ops, eff_width, &state, max_preds);
        let kind_str = match info.kind {
            InDegreeKind::GardenOfEden => "GardenOfEden",
            InDegreeKind::Finite => "Finite",
            InDegreeKind::InfiniteRay => "InfiniteRay",
            InDegreeKind::Unknown => "Unknown",
        };
        let preds: Vec<Vec<String>> = info
            .predecessors
            .iter()
            .map(|p| p.iter().map(Nat::to_decimal_string).collect())
            .collect();
        let report = json!({
            "pid": pid_str,
            "width": eff_width,
            "ops_count": ops.len(),
            "state": state.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
            "in_degree_kind": kind_str,
            "exact_count": info.exact_count,
            "truncated": info.truncated,
            "has_sink_op": info.has_sink_op,
            "predecessors": preds,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_past_predecessors_json"))
}

/// Compute full Forest-of-the-Past profile (`is_conservative`, `box_goe_permille`,
/// `exact_goe_density`, `basin_saturated`, `basin_layers`, `basin_cones`) over JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_forest_profile_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
        let (ops, eff_width, pid_str) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        if eff_width > 0 && stop_var >= eff_width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {eff_width}"
            ));
        }
        let prof = core_past_forest_profile(&ops, eff_width, stop_var);
        let report = json!({
            "pid": pid_str,
            "width": eff_width,
            "ops_count": ops.len(),
            "stop_variable": stop_var,
            "is_conservative": prof.is_conservative,
            "box_goe_permille": prof.box_goe_permille,
            "exact_goe_density": prof.exact_goe_density,
            "basin_saturated": prof.basin_saturated,
            "basin_layers": prof.basin_layers,
            "basin_cones": prof.basin_cones,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_past_forest_profile_json"))
}

/// Attempt an Axiom 18 (`BackwardBasinSaturation`) non-termination proof with optional Lean 4 / SMT2.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_backward_basin_prove_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let Some(iv) = req.get("initial") else {
            return err_json("missing required field 'initial'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");

        let (ops, raw_width, pid_str) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut init = match parse_nat_vec(iv, "initial") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let eff_width = if width_opt.is_none() && pid_str.is_none() {
            raw_width.max(init.len())
        } else {
            raw_width
        };
        if init.len() > eff_width {
            return err_json(format!(
                "initial length {} exceeds program width {eff_width}",
                init.len()
            ));
        }
        init.resize(eff_width, Nat::ZERO);
        if eff_width == 0 || stop_var >= eff_width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {eff_width}"
            ));
        }

        let report =
            if let Some(bb) = try_prove_never_backward_basin(&ops, eff_width, &init, stop_var) {
                let cert = ProofCertificate {
                    pid: pid_str.clone(),
                    width: eff_width,
                    stop_var,
                    initial: init.iter().map(Nat::to_decimal_string).collect(),
                    ops_count: ops.len(),
                    axiom: ProofAxiom::BackwardBasinSaturation(bb.clone()),
                };
                if let Err(e) = verify_proof_certificate(&ops, eff_width, &init, &cert) {
                    return err_json(format!("internal backward basin verification failed: {e}"));
                }
                let lean4 = emit_lean4.then(|| export_lean4_theorem(&ops, eff_width, &init, &cert));
                let smt2 = emit_smt2.then(|| export_smt2_theorem(&ops, eff_width, &init, &cert));
                json!({
                    "proven": true,
                    "axiom": "BackwardBasinSaturation",
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_var,
                    "layers": bb.layers,
                    "cone_count": bb.cones.len(),
                    "certificate": cert,
                    "lean4": lean4,
                    "smt2": smt2,
                })
            } else {
                json!({
                    "proven": false,
                    "axiom": Value::Null,
                    "pid": pid_str,
                    "width": eff_width,
                    "stop_variable": stop_var,
                    "layers": 0usize,
                    "cone_count": 0usize,
                    "certificate": Value::Null,
                    "lean4": Value::Null,
                    "smt2": Value::Null,
                })
            };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_backward_basin_prove_json"))
}

/// Attempt an Axiom 17 (`ConeRouterLock`) non-termination proof with optional Lean 4 / SMT2.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_router_prove_json(query_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let Some(iv) = req.get("initial") else {
            return err_json("missing required field 'initial'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let stop_var = req
            .get("stop_variable")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
        let emit_smt2 = req.get("smt2").and_then(Value::as_bool).unwrap_or(false);
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");

        let (ops, raw_width, pid_str) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut init = match parse_nat_vec(iv, "initial") {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let eff_width = if width_opt.is_none() && pid_str.is_none() {
            raw_width.max(init.len())
        } else {
            raw_width
        };
        if init.len() > eff_width {
            return err_json(format!(
                "initial length {} exceeds program width {eff_width}",
                init.len()
            ));
        }
        init.resize(eff_width, Nat::ZERO);
        if eff_width == 0 || stop_var >= eff_width {
            return err_json(format!(
                "stop_variable {stop_var} out of range for width {eff_width}"
            ));
        }

        let report = if let Some(cr) = try_prove_never_cone_router(&ops, eff_width, &init, stop_var)
        {
            let cert = ProofCertificate {
                pid: pid_str.clone(),
                width: eff_width,
                stop_var,
                initial: init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: ops.len(),
                axiom: ProofAxiom::ConeRouterLock(cr.clone()),
            };
            if let Err(e) = verify_proof_certificate(&ops, eff_width, &init, &cert) {
                return err_json(format!("internal cone router verification failed: {e}"));
            }
            let lean4 = emit_lean4.then(|| export_lean4_theorem(&ops, eff_width, &init, &cert));
            let smt2 = emit_smt2.then(|| export_smt2_theorem(&ops, eff_width, &init, &cert));
            json!({
                "proven": true,
                "axiom": "ConeRouterLock",
                "pid": pid_str,
                "width": eff_width,
                "stop_variable": stop_var,
                "cone_count": cr.cones.len(),
                "transient_steps": cr.transient_steps,
                "certificate": cert,
                "lean4": lean4,
                "smt2": smt2,
            })
        } else {
            json!({
                "proven": false,
                "axiom": Value::Null,
                "pid": pid_str,
                "width": eff_width,
                "stop_variable": stop_var,
                "cone_count": 0usize,
                "transient_steps": 0u64,
                "certificate": Value::Null,
                "lean4": Value::Null,
                "smt2": Value::Null,
            })
        };
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_cone_router_prove_json"))
}

/// Level 3 Prime Sieve decomposition (Pass-1 exact homogeneous-cone arithmetic pruning + Level 1+2).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_prime_decompose_level3_json(
    query_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let req = match parse_req_obj(query_json) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let Some(prog) = req.get("program") else {
            return err_json("missing required field 'program'");
        };
        let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
        let limits = req.get("limits").and_then(Value::as_str).unwrap_or("l0");
        let (ops, eff_width, pid_str) = match parse_program_val(prog, width_opt, limits) {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let res = core_prime_decompose_level3(&ops, eff_width);
        let fact = &res.factorization;
        let strict_pid = encode_l0_ops_pid(&fact.strict.ops);
        let factors_json: Vec<Value> = fact
            .factors
            .iter()
            .enumerate()
            .map(|(idx, f)| {
                json!({
                    "index": idx,
                    "vars": f.orig_vars,
                    "op_count": f.normal_form.ops.len(),
                    "strict_hash": hex16(&f.normal_form.strict_hash),
                    "canonical_pid": encode_l0_ops_pid(&f.normal_form.ops),
                    "ops": ops_to_json(&f.normal_form.ops),
                })
            })
            .collect();
        let report = json!({
            "pid": pid_str,
            "width": eff_width,
            "raw_op_count": ops.len(),
            "level": "Level3Arithmetic",
            "cone_pruned_ops": res.cone_pruned_ops,
            "cone_prune_complete": res.cone_prune_complete,
            "forced_delta_count": res.forced_delta_count,
            "is_irreducible_prime": res.is_irreducible_prime,
            "strict": {
                "strict_hash": hex16(&fact.strict.strict_hash),
                "canonical_pid": strict_pid,
                "op_count": fact.strict.ops.len(),
                "active_width": fact.strict.active_width,
                "canonical_to_orig": fact.strict.canonical_to_orig,
                "ops": ops_to_json(&fact.strict.ops),
                "removed_dead_ops": fact.strict.removed_dead_ops,
                "removed_dead_targets": fact.strict.removed_dead_targets,
                "commuted_swaps": fact.strict.commuted_swaps,
                "fixpoint_iters": fact.strict.fixpoint_iters,
                "is_strictly_reduced": fact.strict.is_strictly_reduced(),
            },
            "factorization": {
                "is_irreducible_prime": fact.is_irreducible_prime,
                "factors": factors_json,
                "passive_sinks": fact.passive_sinks,
            },
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_prime_decompose_level3_json"))
}
