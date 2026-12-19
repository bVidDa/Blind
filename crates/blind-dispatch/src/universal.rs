//! Universal Guardless L0 Machine and Universal Cyclic Tag System JSON dispatch.

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::hierarchy::l1h1_d0_decidable_lean4::export_lean4_l1h1_d0_decidable;
use blind_core::l0::universal_l0::{
    build_universal_l0, compile_minsky_to_l0, export_lean4_jzdec_soundness, minsky_add_machine,
    minsky_double_machine,
};
use blind_core::l0::{
    build_universal_bct_l0, build_universal_cts_l0, build_universal_rc2cm, champion_catalog,
    eval_universal_bct_l0, eval_universal_cts_l0, eval_universal_rc2cm,
    export_lean4_one_op_l0_bound, export_lean4_universal_bct_soundness,
    export_lean4_universal_cts_soundness, export_lean4_universal_rc2cm_canon_soundness,
    export_lean4_universal_rc2cm_d0_soundness, export_two_op_decidable_lean4, MinskyInstr,
    Rc2cmVariant, CTS_REG_D, CTS_REG_M,
};
use serde_json::{json, Value};

use crate::parse::{parse_u64_bounded, parse_usize_field};

const MAX_CTS_PASSES: u64 = 500_000;

fn parse_productions(val: &Value) -> Result<Vec<&str>, String> {
    let arr = val
        .as_array()
        .ok_or_else(|| "productions must be an array of binary strings".to_string())?;
    let mut prods = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let s = item
            .as_str()
            .ok_or_else(|| format!("productions[{i}] must be a string"))?;
        prods.push(s);
    }
    Ok(prods)
}

/// Build the 340-bit guarded native Bitwise Cyclic Tag (BCT) Universal L0 record.
pub fn universal_bct_build_report(req: &Value) -> Result<Value, String> {
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let one_op_bound_lean4 = req
        .get("one_op_bound_lean4")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let univ = build_universal_bct_l0()?;
    let lean4_src = if lean4 {
        Some(export_lean4_universal_bct_soundness()?)
    } else {
        None
    };
    let one_op_src = if one_op_bound_lean4 {
        Some(export_lean4_one_op_l0_bound())
    } else {
        None
    };
    Ok(json!({
        "pid": univ.pid_dec,
        "pid_bits": univ.pid_bits,
        "pid_digits": univ.pid_dec.len(),
        "width": univ.width,
        "ops_count": univ.ops_count,
        "guard_count": univ.guard_count,
        "var_of": univ.var_of,
        "lean4": lean4_src,
        "one_op_bound_lean4": one_op_src,
    }))
}

/// Evaluate a Bitwise Cyclic Tag program `(prog_bits, init_data)` on the Universal BCT L0 PID.
pub fn universal_bct_eval_report(req: &Value) -> Result<Value, String> {
    let prog_bits = req
        .get("prog_bits")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'prog_bits'".to_string())?;
    let init_data = req
        .get("init_data")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'init_data'".to_string())?;
    let max_steps = parse_usize_field(req.get("max_steps"), 50_000, "max_steps")?;
    let res = eval_universal_bct_l0(prog_bits, init_data, max_steps)?;
    Ok(json!({
        "halted": res.halted,
        "at_bct_boundary": res.at_bct_boundary,
        "bct_steps_completed": res.bct_steps_completed,
        "final_d": res.final_d.to_decimal_string(),
        "final_m": res.final_m.to_decimal_string(),
        "final_c": res.final_c.to_decimal_string(),
        "final_data": res.final_data,
        "control_token_sum": res.control_token_sum.to_decimal_string(),
        "ref_halted": res.reference.halted,
        "ref_steps": res.reference.steps,
        "ref_pc": res.reference.pc,
        "ref_data": res.reference.final_data,
        "passes_used": res.tipl_passes,
        "pool_agreed": res.pool_agreed,
        "exact_match": res.exact_match,
    }))
}

/// Combined build + optional live eval for WASM (`universal_bct` action).
pub fn universal_bct_wasm_report(req: &Value) -> Result<Value, String> {
    let mut out = universal_bct_build_report(req)?;
    let has_prog = req.get("prog_bits").is_some_and(|v| !v.is_null());
    let has_init = req.get("init_data").is_some_and(|v| !v.is_null());
    let eval_val = if has_prog || has_init {
        Some(universal_bct_eval_report(req)?)
    } else {
        None
    };
    if let Value::Object(ref mut map) = out {
        map.insert("eval".to_string(), eval_val.unwrap_or(Value::Null));
    }
    Ok(out)
}

/// Build the 785-bit guardless Universal CTS L0 record (FFI schema, without `eval`).
pub fn universal_cts_build_report(req: &Value) -> Result<Value, String> {
    let lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let univ = build_universal_cts_l0()?;
    let lean4_src = if lean4 {
        Some(export_lean4_universal_cts_soundness()?)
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
    }))
}

/// Evaluate a Cyclic Tag System `(productions, init_bits)` on the Universal CTS L0 PID (FFI schema).
pub fn universal_cts_eval_report(req: &Value) -> Result<Value, String> {
    let prods_val = req
        .get("productions")
        .ok_or_else(|| "missing required array field 'productions'".to_string())?;
    let prods = parse_productions(prods_val)?;
    let init_bits = req
        .get("init_bits")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing required string field 'init_bits'".to_string())?;
    let max_steps = parse_usize_field(req.get("max_steps"), 50_000, "max_steps")?;
    let res = eval_universal_cts_l0(&prods, init_bits, max_steps)?;
    Ok(json!({
        "halted": res.halted,
        "at_cts_boundary": res.at_cts_boundary,
        "cts_steps_completed": res.cts_steps_completed,
        "final_d": res.final_regs[CTS_REG_D].to_decimal_string(),
        "final_m": res.final_regs[CTS_REG_M].to_decimal_string(),
        "final_data": res.final_data,
        "ref_halted": res.reference.halted,
        "ref_steps": res.reference.steps,
        "passes_used": res.tipl_passes,
        "pool_agreed": res.pool_agreed,
        "exact_match": res.exact_match,
    }))
}

/// Combined build + optional live eval for WASM (`universal_cts` action).
pub fn universal_cts_wasm_report(req: &Value) -> Result<Value, String> {
    let mut out = universal_cts_build_report(req)?;
    let has_prods = req.get("productions").is_some_and(|v| !v.is_null());
    let has_init = req.get("init_bits").is_some_and(|v| !v.is_null());
    let eval_val = if has_prods || has_init {
        Some(universal_cts_eval_report(req)?)
    } else {
        None
    };
    if let Value::Object(ref mut map) = out {
        map.insert("eval".to_string(), eval_val.unwrap_or(Value::Null));
    }
    Ok(out)
}

/// Combined build + optional live `eval_cts` + optional Lean 4 proof (MCP schema).
pub fn universal_cts_mcp_report(req: &Value) -> Result<Value, String> {
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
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

    if let Some(prod_val) = req.get("productions").filter(|v| !v.is_null()) {
        let prods = parse_productions(prod_val)?;
        let init_bits = req
            .get("init_bits")
            .or_else(|| req.get("init_data"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let max_passes =
            parse_u64_bounded(req, &["max_passes"], 5_000, 1, MAX_CTS_PASSES)? as usize;
        let max_cts_steps = parse_u64_bounded(
            req,
            &["max_cts_steps"],
            max_passes as u64,
            1,
            MAX_CTS_PASSES,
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

/// Build the constructive Universal Guardless L0 Machine (`PID_universal(L0)`) or Minsky preset.
pub fn universal_l0_report(req: &Value) -> Result<Value, String> {
    let preset = req
        .get("preset")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("universal");
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let (num_regs, program, compiled) = match preset {
        "universal" => {
            let u = build_universal_l0()?;
            (u.num_regs, u.program, u.compiled)
        }
        "minsky_add" => {
            let (r, p) = minsky_add_machine();
            let c = compile_minsky_to_l0(r, &p)?;
            (r, p, c)
        }
        "minsky_double" => {
            let (r, p) = minsky_double_machine();
            let c = compile_minsky_to_l0(r, &p)?;
            (r, p, c)
        }
        other => {
            return Err(format!(
                "unknown preset {other:?}; expected 'universal', 'minsky_add', or 'minsky_double'"
            ));
        }
    };
    let mut out = json!({
        "pid": compiled.pid_dec,
        "pid_bits": compiled.pid_bits,
        "ops_count": compiled.ops_count,
        "width": compiled.width,
        "guard_count": compiled.guard_count,
        "minsky_states": program.len(),
        "minsky_regs": num_regs,
        "reg_vars": compiled.reg_vars,
        "state_vars": compiled.state_vars,
        "halt_var": compiled.halt_var,
    });
    if emit_lean4 {
        let src = export_lean4_jzdec_soundness(num_regs, &program)?;
        if let Value::Object(ref mut map) = out {
            map.insert("lean4".to_string(), Value::String(src));
        }
    }
    Ok(out)
}

fn limits_to_json(lim: &Limits) -> Value {
    json!({
        "max_depth": lim.max_depth,
        "max_deltas": lim.max_deltas,
        "max_variables": lim.max_variables,
        "max_children": lim.max_children,
    })
}

fn parse_rc2cm_variant(val: Option<&Value>) -> Result<(Rc2cmVariant, &'static str), String> {
    let raw = match val {
        None | Some(Value::Null) => "canon",
        Some(Value::String(s)) => s.trim(),
        Some(_) => {
            return Err("variant must be a string ('canon', 'tight', or 'd0')".to_string());
        }
    };
    match raw.to_ascii_lowercase().as_str() {
        "" | "canon" => Ok((Rc2cmVariant::Canon, "canon")),
        "tight" => Ok((Rc2cmVariant::Tight, "tight")),
        "d0" => Ok((Rc2cmVariant::D0, "d0")),
        other => Err(format!(
            "unknown U-RC2CM variant {other:?}; expected 'canon', 'tight', or 'd0'"
        )),
    }
}

fn export_rc2cm_lean4_for_variant(variant: Rc2cmVariant) -> Result<String, String> {
    match variant {
        Rc2cmVariant::Canon => export_lean4_universal_rc2cm_canon_soundness(),
        Rc2cmVariant::D0 => export_lean4_universal_rc2cm_d0_soundness(),
        Rc2cmVariant::Tight => Err(
            "Lean 4 soundness proof export is available for variants 'canon' and 'd0' (got 'tight')"
                .to_string(),
        ),
    }
}

fn parse_req_usize(val: Option<&Value>, ctx: &str) -> Result<usize, String> {
    let v = val.ok_or_else(|| format!("missing required integer field '{ctx}'"))?;
    let u = v
        .as_u64()
        .ok_or_else(|| format!("{ctx} must be a nonnegative integer"))?;
    usize::try_from(u).map_err(|_| format!("{ctx} exceeds usize"))
}

fn parse_minsky_program(val: &Value) -> Result<Vec<MinskyInstr>, String> {
    let arr = val
        .as_array()
        .ok_or_else(|| "program must be an array of Minsky instructions".to_string())?;
    if arr.is_empty() {
        return Err("Minsky program must be nonempty".to_string());
    }
    let mut out = Vec::with_capacity(arr.len());
    for (idx, item) in arr.iter().enumerate() {
        let instr = if let Some(s) = item.as_str() {
            match s.trim().to_ascii_lowercase().as_str() {
                "halt" => MinskyInstr::Halt,
                other => {
                    return Err(format!(
                        "program[{idx}]: unknown instruction string {other:?}; expected 'halt'"
                    ));
                }
            }
        } else if let Some(tuple) = item.as_array() {
            let tag = tuple
                .first()
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    format!("program[{idx}]: tuple instruction must start with an opcode string")
                })?
                .trim()
                .to_ascii_lowercase();
            match tag.as_str() {
                "halt" => {
                    if tuple.len() != 1 {
                        return Err(format!("program[{idx}]: 'halt' takes 0 operands"));
                    }
                    MinskyInstr::Halt
                }
                "inc" => {
                    if tuple.len() != 3 {
                        return Err(format!("program[{idx}]: 'inc' requires (op, reg, next)"));
                    }
                    let reg = parse_req_usize(tuple.get(1), &format!("program[{idx}].reg"))?;
                    let next = parse_req_usize(tuple.get(2), &format!("program[{idx}].next"))?;
                    MinskyInstr::Inc { reg, next }
                }
                "jzdec" => {
                    if tuple.len() != 4 {
                        return Err(format!(
                            "program[{idx}]: 'jzdec' requires (op, reg, zero_target, nz_target)"
                        ));
                    }
                    let reg = parse_req_usize(tuple.get(1), &format!("program[{idx}].reg"))?;
                    let zero_target =
                        parse_req_usize(tuple.get(2), &format!("program[{idx}].zero_target"))?;
                    let nz_target =
                        parse_req_usize(tuple.get(3), &format!("program[{idx}].nz_target"))?;
                    MinskyInstr::JzDec {
                        reg,
                        zero_target,
                        nz_target,
                    }
                }
                other => {
                    return Err(format!(
                        "program[{idx}]: unknown opcode {other:?}; expected 'halt', 'inc', or 'jzdec'"
                    ));
                }
            }
        } else if let Some(obj) = item.as_object() {
            let tag = obj
                .get("op")
                .or_else(|| obj.get("kind"))
                .and_then(Value::as_str)
                .ok_or_else(|| format!("program[{idx}]: object must contain string field 'op'"))?
                .trim()
                .to_ascii_lowercase();
            match tag.as_str() {
                "halt" => MinskyInstr::Halt,
                "inc" => {
                    let reg = parse_req_usize(obj.get("reg"), &format!("program[{idx}].reg"))?;
                    let next = parse_req_usize(obj.get("next"), &format!("program[{idx}].next"))?;
                    MinskyInstr::Inc { reg, next }
                }
                "jzdec" => {
                    let reg = parse_req_usize(obj.get("reg"), &format!("program[{idx}].reg"))?;
                    let zero_target = parse_req_usize(
                        obj.get("zero_target"),
                        &format!("program[{idx}].zero_target"),
                    )?;
                    let nz_target = parse_req_usize(
                        obj.get("nz_target"),
                        &format!("program[{idx}].nz_target"),
                    )?;
                    MinskyInstr::JzDec {
                        reg,
                        zero_target,
                        nz_target,
                    }
                }
                other => {
                    return Err(format!(
                        "program[{idx}]: unknown opcode {other:?}; expected 'halt', 'inc', or 'jzdec'"
                    ));
                }
            }
        } else {
            return Err(format!(
                "program[{idx}]: instruction must be 'halt', a tuple/list, or an object"
            ));
        };
        out.push(instr);
    }
    Ok(out)
}

/// Build a verified `U-RC2CM` `L1` universal machine (`"canon"`, `"tight"`, or `"d0"`).
pub fn universal_rc2cm_build_report(req: &Value) -> Result<Value, String> {
    let (variant, label) = parse_rc2cm_variant(req.get("variant"))?;
    let emit_lean4 = req.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let mach = build_universal_rc2cm(variant)?;
    let lean4_src = if emit_lean4 {
        Some(export_rc2cm_lean4_for_variant(variant)?)
    } else {
        None
    };
    Ok(json!({
        "variant": label,
        "pid": mach.pid_dec,
        "pid_bits": mach.pid_bits,
        "pid_digits": mach.pid_dec.len(),
        "canonical_pid": mach.canonical_pid_dec,
        "canonical_pid_bits": mach.canonical_pid_bits,
        "l1_pid": mach.l1_pid_dec,
        "l1_pid_bits": mach.l1_pid_bits,
        "width": mach.width,
        "depth": mach.depth,
        "ops_count": mach.ops_count,
        "call_count": mach.call_count,
        "delta_count": mach.delta_count,
        "guard_count": mach.guard_count,
        "limits": limits_to_json(&mach.limits),
        "var_of": mach.var_of,
        "lean4": lean4_src,
    }))
}

/// Evaluate a 2-counter Minsky machine program on `U-RC2CM` (`"canon"`, `"tight"`, or `"d0"`).
pub fn universal_rc2cm_eval_report(req: &Value) -> Result<Value, String> {
    let (variant, label) = parse_rc2cm_variant(req.get("variant"))?;
    let prog_val = req
        .get("program")
        .ok_or_else(|| "missing required array field 'program'".to_string())?;
    let prog = parse_minsky_program(prog_val)?;
    let init_c1 = match req.get("init_c1") {
        None | Some(Value::Null) => 0u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "init_c1 must be a nonnegative u64 integer".to_string())?,
    };
    let init_c2 = match req.get("init_c2") {
        None | Some(Value::Null) => 0u64,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "init_c2 must be a nonnegative u64 integer".to_string())?,
    };
    let max_steps = parse_usize_field(req.get("max_steps"), 1_000, "max_steps")?;
    let res = eval_universal_rc2cm(variant, &prog, init_c1, init_c2, max_steps)?;
    Ok(json!({
        "variant": label,
        "halted": res.halted,
        "tipl_passes": res.tipl_passes,
        "final_c1": res.final_c1.to_decimal_string(),
        "final_c2": res.final_c2.to_decimal_string(),
        "batch_agreed": res.batch_agreed,
        "exact_match": res.exact_match,
        "ref_halted": res.reference.halted,
        "ref_steps": res.reference.steps,
        "ref_pc": res.reference.pc,
        "ref_c1": res.reference.c1.to_decimal_string(),
        "ref_c2": res.reference.c2.to_decimal_string(),
    }))
}

/// Export standalone Lean 4.37.0 soundness proof for `U-RC2CM` (`"canon"` or `"d0"`).
pub fn universal_rc2cm_lean4_report(req: &Value) -> Result<Value, String> {
    let (variant, label) = parse_rc2cm_variant(req.get("variant"))?;
    let src = export_rc2cm_lean4_for_variant(variant)?;
    Ok(json!({
        "variant": label,
        "lean4": src,
    }))
}

/// Combined build + optional live eval for WASM (`universal_rc2cm` action).
pub fn universal_rc2cm_wasm_report(req: &Value) -> Result<Value, String> {
    let mut out = universal_rc2cm_build_report(req)?;
    let eval_val = if req.get("program").is_some_and(|v| !v.is_null()) {
        Some(universal_rc2cm_eval_report(req)?)
    } else {
        None
    };
    if let Value::Object(ref mut map) = out {
        map.insert("eval".to_string(), eval_val.unwrap_or(Value::Null));
    }
    Ok(out)
}

/// Return the full verified catalog of 13 minimal Blind TIPL champion programs.
pub fn champion_catalog_report() -> Result<Value, String> {
    let entries: Vec<Value> = champion_catalog()
        .into_iter()
        .map(|e| {
            let sample_init: Vec<String> = e
                .sample_initial
                .iter()
                .map(Nat::to_decimal_string)
                .collect();
            json!({
                "id": e.id,
                "name": e.id,
                "family": e.family,
                "title": e.title,
                "limits_label": e.limits_label,
                "limits": limits_to_json(&e.limits),
                "pid": e.pid_dec,
                "bit_length": e.bit_length,
                "canonical_pid": e.canonical_pid_dec,
                "canonical_bit_length": e.canonical_bit_length,
                "depth": e.depth,
                "ops_count": e.ops_count,
                "width": e.width,
                "call_count": e.call_count,
                "delta_count": e.delta_count,
                "guard_count": e.guard_count,
                "sample_initial": sample_init,
                "sample_steps": e.sample_steps,
            })
        })
        .collect();
    Ok(Value::Array(entries))
}

/// Export the standalone Lean 4.37.0 `k >= 3` theorem discharging all 771 `k = 2` L0 primes.
pub fn two_op_decidable_lean4_report() -> Result<Value, String> {
    let src = export_two_op_decidable_lean4();
    Ok(json!({
        "total_k2": 30_105usize,
        "total_primes": 771usize,
        "lean4": src,
    }))
}

/// Export the standalone Lean 4.37.0 `L1H1-D0` `|B| = 1` decidability dichotomy module.
pub fn l1h1_d0_decidable_lean4_report() -> Result<Value, String> {
    let src = export_lean4_l1h1_d0_decidable();
    Ok(json!({
        "namespace": "BlindL1H1D0Decidable",
        "lean4": src,
    }))
}
