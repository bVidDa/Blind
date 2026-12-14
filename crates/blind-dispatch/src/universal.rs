//! Universal Guardless L0 Machine and Universal Cyclic Tag System JSON dispatch.

use blind_bigint::Nat;
use blind_core::l0::universal_l0::{
    build_universal_l0, compile_minsky_to_l0, export_lean4_jzdec_soundness, minsky_add_machine,
    minsky_double_machine,
};
use blind_core::l0::{
    build_universal_bct_l0, build_universal_cts_l0, eval_universal_bct_l0, eval_universal_cts_l0,
    export_lean4_one_op_l0_bound, export_lean4_universal_bct_soundness,
    export_lean4_universal_cts_soundness, CTS_REG_D, CTS_REG_M,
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

/// Build the 544-bit guarded native Bitwise Cyclic Tag (BCT) Universal L0 record.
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
