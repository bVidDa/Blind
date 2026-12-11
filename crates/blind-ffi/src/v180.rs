//! Wave 49–52 FFI surface (`blind_build_universal_l0_json`, `blind_fuse_relays_json`,
//! `blind_census_depth1_frontier_json`, `blind_ehrhart_hrep_json`,
//! `blind_synthesize_gf2_xor_v2_json`, `blind_synthesize_mcm_shl_v2_json`).

use blind_bigint::{Nat, SignedInt};
use blind_codec::Row;
use blind_core::circuit::{
    export_gf2_wide_circuit_lean4, export_mcm_circuit_lean4, synthesize_gf2_xor_v2,
    synthesize_mcm_shl, verify_gf2_circuit_wide, verify_mcm_circuit, Gf2OutputWide,
    Gf2SynthOptions, Gf2XorOpWide,
};
use blind_core::hierarchy::census_depth1_frontier;
use blind_core::l0::relay_fusion::{classify_ops_monotonicity, fuse_relays};
use blind_core::l0::universal_l0::{
    build_universal_l0, compile_minsky_to_l0, export_lean4_jzdec_soundness, minsky_add_machine,
    minsky_double_machine,
};
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, parse_signed_decimal, HPolytope,
};
use blind_ir::CompactOp;
use core::ffi::c_char;
use serde::Serialize;
use serde_json::{json, Value};
use smallvec::SmallVec;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{err_json, read_cstr, to_c_string};

/// Build the constructive Universal Guardless L0 Machine (`PID_universal(L0)`) or Minsky preset.
///
/// `flags`: bit 0 (`1`) emits standalone Lean 4.36.0 soundness module (`lean4`).
///
/// # Safety
/// `preset_cstr` may be null (defaults to `"universal"`) or a valid UTF-8 C string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_universal_l0_json(
    preset_cstr: *const c_char,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let preset = if preset_cstr.is_null() {
            "universal"
        } else {
            match read_cstr(preset_cstr) {
                Ok(s) if !s.trim().is_empty() => s.trim(),
                Ok(_) => "universal",
                Err(e) => return err_json(e),
            }
        };
        let emit_lean4 = (flags & 1) != 0;
        let built = match preset {
            "universal" => build_universal_l0().map(|u| (u.num_regs, u.program, u.compiled)),
            "minsky_add" => {
                let (r, p) = minsky_add_machine();
                compile_minsky_to_l0(r, &p).map(|c| (r, p, c))
            }
            "minsky_double" => {
                let (r, p) = minsky_double_machine();
                compile_minsky_to_l0(r, &p).map(|c| (r, p, c))
            }
            other => Err(format!(
                "unknown preset {other:?}; expected 'universal', 'minsky_add', or 'minsky_double'"
            )),
        };
        let (num_regs, program, compiled) = match built {
            Ok(v) => v,
            Err(e) => return err_json(e),
        };
        let mut report = json!({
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
            match export_lean4_jzdec_soundness(num_regs, &program) {
                Ok(src) => {
                    if let Value::Object(ref mut map) = report {
                        map.insert("lean4".to_string(), Value::String(src));
                    }
                }
                Err(e) => return err_json(e),
            }
        }
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_build_universal_l0_json"))
}

/// Run the internal L0 `RelayFusion` reduction pass and static monotonicity classifier.
///
/// # Safety
/// `ops_json` and `initial_json` must be valid NUL-terminated UTF-8 JSON strings.
#[no_mangle]
pub unsafe extern "C" fn blind_fuse_relays_json(
    ops_json: *const c_char,
    initial_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let ops_raw = match read_cstr(ops_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let init_raw = match read_cstr(initial_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let raw_init: Vec<String> = match serde_json::from_str(init_raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid initial JSON: {e}")),
        };
        let mut initial: Vec<Nat> = Vec::with_capacity(raw_init.len());
        for s in raw_init {
            match Nat::from_decimal_str(&s) {
                Ok(n) => initial.push(n),
                Err(e) => return err_json(e),
            }
        }
        let width = initial.len();
        let raw_ops: Vec<[Vec<u32>; 3]> = match serde_json::from_str(ops_raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid ops JSON: {e}")),
        };
        let mut compact_ops: Vec<CompactOp> = Vec::with_capacity(raw_ops.len());
        for (idx, [srcs, guards, tgts]) in raw_ops.into_iter().enumerate() {
            if srcs.is_empty() || srcs.len() > 2 || guards.len() > 2 || tgts.len() > 2 {
                return err_json(format!(
                    "ops[{idx}] role arity invalid (1<=src<=2, guard<=2, target<=2)"
                ));
            }
            for &v in srcs.iter().chain(guards.iter()).chain(tgts.iter()) {
                if (v as usize) >= width {
                    return err_json(format!(
                        "ops[{idx}] variable {v} out of range for initial width {width}"
                    ));
                }
            }
            let row = Row::new(
                SmallVec::from_slice(&srcs),
                SmallVec::from_slice(&guards),
                SmallVec::from_slice(&tgts),
            );
            if let Err(e) = row.validate_disjoint() {
                return err_json(format!("ops[{idx}]: {e}"));
            }
            compact_ops.push(CompactOp::from_slices(&srcs, &guards, &tgts));
        }
        let res = fuse_relays(&compact_ops, width, &initial);
        let mono = classify_ops_monotonicity(&compact_ops, width);
        let fused_json: Vec<Value> = res
            .fused_ops
            .iter()
            .map(|op| {
                json!([
                    op.src_slice().to_vec(),
                    op.guard_slice().to_vec(),
                    op.target_slice().to_vec(),
                ])
            })
            .collect();
        let report = json!({
            "original_width": res.orig_width,
            "reduced_width": res.real_vars.len(),
            "relay_vars": res.relay_vars,
            "cut_zero_vars": res.cut_zero_vars,
            "ping_pong_pairs": res.ping_pong_pairs,
            "real_vars": res.real_vars,
            "core_vars": res.core_vars,
            "fused_ops": fused_json,
            "monotonicity": mono.as_str(),
            "verified_parity": res.verified_parity,
        });
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_fuse_relays_json"))
}

/// Deterministic `depth >= 1` (`CALL`) frontier census over `[start, start + count)`.
///
/// # Safety
/// `sample_init_json` may be null or a valid UTF-8 JSON array of `u64` (or `"null"`).
#[no_mangle]
pub unsafe extern "C" fn blind_census_depth1_frontier_json(
    start: u64,
    count: u64,
    sample_init_json: *const c_char,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if start == 0 {
            return err_json("start must be >= 1");
        }
        let seed: Vec<u64> = if sample_init_json.is_null() {
            Vec::new()
        } else {
            let s = match read_cstr(sample_init_json) {
                Ok(v) => v.trim(),
                Err(e) => return err_json(e),
            };
            if s.is_empty() || s == "null" {
                Vec::new()
            } else {
                match serde_json::from_str::<Vec<u64>>(s) {
                    Ok(v) => v,
                    Err(e) => return err_json(format!("invalid sample_init JSON: {e}")),
                }
            }
        };
        let summary = census_depth1_frontier(start, count, &seed);
        to_c_string(json!({ "ok": true, "report": summary }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_census_depth1_frontier_json"))
}

fn parse_signed_val(v: &Value, ctx: &str) -> Result<SignedInt, String> {
    match v {
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(SignedInt::from_i64(i))
            } else if let Some(u) = n.as_u64() {
                Ok(SignedInt::from_i128(i128::from(u)))
            } else {
                Err(format!("{ctx} must be an integer"))
            }
        }
        Value::String(s) => parse_signed_decimal(s),
        _ => Err(format!("{ctx} must be an integer or decimal string")),
    }
}

fn parse_signed_vec_val(v: &Value, ctx: &str) -> Result<Vec<SignedInt>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
    arr.iter()
        .enumerate()
        .map(|(i, el)| parse_signed_val(el, &format!("{ctx}[{i}]")))
        .collect()
}

fn parse_signed_mat_val(v: &Value, ctx: &str) -> Result<Vec<Vec<SignedInt>>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be a 2D array"))?;
    arr.iter()
        .enumerate()
        .map(|(r, row)| parse_signed_vec_val(row, &format!("{ctx}[{r}]")))
        .collect()
}

/// Exact zero-float H-representation Ehrhart polynomial / quasi-polynomial engine.
///
/// # Safety
/// `spec_json` must be a valid NUL-terminated UTF-8 JSON object string.
#[no_mangle]
pub unsafe extern "C" fn blind_ehrhart_hrep_json(spec_json: *const c_char) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        let raw = match read_cstr(spec_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let root: Value = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid ehrhart spec JSON: {e}")),
        };
        let non_null = |k: &str| root.get(k).is_some_and(|v| !v.is_null());
        let has_raw = non_null("a") || non_null("b") || non_null("eq_a") || non_null("eq_b");
        let has_norm = non_null("normaliz_in");
        let has_birk = non_null("birkhoff_n");
        let has_magic = non_null("magic_n");
        let mode_count = usize::from(has_raw)
            + usize::from(has_norm)
            + usize::from(has_birk)
            + usize::from(has_magic);
        if mode_count != 1 {
            return err_json(
                "specify exactly one of (a/b/eq_a/eq_b), normaliz_in, birkhoff_n, or magic_n",
            );
        }

        let eval_nat = match root.get("eval_r") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => match Nat::from_decimal_str(s.trim()) {
                Ok(n) => Some(n),
                Err(e) => return err_json(format!("invalid eval_r: {e}")),
            },
            Some(Value::Number(n)) => match n.as_u64() {
                Some(u) => Some(Nat::from_u64(u)),
                None => return err_json("eval_r must be a nonnegative integer"),
            },
            _ => return err_json("eval_r must be a nonnegative integer or decimal string"),
        };

        let hpoly = if has_birk {
            let Some(n) = root
                .get("birkhoff_n")
                .and_then(Value::as_u64)
                .filter(|&v| v >= 1)
            else {
                return err_json("birkhoff_n must be >= 1");
            };
            birkhoff_polytope(n as usize)
        } else if has_magic {
            let Some(n) = root
                .get("magic_n")
                .and_then(Value::as_u64)
                .filter(|&v| v >= 1)
            else {
                return err_json("magic_n must be >= 1");
            };
            magic_square_polytope(n as usize)
        } else if has_norm {
            let Some(src) = root.get("normaliz_in").and_then(Value::as_str) else {
                return err_json("normaliz_in must be a string");
            };
            match parse_normaliz(src) {
                Ok(p) => p,
                Err(e) => return err_json(e),
            }
        } else {
            let ineq_a = match root.get("a").filter(|v| !v.is_null()) {
                Some(v) => match parse_signed_mat_val(v, "a") {
                    Ok(m) => m,
                    Err(e) => return err_json(e),
                },
                None => Vec::new(),
            };
            let ineq_b = match root.get("b").filter(|v| !v.is_null()) {
                Some(v) => match parse_signed_vec_val(v, "b") {
                    Ok(vv) => vv,
                    Err(e) => return err_json(e),
                },
                None => Vec::new(),
            };
            let eq_a = match root.get("eq_a").filter(|v| !v.is_null()) {
                Some(v) => match parse_signed_mat_val(v, "eq_a") {
                    Ok(m) => m,
                    Err(e) => return err_json(e),
                },
                None => Vec::new(),
            };
            let eq_b = match root.get("eq_b").filter(|v| !v.is_null()) {
                Some(v) => match parse_signed_vec_val(v, "eq_b") {
                    Ok(vv) => vv,
                    Err(e) => return err_json(e),
                },
                None => Vec::new(),
            };
            let ambient_dim = ineq_a.first().or_else(|| eq_a.first()).map_or(0, Vec::len);
            if ambient_dim == 0 {
                return err_json(
                    "H-representation must contain at least one constraint with dim >= 1",
                );
            }
            HPolytope {
                ambient_dim,
                ineq_a,
                ineq_b,
                eq_a,
                eq_b,
            }
        };

        let report = match compute_ehrhart_hrep(&hpoly) {
            Ok(r) => r,
            Err(e) => return err_json(e),
        };
        let coeffs: Vec<Vec<String>> = report
            .poly
            .constituents
            .iter()
            .map(|c| c.iter().map(ToString::to_string).collect())
            .collect();
        let mut out = json!({
            "dim": report.intrinsic_dim,
            "period": report.poly.period,
            "coeffs": coeffs,
            "volume": report.volume.to_string(),
            "orbits": report.orbit_count,
            "unimodular_cones": report.total_unimodular_cones,
            "reciprocity_ok": report.reciprocity.verified,
        });
        if let Some(ref r) = eval_nat {
            match eval_ehrhart_at(&report.poly, r) {
                Ok(ev) => {
                    if let Value::Object(ref mut map) = out {
                        map.insert(
                            "eval_value".to_string(),
                            Value::String(ev.to_decimal_string()),
                        );
                    }
                }
                Err(e) => return err_json(e),
            }
        }
        to_c_string(json!({ "ok": true, "report": out }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_ehrhart_hrep_json"))
}

#[derive(Serialize)]
struct Gf2WideReport<'a> {
    rows: usize,
    cols: usize,
    ops: &'a [Gf2XorOpWide],
    outputs: &'a [Gf2OutputWide],
    op_count: usize,
    proved_optimal: bool,
    verified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    depth: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lean4: Option<String>,
}

#[derive(Serialize)]
struct OkWrapper<T: Serialize> {
    ok: bool,
    report: T,
}

/// Wave 51 `GF(2)` XOR SLP synthesizer (`cols <= 128`) with `max_depth`, `num_trials`, and `lean4`.
///
/// `exact_limit`, `max_depth`, `num_trials`: `< 0` uses default / unset.
/// `flags`: bit 0 (`1`) emits standalone Lean 4.36.0 equivalence proof (`lean4`).
///
/// # Safety
/// `matrix_json` must be a valid NUL-terminated UTF-8 JSON 2D array of `{0, 1}` integers.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_gf2_xor_v2_json(
    matrix_json: *const c_char,
    exact_limit: i64,
    max_depth: i64,
    num_trials: i64,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if num_trials == 0 {
            return err_json("num_trials must be >= 1");
        }
        let raw = match read_cstr(matrix_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let raw_mat: Vec<Vec<i64>> = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid matrix JSON: {e}")),
        };
        let mut matrix: Vec<Vec<u8>> = Vec::with_capacity(raw_mat.len());
        let cols = raw_mat.first().map_or(0, Vec::len);
        if cols > 128 {
            return err_json(format!("gf2_xor supports at most 128 columns (got {cols})"));
        }
        for (r, row) in raw_mat.iter().enumerate() {
            if row.len() != cols {
                return err_json(format!(
                    "matrix row {r} has len {}, expected {cols}",
                    row.len()
                ));
            }
            let mut out_row = Vec::with_capacity(cols);
            for (c, &bit) in row.iter().enumerate() {
                if bit != 0 && bit != 1 {
                    return err_json(format!(
                        "matrix[{r}][{c}] = {bit} is not in GF(2) ({{0, 1}})"
                    ));
                }
                out_row.push(bit as u8);
            }
            matrix.push(out_row);
        }
        let lim = (exact_limit >= 0).then_some(exact_limit as usize);
        let mdepth = (max_depth >= 0).then_some(max_depth as usize);
        let mut opts = Gf2SynthOptions {
            exact_limit: lim,
            max_depth: mdepth,
            parallel: false,
            ..Gf2SynthOptions::default()
        };
        if num_trials > 0 {
            opts.num_trials = num_trials as usize;
        }
        let emit_lean4 = (flags & 1) != 0;
        let circuit = synthesize_gf2_xor_v2(&matrix, opts);
        if let Err(e) = verify_gf2_circuit_wide(&matrix, &circuit) {
            return err_json(format!("GF(2) verification failed: {e}"));
        }
        let depth = mdepth.map(|_| circuit.max_depth());
        let lean4 = if emit_lean4 {
            Some(export_gf2_wide_circuit_lean4(&matrix, &circuit))
        } else {
            None
        };
        let wrapped = OkWrapper {
            ok: true,
            report: Gf2WideReport {
                rows: circuit.rows,
                cols: circuit.cols,
                ops: &circuit.ops,
                outputs: &circuit.output_map,
                op_count: circuit.xor_count,
                proved_optimal: circuit.proved_optimal,
                verified: true,
                depth,
                lean4,
            },
        };
        match serde_json::to_string(&wrapped) {
            Ok(s) => to_c_string(s),
            Err(e) => err_json(format!("serialize error: {e}")),
        }
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_gf2_xor_v2_json"))
}

/// Wave 51 MCM/SHL SLP synthesizer with optional standalone Lean 4.36.0 equivalence proof (`lean4`).
///
/// `max_ops`: `< 0` disables explicit exact-search cap.
/// `flags`: bit 0 (`1`) emits standalone Lean 4.36.0 equivalence proof (`lean4`).
///
/// # Safety
/// `targets_json` must be a valid NUL-terminated UTF-8 JSON array of `i64`.
#[no_mangle]
pub unsafe extern "C" fn blind_synthesize_mcm_shl_v2_json(
    targets_json: *const c_char,
    max_shift: u32,
    max_ops: i64,
    flags: u32,
) -> *mut c_char {
    catch_unwind(AssertUnwindSafe(|| {
        if max_shift > 61 {
            return err_json(format!("max_shift must be <= 61 (got {max_shift})"));
        }
        let raw = match read_cstr(targets_json) {
            Ok(s) => s,
            Err(e) => return err_json(e),
        };
        let targets: Vec<i64> = match serde_json::from_str(raw) {
            Ok(v) => v,
            Err(e) => return err_json(format!("invalid targets JSON: {e}")),
        };
        let mops = (max_ops >= 0).then_some(max_ops as usize);
        let emit_lean4 = (flags & 1) != 0;
        let circuit = synthesize_mcm_shl(&targets, max_shift, mops);
        if let Err(e) = verify_mcm_circuit(&circuit) {
            return err_json(format!("MCM verification failed: {e}"));
        }
        let mut report = json!({
            "targets": circuit.targets,
            "ops": circuit.ops,
            "output_map": circuit.output_map,
            "op_count": circuit.op_count,
            "proved_optimal": circuit.proved_optimal,
            "verified": true,
        });
        if emit_lean4 {
            if let Value::Object(ref mut map) = report {
                map.insert(
                    "lean4".to_string(),
                    Value::String(export_mcm_circuit_lean4(&circuit)),
                );
            }
        }
        to_c_string(json!({ "ok": true, "report": report }).to_string())
    }))
    .unwrap_or_else(|_| err_json("internal panic in blind_synthesize_mcm_shl_v2_json"))
}
