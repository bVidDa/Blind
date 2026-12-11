//! Wave 49–52 MCP tools (`blind_build_universal_l0`, `blind_ehrhart_hrep`,
//! `blind_census_depth1`, `blind_fuse_relays`).

use blind_bigint::{Nat, SignedInt};
use blind_codec::Row;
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
use serde_json::{json, Value};
use smallvec::SmallVec;

const MAX_DEPTH1_CENSUS_COUNT: u64 = 10_000;

pub(crate) fn v180_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_build_universal_l0",
            "description": "Construct the guardless Turing-complete Universal L0 Machine (PID_universal(L0)) or a Minsky preset ('universal', 'minsky_add', 'minsky_double') with optional zero-axiom Lean 4.36.0 soundness proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "preset": {
                        "type": "string",
                        "enum": ["universal", "minsky_add", "minsky_double"],
                        "default": "universal"
                    },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_ehrhart_hrep",
            "description": "Exact zero-float H-representation Ehrhart polynomial/quasi-polynomial engine (raw A*x<=b / E*x=eq_b, Normaliz .in string, Birkhoff B_n, or Magic Square M_n) with Ehrhart-Macdonald reciprocity verification and optional evaluation at r.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "a": { "type": "array", "items": { "type": "array" } },
                    "b": { "type": "array" },
                    "eq_a": { "type": "array", "items": { "type": "array" } },
                    "eq_b": { "type": "array" },
                    "normaliz_in": { "type": "string" },
                    "birkhoff_n": { "type": "integer", "minimum": 1, "maximum": 6 },
                    "magic_n": { "type": "integer", "minimum": 1, "maximum": 5 },
                    "eval_r": { "type": "string", "description": "Optional nonnegative integer dilation r (integer or decimal string)" }
                }
            }
        }),
        json!({
            "name": "blind_census_depth1",
            "description": "Run a deterministic depth>=1 (CALL) compositional frontier census over [start, start + count), classifying halted, basic proofs, compositional ITS proofs, and open cryptids.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "integer", "minimum": 1 },
                    "count": { "type": "integer", "minimum": 0, "maximum": 10000 },
                    "sample_init": { "type": "array", "items": { "type": "integer", "minimum": 0 } }
                },
                "required": ["start", "count"]
            }
        }),
        json!({
            "name": "blind_fuse_relays",
            "description": "Run the internal L0 RelayFusion analysis & reduction pass and sound O(ops) MonotoneSubTuring vs ZeroTestCapable classifier on flat TIPL ops and initial state.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "ops": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "minItems": 3,
                            "maxItems": 3
                        }
                    },
                    "initial": { "type": "array" }
                },
                "required": ["ops", "initial"]
            }
        }),
    ]
}

pub(crate) fn handle_build_universal_l0(args: &Value) -> Result<Value, String> {
    let preset = args
        .get("preset")
        .and_then(Value::as_str)
        .unwrap_or("universal");
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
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
            ))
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

pub(crate) fn handle_ehrhart_hrep(args: &Value) -> Result<Value, String> {
    let non_null = |k: &str| args.get(k).is_some_and(|v| !v.is_null());
    let has_raw = non_null("a") || non_null("b") || non_null("eq_a") || non_null("eq_b");
    let has_norm = non_null("normaliz_in");
    let has_birk = non_null("birkhoff_n");
    let has_magic = non_null("magic_n");
    let mode_count = usize::from(has_raw)
        + usize::from(has_norm)
        + usize::from(has_birk)
        + usize::from(has_magic);
    if mode_count != 1 {
        return Err(
            "specify exactly one of (a/b/eq_a/eq_b), normaliz_in, birkhoff_n, or magic_n"
                .to_string(),
        );
    }

    let eval_nat = match args.get("eval_r") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(Nat::from_decimal_str(s.trim())?),
        Some(Value::Number(n)) => {
            Some(Nat::from_u64(n.as_u64().ok_or_else(|| {
                "eval_r must be a nonnegative integer".to_string()
            })?))
        }
        _ => return Err("eval_r must be a nonnegative integer or decimal string".to_string()),
    };

    let hpoly = if has_birk {
        let n = args
            .get("birkhoff_n")
            .and_then(Value::as_u64)
            .filter(|&v| (1..=6).contains(&v))
            .ok_or_else(|| "birkhoff_n must be an integer in 1..=6".to_string())?;
        birkhoff_polytope(n as usize)
    } else if has_magic {
        let n = args
            .get("magic_n")
            .and_then(Value::as_u64)
            .filter(|&v| (1..=5).contains(&v))
            .ok_or_else(|| "magic_n must be an integer in 1..=5".to_string())?;
        magic_square_polytope(n as usize)
    } else if has_norm {
        let src = args
            .get("normaliz_in")
            .and_then(Value::as_str)
            .ok_or_else(|| "normaliz_in must be a string".to_string())?;
        parse_normaliz(src)?
    } else {
        let ineq_a = match args.get("a").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_mat_val(v, "a")?,
            None => Vec::new(),
        };
        let ineq_b = match args.get("b").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_vec_val(v, "b")?,
            None => Vec::new(),
        };
        let eq_a = match args.get("eq_a").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_mat_val(v, "eq_a")?,
            None => Vec::new(),
        };
        let eq_b = match args.get("eq_b").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_vec_val(v, "eq_b")?,
            None => Vec::new(),
        };
        let ambient_dim = ineq_a.first().or_else(|| eq_a.first()).map_or(0, Vec::len);
        if ambient_dim == 0 {
            return Err(
                "H-representation must contain at least one constraint with dim >= 1".to_string(),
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

    let report = compute_ehrhart_hrep(&hpoly)?;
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
        let ev = eval_ehrhart_at(&report.poly, r)?;
        if let Value::Object(ref mut map) = out {
            map.insert(
                "eval_value".to_string(),
                Value::String(ev.to_decimal_string()),
            );
        }
    }
    Ok(out)
}

pub(crate) fn handle_census_depth1(args: &Value) -> Result<Value, String> {
    let start = match args.get("start") {
        Some(Value::Number(n)) => n
            .as_u64()
            .filter(|&v| v >= 1)
            .ok_or_else(|| "start must be an integer >= 1".to_string())?,
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .ok()
            .filter(|&v| v >= 1)
            .ok_or_else(|| "start must be an integer >= 1".to_string())?,
        _ => return Err("missing required field 'start'".to_string()),
    };
    let count = args
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required nonnegative integer field 'count'".to_string())?;
    if count > MAX_DEPTH1_CENSUS_COUNT {
        return Err(format!("count exceeds MCP limit {MAX_DEPTH1_CENSUS_COUNT}"));
    }
    let mut seed: Vec<u64> = Vec::new();
    if let Some(arr) = args.get("sample_init").and_then(Value::as_array) {
        for (i, el) in arr.iter().enumerate() {
            seed.push(
                el.as_u64()
                    .ok_or_else(|| format!("sample_init[{i}] must be a nonnegative u64"))?,
            );
        }
    }
    let summary = census_depth1_frontier(start, count, &seed);
    serde_json::to_value(&summary).map_err(|e| format!("serialize error: {e}"))
}

fn parse_u32_role(v: &Value, ctx: &str) -> Result<SmallVec<[u32; 2]>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array of nonnegative integers"))?;
    let mut out = SmallVec::new();
    for (i, el) in arr.iter().enumerate() {
        let u = el
            .as_u64()
            .ok_or_else(|| format!("{ctx}[{i}] must be a nonnegative integer"))?;
        let v32 = u32::try_from(u).map_err(|_| format!("{ctx}[{i}] exceeds u32"))?;
        out.push(v32);
    }
    Ok(out)
}

pub(crate) fn handle_fuse_relays(args: &Value) -> Result<Value, String> {
    let init_arr = args
        .get("initial")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'initial'".to_string())?;
    let mut initial: Vec<Nat> = Vec::with_capacity(init_arr.len());
    for (i, el) in init_arr.iter().enumerate() {
        let n = match el {
            Value::Number(num) => Nat::from_u64(
                num.as_u64()
                    .ok_or_else(|| format!("initial[{i}] must be a nonnegative integer"))?,
            ),
            Value::String(s) => Nat::from_decimal_str(s.trim())?,
            _ => return Err(format!("initial[{i}] must be an integer or decimal string")),
        };
        initial.push(n);
    }
    let width = initial.len();

    let ops_arr = args
        .get("ops")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'ops'".to_string())?;
    let mut compact_ops: Vec<CompactOp> = Vec::with_capacity(ops_arr.len());
    for (idx, rv) in ops_arr.iter().enumerate() {
        let parts = rv
            .as_array()
            .filter(|a| a.len() == 3)
            .ok_or_else(|| format!("ops[{idx}] must be [sources, guards, targets]"))?;
        let srcs = parse_u32_role(&parts[0], &format!("ops[{idx}].sources"))?;
        let guards = parse_u32_role(&parts[1], &format!("ops[{idx}].guards"))?;
        let tgts = parse_u32_role(&parts[2], &format!("ops[{idx}].targets"))?;
        if srcs.is_empty() || srcs.len() > 2 || guards.len() > 2 || tgts.len() > 2 {
            return Err(format!(
                "ops[{idx}] role arity invalid (1<=src<=2, guard<=2, target<=2)"
            ));
        }
        for &v in srcs.iter().chain(guards.iter()).chain(tgts.iter()) {
            if (v as usize) >= width {
                return Err(format!(
                    "ops[{idx}] variable {v} out of range for initial width {width}"
                ));
            }
        }
        let row = Row::new(srcs.clone(), guards.clone(), tgts.clone());
        row.validate_disjoint()
            .map_err(|e| format!("ops[{idx}]: {e}"))?;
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
    Ok(json!({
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
    }))
}
