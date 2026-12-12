//! Wave 53–56 MCP tools (`blind_prime_decompose`, `blind_hunt_prime_frontier`,
//! `blind_verify_multiloc_its`, `blind_hoist_hierarchy`) plus shared JSON helpers
//! reused by Blind Studio v3 (`ui_studio.rs`).

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, encode as codec_encode, Limits, Node, Row};
use blind_core::its::{
    verify_multiloc_its as core_verify_multiloc_its, MultiLocCert, MultiLocSpec, MultiLocVerdict,
};
use blind_core::l0::prime_frontier::hunt_prime_frontier as core_hunt_prime_frontier;
use blind_ir::{
    analyze_hoist_plan, asymptotic_conjugacy_l0, lower_tree, prime_factorize_l0,
    verify_hoist_soundness, CompactOp,
};
use serde_json::{json, Map, Value};
use smallvec::SmallVec;

use crate::hex16;

const MAX_PRIME_FRONTIER_COUNT: u64 = 250_000;

pub(crate) fn v190_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_prime_decompose",
            "description": "Run the 3-level Prime PID Sieve (Level 1 StrictNormalForm, Level 2 connected-component PrimeFactorization + passive sinks + const-guard bifurcations, optional Level 3 AsymptoticConjugacy) on a flat L0 PID.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal L0 PID" },
                    "include_asymptotic": { "type": "boolean", "default": false }
                },
                "required": ["pid"]
            }
        }),
        json!({
            "name": "blind_hunt_prime_frontier",
            "description": "Scan a flat L0 PID range [start, start + count) with the Prime PID Sieve to filter strict-reducible, composite, passive-sink, and constant-guard programs and list irreducible core primes.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "integer", "minimum": 1 },
                    "count": { "type": "integer", "minimum": 0, "maximum": 250000 },
                    "prove_primes": { "type": "boolean", "default": false }
                },
                "required": ["start", "count"]
            }
        }),
        json!({
            "name": "blind_verify_multiloc_its",
            "description": "Verify a multi-location CFG Integer Transition System (MultiLocIts) for Safety or Termination using zero-float PerLocOctagon, PerLocFarkasPolyhedron, PerLocModular, PerLocRanking, or FinitePathTermination engines with optional SMT-LIB2 (LIA) and Lean 4.36.0 proofs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "spec": { "type": "object", "description": "MultiLocSpec JSON ({its, mode}) or flat multi-loc ITS object" },
                    "smt2": { "type": "boolean", "default": false },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["spec"]
            }
        }),
        json!({
            "name": "blind_hoist_hierarchy",
            "description": "Analyze cross-level L1/L2/L3 Mazurkiewicz sibling fusion and loop-invariant child hoisting for a hierarchical TIPL PID and verify soundness.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal TIPL PID" }
                },
                "required": ["pid"]
            }
        }),
    ]
}

fn ops_to_json(ops: &[CompactOp]) -> Vec<Value> {
    ops.iter()
        .map(|op| {
            json!([
                op.src_slice().to_vec(),
                op.guard_slice().to_vec(),
                op.target_slice().to_vec(),
            ])
        })
        .collect()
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

pub(crate) fn parse_pos_pid_field(args: &Value, key: &str) -> Result<Nat, String> {
    let pid = match args.get(key) {
        Some(Value::String(s)) => Nat::from_decimal_str(s.trim())?,
        Some(Value::Number(n)) => Nat::from_u64(
            n.as_u64()
                .ok_or_else(|| format!("{key} must be a positive integer"))?,
        ),
        None => return Err(format!("missing required field '{key}'")),
        _ => {
            return Err(format!(
                "{key} must be a positive integer or decimal string"
            ))
        }
    };
    if pid.is_zero() {
        return Err(format!("{key} must be >= 1"));
    }
    Ok(pid)
}

pub(crate) fn prime_decompose_report(
    pid_nat: &Nat,
    include_asymptotic: bool,
) -> Result<Value, String> {
    let nodes = codec_decode(pid_nat, &Limits::l0(), None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    let raw_ops = ir
        .flat_ops()
        .ok_or_else(|| "prime_decompose requires a flat L0 PID".to_string())?;
    let fact = prime_factorize_l0(raw_ops, ir.width);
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
    let guards_json: Vec<Value> = fact
        .const_guards
        .iter()
        .map(|g| {
            json!({
                "var": g.guard_var,
                "branch_if_zero": {
                    "op_count": g.branch_if_zero.ops.len(),
                    "strict_hash": hex16(&g.branch_if_zero.strict_hash),
                    "canonical_pid": encode_l0_ops_pid(&g.branch_if_zero.ops),
                },
                "branch_if_pos": {
                    "op_count": g.branch_if_pos.ops.len(),
                    "strict_hash": hex16(&g.branch_if_pos.strict_hash),
                    "canonical_pid": encode_l0_ops_pid(&g.branch_if_pos.ops),
                },
            })
        })
        .collect();
    let asymp_json = if include_asymptotic {
        let a = asymptotic_conjugacy_l0(raw_ops, ir.width);
        json!({
            "asymptotic_min_rotation_hash": a.asymptotic_min_rotation_hash.as_ref().map(hex16),
            "best_rotation": a.best_rotation,
            "rotations_checked": a.rotations_checked,
            "warning": "Asymptotic conjugacy only — NEVER valid for direct STOP or single-pass apply equivalence.",
        })
    } else {
        Value::Null
    };
    Ok(json!({
        "pid": pid_nat.to_decimal_string(),
        "width": ir.width,
        "raw_op_count": raw_ops.len(),
        "raw_ops": ops_to_json(raw_ops),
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
            "const_guards": guards_json,
        },
        "asymptotic": asymp_json,
    }))
}

fn normalize_multiloc_mode(mode: Value) -> Value {
    match mode {
        Value::String(s) if s.eq_ignore_ascii_case("termination") => {
            json!({ "kind": "termination" })
        }
        Value::Object(mut obj) => {
            if obj.contains_key("kind") {
                return Value::Object(obj);
            }
            if let Some(Value::Object(mut inner)) =
                obj.remove("Safety").or_else(|| obj.remove("safety"))
            {
                inner.insert("kind".to_string(), Value::String("safety".to_string()));
                return Value::Object(inner);
            }
            Value::Object(obj)
        }
        other => other,
    }
}

pub(crate) fn parse_multiloc_spec_value(mut val: Value) -> Result<MultiLocSpec, String> {
    if let Value::Object(ref mut root) = val {
        if !root.contains_key("its") && root.contains_key("num_locs") {
            let mut its_obj = Map::new();
            for k in [
                "num_locs",
                "num_vars",
                "init_loc",
                "init_constraints",
                "rules",
            ] {
                if let Some(v) = root.remove(k) {
                    its_obj.insert(k.to_string(), v);
                }
            }
            let mode = root
                .remove("mode")
                .or_else(|| root.remove("query"))
                .unwrap_or_else(|| json!({ "kind": "termination" }));
            let mut wrapped = Map::new();
            wrapped.insert("its".to_string(), Value::Object(its_obj));
            wrapped.insert("mode".to_string(), normalize_multiloc_mode(mode));
            val = Value::Object(wrapped);
        } else if let Some(mode) = root.remove("mode") {
            root.insert("mode".to_string(), normalize_multiloc_mode(mode));
        }
    }
    let spec: MultiLocSpec =
        serde_json::from_value(val).map_err(|e| format!("invalid MultiLocSpec JSON: {e}"))?;
    spec.validate()?;
    Ok(spec)
}

fn multiloc_cert_engine(cert: &MultiLocCert) -> &'static str {
    match cert {
        MultiLocCert::PerLocFarkasPolyhedron { .. } => "per_loc_farkas_polyhedron",
        MultiLocCert::PerLocOctagon { .. } => "per_loc_octagon",
        MultiLocCert::PerLocModular { .. } => "per_loc_modular",
        MultiLocCert::PerLocRanking { .. } => "per_loc_ranking",
        MultiLocCert::FinitePathTermination { .. } => "finite_path_termination",
    }
}

pub(crate) fn verify_multiloc_its_report(
    spec_val: Value,
    smt2: bool,
    lean4: bool,
) -> Result<Value, String> {
    let spec = parse_multiloc_spec_value(spec_val)?;
    let report = core_verify_multiloc_its(&spec, smt2, lean4);
    let verdict_val =
        serde_json::to_value(&report.verdict).map_err(|e| format!("serialize error: {e}"))?;
    let (status, axiom, certificate, counterexample) = match &report.verdict {
        MultiLocVerdict::Safe(cert) => (
            "safe",
            Some(multiloc_cert_engine(cert)),
            Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
            None,
        ),
        MultiLocVerdict::Terminating(cert) => (
            "terminating",
            Some(multiloc_cert_engine(cert)),
            Some(serde_json::to_value(cert).map_err(|e| format!("serialize error: {e}"))?),
            None,
        ),
        MultiLocVerdict::Counterexample { trace, rule_names } => (
            "counterexample",
            None,
            None,
            Some(json!({ "trace": trace, "rule_names": rule_names })),
        ),
        MultiLocVerdict::Unknown => ("unknown", None, None, None),
    };
    Ok(json!({
        "status": status,
        "axiom": axiom,
        "verdict": verdict_val,
        "certificate": certificate,
        "counterexample": counterexample,
        "smt2": report.smt2,
        "lean4": report.lean4,
    }))
}

pub(crate) fn handle_prime_decompose(args: &Value) -> Result<Value, String> {
    let pid = parse_pos_pid_field(args, "pid")?;
    let include_asymptotic = args
        .get("include_asymptotic")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    prime_decompose_report(&pid, include_asymptotic)
}

pub(crate) fn handle_hunt_prime_frontier(args: &Value) -> Result<Value, String> {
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
    if count > MAX_PRIME_FRONTIER_COUNT {
        return Err(format!(
            "count exceeds MCP limit {MAX_PRIME_FRONTIER_COUNT}"
        ));
    }
    let prove_primes = args
        .get("prove_primes")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let report = core_hunt_prime_frontier(start, count, prove_primes);
    serde_json::to_value(&report).map_err(|e| format!("serialize error: {e}"))
}

pub(crate) fn handle_verify_multiloc_its(args: &Value) -> Result<Value, String> {
    let spec_val = match args.get("spec") {
        Some(Value::String(s)) => {
            serde_json::from_str::<Value>(s).map_err(|e| format!("invalid spec JSON: {e}"))?
        }
        Some(v @ Value::Object(_)) => v.clone(),
        _ => return Err("missing required object/string field 'spec'".to_string()),
    };
    let smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    verify_multiloc_its_report(spec_val, smt2, lean4)
}

pub(crate) fn handle_hoist_hierarchy(args: &Value) -> Result<Value, String> {
    let pid = parse_pos_pid_field(args, "pid")?;
    let nodes = codec_decode(&pid, &Limits::default(), None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    let plan = analyze_hoist_plan(&ir);
    let verified_sound = verify_hoist_soundness(&ir, &plan);
    let hoisted_json: Vec<Value> = plan
        .hoisted
        .iter()
        .map(|hb| {
            json!({
                "source_depth": hb.source_depth,
                "call_path": hb.call_path,
                "local_to_root": hb.local_to_root,
                "trip_law": hb.trip_law,
                "sub_hash": hex16(&hb.sub_hash),
            })
        })
        .collect();
    Ok(json!({
        "pid": pid.to_decimal_string(),
        "depth": ir.depth,
        "has_calls": ir.has_calls,
        "transformed": plan.transformed,
        "verified_sound": verified_sound,
        "hoisted_blocks": plan.hoisted_blocks,
        "fused_blocks": plan.fused_blocks,
        "original_width": plan.original_width,
        "residual_width": plan.residual_width,
        "orig_hash": hex16(&plan.orig_hash),
        "residual_hash": plan.residual_region.ir_hash.to_hex(),
        "hoisted": hoisted_json,
    }))
}
