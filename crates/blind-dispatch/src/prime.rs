//! Prime PID Sieve decomposition, frontier scanning, and `PrimeAtlas` JSON dispatch.

use blind_bigint::Nat;
use blind_codec::{decode as codec_decode, Limits};
use blind_core::l0::prime_decompose_level3 as core_prime_decompose_level3;
use blind_core::l0::prime_frontier::hunt_prime_frontier as core_hunt_prime_frontier;
use blind_core::l0::simd_census::hunt_frontier_batch_filtered as core_hunt_frontier_batch_filtered;
use blind_ir::{
    asymptotic_conjugacy_l0, classify_prime_sieve_l0, classify_prime_sieve_region, lower_tree,
    prime_factorize_l0, prime_factorize_region, PrimeSieveClass,
};
use blind_store::{hash16_hex, PrimeAtlas};
use serde_json::{json, Value};

use crate::parse::{
    count_region_ops, encode_l0_ops_pid, encode_region_pid, hex16, ops_to_json,
    parse_flat_program_val, parse_limits_str, parse_limits_val, parse_pid_val, parse_pos_pid_field,
    parse_u128_val,
};

fn prime_class_name(cls: PrimeSieveClass) -> &'static str {
    match cls {
        PrimeSieveClass::IrreduciblePrime => "IrreduciblePrime",
        PrimeSieveClass::StrictReducible => "StrictReducible",
        PrimeSieveClass::Composite => "Composite",
        PrimeSieveClass::PassiveSink => "PassiveSink",
        PrimeSieveClass::ConstGuard => "ConstGuard",
    }
}

/// Compact 9-field Prime PID Sieve summary (WASM `prime_sieve` action).
pub fn prime_sieve_compact_report(req: &Value) -> Result<Value, String> {
    let pid_v = req
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let pid = parse_pid_val(pid_v)?;
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let nodes = codec_decode(&pid, &lim, None).map_err(|e| format!("decode failed: {e}"))?;
    let ir = lower_tree(&nodes).map_err(|e| format!("lower failed: {e}"))?;
    if let Some(ops) = ir.flat_ops() {
        let (cls, strict_hash) = classify_prime_sieve_l0(ops, ir.width);
        let fact = prime_factorize_l0(ops, ir.width);
        return Ok(json!({
            "pid": pid.to_decimal_string(),
            "width": ir.width,
            "ops_count": ops.len(),
            "class": prime_class_name(cls),
            "is_irreducible_prime": fact.is_irreducible_prime,
            "strict_hash": hash16_hex(&strict_hash),
            "factor_count": fact.factors.len(),
            "passive_sinks": fact.passive_sinks,
            "const_guards_count": fact.const_guards.len(),
        }));
    }
    let (cls, strict_hash) = classify_prime_sieve_region(&ir);
    let fact = prime_factorize_region(&ir);
    Ok(json!({
        "pid": pid.to_decimal_string(),
        "width": ir.width,
        "ops_count": count_region_ops(&ir),
        "class": prime_class_name(cls),
        "is_irreducible_prime": fact.is_irreducible_prime,
        "strict_hash": hash16_hex(&strict_hash),
        "factor_count": fact.factors.len(),
        "passive_sinks": fact.passive_sinks,
        "const_guards_count": fact.const_guards.len(),
    }))
}

/// Rich 3-level Prime PID Sieve decomposition for a parsed positive `Nat` PID under `limits`
/// (defaults to `Limits::l0()`, keeping L0 output bit-identical).
pub fn prime_decompose_by_pid(
    pid_nat: &Nat,
    include_asymptotic: bool,
    limits: Option<&Limits>,
) -> Result<Value, String> {
    let default_lim = Limits::l0();
    let lim = limits.unwrap_or(&default_lim);
    let nodes = codec_decode(pid_nat, lim, None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
    if let Some(raw_ops) = ir.flat_ops() {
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
        return Ok(json!({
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
        }));
    }

    let fact = prime_factorize_region(&ir);
    let strict_pid = encode_region_pid(&fact.strict.region, lim);
    let strict_ops = fact
        .strict
        .region
        .flat_ops()
        .map_or_else(Vec::new, ops_to_json);
    let factors_json: Vec<Value> = fact
        .factors
        .iter()
        .enumerate()
        .map(|(idx, f)| {
            json!({
                "index": idx,
                "vars": f.orig_vars,
                "op_count": count_region_ops(&f.normal_form.region),
                "strict_hash": hex16(&f.normal_form.strict_hash),
                "canonical_pid": encode_region_pid(&f.normal_form.region, lim),
                "ops": f.normal_form.region.flat_ops().map_or_else(Vec::new, ops_to_json),
            })
        })
        .collect();
    let guards_json: Vec<Value> = fact
        .const_guards
        .iter()
        .map(|&v| json!({ "var": v }))
        .collect();
    Ok(json!({
        "pid": pid_nat.to_decimal_string(),
        "width": ir.width,
        "depth": ir.depth,
        "raw_op_count": count_region_ops(&ir),
        "raw_ops": Vec::<Value>::new(),
        "strict": {
            "strict_hash": hex16(&fact.strict.strict_hash),
            "canonical_pid": strict_pid,
            "op_count": count_region_ops(&fact.strict.region),
            "active_width": fact.strict.active_width,
            "canonical_to_orig": fact.strict.canonical_to_orig,
            "ops": strict_ops,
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
        "asymptotic": Value::Null,
    }))
}

/// Rich 3-level Prime PID Sieve decomposition from JSON `{pid, include_asymptotic?, limits?}` (FFI / MCP / Studio).
pub fn prime_decompose_report(req: &Value) -> Result<Value, String> {
    let pid = parse_pos_pid_field(req, "pid")?;
    let include_asymptotic = req
        .get("include_asymptotic")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    prime_decompose_by_pid(&pid, include_asymptotic, Some(&lim))
}

/// Level 3 Prime Sieve decomposition (Pass-1 cone arithmetic pruning + Level 1+2).
pub fn prime_decompose_level3_report(req: &Value) -> Result<Value, String> {
    let prog = req
        .get("program")
        .or_else(|| req.get("pid"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'program'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ops, eff_width, pid_str) = parse_flat_program_val(prog, width_opt, &lim)?;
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
    Ok(json!({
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
    }))
}

/// Fast exact L0 Prime PID Frontier scanner over `[start, start + count)`.
pub fn hunt_prime_frontier_report(req: &Value, max_count: Option<u64>) -> Result<Value, String> {
    let start = match req.get("start") {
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
    let count = req
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required nonnegative integer field 'count'".to_string())?;
    if let Some(cap) = max_count {
        if count > cap {
            return Err(format!("count exceeds MCP limit {cap}"));
        }
    }
    let prove_primes = req
        .get("prove_primes")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let report = core_hunt_prime_frontier(start, count, prove_primes);
    serde_json::to_value(&report).map_err(|e| format!("serialize error: {e}"))
}

/// Profile controlling output shape and limits for `build_prime_atlas_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimeAtlasProfile {
    pub entry_limit: Option<usize>,
    pub include_hashes: bool,
    pub include_mode: bool,
    pub entries_key: &'static str,
    pub max_count: Option<u64>,
}

impl PrimeAtlasProfile {
    /// FFI profile: all entries, with `strict_hash` & `behavioral_hash`, key `"entries"`, no cap.
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            entry_limit: None,
            include_hashes: true,
            include_mode: false,
            entries_key: "entries",
            max_count: None,
        }
    }

    /// MCP profile: first 50 entries, without hashes, `"mode": "atlas_stats"`, key `"sample_entries"`, max 100k.
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            entry_limit: Some(50),
            include_hashes: false,
            include_mode: true,
            entries_key: "sample_entries",
            max_count: Some(100_000),
        }
    }
}

/// Serialize a [`PrimeAtlas`] to JSON according to `profile`.
#[must_use]
pub fn prime_atlas_to_json(
    atlas: &PrimeAtlas,
    p0: u128,
    count: u64,
    profile: PrimeAtlasProfile,
) -> Value {
    let st = atlas.stats();
    let iter = atlas.entries().iter();
    let entries_json: Vec<Value> = iter
        .take(profile.entry_limit.unwrap_or(usize::MAX))
        .map(|e| {
            if profile.include_hashes {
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
            } else {
                json!({
                    "pid": e.pid_decimal(),
                    "width": e.width,
                    "ops_count": e.ops_count,
                    "is_zero_test_capable": e.is_zero_test_capable,
                    "is_conservative": e.is_conservative,
                    "goe_permille": e.goe_permille,
                    "finite_basin_depth": e.finite_basin_depth,
                    "engine_class": e.engine_class,
                })
            }
        })
        .collect();

    let mut report = json!({
        "p0": p0.to_string(),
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
    });
    if let Value::Object(ref mut map) = report {
        if profile.include_mode {
            map.insert("mode".to_string(), Value::String("atlas_stats".to_string()));
        }
        map.insert(profile.entries_key.to_string(), Value::Array(entries_json));
    }
    report
}

/// Build an exact irreducible `PrimeAtlas` over `[p0, p0 + count)` and serialize per `profile`.
pub fn build_prime_atlas_report(req: &Value, profile: PrimeAtlasProfile) -> Result<Value, String> {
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
    if let Some(cap) = profile.max_count {
        if count > cap {
            return Err(format!("count exceeds MCP limit {cap}"));
        }
    }
    let limits_raw = match req.get("limits") {
        None | Some(Value::Null) => "l0",
        Some(v) => v
            .as_str()
            .ok_or_else(|| "limits must be a string".to_string())?,
    };
    let (_, limits_lbl) = parse_limits_str(limits_raw)?;
    let atlas = PrimeAtlas::build_range(p0, count, limits_lbl);
    Ok(prime_atlas_to_json(&atlas, p0, count, profile))
}

/// Multithreaded SIMD L0 census + frontier hunter with optional `primes_only` filter.
pub fn hunt_frontier_batch_report(req: &Value) -> Result<Value, String> {
    let start = match req.get("start") {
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
    let count = req
        .get("count")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required nonnegative integer field 'count'".to_string())?;
    let max_steps = match req.get("max_steps") {
        None | Some(Value::Null) => 5_000,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "max_steps must be a nonnegative integer".to_string())?,
    };
    let threads = match req.get("threads") {
        None | Some(Value::Null) => 0usize,
        Some(v) => {
            let t = v
                .as_u64()
                .ok_or_else(|| "threads must be a nonnegative integer".to_string())?;
            if t > u32::MAX as u64 {
                return Err("threads must fit in u32".to_string());
            }
            t as usize
        }
    };
    let primes_only = match req.get("primes_only") {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err("primes_only must be a boolean".to_string()),
    };
    let mut probes: Vec<Vec<u64>> = Vec::new();
    if let Some(arr) = req
        .get("probe_inputs")
        .or_else(|| req.get("probes"))
        .filter(|v| !v.is_null())
    {
        let outer = arr
            .as_array()
            .ok_or_else(|| "probe_inputs must be an array of integer arrays".to_string())?;
        for row_v in outer {
            let row = row_v
                .as_array()
                .ok_or_else(|| "probe_inputs entries must be integer arrays".to_string())?
                .iter()
                .map(|x| {
                    x.as_u64()
                        .ok_or_else(|| "probe values must be nonnegative u64 integers".to_string())
                })
                .collect::<Result<Vec<_>, _>>()?;
            probes.push(row);
        }
    }
    let report =
        core_hunt_frontier_batch_filtered(start, count, &probes, max_steps, threads, primes_only);
    serde_json::to_value(&report).map_err(|e| format!("serialize error: {e}"))
}
