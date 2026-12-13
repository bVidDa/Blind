//! Homogeneous-cone (`blind-cone`) sign resolution, feasibility, and dead-op pruning JSON dispatch.

use blind_codec::Limits;
use blind_cone::{
    path_is_feasible, query_sign_possibilities, resolve_delta_sign, Branch, DeltaSign,
    PathConstraint, ResolveOptions, DEFAULT_MAX_RAYS,
};
use blind_core::l0::prime_decompose_level3;
use blind_ir::{prune_cone_dead_ops, prune_cone_dead_ops_post_pass1};
use serde_json::{json, Value};
use smallvec::SmallVec;

use crate::parse::{ops_to_json, parse_flat_program_val, parse_i128_vec, parse_limits_val};

/// Owned delta vector for cone path constraints.
pub type DeltaVec = SmallVec<[i128; 16]>;

/// Owned sequence of `(delta, branch)` path constraints.
pub type OwnedPath = Vec<(DeltaVec, Branch)>;

/// Parse a cone [`Branch`] from integer `1|2|3` or string `"lt"|"eq"|"gt"`/`"<"|"="|">"`.
pub fn parse_branch_val(v: &Value) -> Result<Branch, String> {
    if let Some(u) = v.as_u64() {
        let code = u8::try_from(u)
            .map_err(|_| format!("branch must be 1 (LT), 2 (EQ), or 3 (GT), got {u}"))?;
        return Branch::from_u8(code)
            .ok_or_else(|| format!("branch must be 1 (LT), 2 (EQ), or 3 (GT), got {code}"));
    }
    if let Some(s) = v.as_str() {
        return match s {
            "lt" | "LT" | "<" => Ok(Branch::Lt),
            "eq" | "EQ" | "=" | "==" => Ok(Branch::Eq),
            "gt" | "GT" | ">" => Ok(Branch::Gt),
            _ => Err(format!("unsupported branch: {s}")),
        };
    }
    Err("branch must be 1/2/3 or 'lt'/'eq'/'gt'".to_string())
}

/// Parse a JSON array of `[delta, branch]` constraints matching `expected_dim`.
pub fn parse_path_val(v: &Value, expected_dim: usize) -> Result<OwnedPath, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| "path must be an array".to_string())?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| "each path item must be a (delta, branch) pair".to_string())?;
        let d = parse_i128_vec(&pair[0], &format!("path[{i}].delta"))?;
        if d.len() != expected_dim {
            return Err(format!(
                "path constraint {} has dimension {}, expected {}",
                i,
                d.len(),
                expected_dim
            ));
        }
        let b = parse_branch_val(&pair[1])?;
        out.push((d, b));
    }
    Ok(out)
}

fn delta_sign_json(sign: DeltaSign) -> Value {
    match sign {
        DeltaSign::Forced(b) => json!(b as u8),
        DeltaSign::Unforced => Value::Null,
        DeltaSign::InfeasiblePath => json!(0u8),
    }
}

/// Stateless `resolve_delta_sign` over `{delta, path, assume_path_feasible?, max_rays?}`.
pub fn cone_resolve_delta_sign_report(req: &Value) -> Result<Value, String> {
    let dv = req
        .get("delta")
        .ok_or_else(|| "missing required field 'delta'".to_string())?;
    let d = parse_i128_vec(dv, "delta")?;
    let pv = req
        .get("path")
        .ok_or_else(|| "missing required field 'path'".to_string())?;
    let stored = parse_path_val(pv, d.len())?;
    let assume_path_feasible = req
        .get("assume_path_feasible")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let max_rays = req
        .get("max_rays")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_RAYS, |u| u as usize);
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    Ok(delta_sign_json(resolve_delta_sign(&d, &pcs, opts)))
}

/// Batch `resolve_delta_sign_batch` over `{queries, assume_path_feasible?, max_rays?}`.
pub fn cone_resolve_delta_sign_batch_report(req: &Value) -> Result<Value, String> {
    let qarr = req
        .get("queries")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'queries'".to_string())?;
    let assume_path_feasible = req
        .get("assume_path_feasible")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let max_rays = req
        .get("max_rays")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_RAYS, |u| u as usize);
    let mut parsed: Vec<(DeltaVec, OwnedPath)> = Vec::with_capacity(qarr.len());
    for (i, item) in qarr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|a| a.len() == 2)
            .ok_or_else(|| format!("queries[{i}] must be a (delta, path) pair"))?;
        let d = parse_i128_vec(&pair[0], &format!("queries[{i}].delta"))?;
        let p = parse_path_val(&pair[1], d.len())?;
        parsed.push((d, p));
    }
    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();
    let mut results: Vec<Value> = Vec::with_capacity(parsed.len());
    let mut pcs: SmallVec<[PathConstraint<'_>; 32]> = SmallVec::new();
    for (d, p) in &parsed {
        pcs.clear();
        for (v, b) in p {
            pcs.push(PathConstraint::new(v.as_slice(), *b));
        }
        results.push(delta_sign_json(resolve_delta_sign(d, &pcs, opts)));
    }
    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_ns = t0.elapsed().as_nanos() as u64;
    #[cfg(target_arch = "wasm32")]
    let elapsed_ns = 0u64;
    Ok(json!({
        "results": results,
        "elapsed_ns": elapsed_ns,
    }))
}

/// Exact `query_sign_possibilities` over `{delta, path, assume_path_feasible?, max_rays?}`.
pub fn cone_query_sign_possibilities_report(req: &Value) -> Result<Value, String> {
    let dv = req
        .get("delta")
        .ok_or_else(|| "missing required field 'delta'".to_string())?;
    let d = parse_i128_vec(dv, "delta")?;
    let pv = req
        .get("path")
        .ok_or_else(|| "missing required field 'path'".to_string())?;
    let stored = parse_path_val(pv, d.len())?;
    let assume_path_feasible = req
        .get("assume_path_feasible")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let max_rays = req
        .get("max_rays")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_RAYS, |u| u as usize);
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    let opts = ResolveOptions {
        assume_path_feasible,
        max_rays,
    };
    let (lt, eq, gt) = query_sign_possibilities(&d, &pcs, opts).as_tuple();
    Ok(json!([lt, eq, gt]))
}

/// Exact `path_is_feasible` over `{dim, path, max_rays?}`.
pub fn cone_path_is_feasible_report(req: &Value) -> Result<Value, String> {
    let dim = req
        .get("dim")
        .and_then(Value::as_u64)
        .ok_or_else(|| "missing required integer field 'dim'".to_string())? as usize;
    let pv = req
        .get("path")
        .ok_or_else(|| "missing required field 'path'".to_string())?;
    let stored = parse_path_val(pv, dim)?;
    let max_rays = req
        .get("max_rays")
        .and_then(Value::as_u64)
        .map_or(DEFAULT_MAX_RAYS, |u| u as usize);
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = stored
        .iter()
        .map(|(v, b)| PathConstraint::new(v.as_slice(), *b))
        .collect();
    Ok(json!(path_is_feasible(dim, &pcs, max_rays)))
}

/// Exact `N^W`-equivalent homogeneous-cone Pass-1 + Post-Pass-1 dead-op pruning.
///
/// When `include_mcp_fields` is `false`, returns the 6-field FFI schema.
/// When `true`, adds `pid`, `width`, `raw_op_count`, and optional `level3_sieve` (MCP schema).
pub fn cone_prune_dead_ops_report(req: &Value, include_mcp_fields: bool) -> Result<Value, String> {
    let prog = req
        .get("program")
        .or_else(|| req.get("pid"))
        .or_else(|| req.get("ops"))
        .ok_or_else(|| "missing required field 'program'".to_string())?;
    let width_opt = req.get("width").and_then(Value::as_u64).map(|u| u as usize);
    let lim = parse_limits_val(req.get("limits"), Limits::l0())?;
    let (ops, eff_width, pid_str) = parse_flat_program_val(prog, width_opt, &lim)?;
    let rep = prune_cone_dead_ops(&ops, eff_width);
    let post_p1 = prune_cone_dead_ops_post_pass1(&ops, eff_width);
    let forced: Vec<Value> = rep
        .forced_deltas
        .iter()
        .map(|&(pc, r)| json!([pc, [r.can_lt, r.can_eq, r.can_gt]]))
        .collect();

    if include_mcp_fields {
        let include_l3 = req
            .get("include_level3_sieve")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let l3_json = if include_l3 {
            let l3 = prime_decompose_level3(&ops, eff_width);
            json!({
                "level": "Level3Arithmetic",
                "cone_pruned_ops": l3.cone_pruned_ops,
                "cone_prune_complete": l3.cone_prune_complete,
                "forced_delta_count": l3.forced_delta_count,
                "is_irreducible_prime": l3.is_irreducible_prime,
                "factor_count": l3.factorization.factors.len(),
            })
        } else {
            Value::Null
        };
        Ok(json!({
            "pid": pid_str,
            "width": eff_width,
            "raw_op_count": ops.len(),
            "ops": ops_to_json(&rep.ops),
            "dead_op_indices": rep.dead_op_indices,
            "forced_deltas": forced,
            "leaves_explored": rep.leaves_explored,
            "complete": rep.complete,
            "post_pass1_ops": post_p1.map(|xs| ops_to_json(&xs)),
            "level3_sieve": l3_json,
        }))
    } else {
        Ok(json!({
            "ops": ops_to_json(&rep.ops),
            "dead_op_indices": rep.dead_op_indices,
            "forced_deltas": forced,
            "leaves_explored": rep.leaves_explored,
            "complete": rep.complete,
            "post_pass1_ops": post_p1.map(|xs| ops_to_json(&xs)),
        }))
    }
}
