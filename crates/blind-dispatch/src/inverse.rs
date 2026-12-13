//! Compositional and hierarchical `CALL`-lift inverse program synthesis JSON dispatch.

use blind_store::{
    inverse_search_hier, inverse_search_primes, inverse_search_primes_batch,
    inverse_search_primes_partial, inverse_search_primes_partial_batch, InversePrimeResult,
    PartialIoPair, PrimeAtlas,
};
use serde_json::{json, Value};

use crate::parse::{
    parse_limits_str, parse_partial_pairs, parse_u128_val, partial_to_exact_pairs, ExactPairs,
};

fn parse_atlas_range(
    req: &Value,
    default_count: u64,
    max_count: Option<u64>,
) -> Result<(u128, u64, &'static str), String> {
    let p0 = match req.get("p0") {
        None | Some(Value::Null) => 1u128,
        Some(v) => parse_u128_val(v, "p0")?,
    };
    let count = match req.get("count") {
        None | Some(Value::Null) => default_count,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "count must be a nonnegative integer fitting in u64".to_string())?,
    };
    PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
    if let Some(cap) = max_count {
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
    Ok((p0, count, limits_lbl))
}

fn inverse_prime_result_json(
    res: InversePrimeResult,
    atlas: &PrimeAtlas,
    include_mode: bool,
) -> Value {
    let mut out = json!({
        "found": res.found,
        "pid": res.pid,
        "kind": res.kind,
        "factor_pids": res.factor_pids,
        "verified_pairs": res.verified_pairs,
        "candidates_checked": res.candidates_checked,
        "atlas_entries": atlas.len(),
        "limits": atlas.limits_kind(),
    });
    if include_mode {
        if let Value::Object(ref mut map) = out {
            map.insert(
                "mode".to_string(),
                Value::String("inverse_search".to_string()),
            );
        }
    }
    out
}

/// Profile for `inverse_search_primes_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InversePrimesProfile {
    pub max_count: Option<u64>,
    pub include_mode: bool,
}

impl InversePrimesProfile {
    /// FFI profile (no count cap, no `"mode"` field).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            max_count: None,
            include_mode: false,
        }
    }

    /// MCP / Studio profile (100k count cap, `"mode": "inverse_search"`).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            max_count: Some(100_000),
            include_mode: true,
        }
    }
}

/// Compositional inverse program synthesis over `PrimeAtlas`.
pub fn inverse_search_primes_report(
    req: &Value,
    profile: InversePrimesProfile,
) -> Result<Value, String> {
    let (p0, count, limits) = parse_atlas_range(req, 10_000, profile.max_count)?;
    let max_compose_depth = req
        .get("max_compose_depth")
        .and_then(Value::as_u64)
        .unwrap_or(2) as usize;
    let pairs_val = req
        .get("pairs")
        .ok_or_else(|| "missing required array field 'pairs'".to_string())?;
    let (pairs, has_wildcard) = parse_partial_pairs(pairs_val, "pairs")?;
    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
    let res = if has_wildcard {
        inverse_search_primes_partial(&atlas, &pairs, max_compose_depth)
    } else {
        let exact = partial_to_exact_pairs(pairs);
        inverse_search_primes(&atlas, &exact, max_compose_depth)
    };
    Ok(inverse_prime_result_json(res, &atlas, profile.include_mode))
}

/// Profile for `inverse_search_primes_batch_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InverseBatchProfile {
    pub wrap_envelope: bool,
    pub max_count: Option<u64>,
    pub max_queries: Option<usize>,
    pub clamp_depth_1_to_3: bool,
}

impl InverseBatchProfile {
    /// FFI profile: bare JSON array response, no caps.
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            wrap_envelope: false,
            max_count: None,
            max_queries: None,
            clamp_depth_1_to_3: false,
        }
    }

    /// MCP profile: wrapped `{p0, count, limits, atlas_entries, query_count, results}` with caps.
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            wrap_envelope: true,
            max_count: Some(100_000),
            max_queries: Some(256),
            clamp_depth_1_to_3: true,
        }
    }
}

/// Ordered batch compositional inverse synthesis sharing one `PrimeAtlas`.
pub fn inverse_search_primes_batch_report(
    req: &Value,
    profile: InverseBatchProfile,
) -> Result<Value, String> {
    let (p0, count, limits) = parse_atlas_range(req, 10_000, profile.max_count)?;
    let raw_depth = req
        .get("max_compose_depth")
        .and_then(Value::as_u64)
        .unwrap_or(2);
    let max_depth = if profile.clamp_depth_1_to_3 {
        raw_depth.clamp(1, 3) as usize
    } else {
        raw_depth as usize
    };
    let queries_arr = req
        .get("queries")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing required array field 'queries'".to_string())?;
    if let Some(max_q) = profile.max_queries {
        if queries_arr.len() > max_q {
            return Err(format!(
                "queries length {} exceeds MCP limit {max_q}",
                queries_arr.len()
            ));
        }
    }

    let mut queries = Vec::with_capacity(queries_arr.len());
    let mut any_wildcard = false;
    for (qi, qv) in queries_arr.iter().enumerate() {
        let (q, wc) = parse_partial_pairs(qv, &format!("queries[{qi}]"))?;
        any_wildcard |= wc;
        queries.push(q);
    }

    if queries.is_empty() {
        return Ok(if profile.wrap_envelope {
            json!({
                "p0": p0.to_string(),
                "count": count,
                "limits": limits,
                "atlas_entries": 0usize,
                "query_count": 0usize,
                "results": [],
            })
        } else {
            Value::Array(Vec::new())
        });
    }

    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
    let results = if any_wildcard {
        inverse_search_primes_partial_batch(&atlas, &queries, max_depth)
    } else {
        let exact: Vec<ExactPairs> = queries.into_iter().map(partial_to_exact_pairs).collect();
        inverse_search_primes_batch(&atlas, &exact, max_depth)
    };
    let rows: Vec<Value> = results
        .into_iter()
        .map(|r| inverse_prime_result_json(r, &atlas, false))
        .collect();

    Ok(if profile.wrap_envelope {
        json!({
            "p0": p0.to_string(),
            "count": count,
            "limits": atlas.limits_kind(),
            "atlas_entries": atlas.len(),
            "query_count": rows.len(),
            "results": rows,
        })
    } else {
        Value::Array(rows)
    })
}

/// Profile for `inverse_search_hier_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InverseHierProfile {
    pub default_count: u64,
    pub max_count: Option<u64>,
    pub max_timer_cap: Option<u64>,
    pub include_atlas_meta: bool,
    pub use_limits_field: bool,
}

impl InverseHierProfile {
    /// WASM profile (`default_count=2048`, no caps, compact 10-field output).
    #[must_use]
    pub const fn wasm() -> Self {
        Self {
            default_count: 2048,
            max_count: None,
            max_timer_cap: None,
            include_atlas_meta: false,
            use_limits_field: false,
        }
    }

    /// FFI profile (`default_count=10000`, no caps, compact 10-field output).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            default_count: 10_000,
            max_count: None,
            max_timer_cap: None,
            include_atlas_meta: false,
            use_limits_field: false,
        }
    }

    /// MCP / Studio profile (`default_count=10000`, 100k count cap, timer clamped `1..=256`,
    /// includes `atlas_entries` and `limits`).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            default_count: 10_000,
            max_count: Some(100_000),
            max_timer_cap: Some(256),
            include_atlas_meta: true,
            use_limits_field: true,
        }
    }
}

/// Hierarchical `CALL`-lift inverse program synthesis over `PrimeAtlas`.
pub fn inverse_search_hier_report(
    req: &Value,
    profile: InverseHierProfile,
) -> Result<Value, String> {
    let (p0, count, limits) = if profile.use_limits_field {
        parse_atlas_range(req, profile.default_count, profile.max_count)?
    } else {
        let p0 = match req.get("p0") {
            None | Some(Value::Null) => 1u128,
            Some(v) => parse_u128_val(v, "p0")?,
        };
        let count = match req.get("count") {
            None | Some(Value::Null) => profile.default_count,
            Some(v) => v
                .as_u64()
                .ok_or_else(|| "count must be a nonnegative u64".to_string())?,
        };
        PrimeAtlas::validate_range(p0, count).map_err(str::to_string)?;
        if let Some(cap) = profile.max_count {
            if count > cap {
                return Err(format!("count exceeds MCP limit {cap}"));
            }
        }
        (p0, count, "l0")
    };

    let raw_timer = req.get("max_timer").and_then(Value::as_u64).unwrap_or(64);
    let max_timer = match profile.max_timer_cap {
        Some(cap) => raw_timer.clamp(1, cap),
        None => raw_timer,
    };
    let allow_guarded = req
        .get("allow_guarded")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let pairs_val = req
        .get("pairs")
        .ok_or_else(|| "missing required array field 'pairs'".to_string())?;
    let (raw_pairs, _) = parse_partial_pairs(pairs_val, "pairs")?;
    let pairs: Vec<PartialIoPair> = raw_pairs
        .into_iter()
        .map(|(input, output)| PartialIoPair { input, output })
        .collect();

    let atlas = PrimeAtlas::build_range_for_inverse(p0, count, limits);
    let res = inverse_search_hier(&atlas, &pairs, max_timer, allow_guarded);
    let mut out = json!({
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
    if profile.include_atlas_meta {
        if let Value::Object(ref mut map) = out {
            map.insert("atlas_entries".to_string(), json!(atlas.len()));
            map.insert("limits".to_string(), json!(atlas.limits_kind()));
        }
    }
    Ok(out)
}
