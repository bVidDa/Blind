//! Structured L0 program search (`query_programs_l0`) JSON dispatch.

use blind_core::l0::{query_programs_l0, BlindQuerySpec, DEFAULT_QUERY_LIMIT, MAX_QUERY_LIMIT};
use serde_json::{json, Value};

use crate::parse::{
    parse_opt_bool_field, parse_opt_usize_bounded, parse_opt_usize_field, parse_u64_bounded,
    parse_u64_field, parse_usize_field, IntEncoding,
};

/// Profile controlling integer encoding, defaults, and bounds for `query_programs_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QueryProgramsProfile {
    pub int_encoding: IntEncoding,
    pub default_count: u64,
    pub default_prime_only: bool,
    pub max_count: Option<u64>,
    pub min_limit: usize,
    pub max_limit: Option<usize>,
    pub max_width_ops: Option<usize>,
    pub max_stop_var: Option<usize>,
}

impl QueryProgramsProfile {
    /// WASM profile (decimal strings for JS safety, `count=1000`, `prime_only=true`, unbounded).
    #[must_use]
    pub const fn wasm() -> Self {
        Self {
            int_encoding: IntEncoding::DecimalString,
            default_count: 1_000,
            default_prime_only: true,
            max_count: None,
            min_limit: 0,
            max_limit: None,
            max_width_ops: None,
            max_stop_var: None,
        }
    }

    /// FFI profile (JSON numbers, `count=1000`, `prime_only=true`, unbounded).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            int_encoding: IntEncoding::JsonNumber,
            default_count: 1_000,
            default_prime_only: true,
            max_count: None,
            min_limit: 0,
            max_limit: None,
            max_width_ops: None,
            max_stop_var: None,
        }
    }

    /// MCP profile (JSON numbers, `count=10000`, `prime_only=false`, bounded).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            int_encoding: IntEncoding::JsonNumber,
            default_count: 10_000,
            default_prime_only: false,
            max_count: Some(5_000_000),
            min_limit: 1,
            max_limit: Some(MAX_QUERY_LIMIT),
            max_width_ops: Some(64),
            max_stop_var: Some(64),
        }
    }

    /// Studio HTTP profile (same defaults/bounds as MCP, decimal strings for JS safety).
    #[must_use]
    pub const fn studio() -> Self {
        Self {
            int_encoding: IntEncoding::DecimalString,
            ..Self::mcp()
        }
    }
}

/// Structured multi-stage search over L0 PIDs `[start, start + count)`.
pub fn query_programs_report(req: &Value, profile: QueryProgramsProfile) -> Result<Value, String> {
    let start = if profile.max_count.is_some() {
        parse_u64_bounded(req, &["start", "p0"], 1, 1, u64::MAX)?
    } else {
        let val = parse_u64_field(req.get("start").or_else(|| req.get("p0")), 1, "start")?;
        if val == 0 {
            return Err("start must be >= 1".to_string());
        }
        val
    };
    let count = if let Some(max_c) = profile.max_count {
        parse_u64_bounded(req, &["count"], profile.default_count, 0, max_c)?
    } else {
        parse_u64_field(req.get("count"), profile.default_count, "count")?
    };
    let limit = if let Some(max_l) = profile.max_limit {
        parse_u64_bounded(
            req,
            &["limit"],
            DEFAULT_QUERY_LIMIT as u64,
            profile.min_limit as u64,
            max_l as u64,
        )? as usize
    } else {
        parse_usize_field(req.get("limit"), DEFAULT_QUERY_LIMIT, "limit")?
    };
    let stop_var = if let Some(max_sv) = profile.max_stop_var {
        parse_u64_bounded(req, &["stop_var", "stop_variable"], 0, 0, max_sv as u64)? as usize
    } else {
        let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
        parse_usize_field(stop_val, 0, "stop_variable")?
    };

    let opt_dim = |key: &str| -> Result<Option<usize>, String> {
        if let Some(max_d) = profile.max_width_ops {
            parse_opt_usize_bounded(req.get(key), key, max_d)
        } else {
            parse_opt_usize_field(req.get(key), key)
        }
    };

    let spec = BlindQuerySpec {
        start,
        count,
        prime_only: req
            .get("prime_only")
            .and_then(Value::as_bool)
            .unwrap_or(profile.default_prime_only),
        min_width: opt_dim("min_width")?,
        max_width: opt_dim("max_width")?,
        min_ops: opt_dim("min_ops")?,
        max_ops: opt_dim("max_ops")?,
        zero_test_only: req
            .get("zero_test_only")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        monotone_only: req
            .get("monotone_only")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_delta: parse_opt_bool_field(req.get("require_delta"), "require_delta")?,
        require_guard: parse_opt_bool_field(req.get("require_guard"), "require_guard")?,
        require_phase_mixed: req
            .get("require_phase_mixed")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_never_all: req
            .get("require_never_all")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        require_age_tube: req
            .get("require_age_tube")
            .and_then(Value::as_bool)
            .unwrap_or(false),
        stop_var,
        limit,
    };

    let report = query_programs_l0(&spec);
    let enc = profile.int_encoding;
    let hits_json: Vec<Value> = report
        .hits
        .iter()
        .map(|h| {
            json!({
                "pid": enc.encode_u64(h.pid),
                "width": h.width,
                "ops_count": h.ops_count,
                "is_prime": h.is_prime,
                "zero_test_capable": h.zero_test_capable,
                "has_delta": h.has_delta,
                "has_guard": h.has_guard,
                "phase_never_num": h.phase_never_num,
                "phase_never_den": h.phase_never_den,
                "age_tube_sample_age": h.age_tube_sample_age,
            })
        })
        .collect();
    Ok(json!({
        "start": enc.encode_u64(report.start),
        "count": enc.encode_u64(report.count),
        "scanned": enc.encode_u64(report.scanned),
        "matched_total": report.matched_total,
        "elapsed_us": report.elapsed_us,
        "hits": hits_json,
    }))
}
