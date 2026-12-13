//! Exact zero-float H-representation Ehrhart polynomial & quasi-polynomial JSON dispatch.

use blind_bigint::Nat;
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, HPolytope,
};
use serde_json::{json, Value};

use crate::parse::{parse_signed_mat_val, parse_signed_vec_val};

/// Bounds profile for `ehrhart_hrep_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EhrhartProfile {
    pub max_birkhoff_n: Option<u64>,
    pub max_magic_n: Option<u64>,
}

impl EhrhartProfile {
    /// FFI profile (no upper cap on `birkhoff_n` / `magic_n`).
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            max_birkhoff_n: None,
            max_magic_n: None,
        }
    }

    /// MCP / Studio profile (`birkhoff_n` in `1..=6`, `magic_n` in `1..=5`).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            max_birkhoff_n: Some(6),
            max_magic_n: Some(5),
        }
    }
}

/// Compute exact H-representation Ehrhart polynomial / quasi-polynomial and reciprocity check.
pub fn ehrhart_hrep_report(req: &Value, profile: EhrhartProfile) -> Result<Value, String> {
    let non_null = |k: &str| req.get(k).is_some_and(|v| !v.is_null());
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

    let eval_nat = match req.get("eval_r") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => {
            Some(Nat::from_decimal_str(s.trim()).map_err(|e| format!("invalid eval_r: {e}"))?)
        }
        Some(Value::Number(n)) => {
            Some(Nat::from_u64(n.as_u64().ok_or_else(|| {
                "eval_r must be a nonnegative integer".to_string()
            })?))
        }
        _ => return Err("eval_r must be a nonnegative integer or decimal string".to_string()),
    };

    let hpoly = if has_birk {
        let n = req
            .get("birkhoff_n")
            .and_then(Value::as_u64)
            .filter(|&v| v >= 1)
            .ok_or_else(|| "birkhoff_n must be >= 1".to_string())?;
        if let Some(cap) = profile.max_birkhoff_n {
            if n > cap {
                return Err(format!("birkhoff_n must be an integer in 1..={cap}"));
            }
        }
        birkhoff_polytope(n as usize)
    } else if has_magic {
        let n = req
            .get("magic_n")
            .and_then(Value::as_u64)
            .filter(|&v| v >= 1)
            .ok_or_else(|| "magic_n must be >= 1".to_string())?;
        if let Some(cap) = profile.max_magic_n {
            if n > cap {
                return Err(format!("magic_n must be an integer in 1..={cap}"));
            }
        }
        magic_square_polytope(n as usize)
    } else if has_norm {
        let src = req
            .get("normaliz_in")
            .and_then(Value::as_str)
            .ok_or_else(|| "normaliz_in must be a string".to_string())?;
        parse_normaliz(src)?
    } else {
        let ineq_a = match req.get("a").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_mat_val(v, "a")?,
            None => Vec::new(),
        };
        let ineq_b = match req.get("b").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_vec_val(v, "b")?,
            None => Vec::new(),
        };
        let eq_a = match req.get("eq_a").filter(|v| !v.is_null()) {
            Some(v) => parse_signed_mat_val(v, "eq_a")?,
            None => Vec::new(),
        };
        let eq_b = match req.get("eq_b").filter(|v| !v.is_null()) {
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
