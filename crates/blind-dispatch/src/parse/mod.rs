//! Shared zero-float JSON parsing, validation, and encoding helpers for `blind-dispatch`.

mod program;
pub use program::*;

use std::fmt::Write as _;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_table::{TableCoord, TableLimitsKind, TableMode};
use serde_json::Value;

/// Controls whether large 64-bit / 128-bit integer fields are emitted as JSON numbers
/// (FFI / MCP) or decimal strings (WASM / Studio JS `> 2^53` safety).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntEncoding {
    /// Emit `u64` fields as JSON numbers (falling back to decimal string if `> u64::MAX`).
    JsonNumber,
    /// Emit 64-bit / 128-bit PIDs and counts as decimal strings.
    DecimalString,
}

impl IntEncoding {
    /// Encode a `u64` according to this profile.
    #[must_use]
    pub fn encode_u64(self, v: u64) -> Value {
        match self {
            Self::JsonNumber => Value::from(v),
            Self::DecimalString => Value::String(v.to_string()),
        }
    }

    /// Encode an `Option<u64>` according to this profile.
    #[must_use]
    pub fn encode_opt_u64(self, v: Option<u64>) -> Value {
        match v {
            None => Value::Null,
            Some(x) => self.encode_u64(x),
        }
    }

    /// Encode a `u128` according to this profile.
    #[must_use]
    pub fn encode_u128(self, v: u128) -> Value {
        match self {
            Self::JsonNumber => u64::try_from(v)
                .map(Value::from)
                .unwrap_or_else(|_| Value::String(v.to_string())),
            Self::DecimalString => Value::String(v.to_string()),
        }
    }
}

/// Parse a raw JSON string and ensure the root value is a JSON object.
pub fn parse_req_object(raw: &str) -> Result<Value, String> {
    let val: Value = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if !val.is_object() {
        return Err("query must be a JSON object".to_string());
    }
    Ok(val)
}

/// Format a 16-byte hash as lowercase 32-character hexadecimal.
#[must_use]
pub fn hex16(bytes: &[u8; 16]) -> String {
    let mut out = String::with_capacity(32);
    for b in bytes {
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Parse an optional `u64` field accepting JSON numbers or decimal strings.
pub fn parse_u64_field(v: Option<&Value>, default_val: u64, name: &str) -> Result<u64, String> {
    match v {
        None | Some(Value::Null) => Ok(default_val),
        Some(Value::Number(n)) => n
            .as_u64()
            .ok_or_else(|| format!("{name} must be a nonnegative u64")),
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .map_err(|e| format!("invalid {name}: {e}")),
        _ => Err(format!(
            "{name} must be a nonnegative integer or decimal string"
        )),
    }
}

/// Parse an optional `u64` field across alias keys and validate `[min, max]`.
pub fn parse_u64_bounded(
    args: &Value,
    keys: &[&str],
    default: u64,
    min: u64,
    max: u64,
) -> Result<u64, String> {
    let raw = keys
        .iter()
        .find_map(|k| args.get(*k))
        .filter(|v| !v.is_null());
    let name = keys[0];
    let val = match raw {
        None => default,
        Some(Value::Number(n)) => n
            .as_u64()
            .ok_or_else(|| format!("{name} must be a nonnegative integer fitting in u64"))?,
        Some(Value::String(s)) => s
            .trim()
            .parse::<u64>()
            .map_err(|_| format!("{name} must be a nonnegative integer fitting in u64"))?,
        Some(_) => {
            return Err(format!(
                "{name} must be a nonnegative integer or decimal string"
            ))
        }
    };
    if val < min || val > max {
        return Err(format!("{name}={val} out of range [{min}, {max}]"));
    }
    Ok(val)
}

/// Parse an optional `usize` field (returning `Ok(None)` for missing or `null`).
pub fn parse_opt_usize_field(v: Option<&Value>, name: &str) -> Result<Option<usize>, String> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => {
            let u = n
                .as_u64()
                .ok_or_else(|| format!("{name} must be a nonnegative integer"))?;
            usize::try_from(u)
                .map(Some)
                .map_err(|_| format!("{name} exceeds usize"))
        }
        _ => Err(format!("{name} must be a nonnegative integer or null")),
    }
}

/// Parse an optional `usize` field and enforce an upper bound.
pub fn parse_opt_usize_bounded(
    v: Option<&Value>,
    name: &str,
    max: usize,
) -> Result<Option<usize>, String> {
    let parsed = parse_opt_usize_field(v, name)?;
    if let Some(val) = parsed {
        if val > max {
            return Err(format!("{name}={val} exceeds maximum {max}"));
        }
    }
    Ok(parsed)
}

/// Parse an optional `usize` field with a default fallback.
pub fn parse_usize_field(
    v: Option<&Value>,
    default_val: usize,
    name: &str,
) -> Result<usize, String> {
    Ok(parse_opt_usize_field(v, name)?.unwrap_or(default_val))
}

/// Parse an optional `bool` field (returning `Ok(None)` for missing or `null`).
pub fn parse_opt_bool_field(v: Option<&Value>, name: &str) -> Result<Option<bool>, String> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Bool(b)) => Ok(Some(*b)),
        _ => Err(format!("{name} must be a boolean or null")),
    }
}

/// Parse a `u128` from a JSON integer, decimal string, or `0x`/`0X`-prefixed hex string.
pub fn parse_u128_val(v: &Value, ctx: &str) -> Result<u128, String> {
    match v {
        Value::Number(n) => n
            .as_u64()
            .map(u128::from)
            .ok_or_else(|| format!("{ctx} must be a nonnegative integer")),
        Value::String(s) => {
            let t = s.trim();
            if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                u128::from_str_radix(hex, 16).map_err(|e| format!("invalid hex {ctx}: {e}"))
            } else {
                t.parse::<u128>()
                    .map_err(|e| format!("invalid decimal {ctx}: {e}"))
            }
        }
        _ => Err(format!("{ctx} must be an integer or numeric string")),
    }
}

/// Parse a nonnegative decimal string field (accepting JSON integer or decimal string).
pub fn parse_decimal_field(
    v: Option<&Value>,
    default_val: &str,
    name: &str,
) -> Result<String, String> {
    match v {
        None | Some(Value::Null) => Ok(default_val.to_string()),
        Some(Value::String(s)) => Ok(s.trim().to_string()),
        Some(Value::Number(n)) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| format!("{name} must be a nonnegative integer or decimal string")),
        _ => Err(format!(
            "{name} must be a nonnegative integer or decimal string"
        )),
    }
}

/// Parse a positive PID (`>= 1`) from a decimal string.
pub fn parse_pos_pid(raw: &str) -> Result<Nat, String> {
    let pid = Nat::from_decimal_str(raw.trim()).map_err(|e| format!("invalid pid: {e}"))?;
    if pid.is_zero() {
        return Err("pid must be >= 1".to_string());
    }
    Ok(pid)
}

/// Parse a positive PID (`>= 1`) from a JSON integer or decimal string.
pub fn parse_pid_val(v: &Value) -> Result<Nat, String> {
    let s = match v {
        Value::String(s) => s.trim().to_string(),
        Value::Number(n) => n
            .as_u64()
            .map(|u| u.to_string())
            .ok_or_else(|| "pid must be a positive integer".to_string())?,
        _ => return Err("pid must be a positive integer or decimal string".to_string()),
    };
    parse_pos_pid(&s)
}

/// Parse a required positive PID field by key from a JSON object.
pub fn parse_pos_pid_field(args: &Value, key: &str) -> Result<Nat, String> {
    let raw = args
        .get(key)
        .ok_or_else(|| format!("missing required field '{key}'"))?;
    parse_pid_val(raw)
}

/// Parse a JSON array of nonnegative integers or decimal strings into `Vec<Nat>`.
pub fn parse_nat_vec(v: &Value, ctx: &str) -> Result<Vec<Nat>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{ctx} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let nat = match item {
            Value::Number(n) => n
                .as_u64()
                .map(Nat::from_u64)
                .ok_or_else(|| format!("{ctx}[{i}] must be a nonnegative integer"))?,
            Value::String(s) => {
                Nat::from_decimal_str(s.trim()).map_err(|e| format!("invalid {ctx}[{i}]: {e}"))?
            }
            _ => {
                return Err(format!(
                    "{ctx}[{i}] must be a nonnegative integer or string"
                ))
            }
        };
        out.push(nat);
    }
    Ok(out)
}

/// Parse a canonical limits label string (`"l0"`, `"l1"`, `"d0"`, `"l1h1_d0"`, or `"canonical"`/`"full"`/`"default"`/`"unlimited"`).
pub fn parse_limits_str(s: &str) -> Result<(Limits, &'static str), String> {
    match s.trim().to_ascii_lowercase().as_str() {
        "l0" => Ok((Limits::l0(), "l0")),
        "l1" => Ok((Limits::l1(), "l1")),
        "d0" => Ok((Limits::d0(), "d0")),
        "l1h1_d0" | "l1h1d0" | "l1_d0" => Ok((Limits::l1h1_d0(), "l1h1_d0")),
        "canonical" | "full" | "default" | "unlimited" => Ok((Limits::default(), "canonical")),
        other => Err(format!(
            "unknown limits {other:?}; expected 'l0', 'l1', 'd0', 'l1h1_d0', or 'canonical'"
        )),
    }
}

/// Return a canonical label for a [`Limits`] value.
#[must_use]
pub fn limits_label(lim: &Limits) -> &'static str {
    if *lim == Limits::l0() {
        "l0"
    } else if *lim == Limits::l1() {
        "l1"
    } else if *lim == Limits::d0() {
        "d0"
    } else if *lim == Limits::l1h1_d0() {
        "l1h1_d0"
    } else if *lim == Limits::default() {
        "canonical"
    } else {
        "custom"
    }
}

/// Parse a JSON `limits` field supporting string presets, `null` (unlimited), or a `Limits` object.
pub fn parse_limits_val(v: Option<&Value>, default_limits: Limits) -> Result<Limits, String> {
    Ok(parse_limits_val_with_label(v, default_limits, true)?.0)
}

/// Parse a JSON `limits` field, returning both the [`Limits`] and its canonical label.
///
/// When `allow_object` is `false`, custom `Limits` objects are rejected (string-only mode).
pub fn parse_limits_val_with_label(
    v: Option<&Value>,
    default_limits: Limits,
    allow_object: bool,
) -> Result<(Limits, &'static str), String> {
    match v {
        None => Ok((default_limits, limits_label(&default_limits))),
        Some(Value::Null) => Ok((Limits::default(), "canonical")),
        Some(Value::String(s)) => parse_limits_str(s),
        Some(Value::Object(map)) if allow_object => {
            let opt_u64 = |k: &str| -> Result<Option<u64>, String> {
                match map.get(k) {
                    None | Some(Value::Null) => Ok(None),
                    Some(x) => x
                        .as_u64()
                        .map(Some)
                        .ok_or_else(|| format!("limits.{k} must be a nonnegative integer")),
                }
            };
            let lim = Limits {
                max_depth: opt_u64("max_depth")?,
                max_deltas: opt_u64("max_deltas")?,
                max_variables: opt_u64("max_variables")?,
                max_children: opt_u64("max_children")?,
            };
            lim.validate().map_err(|e| e.to_string())?;
            let lbl = limits_label(&lim);
            Ok((lim, lbl))
        }
        Some(_) => {
            if allow_object {
                Err("limits must be 'l0', 'l1', 'd0', 'l1h1_d0', 'canonical', a Limits object, or null".into())
            } else {
                Err(
                    "limits must be 'l0', 'l1', 'd0', 'l1h1_d0', 'canonical', 'full', or null"
                        .into(),
                )
            }
        }
    }
}

/// Parse a Grand Table coordinate system (`"godel"` or `"morton"`).
pub fn parse_table_coord(v: Option<&Value>) -> Result<TableCoord, String> {
    let raw = match v {
        None | Some(Value::Null) => "godel",
        Some(Value::String(s)) => s.trim(),
        Some(_) => return Err("coord must be 'godel' or 'morton'".to_string()),
    };
    match raw.to_ascii_lowercase().as_str() {
        "godel" | "gödel" => Ok(TableCoord::Godel),
        "morton" | "zorder" | "z_order" => Ok(TableCoord::Morton),
        other => Err(format!(
            "unknown coord {other:?}; expected 'godel' or 'morton'"
        )),
    }
}

/// Lowercase label for a [`TableCoord`].
#[must_use]
pub fn table_coord_label(c: TableCoord) -> &'static str {
    match c {
        TableCoord::Godel => "godel",
        TableCoord::Morton => "morton",
    }
}

/// Parse a Grand Table limits kind (`"l0"`, `"d0"`, `"l1h1_d0"`, or `"canonical"`), defaulting to `L0`.
pub fn parse_table_limits(v: Option<&Value>) -> Result<TableLimitsKind, String> {
    match v {
        None | Some(Value::Null) => Ok(TableLimitsKind::L0),
        Some(Value::String(s)) => match s.trim().to_ascii_lowercase().as_str() {
            "l0" => Ok(TableLimitsKind::L0),
            "d0" => Ok(TableLimitsKind::D0),
            "l1h1_d0" | "l1h1d0" | "l1_d0" => Ok(TableLimitsKind::L1H1D0),
            "canonical" | "full" | "default" | "unlimited" => Ok(TableLimitsKind::Canonical),
            other => Err(format!(
                "unknown limits {other:?}; expected 'l0', 'd0', 'l1h1_d0', or 'canonical'"
            )),
        },
        Some(obj @ Value::Object(_)) => {
            let lim = parse_limits_val(Some(obj), Limits::l0())?;
            if lim == Limits::l0() {
                Ok(TableLimitsKind::L0)
            } else if lim == Limits::d0() {
                Ok(TableLimitsKind::D0)
            } else if lim == Limits::l1h1_d0() {
                Ok(TableLimitsKind::L1H1D0)
            } else if lim == Limits::default() {
                Ok(TableLimitsKind::Canonical)
            } else {
                Err("table limits must be 'l0', 'd0', 'l1h1_d0', or 'canonical'".to_string())
            }
        }
        Some(_) => Err("limits must be 'l0', 'd0', 'l1h1_d0', or 'canonical'".to_string()),
    }
}

/// Lowercase label for a [`TableLimitsKind`].
#[must_use]
pub fn table_limits_label(k: TableLimitsKind) -> &'static str {
    match k {
        TableLimitsKind::L0 => "l0",
        TableLimitsKind::D0 => "d0",
        TableLimitsKind::L1H1D0 => "l1h1_d0",
        TableLimitsKind::Canonical => "canonical",
    }
}

/// Parse a Grand Table rendering mode (`"one_step"`, `"horizon"`, `"fate"`, `"past"`, `"age"`).
pub fn parse_table_mode(
    mode_v: Option<&Value>,
    default_mode: &str,
    horizon: u64,
) -> Result<(TableMode, &'static str), String> {
    let raw = match mode_v {
        None | Some(Value::Null) => default_mode,
        Some(Value::String(s)) => s.trim(),
        Some(_) => {
            return Err("mode must be 'one_step', 'horizon', 'fate', 'past', or 'age'".to_string())
        }
    };
    match raw.to_ascii_lowercase().as_str() {
        "one_step" | "onestep" | "step" => Ok((TableMode::OneStep, "one_step")),
        "horizon" | "t_step" => Ok((TableMode::Horizon(horizon), "horizon")),
        "fate" => Ok((TableMode::Fate, "fate")),
        "past" | "preimage" | "goe" => Ok((TableMode::Past, "past")),
        "age" | "past_age" => Ok((TableMode::Age, "age")),
        other => Err(format!(
            "unknown mode {other:?}; expected 'one_step', 'horizon', 'fate', 'past', or 'age'"
        )),
    }
}
