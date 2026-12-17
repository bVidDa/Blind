//! Grand Table window, cell inspection, macro pyramid, and genealogy JSON dispatch.

use blind_bigint::Nat;
use blind_table::{
    inspect_table_cell, render_macro_pyramid, render_table_window, trace_genealogy, GenealogyQuery,
    MacroPyramidQuery, TableCellQuery, TableMode, TableWindowQuery, DEFAULT_SAMPLE_PER_TILE,
    MAX_GENEALOGY_FUTURE_STEPS, MAX_GENEALOGY_PAST_DEPTH, MAX_GENEALOGY_PAST_NODES,
    MAX_PYRAMID_TILES,
};
use serde_json::{json, Value};

use crate::parse::{
    extract_prime_factor_pids, parse_decimal_field, parse_nat_vec, parse_pid_val,
    parse_table_coord, parse_table_limits, parse_table_mode, parse_u64_bounded, parse_u64_field,
    parse_usize_field, IntEncoding,
};
pub use crate::parse::{table_coord_label, table_limits_label};

/// Output schema format for `table_window` and `table_cell`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableOutputFormat {
    /// Direct `serde_json::to_value` of the `blind-table` struct (WASM schema).
    RawSerde,
    /// Enriched report echoing lowercase `coord`/`limits`, `horizon`, `morton_width`,
    /// and (for cell) `prime_factor_count` + `prime_factors: Vec<String>` (FFI/MCP/Studio).
    Enriched,
}

/// Profile controlling defaults, bounds, and output schema for `table_window_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TableWindowProfile {
    pub format: TableOutputFormat,
    pub default_rows: usize,
    pub default_cols: usize,
    pub default_mode: &'static str,
    pub default_horizon: u64,
    pub max_dim: Option<usize>,
}

impl TableWindowProfile {
    /// WASM profile (`RawSerde`, `rows=16`, `cols=32`, `mode=fate`, `horizon=10`, no dim cap).
    #[must_use]
    pub const fn wasm() -> Self {
        Self {
            format: TableOutputFormat::RawSerde,
            default_rows: 16,
            default_cols: 32,
            default_mode: "fate",
            default_horizon: 10,
            max_dim: None,
        }
    }

    /// FFI profile (`Enriched`, `rows=64`, `cols=64`, `mode=one_step`, `horizon=1`, no dim cap).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            format: TableOutputFormat::Enriched,
            default_rows: 64,
            default_cols: 64,
            default_mode: "one_step",
            default_horizon: 1,
            max_dim: None,
        }
    }

    /// MCP / Studio profile (`Enriched`, `rows=64`, `cols=64`, `mode=one_step`, `horizon=1`, `max_dim=512`).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            format: TableOutputFormat::Enriched,
            default_rows: 64,
            default_cols: 64,
            default_mode: "one_step",
            default_horizon: 1,
            max_dim: Some(512),
        }
    }
}

/// Parsed Grand Table window query plus echoed metadata fields.
#[derive(Debug, Clone)]
pub struct ParsedTableWindow {
    pub query: TableWindowQuery,
    pub mode_name: &'static str,
    pub horizon: u64,
    pub morton_width: usize,
}

/// Parse a Grand Table window JSON object into a [`ParsedTableWindow`].
///
/// Reused by both [`table_window_report`] and FFI `blind_render_table_window_b64_json`.
pub fn parse_table_window_request(
    req: &Value,
    profile: TableWindowProfile,
) -> Result<ParsedTableWindow, String> {
    let p0 = parse_decimal_field(req.get("p0"), "1", "p0")?;
    let s0 = parse_decimal_field(req.get("s0"), "1", "s0")?;
    let rows = req
        .get("rows")
        .and_then(Value::as_u64)
        .map_or(profile.default_rows, |v| v as usize);
    let cols = req
        .get("cols")
        .and_then(Value::as_u64)
        .map_or(profile.default_cols, |v| v as usize);
    if let Some(max_dim) = profile.max_dim {
        if rows == 0 || rows > max_dim || cols == 0 || cols > max_dim {
            return Err(format!(
                "rows and cols must be in 1..={max_dim} (got {rows}x{cols})"
            ));
        }
    }
    let coord = parse_table_coord(req.get("coord"))?;
    let horizon = match req.get("horizon") {
        None | Some(Value::Null) => profile.default_horizon,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "horizon must be a nonnegative integer fitting in u64".to_string())?,
    };
    let (mode, mode_name) = parse_table_mode(req.get("mode"), profile.default_mode, horizon)?;
    let limits = parse_table_limits(req.get("limits"))?;
    let prime_only = req
        .get("prime_only")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let morton_width = req.get("morton_width").and_then(Value::as_u64).unwrap_or(4) as usize;
    let fate_max_steps = req
        .get("fate_max_steps")
        .and_then(Value::as_u64)
        .map(|v| v.min(u64::from(u32::MAX)) as u32);

    Ok(ParsedTableWindow {
        query: TableWindowQuery {
            p0,
            rows,
            s0,
            cols,
            coord,
            mode,
            limits,
            prime_only,
            fate_max_steps,
        },
        mode_name,
        horizon,
        morton_width,
    })
}

/// Render an exact 2D window of La Gran Tabla according to `profile`.
pub fn table_window_report(req: &Value, profile: TableWindowProfile) -> Result<Value, String> {
    let parsed = parse_table_window_request(req, profile)?;
    let p0 = parsed.query.p0.clone();
    let s0 = parsed.query.s0.clone();
    let prime_only = parsed.query.prime_only;
    let res = render_table_window(&parsed.query)?;
    match profile.format {
        TableOutputFormat::RawSerde => {
            serde_json::to_value(&res).map_err(|e| format!("serialize failed: {e}"))
        }
        TableOutputFormat::Enriched => Ok(json!({
            "p0": p0,
            "s0": s0,
            "rows": res.rows,
            "cols": res.cols,
            "coord": table_coord_label(res.coord),
            "mode": parsed.mode_name,
            "horizon": parsed.horizon,
            "limits": table_limits_label(res.limits),
            "prime_only": prime_only,
            "morton_width": parsed.morton_width,
            "pids": res.pids,
            "codes": res.codes,
            "magnitudes": res.magnitudes,
            "stats": res.stats,
        })),
    }
}

/// Profile controlling defaults and output schema for `table_cell_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TableCellProfile {
    pub format: TableOutputFormat,
    pub default_mode: &'static str,
    pub default_horizon: u64,
    /// When `true` and `mode` is omitted, a `horizon != 1` selects `TableMode::Horizon(horizon)`.
    pub infer_horizon_mode: bool,
}

impl TableCellProfile {
    /// WASM profile (`RawSerde`, `mode=fate`, `horizon=10`, preserves `prime_factors: usize`).
    #[must_use]
    pub const fn wasm() -> Self {
        Self {
            format: TableOutputFormat::RawSerde,
            default_mode: "fate",
            default_horizon: 10,
            infer_horizon_mode: false,
        }
    }

    /// FFI / MCP / Studio profile (`Enriched`, `mode=one_step`, `horizon=1`,
    /// `prime_factor_count` + `prime_factors: Vec<String>`).
    #[must_use]
    pub const fn enriched() -> Self {
        Self {
            format: TableOutputFormat::Enriched,
            default_mode: "one_step",
            default_horizon: 1,
            infer_horizon_mode: true,
        }
    }
}

/// Inspect a single cell `(pid, s)` of La Gran Tabla according to `profile`.
pub fn table_cell_report(req: &Value, profile: TableCellProfile) -> Result<Value, String> {
    let pid = parse_decimal_field(req.get("pid"), "1", "pid")?;
    let s = parse_decimal_field(req.get("s"), "1", "s")?;
    let coord = parse_table_coord(req.get("coord"))?;
    let horizon = match req.get("horizon") {
        None | Some(Value::Null) => profile.default_horizon,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "horizon must be a nonnegative integer fitting in u64".to_string())?,
    };
    let mode = if req.get("mode").is_some_and(|v| !v.is_null()) {
        parse_table_mode(req.get("mode"), profile.default_mode, horizon)?.0
    } else if profile.infer_horizon_mode && horizon != 1 {
        TableMode::Horizon(horizon)
    } else {
        parse_table_mode(None, profile.default_mode, horizon)?.0
    };
    let limits = parse_table_limits(req.get("limits"))?;
    let morton_width = req.get("morton_width").and_then(Value::as_u64).unwrap_or(4) as usize;
    let fate_max_steps = req
        .get("fate_max_steps")
        .and_then(Value::as_u64)
        .map(|v| v.min(u64::from(u32::MAX)) as u32);

    let query = TableCellQuery {
        pid,
        s,
        coord,
        mode,
        limits,
        fate_max_steps,
    };
    let detail = inspect_table_cell(&query)?;
    match profile.format {
        TableOutputFormat::RawSerde => {
            serde_json::to_value(&detail).map_err(|e| format!("serialize failed: {e}"))
        }
        TableOutputFormat::Enriched => {
            let factor_pids = extract_prime_factor_pids(&detail.pid, limits);
            Ok(json!({
                "pid": detail.pid,
                "s": detail.s,
                "coord": table_coord_label(detail.coord),
                "horizon": horizon,
                "limits": table_limits_label(limits),
                "morton_width": morton_width,
                "tree_repr": detail.tree_repr,
                "width": detail.width,
                "ops_count": detail.ops_count,
                "is_prime": detail.is_prime,
                "prime_factor_count": detail.prime_factors,
                "prime_factors": factor_pids,
                "state_in": detail.state_in,
                "state_out": detail.state_out,
                "delta": detail.delta,
                "multiplier_num": detail.multiplier_num,
                "multiplier_den": detail.multiplier_den,
                "is_identity": detail.is_identity,
                "fate": detail.fate,
                "fate_detail": detail.fate_detail,
                "next_s_preview": detail.next_s_preview,
                "in_degree_kind": detail.in_degree_kind,
                "in_degree_count": detail.in_degree_count,
                "predecessors_sample": detail.predecessors_sample,
                "row_goe_permille": detail.row_goe_permille,
                "backward_basin_depth": detail.backward_basin_depth,
            }))
        }
    }
}

/// Profile controlling integer encoding, defaults, and bounds for `macro_pyramid_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MacroPyramidProfile {
    pub int_encoding: IntEncoding,
    pub default_num_tiles: usize,
    pub min_span: u64,
    pub max_span: Option<u64>,
    pub max_tiles: Option<usize>,
    pub max_sample_per_tile: Option<usize>,
}

impl MacroPyramidProfile {
    /// WASM profile (decimal strings for JS safety, `default_num_tiles=32`, unbounded).
    #[must_use]
    pub const fn wasm() -> Self {
        Self {
            int_encoding: IntEncoding::DecimalString,
            default_num_tiles: 32,
            min_span: 0,
            max_span: None,
            max_tiles: None,
            max_sample_per_tile: None,
        }
    }

    /// FFI profile (JSON numbers, `default_num_tiles=32`, unbounded).
    #[must_use]
    pub const fn ffi() -> Self {
        Self {
            int_encoding: IntEncoding::JsonNumber,
            default_num_tiles: 32,
            min_span: 0,
            max_span: None,
            max_tiles: None,
            max_sample_per_tile: None,
        }
    }

    /// MCP profile (JSON numbers, `default_num_tiles=16`, capped at 10M span / 512 tiles / 1024 samples).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            int_encoding: IntEncoding::JsonNumber,
            default_num_tiles: 16,
            min_span: 1,
            max_span: Some(10_000_000),
            max_tiles: Some(MAX_PYRAMID_TILES),
            max_sample_per_tile: Some(1024),
        }
    }

    /// Studio HTTP profile (same bounds/defaults as MCP, decimal strings for JS `> 2^53` safety).
    #[must_use]
    pub const fn studio() -> Self {
        Self {
            int_encoding: IntEncoding::DecimalString,
            ..Self::mcp()
        }
    }
}

/// Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`.
pub fn macro_pyramid_report(req: &Value, profile: MacroPyramidProfile) -> Result<Value, String> {
    let p0 = if profile.max_span.is_some() {
        parse_u64_bounded(req, &["p0", "start"], 1, 1, u64::MAX)?
    } else {
        let raw = req.get("p0").or_else(|| req.get("start"));
        let val = parse_u64_field(raw, 1, "p0")?;
        if val == 0 {
            return Err("p0 must be >= 1".to_string());
        }
        val
    };
    let total_span = if let Some(max_span) = profile.max_span {
        parse_u64_bounded(
            req,
            &["total_span", "span"],
            10_000,
            profile.min_span,
            max_span,
        )?
    } else {
        parse_u64_field(
            req.get("total_span").or_else(|| req.get("span")),
            10_000,
            "total_span",
        )?
    };
    let num_tiles = if let Some(max_tiles) = profile.max_tiles {
        parse_u64_bounded(
            req,
            &["num_tiles"],
            profile.default_num_tiles as u64,
            1,
            max_tiles as u64,
        )? as usize
    } else {
        parse_usize_field(req.get("num_tiles"), profile.default_num_tiles, "num_tiles")?
    };
    let sample_per_tile = if let Some(max_sample) = profile.max_sample_per_tile {
        parse_u64_bounded(
            req,
            &["sample_per_tile"],
            DEFAULT_SAMPLE_PER_TILE as u64,
            0,
            max_sample as u64,
        )? as usize
    } else {
        parse_usize_field(
            req.get("sample_per_tile"),
            DEFAULT_SAMPLE_PER_TILE,
            "sample_per_tile",
        )?
    };
    let include_phase_sample = req
        .get("include_phase_sample")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let limits = parse_table_limits(req.get("limits"))?;

    let query = MacroPyramidQuery {
        p0,
        total_span,
        num_tiles,
        sample_per_tile,
        include_phase_sample,
        limits,
    };
    let report = render_macro_pyramid(&query);
    let enc = profile.int_encoding;
    let tiles_json: Vec<Value> = report
        .tiles
        .iter()
        .map(|t| {
            json!({
                "tile_index": t.tile_index,
                "start_pid": enc.encode_u64(t.start_pid),
                "end_pid": enc.encode_u128(t.end_pid),
                "scanned": enc.encode_u64(t.scanned),
                "prime_count": enc.encode_u64(t.prime_count),
                "prime_permille": t.prime_permille,
                "strict_reducible_permille": t.strict_reducible_permille,
                "composite_permille": t.composite_permille,
                "passive_sink_permille": t.passive_sink_permille,
                "const_guard_permille": t.const_guard_permille,
                "zero_test_permille": t.zero_test_permille,
                "phase_sampled": t.phase_sampled,
                "phase_halt_permille": t.phase_halt_permille,
                "phase_mixed_permille": t.phase_mixed_permille,
                "phase_never_permille": t.phase_never_permille,
                "age_tube_count": t.age_tube_count,
                "exemplar_prime_pid": enc.encode_opt_u64(t.exemplar_prime_pid),
            })
        })
        .collect();
    Ok(json!({
        "p0": enc.encode_u64(report.p0),
        "total_span": enc.encode_u64(report.total_span),
        "num_tiles": report.num_tiles,
        "total_scanned": enc.encode_u64(report.total_scanned),
        "total_primes": enc.encode_u64(report.total_primes),
        "elapsed_us": report.elapsed_us,
        "tiles": tiles_json,
    }))
}

/// Profile controlling defaults and caps for `genealogy_report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GenealogyProfile {
    pub default_max_past_nodes: usize,
    pub require_non_empty_state: bool,
    pub max_stop_var: Option<usize>,
    pub max_past_depth: Option<usize>,
    pub min_past_nodes: usize,
    pub max_past_nodes: Option<usize>,
    pub max_future_steps: Option<usize>,
}

impl GenealogyProfile {
    /// WASM / FFI profile (default `max_past_nodes=32`, unbounded).
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            default_max_past_nodes: 32,
            require_non_empty_state: false,
            max_stop_var: None,
            max_past_depth: None,
            min_past_nodes: 0,
            max_past_nodes: None,
            max_future_steps: None,
        }
    }

    /// MCP / Studio profile (non-empty state required, bounded depth/nodes/steps).
    #[must_use]
    pub const fn mcp() -> Self {
        Self {
            default_max_past_nodes: 24,
            require_non_empty_state: true,
            max_stop_var: Some(64),
            max_past_depth: Some(MAX_GENEALOGY_PAST_DEPTH),
            min_past_nodes: 1,
            max_past_nodes: Some(MAX_GENEALOGY_PAST_NODES),
            max_future_steps: Some(MAX_GENEALOGY_FUTURE_STEPS),
        }
    }
}

/// Trace unified causal genealogy for `(pid, state)` according to `profile`.
pub fn genealogy_report(req: &Value, profile: GenealogyProfile) -> Result<Value, String> {
    let pid_v = req
        .get("pid")
        .ok_or_else(|| "missing required field 'pid'".to_string())?;
    let pid = parse_pid_val(pid_v)?.to_decimal_string();
    let st_v = req
        .get("state")
        .ok_or_else(|| "missing required field 'state'".to_string())?;
    let state_nats = parse_nat_vec(st_v, "state")?;
    if profile.require_non_empty_state && state_nats.is_empty() {
        return Err("state must be a nonempty array of nonnegative integers".to_string());
    }
    let state: Vec<String> = state_nats.iter().map(Nat::to_decimal_string).collect();

    let stop_var = if let Some(max_sv) = profile.max_stop_var {
        parse_u64_bounded(req, &["stop_var", "stop_variable"], 0, 0, max_sv as u64)? as usize
    } else {
        let stop_val = req.get("stop_variable").or_else(|| req.get("stop_var"));
        parse_usize_field(stop_val, 0, "stop_variable")?
    };
    let limits = parse_table_limits(req.get("limits"))?;
    let past_depth = if let Some(max_d) = profile.max_past_depth {
        parse_u64_bounded(req, &["past_depth"], 4, 0, max_d as u64)? as usize
    } else {
        parse_usize_field(req.get("past_depth"), 4, "past_depth")?
    };
    let max_past_nodes = if let Some(max_n) = profile.max_past_nodes {
        parse_u64_bounded(
            req,
            &["max_past_nodes"],
            profile.default_max_past_nodes as u64,
            profile.min_past_nodes as u64,
            max_n as u64,
        )? as usize
    } else {
        parse_usize_field(
            req.get("max_past_nodes"),
            profile.default_max_past_nodes,
            "max_past_nodes",
        )?
    };
    let future_steps = if let Some(max_f) = profile.max_future_steps {
        parse_u64_bounded(req, &["future_steps"], 8, 0, max_f as u64)? as usize
    } else {
        parse_usize_field(req.get("future_steps"), 8, "future_steps")?
    };

    let query = GenealogyQuery {
        pid,
        state,
        stop_var,
        limits,
        past_depth,
        max_past_nodes,
        future_steps,
    };
    let report = trace_genealogy(&query)?;
    serde_json::to_value(&report).map_err(|e| format!("serialize failed: {e}"))
}
