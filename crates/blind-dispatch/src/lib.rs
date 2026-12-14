//! Shared zero-float, `wasm32`-clean JSON dispatch and schema layer for Blind.
//!
//! Single source of truth for request parsing, validation, execution, and response
//! serialization across `blind-wasm`, `blind-ffi`, and `blind-cli` (MCP + Studio HTTP).

pub mod hierarchy;
pub mod inverse;
pub mod parse;
pub mod past;
pub mod phase_atlas;
pub mod prime;
pub mod query;
pub mod table;
pub mod universal;

#[cfg(feature = "extended")]
pub mod circuit;
#[cfg(feature = "extended")]
pub mod cone;
#[cfg(feature = "extended")]
pub mod ehrhart;
#[cfg(feature = "extended")]
pub mod verify;

use serde_json::{json, Value};

use crate::hierarchy::{compile_tipl_report, reduce_l1_report, ReduceL1Profile};
use crate::inverse::{inverse_search_hier_report, InverseHierProfile};
use crate::past::{past_age_report, PastAgeProfile};
use crate::phase_atlas::{phase_atlas_classify_report, phase_atlas_report, PhaseAtlasProfile};
use crate::prime::prime_sieve_compact_report;
use crate::query::{query_programs_report, QueryProgramsProfile};
use crate::table::{
    genealogy_report, macro_pyramid_report, table_cell_report, table_window_report,
    GenealogyProfile, MacroPyramidProfile, TableCellProfile, TableWindowProfile,
};
use crate::universal::{
    champion_catalog_report, two_op_decidable_lean4_report, universal_bct_wasm_report,
    universal_cts_wasm_report, universal_rc2cm_lean4_report, universal_rc2cm_wasm_report,
};

/// Version string exported by `blind-wasm` (`env!("CARGO_PKG_VERSION")`).
pub const WASM_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Ordered list of JSON action names supported by [`dispatch_wasm_json`].
pub const SUPPORTED_WASM_ACTIONS: &[&str] = &[
    "health",
    "table_window",
    "table_cell",
    "phase_atlas",
    "phase_atlas_classify",
    "past_age",
    "inverse_hier",
    "reduce_l1",
    "compile_tipl",
    "prime_sieve",
    "macro_pyramid",
    "query_programs",
    "genealogy",
    "universal_cts",
    "universal_bct",
    "universal_rc2cm",
    "universal_rc2cm_lean4",
    "champion_catalog",
    "two_op_decidable_lean4",
];

fn err_str(msg: impl Into<String>) -> String {
    json!({ "ok": false, "error": msg.into() }).to_string()
}

fn ok_report(report: Value) -> String {
    json!({ "ok": true, "report": report }).to_string()
}

fn handle_health() -> Result<Value, String> {
    let target = if cfg!(target_arch = "wasm32") {
        "wasm32-unknown-unknown"
    } else {
        "native"
    };
    Ok(json!({
        "version": WASM_VERSION,
        "target": target,
        "actions": SUPPORTED_WASM_ACTIONS,
    }))
}

/// Dispatch a UTF-8 JSON request `{"action": "...", ...}` for the WASM surface
/// and return UTF-8 JSON `{"ok": true, "report": ...}` or `{"ok": false, "error": "..."}`.
#[must_use]
pub fn dispatch_wasm_json(req_str: &str) -> String {
    let req: Value = match serde_json::from_str(req_str) {
        Ok(v) => v,
        Err(e) => return err_str(format!("invalid JSON: {e}")),
    };
    let Some(obj) = req.as_object() else {
        return err_str("request must be a JSON object");
    };
    let Some(action) = obj.get("action").and_then(Value::as_str) else {
        return err_str("missing required string field 'action'");
    };
    let res = match action {
        "health" => handle_health(),
        "table_window" => table_window_report(&req, TableWindowProfile::wasm()),
        "table_cell" => table_cell_report(&req, TableCellProfile::wasm()),
        "phase_atlas" => phase_atlas_report(&req, PhaseAtlasProfile::CompactRaw),
        "phase_atlas_classify" => phase_atlas_classify_report(&req),
        "past_age" => past_age_report(&req, PastAgeProfile::compact()),
        "inverse_hier" => inverse_search_hier_report(&req, InverseHierProfile::wasm()),
        "reduce_l1" => reduce_l1_report(&req, ReduceL1Profile::Wasm),
        "compile_tipl" => compile_tipl_report(&req, None),
        "prime_sieve" => prime_sieve_compact_report(&req),
        "macro_pyramid" => macro_pyramid_report(&req, MacroPyramidProfile::wasm()),
        "query_programs" => query_programs_report(&req, QueryProgramsProfile::wasm()),
        "genealogy" => genealogy_report(&req, GenealogyProfile::unbounded()),
        "universal_cts" => universal_cts_wasm_report(&req),
        "universal_bct" => universal_bct_wasm_report(&req),
        "universal_rc2cm" => universal_rc2cm_wasm_report(&req),
        "universal_rc2cm_lean4" => universal_rc2cm_lean4_report(&req),
        "champion_catalog" => champion_catalog_report(),
        "two_op_decidable_lean4" => two_op_decidable_lean4_report(),
        other => Err(format!("unknown action {other:?}")),
    };
    match res {
        Ok(report) => ok_report(report),
        Err(msg) => err_str(msg),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse_region_val;
    use blind_codec::Limits;

    #[test]
    fn parse_region_val_rejects_bad_arity_and_overlapping_roles() {
        let bad_src = json!([[[0, 1, 2], [], [3]]]);
        assert!(parse_region_val(&bad_src, None, &Limits::l0()).is_err());

        let empty_src = json!([[[], [], [1]]]);
        assert!(parse_region_val(&empty_src, None, &Limits::l0()).is_err());

        let overlap = json!([[[0], [0], [1]]]);
        assert!(parse_region_val(&overlap, None, &Limits::l0()).is_err());

        let valid = json!([[[0], [1], [2]]]);
        assert!(parse_region_val(&valid, None, &Limits::l0()).is_ok());
    }

    #[test]
    fn profiles_preserve_distinct_schemas() {
        let ffi_win = table_window_report(
            &json!({"p0": "1", "rows": 2, "s0": "1", "cols": 2}),
            TableWindowProfile::ffi(),
        )
        .unwrap();
        assert_eq!(ffi_win["coord"], "godel");
        assert_eq!(ffi_win["mode"], "one_step");
        assert_eq!(ffi_win["horizon"], 1);

        let wasm_cell = table_cell_report(
            &json!({"pid": "7", "s": "6", "limits": "canonical"}),
            TableCellProfile::wasm(),
        )
        .unwrap();
        assert!(wasm_cell["prime_factors"].is_u64());

        let enriched_cell = table_cell_report(
            &json!({"pid": "7", "s": "6", "limits": "canonical"}),
            TableCellProfile::enriched(),
        )
        .unwrap();
        assert!(enriched_cell["prime_factor_count"].is_u64());
        assert!(enriched_cell["prime_factors"].is_array());

        let compact_age = past_age_report(
            &json!({"pid": "6399", "state": ["3", "1000000000000000000", "0"]}),
            PastAgeProfile::compact(),
        )
        .unwrap();
        assert!(compact_age.get("pid").is_none());
        assert_eq!(compact_age["kind"], "ExactFinite");

        let detailed_age = past_age_report(
            &json!({"pid": "6399", "state": ["3", "1000000000000000000", "0"]}),
            PastAgeProfile::detailed(),
        )
        .unwrap();
        assert_eq!(detailed_age["pid"], "6399");
        assert_eq!(detailed_age["kind"], "ExactFinite");

        let ffi_pyr = macro_pyramid_report(
            &json!({"p0": 1, "total_span": 100, "num_tiles": 2}),
            MacroPyramidProfile::ffi(),
        )
        .unwrap();
        assert!(ffi_pyr["total_scanned"].is_u64());

        let studio_pyr = macro_pyramid_report(
            &json!({"p0": 1, "total_span": 100, "num_tiles": 2}),
            MacroPyramidProfile::studio(),
        )
        .unwrap();
        assert_eq!(studio_pyr["total_scanned"], "100");
    }

    #[cfg(feature = "extended")]
    #[test]
    fn extended_dispatch_smoke() {
        let bb = crate::verify::decide_bb_tm_report(
            &json!({"tm_str": "1RB1LB_1LA1RH", "max_steps": 1000, "emit_lean4": false}),
            Some(5_000_000),
        )
        .unwrap();
        assert_eq!(bb["status"], "halted");

        let ehr = crate::ehrhart::ehrhart_hrep_report(
            &json!({"birkhoff_n": 2}),
            crate::ehrhart::EhrhartProfile::mcp(),
        )
        .unwrap();
        assert_eq!(ehr["reciprocity_ok"], true);

        let gf2 = crate::circuit::certify_gf2_circuit_report(&json!({
            "preset": "aes_mixcolumns_92",
            "emit_lean4": false,
        }))
        .unwrap();
        assert_eq!(gf2["verified"], true);

        let cone = crate::cone::cone_path_is_feasible_report(&json!({
            "dim": 2,
            "path": [[[1, -1], "gt"]],
        }))
        .unwrap();
        assert_eq!(cone, true);
    }
}
