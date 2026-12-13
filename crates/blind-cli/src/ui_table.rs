//! Wave 60B Blind Studio v4 HTTP endpoints (`ui_table.rs`).
//!
//! Serves static Grand Table Atlas assets (`ui_table.js`, `ui_table.css`) and the 4 v2.0.0
//! Studio JSON endpoints:
//! - `POST /api/table-window`
//! - `POST /api/table-cell`
//! - `POST /api/bb-decide`
//! - `POST /api/circuit-certify`

use serde_json::Value;

use crate::mcp_v200::{
    certify_gf2_circuit_report, decide_bb_tm_report, inspect_table_cell_report,
    render_table_window_report,
};
use crate::mcp_v220::past_ancestor_tree_report;

pub(crate) const TABLE_JS: &str = include_str!("ui_table.js");
pub(crate) const TABLE_CSS: &str = include_str!("ui_table.css");

fn parse_body_obj(body: &[u8]) -> Result<Value, String> {
    let val: Value =
        serde_json::from_slice(body).map_err(|e| format!("invalid JSON request body: {e}"))?;
    if !val.is_object() {
        return Err("request body must be a JSON object".to_string());
    }
    Ok(val)
}

fn with_ok_true(mut val: Value) -> Result<String, String> {
    if let Value::Object(ref mut map) = val {
        map.insert("ok".to_string(), Value::Bool(true));
        Ok(val.to_string())
    } else {
        Err("internal error: expected JSON object response".to_string())
    }
}

pub(crate) fn api_table_window(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(render_table_window_report(&req)?)
}

pub(crate) fn api_table_cell(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(inspect_table_cell_report(&req)?)
}

pub(crate) fn api_bb_decide(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(decide_bb_tm_report(&req)?)
}

pub(crate) fn api_circuit_certify(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(certify_gf2_circuit_report(&req)?)
}

pub(crate) fn api_past_tree(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(past_ancestor_tree_report(&req)?)
}
