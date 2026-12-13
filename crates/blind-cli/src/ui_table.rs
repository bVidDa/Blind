//! Blind Studio v4/v4.2 HTTP endpoints (`ui_table.rs`) delegating to `blind-dispatch`.
//!
//! Serves static Grand Table Atlas assets (`ui_table.js`, `ui_table.css`) and Studio endpoints:
//! - `POST /api/table-window`
//! - `POST /api/table-cell`
//! - `POST /api/bb-decide`
//! - `POST /api/circuit-certify`
//! - `POST /api/past_tree`

use blind_dispatch::circuit::certify_gf2_circuit_report;
use blind_dispatch::past::{past_ancestor_tree_report, PastTreeProfile};
use blind_dispatch::table::{
    table_cell_report, table_window_report, TableCellProfile, TableWindowProfile,
};
use blind_dispatch::verify::decide_bb_tm_report;

use crate::ui_common::{parse_body_obj, with_ok_true};

pub(crate) const TABLE_JS: &str = include_str!("ui_table.js");
pub(crate) const TABLE_CSS: &str = include_str!("ui_table.css");
const MAX_BB_STEPS: u64 = 5_000_000;

pub(crate) fn api_table_window(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(table_window_report(&req, TableWindowProfile::mcp())?)
}

pub(crate) fn api_table_cell(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(table_cell_report(&req, TableCellProfile::enriched())?)
}

pub(crate) fn api_bb_decide(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(decide_bb_tm_report(&req, Some(MAX_BB_STEPS))?)
}

pub(crate) fn api_circuit_certify(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(certify_gf2_circuit_report(&req)?)
}

pub(crate) fn api_past_tree(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(past_ancestor_tree_report(&req, PastTreeProfile::mcp())?)
}
