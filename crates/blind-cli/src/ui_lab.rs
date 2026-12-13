//! Wave 76 Blind Studio v5 HTTP endpoints (`ui_lab.rs`).
//!
//! Serves static Lab & Specimens asset (`ui_lab.js`) and the 6 v2.4.0 Studio JSON endpoints:
//! - `GET  /api/specimens`
//! - `POST /api/macro-pyramid`
//! - `POST /api/query-programs`
//! - `POST /api/genealogy`
//! - `POST /api/inverse-hier`
//! - `POST /api/compile-tipl`

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::build_universal_cts_l0;
use blind_core::tipl_parse::format_tipl_nodes;
use serde_json::{json, Value};

use crate::mcp_v200::handle_prime_atlas_search;
use crate::mcp_v230::handle_inverse_hier;
use crate::mcp_v240::{
    compile_tipl_report, macro_pyramid_report, query_programs_report, trace_genealogy_report,
};

pub(crate) const LAB_JS: &str = include_str!("ui_lab.js");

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

fn pretty_pid(pid_u64: u64, limits: &Limits) -> String {
    decode(&Nat::from_u64(pid_u64), limits, None)
        .map(|nodes| format_tipl_nodes(&nodes))
        .unwrap_or_default()
}

pub(crate) fn api_specimens() -> Result<String, String> {
    let univ = build_universal_cts_l0()?;
    let c = &univ.compiled;
    let specimens = json!([
        {
            "id": "pid_19_call",
            "title": "PID 19 · Depth-1 CALL Fixed Cycle",
            "badge": "L1 -> L0",
            "summary": "Smallest hierarchical CALL program (IdempotentPreGuard L1 -> L0 reduction & period-1 InfiniteCycle fixed point at [0, 0]).",
            "pid": "19",
            "limits": "canonical",
            "stop_var": 0,
            "state": ["0", "0"],
            "tipl_source": pretty_pid(19, &Limits::default()),
            "inverse_mode": "hier",
            "inverse_pairs": [
                [[1, 5], [0, 0]],
                [[3, 7], [0, 0]]
            ]
        },
        {
            "id": "pid_1771_prime",
            "title": "PID 1771 · Irreducible L0 Prime",
            "badge": "PhaseAtlas",
            "summary": "Irreducible 3-variable L0 prime with rich multi-cone PhaseAtlas density decomposition.",
            "pid": "1771",
            "limits": "l0",
            "stop_var": 0,
            "state": ["4", "2", "1"],
            "tipl_source": pretty_pid(1771, &Limits::l0()),
            "inverse_mode": "l0",
            "inverse_pairs": [
                [[4, 2, 1], [1, 5, 0]]
            ]
        },
        {
            "id": "pid_6399_age_tube",
            "title": "PID 6399 · 10^18 Exact Age Tube",
            "badge": "10^18 Spine",
            "summary": "Affine spine leaps 333,333,333,333,333,331 steps in microseconds from [3, 10^18, 0] back to primordial [2, 0, 1].",
            "pid": "6399",
            "limits": "l0",
            "stop_var": 0,
            "state": ["3", "1000000000000000000", "0"],
            "tipl_source": pretty_pid(6399, &Limits::l0()),
            "inverse_mode": "l0",
            "inverse_pairs": [
                [[2, 0, 1], [3, 1, 0]]
            ]
        },
        {
            "id": "pid_260675_mul_call",
            "title": "PID 260675 · Multiplication CALL",
            "badge": "PrimeBodyLift",
            "summary": "Depth-1 CALL multiplication engine (k >= 2 synthesis with null scratch wildcard & StutteringFlatten L1 -> L0).",
            "pid": "260675",
            "limits": "canonical",
            "stop_var": 0,
            "state": ["3", "5", "1", "0"],
            "tipl_source": pretty_pid(260675, &Limits::default()),
            "inverse_mode": "hier",
            "inverse_pairs": [
                [[2, 3, 0, 0], [0, 3, 6, null]],
                [[3, 5, 1, 0], [0, 5, 16, null]],
                [[4, 2, 0, 0], [0, 2, 8, null]]
            ]
        },
        {
            "id": "universal_cts_l0",
            "title": "Universal CTS L0 · 785-bit Record",
            "badge": "785b Universal",
            "summary": "Single fixed guardless L0 Universal Cyclic Tag System (25 states, 52 ops, 38 vars, 0 guards, zero-axiom Lean 4.36.0 proof).",
            "pid": c.pid_dec,
            "pid_bits": c.pid_bits,
            "ops_count": c.ops_count,
            "width": c.width,
            "guard_count": c.guard_count,
            "num_states": univ.program.len(),
            "num_regs": univ.num_regs,
            "limits": "l0",
            "stop_var": c.halt_var,
            "state": ["1", "2", "1"],
            "tipl_source": "# 2^k * x hierarchical CALL demo (editable)\nCALL (0) {\n  (1) -> (2, 3)\n  (2) -> (1)\n  (3) -> (1)\n}",
            "inverse_mode": "hier",
            "inverse_pairs": [
                [[2, 3, 0, 0], [0, 12, null, null]],
                [[3, 5, 0, 0], [0, 40, null, null]],
                [[5, 2, 0, 0], [0, 64, null, null]]
            ]
        }
    ]);
    Ok(json!({
        "ok": true,
        "version": env!("CARGO_PKG_VERSION"),
        "specimens": specimens,
    })
    .to_string())
}

fn stringify_num_field(obj: &mut serde_json::Map<String, Value>, key: &str) {
    if let Some(v) = obj.get_mut(key) {
        if let Value::Number(n) = v {
            *v = Value::String(n.to_string());
        }
    }
}

fn stringify_macro_pyramid_for_js(mut val: Value) -> Value {
    if let Value::Object(ref mut map) = val {
        for k in ["p0", "total_span", "total_scanned", "total_primes"] {
            stringify_num_field(map, k);
        }
        if let Some(Value::Array(ref mut tiles)) = map.get_mut("tiles") {
            for tile in tiles {
                if let Value::Object(ref mut tmap) = tile {
                    for k in ["start_pid", "end_pid", "scanned", "prime_count", "exemplar_prime_pid"] {
                        stringify_num_field(tmap, k);
                    }
                }
            }
        }
    }
    val
}

fn stringify_query_programs_for_js(mut val: Value) -> Value {
    if let Value::Object(ref mut map) = val {
        for k in ["start", "count", "scanned"] {
            stringify_num_field(map, k);
        }
        if let Some(Value::Array(ref mut hits)) = map.get_mut("hits") {
            for hit in hits {
                if let Value::Object(ref mut hmap) = hit {
                    stringify_num_field(hmap, "pid");
                }
            }
        }
    }
    val
}

pub(crate) fn api_macro_pyramid(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(stringify_macro_pyramid_for_js(macro_pyramid_report(&req)?))
}

pub(crate) fn api_query_programs(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(stringify_query_programs_for_js(query_programs_report(&req)?))
}

pub(crate) fn api_genealogy(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(trace_genealogy_report(&req)?)
}

pub(crate) fn api_inverse_hier(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    let mode = req
        .get("mode")
        .and_then(Value::as_str)
        .unwrap_or("hier")
        .trim()
        .to_ascii_lowercase();
    let res = match mode.as_str() {
        "l0" | "flat" | "prime_atlas" => handle_prime_atlas_search(&req)?,
        "hier" | "l1" | "call" => handle_inverse_hier(&req)?,
        other => {
            return Err(format!(
                "unknown inverse synthesis mode {other:?}; expected 'hier' or 'l0'"
            ))
        }
    };
    with_ok_true(res)
}

pub(crate) fn api_compile_tipl(body: &[u8]) -> Result<String, String> {
    let req = parse_body_obj(body)?;
    with_ok_true(compile_tipl_report(&req)?)
}
