//! Verification MCP tools (2 tools) delegating to `blind-dispatch`:
//! - `blind_decide_skolem`
//! - `blind_verify_multiloc_its`

use blind_dispatch::verify::{decide_skolem_lrs_report, verify_multiloc_its_report};
use serde_json::{json, Value};

pub(crate) fn verify_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_decide_skolem",
            "description": "Certified zero-float Skolem & Positivity decision procedure for signed integer Linear Recurrence Sequences (orders 1..=12) with independent micro-verification and optional pure-LIA SMT-LIB2 certificate.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "coeffs": { "type": "array", "items": { "type": "integer" }, "minItems": 1, "maxItems": 12 },
                    "init": { "type": "array", "items": { "type": "integer" }, "minItems": 1, "maxItems": 12 },
                    "horizon": { "type": "integer", "minimum": 0 },
                    "smt2": { "type": "boolean", "default": false }
                },
                "required": ["coeffs", "init"]
            }
        }),
        json!({
            "name": "blind_verify_multiloc_its",
            "description": "Verify a multi-location CFG Integer Transition System (MultiLocIts) for Safety or Termination using zero-float PerLocOctagon, PerLocFarkasPolyhedron, PerLocModular, PerLocRanking, or FinitePathTermination engines with optional SMT-LIB2 (LIA) and Lean 4.37.0 proofs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "spec": { "type": "object", "description": "MultiLocSpec JSON ({its, mode}) or flat multi-loc ITS object" },
                    "smt2": { "type": "boolean", "default": false },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["spec"]
            }
        }),
    ]
}

pub(crate) fn handle_decide_skolem(args: &Value) -> Result<Value, String> {
    decide_skolem_lrs_report(args)
}

pub(crate) fn handle_verify_multiloc_its(args: &Value) -> Result<Value, String> {
    verify_multiloc_its_report(args)
}
