//! Verification, synthesis, and polytope MCP tools (8 tools) delegating to `blind-dispatch`:
//! - `blind_verify_qdq_int8`
//! - `blind_decide_skolem`
//! - `blind_synthesize_mcm_shl`
//! - `blind_synthesize_gf2_xor`
//! - `blind_certify_gf2_circuit`
//! - `blind_ehrhart_hrep`
//! - `blind_verify_multiloc_its`
//! - `blind_decide_bb_tm`

use blind_dispatch::circuit::{
    certify_gf2_circuit_report, synthesize_gf2_xor_v2_json, synthesize_mcm_shl_v2_report,
    Gf2V2Profile,
};
use blind_dispatch::ehrhart::{ehrhart_hrep_report, EhrhartProfile};
use blind_dispatch::verify::{
    decide_bb_tm_report, decide_skolem_lrs_report, verify_multiloc_its_report,
    verify_qdq_int8_report,
};
use serde_json::{json, Value};

const DEFAULT_QDQ_MAX_SPLITS: usize = 256;
const MAX_BB_STEPS: u64 = 5_000_000;

pub(crate) fn verify_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_verify_qdq_int8",
            "description": "Zero-float exact verification of signed INT8 QDQ multi-layer neural networks (IBP + symbolic linear relaxation + FBBT + branch-and-bound) with optional pure QF_LIA SMT-LIB2 export.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "input_bounds": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "items": { "type": "integer" },
                            "minItems": 2,
                            "maxItems": 2
                        }
                    },
                    "layers": { "type": "array", "items": { "type": "object" } },
                    "network": { "type": "object", "description": "Optional nested {input_bounds, layers} object" },
                    "unsafe_property": { "type": "object", "description": "{clauses: [{coeffs, rhs}]}" },
                    "clauses": { "type": "array", "items": { "type": "object" } },
                    "spec": { "type": "object", "description": "Optional nested full QDQ specification object" },
                    "max_splits": { "type": "integer", "minimum": 1, "default": 256 },
                    "smt2": { "type": "boolean", "default": false },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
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
            "name": "blind_synthesize_mcm_shl",
            "description": "Synthesize and independently verify an exact/Hcub Multiple Constant Multiplication (MCM) shift-add/sub Straight-Line Program (0-cost SHL, 1-cost ADD/SUB).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "targets": { "type": "array", "items": { "type": "integer" } },
                    "max_shift": { "type": "integer", "minimum": 0, "maximum": 61, "default": 12 },
                    "max_ops": { "type": "integer", "minimum": 0 },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["targets"]
            }
        }),
        json!({
            "name": "blind_synthesize_gf2_xor",
            "description": "Synthesize and independently verify a GF(2) linear-layer XOR Straight-Line Program (cols <= 128, depth bound, optional Lean 4.36.0 equivalence proof).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "matrix": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "items": { "type": "integer", "minimum": 0, "maximum": 1 }
                        }
                    },
                    "exact_limit": { "type": "integer", "minimum": 0 },
                    "max_depth": { "type": "integer", "minimum": 0 },
                    "num_trials": { "type": "integer", "minimum": 1 },
                    "lean4": { "type": "boolean", "default": false }
                },
                "required": ["matrix"]
            }
        }),
        json!({
            "name": "blind_certify_gf2_circuit",
            "description": "Independently verify any external GF(2) XOR Straight-Line Program (cols <= 128) against a target binary matrix and optionally emit a standalone zero-axiom Lean 4.36.0 proof (supports preset='aes_mixcolumns_92').",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "preset": { "type": "string", "enum": ["aes_mixcolumns_92"] },
                    "matrix_rows": { "type": "array", "description": "Row bitmasks (int/decimal/0x hex) or 0/1 bit arrays" },
                    "cols": { "type": "integer", "minimum": 1, "maximum": 128 },
                    "ops": { "type": "array", "description": "List of [lhs, rhs] XOR gate wire pairs" },
                    "outputs": { "type": "array", "items": { "type": "integer", "minimum": 0 } },
                    "emit_lean4": { "type": "boolean", "default": true }
                }
            }
        }),
        json!({
            "name": "blind_ehrhart_hrep",
            "description": "Exact zero-float H-representation Ehrhart polynomial/quasi-polynomial engine (raw A*x<=b / E*x=eq_b, Normaliz .in string, Birkhoff B_n, or Magic Square M_n) with Ehrhart-Macdonald reciprocity verification and optional evaluation at r.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "a": { "type": "array", "items": { "type": "array" } },
                    "b": { "type": "array" },
                    "eq_a": { "type": "array", "items": { "type": "array" } },
                    "eq_b": { "type": "array" },
                    "normaliz_in": { "type": "string" },
                    "birkhoff_n": { "type": "integer", "minimum": 1, "maximum": 6 },
                    "magic_n": { "type": "integer", "minimum": 1, "maximum": 5 },
                    "eval_r": { "type": "string", "description": "Optional nonnegative integer dilation r (integer or decimal string)" }
                }
            }
        }),
        json!({
            "name": "blind_verify_multiloc_its",
            "description": "Verify a multi-location CFG Integer Transition System (MultiLocIts) for Safety or Termination using zero-float PerLocOctagon, PerLocFarkasPolyhedron, PerLocModular, PerLocRanking, or FinitePathTermination engines with optional SMT-LIB2 (LIA) and Lean 4.36.0 proofs.",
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
        json!({
            "name": "blind_decide_bb_tm",
            "description": "Decide a standard bbchallenge Turing machine via exact simulation, PeriodicCycler, TranslatedCycler, or Closed Tape Language (CTL), emitting standalone zero-axiom Lean 4.36.0 proofs directly over tmStep.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "tm_str": { "type": "string", "description": "Standard bbchallenge TM string (e.g. '1RB1LB_1LA1RH')" },
                    "max_steps": { "type": "integer", "minimum": 0, "maximum": 5000000, "default": 10000 },
                    "emit_lean4": { "type": "boolean", "default": true }
                },
                "required": ["tm_str"]
            }
        }),
    ]
}

pub(crate) fn handle_verify_qdq_int8(args: &Value) -> Result<Value, String> {
    verify_qdq_int8_report(args, DEFAULT_QDQ_MAX_SPLITS)
}

pub(crate) fn handle_decide_skolem(args: &Value) -> Result<Value, String> {
    decide_skolem_lrs_report(args)
}

pub(crate) fn handle_synthesize_mcm_shl(args: &Value) -> Result<Value, String> {
    synthesize_mcm_shl_v2_report(args)
}

pub(crate) fn handle_synthesize_gf2_xor_raw(args: &Value) -> Result<String, String> {
    synthesize_gf2_xor_v2_json(args, Gf2V2Profile::standard())
}

pub(crate) fn handle_certify_gf2_circuit(args: &Value) -> Result<Value, String> {
    certify_gf2_circuit_report(args)
}

pub(crate) fn handle_ehrhart_hrep(args: &Value) -> Result<Value, String> {
    ehrhart_hrep_report(args, EhrhartProfile::mcp())
}

pub(crate) fn handle_verify_multiloc_its(args: &Value) -> Result<Value, String> {
    verify_multiloc_its_report(args)
}

pub(crate) fn handle_decide_bb_tm(args: &Value) -> Result<Value, String> {
    decide_bb_tm_report(args, Some(MAX_BB_STEPS))
}
