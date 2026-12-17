//! Forest-of-the-Past, cone pruning, age, PhaseAtlas, and hierarchical basin MCP tools (6 tools)
//! delegating to `blind-dispatch`:
//! - `blind_past_forest`
//! - `blind_prune_cone`
//! - `blind_past_ancestor_tree`
//! - `blind_past_age`
//! - `blind_phase_atlas`
//! - `blind_hier_basin_prove`

use blind_dispatch::cone::cone_prune_dead_ops_report;
use blind_dispatch::past::{
    hier_backward_basin_prove_report, past_age_report, past_ancestor_tree_report,
    past_forest_mcp_report, HierBasinProfile, PastAgeProfile, PastTreeProfile,
};
use blind_dispatch::phase_atlas::{phase_atlas_report, PhaseAtlasProfile};
use serde_json::{json, Value};

pub(crate) fn past_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_past_forest",
            "description": "Compute exact Forest-of-the-Past profile (conservative/dissipative, box & exact zero-float GoE density, backward halting basin saturation), optional 1-step concrete pre-image P^{-1}(state), and optional Axiom 18 BackwardBasinSaturation proof with Lean 4 / SMT-LIB2 export.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "width": { "type": "integer", "minimum": 0 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "state": { "type": "array", "description": "Optional target state vector y for exact 1-step pre-image P^{-1}(y)" },
                    "max_preds": { "type": "integer", "minimum": 0, "maximum": 256, "default": 64 },
                    "initial": { "type": "array", "description": "Optional initial state vector x0 for Axiom 18 BackwardBasinSaturation proof" },
                    "lean4": { "type": "boolean", "default": false },
                    "smt2": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_prune_cone",
            "description": "Run exact N^W-equivalent homogeneous-cone Pass-1 and Post-Pass-1 dead-op / dead-branch pruning on a flat L0 PID or op list (with optional Level 3 Prime Sieve summary).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "width": { "type": "integer", "minimum": 0 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "include_level3_sieve": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_past_ancestor_tree",
            "description": "Compute bounded BFS backward ancestor tree P^{-k}(root) for flat L0 or hierarchical CALL programs (uses exact past_ancestor_tree on flat regions and inv_region_concrete on CALL regions, soundly reporting Unknown for depth >= 2).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program` when passing a decimal PID" },
                    "ops": { "type": "array", "description": "Alias for `program` when passing flat L0 ops" },
                    "root": { "type": "array", "description": "Root state vector y in N^W (nonnegative integers or decimal strings)" },
                    "state": { "type": "array", "description": "Alias for `root`" },
                    "max_depth": { "type": "integer", "minimum": 0, "maximum": 16, "default": 4 },
                    "max_nodes": { "type": "integer", "minimum": 0, "maximum": 4096, "default": 256 },
                    "stop_variable": { "type": ["integer", "null"], "minimum": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "l0", "d0", "l1h1_d0", null], "default": "canonical" },
                    "width": { "type": "integer", "minimum": 0 }
                },
                "required": ["root"]
            }
        }),
        json!({
            "name": "blind_past_age",
            "description": "Compute exact backward age sup { k >= 0 : exists x, P^k(x) = state } with 10^18 affine spine acceleration, primordial ancestor, and depth 0..4 CALL support.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program`" },
                    "ops": { "type": "array", "description": "Alias for `program`" },
                    "state": { "type": "array", "description": "Target state vector y in N^W (nonnegative integers or decimal strings)" },
                    "root": { "type": "array", "description": "Alias for `state`" },
                    "limits": { "type": ["string", "null"], "enum": ["l0", "d0", "l1h1_d0", "canonical", "full", null], "default": "l0" },
                    "max_steps": { "type": "integer", "minimum": 1, "maximum": 4096, "default": 64 },
                    "width": { "type": "integer", "minimum": 0 }
                }
            }
        }),
        json!({
            "name": "blind_phase_atlas",
            "description": "Build the global zero-float PhaseAtlas partitioning N^W into exact homogeneous cones with rational asymptotic densities, optional O(1) state classification, and optional Lean 4.37.0 / QF_LIA SMT-LIB2 region proofs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "program": { "description": "Positive decimal PID (string/int) or flat L0 op list [[sources, guards, targets], ...]" },
                    "pid": { "type": "string", "description": "Alias for `program`" },
                    "ops": { "type": "array", "description": "Alias for `program`" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["l0", "d0", "l1h1_d0", "canonical", "full", null], "default": "l0" },
                    "state": { "type": "array", "description": "Optional state vector in N^W to classify in O(1)" },
                    "region_index": { "type": ["integer", "null"], "minimum": 0, "description": "Optional region index for Lean 4 / SMT2 export" },
                    "lean4": { "type": "boolean", "default": false },
                    "smt2": { "type": "boolean", "default": false },
                    "width": { "type": "integer", "minimum": 0 }
                }
            }
        }),
        json!({
            "name": "blind_hier_basin_prove",
            "description": "Prove non-termination for a depth-1 hierarchical CALL program via Hierarchical Axiom 18 (StutteringFlatBasin or DirectCallPreservingBasin) with independent micro-verification and optional zero-axiom Lean 4.37.0 proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID of a depth-1 CALL program" },
                    "program": { "description": "Alias for `pid`" },
                    "initial": { "type": "array", "description": "Initial state vector x0 in N^W" },
                    "input": { "type": "array", "description": "Alias for `initial`" },
                    "stop_variable": { "type": "integer", "minimum": 0, "default": 0 },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "full", "l0", "d0", "l1h1_d0", null], "default": "canonical" },
                    "lean4": { "type": "boolean", "default": false },
                    "theorem_name": { "type": "string", "default": "hier_basin_never_zero" }
                }
            }
        }),
    ]
}

pub(crate) fn handle_past_forest(args: &Value) -> Result<Value, String> {
    past_forest_mcp_report(args)
}

pub(crate) fn handle_prune_cone(args: &Value) -> Result<Value, String> {
    cone_prune_dead_ops_report(args, true)
}

pub(crate) fn handle_past_ancestor_tree(args: &Value) -> Result<Value, String> {
    past_ancestor_tree_report(args, PastTreeProfile::mcp())
}

pub(crate) fn handle_past_age(args: &Value) -> Result<Value, String> {
    past_age_report(args, PastAgeProfile::detailed())
}

pub(crate) fn handle_phase_atlas(args: &Value) -> Result<Value, String> {
    phase_atlas_report(args, PhaseAtlasProfile::DetailedText)
}

pub(crate) fn handle_hier_basin_prove(args: &Value) -> Result<Value, String> {
    hier_backward_basin_prove_report(args, HierBasinProfile::Mcp)
}
