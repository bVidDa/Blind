//! Grand Table atlas, genealogy, and inverse synthesis MCP tools (6 tools) delegating to `blind-dispatch`:
//! - `blind_render_table_window`
//! - `blind_macro_pyramid`
//! - `blind_trace_genealogy`
//! - `blind_prime_atlas_search`
//! - `blind_inverse_search_batch`
//! - `blind_inverse_hier`

use blind_dispatch::inverse::{
    inverse_search_hier_report, inverse_search_primes_batch_report, inverse_search_primes_report,
    InverseBatchProfile, InverseHierProfile, InversePrimesProfile,
};
use blind_dispatch::prime::{build_prime_atlas_report, PrimeAtlasProfile};
use blind_dispatch::table::{
    genealogy_report, macro_pyramid_report, table_window_report, GenealogyProfile,
    MacroPyramidProfile, TableWindowProfile,
};
use serde_json::{json, Value};

pub(crate) fn atlas_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_render_table_window",
            "description": "Render an exact 2D window [p0, p0 + rows) x [s0, s0 + cols) of La Gran Tabla (Godel p-adic or Morton Z-order; 1-step, T-step horizon, or asymptotic Fate G^inf).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID" },
                    "s0": { "type": "string", "default": "1", "description": "Starting arbitrary-precision decimal state s" },
                    "rows": { "type": "integer", "minimum": 1, "maximum": 512, "default": 32 },
                    "cols": { "type": "integer", "minimum": 1, "maximum": 512, "default": 32 },
                    "coord": { "type": "string", "enum": ["godel", "morton"], "default": "godel" },
                    "mode": { "type": "string", "enum": ["one_step", "horizon", "fate", "past", "age"], "default": "one_step" },
                    "horizon": { "type": "integer", "minimum": 1, "maximum": 256, "default": 1 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "prime_only": { "type": "boolean", "default": false },
                    "morton_width": { "type": "integer", "minimum": 1, "maximum": 32, "default": 4 }
                }
            }
        }),
        json!({
            "name": "blind_macro_pyramid",
            "description": "Render a macro-scale Grand Table pyramid (1x -> 10^6x) over L0 PIDs [p0, p0 + total_span) partitioned into 1..=512 tiles with prime-sieve topology, zero-test density, and optional PhaseAtlas/age-tube samples.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": ["string", "integer"], "default": "1", "description": "Starting positive L0 PID" },
                    "total_span": { "type": "integer", "minimum": 1, "maximum": 10000000, "default": 10000 },
                    "span": { "type": "integer", "minimum": 1, "maximum": 10000000, "description": "Alias for total_span" },
                    "num_tiles": { "type": "integer", "minimum": 1, "maximum": 512, "default": 16 },
                    "sample_per_tile": { "type": "integer", "minimum": 0, "maximum": 1024, "default": 64 },
                    "include_phase_sample": { "type": "boolean", "default": false },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" }
                }
            }
        }),
        json!({
            "name": "blind_trace_genealogy",
            "description": "Trace unified causal genealogy for (pid, state): exact backward age (with 10^18 affine spine acceleration), concrete ancestor DAG, global PhaseAtlas densities, formal non-termination status, and forward orbit graph.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": ["string", "integer"], "description": "Positive decimal PID" },
                    "state": { "type": "array", "description": "Target state vector in N^W (nonnegative integers or decimal strings)" },
                    "stop_var": { "type": "integer", "minimum": 0, "default": 0 },
                    "stop_variable": { "type": "integer", "minimum": 0, "description": "Alias for stop_var" },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical", "full"], "default": "l0" },
                    "past_depth": { "type": "integer", "minimum": 0, "maximum": 6, "default": 4 },
                    "max_past_nodes": { "type": "integer", "minimum": 1, "maximum": 48, "default": 24 },
                    "future_steps": { "type": "integer", "minimum": 0, "maximum": 16, "default": 8 }
                },
                "required": ["pid", "state"]
            }
        }),
        json!({
            "name": "blind_prime_atlas_search",
            "description": "Build an irreducible PrimeAtlas over [p0, p0 + count) and optionally perform compositional inverse program synthesis (DirectPrime, TensorProduct, Composition2) matching exact (input, output) state pairs.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "pairs": {
                        "type": "array",
                        "description": "Optional list of [[in_vec], [out_vec]] integer state pairs for inverse synthesis"
                    },
                    "max_compose_depth": { "type": "integer", "minimum": 1, "maximum": 3, "default": 2 }
                }
            }
        }),
        json!({
            "name": "blind_inverse_search_batch",
            "description": "Ordered batch compositional inverse program synthesis sharing one inverse-optimized PrimeAtlas (build_range_for_inverse). Output vectors may include null wildcards for unobserved scratch registers.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "max_compose_depth": { "type": "integer", "minimum": 1, "maximum": 3, "default": 2 },
                    "queries": {
                        "type": "array",
                        "description": "Ordered list of inverse queries, each an array of [[in_vec], [out_vec_with_optional_nulls]] pairs"
                    }
                },
                "required": ["queries"]
            }
        }),
        json!({
            "name": "blind_inverse_hier",
            "description": "Hierarchical CALL-lift inverse program synthesis over PrimeAtlas (PrimeBodyLift, K1MitmLift, MatrixPowerLift) supporting null output wildcards and k >= 2 synthesis with 100% literal Pool verification.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "p0": { "type": "string", "default": "1", "description": "Starting positive decimal PID for PrimeAtlas" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 100000, "default": 10000 },
                    "limits": { "type": "string", "enum": ["l0", "d0", "l1h1_d0", "canonical"], "default": "l0" },
                    "pairs": {
                        "type": "array",
                        "description": "List of [[in_vec], [out_vec_with_optional_nulls]] state pairs"
                    },
                    "max_timer": { "type": "integer", "minimum": 1, "maximum": 256, "default": 64 },
                    "allow_guarded": { "type": "boolean", "default": true }
                },
                "required": ["pairs"]
            }
        }),
    ]
}

pub(crate) fn handle_render_table_window(args: &Value) -> Result<Value, String> {
    table_window_report(args, TableWindowProfile::mcp())
}

pub(crate) fn handle_macro_pyramid(args: &Value) -> Result<Value, String> {
    macro_pyramid_report(args, MacroPyramidProfile::mcp())
}

pub(crate) fn handle_trace_genealogy(args: &Value) -> Result<Value, String> {
    genealogy_report(args, GenealogyProfile::mcp())
}

pub(crate) fn handle_prime_atlas_search(args: &Value) -> Result<Value, String> {
    if args.get("pairs").is_some_and(|v| !v.is_null()) {
        inverse_search_primes_report(args, InversePrimesProfile::mcp())
    } else {
        build_prime_atlas_report(args, PrimeAtlasProfile::mcp())
    }
}

pub(crate) fn handle_inverse_search_batch(args: &Value) -> Result<Value, String> {
    inverse_search_primes_batch_report(args, InverseBatchProfile::mcp())
}

pub(crate) fn handle_inverse_hier(args: &Value) -> Result<Value, String> {
    inverse_search_hier_report(args, InverseHierProfile::mcp())
}
