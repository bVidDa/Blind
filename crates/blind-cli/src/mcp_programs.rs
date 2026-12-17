//! Program construction, prime sieve, hierarchy, and query MCP tools (10 tools) delegating to `blind-dispatch`:
//! - `blind_build_universal_l0`
//! - `blind_universal_cts`
//! - `blind_compile_tipl`
//! - `blind_census_depth1`
//! - `blind_fuse_relays`
//! - `blind_prime_decompose`
//! - `blind_hunt_prime_frontier`
//! - `blind_hoist_hierarchy`
//! - `blind_reduce_l1`
//! - `blind_query_programs`

use blind_dispatch::hierarchy::{
    census_depth1_report, compile_tipl_report, fuse_relays_report, hoist_hierarchy_report,
    reduce_l1_report, ReduceL1Profile,
};
use blind_dispatch::prime::{hunt_prime_frontier_report, prime_decompose_report};
use blind_dispatch::query::{query_programs_report, QueryProgramsProfile};
use blind_dispatch::universal::{universal_cts_mcp_report, universal_l0_report};
use serde_json::{json, Value};

const MAX_TIPL_SOURCE_BYTES: usize = 256 * 1024;
const MAX_DEPTH1_CENSUS_COUNT: u64 = 10_000;
const MAX_PRIME_FRONTIER_COUNT: u64 = 250_000;

pub(crate) fn programs_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_build_universal_l0",
            "description": "Construct the guardless Turing-complete Universal L0 Machine (PID_universal(L0)) or a Minsky preset ('universal', 'minsky_add', 'minsky_double') with optional zero-axiom Lean 4.37.0 soundness proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "preset": {
                        "type": "string",
                        "enum": ["universal", "minsky_add", "minsky_double"],
                        "default": "universal"
                    },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_universal_cts",
            "description": "Construct the 785-bit guardless L0 Universal Cyclic Tag System machine (25 states, 52 ops, 38 vars, 0 guards), optionally evaluate a live CTS program (productions, init_bits) via literal step_ops_nat + Pool cross-check, and optionally export its standalone zero-axiom Lean 4.37.0 soundness proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "productions": {
                        "type": ["array", "null"],
                        "items": { "type": "string" },
                        "description": "Optional CTS production bitstrings (e.g. [\"010\", \"11\"]) to execute live"
                    },
                    "init_bits": { "type": ["string", "null"], "description": "Initial binary data word for live CTS evaluation (alias: init_data)" },
                    "init_data": { "type": ["string", "null"], "description": "Alias for init_bits" },
                    "max_passes": { "type": "integer", "minimum": 1, "maximum": 500000, "default": 5000 },
                    "max_cts_steps": { "type": "integer", "minimum": 1, "maximum": 500000, "default": 5000 },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_compile_tipl",
            "description": "Parse readable TIPL source (arrow, x-prefixed, tuple, or nested CALL syntax), compile to canonical pid-tree-v1 PID with verified decode roundtrip, and optionally perform exact L1 -> L0 symbolic reduction.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "source": { "type": "string", "description": "Readable TIPL source program" },
                    "limits": { "type": "string", "enum": ["canonical", "full", "l0", "d0", "l1h1_d0"], "default": "canonical" },
                    "reduce_l1": { "type": "boolean", "default": false }
                },
                "required": ["source"]
            }
        }),
        json!({
            "name": "blind_census_depth1",
            "description": "Run a deterministic depth>=1 (CALL) compositional frontier census over [start, start + count), classifying halted, basic proofs, compositional ITS proofs, and open cryptids.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "integer", "minimum": 1 },
                    "count": { "type": "integer", "minimum": 0, "maximum": 10000 },
                    "sample_init": { "type": "array", "items": { "type": "integer", "minimum": 0 } }
                },
                "required": ["start", "count"]
            }
        }),
        json!({
            "name": "blind_fuse_relays",
            "description": "Run the internal L0 RelayFusion analysis & reduction pass and sound O(ops) MonotoneSubTuring vs ZeroTestCapable classifier on flat TIPL ops and initial state.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "ops": {
                        "type": "array",
                        "items": {
                            "type": "array",
                            "minItems": 3,
                            "maxItems": 3
                        }
                    },
                    "initial": { "type": "array" }
                },
                "required": ["ops", "initial"]
            }
        }),
        json!({
            "name": "blind_prime_decompose",
            "description": "Run the 3-level Prime PID Sieve (Level 1 StrictNormalForm, Level 2 connected-component PrimeFactorization + passive sinks + const-guard bifurcations, optional Level 3 AsymptoticConjugacy) on a flat L0 PID.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID" },
                    "include_asymptotic": { "type": "boolean", "default": false },
                    "limits": { "type": ["string", "null"], "enum": ["l0", "d0", "l1h1_d0", "canonical", "full", null], "default": "l0" }
                },
                "required": ["pid"]
            }
        }),
        json!({
            "name": "blind_hunt_prime_frontier",
            "description": "Scan a flat L0 PID range [start, start + count) with the Prime PID Sieve to filter strict-reducible, composite, passive-sink, and constant-guard programs and list irreducible core primes.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": "integer", "minimum": 1 },
                    "count": { "type": "integer", "minimum": 0, "maximum": 250000 },
                    "prove_primes": { "type": "boolean", "default": false }
                },
                "required": ["start", "count"]
            }
        }),
        json!({
            "name": "blind_hoist_hierarchy",
            "description": "Analyze cross-level L1/L2/L3 Mazurkiewicz sibling fusion and loop-invariant child hoisting for a hierarchical TIPL PID and verify soundness.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal TIPL PID" }
                },
                "required": ["pid"]
            }
        }),
        json!({
            "name": "blind_reduce_l1",
            "description": "Exact symbolic L1 -> L0 reduction (DeadCallElim, IdempotentPreGuard, StutteringFlatten) with optional standalone zero-axiom Lean 4.37.0 equivalence proof.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "pid": { "type": "string", "description": "Positive decimal PID of an L1 (depth 1) program" },
                    "program": { "description": "Alias for `pid`" },
                    "limits": { "type": ["string", "null"], "enum": ["canonical", "full", "l0", "d0", "l1h1_d0", null], "default": "canonical" },
                    "lean4": { "type": "boolean", "default": false }
                }
            }
        }),
        json!({
            "name": "blind_query_programs",
            "description": "Structured multi-stage Blind Query search over L0 PIDs [start, start + count) with prime-sieve, width/ops, monotonicity/zero-test, delta/guard, PhaseAtlas density, and age-tube predicates.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "start": { "type": ["string", "integer"], "default": "1" },
                    "p0": { "type": ["string", "integer"], "description": "Alias for start" },
                    "count": { "type": "integer", "minimum": 0, "maximum": 5000000, "default": 10000 },
                    "prime_only": { "type": "boolean", "default": false },
                    "min_width": { "type": ["integer", "null"], "minimum": 0 },
                    "max_width": { "type": ["integer", "null"], "minimum": 0 },
                    "min_ops": { "type": ["integer", "null"], "minimum": 0 },
                    "max_ops": { "type": ["integer", "null"], "minimum": 0 },
                    "zero_test_only": { "type": "boolean", "default": false },
                    "monotone_only": { "type": "boolean", "default": false },
                    "require_delta": { "type": ["boolean", "null"] },
                    "require_guard": { "type": ["boolean", "null"] },
                    "require_phase_mixed": { "type": "boolean", "default": false },
                    "require_never_all": { "type": "boolean", "default": false },
                    "require_age_tube": { "type": "boolean", "default": false },
                    "stop_var": { "type": "integer", "minimum": 0, "default": 0 },
                    "limit": { "type": "integer", "minimum": 1, "maximum": 1024, "default": 64 }
                }
            }
        }),
    ]
}

pub(crate) fn handle_build_universal_l0(args: &Value) -> Result<Value, String> {
    universal_l0_report(args)
}

pub(crate) fn handle_universal_cts(args: &Value) -> Result<Value, String> {
    universal_cts_mcp_report(args)
}

pub(crate) fn handle_compile_tipl(args: &Value) -> Result<Value, String> {
    compile_tipl_report(args, Some(MAX_TIPL_SOURCE_BYTES))
}

pub(crate) fn handle_census_depth1(args: &Value) -> Result<Value, String> {
    census_depth1_report(args, Some(MAX_DEPTH1_CENSUS_COUNT))
}

pub(crate) fn handle_fuse_relays(args: &Value) -> Result<Value, String> {
    fuse_relays_report(args)
}

pub(crate) fn handle_prime_decompose(args: &Value) -> Result<Value, String> {
    prime_decompose_report(args)
}

pub(crate) fn handle_hunt_prime_frontier(args: &Value) -> Result<Value, String> {
    hunt_prime_frontier_report(args, Some(MAX_PRIME_FRONTIER_COUNT))
}

pub(crate) fn handle_hoist_hierarchy(args: &Value) -> Result<Value, String> {
    hoist_hierarchy_report(args)
}

pub(crate) fn handle_reduce_l1(args: &Value) -> Result<Value, String> {
    reduce_l1_report(args, ReduceL1Profile::Mcp)
}

pub(crate) fn handle_query_programs(args: &Value) -> Result<Value, String> {
    query_programs_report(args, QueryProgramsProfile::mcp())
}
