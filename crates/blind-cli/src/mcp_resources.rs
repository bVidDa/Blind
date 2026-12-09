//! MCP 2024-11-05 Read-Only Resources (`resources/list`, `resources/read`) for Blind-A4.
//!
//! Exposes 4 high-signal AI-researcher resources:
//! - `blind://guide/ai_researcher` (`text/markdown`)
//! - `blind://grammar/xd` (`text/markdown`)
//! - `blind://catalog/atoms_top15` (`application/json`)
//! - `blind://catalog/open_cryptids` (`application/json`)

use serde_json::{json, Value};

pub(crate) const URI_GUIDE: &str = "blind://guide/ai_researcher";
pub(crate) const URI_GRAMMAR: &str = "blind://grammar/xd";
pub(crate) const URI_ATOMS: &str = "blind://catalog/atoms_top15";
pub(crate) const URI_CRYPTIDS: &str = "blind://catalog/open_cryptids";

const GUIDE_AI_RESEARCHER_MD: &str = r#"# Blind-A4 Autonomous AI Researcher Guide (MCP v2)

Blind-A4 executes, analyzes, synthesizes, and formally proves properties of programs in TIPL (`pid-tree-v1`), where every positive integer `PID >= 1` bijectively encodes a canonical program tree.

## Recommended Research Loop

1. **Compile / Decompile Programs (`blind_compile_xd`)**
   - Pass readable TIPL source (e.g. `x0 -> x1, x2; (x1, x2) -> x0`) to obtain its canonical `pid`, `width`, `depth`, `engine_class`, and verified `canonical_source`.
   - Pass a decimal `pid` (with optional `l0: true` or `d0: true`) to decompile any discovered PID into readable TIPL source.

2. **Inspect & Evaluate (`blind_inspect`, `blind_evaluate`, `blind_first_zero`)**
   - Run `blind_inspect` for simulation-free structural radiography (SCC DAG, growth law, mortality, `engine_class`).
   - Run `blind_evaluate` for exact `steps`-pass state transitions and `blind_first_zero` for earliest zero-crossing of variable `stop`.

3. **Hypothesize & Falsify over Input Boxes (`blind_conjecture_check`)**
   - Test conjectures like `"always_never"` or `"always_halts"` exhaustively over any Cartesian box `[[lo, hi], ...]` (up to 2,000 grid points).
   - Receive exact counts (`halts`, `never_proven`, `never_unproven`, `undecided`), `axioms_used`, minimal `counterexample`, and `verdict` (`CONFIRMED_ON_BOX` | `FALSIFIED` | `INCONCLUSIVE`).

4. **Emit Machine-Checkable Formal Proofs (`blind_export_formal`, `blind_prove_never`)**
   - Call `blind_export_formal` with `format: "both"` (flat `L0`/`D0`) or `format: "lean4"` (flat or hierarchical `depth >= 1` `CALL` regions).
   - Emits independently micro-verified certificates plus zero-`axiom`, zero-`sorry` Lean 4 core theorems and `(set-logic LIA)` SMT-LIB2 scripts.

5. **Hunt Frontier & Cryptid PIDs (`blind_hunt_frontier`, `blind_census`)**
   - Use `blind_hunt_frontier` to invoke the multithreaded AVX2 SIMD `hunt_frontier_batch` engine across up to 2,000,000 flat L0 PIDs per call, isolating `GeneralL0` residuals, Busy Beaver winners (`bb_winner`), and `unproven_cryptids`.

6. **Synthesize Programs from Data (`blind_synthesize_sequence`, `blind_synth_matrix`, `blind_search_sequence`, `lookup_succinct_store`)**
   - Synthesize compact D0/L0 or P-recursive `CALL` PIDs directly from integer sequences or transition matrices, or query Solomonoff-weighted quotient clusters and O(1) mmap `BLNDSUCC` snapshots.
"#;

const GRAMMAR_XD_MD: &str = r#"# TIPL / `.xd` Grammar & Canonical `pid-tree-v1` Semantics

`blind_compile_xd` accepts readable TIPL arrow syntax (and native `.xd` pipe syntax) and bijectively compiles to/from canonical `pid-tree-v1` PIDs.

## Ordinary Instructions
- **Syntax:** `SRC [if GUARD] -> TGT` (separated by `;` or newlines; `#` starts a line comment)
  - `SRC`: 1 source `x0` (linear move/copy) or 2 sources `(x0, x1)` (nonlinear delta draining `m = min(x0, x1)` from both).
  - `GUARD` *(optional)*: `[if x2>0]` or `[if x2>0, x3>0]` (0–2 read-only positivity guards).
  - `TGT`: `0` or `()` (drain / 0 targets), `x1` (1 target), or `x1, x2` (2 targets; each receives `+m`).
- **Disjointness:** All variables appearing in `SRC`, `GUARD`, and `TGT` of a single row must be pairwise distinct.
- **Native `.xd` form:** `(s0,s1|g0,g1|t0,t1)` with trailing empty `|` roles omitted, e.g. `(0||1,2)`, `(0,1|2|3)`.

## Hierarchical `CALL` Instructions
- **Syntax:** `CALL (HEADER) { BODY }` (or native `.xd`: `[HEADER BODY]`)
  - `HEADER`: 1 timer source, 0–1 guard, 0–1 counter target, e.g. `x0 -> 0`, `x0 -> x1`, `x0 [if x1>0] -> x2`.
  - `BODY`: Non-empty list of ordinary ops and/or nested `CALL` instructions separated by `;` or newlines.
  - **Scoping Rule:** The `CALL` timer and counter variables are **blocked** (inaccessible) inside `BODY`.
  - **Semantics:** Runs `BODY` up to `x_timer` times while the optional guard stays `> 0`; upon exit, subtracts iterations executed `k` from `x_timer` and adds `k` to `x_counter` (if present).

## Canonical `pid-tree-v1` Encoding & Sublanguages
- Variables are canonically indexed `x0, x1, ...` in first-appearance order (`header` before `body`).
- Default space is **Canonical unlimited** (`depth=None, deltas=None`).
- Restrict via flags: `l0: true` (`depth=0`, flat L0), `d0: true` (`deltas=0`, delta-free D0), or explicit `depth` / `deltas` bounds.
- One pass executes top-level instructions sequentially top-to-bottom on nonnegative integer vectors `x in N^width`.
"#;

fn atoms_top15_json() -> Value {
    json!({
        "catalog": "periodic_table_top15_and_nonlinear_molecules",
        "source_study": "L0 1..50000 union D0 1..50000 (487 irreducible single-component atoms, width <= 5)",
        "top_15_atoms": [
            { "rank": 1, "l0_pid": "1425", "d0_pid": "362", "width": 2, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> 0; x0 -> x1", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 2, "l0_pid": "1335", "d0_pid": "425", "width": 2, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> 0; (x0, x1) -> 0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 3, "l0_pid": "38271", "d0_pid": "5285", "width": 2, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> 0; (x0, x1) -> 0; x0 -> 0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 4, "l0_pid": "4617", "d0_pid": "1490", "width": 3, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> x2; (x1, x2) [if x0>0] -> 0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 5, "l0_pid": "3303", "d0_pid": "833", "width": 3, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> x2; x1 [if x2>0] -> 0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 6, "l0_pid": "3699", "d0_pid": "932", "width": 3, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> x2; x2 -> x1", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 7, "l0_pid": "5029", "d0_pid": "1264", "width": 3, "growth_law": "Constant", "engine_class": "GuardFlowD0", "source": "x0 -> x1; x2 [if x1>0] -> x0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 8, "l0_pid": "5747", "d0_pid": "1443", "width": 3, "growth_law": "Affine", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0, x2>0] -> 0; x0 -> x1, x2", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 9, "l0_pid": "21831", "d0_pid": null, "width": 4, "growth_law": "Affine", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> x2, x3; (x1, x2) [if x0>0, x3>0] -> 0", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 10, "l0_pid": "18969", "d0_pid": "4751", "width": 4, "growth_law": "Polynomial(2)", "engine_class": "GuardFlowD0", "source": "x0 [if x1>0] -> x2, x3; x2 [if x3>0] -> x1", "ehrhart_sv0": "Lin 1/1, never 0/1" },
            { "rank": 11, "l0_pid": "2", "d0_pid": null, "width": 2, "growth_law": "BoundedFinite", "engine_class": "NonrenewableL0", "source": "(x0, x1) -> 0", "ehrhart_sv0": "Lin 1/2 + Lin 1/2, never 1/2" },
            { "rank": 12, "l0_pid": "1424", "d0_pid": null, "width": 2, "growth_law": "BoundedFinite", "engine_class": "FiniteSupplyL0", "source": "(x0, x1) -> 0; x0 -> x1", "ehrhart_sv0": "Lin 1/2 + Lin 1/2, never 0/1" },
            { "rank": 13, "l0_pid": "1771", "d0_pid": null, "width": 3, "growth_law": "Unknown", "engine_class": "ResourceLoopDeltaClosed", "source": "x0 -> x1; (x1, x2) -> x0", "ehrhart_sv0": "Trans 1/6 + Lin 5/6, never 0/1" },
            { "rank": 14, "l0_pid": "4693", "d0_pid": null, "width": 3, "growth_law": "Unknown", "engine_class": "SynchronizedPairL0", "source": "x0 -> x1, x2; (x1, x2) -> x0", "ehrhart_sv0": "Lin 1/2 + Lin 1/2, never 1/1" },
            { "rank": 15, "l0_pid": "40633", "d0_pid": null, "width": 3, "growth_law": "Unknown", "engine_class": "ResourceLoopAutonomousD0", "source": "x0 -> x1; x1 -> x0; (x0, x2) -> 0", "ehrhart_sv0": "Lin 1/6 + Lin 5/6, never 5/6" }
        ],
        "nonlinear_chemistry_molecules": [
            { "name": "min", "pid": "8", "space": "canonical", "width": 3, "depth": 0, "signature": "min(a, b)", "source": "(x0, x1) -> x2" },
            { "name": "abs_diff", "pid": "2576", "space": "canonical", "width": 2, "depth": 0, "signature": "|a - b|", "source": "(x0, x1) -> 0; x1 -> x0" },
            { "name": "max", "pid": "1322934", "space": "canonical", "width": 3, "depth": 0, "signature": "max(a, b)", "source": "(x0, x1) -> x2; x0 -> x2; x1 -> x2" },
            { "name": "pow2_scale", "pid": "22557103", "space": "canonical", "width": 4, "depth": 1, "signature": "a << k", "source": "CALL (x0 -> 0) { x1 -> x2, x3; x2 -> x3; x3 -> x1 }" },
            { "name": "mod", "pid": "206303292823069", "space": "canonical", "width": 7, "depth": 1, "signature": "a % b", "source": "x0 -> x1, x2; CALL (x1 [if x2>0] -> 0) { (x2, x3) -> x4, x5; x4 [if x3>0] -> x6; x4 -> 0; x5 -> x3 }" },
            { "name": "gcd", "pid": "4710139446108747", "space": "canonical", "width": 6, "depth": 1, "signature": "gcd(a, b)", "source": "x0 -> x1, x2; x3 -> x1, x4; CALL (x1 [if x4>0] -> 0) { (x2, x4) -> x5; x4 -> x2; x5 -> x4 }" },
            { "name": "divmod", "pid": "10150205800709887758982029692211129", "space": "canonical", "width": 8, "depth": 1, "signature": "(a // b, a % b)", "source": "x0 -> x1, x2; CALL (x1 [if x2>0] -> x3) { (x2, x4) -> x5, x6; x5 [if x4>0] -> x7; x5 -> 0; x6 -> x4 }; x7 -> x5, x6; x5 -> x0, x7; CALL (x0 [if x6>0] -> x5) { x6 -> 0 }; (x3, x5) -> 0" }
        ]
    })
}

fn open_cryptids_json() -> Value {
    json!({
        "catalog": "landmark_frontier_and_open_cryptids",
        "cryptids": [
            {
                "pid": "1223239", "space": "l0", "width": 3, "depth": 0,
                "engine_class": "ParametricClosedL0", "status": "proved",
                "axiom": "EuclideanDivisibility",
                "source": "x0 -> x1, x2; x2 -> x0; (x0, x1) -> x2",
                "notes": "Minimal Euclidean divisibility machine: for b>=c>0, x2 halts iff (a+c)|(b-c) at step 2+(b-c)/(a+c); halts on [1,3,1] (step 3), certified Never on [1,3,2]."
            },
            {
                "pid": "1741759", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "ParametricClosedL0", "status": "proved",
                "axiom": "GeometricSaturation",
                "source": "x0 -> x1; (x1, x2) -> x0, x3; x3 -> x0, x2",
                "notes": "Exponential-to-linear saturation machine: doubles x0 until threshold c'=c+d, then locks at x0=2c' with linear drift x1 += c'."
            },
            {
                "pid": "1908943", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "ParametricClosedL0", "status": "proved",
                "axiom": "EuclideanDivisibility",
                "source": "x0 -> x1; (x1, x2) -> x0, x3; x3 [if x1>0] -> x2",
                "notes": "Minimal guarded sawtooth oscillator with parametric period (e.g. period 35 on [1,2,100,3], period 335 on [1,2,1000,3])."
            },
            {
                "pid": "3342217", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "proved",
                "axiom": "PositiveRegimeLock",
                "source": "x0 -> x1, x2; (x2, x3) -> x0; x1 -> x0, x3",
                "notes": "Tri-spectral ungraded exponential family (Fibonacci golden-ratio growth phi^t); certified Never via Axiom 11 PositiveRegimeLock."
            },
            {
                "pid": "6686005", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "proved",
                "axiom": "PositiveRegimeLock",
                "source": "x0 -> x1, x2; (x2, x3) -> x0, x1; x1 -> x0, x3",
                "notes": "Tri-spectral ungraded exponential family (Pell silver-ratio growth (1+sqrt(2))^t); certified Never via Axiom 11 PositiveRegimeLock."
            },
            {
                "pid": "7354737", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "proved",
                "axiom": "PeriodicOrbit",
                "source": "x0 [if x1>0] -> x2; (x2, x3) -> x0, x1; x1 [if x2>0] -> x3",
                "notes": "Doubly-guarded torus oscillator conserving C=x0+x2 and D=x1+x3 with exact period (C+D)/gcd(C,D) for positive inputs."
            },
            {
                "pid": "7354741", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "open",
                "axiom": null,
                "source": "x0 -> x1, x2; (x2, x3) -> x0, x1; x1 [if x2>0] -> x3",
                "notes": "Pisano-modular exponential epoch doubler: exponential halting time (17,187 steps on [18,2,2,2]) and OPEN unproven Lucas-mod-5 Never orbit on [1,6,4,1] sv=0."
            },
            {
                "pid": "7900273", "space": "canonical", "width": 4, "depth": 1,
                "engine_class": "Hierarchical(1)", "status": "proved",
                "axiom": "PeriodicOrbit",
                "source": "x0 -> x1; CALL (x1 -> 0) { x0 -> x2; (x2, x3) -> x0 }",
                "notes": "Smallest GeneralHierarchical program: single-pass hardware MOD/truncated-quotient circuit converging to a fixed point by t=2; zero-axiom Lean 4 proved on [2,1,3,7] sv=2."
            },
            {
                "pid": "9451340", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "proved",
                "axiom": "PositiveRegimeLock",
                "source": "(x0, x1) -> x2; (x1, x3) -> x0, x2; x2 -> x1, x3",
                "notes": "24-bit 2-delta cryptid certified Never via Axiom 11 PositiveRegimeLock on [3,2,2,2] and [2,3,5,7] sv=0 (halts at t=1 on [2,2,2,2])."
            },
            {
                "pid": "10061672", "space": "l0", "width": 4, "depth": 0,
                "engine_class": "GeneralL0", "status": "open",
                "axiom": null,
                "source": "(x0, x1) -> x2, x3; x3 [if x1>0] -> x0; x2 -> x0, x1",
                "notes": "OPEN 24-bit guarded cryptid: evaluates to StopResult::Never on [2,3,5,7] sv=0 without a formal Never certificate yet."
            }
        ]
    })
}

/// Handle MCP `resources/list`.
pub(crate) fn handle_resources_list() -> Value {
    json!({
        "resources": [
            {
                "uri": URI_GUIDE,
                "name": "AI Researcher Workflow Guide",
                "description": "Concise autonomous research workflow across compile, inspect, conjecture check, formal proof export, frontier hunting, and synthesis.",
                "mimeType": "text/markdown"
            },
            {
                "uri": URI_GRAMMAR,
                "name": "TIPL / .xd Source Grammar",
                "description": "Exact TIPL arrow & CALL syntax accepted by blind_compile_xd plus canonical pid-tree-v1 semantics.",
                "mimeType": "text/markdown"
            },
            {
                "uri": URI_ATOMS,
                "name": "Periodic Table Top 15 Atoms & 7 Nonlinear Molecules",
                "description": "Top 15 irreducible single-component TIPL atoms plus the 7 verified nonlinear chemistry molecules (min, abs_diff, max, pow2_scale, mod, gcd, divmod).",
                "mimeType": "application/json"
            },
            {
                "uri": URI_CRYPTIDS,
                "name": "Landmark Frontier & Open Cryptid PIDs",
                "description": "10 landmark frontier PIDs (1223239..10061672) with exact engine classes, decoded TIPL source, and proved/open status.",
                "mimeType": "application/json"
            }
        ]
    })
}

/// Handle MCP `resources/read`, returning standard `contents` or JSON-RPC `-32602` on unknown URI.
pub(crate) fn handle_resources_read(params: &Value) -> Result<Value, (i64, String)> {
    let Some(uri) = params.get("uri").and_then(Value::as_str) else {
        return Err((-32602, "resources/read requires params.uri".to_string()));
    };
    let (mime_type, text) = match uri {
        URI_GUIDE => ("text/markdown", GUIDE_AI_RESEARCHER_MD.to_string()),
        URI_GRAMMAR => ("text/markdown", GRAMMAR_XD_MD.to_string()),
        URI_ATOMS => (
            "application/json",
            serde_json::to_string_pretty(&atoms_top15_json()).unwrap_or_default(),
        ),
        URI_CRYPTIDS => (
            "application/json",
            serde_json::to_string_pretty(&open_cryptids_json()).unwrap_or_default(),
        ),
        _ => return Err((-32602, format!("unknown resource URI: {uri}"))),
    };
    Ok(json!({
        "contents": [
            {
                "uri": uri,
                "mimeType": mime_type,
                "text": text
            }
        ]
    }))
}
