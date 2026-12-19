# Blind-TIPL Bridge & Interface Contract (`v3.2.0`)

This document specifies the external machine-readable interfaces exposed by **Blind-TIPL** (`blind mcp`, CLI `--json`, `blind-wasm`, and `blind_tipl` Python bindings) and the strict ownership boundary across the three-repository ecosystem.

---

## 1. Ecosystem Ownership Boundary (Zero Overlap)

| Repository | Exclusive Domain | Owned Surfaces | Explicitly Out of Scope |
| :--- | :--- | :--- | :--- |
| **`Blind-TIPL`** (`github.com/bVidDa/Blind`) | Bijective TIPL counter machines (`pid-tree-v1`, `PID`) | `decode`/`encode`/`translate`, `evaluate`/`first_zero`, `PhaseAtlas`, La Gran Tabla, `past_age`/`trace_genealogy`, `blind-its`, `blind-bb`, `GF(2)`/`MCM`/`CMM`, `blind-ehrhart`, Lean 4.37.0 & SMT-LIB2 export | `.xd` scripts/functions (`program`/`function`/`import`), `LID`/`BLC`, `EID`/`FID`/`PEID`/`PFID` |
| **`Limb-TILC`** (`github.com/bVidDa/Limb`) | Bijective pure-$\beta$ $\lambda$-calculus (`nuevo-lambda`, `LID`/`BLC`) | `limb-rpc-1`, `prove_tree`, `golf`, `ait` ($\Omega_\lambda$, $BB_\lambda$, Solomonoff), `counter_ir` | `.xd`, `FID`, La Gran Tabla, HTML UIs |
| **`Pimp-PLIM`** (`github.com/bVidDa/Plim`) | Unified `.xd` language & dual compiler | `pimp-rpc-1`, `.xd` compilation & dual evaluation over `Blind` + `Limb`, `EID`/`FID`/`PEID`/`PFID` | La Gran Tabla, `GF(2)`/`MCM`/`CMM`, `ait`/$\Omega_\lambda$ |

---

## 2. Exact Numeric & Wire Serialization Rules

1. **Zero floating-point state arithmetic:** Core mathematical crates (`blind-bigint`, `blind-codec`, `blind-cone`, `blind-ir`, `blind-its`, `blind-bb`, `blind-circuit`, `blind-ehrhart`, `blind-core`, `blind-table`, `blind-dispatch`, `blind-wasm`) perform zero floating-point arithmetic on program states, bounds, cones, densities, or certificates.
2. **IEEE-754 safety above $2^{53} - 1$:** Arbitrary-precision PIDs, state coordinates, step counts, ages, and exact rational numerators/denominators are serialized as **base-10 JSON strings** (e.g., `"1000000000000000000"`, `{"num": "1", "den": "2"}`). Inputs accept both JSON integers (within safe bounds) and base-10 strings.
3. **Certificate-backed verdicts only:** Neither `prove_never`, `PhaseAtlas`, `blind-its`, nor `blind-bb` ever promotes a bounded simulation or heuristic check to a proven `Never` / `safe` / `non_halting` verdict. Every proof certificate passes an independent micro-verifier and can be exported to standalone Lean 4.37.0 (`0` `sorry`, `0` custom axioms, zero Mathlib).

---

## 3. Stdio MCP Server (`blind mcp`)

Launch with `blind mcp [--db <sqlite-wal-path>] [--max-ram-mb <MiB>]`. The server speaks newline-delimited **JSON-RPC 2.0** (MCP protocol `2024-11-05`) over `stdin`/`stdout`, maintaining a warm `Pool` and optional SQLite WAL v5 `DiskStore` across calls.

- **Supported JSON-RPC methods:** `initialize`, `notifications/initialized`, `ping`, `tools/list`, `tools/call`, `resources/list`, `resources/read`.
- **`serverInfo`:** `{"name": "blind", "version": "<CARGO_PKG_VERSION>"}`.
- **Error handling:** protocol errors return standard JSON-RPC error objects (`-32700` parse, `-32601` unknown method, `-32602` invalid params); tool-level validation errors return `{"isError": true, "content": [{"type": "text", "text": "..."}]}`.

### Complete Tool Catalog (`44` Tools across `6` Modules)

| Module | Tools |
| :--- | :--- |
| **`mcp.rs` (9)** | `blind_evaluate`, `blind_first_zero`, `blind_inspect`, `blind_search_sequence`, `blind_census`, `blind_synth_matrix`, `blind_prove_never`, `blind_synthesize_sequence`, `lookup_succinct_store` |
| **`mcp_atlas.rs` (6)** | `blind_render_table_window`, `blind_macro_pyramid`, `blind_trace_genealogy`, `blind_prime_atlas_search`, `blind_inverse_search_batch`, `blind_inverse_hier` |
| **`mcp_past.rs` (6)** | `blind_past_forest`, `blind_prune_cone`, `blind_past_ancestor_tree`, `blind_past_age`, `blind_phase_atlas`, `blind_hier_basin_prove` |
| **`mcp_programs.rs` (10)** | `blind_build_universal_l0`, `blind_universal_cts`, `blind_compile_tipl`, `blind_census_depth1`, `blind_fuse_relays`, `blind_prime_decompose`, `blind_hunt_prime_frontier`, `blind_hoist_hierarchy`, `blind_reduce_l1`, `blind_query_programs` |
| **`mcp_research.rs` (5)** | `blind_compile_xd` *(low-level single-program TIPL arrow/pipe notation only; full `.xd` scripts live in `Pimp-PLIM`)*, `blind_conjecture_check`, `blind_hunt_frontier`, `blind_export_formal`, `blind_verify_its` |
| **`mcp_verify.rs` (8)** | `blind_verify_qdq_int8`, `blind_decide_skolem`, `blind_synthesize_mcm_shl`, `blind_synthesize_gf2_xor`, `blind_certify_gf2_circuit`, `blind_ehrhart_hrep`, `blind_verify_multiloc_its`, `blind_decide_bb_tm` |

### Read-Only MCP Resources (`5` URIs in `mcp_resources.rs`)

- `blind://guide/ai_researcher` — autonomous verification workflow guide (`text/markdown`)
- `blind://grammar/xd` — raw TIPL arrow/pipe and `CALL` syntax reference (`text/markdown`)
- `blind://catalog/atoms_top15` — top 15 irreducible TIPL atoms and nonlinear building blocks (`application/json`)
- `blind://catalog/open_cryptids` — landmark frontier PIDs and classification status (`application/json`)
- `blind://cryptids/open_pack` — historical cryptid audit corpus (`application/json`)

---

## 4. CLI JSON, `blind-wasm` ABI & Python Dual Backend

- **CLI (`blind`):** 13 subcommands (`decode`, `translate`, `eval`, `repl`, `census`, `synth-matrix`, `leaf-matrix`, `inspect`, `search-seq`, `mcp`, `prove`, `sweep-succinct`, `store`). Structured `--json` flags emit exact base-10 strings for big integers and zero floats in mathematical fields. `census` / `blind_census` expose full 5-layer parity (`l0_frontier`, `l1h1_d0_breakdown`, and MCP `quotient`) across PyO3, `ctypes`, CLI, and MCP.
- **WebAssembly (`blind-wasm`):** exports 5 raw C ABI symbols (`blind_wasm_alloc`, `blind_wasm_dealloc`, `blind_wasm_version_ptr`, `blind_wasm_version_len`, `blind_wasm_dispatch`) backed by `blind_dispatch::dispatch_wasm_json` (`19` actions: `health`, `table_window`, `table_cell`, `phase_atlas`, `phase_atlas_classify`, `past_age`, `inverse_hier`, `reduce_l1`, `compile_tipl`, `prime_sieve`, `macro_pyramid`, `query_programs`, `genealogy`, `universal_cts`, `universal_bct`, `universal_rc2cm`, `universal_rc2cm_lean4`, `champion_catalog`, `two_op_decidable_lean4`).
- **Python (`blind_tipl`):** primary PyO3 extension (`blind_tipl._core`) with automatic panic-safe `ctypes` fallback (`blind_ffi.dll` / `libblind_ffi.so`, selectable via `BLIND_FORCE_CTYPES=1`; exposes `blind_prime_decompose_query_json` alongside `blind_prime_decompose_json` and `"l1h1_d0"` limits support across `render_macro_pyramid` / `prime_decompose`). Both backends are continuously tested for 100% behavioral parity (`scripts/run_py_tests.py --backend both`).
- **Rust Crate API Stability:** downstream workspace consumers (`Pimp-PLIM`, `Limb/crates/limb-blind`) depend directly on `blind-bigint`, `blind-codec`, `blind-ir`, and `blind-core` (`Nat`, `decode`, `encode`, `Limits`, `Node`, `Row`, `lower_tree`, `RegionIr`, `Pool`, `PoolConfig`, `StopResult`, `proof_cert::*`).
