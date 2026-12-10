# ADR 0008: Tiered Mnemotechnics v2 (WAL v4), D0 Power Cache, Binary BigInt FFI, Projected Hierarchy & Compiler Hardening (v0.5.0)

## Context
Following `v0.4.0` (ADR 0007), head-to-head differential benchmarking against `Blind-A3` (`benchmarks/compare_a3.py`) and architectural auditing exposed five high-leverage gaps in `Blind`:
1. **D0 Algebraic Powering & Pool Eviction Scaling**: Unipotent Jordan-like D0 matrices (e.g., 12-var at $T = 2^{96}+31337$ and $T = 2^{512}+7$) fell back to generic binary matrix exponentiation, small dense cores ($5 \le n \le 16$) lacked Cayley-Hamilton minimal-polynomial acceleration, repeated matrix powers were not cached across `Pool` evaluations, and `Pool` LRU eviction scanned entries linearly ($O(N)$).
2. **SQLite WAL Granularity & Selective Hydration**: `SCHEMA_VERSION = 3` rewrote entire `SupportGraph` orbit blobs on incremental saves and hydrated all stored artifacts on `load` instead of only the transitive dependency closure of requested PIDs.
3. **FFI BigInt & Batch Marshaling Tax**: Horizons or state coordinates exceeding `u64` fell back to JSON string serialization (`blind_pool_evaluate_json`), causing repeated `u64` trial failures (`fib_2x2_T200`) and JSON parsing overhead.
4. **Projected Hierarchy, Feedback Coupling & Date-Only `STOP` Slicing**: Coupled child-parent feedback loops, bounded-call macros, payment/clock calendars, and `STOP` queries where unrelated branches overflow `BitBudget` needed exact projection, arrival/recharge `Never` certification, and backward `date_slice` isolation (as exposed by `stop_dag_10279_T2p96`).
5. **`.xd` Compiler Anti-DoS Bounds & `optimize` Parity**: `Blind`'s script runner dropped character/statement expansion budgets (`_SOURCE_CHARS_PER_STATEMENT`, `remaining_chars`, `remaining_statements`), unbounded import reads, and explicit `optimize=False` execution with preflight AST size bounds.

## Decision

### 1. D0 Unipotent Binomial Solver, CH-16, `MatrixPowerCache` & $O(\log N)$ `EvictHeap`
- **`crates/blind-core/src/d0/power.rs`**:
  - `UnipotentPlan` / `try_apply_unipotent_power`: exact binomial evaluation $(I + N)^T v = \sum_{j=0}^{r} \binom{T}{j} N^j v$ in $O(r \cdot n^2)$ with `BitBudget` enforcement, solving 12-var unipotent systems at $T = 2^{512}+7$ in sub-millisecond time.
  - `CayleyHamiltonPlan` / `apply_cayley_hamilton`: generalizes Faddeev-LeVerrier characteristic polynomial + `poly_pow_mod_t` from $n \le 4$ up to $2 \le n \le 16$ (`should_use_cayley_hamilton`).
  - `PreparedMatrix` active-coordinate reduction and `TransientPeelPlan` prefix/suffix caching strip zero rows/columns before core powering.
  - `MatrixPowerPlan` and `MatrixPowerCache` cache $M^{2^k}$ doubling ladders and materialized `(MatrixHash, Nat) -> Arc<NatMatrix>` products under `PoolConfig::max_ram_bytes`.
- **`crates/blind-core/src/pool/{mod.rs, evict.rs}`**:
  - `EvictHeap` (`BinaryHeap<Reverse<(u64, EvictKey)>>` with lazy staleness checks and amortized compaction) replaces linear eviction scans with $O(\log N)$ LRU eviction across IR, decomposition, matrix, support, leaf matrix, guard flow, child summary, and power-cache entries.

### 2. Tiered Mnemotechnics v2: SQLite `SCHEMA_VERSION = 4` (`d0_entries` & `load_selected`)
- **`crates/blind-store/src/{schema.rs, entries.rs, select.rs, lib.rs}`**:
  - Upgrades schema to `SCHEMA_VERSION = 4` (`migrate_matrices_to_v4`) and introduces `d0_entries (owner, slot, entry_key, value, updated_at) WITHOUT ROWID`.
  - Stores incremental per-orbit nodes (`SLOT_SUPPORT_ORBIT = 5`), cached `first_zero` results (`SLOT_FIRST_ZERO = 6`), and `LeafMatrix` / `GuardFlowPlan` snapshots (`SLOT_LEAF_OR_GUARD = 80`) using `EntryTracker` so incremental `flush_disk` / `save_pool_delta` writes only newly discovered facts.
  - Adds `DiskStore::load_selected` (`LoadStats`) to BFS-hydrate only the transitive dependency closure (`pid_index -> ir_programs -> d0_links + child_summaries -> matrices + supports + d0_entries`) for requested `(PID, Limits)` pairs.

### 3. Single-Pass Binary BigInt FFI & Batch Evaluation
- **`crates/blind-ffi/src/fast.rs` & `python/blind_tipl/{_native.py, __init__.py}`**:
  - Adds `blind_pool_evaluate_bin` (length-prefixed little-endian binary request/response frames released via `blind_free_bytes`) and `blind_pool_evaluate_batch_u64` (exposed via `AnalyzedProgram.evaluate_batch` / `apply_batch`).
  - Caches per-width `(c_uint64 * width)` scratch buffers on `Pool` and records `_prefer_bin_steps` / `_needs_bigint` hints per `AnalyzedProgram` so repeated BigInt-producing horizons skip redundant `u64` retries and eliminate JSON IPC overhead.

### 4. Projected Hierarchy, Feedback Coupling & Date-Only `STOP` Semantics
- **`crates/blind-core/src/hierarchy/`**:
  - Backward-slices live timer/guard control coordinates from independent D0/L0 payload variables, propagating piecewise-linear and quadratic recurrences across coupled child calls and periodic control cycles while preserving sound `Found` / `UpTo` / `Never` `stop_variable` handling.
  - Adds bounded-call macro lowering to flat L0 operations, cached payment/clock calendars under `Pool` RAM governance, `activation_bound` arrival/recharge DAGs for certified `Never`, and backward `date_slice` projection so `stop_variable` queries isolate dead sibling/child work and avoid false `BitBudget` failures on unconsumed branches.

### 5. `.xd` Compiler Anti-DoS Bounds & `optimize=True/False` Parity
- **`python/blind_tipl/compiler/{imports.py, programs.py, script.py}`**:
  - Restores bounded chunked reads (`read_source(..., remaining_characters)` in `imports.py`) and enforces `_SOURCE_CHARS_PER_STATEMENT = 128` (`remaining_chars`), `remaining_statements`, and `read_program(..., work_limit=...)` pre-encode instruction caps in `script.py` / `programs.py`, plus `merged_exports` deduplication for diamond imports.
  - Honors `optimize` in `run_script`: `optimize=True` (default) uses direct PID-backed RPN execution (`evaluate_parsed_expression` with `_ANALYZED_CACHE`); `optimize=False` enforces `_preflight_lowering` size bounds prior to AST expansion, compiles via `compile_parsed_expression(..., optimize=False)`, and evaluates with `use_cache=False`, keeping 100% output parity.

## Explicitly Rejected `Blind-A3` Patterns
To preserve `AGENTS.md` invariants, `Blind` explicitly **rejected** the following `Blind-A3` architectural choices:
1. **Dual Python + C++ Production Engines**: `Blind-A3` maintained parallel solvers in Python (`d0.py`, `hierarchy_*.py`) and C++ (`Codepp/`), causing parity drift and IPC framing complexity. `Blind` keeps **one** production solver in Rust (`crates/`) and restricts Python to a thin ctypes wrapper, `.xd` frontend, benchmarks, and the `< 260 LOC` literal `oracle.py`.
2. **21-File Fragmented L0 C++ Header Mesh (`Codepp/l0_*`)**: `Blind-A3` accumulated 18 `l0_*.hpp` headers plus 3 `.cpp` files (including a 274 KB `l0_generic.cpp`) of ad-hoc template shortcuts. `Blind` keeps L0 orthogonal across 4 bounded Rust modules (`l0/{phase, resources, dynamic, pair}.rs`) fed by `blind-ir`.
3. **External MariaDB, MCP, and Wasm Service Bloat (`pid_service/`)**: `Blind-A3` bundled an HTTPS/TLS job daemon, MariaDB queue backend (`mariadb.py`), MCP stdio adapter (`mcp.py`), and worker process supervisor. `Blind` remains a self-contained, in-process library + CLI (`blind-cli` + `blind-ffi`) with embedded SQLite WAL (`blind-store`) and zero external service dependencies.

## Consequences
- `Blind` achieves exact parity on `Blind-A3` hard algebraic, BigInt, hierarchy, and compiler edge cases while remaining strictly under `1,000 LOC` per source file with zero external daemons or dual-engine drift.
- Existing SQLite v3 databases automatically upgrade their `matrices` encodings and gain `d0_entries` on open under `SCHEMA_VERSION = 4`.
- `.xd` script evaluation is protected against import amplification, oversized source/statement DoS, and unoptimized AST blowup by default while preserving `max_instructions=None` for explicit unbounded runs.
