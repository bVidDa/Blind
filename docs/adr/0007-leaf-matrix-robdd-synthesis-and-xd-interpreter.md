# ADR 0007: Canonical `LeafMatrix` ROBDDs, Matrix Synthesis, Direct `.xd` Interpretation & Multi-Stage CRT Relays (v0.4.0)

## Context
In v0.3.0:
1. `.xd` expression and script evaluation (`compile_expression`, `run_script`) compiled every compound expression into a single monolithic PID via destructive tree inlining (`compile_parsed_expression`), inflating tree width/depth and forcing the Rust engine to decode and analyze large composite PIDs instead of reusing cached per-program `RegionIr` entries.
2. `GuardFlowPlan` deduplicated active-op matrices per program (`active_matrices`), but guarded D0 programs with distinct syntactic instruction orders or redundant guards could not share canonical transition semantics across PIDs or sublanguages, nor was there a direct inverse-synthesis path from matrices or canonical guarded specifications back to `pid-tree-v1` PIDs.
3. Orthogonal `blind census` executed single-threaded without structural quotient compression metrics.
4. Remaining `32b`/`64b` L0 frontier PIDs (e.g. `196501`), cross-pass dead instructions, read-only guards, guarded flat-delta child calls (`526`/`528`/`570`), depth-2+ `PureD0Tree` calls, and cascaded multi-stage pulse relays (`dormant_delta_crt_1M_steps`) still left large structural and asymptotic gains unexploited.

## Decision

### 1. Direct PID-Backed `.xd` RPN Expression Interpreter (`python/blind_tipl/compiler/`)
- **`expressions.py` (`read_expression`, `evaluate_parsed_expression`, `evaluate_expression`)**: parses `.xd` expressions into an RPN action tuple (`int` literals, `_Global`, `_Invoke`) and evaluates them directly on a value stack by invoking `Program.evaluate(pool, args, max_instructions=...)` on each constituent `Program` PID.
- **`script.py` (`run_script`)**: validates scripts into `_Expression` action tuples and executes statements via `evaluate_parsed_expression(..., all_outputs=True)`.
- **`programs.py` (`Program._analyzed`, `_ANALYZED_CACHE`)**: caches native `AnalyzedProgram` handles in a `WeakKeyDictionary` keyed by `Pool` instance and `(pid, max_instructions)`, avoiding repeated FFI `analyze` calls across expressions.
- **`compile_expression` / `compile_parsed_expression`**: retained intact for explicit monolithic PID compilation (and `optimize.minimize`).

### 2. Exact D0 Matrix Synthesis & Canonical `LeafMatrix` ROBDD (`d0/synthesis.rs`, `d0/leaf_matrix.rs`)
- **D0 Matrix Synthesis (`crates/blind-core/src/d0/synthesis.rs`)**:
  - `synthesize_matrix`: synthesizes an exact unguarded D0 program (`MatrixSynthesis { ops, pid, width, auxiliaries, indexmap }`) realizing `diag(mat, 0_aux)` on `0..n` in $O(\log M)$ instructions using `emit_col_binary_doubling` + `emit_fanout_move` (erasing auxiliaries up front, banking inputs, using doubling scratches `s0`/`s1` and fanout scratch `fan` when fanout $\ge 3$).
  - `shortest_matrix_word`: exact fixed-dimension (`1 <= n <= 4`, `0` auxiliaries) BFS over `FlatMat4([u128; 16])` finding a minimal-length unguarded D0 word whenever at least one row is zero, repairing untouched principal coordinates via `ensure_all_principal_touched`.
- **Canonical `LeafMatrix` ROBDD & Closed Language (`crates/blind-core/src/d0/leaf_matrix.rs`)**:
  - `compile_leaf_matrix`: backward-slices guard- and target-relevant variables (up to `max_relevant_vars`), groups positivity masks by active instruction signature into `NatMatrix` leaves, and reduces into a canonical ordered ROBDD (`LeafNode::Leaf` / `LeafNode::Branch`) with 128-bit `LeafMatrixHash`.
  - **Closed language**: `format_leaf_matrix` and `parse_leaf_matrix` round-trip canonical `lm(width=N) { let L0 = ...; let B0 = ...; if vK ? ... : ... }` expressions and normalize arbitrary out-of-order branches via `BddBuilder::bdd_branch`.
  - **Zero-constant-1 inverse synthesis (`synthesize_leaf_matrix`)**: lowers any `LeafMatrix` back to a canonical guarded D0 PID under `Limits::d0()` by copying branch conditions into `cond_var` scratches, routing per-node banks through guarded `if_pos` / unguarded `if_zero` transfers, and emitting `emit_col_binary_doubling` leaves with zeroed auxiliaries.

### 3. ROBDD `Pool` Sharing, SQLite v3 `reverse_pids`, and Synthesis Surfaces (`pool.rs`, `blind-store`, `blind-ffi`, `blind-cli`)
- **`Pool` ROBDD Sharing (`crates/blind-core/src/pool.rs`)**: caches compiled `LeafMatrix` instances (`MAX_LEAF_REL_VARS = 8`) in `leaf_matrices` and keys `guard_flows` by `GuardKey::Leaf(LeafMatrixHash)` (falling back to `GuardKey::Ir(IrHash)` above 8 relevant guard variables), sharing `GuardFlowPlan`s across syntactically distinct PIDs with identical guarded semantics.
- **SQLite `SCHEMA_VERSION = 3` (`crates/blind-store/src/schema.rs`, `lib.rs`)**: adds `reverse_pids (kind INTEGER NOT NULL, hash BLOB NOT NULL, min_pid_dec TEXT NOT NULL, updated_at INTEGER NOT NULL, PRIMARY KEY (kind, hash))` mapping `MatrixHash` (`kind = 1`) and `LeafMatrixHash` (`kind = 2`) to their smallest observed canonical PID, with dirty incremental saves, load hydration, and orphan cleanup in `prune_lru`.
- **FFI, CLI & Python API**:
  - `crates/blind-ffi/src/synth.rs`: exports `blind_synth_matrix_json`, `blind_leaf_matrix_json`, `blind_synth_leaf_matrix_json`, and `blind_pool_lookup_reverse_pid`.
  - `crates/blind-cli/src/main.rs`: adds `synth-matrix` (`--matrix`, `--shortest`, `--max-ops`, `--json`) and `leaf-matrix` (`<pid>`, `--l0`, `--d0`, `--depth`, `--resynth`, `--json`).
  - `python/blind_tipl/__init__.py`: exposes `synthesize_matrix`, `leaf_matrix`, `synthesize_leaf_matrix`, `Pool.lookup_matrix_pid`, and `Pool.lookup_leaf_matrix_pid`.

### 4. L0 Cross-Pass Pruning, Frontier Linear Resolve, Guarded Hierarchy Dispatch & CRT `RelayStack`
- **Cross-Pass & Frontier L0 (`blind-ir/src/decompose.rs`, `blind-core/src/l0/phase.rs`, `l0/resources.rs`)**:
  - `post_pass1_mz_inv` and `prune_post_pass1` compute variables guaranteed zero after pass 1 and prune dead ops for passes $k \ge 2$ (`PostPass1PrefixL0` and `has_finite_prefix_to_covered` in `census.rs`).
  - `resolve_unguarded_linear_pass` resolves unguarded delta passes to exact `NatMatrix` transfers whenever every delta `(a, b)` has comparable symbolic linear rows ($L[a] \le L[b]$ or $L[b] \le L[a]$ componentwise under `mz_entry`), eliminating iterative simulation on PIDs such as `196501`.
  - `strip_readonly_guards` and `is_parametric_guard_covered` eliminate or case-split unwritten guard variables statically and at runtime.
- **Hierarchy Fast Dispatch (`blind-core/src/hierarchy/mod.rs`, `inductive.rs`, `lift.rs`)**:
  - `try_eval_autonomous_calls` detects and prunes statically dead calls (`is_dead_call`) before autonomous extraction.
  - `eval_pure_d0_tree_const_timer` and `eval_pure_d0_tree_matrix` fold depth-2+ `PureD0Tree` calls with verified constant timers (`build_model_inner`, `verify_timers`, plus 1-step peel).
  - `step_flat_delta_call_symbolic` accelerates guarded flat delta child calls (e.g. `GeneralHierarchical` PIDs `526`, `528`, `570`) inside symbolic inductive evaluation when a child stabilizes or zeroes its guard after one pass.
- **Multi-Stage CRT `RelayStack` (`crates/blind-core/src/d0/crt.rs`, `guard_flow.rs`)**:
  - `RelayStack` (`intern_prim`, `intern_comp`) and `solve_relay_cycles` compress cascaded periodic pulse relays in `GuardFlowPlan::try_relay_compress` into hierarchical `RelayNode` trees using $O(\log K)$ `mat_pow_u64` / `mat_mul_u64` transitions and `RelayQueryCtx::scan` CRT residue alignment.
- **Parallel & Quotient Census (`crates/blind-core/src/census.rs`)**:
  - `run_census_with_options` parallelizes ranges (`count >= 20_000` or `--threads N`) via `std::thread::scope` and computes `QuotientSummary` (`--quotient`) over `PureD0Unguarded` (`NatMatrix::hash`) and `GuardFlowD0` (`LeafMatrixHash` for `<= 8` relevant guard variables, `IrHash` otherwise).

## Consequences
- Compound `.xd` scripts and expressions execute directly via cached PID calls without monolithic PID bloat, while `compile_expression` remains available when a single PID is explicitly desired.
- Guarded D0 programs share canonical ROBDD `LeafMatrix` plans across syntactic variants, persist minimal reverse PIDs in SQLite v3, and support bidirectional matrix/ROBDD synthesis from CLI, FFI, and Python.
- Cascaded CRT pulse relays, `32b`/`64b` linear-pass L0 frontiers, guarded flat-delta hierarchy calls, and multi-threaded 1M+ quotient censuses all clear differential oracle parity without adding any heuristic `Never` paths.
