# ADR 0012: Engine Composition, Structural `inspect`, Universal `Never`, Fast Census/WAL, Quotient Sequence Search & Stdio MCP (`v1.2.0`)

## Context
Following `v1.1.0` (ADR 0011), six architectural opportunities remained across Waves 21–26:
1. **Engine Composition & Derived-IR Caching (Wave 21):** Synthesized/lowered IRs in `macro_lower.rs` and `partial_auto.rs` bypassed the warm `Pool` cache via ephemeral scratch `Pool::new` instances (`tanda4_alt_2p96` `50.7 us`, `PID 4293974908` `3,163 us`), inner `Call` components lacked WCC splitting and symbolic `k`-state-idempotent lowering, `L1`-only `child.flat_ops()` checks blocked `L2+` composition, and L0 lacked directed SCC condensation DAG evaluation, multi-layer `GradingPlan` peeling, O(1) super-cycle reservoir leaps, and triangular D0 SCC powering.
2. **Residual L0 Frontier & Structural Radiograph (Wave 22):** `1..1M` L0 retained `7` conserved unguarded/reflection `GeneralL0` PIDs (including `PID 656899` at `2,698 us` for `T = 2^96`), 32-bit L0 retained `843` `GeneralL0` PIDs, and users/agents lacked a fast, simulation-free structural certificate (`Pool::inspect`) summarizing a PID's sublanguage, variable roles, SCC DAG, growth laws, mortality partition, and solver recipe.
3. **Universal Date-Only `first_zero_until` & Sound `StopResult::Never` Composition (Wave 23):** Wide or exponentially growing D0/GuardFlowD0 programs could hit `BitBudget` on `first_zero_until` at $T = 2^{96}$ despite boolean support orbits deciding the stop date without materializing $M^T v$, L0 stop solvers were not universally wired into `Pool::first_zero_until`, proven `StopResult::Never` certificates were dropped at `pair_phases`/`resources`/`lift`/`feedback_clock`/`feedback_split` boundaries, and `clocks.rs` aborted autonomous call peeling on child `UpTo(rem)`.
4. **Instant `.xd` Scripts, Turbo Incremental WAL v5, Zero-Heap Stack L0 Census & RAM Compaction (Wave 24):** Whole `.xd` scripts spent `165–200 us` resolving paths and re-parsing import-free scripts, incremental `SyncMode::Normal` WAL flushes spent `~11–13 ms` in close auto-checkpointing, L0 census allocated heap structures per PID, and `PortSignature` / `EvictHeap` / `NatMatrix` carried avoidable per-entry RAM overhead.
5. **Deterministic Quotient Sequence Search & Algorithmic Probability Atlas (Wave 25):** Searching PID space by observed orbits or I/O pairs required a deterministic quotient index that collapses provably equivalent syntactic clones and ranks candidates and divergence predictions using exact zero-float dyadic Solomonoff prior weights $\sum 2^{-\text{bit\_len}(p)}$.
6. **Exact Quadratic Algebraic Ring, `PositiveFirClock` Companion Ladder & Zero-Dep Stdio MCP Server (Wave 26):** Degree-2 linear recurrences and `PositiveFirClock` (`pos_fir_h4_T100` `115.8 us`) needed exact zero-float algebraic powering / companion ladders, and AI/IDE clients needed a zero-extra-dependency newline-delimited JSON-RPC 2.0 stdio MCP server (`blind mcp`) exposing bounded, paginated Blind tools over a persistent warm `Pool` + WAL v5 cache.

## Decision

### 1. Derived-IR Unified `Pool` Caching, WCC Call Split, `L2+` Barrier Lifting & L0 SCC Condensation DAG (Wave 21)
- **Canonical vs. Derived `IrHash` Persistence Split (`crates/blind-core/src/pool/{mod,persist,l0_cache,evict}.rs`, `hierarchy/{macro_lower,partial_auto,lower,quotient,summary,mod}.rs`):**
  - Tracks `canonical_irs: FxHashSet<IrHash>` plus RAM-only `ephemeral_matrices`/`ephemeral_supports` so lowered/residual IRs reuse warm `Pool` caches without ever dirtying SQLite v5 rows or incrementing `load_selected` miss counters (`SCHEMA_VERSION = 5` preserved 100%).
  - Deletes ephemeral scratch `Pool::new` paths in `macro_lower.rs`/`partial_auto.rs`, caches `PartialAutoPlan` and lazy `L0PlanExt::Wave18` once per `L0Plan`, adds stack `u64` fixed-point/period-2 checks in `probe_fast_deg12`, and lifts `L1`-only `child.flat_ops()` barriers across `clocks.rs`, `feedback_split.rs`, `siblings.rs`, `lift.rs`, and `summary.rs`.
- **Inner-`Call` WCC Splitting & Symbolic `k`-State-Idempotent Lowering (`hierarchy/call_split.rs`, `macro_lower.rs`):**
  - Splits disconnected flat `Call` components via `split_flat_call_wccs` / `try_partial_wcc_split` and certifies exact signed `i128` cone-splitting $F^{k+1}(x) = F^k(x)$ ($k \in \{1, 2, 3\}$) across all reachable guard/delta cones.
- **Directed L0 SCC Condensation DAG, Multi-Layer Grading & O(1) Super-Cycle Leaps (`l0/scc_dag.rs`, `l0/{periodic_block,grading,resources,res_fast,returns,dynamic}.rs`, `d0/scc.rs`):**
  - Adds block-triangular Tarjan SCC powering (`TriBlock`/`TriMat` in `d0/scc.rs`) and `l0/scc_dag.rs` solving `OuterD0DownstreamCore` and upstream-to-downstream delta SCC chains.
  - Extends `GradingPlan` to peel across all `0..=4` layers with `GuardFlowPlan` dormancy jumps, adds O(1) constant-debit super-cycle division leaps in `res_fast.rs`, fixed-point read-only guard pruning in `returns.rs`, and period `1..=2` `GeoExpr` in `dynamic.rs`.

### 2. Symbolic Piecewise-Affine Cone Unrolling & Structural PID Radiograph `Pool::inspect` (Wave 22)
- **Piecewise-Affine Cone Unrolling (`crates/blind-core/src/l0/cone_unroll.rs` + helpers, `census.rs`):**
  - Performs read-only guard cofactoring ($\le 5$ guards), `write_only` sink linear projection, and exact zero-float `i128` `1..=3`-pass cone unrolling certifying both $k$-step core idempotence with constant sink velocity and 1-Euclidean modulo reduction + period-2 reflection ($c \bmod A$, $r \leftrightarrow A - r$, closing `PID 656899` and eliminating remaining `1..1M` `GeneralL0` cases).
- **Simulation-Free Structural PID Radiograph (`crates/blind-core/src/inspect.rs`, `blind-cli/src/inspect_cmd.rs`, `blind-ffi/src/inspect_ffi.rs`, `blind-py/src/inspect_py.rs`, `python/blind_tipl/{_native,_bridge}.py`):**
  - Adds `Pool::inspect` / `Pool::inspect_ir` returning a `serde::Serialize` `ProgramCertificate` (`canonical_pid`, `is_canonical`, `minimal_sublanguage`, `ir_hash`, `quotient_hash`, `min_known_pid`, `width`, `depth`, `op_count`, `var_roles`, `components` SCC DAG with algebraic `growth_law` / `lyapunov_grading` / `essential_guards`, zero-heuristic `immortal_never_vars` / `finite_mortal_vars` / `conditional_stop_vars`, and `solver_recipe`) in `< 0.5 ms` (`~66.5 us` avg across 200 PIDs).
  - Exposed via `blind inspect <pid> [--l0|--d0|--depth N|--json]`, C ABI `blind_pool_inspect_json` / `blind_pool_inspect_program_json`, and Python `Pool.inspect(...)` / `AnalyzedProgram.inspect()` with 100% PyO3 and `BLIND_FORCE_CTYPES=1` parity.

### 3. Universal Date-Only `first_zero_until` & Proven `StopResult::Never` Composition (Wave 23)
- **Date-Only Zero-Materialization & Backward Cone-CRT (`crates/blind-core/src/pool/stop_fast.rs`, `d0/support.rs`, `hierarchy/stop.rs`):**
  - Slices `SupportGraph` to the backward dependency cone of `stop_var` (`SupportMatrix::{backward_cone_u64, backward_cone, restrict_to_cone_u64}`, `first_zero_cone_crt`) so unrelated exploding/high-period components never stall or overflow `first_zero_until`.
  - Resolves `PureD0` / `GuardFlowD0` / `LinearPass` / `PostPass1::LinearAfterOne` stop dates purely from boolean support orbits without computing $M^T v$ (eliminating `BitBudget` failures at $T = 2^{96}$), and wires `l0::bounds::{try_eval_core_quotient_first_zero, first_zero_saturated}` into `Pool::first_zero_until`.
- **Sound `StopResult::Never` Propagation & `clocks.rs` `UpTo(rem)` Cascade (`l0/{pair_phases,resources}.rs`, `hierarchy/{lift,feedback_clock,feedback_split,clocks,mod,partial_auto}.rs`):**
  - Propagates strictly mathematically proven `StopResult::Never` across all five composition boundaries (never promoting `BitBudget`, timeouts, or horizon cutoffs), upgrades `ClockQuery::sample_orbit` to distinguish proven `Never` from bounded `UpTo(horizon)`, and maps child `UpTo(rem)` cleanly in `resolve_autonomous_child_stop`.

### 4. Instant `.xd` Scripts, Turbo Incremental WAL v5, Zero-Heap L0 Fast Census & Codec/D0/RAM Polish (Wave 24)
- **Instant `.xd` Whole-Script Execution (`python/blind_tipl/compiler/script.py`, `crates/blind-py/src/pool.rs`):**
  - Defers `Path(path).resolve()` until scanned tokens actually contain `import`, caches validated import-free `(source, work_limit)` ASTs via `@lru_cache(maxsize=128)` preserving identical `CompileError`, anti-DoS `work_limit`, and `optimize=True/False` semantics, and adds lock-free `AtomicBool` `is_open` check for `PyPool._ptr`.
- **Turbo Incremental SQLite WAL v5 Flush (`crates/blind-store/src/{fast_io,lib}.rs`, `tests/wave24_incremental_wal.rs`):**
  - Under `SyncMode::Normal` when `<path>-wal` `< 4 MiB`, enables `SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE` (leaving `SyncMode::Full` full close-checkpoint durability untouched), makes `open_readonly_fast` WAL-read-safe (`READ_WRITE | NO_MUTEX` + `NO_CKPT_ON_CLOSE` + `PRAGMA query_only = ON` when `-wal` exists, with `READ_ONLY` OS-permission fallback), and skips redundant 6-table scans on incremental delta saves while keeping `payload_bytes` exact.
- **Zero-Heap Stack-Bitmask L0 Fast Census & RAM Compaction (`crates/blind-core/src/l0/fast_census.rs`, `blind-ir/src/{ir,lower}.rs`, `blind-core/src/pool/evict.rs`, `d0/{matrix,unipotent,power}.rs`, `blind-codec/src/codec.rs`):**
  - Adds stack-only `u64`-bitmask `l0/fast_census.rs` (`95.7%` 64-bit hit rate, `0` diff across `315,000` PIDs, `2.54M PIDs/s` 1t / `16.47M PIDs/s` 16t).
  - Adds inline `u64` `PortSignature` bitmasks, 16-slot inline `EvictHeap` touch coalescing, and `NatMatrix` compaction (`-17.1%` to `-22.9%` `Pool` RAM).
  - Upgrades `blind-codec` with in-place `div_rem_u64_assign` + `u128`/`u64` hardware loop, generalizes `UnipotentPlan` to repeated-root Jordan $(rI + N)^T$ ($r \ge 1$), and searches low-degree minimal polynomials ($d \in 2..=4$, width `5..=16`) before full Faddeev–LeVerrier.

### 5. Deterministic Quotient Sequence Search & Algorithmic Probability Atlas (Wave 25)
- **Rust Core (`crates/blind-store/src/seq_search.rs`, `tests/wave25_seq_search.rs`):**
  - Implements `SequenceAtlas`, `QuotientCluster`, and exact zero-float `DyadicWeight` (`weight_mantissa: u128`, `weight_exp_shift: u32`) with exact integer addition, MSB-aligned `Ord`, reduced ratio formatting, and exact integer-scaled decimal/posterior formatting.
  - Collapses provably equivalent syntactic clones (identical `NatMatrix`, `LeafMatrix`, pruned `IrHash`, or `IrHash`) and supports both `query_orbit` (orbit prefix matching + ranked next-step divergence predictions) and `query_io` (multi-step I/O pair matching + ranked `probe_input` divergence predictions) without altering `SCHEMA_VERSION = 5`.
- **CLI & Python Surfaces (`crates/blind-cli/src/search_cmd.rs`, `python/blind_tipl/search.py`, `python/blind_tipl/__init__.py`):**
  - Exposes `blind search-seq` (human table + `--json`) and Python `SequenceAtlas` / `search_sequence` using exact `int`/`fractions.Fraction` dyadic weights with 100% PyO3 and `BLIND_FORCE_CTYPES=1` parity.

### 6. Exact Quadratic Algebraic Ring, `PositiveFirClock` Ladder & Zero-Dep Stdio MCP Server (Wave 26)
- **Quadratic Algebraic Ring & `PositiveFirClock` Companion Ladder (`crates/blind-core/src/l0/{algebraic_ring,positive_fir}.rs`, `tests/wave26_algebraic_ring.rs`):**
  - Adds exact zero-float powering in $\mathbb{Z}[z]/(z^2 - pz + q)$ under `BitBudget` with exact threshold-crossing solvers and precompiled companion power ladders in `PositiveFirClock` scaling cleanly to $T = 2^{96}$.
- **Zero-Extra-Dep JSON-RPC 2.0 Stdio MCP Server (`crates/blind-cli/src/mcp.rs`, `tests/wave26_mcp.rs`):**
  - Exposes `blind mcp [--db cache.sqlite] [--max-ram-mb 256]` over `std::io::{BufRead, Write}` + workspace `serde_json` (zero new crates), holding a persistent warm `Pool` + optional WAL v5 `DiskStore` across `initialize`, `notifications/initialized`, `ping`, `tools/list`, and `tools/call`.
  - Provides 6 bounded/paginated tools (`limit`/`offset`/`max_digits`): `blind_evaluate`, `blind_first_zero`, `blind_inspect`, `blind_search_sequence`, `blind_census`, and `blind_synth_matrix`.

## Soundness Invariants
1. **Immutable `pid-tree-v1` & `SCHEMA_VERSION = 5`:** Zero wire-format or schema breaks; `SyncMode::Full` retains full close-checkpoint durability; derived/ephemeral IRs never pollute SQLite v5 persistence or `load_selected` miss counters.
2. **Zero Floats in Exact Arithmetic & Probability Weights:** All cone unrolling, quadratic ring arithmetic, minimal polynomials, `DyadicWeight` / `Fraction` Solomonoff weights, and mortality proofs use pure exact integer/rational arithmetic.
3. **Zero Heuristic `StopResult::Never`:** Every `Never` result across `d0`, `l0`, `hierarchy`, and `Pool::inspect` is backed by a verified inductive invariant; `BitBudget` and horizon cutoffs emit `UpTo` or `BudgetExceeded`.
4. **Zero-Bloat & `< 1,000` LOC Discipline:** Zero new external crate dependencies; every tracked `.rs`, `.py`, and `.html` file remains strictly `< 1,000` raw lines, `wasm32-unknown-unknown` builds clean, and PyO3 + `BLIND_FORCE_CTYPES=1` maintain 100% parity.

## Consequences & Final `v1.2.0` Gate Metrics
- **Final `v1.2.0` Full Benchmarks (`benchmarks/run.py --mode full` vs `v1.1.0`, `2.077x` overall geomean, `0` suite regressions `> 2%`):**
  - Suite geomeans: `d0_core` `0.991x`, `l0_deltas` **`1.545x`** (`loops_1879_2402_2420_T500` `12.90 -> 2.20 us`, `5.86x`), `hierarchy_xd` **`4.370x`** (whole `.xd` scripts `165–200 us -> 9.8–13.0 us`, `12.7x–19.3x`), `mnemotechnics` **`2.058x`** (`50_plus_10_incremental_delta_save` `12.90 -> 2.27 ms`, `5.67x`; `attached_wal_incremental_flush_10` `10.92 -> 1.60 ms`, `6.82x`; RAM `64.2 -> 56.8 KiB`, `-11.5%`), `throughput_corpus` `0.999x` (`134.60 us`, `1.486M PIDs/s`, RAM `196.0 -> 146.5 KiB`, `-25.3%`).
- **Final `v1.2.0` Head-to-Head vs `Blind-A3 v8` (`benchmarks/compare_a3.py --mode full`):**
  - **`27/27` parity OK, `0` timeouts, Geometric mean speedup (A4/A3): `9.65x`** (up from `5.92x` in `v1.1.0`).
  - Highlights: `tanda4_alt_2p96` **`2.40 us`** (`42.02x` vs A3, `21.1x` vs `v1.1.0`), `pos_fir_h4_T100` **`24.40 us`** (`23.98x` vs A3, `4.75x` vs `v1.1.0`), `fb_root_samples_nested` **`33.40 us`** (`4.60x` vs A3), `l0_18446744073689374622_T1e6`/`T1e18` **`1.50 us`** (`45.1x`/`46.3x` vs A3), `coexist_1039958`/`5535814` **`0.90 us`** (`29.6x`/`25.8x` vs A3).
- **Final `v1.2.0` 6×1M Censuses (`blind.exe census`, zero decode errors):**
  - **L0 `1..1M`:** **`17.32 ms` (`57.75M PIDs/s`, `25.6x` vs `v1.1.0`)**, **`0 GeneralL0` (`100.0000%` closed)** (`7 ConeClosedL0`).
  - **L0 32-bit (`4,293,967,296..+1M`):** **`80.50 ms` (`12.42M PIDs/s`, `5.90x` vs `v1.1.0`)**, `GeneralL0` **`843 -> 181` (`-78.53%`, `99.9819%` closed)** (`662 ConeClosedL0`).
  - **L0 64-bit (`18,446,744,073,708,551,616..+1M`):** **`721.34 ms` (`1.39M PIDs/s`, `1.43x` vs `v1.1.0`)**, `GeneralL0` **`7,417 -> 2,047` (`-72.40%`, `99.7953%` closed)** (`5,370 ConeClosedL0`).
  - **Canonical `1..1M` `--quotient`:** **`300.00 ms` (`3.33M PIDs/s`, `1.56x` vs `v1.1.0`)**, **`0 GeneralHierarchical` & `0 GeneralL0` (`100.0000%` closed)**.
  - **Canonical 32-bit `--quotient`:** **`494.03 ms` (`2.02M PIDs/s`, `1.36x` vs `v1.1.0`)**, `GeneralHierarchical` **`850 -> 441` (`-48.12%`)**, `GeneralL0` **`201 -> 49` (`-75.62%`)**.
  - **Canonical 64-bit `--quotient`:** **`1,500.95 ms` (`666k PIDs/s`)**, `GeneralHierarchical` **`7,875 -> 3,354` (`-57.41%`)**, `GeneralL0` **`1,365 -> 428` (`-68.64%`)**.
- **Test & Static Verification:** `0` tracked `.rs`/`.py`/`.html` files `>= 1,000` LOC (max `998`), `ruff check .`, `cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `wasm32-unknown-unknown`, `cargo test --workspace --release -- --test-threads=1` (100% PASS), Python `unittest` **56/56 PASS (0 skips)** under both PyO3 and `BLIND_FORCE_CTYPES=1`.
- Complete measured tables are recorded in [`docs/BENCHMARKS.md`](../BENCHMARKS.md).
