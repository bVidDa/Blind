# ADR 0010: PyO3 `_core`, SQLite WAL v5 + `DiskWindow`, L2+/L0 Frontier & `v1.0.0` Release

## Context
Following `v0.6.0` (ADR 0009), empirical runtime profiling and 1M/32-bit/64-bit PID census audits ([`docs/ROADMAP_WAVES_13_16.md`](../ROADMAP_WAVES_13_16.md)) identified four architectural gaps separating Blind from a production `v1.0.0` release:
1. **FFI & Persistence Overhead (Wave 13):** `ctypes`/`libffi` per-call trampolines and BigInt marshaling dominated short-horizon evaluations (`pid7_hot_stop`, `unipotent_12var_T2p512`); SQLite `SCHEMA_VERSION = 4` did not persist `MatrixPowerCache` ladders/plans or hierarchical `HierEntry` descriptors; and `blind repl` eagerly loaded the whole DB on startup and rewrote on exit.
2. **Hierarchical L2+/L3+ Reuse & Coupling (Wave 14):** `ChildSummary` only cached flat unguarded `PureD0` children, leaving `PureD0Tree`, `GuardedD0`, `AffineDelta`, `CachedLowerPlan`, and `CachedProjCycle` unshared; `feedback::SymReplay` aborted on nested calls and `period > 1` `STOP` queries; and interacting non-identical sibling `CallNode`s lacked a coupled phase solver.
3. **L0 32-bit/64-bit Frontier (Wave 15):** Residual `GeneralL0` and `ResourceLoopMixed` frontier cases lacked rank-4 non-coexistence prefix peeling, `RATE`/`LADDER` and core-quotient cycle certificates, generalized gap-signed pair-phase compression, and `GuardFlowPlan`-projected `(M, debit)` phase doubling.
4. **Scale Verification, Local UI & Multi-OS Packaging (Wave 16):** `v1.0.0` required a 100,000-PID SQLite v5 WAL crash/scale audit, a zero-bloat local UI for matrix/ROBDD synthesis and reverse lookup, `wasm32-unknown-unknown` verification, and reproducible `abi3-py310` wheels + standalone CLI binaries.

## Decision

### 1. PyO3 `abi3-py310` Bridge (`crates/blind-py`), SQLite WAL v5 & `DiskWindow` (Wave 13, `v0.7.0`)
- **`crates/blind-py` (`blind_tipl._core`):** Exposes `Pool`, `AnalyzedProgram`, `Limits`, `EvalResult`, `StopResult`, `decode`, `encode`, `translate`, `census`, `batch_apply`, and matrix/ROBDD synthesis directly via PyO3 `abi3-py310` (`maturin`), supporting GIL-free (`py.allow_threads`) codec/eval/census work, `num-bigint` conversion, `WeakKeyDictionary` compatibility, and 2D `uint64` buffer-protocol (`memoryview`/NumPy) batching. `python/blind_tipl/__init__.py` selects `_core` by default and falls back automatically to `blind_tipl._bridge` (`ctypes` `blind-ffi`) when `_core` is absent or `BLIND_FORCE_CTYPES=1` is set.
- **`crates/blind-store` (`SCHEMA_VERSION = 5`) & `crates/blind-core/src/pool/persist.rs`:** Cleanly bumps `PRAGMA user_version` to `5` (`power_hier.rs`), extending `d0_entries` with `SLOT_POWER_PRODUCT` (`1`), `SLOT_POWER_DOUBLING` (`2`), `SLOT_POWER_PLAN` (`3`), and `SLOT_POWER_BASIS` (`4`) alongside `SLOT_SUPPORT_ORBIT` (`5`), `SLOT_FIRST_ZERO` (`6`), and `SLOT_LEAF_OR_GUARD` (`80`), and adding `hier_entries` (`SLOT_HIER_DAG = 100`, `SLOT_HIER_STOP = 101`, `SLOT_HIER_PAYMENT = 102`, `SLOT_HIER_ORBIT = 103`). `DiskStore::load_selected` hydrates the full transitive closure on demand.
- **`DiskWindow` (`crates/blind-store/src/window.rs`) & `crates/blind-cli/src/repl.rs`:** Bounds REPL WAL growth with a `64`-PID delta flush window (`DEFAULT_WINDOW_PIDS = 64`), non-blocking `wal_checkpoint(TRUNCATE)` at `>= 4 MiB` with `+16` retry backoff, lazy `load_selected`, `--batch`, `--preload-first`, `--sync normal|full`, and `blind_pool_attach_disk_ex` in `crates/blind-ffi/src/fast.rs`.

### 2. Hierarchy Alpha-Quotient Reuse, L2+ Symbolic Composition & Ordered Siblings (Wave 14, `v0.8.0`)
- **`crates/blind-core/src/hierarchy/quotient.rs` (`summary.rs`, `pool/evict.rs`):** Adds alpha-normalized 128-bit `QuotientKey` / `QuotientSummary` caching across `PureD0`, `GuardedD0` (via `GuardKey::Leaf`), `PureD0Tree` (`PureD0TreeEntry`), and `AffineDelta`, plus `CachedLowerPlan` and `CachedProjCycle` inside `HierEntry` under `Pool` LRU governance.
- **`crates/blind-core/src/hierarchy/l2_compose.rs` (`feedback.rs`, `inductive.rs`):** Extends symbolic replay composition to degree `1..=4` `NewtonPoly` across nested L2+ `CallNode` bodies (`sym_eval_call_poly`) and lifts `period > 1` `STOP` bailouts via `try_proj_cycle_multi_phase` (`period = 2..=8`).
- **`crates/blind-core/src/hierarchy/siblings.rs` (`clocks.rs`, `mod.rs`):** Detects `2..=8` interacting non-identical sibling `CallNode`s sharing coordinates under a flat controller and evaluates `(prefix, cycle)` quota schedules with `stop_variable` orbit support.

### 3. L0 Rank-4 Coexistence, `Rate`/`Ladder` Bounds, Pair Phases & `res_fast` (Wave 15, `v0.9.0`)
- **`crates/blind-ir/src/coexistence.rs` & `crates/blind-core/src/l0/bounds.rs`:** Implements rank-4 non-coexistence fixed-point analysis (`cook_coexistence`, `recognize_coexistence`, `prune_coexistence_prefix`, `<= 32` passes) wired into `blind-ir` and `census.rs`, and extends `l0/bounds.rs` with `BoundKind::Rate`, `BoundKind::Ladder`, and finite core-quotient cycle evaluation (`compute_core_quotient_slice`, `try_eval_core_quotient_first_zero`).
- **`crates/blind-core/src/l0/pair_phases.rs` (`l0/pair.rs`):** Implements generalized gap-signed pair-phase compression (`PairPhasePlan`) with resource debit operators and phase-cycle doubling.
- **`crates/blind-core/src/l0/res_fast.rs` (`l0/resources.rs`, `l0/phase.rs`):** Projects non-reservoir `u_vars` onto `GuardFlowPlan` phase blocks and applies `(M_cyc, debit_cyc)` doubling and `CycleRate` mean-rate shortcuts for `ResourceLoopMixed`.

### 4. 100k WAL Audit, Loopback `blind ui` & Multi-OS Packaging (Wave 16, `v1.0.0`)
- **100k Scale & Crash Audit (`crates/blind-store/tests/scale_100k.rs`, `benchmarks/console_session.py`):** Validates `100,000`-PID SQLite v5 WAL indexing, selective hydration latency, `0` cold-restart misses across v5 caches, `prune_lru` + `checkpoint_truncate`, `SyncMode::Full` rollback + `PRAGMA quick_check = ok`, and `0` written bytes on hot repeat.
- **Zero-Bloat Local UI (`crates/blind-cli/src/ui.rs`, `ui.html`, `tests/test_cli_ui.py`):** Serves a single-file embedded HTML/CSS/JS Matrix→PID and ROBDD `LeafMatrix` workbench strictly on loopback `127.0.0.1` over pure `std::net::TcpListener` with zero external HTTP crates or external services.
- **CI, `wasm32` & Release Packaging (`.github/workflows/{ci,release}.yml`):** Enforces `ruff check`, `cargo fmt`, `cargo clippy -D warnings`, `cargo check -p blind-core --target wasm32-unknown-unknown`, `cargo test --workspace`, PyO3 `_core` + `BLIND_FORCE_CTYPES=1` parity, and builds `MIT OR Apache-2.0` `maturin` `abi3-py310` wheels (`manylinux_2_28_x86_64`, `manylinux_2_28_aarch64`, `win_amd64`, `macosx_universal2`), standalone `blind` CLI binaries, clean-venv wheel smoke tests, and `SHA256SUMS`.

## Explicitly Rejected Patterns
Preserving [`AGENTS.md`](../../AGENTS.md) and [`ROADMAP_WAVES_13_16.md`](../ROADMAP_WAVES_13_16.md) §7:
1. **External `pid_service` Daemons (MariaDB / MCP / TLS Queue):** Rejected in favor of loopback-only `std::net::TcpListener` `blind ui`.
2. **Emscripten C++/GMP Wasm & LGPL Redistribution:** Rejected in favor of pure `MIT OR Apache-2.0` Rust verified with `cargo check -p blind-core --target wasm32-unknown-unknown` and `maturin` `abi3-py310` wheels.
3. **Perpetual SQLite `v1→v2→v3→v4→v5` Migrators:** Clean `SCHEMA_VERSION = 5` break (`PRAGMA user_version`) instead of unbounded migration chains.
4. **Files > 1,000 LOC:** Every new Rust, Python, and HTML source file stays strictly below `1,000 LOC` via orthogonal submodules (`hierarchy/{quotient,l2_compose,siblings}.rs`, `blind-ir/src/coexistence.rs`, `l0/{pair_phases,res_fast}.rs`, `blind-cli/src/ui.{rs,html}`).

## Consequences
- `Blind` ships `v1.0.0` with a single `MIT OR Apache-2.0` Rust engine, zero-copy/GIL-free PyO3 `abi3-py310` Python wheels alongside full `ctypes` `blind-ffi` parity, SQLite v5 selective WAL persistence, L2+/sibling/L0 frontier solvers, and a self-contained local UI.
- Measured release gate benchmarks are recorded in [`docs/BENCHMARKS.md`](../BENCHMARKS.md).
