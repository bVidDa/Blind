# ADR 0009: L0 Bounds, Finite Returns, Hierarchy Fixes, `matrix.html` Synthesis & Selective WAL Audit (v0.6.0)

## Context
Following `v0.5.0` (ADR 0008), differential benchmarking against `Blind-A3`, 1M canonical/L0 census profiling, and persistence/synthesis parity audits exposed four concrete gaps across Waves 11 and 12:
1. **L0 Bounds, `P`-Saturation, `PositiveFIR` & Finite Returns (`l0/`):** Finite-supply reservoir evaluation lacked integer-CSP flow/core bounds and `P`-saturation for sound `StopResult::Never` promotion, `try_eval_reservoir_semigroup` hit a dense `width <= 16` doubling wall on structured functional/nilpotent/geometric debits, and L0 finite-returns (`Comparable`, `Monomial`, `Euclid`) loops fell back to literal execution.
2. **Hierarchy Regressions & Census Separation (`hierarchy/`, `census.rs`):** `quadratic_induction_T1e6` regressed to `24.60 us` because lowering and early feedback ran before degree-2 symbolic induction; `clk_recharge_T2p96` spent `146.10 us` checking clock ticks before periodic orbit sampling; and `GeneralHierarchical` in 1M censuses mixed bounded-macro L0-equivalent PIDs with true multi-level general hierarchy.
3. **`matrix.html`-Grade D0 & ROBDD Synthesis (`d0/`):** `d0/synthesis.rs` and `d0/leaf_matrix.rs` lacked `matrix.html`-grade DP fanout-vs-doubling, register coalescing, signed-delta synthesis (`max(0, A*x)` under `Limits::l0()`), canonical branch-and-bound PID search with Fibonacci mass/peak lower bounds, radix-B `guardMaskBank` verification, and 0-aux `guardDirectly` / `routeProgram` hoisting.
4. **Selective Disk Hydration, `SyncMode::Full` & A3 Parity (`blind-ffi`, `blind-store`, `benchmarks/compare_a3.py`):** Python `Pool` had no FFI binding for `DiskStore::load_selected` or explicit `SyncMode::Full` durability, `blind-store` lacked a dedicated WAL crash/rollback + byte-accounting test suite, and `compare_a3.py` lacked coverage for partial-guard returns, interior replenishment, nested root samples, `stop_dag_1633_T2p96`, and `PositiveFIR` return words.

## Decision

### 1. L0 Bounds, `P`-Saturation, `PositiveFIR` Shortcuts & Finite Returns (Wave 11)
- **`crates/blind-core/src/l0/bounds.rs`:**
  - Implements compact `1..=8` column-deduplicated integer CSP classification (`BoundKind::TotalFlow`, `BoundKind::CoreBounded`, `BoundCertificate`, `classify_bounds`, `check_certificate`) and horizon-free `try_prove_never_after_horizon`.
  - Adds `FiniteSupplyProfile` topological obligation weights with **`P`-saturation** (`saturate_state`, `first_zero_saturated`, `try_eval_produced_reservoir`) for exact `StopResult::Never` promotion on `TOTAL_FLOW` reservoirs.
- **`crates/blind-core/src/l0/positive_fir.rs` & `l0/resources.rs`:**
  - Adds `PositiveFirClock` ($O(h^2 \log T)$ clipped powering), geometric ($b M = q b$) and nilpotent/Newton ($b (M - I)^j = 0$) algebraic shortcuts, and `FunctionalCrossing` (`try_shortcut_reservoir_step`), lifting the dense `width <= 16` doubling wall on structured reservoir debits.
- **`crates/blind-core/src/l0/returns.rs`, `l0/returns_loops.rs` & `l0/phase.rs`:**
  - Introduces a clean two-module finite-returns solver (`try_eval_finite_returns`) handling private-bank `Comparable` ($\text{lag} \ge 0$), single-lag `Monomial` (including positive-streak `Never`), and `Euclid` ($M^h (M - I)^3 = 0$) loops with pre-graph `BitBudget::check_matrix_dims`, wired into `l0/phase.rs` and verified in `crates/blind-core/tests/l0_bounds_returns.rs`.

### 2. Hierarchy Dispatch Ordering, Clock Jump Optimization & `BoundedMacroL0` Census (Wave 11)
- **`crates/blind-core/src/hierarchy/inductive.rs`:**
  - In `eval_region_inductive_inner`, defers `lower::try_eval_lowered` until after fast inductive step/period-2 checks and moves `feedback::early` after degree-2 symbolic induction, cutting `quadratic_induction_T1e6` from `24.60 us` to **`10.20 us` p50** (`10.60 us` p95).
- **`crates/blind-core/src/hierarchy/clocks.rs`:**
  - Moves `clock.ticks` after `sample_orbit`, adds $O(1)$ `SignedInt::div_floor` `verify_linear_jump` + `orbit.stride_nat` in `sample_periodic`, and adds a `sub_in[child_sv].is_zero()` fast path, cutting `clk_recharge_T2p96` from `146.10 us` to **`18.20 us` p50** (`1.39x` faster than `Blind-A3`'s `25.30 us`).
- **`crates/blind-core/src/census.rs`:**
  - Deduplicates `prune_dead_at_cut` in `GeneralL0` and adds the zero-false-positive **`BoundedMacroL0`** sub-class label under `HierarchyClass::GeneralHierarchical`, cleanly separating `66,418` PIDs (`16.03%` of Hierarchical in 1M) from true general hierarchy while keeping `--l0` 1M throughput at `3,175,101 PIDs/s` and canonical 1M at `3,452,433 PIDs/s`.

### 3. `matrix.html`-Grade D0 & ROBDD Synthesis (Wave 12)
- **`crates/blind-core/src/d0/synthesis.rs` & `d0/synth_search.rs`:**
  - Ports `matrix.html` DP fanout-vs-doubling (`Builder::scaled`), register coalescing (`coalesce_ops`), duplicate row/column folding, and symbolic short search, plus **`synthesize_signed_matrix`** for exact 1-step $\max(0, A x)$ synthesis under `Limits::l0()`.
  - Ports canonical branch-and-bound PID search (`canonical_search_matrix`, `canonical_search_signed`, `canonical_search_leaf`) with Fibonacci mass/peak lower bounds, empty-slot tracking, and radix-$B$ `guardMaskBank` verification (`verify_d0_leaf_by_mask_bank`).
- **`crates/blind-core/src/d0/leaf_matrix.rs` & `d0/leaf_synth.rs`:**
  - Ports `guardDirectly` (0-aux direct guarding), `routeProgram` with prefix/suffix hoisting, and subspace condition simplification.
- **`crates/blind-ffi/src/synth.rs` & `crates/blind-cli/src/main.rs`:**
  - Exposes `blind_synthesize_matrix` and `blind_synthesize_signed_matrix` over C ABI and `--signed` / `--canonical` flags on `blind synth-matrix`.

### 4. Selective Hydration, `SyncMode::Full` WAL Audit & Expanded A3 Parity (Wave 12)
- **`crates/blind-ffi/src/fast.rs` & `python/blind_tipl/{_native.py, __init__.py}`:**
  - Exports `blind_pool_load_selected_disk` and `blind_pool_save_disk_ex` (`SyncMode::Full` / `SyncMode::Normal`), wiring `Pool.load_selected_disk(path, requests)` and `full_sync=False` onto `Pool.save`, `Pool.save_disk`, and `Pool.flush_disk`.
- **`crates/blind-store/tests/wal_crash_audit.rs` & `tests/test_mnemotechnics_disk.py`:**
  - Audits `SyncMode::Full` WAL durability + uncommitted transaction rollback (`PRAGMA quick_check = ok`), 0-miss closure reload via `load_selected` (`ir_misses=0, matrix_misses=0, support_misses=0, summary_misses=0`) leaving unrelated DB PIDs unhydrated, `0` rows/`0` bytes on hot repeats, and `<= 32` logical bytes for a 1-orbit-mask growth, plus `Never` vs `UpTo` negative controls.
- **`benchmarks/compare_a3.py`:**
  - Expands differential parity to 22/22 cases (`fb_guard_cut_returns_partial`, `fb_large_interior_cut_replenish`, `fb_root_samples_nested`, `stop_dag_1633_T2p96` with `fz_only=True`, and `pos_fir_h4_T100` `PositiveFIR` return-word parity).

## Explicitly Rejected Patterns
Continuing the guardrails in ADR 0008 and the Wave 15–16 architecture plan ([`ROADMAP_WAVES_13_16.md`](../ROADMAP_WAVES_13_16.md)):
1. **Full 5-File `finite_returns_monomial` Stack (`~1,000+ LOC`):** Rejected in favor of focused `PositiveFirClock` + `returns.rs`/`returns_loops.rs` (`Comparable`, single-lag `Monomial`, `Euclid`) without general non-monotone monomial return readers.
2. **Duplicate JS Solver Inside Embedded UIs:** Instead of duplicating `pid-tree-v1` codec, branch-and-bound, and Fourier-Motzkin solvers in `matrix.html` (`1,923 LOC`), synthesis lives once in `crates/blind-core/src/d0/` and is exposed via `blind-ffi` and `blind-cli`.

## Consequences
- Every new Rust source file remains strictly under `1,000 LOC`, with `l0/returns.rs` and `l0/returns_loops.rs` and `d0/{synthesis,synth_search,leaf_matrix,leaf_synth}.rs` cleanly split by orthogonal responsibility.
- `Pool.load_selected_disk` and `SyncMode::Full` give Python and C callers selective cold-hydration and crash-verifiable WAL persistence without eager whole-DB loads.
- Sets the foundation for Waves 13–16 ([`ROADMAP_WAVES_13_16.md`](../ROADMAP_WAVES_13_16.md)): PyO3 `blind-py`, SQLite v5 (`MatrixPowerCache`, `first_zero`, `LeafMatrix`/`GuardFlowPlan`, `HierEntry`), `DiskWindow` + `blind repl --batch`, L2+/L3+ quotient reuse, L0 32b/64b frontier push, and `v1.0.0`.
