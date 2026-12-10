# Blind Master Execution Plan: Waves 13–16 (`v0.6.0` → `v1.0.0`)

This document synthesizes the empirical runtime/persistence audit (`plan-w13-16-runtime`) and mathematical/census clustering audit (`plan-w13-16-math`) into a single, conflict-free execution plan taking **Blind** from **`v0.6.0`** (post-Wave 12) to **`v1.0.0`**.

Every wave adheres to [`AGENTS.md`](../AGENTS.md): immutable `pid-tree-v1` bijection, exact $\mathbb{N}^W$ semantics, single Rust production engine (`crates/`), strict `<= 950 LOC` per source file, 0 compiler/linter warnings, and quantitative ROI verification.

---

## 1. Empirical Baseline & Frontier Findings

### 1.1 Runtime, FFI & Persistence Baseline (Pre-Wave 13)

| Benchmark / Metric | Blind Baseline | Blind-A3 Comparison | Root Cause / Opportunity |
|---|---:|---:|---|
| `pid7_hot_stop` (`ctypes` `u64`) | `2.30 us` p50 | `0.2–0.3 us` (GMP console), `2.90 us` (Py) | `libffi` 10-arg trampoline + `catch_unwind` + Python `tuple`/`StopResult` allocation floor (`~2.0–2.5 us`) |
| `fib_2x2_T200_bigint` | `3.90 us` p50 | — | Single-pass binary BigInt FFI still pays `to_bytes`/`string_at`/`blind_free_bytes` |
| `d0_scc_12var_T1e9` | `3.25 us` p50 | — | Same `u64` `ctypes` trampoline floor |
| `unipotent_12var_T2p96` | `22.70 us` p50 | `13.00 us` (`0.57x`) | 13-var BigInt marshaling (`to_bytes` + `b"".join` + `string_at` + 2nd FFI `blind_free_bytes` + `int.from_bytes`) |
| `unipotent_12var_T2p512` | `29.50 us` p50 | `16.60 us` (`0.56x`) | Same `~15–20 us` Python/ctypes BigInt marshaling overhead on top of Rust `UnipotentPlan` |
| `blind-store` v4 coverage | `ir`, `matrices`, `supports`, `summaries`, `d0_links`, `pid_index`, `reverse_pids`, `slot=5` | `slot=1..4, 8` in `Blind-A3` | `slot=6` (`first_zero`) & `slot=80` (`LeafMatrix`/`GuardFlowSnapshot` keyed only by `IrHash`) uncalled; `MatrixPowerCache` & `HierEntry` completely unpersisted |
| `blind repl` disk behavior | Eager `load_into_pool` + full `save_pool` on every exit | `SqliteWindow` (`64` PID WAL window, `>= 4 MiB` auto-truncate) | $O(N_{\text{DB}})$ startup load + full table rewrite on exit; no `--batch`, `--preload-first`, or `--sync` |

### 1.2 Empirical `GeneralHierarchical` Census & Subtree Quotient

Across the 1M canonical census, `GeneralHierarchical` accounts for `139,786` PIDs (`33.74%` of Hierarchical). A stratified 10% 1M sample (`10 × 10,000` PIDs, `n = 13,680` `GeneralHierarchical` PIDs = `34.68%` of Hierarchical) and `200k` tail samples reveal how complexity shifts with PID scale:

| Slice / Scale | `GeneralHierarchical` Share | Depth Distribution | Subtree Quotient Compression |
|---|---:|---|---|
| **1M stratified** (`n=13,680`) | `34.68%` of Hier | `L1 = 82.80%`, `L2 = 16.32%`, `L3 = 0.88%` | `16,153` `CallNode`s → `6,446` exact ASTs (`2.51x`) → **`2,391` alpha-quotient bodies (`6.76x`)**; top-5 cover `24.4%` |
| **32-bit tail** (`4293967296+`) | `59.52%` of Hier (`31.07%` total) | `L2+ = 25.8%` of first 500 (`126 L2, 1 L3, 2 L4`) | `634` calls → `131` quotient bodies (**`4.84x`**) |
| **64-bit tail** (`18446744073708551616+`) | `78.41%` of Hier (`54.74%` total) | **`L2+ = 45.4%`** of first 500 (`184 L2, 36 L3, 7 L4`) | `789` calls → `147` quotient bodies (**`5.37x`**) |

#### All 13 Exact `GeneralHierarchical` Clusters in 1M (`n = 13,680`)

| # | Cluster | Share | Witness PID |
|---:|---|---:|---:|
| 1 | `L1_DeltaCall_Flat_CoupledVars` | `26.26%` | `3345` |
| 2 | `L1_1Call_DeltaBody_Other` | `18.44%` | `526` |
| 3 | `L1_PureD0Call_Flat_CoupledVars` | `13.04%` | `1894` |
| 4 | `L1_DeltaCall_Flat_TimerRecharged` | `7.91%` | `5771` |
| 5 | `L1_1Call_DeltaBody_GuardConsumedInBody` | `6.65%` | `1142` |
| 6 | `L2_1Call_GuardConsumedInSubtree` | `6.17%` | `1868` |
| 7 | `L2_MultiItem_Other` | `5.92%` | `100128` |
| 8 | `L1_DeltaCall_Flat_MutGuard` | `4.46%` | `5287` |
| 9 | `L1_PureD0Call_Flat_TimerRecharged_FlatDelta` | `3.24%` | `3836` |
| 10 | `L2_1Call_Other` | `2.94%` | `105026` |
| 11 | `L1_PureD0Call_Flat_MutGuard` | `2.80%` | `4804` |
| 12 | `L2_MultiItem_TimerRecharged` | `1.29%` | `101104` |
| 13 | `L3_1Call_GuardConsumedInSubtree` | `0.88%` | `104498` |

**Verified `Pool` & L2+/L3+ Code Gaps:**
- Cold `analyze + eval(T=50)` over 500 `GeneralHierarchical` PIDs records `summary_entries = 0`, `summary_hits = 0`, `guard_face_entries = 0`, `matrix_entries = 0`, and `ir_entries = 500` (`1,673,812 B`). `ChildSummary` (`hierarchy/summary.rs`) only caches flat unguarded `PureD0`, leaving `PureD0Tree`, `GuardedD0`, `AffineDelta`, `LowerPlan`, and `ProjCyclePlan` uncached (`0%` subtree reuse).
- `inductive.rs` returns `None` for `(has_calls=true, has_guards=true)` (`PureD0Tree` with guards, falling back to `max_lit = 8`), rejects `PureD0Tree`/`GuardedD0`/`AffineDelta` in Case 2 polynomial timer `B(k)` (`step_flat_delta_call_symbolic` only checks 1-pass or idempotent 2-pass `sub_2 == sub_1`), and `eval_guarded_d0_const_timer` rebuilds `guard_relevant_mask` + face matrices on every call instead of sharing via `LeafMatrixHash`.
- `feedback.rs` is hard-capped at `Q3` (`deg <= 2`) and `call.flat.is_some()` (aborting at `lit == 16` for L2+ nested calls), and `try_proj_cycle` aborts whenever `period > 1 && ctx.sv.is_some()`.
- `clocks.rs` lacks `_Ordered` interacting non-identical siblings (`Blind-A3/hierarchy_siblings.py`).

### 1.3 Empirical `GeneralL0` (1M / 32b / 64b) & `ResourceLoopMixed` Frontier

| Family & Scale | Sample Size / Total | Dominant Topology Clusters & Witnesses |
|---|---|---|
| `GeneralL0` **1M** (`max_depth=0`) | `242` total (`n=242`) | `D0CycleBothSides_1Delta(mutG=T)` `33.1%` (`684200`), `PureDeltaSelfCycle_1Delta(mutG=T)` `20.7%` (`580117`), `PureDeltaCoupled_2Deltas(fin=0,mutG=F)` `20.2%` (`481621`), `PureDeltaSelfCycle_1Delta(mutG=F)` `13.2%` (`365299`), `D0CycleBothSides_1Delta(mutG=F)` `12.8%` (`260084`) |
| `GeneralL0` **32b** (`4293967296+`) | `5,066` total (`n=1,000`) | `PureDeltaCoupled_2Deltas` `33.7%` (`4293967604`, `4293968343`), `PureDeltaCoupled_3..4Deltas` `25.1%` (`4293967399`, `4293970034`), `D0CycleBothSides_1Delta` `13.4%` (`4293970197`), `D0CycleBothSides_MultiDelta` `12.6%` (`4293969279`), `PureDeltaSelfCycle_1Delta` `12.5%` (`4293968595`), `MixedNonFinTopology` `2.6%` (`4293968415`) |
| `GeneralL0` **64b** (`18446744073708551616+`) | `25,789` total (`n=1,000`) | `PureDeltaCoupled_3..6Deltas` `42.2%` (`18446744073708551892`, `18446744073708552212`), `D0CycleBothSides_MultiDelta` `22.2%` (`18446744073708551743`, `18446744073708552271`), `PureDeltaCoupled_2Deltas` `16.3%` (`18446744073708551897`), `D0CycleBothSides_1Delta` `4.2%`, `MixedNonFinTopology` `3.8%`, `PureDeltaSelfCycle_1Delta` `3.0%`, `OneSideD0Cycle` `2.5%` |
| `ResourceLoopMixed` **64b** | `1,311` total (`n=1,000`) | `94.4%` finite-source loops with both Type A + Type B paths (`18446744073708554209`), plus `1.2%` (`6/500`) **`1,057–1,162 ms` `T=100k` literal stalls** (`18446744073708842053`, `18446744073708842143`) where `try_eval_reservoir_semigroup` aborts on mutable `u_guard_checks` |

**Measured Slow Witnesses (`T=100k`) & Technique Coverage:**
- **Slow `GeneralL0` witnesses (`T=100k`)**: 1M `971935` (`152–176 ms`), `656899` (`128–135 ms`); 32b `4294039027` (`750.8 ms`), `4294033807` (`707.7 ms`), `4294034660` (`126.5 ms`), `4294036712` (`102.8 ms`); 64b `18446744073708575941` (`167.5 ms`).
- **Rank-4 Coexistence (`coexistence.hpp`)**: Prunes ops in `28.10%` (1M), `66.60%` (32b), `90.40%` (64b); collapses `GeneralL0` directly to `PureD0`/`ResourceLoop`/`Nonrenewable` for `21.49%` (1M), `21.30%` (32b), `21.70%` (64b).
- **Flow & Core Bounds (`l0_bounds.py` extending Wave 11's `l0/bounds.rs`)**: Certifies `100.00%` in 1M (`57.85% TOTAL_FLOW`, `37.60% CORE_BOUNDED`, `4.55% RATE`), `98.20%` in 32b (`62.8% TOTAL_FLOW`, `22.9% CORE_BOUNDED`, `10.0% RATE`, `2.5% LADDER`), `93.70%` in 64b (`53.0% TOTAL_FLOW`, `20.1% CORE_BOUNDED`, `18.2% RATE`, `2.4% LADDER`).
- **Generalized Pair Phases (`pair_phases.inc`)**: Matches `65.29%` (1M), `61.70%` (32b), `63.90%` (64b) and catches **6/7 slow `GeneralL0` witnesses** (`971935`, `656899`, `4294039027`, `4294033807`, `4294034660`, `4294036712`).

---

## 2. Pipelined Gate Flow & Parallel Execution Topology

Each wave runs **3 conflict-free parallel workers** with strict file ownership and `<= 950 LOC` per `.rs`/`.py`/`.html` file. To maximize throughput without merge conflicts:

```text
[Gate 12 v0.6.0]
   ├──▶ Wave 13 Coding (W13-1 PyO3, W13-2 Store v5, W13-3 REPL/DiskWindow)
   │         └──▶ Gate 13 (Benchmarks + WAL v5 Audit + PyO3 Parity) ──▶ [v0.7.0]
   ├──▶ Wave 14 Prep (in parallel during Gate 13 CI: trim hierarchy/*.rs < 950 LOC)
   │         └──▶ Wave 14 Coding (W14-1 Quotient, W14-2 L2+ Compose, W14-3 Siblings)
   │                   └──▶ Gate 14 (500-GH Corpus Reuse + Differential) ──▶ [v0.8.0]
   ├──▶ Wave 15 Prep (in parallel during Gate 14 CI: isolate blind-ir / l0 hooks)
   │         └──▶ Wave 15 Coding (W15-1 Coexistence/Bounds, W15-2 PairPhases, W15-3 ResFast)
   │                   └──▶ Gate 15 (32b/64b Census + Slow-Witness 200x Gate) ──▶ [v0.9.0]
   └──▶ Wave 16 Coding (W16-1 100k DB Audit, W16-2 blind ui, W16-3 Wheels/wasm32/CI)
             └──▶ Gate 16 (Multi-OS Wheel Smoke + Release Verification) ──▶ [v1.0.0]
```

**Cross-Wave Conflict Prevention Contracts:**
1. **Wave 13 `blind-store` / `blind-cli` split:** W13-2 owns `crates/blind-core/src/pool/{mod,persist}.rs` and all of `crates/blind-store/` including `DiskWindow` (`crates/blind-store/src/window.rs`), while W13-3 owns `crates/blind-cli/src/{main,repl}.rs`, `crates/blind-ffi/src/fast.rs` (optional `attach_disk_with_sync`), and `benchmarks/console_session.py` (`0` overlapping files).
2. **Wave 13 → Wave 14 `HierEntry` handoff:** Wave 13 defines the base `HierEntry` schema (`slot=100..103` in `hier_entries`) and `pool/persist.rs` hooks. Wave 14 W14-1 lands *after* Gate 13 to add `lower_plan`, `proj_cycle`, and `guarded_d0_orbits` reuse inside `hierarchy/quotient.rs` and `pool/evict.rs`.
3. **Wave 14 & Wave 15 `<= 950 LOC` Submodule Rule:** Existing `hierarchy/*.rs` (`945–992 LOC`), `l0/resources.rs` (`976 LOC`), and `l0/phase.rs` (`979 LOC`) sit near the 1,000 LOC ceiling (`AGENTS.md` §2). Waves 14 and 15 **must place all new logic in new submodules** (`hierarchy/{quotient,l2_compose,siblings}.rs`, `blind-ir/src/coexistence.rs`, `l0/{pair_phases,res_fast}.rs`) and extract inline tests if needed so every source file stays `<= 950 LOC`.

---

## 3. Wave 13 — Native Speed Bridge, SQLite v5 Persistence & Persistent `blind repl` (`v0.7.0`)

### 3.1 Technical Scope
1. **PyO3 Native Extension (`crates/blind-py`, `blind_tipl._core`):**
   - Replace `ctypes`/`libffi` per-call overhead (`2.30 us` `u64`, `29.50 us` BigInt) with `pyo3` (`abi3-py310` + `maturin`): `METH_FASTCALL`, `PyLong_AsUnsignedLongLong`, direct `PyTuple_New` + frozen `#[pyclass]` results, and direct `_PyLong_AsByteArray` / limb conversion (eliminating `b"".join`, `ctypes.string_at`, `blind_free_bytes`, and the 2nd FFI crossing).
   - Support both Python sequence iteration (GIL-free inner eval via `py.allow_threads` for batch workloads) and buffer-protocol (`memoryview`/NumPy) batching.
   - Keep `crates/blind-ffi` intact for C/non-Python embedders and `python/blind_tipl/_native.py` as an automatic fallback when `_core` is absent.
2. **Full Mnemotechnics Persistence (`Pool` + SQLite `SCHEMA_VERSION = 5`):**
   - Clean break to `SCHEMA_VERSION = 5` (`AGENTS.md` §3.4 — no perpetual v1→v2→v3→v4 migrator chains; stale caches report version mismatch and re-cook).
   - Extend `d0_entries (owner, slot, entry_key, value, updated_at) WITHOUT ROWID`:
     - `slot=1`: `owner=MatrixHash`, `key=N(T)` → $M^T$ (`MatrixPowerCache::products`)
     - `slot=2`: `owner=MatrixHash`, `key=U(k)` → $M^{2^k}$ (`doubling_ladder[k]`)
     - `slot=3`: `owner=MatrixHash`, `key=b"plan"` → `PreparedMatrix` + `TransientPeelPlan` + `UnipotentPlan` header + `CayleyHamiltonPlan::char_poly`
     - `slot=4`: `owner=MatrixHash`, `key=U(k)` → `UnipotentPlan::powers[k]` / `CayleyHamiltonPlan::poly_ladder[k]`
     - `slot=5`: `owner=SupportHash`, `key=MaskKey` → `SupportNode` (existing)
     - `slot=6`: `owner=SupportHash`, `key=(MaskKey, stop_var)` → `StopResult` (cache `first_zero` in `d0/support.rs` + emit dirty facts)
     - `slot=80`: `owner=IrHash`, `key=b"leaf_matrix"` → `LeafMatrix`; `owner=(kind_tag || hash16)`, `key=b"gf"` → `GuardFlowSnapshot` (supporting shared `GuardKey::Leaf(LeafMatrixHash)`)
   - Add **`hier_entries (ir_hash BLOB, slot INTEGER, entry_key BLOB, value BLOB, updated_at INTEGER, PRIMARY KEY(ir_hash, slot, entry_key)) WITHOUT ROWID`**:
     - `slot=100`: `dag_bound` (`b"dag"`), `slot=101`: `support_edges` / `date_slices`, `slot=102`: `PaymentShape` + `CachedCalendar` + `CompiledCalendar`, `slot=103`: `ChildOrbit`.
   - Extend `DiskStore::load_selected` BFS closure to hydrate `slot=1..4, 6, 80` and `hier_entries` on demand in `< 1 ms` regardless of DB size. (`Pool::decomp_cache` remains RAM-only.)
3. **`DiskWindow` & Persistent `blind repl`:**
   - Implement `DiskWindow` (`64`-PID WAL window, non-blocking `wal_checkpoint(TRUNCATE)` when WAL `>= 4 MiB` with `+16` retry backoff).
   - Replace eager `load_into_pool` + full `save_pool` on every `repl` exit with lazy `load_selected` + delta-only `save_pool_delta_stats`, adding `--batch <FILE|->`, `--preload-first`, `--sync normal|full`, and a 32-line `BufWriter`.

### 3.2 Conflict-Free Worker Topology

| Worker | Branch / Role | Owned Files (New / Edited) | LOC Budget |
|---|---|---|---|
| **W13-1** | `feat/w13-pyo3-bridge` (PyO3 `blind-py`) | `Cargo.toml`, `pyproject.toml`, `crates/blind-py/Cargo.toml` (NEW), `crates/blind-py/src/{lib,pool,synth}.rs` (NEW), `python/blind_tipl/__init__.py` (`_core` → `_native` selector), `tests/test_py_bridge_parity.py` (NEW) | Each `<= 550`; `__init__.py <= 920` |
| **W13-2** | `feat/w13-store-v5` (Pool + SQLite v5 + `DiskWindow`) | `crates/blind-core/src/d0/support.rs`, `crates/blind-core/src/pool/mod.rs` (`<= 900`), `crates/blind-core/src/pool/persist.rs` (NEW), `crates/blind-store/src/{schema,codec_bin,entries,select,lib}.rs`, `crates/blind-store/src/{power_hier,window}.rs` (NEW), `crates/blind-store/tests/wal_v5_roundtrip.rs` (NEW) | All `<= 930`; `window.rs <= 400` |
| **W13-3** | `feat/w13-repl-window` (`blind repl` + batch) | `crates/blind-cli/src/repl.rs` (NEW), `crates/blind-cli/src/main.rs` (delegate `Repl` to `repl.rs`), `crates/blind-ffi/src/fast.rs` (optional `attach_disk_with_sync`), `benchmarks/console_session.py` (NEW: `16 / 128 / 1,024 / 100,000` PID harness) | `repl.rs <= 480`, `main.rs <= 650` |

### 3.3 North Star Metrics & Gate 13 Criteria
- `pid7_hot_stop`: `2.30 us` → **`<= 0.45 us`** (`>= 5x` speedup).
- `unipotent_12var_T2p512`: `29.50 us` → **`<= 4.5 us`** (`>= 6x` speedup, beating `Blind-A3` `16.60 us`).
- `50_pids_sqlite_wal_reload_eval`: **`<= 1.47 ms`** with **`0` misses** across `LeafMatrix`, `GuardFlowPlan`, `MatrixPowerCache`, `first_zero`, and `HierEntry`.
- `blind repl --batch --db`: `0` written bytes on hot repeats; `<= 32` logical bytes for 1 new orbit mask; flat `<= 1 ms` selection latency across `16 / 128 / 1,024 / 100,000` background PIDs.

---

## 4. Wave 14 — Hierarchy L2+/L3+ & Quotient-Indexed Subtree Reuse (`v0.8.0`)

### 4.1 Technical Scope
1. **Quotient-Indexed `ChildSummary` & `HierEntry` Reuse (`hierarchy/quotient.rs`):**
   - Extend `ChildSummary` / `Pool::hier_cache` via alpha-normalized `quotient_key` for:
     1. `PureD0Tree`: `(IrHash, entry_mask) -> (MatrixHash, SupportHash, unipotent_order)` so L2+ pure-D0 subtrees reuse `NatMatrix` + `SupportGraph` powers across isomorphic children.
     2. `GuardedD0`: keyed by `LeafMatrixHash` (`GuardKey::Leaf`) + `relevant_mask`, caching compiled face transitions `MaskKey -> (MaskKey, MatrixHash)` and cycle matrices across distinct PIDs/ASTs.
     3. `AffineDelta`: generalized `step_flat_delta_call_symbolic` beyond `sub_2 == sub_1` to 1-pass / idempotent / constant-rate affine displacement when guards/sources remain positive.
     4. `CachedLowerPlan` & `CachedProjCycle` descriptors in `HierEntry`, eliminating repeated `flatten_region`/`firing_bound`/`symbolic_bound` and `try_proj_cycle` trace work.
2. **L2+/L3+ Symbolic Composition & Period `2..=8` `STOP` (`hierarchy/l2_compose.rs`):**
   - Extend `feedback::SymReplay` to degree `1..=4` (`NewtonPoly` / `Q5`) symbolic replay and dispatch via `ChildSummary` / `quotient.rs` inside `SymReplay::call` and `step_symbolic_region_body` so nested L2+ calls (`call.flat == None`) with `PureD0Tree` (including guarded), `GuardedD0` unipotent/fixed-face cycles, and `AffineDelta` growing-timer `B(k)` children compose symbolically in $O(1)$ without hitting `lit == 16` or `max_lit == 8`.
   - Lift the `period > 1 && ctx.sv.is_some()` bailout in `try_proj_cycle`: evaluate `eval_nat_matrix` / `GuardFlowPlan` across `period = 2..=8` phases and map the exact phase root back to step `k * period + j`.
3. **Interacting Non-Identical Siblings (`hierarchy/siblings.rs`):**
   - Clean Rust port of `_Ordered` (`Blind-A3/hierarchy_siblings.py`): detects `2..=8` interacting sibling `CallNode`s sharing read/target coordinates under a flat controller, computes exact `(prefix, cycle)` quota schedules, composes child operators per phase, and supports `stop_variable` via child mask orbits.

### 4.2 Conflict-Free Worker Topology

| Worker | Branch / Role | Owned Files (New / Edited) | LOC Budget |
|---|---|---|---|
| **W14-1** | `feat/w14-quotient-summary` | `crates/blind-core/src/hierarchy/quotient.rs` (NEW), `crates/blind-core/src/hierarchy/summary.rs` (trim/hooks), `crates/blind-core/src/pool/evict.rs` (`HierEntry` extensions) | `quotient.rs <= 650`; `summary.rs`, `evict.rs <= 950` |
| **W14-2** | `feat/w14-l2-symbolic-feedback` | `crates/blind-core/src/hierarchy/l2_compose.rs` (NEW), `crates/blind-core/src/hierarchy/{feedback,inductive}.rs` (`<= 40 LOC` delegation + trim tests) | `l2_compose.rs <= 750`; `feedback.rs`, `inductive.rs <= 950` |
| **W14-3** | `feat/w14-coupled-siblings` | `crates/blind-core/src/hierarchy/siblings.rs` (NEW), `crates/blind-core/src/hierarchy/{clocks,mod}.rs` (`<= 25 LOC` wiring + trim) | `siblings.rs <= 600`; `clocks.rs`, `mod.rs <= 950` |

### 4.3 North Star Metrics & Gate 14 Criteria
- **Corpus Reuse (500 `GeneralHierarchical` PIDs cold `analyze + eval(T=50)`):** `summary_hits / (summary_hits + summary_misses) >= 60%`, `guard_face_hits > 0`, and `>= 1.5x` cold-eval throughput or `>= 25%` fewer `Pool` bytes vs pre-Wave 14 (`1.67 MB`, `0` summary hits).
- **L2+/L3+ Growing-Timer & Period-`2..=8` `STOP`:** Nested `PureD0Tree` (guarded), `GuardedD0`, and `AffineDelta` cubic/quartic cases at $T = 10^9$ in **`< 250 us`**, plus `>= 1.20x` geomean or `<= 2%` regression on `hierarchy_xd`.
- **Correctness:** 100% pass on `cargo test --workspace` and `tests/` differential oracle (`0` mismatches).

---

## 5. Wave 15 — L0 32-bit/64-bit Frontier Push (`v0.9.0`)

### 5.1 Technical Scope
Wave 15 builds directly on Wave 11's `l0/bounds.rs` (`TotalFlow`/`CoreBounded` + `P`-saturation) and `l0/positive_fir.rs` (`PositiveFirClock` + `FunctionalCrossing`):
1. **Rank-4 Coexistence Prefix & Full Flow/Core/Rate/Ladder Bounds (`blind-ir/src/coexistence.rs`, `l0/bounds.rs`):**
   - Port `Blind-A3/Codepp/coexistence.hpp` (`Inline <= 64 vars` bitset + `Large` fallback) rank-4 non-coexistence fixed point (`<= 4`-var clauses, `<= 32` passes) plus 2–4 pass prefix peeling (`prune_coexistence_prefix`), wired into `blind-ir/src/lib.rs` and `census.rs` (`is_post_pass1_or_finite_prefix_covered`).
   - Complete `l0/bounds.rs` with `RATE` & `LADDER` certificates alongside `TOTAL_FLOW` (`StopResult::Never` promotion) and `CORE_BOUNDED` finite-quotient `(exact_core, exterior_mask)` cycle detection (resolving `971935` / `18446744073708572359` `UpTo` → exact `Never` / $O(1)$).
2. **Generalized Pair-Phase Compression (`l0/pair_phases.rs`):**
   - Port `Blind-A3/Codepp/pair_phases.inc` (`unary=false/true` gap-signed `(upper, lower)` pair compression with `mode in {'0','1','2'}` + resource debit operators + phase-cycle doubling), wired via `l0/pair.rs`.
   - Directly resolves **6/7 slow `GeneralL0` witnesses** (`971935`, `656899`, `4294039027`, `4294033807`, `4294034660`, `4294036712`) and covers `> 61%` of `GeneralL0` across 1M/32b/64b.
3. **`ResourceLoopMixed` Phase-Projected Semigroup & Debit Shortcuts (`l0/res_fast.rs`):**
   - Build a `GuardFlowPlan` over non-reservoir `u_vars` when guards do not depend on `res_vars`, extract repeating `(M_cyc, debit_cyc)` phase blocks, and run `(M, B)` doubling — eliminating the `1,057–1,162 ms` `ResourceLoopMixed` literal stalls (`18446744073708842053`, `18446744073708842143`).
   - Integrate algebraic & functional-graph cycle mean-rate debit shortcuts cleanly alongside `positive_fir.rs` without dense `width <= 16` fallbacks.

### 5.2 Conflict-Free Worker Topology

| Worker | Branch / Role | Owned Files (New / Edited) | LOC Budget |
|---|---|---|---|
| **W15-1** | `feat/w15-coexistence-and-bounds` | `crates/blind-ir/src/coexistence.rs` (NEW), `crates/blind-ir/src/lib.rs`, `crates/blind-core/src/census.rs`, `crates/blind-core/src/l0/bounds.rs` (extend with `RATE`/`LADDER` + quotient cycles) | `coexistence.rs <= 450`; `bounds.rs`, `census.rs <= 950` |
| **W15-2** | `feat/w15-pair-phases` | `crates/blind-core/src/l0/pair_phases.rs` (NEW), `crates/blind-core/src/l0/pair.rs` (delegation hook) | `pair_phases.rs <= 700`; `pair.rs <= 550` |
| **W15-3** | `feat/w15-resource-frontier` | `crates/blind-core/src/l0/res_fast.rs` (NEW), `crates/blind-core/src/l0/{resources,phase}.rs` (`<= 30 LOC` delegation + trim helper tests) | `res_fast.rs <= 650`; `resources.rs`, `phase.rs <= 950` |

### 5.3 North Star Metrics & Gate 15 Criteria
- **Census:** `GeneralL0` drops statically by **`>= 20%`** via `coexistence_rank4`; **`> 90%`** of residual `GeneralL0` receives exact `l0_bounds` `Never` or quotient-bound certification.
- **Speedup:** All 7 slow `GeneralL0` witnesses (`971935`, `656899`, `4294039027`, `4294033807`, `4294034660`, `4294036712`, `18446744073708575941`) and `ResourceLoopMixed` `18446744073708842053` drop from `102–1,162 ms` (`T=100k`) to **`< 0.5 ms`** (`>= 200x` speedup on targeted family).
- **No Regression:** `0` regressions `> 2%` on `l0_deltas` and `0` differential oracle mismatches.

---

## 6. Wave 16 — 100k+ DB Scale Audit, Zero-Bloat `blind ui`, Packaging & `v1.0.0` Release

### 6.1 Technical Scope
1. **100k+ DB Scale & Crash Audit (`crates/blind-store/tests/scale_100k.rs`):**
   - Seed 100,000 canonical/L0 PIDs in SQLite v5 WAL; verify `load_selected` p95 `< 2 ms`, `0` misses on cold restart across all v5 caches, `prune_lru` + `checkpoint_truncate`, and `SyncMode::Full` crash/rollback with `PRAGMA quick_check = ok` and `0.0000 KB` growth on hot repeat.
2. **Zero-Bloat Local Matrix→PID UI (`blind ui`):**
   - Embedded single-file static HTML/CSS/JS (`crates/blind-cli/src/ui.html`, `<= 500 LOC`) served over `std::net::TcpListener` (`127.0.0.1` loopback-only in `crates/blind-cli/src/ui.rs`, `<= 350 LOC`, zero HTTP framework crates) calling `blind-core` + `blind-store` directly:
     - $N \times N$ paged matrix editor + signed negative-coefficient toggle (`synthesize_signed_matrix`).
     - Layered boolean guard editor → `LeafMatrix` ROBDD viewer + `synthesize_leaf_matrix`.
     - `--shortest` canonical search (`shortest_matrix_word`) and optional `--db` reverse PID lookup (`lookup_matrix_pid` / `lookup_leaf_matrix_pid`).
3. **Multi-OS `abi3` Wheels, `wasm32` Check & `v1.0.0` Release:**
   - GitHub Actions CI + release workflows building `maturin` `abi3-py310` wheels (`manylinux_2_28_x86_64`, `manylinux_2_28_aarch64`, `win_amd64`, `macosx_universal2`) + standalone `blind` CLI binaries + `SHA256SUMS`, all `MIT OR Apache-2.0`.
   - Add `cargo check -p blind-core --target wasm32-unknown-unknown` to CI so pure-Rust `blind-{bigint,codec,ir,core}` browser-worker viability remains verified for free without Emscripten/GMP.

### 6.2 Conflict-Free Worker Topology

| Worker | Branch / Role | Owned Files (New / Edited) | LOC Budget |
|---|---|---|---|
| **W16-1** | `feat/w16-scale-audit` | `crates/blind-store/tests/scale_100k.rs` (NEW), `benchmarks/console_session.py` (100k `--preload-first` suite), `crates/blind-core/tests/stress_audit.rs` | `scale_100k.rs <= 600` |
| **W16-2** | `feat/w16-local-ui` | `crates/blind-cli/src/ui.rs` (NEW), `crates/blind-cli/src/ui.html` (NEW), `crates/blind-cli/src/main.rs` (`Commands::Ui`), `tests/test_cli_ui.py` (NEW) | `ui.rs <= 350`, `ui.html <= 500` |
| **W16-3** | `feat/w16-release-v1` | `.github/workflows/{ci,release}.yml`, `pyproject.toml` (`1.0.0`, `maturin`), `Cargo.toml` (`1.0.0`), `README.md`, `docs/{ARCHITECTURE,BENCHMARKS}.md`, `CHANGELOG.md` (NEW) | All `< 400` |

### 6.3 `v1.0.0` Release Gates
1. `cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace`, `cargo check -p blind-core --target wasm32-unknown-unknown`, `ruff check`, `python -m unittest discover -s tests -v`.
2. 100k SQLite DB audit: `load_selected` p95 `< 2 ms`, `0` misses on cold restart across all v5 caches, `PRAGMA quick_check = ok`, `0.0000 KB` on hot repeat.
3. Wheel smoke test in clean venvs (`pip install blind_tipl-*.whl` → `python benchmarks/run.py --mode smoke`) on Windows x64, Linux `manylinux_2_28_x86_64`, and macOS `arm64`/`x86_64`.

---

## 7. Consolidated Explicit Reject List (Architecture Guardrails)

To preserve `AGENTS.md` invariants, the following `Blind-A3` patterns and low-ROI detours are **explicitly rejected**:

| Rejected Component | Reason for Rejection | Blind Replacement |
|---|---|---|
| **`Blind-A3/pid_service` (`4,230 LOC`, 15 files)** | MariaDB backend, MCP JSON-RPC server, HTTPS job queue/auth, and result pagination violate zero-daemon self-contained architecture | Loopback-only `blind ui` (`ui.rs` + `ui.html`, `<= 850 LOC` total, zero external crates/services) |
| **Emscripten C++/GMP Wasm toolchain (`build_console_emsdk.py`, `console_opfs.c`)** | Heavy external SDK + OPFS C shim maintenance | Pure-Rust `cargo check -p blind-core --target wasm32-unknown-unknown` in CI |
| **GMP / LGPL redistribution & custom MSVC/MSYS2/auditwheel scripts** | Licensing friction and fragile native build scripts (`gmp-6.3.0.tar.xz`, `build_native_{windows,linux}`) | Pure `MIT OR Apache-2.0` Rust + `maturin` `abi3-py310` wheels |
| **Perpetual SQLite `v1→v2→v3→v4` migrators & eager `load_into_pool` REPL default** | Unbounded migration complexity (`AGENTS.md` §3.4) and $O(N_{\text{DB}})$ startup blowup at 100k PIDs; persisting `decomp_cache` or speculative heuristics wastes disk | Clean `SCHEMA_VERSION = 5` cache bump + lazy `load_selected` + `DiskWindow` delta persistence |
| **`Blind-A3/Codepp/l0_dominant.hpp` (`563` lines)** | Order-5 Schur-Cohn dyadic root bisection for degree-3/4 irreducible recurrences hits `BitBudget` (`1,048,576` bits) or dominates within ~10 steps | `BitBudget` + `GeoExpr` + `PositiveFirClock` |
| **`Blind-A3` 7-stage `l0_control` / `l0_linear` / `l0_late_symbolic` (`>2,500 LOC`) & 4-policy history cone-lifting** | Targets `<0.5%` 2-counter-adjacent undecidable tail; fails `AGENTS.md` §3 complexity ROI gate | Rank-4 coexistence + `l0_bounds` + `pair_phases` + `res_fast` |
| **Full 5-file `finite_returns_monomial` stack (`~1,000+ LOC`) & unbudgeted multi-period dynamic probing** | High code bloat and `10.1x` slowdown pathology documented in `L0_GENERIC_STUDY_64.txt` | Focused `PositiveFirClock` + `returns.rs`/`returns_loops.rs` + budget-gated `pair_phases` |
