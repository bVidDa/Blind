# ADR 0006: Synchronized Pair Contraction, CRT Dormancy, L1 Resource Lifting & Persistent v2 WAL (v0.3.0)

## Context
In v0.2.0, `classify_l0_topology` left **579 PIDs (`0.58%`)** in `1..100,000` as `GeneralL0` (notably balanced cyclic-difference families such as `4693`, `4801`, `5990`, `5991`, `6398`, `6416`, `1000016`, `1000129`, plus intra-pass dead-guarded and cascading-reservoir topologies like `1000000632`, `1000000704`, `1000000870`). Meanwhile, multi-component D0 dormancy had to step or track global mask cycles whose LCM could be huge, L1 programs with constant/parameter-driven timers feeding `PureD0` children fell back to inductive probing instead of algebraic `(M, B)` lifting, and cold SQLite WAL reloads still had to re-decode `(PID, Limits)` on first `Pool::analyze` because `pid_index` was not persisted.

## Decision

### 1. Dead-at-Cut Pruning, Reservoir Fixed Point & Synchronized Pair Contraction (`blind-ir`, `l0/pair.rs`)
- **Static Dead-at-Cut Op Elimination (`prune_dead_at_cut` in `crates/blind-ir/src/decompose.rs`)**: tracks sequential intra-pass `must_zero` positivity. Any unguarded unary D0 transfer `(s || T)` guarantees `state[s] == 0` immediately afterward, so subsequent instructions in the pass reading `s` as a source or guard (before `s` is written again) are dead for all inputs and all passes and are pruned statically.
- **Extended Reservoir Fixed Point (`classify_l0_topology`)**: after strict acyclic DAG closure (`is_strict_dag_finite`), iterates a monotone fixed point `is_reservoir_finite` over `writers_of[v]`: a variable `v` has bounded lifetime inflow if every writer into `v` is either unary D0 from a finite source or binary delta with at least one finite source (`is_reservoir_finite[s0] || is_reservoir_finite[s1]`). This captures cyclic reservoirs bounded by upstream finite-supply deltas (e.g. `1000000632`, `1000000704`, `1000000870`).
- **Iterative Synchronized Pair Contraction (`find_synchronized_pair` & `l0/pair.rs`)**:
  - A distinct pair `(u, v)` (`u < v`) appearing as the two sources of at least one delta is *synchronized* iff every instruction `op` satisfies:
    1. `tgt.contains(&u) == tgt.contains(&v)` (symmetric targeting),
    2. `!op.is_delta() => op.sources[0] != u && op.sources[0] != v`, and
    3. `op.is_delta() => {s0, s1} == {u, v}` or `{s0, s1}` is disjoint from `{u, v}`.
  - Under these invariants, `d = state[u] - state[v]` is constant at every intra-pass and inter-pass cut.
  - `try_eval_synchronized_pair` (`crates/blind-core/src/l0/pair.rs`) contracts `{u, v}` deltas into unary D0 transfers on `lo` (or `u` when `d == 0`), drops `hi` (or aliases `v -> u`), maps `stop_variable == hi` directly to `StopResult::Never` (since `state[hi] >= d > 0` at every cut), delegates recursively to `eval_l0_collaborative` (handling cascaded multi-pair programs iteratively), and reconstructs `values[hi] = values[lo] + d` under `BitBudget` checks.
  - **Verified L0 coverage (`blind census --l0 --start 1 --count 100000`)**: `GeneralL0` drops from **579 (`0.58%`)** to **0 (`0.00%`)** across `1..100,000` (**274 `SynchronizedPairL0`**, 100.00% static/pair coverage; canonical `1..100,000` also records **0 `GeneralL0`** with **170 `SynchronizedPairL0`**).

### 2. Component-Factored Orbit & CRT Dormant-Delta Solver (`d0/crt.rs`, `d0/guard_flow.rs`)
- **`ComponentOrbitPlan` (`crates/blind-core/src/d0/crt.rs`)**: for `width <= 64` with `>= 2` undirected connected components in `SupportMatrix`, extracts each component's exact local orbit `(mu, period, masks, periodic_or_mask, periodic_and_mask)` up to `MAX_COMP_ORBIT = 4096`.
- **Exact `u128` CRT Query (`earliest_any_event_u128`)**: scans pre-period steps `t < mu_c_max`, short-circuits impossible conjunctions in $O(1)$ via `periodic_or_mask` / `periodic_and_mask`, scans single-component targets directly, and folds multi-component residue congruences with non-coprime `crt_pair` (`extended_gcd`, capped at `MAX_CRT_COMBINATIONS = 1024`) to return `HitAt(t)`, `ProvenNever`, `NoneInWindow`, or `TooComplex`.
- **GuardFlow Integration & Face Matrix Deduplication (`d0/guard_flow.rs`)**: `GuardFlowPlan::try_crt_face_step` pairs `build_op_guard_specs` / `compute_face_watches_u64` with `ComponentOrbitPlan` to jump multi-cycle D0 dormancy and `evaluate_until_conjunctions` triggers in $O(1)$ CRT steps, while `face_active_sigs` + `active_matrices` deduplicate compiled `Arc<NatMatrix>` instances across distinct `relevant_mask` keys sharing identical active ops.

### 3. Hierarchical Sub-Classification, Guarded Call Stripping & L1 Lifting (`hierarchy/lift.rs`, `mod.rs`, `inductive.rs`)
- **`HierarchyClass` (`crates/blind-core/src/hierarchy/lift.rs`)**: `classify_hierarchy_kind` partitions hierarchical regions into `PureD0Tree`, `AutonomousCalls`, `ConstantTimerLinear`, and `GeneralHierarchical`.
- **Read-Only Guarded Call Stripping (`try_eval_autonomous_calls` in `hierarchy/mod.rs`)**: calls guarded by an unwritten variable (`!written[gv]`) are statically eliminated when `initial[gv] == 0` (`is_dead_call`) or stripped of their constant-true guard (`guard_always_true`) so autonomous calls still collapse into counter/shadow payment accumulators.
- **L1 `(M, B)` Semigroup Lifting (`try_eval_l1_resource_loop` in `hierarchy/lift.rs`)**: lifts `ConstantTimerLinear` / constant-timer `PureD0`-child L1 regions with `width <= 32` into an exact augmented `(M, debit_rows)` semigroup over $O(\log T)$ binary matrix exponentiation under `BitBudget` (with 1-step peel fallback when timers stabilize after pass 1).
- **Adaptive Stall Backoff (`hierarchy/inductive.rs`)**: scales Brent core probe limits geometrically (`1, 4, 16..256`) on non-inductive stalls.

### 4. Persistent SQLite v2 `pid_index` & Attached Disk Session (`blind-store`, `blind-ffi`, `blind_tipl`)
- **Schema v2 (`SCHEMA_VERSION = 2` in `crates/blind-store/src/schema.rs`)**: adds `pid_index (pid_dec, limits_key, ir_hash, updated_at)` (`PRIMARY KEY (pid_dec, limits_key)`), persisted atomically in `save_pool` / `save_pool_delta`, hydrated on `load_into_pool` via `Pool::insert_loaded_pid_index`, and cleaned of orphaned rows in `prune_lru`. Cold reload enables zero-decode `Pool::analyze` (`ir_hits > 0, ir_misses == 0`).
- **Attached Session FFI (`blind-ffi`, `python/blind_tipl/__init__.py`)**: `BlindPool` exposes `blind_pool_attach_disk` (`Pool.attach_disk`) and `blind_pool_flush_disk` (`Pool.flush_disk`), keeping `DiskStore` open across incremental delta flushes without reopening SQLite or re-running DDL.

## Consequences
- `GeneralL0` residual across `1..100,000` is eliminated (`0 / 100,000`) while maintaining 100% bit-exact parity with `oracle.py` and `eval_region_literal` across 10,000+ differential fuzz evaluations.
- Multi-component D0 dormancy and constant/parameter-timer L1 resource loops resolve at $T = 10^{12}$+ without enumerating global cycle lengths, and attached SQLite v2 sessions reload with zero decode work.
