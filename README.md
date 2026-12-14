# Blind

> **The Integer Programming Language (TIPL) — Speed, with Memory as the final word.**

Blind (`v2.6.0`) is a zero-float `MIT OR Apache-2.0` Rust + Python (`blind-tipl`) + WebAssembly (`blind-wasm`) engine for compiling, accelerating, inverting, certifying, synthesizing, and caching counter-machine programs encoded under the immutable `pid-tree-v1` bijection, readable TIPL syntax, and the `.xd` language.

---

## Blind in Three Acts

1. **Act I — Exact Bijection & Astronomical Acceleration:** Every positive integer $n \in \mathbb{N}^+$ decodes uniquely via `pid-tree-v1` to an exact counter-machine tree operating on $\mathbb{N}^W$ (or compiles directly from readable TIPL / `.xd`). Blind accelerates flat `D0`/`L0` and hierarchical `CALL` programs to horizons of $T = 10^{12}$–$2^{512}$ without floating-point rounding, bounds RAM via content-addressed structural interning ($O(\log N)$ `EvictHeap` + accurate `tracked_bytes`), and persists mathematical facts to SQLite WAL v5 (`SCHEMA_VERSION = 5`), zero-copy `BLNDSUCC` mmap snapshots, and `BLNDPRAT` v2 prime atlases.
2. **Act II — Forest of the Past ($P^{-1}$), La Gran Tabla & Global `PhaseAtlas`:** Blind runs programs backward as well as forward — classifying pre-images (`GardenOfEden`, `Finite`, `InfiniteRay`, `Unknown`), accelerating backward temporal depth (`ExactFinite` ages to $10^{18}+$ via affine spine leaps), rendering arbitrary-precision 2D program-by-state windows (`Fate`, `Past`, `Age`, Macro-Zoom `1x -> 10^6x`, `Blind Query`, `trace_genealogy`), and partitioning $\mathbb{N}^W$ into exact homogeneous cones (`PhaseAtlas`) whose rational phase densities sum strictly to `1/1`.
3. **Act III — Constructive Universality & Zero-Axiom Formal Proofs:** Blind compiles both a **`544`-bit guarded native Bitwise Cyclic Tag (`UniversalBCT L0`) machine** (`36` ops, `19` vars, `26` guards — plus a formal `k >= 2` op lower-bound theorem) and a **`785`-bit guardless `UniversalCTS L0` machine** (`52` ops, `38` vars, `0` guards) with standalone Lean 4 soundness proofs, and emits independently verified pure-`LIA` SMT-LIB2 (`z3`) and live Lean 4.36.0 kernel-checked theorems (zero `axiom`, zero `sorry`, zero `Mathlib`, zero `native_decide`) spanning L0 Axioms 1–18, hierarchical `CALL`, `PhaseAtlas`, `UniversalBCT`/`UniversalCTS`, `NondetIts`/`MultiLocIts`, signed `INT8 QDQ`, `GF(2)`/MCM circuits, and `bbchallenge` Turing machines.

---

## Highlights (`v2.2.0` → `v2.6.0`)

### `v2.6.0` — `544`-Bit Native BCT Universal `L0`, `k = 2` Euclidean & `L1` `PhaseAtlas`, Past-Age Closure & General `L2` Algebraic Loops
- **Wave 1 (`544`-Bit Guarded Native BCT Universal `L0` + Formal `k >= 2` Bound):** Compiles Bitwise Cyclic Tag directly into one fixed guarded `L0` machine (`544` bits, `36` ops, `19` vars, `26` guards) with live `eval_universal_bct_l0` parity and standalone zero-`axiom` Lean 4.36.0 proofs for both BCT simulation soundness and the `∀ w op s, stepOp op (stepOp op s) = stepOp op s` (`k >= 2`) universal lower bound, wired identically across PyO3, `ctypes`, and WASM (`universal_bct`).
- **Wave 2 (Past Age Mutual-Exclusion & `k = 2` Euclidean `PhaseAtlas`):** Generalized `min(a,b) == 0` prefix propagation reduces `1..=5,000` Past Age `Unknown`s from `118 -> 3` (`97.5%` closed, 0 FP); polyhedral `EuclideanReflect` subtraction closes `41/41` (`100%`) polyhedrally separable `k = 2` `L0` primes (`1..=100,000` open primes `66/557 -> 25/557`, `95.5%` closed; 176-prime sweep `595/609 = 97.7%`).
- **Wave 3 (General `L2` Algebraic Loop Composition):** Pure `RegionIr`-level symbolic recognizers for `IteratedDiv`, `IteratedMul`, and `ValP` (both 3-op ceil-div and 10-op `$divmod` idioms) evaluate `$val_p(5 * 2^2000, 2)` and `$l0_digito`-style big-integer loops in microseconds with full `BitBudget` safety.
- **Wave 4 (`reduce_l1_to_l0` v2 & Native `L1` `PhaseAtlas`):** `IdempotentGuardRelay` (`extra_vars == 1`, zero-axiom Lean 4.36.0 proof) + mixed `call_plus_flat` lifts Canonical `1..=10,000` `L1 -> L0` reduction to **`90.39%`** (`81.62%` exact 1-pass), while native `build_l1_phase_atlas` (Route 1 + Single-`CallNode` Stabilization `P^2 = P`) closes **`98.07%`** of stratified `L1` `(pid, sv)` queries seamlessly via `build_phase_atlas(..., limits="l1"|"canonical")`.

### `v2.5.0` — Full Architectural Consolidation & Core Pipeline Unification
- **Phases 0, 1 & 2a (Hygiene, Unified Dispatch & Satellite Decoupling):** Workspace-wide `rustfmt` & `clippy -D warnings` hygiene (`0` files `> 1,000 LOC`), unified `wasm32`-clean **`blind-dispatch`** JSON facade eliminating 4× plumbing across `blind-wasm`/`blind-ffi`/`blind-cli`, domain-named store persistence (`persist_atlas.rs`), decoupled **`blind-circuit`** and standalone **`blind-bb`** satellite crates, and all three offline UIs preserved.
- **Phase 3 (Core Prover, Common Codegen & Warm L0 Convergence):** Removed subsumed `ProofAxiom::ModularInvariant`, fixed P0/P1 prover & `Pool::prove_never` bugs, deduplicated `-1,666 LOC` across Lean 4 & SMT-LIB2 exporters (`lean4_export/common*.rs`, `smt2_export/common.rs`), converged warm `Pool::evaluate` & `pool/stop_fast.rs` (`O(1)` cached `PhaseAtlas` hits + `T=10^18` warm acceleration), exposed `export_lean4_call_infinite_ray` with 100% PyO3 == `ctypes` parity, and consolidated the live `162/162` Lean 4.36.0 corpus into `scripts/lean4_corpus/`.

### Major Capabilities (`v2.2.0`–`v2.4.1`)
- **`785`-Bit Guardless `UniversalCTS L0` & 32-Bit 9M-PID Expedition (`v2.4.0`–`v2.4.1`, Wave 74):** Fused `JzDecInc` zero-shadow compiler producing one fixed `785`-bit guardless `L0` universal machine with Cook 2-Tag halt-preserving precondition enforcement, exact boundary checking (`eval_universal_cts_l0`), and a zero-axiom Lean 4.36.0 soundness module (`BlindUniversalCTS`), alongside the reproducible 9M-PID 32-bit survey (`scripts/expedition_32b_v240.py`).
- **Macro-Scale Grand Table Pyramid, `Blind Query` & Unified Genealogy (`v2.4.0`–`v2.4.1`, Wave 73):** Pure-integer `render_macro_pyramid` (`1x -> 10^6x` spans, `u128` tile bounds), multi-stage `query_programs_l0` (`Blind Query` with `require_phase_mixed`), and `trace_genealogy` uniting $10^{18}+$ backward age leaps, exact decimal offsets, `PhaseAtlas` densities, and forward orbits.
- **Readable TIPL Compiler & Zero-Dependency `blind-wasm` (`v2.4.0`, Wave 75):** Pure-Rust `compile_tipl_source` (arrow, `x`-prefixed, tuple, and nested `CALL` syntax with live `L1 -> L0` reduction) and standalone `crates/blind-wasm` (`[profile.wasm-release]`, 5-symbol linear-memory ABI, zero `wasm-bindgen`) powering the offline browser explorer in [`web/blind-wasm-demo/`](web/blind-wasm-demo/).
- **Global Zero-Float `PhaseAtlas`, $10^{18}+$ Backward Age & Exact `L1 -> L0` Reduction (`v2.3.0`, Waves 69–72):** `build_phase_atlas` + parametric Lean 4 / `QF_LIA` proofs (`609/609` atlases across all 176 L0 primes in `1..=10,000`), `compute_past_age` + `TableMode::Age` + depth `2..4` `CALL` past inversion + Hierarchical Axiom 18, exact symbolic `reduce_l1_to_l0` + `CALL`-lift `inverse_search_hier`, and `DiskStore v5` slots `110..114` (`SCHEMA_VERSION = 5` unchanged).
- **Hierarchical Past-Forest, Wildcard MITM Synthesis & `14.8M PIDs/s` Prime Frontier (`v2.2.0`–`v2.2.1`, Waves 65–68):** Sound `InDegreeKind::Unknown` for `CALL` past queries, `41x–52x` zero-churn `box_goe_permille`, partial `None`-wildcard depth-3 MITM synthesis (`inverse_search_primes_partial`), accurate `Pool` RAM accounting + `shrink_to_fit()`, zero-alloc stack `PathCone` (`blind-cone`), zero-copy `as_bytes=True` `512x512` Grand Table, and parallel `hunt_prime_frontier`.
- **Three Offline UIs, 44 MCP Tools & `162/162` Live Lean 4.36.0:**
  - **Blind Studio v5** (`blind ui`): 6 offline loopback tabs — Prime PID Explorer, Proof & Verification Lab, Circuit & Polytope Studio, Universal Discover, Grand Table Atlas (Fate / Past / Age + Macro-Zoom + Blind Query), and Lab & Specimens (1-Click Gallery, `L0`/`L1` Inverse Synthesis, TIPL Compiler, Canvas 2D Genealogy).
  - **Observatory v2.1** (`python -m blind_tipl.observatory`): Modular loopback scientific workbench with Phase Portraits, Molecular Chemistry, Active Scientist, and `.xd`/Lean 4/SMT2 export.
  - **Offline WASM Explorer** (`web/blind-wasm-demo/`): Client-side browser explorer compiled directly from `blind-wasm` (verified via `scripts/package_v240.py`).
  - **Stdio MCP v2 (`blind mcp`):** **44 tools + 5 resources** over zero-extra-dep JSON-RPC 2.0, plus **`162/162` live Lean 4.36.0** theorems (`scripts/lean4_v240_corpus.py`), **`seq_synth` deg `<= 10`** (Hankel `F_p`, quasi-polynomials, rational P-recursive & Stern diatomic `CALL`), and 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity.

---

## Architecture (16 Crates: Core TIPL + Satellites)

```text
  Interfaces & UIs:
    Blind Studio v5 (`blind ui`) | Stdio MCP v2 (44 tools) | Observatory v2.1 | Offline WASM Explorer
    Python `blind-tipl` (PyO3 `_core` + `ctypes` fallback) | `.xd` & Readable TIPL Compilers
         │                               │                                 │
         ▼                               ▼                                 ▼
  [Entry]   blind-cli (14 cmds)      blind-py (PyO3 abi3)      blind-ffi (C ABI)   blind-wasm (5-sym ABI)
                 └─────────────────────────┴──────────────────────────┬──────────────────┘
                                                                      ▼
  [Facade]  blind-dispatch  ── Single wasm32-clean JSON facade (optional `extended` satellite routes)
                 │                                                    │ (optional `--features extended`)
                 ▼                                                    ▼
  [Core]    blind-store (SQLite v5 / BLNDSUCC / PrimeAtlas / hier_inverse; wasm32 via --no-default-features)
            blind-table (Grand Table v2: Fate, Past, Age, Macro-Zoom, Genealogy; wasm32)
            blind-core  (D0, L0 Axioms 1–18, PhaseAtlas, UniversalCTS, Hierarchy, seq_synth<=10, Pool; wasm32)
            blind-ir    (RegionIr, IrHash, Past-Forest P^-1, Prime Sieve, cone_prune, hier_hoist; wasm32)
            blind-cone  (Zero-alloc exact homogeneous cones & PathCone; wasm32)
            blind-codec + blind-bigint (pid-tree-v1 bijection, SmallNat SVO, BitBudget; wasm32)

  [Satellites — Independent wasm32-clean Research Crates]
            blind-its     (NondetIts + MultiLocIts CFG safety/termination + Lean 4/SMT2)
            blind-bb      (bbchallenge TM decider: Periodic/Translated/CTL + BlindBB Lean 4)
            blind-circuit (GF(2) XOR v3 `cols<=128` [92-XOR AES], MCM/SHL, external Lean 4 certifier)
            blind-ehrhart (Parallel Barvinok H-rep Ehrhart polynomials/quasi-polynomials & Normaliz .in)
```

See [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) for the full dependency graph, `wasm32` matrix, and all 21 ADRs (`0001`–`0021`).

---

## Quickstart

### 1. Build the Rust Engine, CLI, PyO3 `_core` & WASM Bundle

```powershell
# Build Rust workspace, C ABI cdylib, and CLI
cargo build --release

# Fast parallel verification (Quick, Release, or Full incl. wasm32 + 162/162 Lean 4 theorems)
.\scripts\fast_check.ps1 -Mode Quick
.\scripts\fast_check.ps1 -Mode Full

# Optional: build and install the PyO3 `abi3-py310` native extension (`blind_tipl._core`)
python -m pip install maturin numpy z3-solver
maturin develop --release

# Optional: build and verify the offline WebAssembly bundle (`dist/blind-wasm/`)
python scripts/package_v240.py
```

When `blind_tipl._core` is not built (or when `BLIND_FORCE_CTYPES=1` is set), `blind_tipl` automatically falls back to `blind_tipl._bridge` (`ctypes` over `blind-ffi`) with 100% API parity.

### 2. Run the CLI, Blind Studio v5 & MCP v2

```powershell
# Decode canonical PID 5633207 or evaluate with SQLite v5 WAL mnemotechnic cache
cargo run --release -p blind-cli -- decode 5633207
cargo run --release -p blind-cli -- eval 7 --input "3 4" --steps 2 --stop 0 --db cache.sqlite

# Launch loopback-only (127.0.0.1) 6-tab Blind Studio v5
cargo run --release -p blind-cli -- ui --port 8787 --db cache.sqlite

# Lazy DiskWindow console (`repl` interactive or `--batch` streaming)
cargo run --release -p blind-cli -- repl --db cache.sqlite --max-ram-mb 128 --preload-first --sync normal

# Parallel AVX2 SIMD census, matrix/ROBDD synthesis, radiograph, dual-prover Lean 4 + SMT2, BLNDSUCC, MCP
cargo run --release -p blind-cli -- census --l0 --start 1 --count 1000000 --quotient
cargo run --release -p blind-cli -- synth-matrix --matrix "[[0,1],[1,1]]"
cargo run --release -p blind-cli -- leaf-matrix 3 --l0 --resynth
cargo run --release -p blind-cli -- inspect 5633207 --json
cargo run --release -p blind-cli -- prove 1223239 --l0 --input "1,10,3" --stop 2 --lean4 - --smt2 -
cargo run --release -p blind-cli -- store build-succinct --start 1 --count 10000 --mode behavioral --out idx.blndsucc --json
cargo run --release -p blind-cli -- search-seq --l0 --count 1000 --seed 1,1 --prefix 1,2 --json
cargo run --release -p blind-cli -- mcp --db cache.sqlite --max-ram-mb 256
```

### 3. Python API, Observatory v2.1, `.xd` Interpreter & Benchmarks

```powershell
$env:PYTHONPATH = "python"
python -m unittest discover -s tests -v
python -m blind_tipl.observatory --port 8788
python -m blind_tipl.compiler examples/binomial_inverse.xd
python scripts/lean4_v240_corpus.py --quick
python benchmarks/run.py --mode quick --save benchmarks/results/latest.json
```

In Python (`import blind_tipl as blind`), core surfaces include `Pool` (`analyze`, `evaluate`, `first_zero_until`, `inspect`, `attach_disk`, `load_selected_disk`, `flush_disk`, `prune_disk`, `shrink_to_fit`), `compile_tipl_source`, `build_phase_atlas`, `past_age`, `trace_genealogy`, `render_table_window` (`as_bytes=True`), `render_macro_pyramid`, `query_programs`, `build_universal_cts_l0`, `prove_never` (`lean4=True`, `smt2=True`, `parametric=True`), `export_lean4_call_infinite_ray`, `reduce_l1_to_l0`, `inverse_search_primes` (including `None` wildcards) / `inverse_search_primes_batch` / `inverse_search_hier`, `SequenceAtlas` / `synthesize_sequence` / `synthesize_sequences` (deg `<= 10`), `SuccinctStore`, `simd_census_l0` / `hunt_prime_frontier`, and satellite modules (`verify_its`, `verify_multiloc_its`, `decide_bb_tm`, `synthesize_gf2_v3`, `certify_gf2_circuit`, `synthesize_mcm_shl`, `ehrhart_hrep`, `verify_qdq_int8`, `decide_skolem_lrs`, `blind_discover`, `blind_tipl.chemistry`).

### Related Sequences and Repeated Searches (RC2 Batch API)

Use `synthesize_sequence` for a single prefix, or `synthesize_sequences` when several prefixes share a transition (returning descriptors in input order, including `None` for unsolved rows, sharing a bounded 4-slot / `max_cache_bytes=8192` certified D0 template cache):

```python
import blind_tipl as blind

fib, lucas = blind.synthesize_sequences([
    (1, 1, 2, 3, 5, 8, 13, 21),
    (2, 1, 3, 4, 7, 11, 18, 29),
])
assert fib["pid"] == lucas["pid"]
assert fib["initial_state"] != lucas["initial_state"]

def search_prefixes(prefixes):
    with blind.Pool() as pool:
        atlas = blind.SequenceAtlas(limits=blind.Limits(max_depth=0))
        atlas.index_range(pool, start=1, count=400)
        return atlas.query_orbit_batch((1, 1), prefixes, max_results=5)
```

For repeated searches over the same PID range and language, build one `SequenceAtlas` once and reuse it across `query_orbit`, `query_orbit_batch` (groups of up to 32 prefixes with caps up to 32 sharing trajectories while preserving exact dyadic weights), or `query_io`, then release it when done. Each synthesis result carries its own `limits_mode` (`Limits(max_deltas=0)` for `d0`, `Limits()` for `canonical`). See [ADR 0018](docs/adr/0018-sequence-batches.md) and [ADR 0019](docs/adr/0019-compact-ports-orbit-batches-and-periods.md).

---

## Contributing & Engineering Rigor

Blind is maintained as a **rigorous engineering benchmark for both human contributors and AI agents**. Before making changes, read [`AGENTS.md`](AGENTS.md), [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`ROADMAP.md`](ROADMAP.md), [`CHANGELOG.md`](CHANGELOG.md), and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md). Every optimization must pass 100% differential oracle parity, zero-float exactness, PyO3 == `ctypes` parity, and quantitative ROI verification.
