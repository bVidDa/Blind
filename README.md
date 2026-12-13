# Blind

> **The Integer Programming Language (TIPL) — Speed, with Memory as the final word.**

Blind (`v2.1.0`) is a high-performance `MIT OR Apache-2.0` Rust + Python (`blind-tipl`) engine for compiling, analyzing, accelerating, proving, synthesizing, and caching programs encoded under the immutable `pid-tree-v1` bijection and the `.xd` textual language.

Every positive integer $n \in \mathbb{N}^+$ decodes uniquely to an exact counter-machine tree operating on $\mathbb{N}^W$. Blind executes those programs at astronomical horizons ($T = 10^{12}$ and beyond) without losing exactness, certifies non-termination with standalone zero-`axiom` Lean 4 proofs and pure-`LIA` SMT-LIB2 (`z3`) verification scripts, bounds RAM via content-addressed structural interning, and persists durable mathematical facts to SQLite WAL v5 and zero-copy `BLNDSUCC` mmap snapshots.

---

## Highlights in `v2.1.0`

- **Exact Homogeneous-Cone Engine & Axiom 17 `ConeRouterLock` (`crates/blind-cone`, Wave 61):** Standalone zero-float, `wasm32`-compatible homogeneous hyperplane sign resolver & stateful `PathCone` (`resolve_delta_sign`, `resolve_delta_sign_batch`, `query_sign_possibilities`, `path_is_feasible`, `prune_cone_dead_ops`, `PathCone`), plus multi-cone / higher-period (`p = 3..8`) `ConeRouterLock` non-termination proofs (`cone_router_prove`) with zero-`axiom` Lean 4.36.0 & pure-`LIA` SMT-LIB2 export.
- **Forest of the Past ($P^{-1}$), Axiom 18 `BackwardBasinSaturation` & Prime Sieve Level 3 (Wave 62):** Exact concrete & symbolic backward pre-image engine (`past_predecessors`: `GardenOfEden` / `Finite` / `InfiniteRay`), exact zero-float asymptotic GoE density (`past_forest_profile`), saturated backward halting-basin proofs (`backward_basin_prove`, Axiom 18, zero-`axiom` Lean 4.36.0 + pure-`LIA` SMT-LIB2), and Level 3 arithmetic cone-pruned Prime Sieve (`prime_decompose_level3`).
- **La Gran Tabla v2 (`Past` Mode) & Blind Studio v4.1 (Wave 63):** Added 4-class `Past` / Garden-of-Eden phase rendering (`mode="past"` in Gödel & Morton), per-row parametric certificate tiling, general-L0 ray divergence, and offline **Blind Studio v4.1** Past Inspector fields (`in_degree_kind`, `in_degree_count`, `predecessors_sample`, `row_goe_permille`, `backward_basin_depth`).
- **`PrimeAtlas` v2 Taxonomy, Depth-3 MITM Inverse Synthesis, 32 MCP Tools & `102/102` Live Lean 4.36.0 (Wave 64):** Upgraded `PrimeAtlas` (`BLNDPRAT` v2) with Past-Forest taxonomy (`is_conservative`, `goe_permille`, `finite_basin_depth`) and depth-3 MITM compositional synthesis (`inverse_search_primes(..., max_compose_depth=3)`), delivered 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity across all `blind-cone` & `v2.1.0` APIs, expanded stdio MCP v2 to **32 tools + 5 resources** (`blind_past_forest`, `blind_prune_cone`), and verified **`102/102` live Lean 4.36.0 kernel theorems** (`16/16` in `--quick`).

### Previous `v2.0.0` Highlights

- **La Gran Tabla (`crates/blind-table`, Wave 57):** Standalone zero-float, `wasm32`-compatible 2D window renderer and cell inspector (`render_table_window`, `inspect_table_cell`) supporting arbitrary-precision (`10^300+`) Gödel p-adic sliding sieve + bitmask no-op filtering, Morton Z-order hypercube interval affine collapse, vertical `SuffixDag` sharing, and Asymptotic Fate classification (`Fixed`, `Periodic`, `Halts`, `ProvedNever`, `Diverges`, `Open`).
- **Tabla Periódica de Primos & 28–30 bit Prime Expedition (Wave 58):** Added `PrimeAtlas` (`BLNDPRAT` v1 compact binary snapshot), compositional inverse program synthesis (`inverse_search_primes`: direct prime lookup, tensor product $P_1 \otimes P_2$, and 2-step composition $P_2 \circ P_1$ with 100% literal verification), and reproducible sampled `[2^b, 2^b + N)` (`b in {28, 29, 30}`) frontier expedition script (`scripts/expedition_28b_30b.py`).
- **`blind-circuit` v3 & Universal External `GF(2)` Certifier (Wave 59A):** Added post-synthesis `GF(2)` algebraic rewriter `synthesize_gf2_v3` (`cols <= 128`, achieving `92` XORs on FIPS-197 AES `32x32` MixColumns [published heuristic SOTA: Maximov `91` / XZL `92`] and `<= 128` XORs on RFC 3713 Camellia `64x64` P-function) and universal external `GF(2)` circuit certifier `certify_gf2_circuit` emitting standalone zero-`axiom` Lean 4.36.0 (`BitVec`) equivalence proofs.
- **Real `bbchallenge` Formal Decider & `BlindBB` Lean 4.36.0 Proofs (Wave 59B):** Added zero-float `decide_bb_tm` (`PeriodicCycler`, `TranslatedCycler`, and Closed Tape Language `CTL`) emitting standalone Lean 4.36.0 proofs directly over `tmStep`/`tmRun`, validated on `BBCHALLENGE_REAL_CORPUS` (`python/blind_tipl/bb_decider.py`: 30 unmodified `BB(2)`–`BB(6)` & `3x3` machines with 0 false positives on all 10 real halters and 4 honest `"open"` holdouts including Antihydra and Skelet #1).
- **Blind Studio v4, 30 MCP Tools & `92/92` Live Lean 4.36.0 (Wave 60):** Upgraded `blind ui` to offline 5-tab **Blind Studio v4** with HiDPI Canvas2D **Grand Table Atlas** (`/api/table-window`, `/api/table-cell`, `/api/bb-decide`, `/api/circuit-certify`), exposed all v2.0.0 APIs with 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity, expanded stdio MCP v2 to **30 tools + 5 resources**, and verified **`92/92` live Lean 4.36.0 kernel theorems**.

### Previous `v1.9.x` Highlights

- **Compact Ports, Grouped Orbit Search, Periodic D0 Powers & Batch Synthesis (`v1.9.2`, [ADR 0018](docs/adr/0018-sequence-batches.md), [ADR 0019](docs/adr/0019-compact-ports-orbit-batches-and-periods.md)):** Shrunk `PortSignature` (`128 -> 40 B`) and `RegionIr` (`192 -> 104 B`) with `-20.9%` pool-accounted RAM (`reads()`/`consumes()`/`writes()`/`write_only()` iterator API), added ordered `SequenceAtlas.query_orbit_batch` (`5.3x–47.5x`, `-95.8%` query heap peak), certified `SparsePeriod` binary D0 powers (`74x–195x` warm at $T \approx 10^9$), ordered `synthesize_sequences` (`10.9x` on related recurrences), atomic `ActiveScientist` mode-preserving registration, and `-22.5%` D0 / `-17.3%` corpus / `-11.5%` `.xd` North Star latency improvements.
- **Benchmark Rigor & External Sweeper Cleanup (`v1.9.1`):** Fixed a conceptual labeling bug in `benchmarks/challenges/termcomp_ari_real.py` (separating `safety_invariant` from `non_terminating` when another guard variable drains to zero), wired `benchmarks/challenges/chccomp_lia_lin.py` (`_sweep_external_chc_dir`) and `termcomp_ari_real.py` (`_run_external_ari_sweep`) to actually invoke `parse_chc_to_multiloc_spec`/`parse_ari_to_multiloc_spec` + `verify_multiloc_its` on real external `.smt2`/`.ari` directories, and aligned all benchmark/README wording to accurately distinguish internal synthetic regressions from official external competitions.
- **3-Level Prime PID Sieve & 28-bit Frontier Filter (Wave 53):** Strict $\mathbb{N}^W$-equivalent `StrictNormalForm` (`PID 16,777,232 -> PID 8`), connected-component `PrimeFactorization` with passive sinks and preserved const-guard bifurcations, asymptotic-only `AsymptoticConjugacy`, and fast zero-heap `hunt_prime_frontier` filtering `99.05%` of the 28-bit L0 frontier before hitting `Pool` or the prover.
- **Multi-Location CFG Engine (`MultiLocIts`) & Hybrid `L1` Verification (Waves 54A–54B):** Added zero-float `verify_multiloc_its` (`PerLocOctagon`, `PerLocFarkasPolyhedron`, `PerLocModular`, `PerLocRanking`, `FinitePathTermination`) with pure-`LIA` SMT-LIB2 + Lean 4.36.0 proofs, `flatten_l1_to_l0` exact 1-token `JZDEC` stuttering flattening (`PID 342,709,206,928,087`), `ProofAxiom::HierarchicalMultiLocIts` (100% `L1` guard arities + mid-pass `x[sv]==0` drops), and multi-location `.ari`/`.smt2` parsers (`multiloc_formats.py`).
- **Cross-Level Mazurkiewicz Hoisting & Deterministic Parallel Engines (Waves 55A–55B):** Added `hoist_hierarchy_info` / `eval_hoisted_hierarchy` (`111x` speedup on hoisted `L1`/`L2`/`L3` hierarchies with exact `STOP`/`BitBudget` soundness) and deterministic `std::thread::scope` parallel engines in `blind-circuit` (`7.7x` AES `32x32`) and `blind-ehrhart` (`3.4x` Birkhoff `B_4`), plus `rc0.1` pool handle reuse / O(1) alias eviction and `rc0.2` budgeted L0 residual plan reuse.
- **Blind Studio v3, GIL-Free Heavy Eval, 26 MCP Tools & `76/76` Live Lean 4.36.0 (Wave 56):** Upgraded `blind ui` to offline 4-tab **Blind Studio v3** (`/api/prime-sieve`, `/api/prove`, `/api/its`, `/api/circuit`, `/api/ehrhart`, `/api/health`, plus Python `/api/discover` bridge and full legacy endpoint compatibility), released the Python GIL on heavy `AnalyzedProgram` evaluations (`steps > 1000`), expanded `blind_discover` with multi-loc ITS + L0 PID prime summaries, added **4 new MCP tools (`26 tools + 5 resources`)**, and verified **76/76 live Lean 4.36.0 kernel theorems** with 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity.

### Previous `v1.8.x` Highlights

- **Hardening & Compact SQLite v5 Snapshots (`v1.8.2`, [ADR 0015](docs/adr/0015-compact-sqlite-snapshots.md)):** Fixed projected `STOP` evaluation under tight bit budgets, `max_instructions` enforcement on cached `analyze`, D0 support eviction safety, stale LRU flag preservation, malformed delta validation in octagon proofs, dyadic search-weight high-bit alignment, and Python `ctypes` pool retention; added single-transaction compact `memdb`/`WITHOUT ROWID` v5 snapshots (21–38% smaller DB, 45–50% smaller WAL, ~2.0 ms first save) and portable Lean 4 CI/local checks.

- **Integrated 20-Challenge Regression & Format-Sweeper Suite (`v1.8.1`, `benchmarks/challenges/`):** Reproducible internal regression harness (`run_all.py`, `analyze_results.py`, `external_formats.py`, `multiloc_formats.py`, and `tests/test_challenge_benchmarks.py`) with synthetic reference suites inspired by `.ari`/`.smt2`/PNML/SBML/Normaliz/SPIRAL/MDS/Skolem/`.vnnlib`/bbchallenge plus `--external-dir` hooks to sweep real third-party corpora.

- **Constructive Guardless `L0` Minsky Compiler & Fast-Path L0 Architecture (Wave 49):** Added `build_universal_l0` (53-state, 7-register Universal FRACTRAN Minsky compiler to one fixed guardless `L0` PID using `min(c, q)` 1-token residual zero-test, with standalone zero-`axiom` Lean 4.36.0 `BlindUniversal` simulation proofs), sound $O(\text{ops})$ `MonotoneSubTuring` vs `ZeroTestCapable` classification, `fuse_relays` internal IR reduction, `QuotientCache`, and 4-stage `MacroStep` screening.
- **Compositional `depth >= 1` Hierarchical Verification (`CALL -> blind-its`, Wave 50):** Added `ProofAxiom::HierarchicalItsSummary` (`DeadCall`, `SingleStepCall`, `AffineDrainCall`, `DivModCall`) with live Lean 4.36.0 + pure-`LIA` SMT-LIB2 proofs and deterministic `census_depth1_frontier`.
- **`blind-circuit` v2 & `blind-ehrhart` Exact H-Rep Engine (Wave 51):** Upgraded `synthesize_gf2_xor` to `u128` (`cols <= 128`, Whirlpool `64x64`, Tellegen transposition, Boyar-Peralta/XZL lookahead achieving `94` XORs on FIPS-197 AES MixColumns [published heuristic SOTA: `91–92` XORs] with live Lean 4.36.0 `BitVec 32` equivalence proofs, plus exact Kraft `max_depth` and MCM/SHL proofs); added standalone `crates/blind-ehrhart` (`ehrhart_hrep`: zero-float Barvinok H-rep Ehrhart polynomials/quasi-polynomials and Normaliz `.in` parser, validating classical small-dim benchmarks such as Birkhoff `B_4` [`d=9`, 24 vertices] in `~9 ms`, Magic Squares `M_3`, and Ehrhart-Macdonald reciprocity).
- **Zero-Axiom `BlindQdq` Lean 4.36.0, Hankel `F_p` `seq_synth` deg `<= 10`, `blind_discover`, `bb_bridge` v2 & 22 MCP Tools (Wave 52):** Added `verify_qdq_int8(..., lean4=True)` (`BlindQdq` IBP + BaB Lean 4.36.0 proofs for coupled multi-layer INT8 networks), Hankel `F_p` fast screening + deg `<= 10` `seq_synth`, universal auto-detecting `blind_discover` across 7 formats, `bb_bridge.infer_inductive_tape_rules`, **22 MCP tools + 5 resources**, and **61/61 live Lean 4.36.0 kernel-verified theorems** with 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity.

### Previous `v1.7.x` Highlights

- **Build & Tooling Infrastructure (`v1.7.1`):** Extracted `blind-its` and `blind-circuit` into independent workspace crates (`blind_core::{its, circuit}` re-exports preserved), consolidated 59 integration test executables into 3 unified `tests/suite.rs` link targets, added `[profile.fast-test]` (`opt-level=1`, `sccache`-friendly), and tuned `scripts/verify_lean4_kernel.py` parallel workers (`min(12, cpu_count)`).

- **20M-PID Windowed L0 Closure (`2 -> 0` Open Survivors) & Real Lean 4.36.0 Kernel (`45/45`):** Backward Sink-Slicing (`SinkProjected`) closed the final 2 surviving 24-bit L0 cryptids (`PID 12,315,829` & `13,015,669`) from the sampled 20,000,000-PID L0 expedition (`4 x 5M` windows across 24–27 bits on 3 fixed probe seeds), while all Axioms 1–16 + `SinkProjected` + parametric Lean 4 proofs pass live **`lean 4.36.0` kernel checking (`45/45`)** with zero `axiom`/zero `sorry`. Also unlocked 12D Ehrhart 2.0 (`0.58–1.97 ms`), `lower_petri_net`, and phased `SawtoothCycle` SMT2 (`9,700 ms -> 4.55 ms`).
- **`NondetIts`, Signed `INT8 QDQ` Verifier & Certified Signed Skolem LRS (Waves 46–47):** Added exact `NondetIts` safety/termination verification (`verify_its`, live Z3 + Lean 4.36.0), `EdgeDd` v3 (`Mask256`, ROBDD-style compression for `rel <= 256` separable/low-entanglement guarded transfers), zero-float signed `INT8 QDQ` multi-layer neural network verification (`verify_qdq_int8`, pure `QF_LIA` SMT2), and certified zero-float signed Skolem & positivity decision procedure for orders `<= 5` (`decide_skolem_lrs`).
- **Non-Destructive Circuit SLP Synthesizers, `seq_synth` deg `<= 8`, `BB(6)` Bridge & 18 MCP Tools (Wave 48):** Added exact-verified, zero-float `synthesize_mcm_shl` (MCM shift-add/sub: `[713, 1245, 2039]` exact optimal `6` ops, `[713, 1435, 2039]` exact optimal `5` ops) and `synthesize_gf2_xor` (`GF(2)` XOR SLPs: `SKINNY 4x4` `3`, `Midori 4x4` `6`, Challenge-15 `8x8` `<= 16`, full `32x32` FIPS 197 AES MixColumns `<= 97` XORs vs `152` naive), upgraded `seq_synth` to deg `<= 8` / quasi period `<= 6`, added `blind_tipl.bb_bridge`, and expanded the stdio MCP v2 server to **18 tools + 5 resources** with 100% PyO3 == `ctypes` parity.
- **Previous `v1.6.0` / `v1.5.0` Foundations:** Axioms 13–16 (`PeriodicAffineStride`, `ModularEpochReturn`, `PassLinearInvariant`, 36-op `OctagonInvariant`), hierarchical `depth >= 1` SMT-LIB2 & `Comparator`-split Lean 4, sub-4 µs `10^12`-chip sandpile stabilization (`2.2–3.6 µs`), O(1) `BitBudget` pre-check (`3,018x`), `13.33M–15.50M PIDs/s` AVX2 SIMD census, `<0.3 ms` mmap `BLNDSUCC` `SuccinctStore`, `blind_tipl.chemistry`, and modular loopback Observatory v2.1.

---

## Architecture (6 Clean Layers)

```text
  .xd RPN Interpreter / Python Bindings (PyO3 `_core` + `ctypes` fallback) / Observatory v2.1 / `blind ui`
                       │  PyO3 `abi3-py310` (`blind-py`) + C ABI (`blind-ffi`)
                       ▼
  [6] blind-py & blind-ffi    ── GIL-free PyO3 `_core` (`memoryview`/NumPy batches, `SuccinctStore`, `hunt_frontier_batch`, BigInt),
                                 panic-safe C ABI (`cdylib`) fallback (`BLIND_FORCE_CTYPES=1`)
  [5] blind-cli               ── `decode`, `translate`, `eval`, `inspect`, `prove` (`--lean4`/`--smt2`), `search-seq`, `store`,
                                 `mcp` (32 tools + 5 resources), lazy `DiskWindow` `repl`, parallel/SIMD `census`, `synth-matrix`, `leaf-matrix`, `ui` (Blind Studio v4.1)
  [4] blind-store + table     ── Versioned SQLite WAL v5 (`pid_index`, `reverse_pids`, `d0_entries`, `hier_entries`, `DiskWindow`),
                                 `SequenceAtlas`, `PrimeAtlas` (`BLNDPRAT` v2 + depth-3 MITM `inverse_search_primes`), zero-copy mmap `BLNDSUCC`, `blind-table` (La Gran Tabla v2 + `Past` mode)
  [3] blind-core + satellites ── L0 universal/relay-fusion/prime-frontier/Axioms 8–18 (`ConeRouterLock`, `BackwardBasinSaturation`)/SinkProjected/Ehrhart 2.0/AVX2 SIMD/signed Skolem LRS,
                                 `blind-cone` (exact homogeneous cones + `PathCone`), `blind-ehrhart` (parallel Barvinok H-rep/Normaliz `.in`), `blind-its` (`NondetIts` + `MultiLocIts` + `bb` decider), `blind-circuit` v3 (`cols<=128` + external certifier),
                                 zero-`axiom` Lean 4.36.0 (`102/102`: `BlindCert`, `BlindIts`, `BlindUniversal`, `BlindCircuit`, `BlindQdq`, `BlindBB`),
                                 `seq_synth` (Hankel `F_p` deg `<= 10`), `d0/` (`EdgeDd` v3 `rel<=256`, signed `INT8 QDQ`),
                                 Hierarchy `L1 -> L0` stuttering + `HierarchicalMultiLocIts` + `HierarchicalItsSummary` + Mazurkiewicz hoisting + `Pool::inspect`
  [2] blind-ir                ── Canonical `RegionIr` + `IrHash`, Forest of the Past (`past/`), cone dead-op pruning (`cone_prune`), Prime PID Sieve, cross-level `hier_hoist`, rank-4 coexistence pruning, dead-at-cut, reservoir closure
  [1] blind-codec + bigint    ── Immutable `pid-tree-v1` bijection + `SmallNat` (`u64` inline -> `BigUint`) + `BitBudget`
```

## Quickstart

### 1. Build the Rust Engine, CLI & PyO3 `_core` Extension

```powershell
# Build Rust workspace, C ABI cdylib, and CLI
cargo build --release

# For the full test suite, use an active Python 3.10+ virtual environment
# and make Lean 4.36.0 available on PATH.
python -m pip install numpy z3-solver
lean --version
cargo test --workspace

# Run optimized latency checks serially on an idle machine.
cargo test --workspace --release -- --test-threads=1

# Optional: build and install the PyO3 `abi3-py310` native extension (`blind_tipl._core`)
python -m pip install maturin
maturin develop --release
```

When `blind_tipl._core` is not built (or when `BLIND_FORCE_CTYPES=1` is set), `blind_tipl` automatically falls back to `blind_tipl._bridge` (`ctypes` over `blind-ffi`).

### 2. Run the CLI & Local `blind ui` Workbench

```powershell
# Decode canonical PID 5633207
cargo run --release -p blind-cli -- decode 5633207

# Evaluate a program with RAM budget and SQLite v5 WAL mnemotechnic cache
cargo run --release -p blind-cli -- eval 7 --input "3 4" --steps 2 --stop 0 --db cache.sqlite

# Lazy DiskWindow console (`repl` interactive or `--batch` streaming with `--sync full`)
cargo run --release -p blind-cli -- repl --db cache.sqlite --max-ram-mb 128 --preload-first --sync normal

# Launch loopback-only (127.0.0.1) Matrix -> PID / ROBDD LeafMatrix UI
cargo run --release -p blind-cli -- ui --port 8787 --db cache.sqlite

# Parallel orthogonal engine coverage census over 1,000,000 L0 PIDs with ROBDD quotienting
cargo run --release -p blind-cli -- census --l0 --start 1 --count 1000000 --quotient

# Synthesize a canonical D0/L0 PID from a matrix, or compile a canonical ROBDD LeafMatrix
cargo run --release -p blind-cli -- synth-matrix --matrix "[[0,1],[1,1]]"
cargo run --release -p blind-cli -- synth-matrix --matrix "[[1,-1],[-1,1]]" --signed --canonical
cargo run --release -p blind-cli -- leaf-matrix 3 --l0 --resynth

# Structural PID radiograph, dual-prover Lean 4 + SMT-LIB2 proofs, BLNDSUCC store, and stdio MCP v2 server
cargo run --release -p blind-cli -- inspect 5633207 --json
cargo run --release -p blind-cli -- prove 1223239 --l0 --input "1,10,3" --stop 2 --lean4 - --smt2 -
cargo run --release -p blind-cli -- store build-succinct --start 1 --count 10000 --mode behavioral --out idx.blndsucc --json
cargo run --release -p blind-cli -- store lookup-succinct --store idx.blndsucc --pid 7 --json
cargo run --release -p blind-cli -- search-seq --l0 --count 1000 --seed 1,1 --prefix 1,2 --json
cargo run --release -p blind-cli -- mcp --db cache.sqlite --max-ram-mb 256
```

### 3. Run Python Tests, Modular Observatory v2.1, `.xd` Interpreter & Benchmarks

```powershell
$env:PYTHONPATH = "python"
python -m unittest discover -s tests -v
python -m blind_tipl.observatory --port 8788
python -m blind_tipl.compiler examples/binomial_inverse.xd
python benchmarks/run.py --mode quick --save benchmarks/results/latest.json
python benchmarks/run.py --mode quick --compare benchmarks/results/latest.json
```

In Python, `blind_tipl.simd_census_l0` / `blind_tipl.hunt_frontier_batch` / `blind_tipl.census` run deterministic AVX2 SIMD censuses and multithreaded frontier hunts, `blind_tipl.prove_never` emits verified non-termination certificates alongside zero-`axiom` Lean 4.36.0 (`lean4=True`, `parametric=True`, `split_spec=True`, flat & hierarchical `depth >= 1`) and pure-`LIA` SMT-LIB2 (`smt2=True`, flat & hierarchical `depth >= 1`) proofs, `blind_tipl.verify_its` / `verify_qdq_int8` / `decide_skolem_lrs` / `lower_petri_net` / `bb_bridge` expose exact ITS, signed INT8 QDQ, signed Skolem, Petri-net, and BB(6) verification, `blind_tipl.synthesize_mcm_shl` / `synthesize_gf2_xor` synthesize verified MCM shift-add/sub and `GF(2)` XOR hardware/crypto SLPs, `blind_tipl.SuccinctStore` / `build_succinct_store` / `behavioral_hash` provide `<0.3 ms` mmap behavioral indexing, `blind_tipl.chemistry` exposes 5 sound AST combinators and 7 verified nonlinear synthesis targets (`BidirectionalSynthesizer`), `blind_tipl.SequenceAtlas` / `search_sequence` / `synthesize_sequence` / `cone_densities` provide exact zero-float sequence search, `seq_synth` (deg `<= 8` / quasi period `<= 6`), and 12D Ehrhart 2.0 densities, `Pool.inspect(pid)` / `AnalyzedProgram.inspect()` emit `ProgramCertificate` radiographs, and `Pool.attach_disk` / `load_selected_disk` / `flush_disk` / `prune_disk` manage persistent SQLite v5 WAL sessions across `_core` (PyO3) and `_bridge` (`ctypes`) with 100% parity.

### Related sequences and repeated searches (RC2)

Use `synthesize_sequence` for one prefix. When several prefixes may share a transition,
`synthesize_sequences` returns the same descriptors in input order, including `None`
for unsolved rows. The batch shares one `max_order` and `max_ops` setting.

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

The Rust batch keeps up to four certified D0 templates for one call. The default
`max_cache_bytes=8192` is also the ceiling for estimated retained template bytes.
Use zero to disable reuse for unrelated inputs. The batch materializes its inputs and outputs, so split
large streams into related groups. Each result carries its own `limits_mode`.
Use `Limits(max_deltas=0)` for `d0` and `Limits()` for `canonical`.

For repeated searches over the same PID range and language, build one atlas and
reuse it for `query_orbit`, `query_orbit_batch` or `query_io`. Index each range once
because indexing adds weight. The atlas holds Python objects and analyzed handles
outside the pool's RAM accounting. Release it after the queries.

For several prefixes on the same seed and output coordinate, the batch returns
one result per prefix in order, including duplicates. A positive `max_results`
limits the ranked matches only. All matching clusters contribute to the exact
probabilities and predictions. Groups of up to 32 prefixes with caps up to 32
can share trajectories. Unbounded queries and unsupported weights keep the
individual path. See [ADR 0018](docs/adr/0018-sequence-batches.md) and
[ADR 0019](docs/adr/0019-compact-ports-orbit-batches-and-periods.md).

## Contributing & AI Benchmark Rules

Blind is designed as a **rigorous engineering benchmark for both human contributors and AI models**.
Before writing a single line of code, read [`AGENTS.md`](AGENTS.md), [`ROADMAP.md`](ROADMAP.md), [`CHANGELOG.md`](CHANGELOG.md), [`docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md`](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md), [`docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md`](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md), and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).
Every optimization must pass 100% differential oracle verification and clear the quantitative ROI gate on real workloads.
