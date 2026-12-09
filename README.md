# Blind-A4

> **The Integer Programming Language (TIPL) — Speed, with Memory as the final word.**

Blind-A4 (`v1.6.0`) is a high-performance `MIT OR Apache-2.0` Rust + Python engine for compiling, analyzing, accelerating, proving, synthesizing, and caching programs encoded under the immutable `pid-tree-v1` bijection and the `.xd` textual language.

Every positive integer $n \in \mathbb{N}^+$ decodes uniquely to an exact counter-machine tree operating on $\mathbb{N}^W$. Blind-A4 executes those programs at astronomical horizons ($T = 10^{12}$ and beyond) without losing exactness, certifies non-termination with standalone zero-`axiom` Lean 4 proofs and pure-`LIA` SMT-LIB2 (`z3`) verification scripts, bounds RAM via content-addressed structural interning, and persists durable mathematical facts to SQLite WAL v5 and zero-copy `BLNDSUCC` mmap snapshots.

---

## Highlights in `v1.6.0`

- **Axioms 13–16 & `98 -> 2` Cryptid Collapse ([`docs/research/OPEN_CRYPTID_CHALLENGE_PACK.md`](docs/research/OPEN_CRYPTID_CHALLENGE_PACK.md), [`docs/research/formalization.yaml`](docs/research/formalization.yaml)):** Added `PeriodicAffineStride` (Axioms 13–14), `ModularEpochReturn` (Axiom 15, $O(\log T)$ epoch evaluation), `PassLinearInvariant` (Axiom 16), and 36-op `OctagonInvariant` — formally closing **100% (`28/28`) of all 12 historical landmark cryptids** (`136/136` live `z3 4.16.0` VCs `unsat`) and **`96/98` (`97.96%`)** of the `v1.5.0` 20,000,000-PID (`24–27b`) surviving cryptids in `0.91 s` (`96/96` zero-`axiom` Lean 4, `366/366` live `z3` VCs `unsat`), leaving only **`2 / 20,000,000` (`0.00001%`)** open L0 survivors (`PID 12,315,829` & `13,015,669`).
- **Hierarchical SMT-LIB2 (`depth >= 1`) & `Comparator`-Split Lean 4:** Extended pure-`LIA` SMT-LIB2 proof export to hierarchical `CALL` programs (`PID 7,900,273`: `3/3` Z3 VCs `unsat`), added immutable `BlindA4Spec` / `BlindA4Proof` split Lean 4 bundles + parametric quantified proofs, and added a 5th MCP v2 resource **`blind://cryptids/open_pack`** (`13` tools + `5` resources) serving the 6 remaining open challenges (`12315829`, `13015669`, `Antihydra BB(6)`, `5n+1 Hydra`, `Mahler floor(3x/2)`, `Post 1921 3-Tag 0100`).
- **Sub-4 µs `10^12`-Chip Sandpile Stabilization, `seq_synth` v3 & Algebraic Engine Upgrades (Waves 43–44):** Cached `GuardFlowPlan` per `GradingLayer`, extended zero-alloc `probe_fast_deg12` to strides `1..=4`, and added zero-alloc fast-probe gating in `stop_fast.rs` — accelerating `10^12 + 5`-chip sandpile drops to **`2.2–3.6 µs`** (`P3` `4,663x`, `P4` `7,171x`, `S3` `12,561x`, `K3_sink` `4,936x`). Added `seq_synth` v3 (quasi-polynomial cyclotomic-Pascal D0 blocks, universal canonical `depth=1` `CALL` for `A000108` Catalan / `A000984` Central Binomials / `A001700` / `A002487` Stern diatomic), Ehrhart 2.0 (`d <= 12` order-polytope DP, `PID 1100 = 5/6`), `EdgeDd` v2 public API (`rel <= 64`), SCC Berkowitz (`rows <= 24`), and sound canonical synthesis pruning (`n = 6..8` proved, signed `3x3` `6.7x` faster).
- **Previous `v1.5.0` / `v1.4.0` Foundations:** O(1) zero-float `BitBudget` pre-check (`3,018x` on Fibonacci `PID 299,189`), `13.33M–15.50M PIDs/s` deterministic AVX2 SIMD census & `hunt_frontier_batch`, `seq_synth` v2 (`27/30` OEIS incl. P-recursive `CALL` Factorials), ROBDD leaf peeling (`leaf_ring_5`: `186 -> 4` ops), `<0.3 ms` zero-copy mmap `BLNDSUCC` `SuccinctStore`, `blind_a4.chemistry`, and modular loopback Observatory v2.1.

---

## Architecture (6 Clean Layers)

```text
  .xd RPN Interpreter / Python Bindings (PyO3 `_core` + `ctypes` fallback) / Observatory v2.1 / `blind ui`
                       │  PyO3 `abi3-py310` (`blind-py`) + C ABI (`blind-ffi`)
                       ▼
  [6] blind-py & blind-ffi    ── GIL-free PyO3 `_core` (`memoryview`/NumPy batches, `SuccinctStore`, `hunt_frontier_batch`, BigInt),
                                 panic-safe C ABI (`cdylib`) fallback (`BLIND_A4_FORCE_CTYPES=1`)
  [5] blind-cli               ── `decode`, `translate`, `eval`, `inspect`, `prove` (`--lean4`/`--smt2`), `search-seq`, `store`,
                                 `mcp` (13 tools + 5 resources), lazy `DiskWindow` `repl`, parallel/SIMD `census`, `synth-matrix`, `leaf-matrix`, `ui`
  [4] blind-store             ── Versioned SQLite WAL v5 (`pid_index`, `reverse_pids`, `d0_entries`, `hier_entries`, `DiskWindow`),
                                 `SequenceAtlas`, zero-copy mmap `BLNDSUCC` `SuccinctStore` + 128-bit `behavioral_hash`
  [3] blind-core              ── L0 phase/bounds/cone-unroll/Axioms 8–16/octagons/Ehrhart 2.0/AVX2 SIMD census & frontier hunter,
                                 zero-`axiom` Lean 4 (flat + `depth>=1` + Comparator split) & pure-`LIA` SMT-LIB2 exporters, `seq_synth`,
                                 D0 Jordan/CH-16/BitBudget pre-check/GuardFlow/CRT/ROBDD leaf peeling/`EdgeDd` v2,
                                 Hierarchy alpha-quotient/WCC-split/k-idempotent/L2+ replay/date-only `STOP`, `Pool::inspect`
  [2] blind-ir                ── Canonical `RegionIr` + `IrHash`, rank-4 coexistence pruning, dead-at-cut, reservoir closure
  [1] blind-codec + bigint    ── Immutable `pid-tree-v1` bijection + `SmallNat` (`u64` inline -> `BigUint`) + `BitBudget`
```

## Quickstart

### 1. Build the Rust Engine, CLI & PyO3 `_core` Extension

```powershell
# Build Rust workspace, C ABI cdylib, and CLI
cargo build --release
cargo test --workspace

# Optional: build and install the PyO3 `abi3-py310` native extension (`blind_a4._core`)
python -m pip install maturin numpy
maturin develop --release
```

When `blind_a4._core` is not built (or when `BLIND_A4_FORCE_CTYPES=1` is set), `blind_a4` automatically falls back to `blind_a4._bridge` (`ctypes` over `blind-ffi`).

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
python -m blind_a4.observatory --port 8788
python -m blind_a4.compiler examples/binomial_inverse.xd
python benchmarks/run.py --mode quick --save benchmarks/results/latest.json
python benchmarks/run.py --mode quick --compare benchmarks/results/latest.json
```

In Python, `blind_a4.simd_census_l0` / `blind_a4.hunt_frontier_batch` / `blind_a4.census` run deterministic AVX2 SIMD censuses and multithreaded frontier hunts, `blind_a4.prove_never` emits verified non-termination certificates alongside zero-`axiom` Lean 4 (`lean4=True`, `parametric=True`, `split_spec=True`, flat & hierarchical `depth >= 1`) and pure-`LIA` SMT-LIB2 (`smt2=True`, flat & hierarchical `depth >= 1`) proofs, `blind_a4.SuccinctStore` / `build_succinct_store` / `behavioral_hash` provide `<0.3 ms` mmap behavioral indexing, `blind_a4.chemistry` exposes 5 sound AST combinators and 7 verified nonlinear synthesis targets (`BidirectionalSynthesizer`), `blind_a4.SequenceAtlas` / `search_sequence` / `synthesize_sequence` / `cone_densities` provide exact zero-float sequence search, `seq_synth` v3 synthesis, and Ehrhart 2.0 densities, `Pool.inspect(pid)` / `AnalyzedProgram.inspect()` emit `ProgramCertificate` radiographs, and `Pool.attach_disk` / `load_selected_disk` / `flush_disk` / `prune_disk` manage persistent SQLite v5 WAL sessions across `_core` (PyO3) and `_bridge` (`ctypes`) with 100% parity.

## Contributing & AI Benchmark Rules

Blind-A4 is designed as a **rigorous engineering benchmark for both human contributors and AI models**.
Before writing a single line of code, read [`AGENTS.md`](AGENTS.md), [`ROADMAP.md`](ROADMAP.md), [`CHANGELOG.md`](CHANGELOG.md), [`docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md`](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md), [`docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md`](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md), and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).
Every optimization must pass 100% differential oracle verification and clear the quantitative ROI gate on real workloads.
