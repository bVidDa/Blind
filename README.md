# Blind-A4

> **The Integer Programming Language (TIPL) — Speed, with Memory as the final word.**

Blind-A4 (`v1.5.0`) is a high-performance `MIT OR Apache-2.0` Rust + Python engine for compiling, analyzing, accelerating, proving, synthesizing, and caching programs encoded under the immutable `pid-tree-v1` bijection and the `.xd` textual language.

Every positive integer $n \in \mathbb{N}^+$ decodes uniquely to an exact counter-machine tree operating on $\mathbb{N}^W$. Blind-A4 executes those programs at astronomical horizons ($T = 10^{12}$ and beyond) without losing exactness, certifies non-termination with standalone zero-`axiom` Lean 4 proofs and pure-`LIA` SMT-LIB2 (`z3`) verification scripts, bounds RAM via content-addressed structural interning, and persists durable mathematical facts to SQLite WAL v5 and zero-copy `BLNDSUCC` mmap snapshots.

---

## Highlights in `v1.5.0`

- **Mathematical Leap II (Axioms 10–12), Dual-Prover SMT-LIB2 (`z3`) & Hierarchical `depth >= 1` Proofs:** Added `PeriodicOrbit`, `PositiveRegimeLock`, and `PassModularInvariant` alongside an independent pure-`LIA` SMT-LIB2 proof exporter (`crates/blind-core/src/smt2_export.rs`, `blind prove --smt2`, `prove_never(..., smt2=True)`), and extended `prove_never` + zero-`axiom`/zero-`sorry` Lean 4 compilation to hierarchical `depth >= 1` `CALL` programs (certifying canonical hardware `MOD` `PID 7,900,273`).
- **20M-PID Deep Frontier Expedition (`24–27` Bits) & Post-Axiom-12 Cryptid Audit ([`docs/research/TIPL_EXPEDITION_V150.md`](docs/research/TIPL_EXPEDITION_V150.md)):** Re-audited all 12 landmark 22–25b cryptids (`24/28` non-halting canonical pairs = `85.71%` formally proven; `10/12` PIDs 100% closed; `24/24` zero-`axiom` Lean 4 and `72/72` SMT-LIB2 VCs `unsat` in live `z3 4.16.0`), swept **20,000,000** 24–27b PIDs in `1,500.48 ms` (`13.33M PIDs/s` AVX2, `154,129` frontier PIDs, only **`98` unproven cryptids** = `0.00049%`, `0` exponential survivors), and established **`BB_TIPL(24,25,26,27) = 235` steps** anchored by minimal 24b mod-10 Pisano epoch-doubler `PID 11,811,272`.
- **Exact Performance, `seq_synth` v2 & Compact ROBDD/Scalar/SIMD Synthesis (Waves 37 & 39):** O(1) zero-float `BitBudget` pre-check (`PID 299,189` at $T=2^{21}$: `94,171 -> 31.2 µs`, `3,018x`), zero-alloc `u128`/`Nat` literal stepping (`PID 3,342,217`: `351.7 -> 29.3 µs`, `12.0x`), exact `i128` JSON parity, `seq_synth` v2 (`27/30` OEIS solved incl. `A000225`, `A001906`, and P-recursive `CALL` Factorials `A000142` `PID 5,354,477,617,757,154,288`), ROBDD leaf peeling (`leaf_ring_5`: `186 -> 4` ops / `1.0x`), clean `1x1` Euclidean chains (`[[65535]]`: `51 -> 25` ops, `A003313` ratio `1.215`), and multithreaded AVX2 `hunt_frontier_batch` (`11.4x`: `1,201 -> 105.5 ms` on 2M 24b PIDs).
- **AI-Native `MCP v2` Server (13 Tools + 4 Resources) & Observatory v2.1:** Upgraded `blind mcp` with MCP `2024-11-05` resources (`blind://guide/ai_researcher`, `blind://grammar/xd`, `blind://catalog/atoms_top15`, `blind://catalog/open_cryptids`) and 4 new research tools (`blind_compile_xd`, `blind_conjecture_check`, `blind_hunt_frontier`, `blind_export_formal`, 13 tools total). Upgraded zero-CDN, zero-`innerHTML` loopback Observatory (`python -m blind_a4.observatory`) to **v2.1** with `Export SMT-LIB2 (z3)`, 24b cryptid Phase Portrait presets (`PID 9451340`, `PID 10061672`), and distinct Axiom 10–12 colors.
- **Persistent Mnemotechnics & Molecular Chemistry Foundations (`v1.4.0`):** Deterministic `ST == MT` AVX2 census (`15.50M PIDs/s`), zero-copy `<0.3 ms` mmap `BLNDSUCC` `SuccinctStore` + canonical 128-bit `behavioral_hash`, and `blind_a4.chemistry` (`5` sound AST combinators, `7` verified nonlinear targets, `BidirectionalSynthesizer`).

---

## Architecture (6 Clean Layers)

```text
  .xd RPN Interpreter / Python Bindings (PyO3 `_core` + `ctypes` fallback) / Observatory v2.1 / `blind ui`
                       │  PyO3 `abi3-py310` (`blind-py`) + C ABI (`blind-ffi`)
                       ▼
  [6] blind-py & blind-ffi    ── GIL-free PyO3 `_core` (`memoryview`/NumPy batches, `SuccinctStore`, `hunt_frontier_batch`, BigInt),
                                 panic-safe C ABI (`cdylib`) fallback (`BLIND_A4_FORCE_CTYPES=1`)
  [5] blind-cli               ── `decode`, `translate`, `eval`, `inspect`, `prove` (`--lean4`/`--smt2`), `search-seq`, `store`,
                                 `mcp` (13 tools + 4 resources), lazy `DiskWindow` `repl`, parallel/SIMD `census`, `synth-matrix`, `leaf-matrix`, `ui`
  [4] blind-store             ── Versioned SQLite WAL v5 (`pid_index`, `reverse_pids`, `d0_entries`, `hier_entries`, `DiskWindow`),
                                 `SequenceAtlas`, zero-copy mmap `BLNDSUCC` `SuccinctStore` + 128-bit `behavioral_hash`
  [3] blind-core              ── L0 phase/bounds/cone-unroll/Axioms 8–12/octagons/Ehrhart/AVX2 SIMD census & frontier hunter,
                                 zero-`axiom` Lean 4 (flat + `depth>=1`) & pure-`LIA` SMT-LIB2 exporters, `seq_synth` v2,
                                 D0 Jordan/CH-16/BitBudget pre-check/GuardFlow/CRT/ROBDD leaf peeling/EFMDD,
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

In Python, `blind_a4.simd_census_l0` / `blind_a4.hunt_frontier_batch` / `blind_a4.census` run deterministic AVX2 SIMD censuses and multithreaded frontier hunts, `blind_a4.prove_never` emits verified non-termination certificates alongside zero-`axiom` Lean 4 (`lean4=True`, flat & hierarchical `depth >= 1`) and pure-`LIA` SMT-LIB2 (`smt2=True`) proofs, `blind_a4.SuccinctStore` / `build_succinct_store` / `behavioral_hash` provide `<0.3 ms` mmap behavioral indexing, `blind_a4.chemistry` exposes 5 sound AST combinators and 7 verified nonlinear synthesis targets (`BidirectionalSynthesizer`), `blind_a4.SequenceAtlas` / `search_sequence` / `synthesize_sequence` / `cone_densities` provide exact zero-float sequence search, `seq_synth` v2 synthesis, and Ehrhart densities, `Pool.inspect(pid)` / `AnalyzedProgram.inspect()` emit `ProgramCertificate` radiographs, and `Pool.attach_disk` / `load_selected_disk` / `flush_disk` / `prune_disk` manage persistent SQLite v5 WAL sessions across `_core` (PyO3) and `_bridge` (`ctypes`) with 100% parity.

## Contributing & AI Benchmark Rules

Blind-A4 is designed as a **rigorous engineering benchmark for both human contributors and AI models**.
Before writing a single line of code, read [`AGENTS.md`](AGENTS.md), [`ROADMAP.md`](ROADMAP.md), [`CHANGELOG.md`](CHANGELOG.md), [`docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md`](docs/adr/0012-engine-composition-structural-inspect-never-and-sequence-search.md), [`docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md`](docs/adr/0011-l0-plan-cache-symbolic-add-and-frontier-engines.md), and [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).
Every optimization must pass 100% differential oracle verification and clear the quantitative ROI gate on real workloads.
