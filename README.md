# Blind-TIPL (`v3.2.0`)

**Blind-TIPL** is an exact, zero-float execution, backward-inversion, and formal verification engine for **TIPL** (*The Integer Programming Language*). Every positive integer $p \in \mathbb{N}^+$ decodes bijectively via `pid-tree-v1` to a deterministic counter-machine AST over $\mathbb{N}^W$ composed of guarded/unguarded delta transfers and nested `CALL` loops. All fast evaluators, `PhaseAtlas` partitions, and non-halting certificates preserve bit-exact equivalence with the literal step-by-step semantics and export standalone proofs checked by **Lean 4.37.0** without `sorry`, custom axioms, or Mathlib.

## Ecosystem

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.6.0) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1          │
│  FastDag/Tetrate · 0-open census · Compact loops · --opt · 13 Lean mods │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.2.0)              │  │  Limb-TILC  (v1.1.0)            │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · La Gran Tabla · ITS  │  │  BLC 4..=43 · Ω_λ · BB_λ · Golf │
│  GF(2)/MCM · MCP · WASM · Lean 4   │  │  limb-rpc-1 · 5 deps · Lean 4   │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

`Blind-TIPL` is a pure leaf repository with zero dependencies on `Limb-TILC` or `Pimp-PLIM`. The `.xd` high-level language and dual compiler live in [`Pimp-PLIM`](https://github.com/bVidDa/Plim).

## Verifiable Results

| Domain | Verified Result | Reproduce (1 Command) | Formal Proof |
| :--- | :--- | :--- | :--- |
| **`PhaseAtlas`, `L1H1-D0` & Universality Bounds** | `771 / 771` (`100%`) irreducible `k = 2` L0 primes closed (`k >= 3` lower bound); Canonical `L2` `PhaseAtlas(0)` `288/368` via `HierSinkSlice`; native `L1H1-D0` `PhaseAtlas` & `|B| = 1` dichotomy; `340`-bit guarded `UniversalBctL0` & `785`-bit guardless `UniversalCtsL0` | `cargo test --profile release-fast -p blind-core --test suite l0_phase_atlas` | `export_two_op_decidable_lean4()`, `BlindL1H1D0Decidable`, `UniversalBctL0`, `UniversalCtsL0` |
| **L0 Census & Cryptid Closure** | `0` open in 20M 24-bit L0 windows; `0` survivors in `1..=100M`, `0` open primes in `1..=200M`, and `28/32` first-billion L0 closure (Axioms 1–21 incl. `ModularConeRouter`, `HomogeneousScaling`, `ConstGuardProjected`) | `cargo test --profile release-fast -p blind-core --test suite v320_w1_proofs` | Live Lean 4.37.0 (`0` `sorry`, standard axioms) |
| **La Gran Tabla & Backward Past ($P^{-1}$)** | Exact 2D `Fate` / `Past` / `Age` rendering in Gödel & Morton coordinates; exact `10^18+` primordial ancestor leaping (`trace_genealogy`) | `cargo test --release -p blind-table` | `HierPast::InfiniteRay`, `BackwardBasinSaturation` |
| **Linear Circuits (`GF(2)` / `MCM` / `CMM`)** | `Whirlpool` & `Khazad` `64x64` `414` XOR, `AES InvMixColumns` `94` XOR, `AES MixColumns` `90` XOR; optimal `SCM 699829` (`6` ops) & `HEVC`/`VVC` | `cargo test --release -p blind-circuit` | O(k) term-mode `BlindCircuit` / `BlindMcm` / `BlindCmm` Lean 4.37.0 |
| **Lean 4.37.0 Kernel Corpus** | `146 / 146` standalone proof modules, `168 / 168` theorems checked live by `lean` (`v4.37.0`) | `python -B scripts/lean4_v240_corpus.py` | Zero `sorry`, zero custom `axiom`, zero Mathlib |

## Quickstart

Requirements: Rust `stable` (with `wasm32-unknown-unknown` target), Python `>= 3.10`, and optionally Lean `4.37.0` (pinned in [`lean-toolchain`](lean-toolchain)).

```powershell
# 1. Build and run all Rust tests (`--profile release-fast`; use `--release` for LTO binaries)
cargo build --profile release-fast --workspace --exclude blind-py
cargo test --profile release-fast --workspace

# 2. Build the PyO3 extension and verify PyO3 == ctypes parity
cargo build --profile release-fast -p blind-py --features extension-module
Copy-Item target\release-fast\_core.dll python\blind_tipl\_core.pyd -Force
Copy-Item target\release-fast\blind_ffi.dll python\blind_tipl\blind_ffi.dll -Force
python -B scripts/run_py_tests.py --backend both

# 3. Run the CLI, North Star smoke benchmarks, and Lean 4.37.0 corpus
.\target\release-fast\blind.exe decode 5633207
.\target\release-fast\blind.exe eval 7 --input "3 4" --steps 2 --stop 0
python -B benchmarks/run.py --mode smoke
python -B scripts/lean4_v240_corpus.py
```

### Offline WebAssembly Demo

A static, zero-server browser demo built from `crates/blind-wasm` (`wasm32-unknown-unknown`, `[profile.wasm-release]`) lives in [`web/blind-wasm-demo/`](web/blind-wasm-demo/). From a clean checkout, build the `.wasm` module first (`cargo build --profile wasm-release -p blind-wasm --target wasm32-unknown-unknown` and copy `target/wasm32-unknown-unknown/wasm-release/blind_wasm.wasm` into `web/blind-wasm-demo/`), then serve the folder locally (e.g., `python -m http.server -d web/blind-wasm-demo 8000`) or open `index.html` and select `blind_wasm.wasm`.

## For AI Agents

- **Engineering rules & invariants:** read [`AGENTS.md`](AGENTS.md) before modifying any file.
- **MCP & JSON wire contract:** [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) documents `blind mcp` (`44` stdio JSON-RPC 2.0 tools + `5` resources), CLI JSON schemas, and `blind-wasm` dispatch.
- **Documented dead ends:** [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) records approaches already falsified so they are not repeated.
- **Full verification script:** `powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1 -Mode Full`.

## Documentation

| Document | Scope |
| :--- | :--- |
| [`docs/FORMAT.md`](docs/FORMAT.md) | Immutable `pid-tree-v1` bijection (`N+ <-> AST`) and golden vectors |
| [`docs/SEMANTICS.md`](docs/SEMANTICS.md) | Exact operational semantics over $\mathbb{N}^W$ and `StopResult` |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | 16-crate acyclic workspace, `wasm32` matrix, and ADRs `0001`–`0021` |
| [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) | `blind mcp`, CLI JSON, `blind-wasm`, and PyO3/`ctypes` boundary contract |
| [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) | Locally measured performance and memory baselines |
| [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) | Falsified research paths and exact reopening conditions |

## License

Dual-licensed under [`LICENSE-MIT`](LICENSE-MIT) or [`LICENSE-APACHE`](LICENSE-APACHE) (Apache 2.0), Copyright (c) 2026 David Beteta.
