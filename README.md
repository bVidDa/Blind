# Blind-TIPL (`v3.2.1`)

**Blind-TIPL** is an exact, zero-float execution, backward-inversion, and formal verification engine for **TIPL** (*The Integer Programming Language*). Every positive integer $p \in \mathbb{N}^+$ decodes bijectively via `pid-tree-v1` to a deterministic counter-machine AST over $\mathbb{N}^W$ composed of guarded/unguarded delta transfers and nested `CALL` loops. All fast evaluators, `PhaseAtlas` partitions, and non-halting certificates preserve bit-exact equivalence with the literal step-by-step semantics and export standalone proofs checked by **Lean 4.37.0** without `sorry`, custom axioms, or Mathlib.

## Ecosystem

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.8.1) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1 (9 ops)  │
│  FastDag · 10M EID (1 open) · 8-target prove · 27 Lean · 350 theorems   │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.2.1)              │  │  Limb-TILC  (v1.2.2)            │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · 24 ProofAxioms       │  │  BLC 4..=46 · 40 BLC tags       │
│  FRACTRAN/ITS · 11 static+132 dyn  │  │  limb-rpc-1 · 5 deps · 81 Lean  │
│  Lean · MCP · WASM                 │  │  382 theorems                   │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

`Blind-TIPL` is a pure leaf repository with zero dependencies on `Limb-TILC` or `Pimp-PLIM`. The `.xd` high-level language and dual compiler live in [`Pimp-PLIM`](https://github.com/bVidDa/Plim).

## Verifiable Results

| Domain | Verified Result | Reproduce (1 Command) | Formal Proof |
| :--- | :--- | :--- | :--- |
| **`PhaseAtlas`, `L1H1-D0` & Universality Bounds** | `771 / 771` (`100%`) irreducible `k = 2` L0 primes closed (`k >= 3` lower bound); Canonical `L2` `PhaseAtlas(0)` `288/368` via `HierSinkSlice`; native `L1H1-D0` `PhaseAtlas` & `card(B) = 1` dichotomy; `222`-bit Canonical / `209`-bit Tight `U-RC2CM` `L1`, `340`-bit `UniversalBctL0` & `785`-bit guardless `UniversalCtsL0` | `cargo test --profile release-fast -p blind-core --test suite l0_phase_atlas` | `lean/BlindTheory/Theorems/` (`TwoOpDecidable`, `L1H1D0Decidable`, `UniversalBct340`, `UniversalCts785`, `UniversalRc2cm*`) |
| **L0 & Canonical Census / Cryptid Closure** | `0` survivors in `1..=100M`, `0` open primes in `1..=200M`, `28/32` first-billion L0 closure (Axioms 1–21); Canonical stack census at `15.88M PIDs/s` (`0` `GeneralHierarchical` in `1..=2M`) | `cargo test --profile release-fast -p blind-core --test suite v320_w1_proofs` | Live Lean 4.37.0 (`0` `sorry`, standard axioms) |
| **La Gran Tabla & Backward Past ($P^{-1}$)** | Exact 2D `Fate` / `Past` / `Age` rendering in Gödel & Morton coordinates; exact `10^18+` primordial ancestor leaping (`trace_genealogy`) | `cargo test --release -p blind-table` | `HierPast::InfiniteRay`, `BackwardBasinSaturation` |
| **`FRACTRAN` & Generalized `blind-its`** | 2-level lex `PerLocRanking`, coupled polyhedron × modular, pure-`LIA` `ItsDivWitness`, `L2+` `HierItsSummary`; native `FRACTRAN -> MultiLocIts` (unreduced fraction semantics: e.g. `4/2` requires `x_2 >= 1` and is not reduced to `2/1`) proves Conway `PRIMEGAME` (`846 µs`), `ADDER` (`562 µs`), and `MULT` ($\forall a, b \ge 0$, `36.9 ms`) | `cargo test --profile release-fast -p blind-core --test suite v320rc2_w4` | Zero-axiom `BlindIts` & `BlindFractran` Lean 4.37.0 proofs |
| **Verified TIPL Champions** | `U-RC2CM` (`222`b Canon / `209`b Tight), `UniversalBctL0` (`340`b), `Rule 110` (`263`b/`314`b), `Collatz` (`31`b/`43`b), `Antihydra` (`63`b L1 / `74`b L0), Graham's number (`64`b L4 $> g_1$, `206`b L0 $> g_{64}$), Laver $q(5)$ (`269`b L2 / `273`b L0) | `cargo test --profile release-fast -p blind-core champion_catalog` | Roundtrip + `Pool == Literal` + Lean 4 for universal champions |
| **Lean 4.37.0 Library & Dynamic Corpus** | `11 / 11` precompiled `.lean` modules in `lean/BlindTheory/` (`70 / 70` `#print axioms`, `0` warnings) + `132 / 132` dynamic modules (`154 / 154` theorems, `1,905` `#print axioms`, `8.77 s`) | `.\scripts\audit_all_lean.ps1; python -B scripts/lean4_v240_corpus.py` | Zero `sorry`, zero custom `axiom`, zero Mathlib, `0` warnings |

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

# 3. Run the CLI, North Star smoke benchmarks, and Lean 4.37.0 audits
.\target\release-fast\blind.exe decode 5633207
.\target\release-fast\blind.exe eval 7 --input "3 4" --steps 2 --stop 0
python -B benchmarks/run.py --mode smoke
.\scripts\audit_all_lean.ps1
python -B scripts/lean4_v240_corpus.py
```

### Offline WebAssembly Demo

A static, zero-server browser demo built from `crates/blind-wasm` (`wasm32-unknown-unknown`, `[profile.wasm-release]`) lives in [`web/blind-wasm-demo/`](web/blind-wasm-demo/). From a clean checkout, build the `.wasm` module first (`cargo build --profile wasm-release -p blind-wasm --target wasm32-unknown-unknown` and copy `target/wasm32-unknown-unknown/wasm-release/blind_wasm.wasm` into `web/blind-wasm-demo/`), then serve the folder locally (e.g., `python -m http.server -d web/blind-wasm-demo 8000`) or open `index.html` and select `blind_wasm.wasm`.

## For AI Agents

- **Engineering rules & invariants:** read [`AGENTS.md`](AGENTS.md) before modifying any file.
- **MCP & JSON wire contract:** [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) documents `blind mcp` (`38` stdio JSON-RPC 2.0 tools + `5` resources), CLI JSON schemas, and `blind-wasm` dispatch.
- **Documented dead ends:** [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) records approaches already falsified so they are not repeated.
- **Full verification script:** `powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1 -Mode Full`.

## Documentation

| Document | Scope |
| :--- | :--- |
| [`docs/FORMAT.md`](docs/FORMAT.md) | Immutable `pid-tree-v1` bijection (`N+ <-> AST`) and golden vectors |
| [`docs/SEMANTICS.md`](docs/SEMANTICS.md) | Exact operational semantics over $\mathbb{N}^W$ and `StopResult` |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | 13-crate acyclic workspace, `lean/BlindTheory/`, `wasm32` matrix, and ADRs `0001`–`0021` |
| [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) | `blind mcp`, CLI JSON, `blind-wasm`, and PyO3/`ctypes` boundary contract |
| [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) | Locally measured performance and memory baselines |
| [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) | Falsified research paths and exact reopening conditions |

## License

Dual-licensed under [`LICENSE-MIT`](LICENSE-MIT) or [`LICENSE-APACHE`](LICENSE-APACHE) (Apache 2.0), Copyright (c) 2026 David Beteta.
