# AGENTS.md — Operational Constitution for `Blind-TIPL`

`Blind-TIPL` (`github.com/bVidDa/Blind`) is the pure-leaf TIPL counter-machine engine in the `Blind-TIPL` / `Limb-TILC` / `Pimp-PLIM` ecosystem. **Read this file before changing code.**

---

## 1. Sacred Invariants (Never Violate)

1. **`pid-tree-v1` is immutable.** `blind-codec` (`decode`, `encode`, `translate`) must remain bit-for-bit compatible with `docs/FORMAT.md` and `python/blind_tipl/oracle.py`.
2. **Exact, zero-float core arithmetic over $\mathbb{N}^W$.** Core mathematical crates (`blind-bigint`, `blind-codec`, `blind-cone`, `blind-ir`, `blind-its`, `blind-core`, `blind-table`, `blind-dispatch`, `blind-wasm`) must use zero `f32`/`f64` for states, bounds, cones, densities, or proofs. Every accelerator must match the literal step-by-step evaluator bit-for-bit on states and `StopResult`.
3. **Certificate-backed soundness only.** Never promote a heuristic or bounded check to `StopResult::Never`, `safe`, or `non_halting`. Every proof certificate must pass independent micro-verification and export valid **Lean 4.37.0** (`lean-toolchain`) with `0` `sorry`, `0` custom axioms, and zero Mathlib.
4. **Pure leaf autonomy & downstream API stability.** `Blind-TIPL` must never depend on `Limb-TILC` or `Pimp-PLIM`. Preserve public symbols consumed downstream in `blind-bigint`, `blind-codec`, `blind-ir`, and `blind-core` (`Nat`, `decode`, `encode`, `Limits`, `Node`, `Row`, `lower_tree`, `RegionIr`, `Pool`, `PoolConfig`, `StopResult`, `proof_cert::*`).
5. **Strict domain ownership.** Do not reintroduce `.xd` script compilers/examples (owned by `Pimp-PLIM`) or embedded HTTP/Python web UIs (the only UI surface is the static offline `web/blind-wasm-demo/`).
6. **Single native engine & dual Python parity.** All production solvers live in Rust (`crates/`). `python/blind_tipl/` is a thin wrapper + minimal reference oracle (`oracle.py`). PyO3 (`_core`) and `BLIND_FORCE_CTYPES=1` (`blind_ffi`) must remain 100% behaviorally identical.

---

## 2. Complexity, Portability & Anti-Loop Governance

- **Hard physical LOC cap:** Every `.rs`, `.py`, `.ps1`, and `.lean` source file must remain strictly **`< 1,000` physical lines**. Split cleanly before crossing it.
- **`wasm32-unknown-unknown` clean:** All 9 pure/dual core and satellite crates (plus `blind-dispatch --features extended` and `blind-store --no-default-features`) must compile cleanly for `wasm32-unknown-unknown`.
- **Zero warnings, zero clutter & real release versioning:** `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `ruff check python tests scripts benchmarks`, and `scripts/audit_all_lean.ps1` must pass with zero warnings. Never commit ad-hoc build scripts, SQLite caches (`*.sqlite*`), or benchmark dumps. Never document unreleased local `-rcN` suffixes in `README.md`, `CHANGELOG.md`, `docs/`, `lean/`, or source headers — always reference the real upcoming release version.
- **Anti-feedback-loop rule:** Never start unapproved micro-optimization loops on random PID censuses. Target reproducible workloads in `benchmarks/suites.py` (`d0_core`, `l0_deltas`, `hierarchy_tipl`, `mnemotechnics`, `throughput_corpus`) or external verifiable theorems/circuits, and respect [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md).
- **Disk schema rule:** `blind-store` (`SCHEMA_VERSION = 5`) persists only canonical mathematical facts; never persist transient heuristic internals.

---

## 3. Workspace Map (13 Crates + `lean/BlindTheory/`)

- **Foundations:** `blind-bigint` → `blind-codec` → `blind-ir` (+ `blind-cone`) → `blind-core` (incl. `fractran.rs`)
- **Atlas, Table & Storage:** `blind-table`, `blind-store` (SQLite WAL v5 + `--no-default-features` `wasm32` `PrimeAtlas`/`SequenceAtlas`)
- **Formal ITS Satellite (`wasm32`-clean):** `blind-its` (`NondetIts` + `MultiLocIts` with lex `PerLocRanking`, coupled polyhedron × modular, `ItsDivWitness`, SCC acceleration)
- **Dispatch & Entrypoints:** `blind-dispatch` → `blind-wasm` (`web/blind-wasm-demo/`), `blind-ffi`, `blind-py` (`blind_tipl._core`), `blind-cli` (`13` subcommands + `blind mcp` `38` tools / `5` resources)
- **Precompiled Lean 4.37.0 Library:** `lean/BlindTheory/` (`10` `.lean` modules) + `lean/Audit.lean` (`11` total modules audited by `scripts/audit_all_lean.ps1`)

---

## 4. Mandatory Verification Gate Before Commit

```powershell
$env:RUSTC_WRAPPER = ''
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1 -Mode Full
```

Minimum manual checks if running targeted commands:
1. `cargo fmt --all -- --check` and `cargo clippy --workspace --all-targets -- -D warnings`
2. `wasm32-unknown-unknown` checks (pure crates, `blind-dispatch --features extended`, `blind-store --no-default-features`)
3. `cargo test --profile release-fast --workspace` (`0` failures)
4. `ruff check python tests scripts benchmarks` and `python -B scripts/run_py_tests.py --backend both`
5. `python -B benchmarks/run.py --mode smoke`
6. `.\scripts\audit_all_lean.ps1` and `python -B scripts/lean4_v240_corpus.py` (Lean `4.37.0` from `lean-toolchain`)
