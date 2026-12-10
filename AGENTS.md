# AGENTS.md — Constitution & Anti-Loop Governance

This repository is engineered to stay clean, mathematically exact, and auditable across human authors and multiple AI collaborators. **Read this document completely before proposing or implementing any change.**

---

## 1. Sacred Invariants (Never Break)

1. **`pid-tree-v1` is immutable.** The bijection between $\mathbb{N}^+$ and ASTs in `docs/FORMAT.md` must never be altered. Any codec optimization must preserve bit-for-bit parity with `python/blind_tipl/oracle.py` and every vector in `docs/FORMAT.md`.
2. **`.xd` language compatibility is preserved.** Textual trees, `program $f(...)`, expressions, scripts, and sandboxed `import` semantics in `docs/XD_LANGUAGE.md` must remain compatible.
3. **Exactness over $\mathbb{N}^W$ is non-negotiable.** Never use floats for state arithmetic or root-finding. Every fast path must produce bit-identical states and `StopResult` (`Found(t)` / `UpTo(t)` / `Never`) to the literal step-by-step interpreter.
4. **Never promote a heuristic to `Never`.** `StopResult::Never` may only be returned with a sound mathematical proof (e.g., closed D0 support orbit without zeros, write-only / unconsumed variable starting $> 0$, proven invariant lower bound). When unsure, return `UpTo(horizon)`.
5. **Single native engine.** All production execution, analysis, and caching live in Rust (`crates/`). Python (`python/blind_tipl/`) is **only** a thin FFI wrapper, the `.xd` compiler frontend, the benchmark harness, and a minimal (<300 LOC) literal reference oracle. Never build a second production solver in Python.

---

## 2. Hard Complexity & Hygiene Rules

- **Max file size:** No source file may exceed **1,000 lines of code** (`LOC`). Split cleanly by orthogonal responsibility before crossing this ceiling.
- **Zero compiler/linter warnings:** `cargo clippy --workspace --all-targets -- -D warnings` and `cargo fmt --check` must pass before commit.
- **No repo clutter:**
  - Never commit build scripts (`build_*.ps1`), one-off root scripts (`benchmark_*.py`, `audit_*.py`), vendored C tarballs, or benchmark JSON dumps to Git.
  - Keep disk caches (`*.sqlite*`) out of Git.
- **Deletion rule:** If a new general abstraction supersedes N specialized shortcuts, **delete all N shortcuts in the same PR/commit**. Healthy repositories delete dead complexity; they do not accumulate museums of micro-patches.

---

## 3. Anti-Feedback-Loop Protocol (Mandatory for All AI Agents)

Previous iterations fell into an infinite micro-optimization loop chasing synthetic 64-bit PID censuses. To prevent that permanently:

1. **No self-assigned "Next Candidates" chains.** Finish the requested task cleanly. You may suggest *at most 3* high-leverage architectural proposals at the end of a report, but **never start an unapproved optimization round** on your own.
2. **North Star Workloads over random censuses.** Optimization work must target `benchmarks/suites.py` (`d0_core`, `l0_deltas`, `hierarchy_xd`, `mnemotechnics`, `throughput_corpus`) and real `.xd` workloads — **never** a tiny fraction of random 64-bit undecidable tail PIDs.
3. **Quantitative ROI Gate for any new specialization / solver:**
   - **Correctness:** 100% pass on `cargo test --workspace` and `tests/` (including full differential oracle suite).
   - **Performance or Memory Gain:** Must deliver **at least one** of:
     - `>= 1.20x` geometric mean speedup on a North Star suite, OR
     - `>= 2.00x` speedup on a targeted algorithmic family, OR
     - `>= 20%` reduction in peak/retained RAM or SQLite disk footprint/load latency,
     - **with no regression `> 2%`** on any other North Star suite geomean.
   - **Complexity ROI:** Rejected if a micro-shortcut adds `> 200 LOC` for sub-microsecond gains on toy inputs.
4. **Disk persistence rule:** SQLite (`blind-store`) caches **only expensive canonical mathematical facts** (IR lowering, matrix powers/identities, support orbits, regional child summaries). Never persist transient runtime heuristics or engine-internal descriptor versions; bump `SCHEMA_VERSION` (`PRAGMA user_version`) instead of writing perpetual v1→v2→v3 migrators.

---

## 4. Standard Workflow for Any New Feature or Optimization

1. **Specify / ADR:** Write or update a brief ADR in `docs/adr/` if changing architecture, IR, or disk schema.
2. **Implement in Rust:** Keep functions small, prefer `SmallNat` inline arithmetic, avoid unnecessary heap allocations, and respect `BitBudget` and `max_ram_bytes`.
3. **Differential Check:** Run `python -m unittest discover -s tests -v` to prove 0 discrepancies against `oracle.py`.
4. **Benchmark & Gate:** Run `python benchmarks/run.py --mode quick` (before & after) and verify the ROI gate in Section 3.
5. **Clean & Commit:** Verify `cargo fmt --check`, `cargo clippy`, and file LOC limits before committing.
