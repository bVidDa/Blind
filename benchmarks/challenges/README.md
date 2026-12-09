# Blind-A4 Challenge Benchmark Suite

A 12-challenge mathematical and systems benchmark suite complementing the core North Star suites (`benchmarks/run.py`). Each challenge maps a classic computer-science, verification, or number-theory problem directly onto canonical TIPL PIDs, verifies exactness over $\mathbb{N}^W$, and emits structured `interesting_pids` and `optimization_targets` for researchers and future optimization agents.

---

## The 12 Challenges

| # | Challenge | Classic CS / Math Problem | Blind-A4 Engines Exercised |
|---|---|---|---|
| 1 | `slp_chains` | Shortest Addition Chains (OEIS `A003313` / Scholz-Brauer), Nonnegative & Signed Linear SLP Matrix Synthesis, and Guarded ROBDD `LeafMatrix` Synthesis | `synthesize_matrix`, `synthesize_signed_matrix`, `synthesize_leaf_matrix`, `blind synth-matrix --canonical`, `Pool.analyze` (`d0/synthesis.rs`, `d0/synth_dag.rs`, `d0/leaf_synth_opt.rs`) |
| 2 | `tpdb_loops` | Termination & Non-Termination of Integer Counter Loops (`termCOMP` / `TPDB` / `LoAT`-style), Lean 4 zero-`axiom` Audit, live `z3` SMT-LIB2 cross-verification, and Axioms 13–15 frontier | `first_zero_until`, `prove_never` across all flat & hierarchical axioms (Axioms 1–12 + `depth >= 1`), Lean 4 & pure-LIA SMT-LIB2 emitters |
| 3 | `skolem_lrs` | The Skolem Problem, Order `d <= 5` C-Finite LRS Positivity, Huge-Horizon Exact Powering (`T = 2^96..2^512`), Jordan / Cyclotomic Lifts, and optional `sympy` baseline | `synthesize_sequence`, `Pool.analyze`, `Pool.inspect` (`GrowthLaw`), `first_zero_until`, `prove_never`, unipotent & cyclotomic spectrum engines (`l0/rational_spectrum.rs`) |
| 4 | `oeis_synthesis` | OEIS Inverse Problem (with blind unseen-term generalization incl. P-recursive `CALL`), 2-Arg Nonlinear Molecular Chemistry, 128-bit Hash Parity, `BLNDSUCC` $O(1)$ Lookup, Solomonoff Induction, and Active Experimental Design | `synthesize_sequence` (`seq_synth` v2), `blind_a4.chemistry`, `behavioral_hash`, `build_succinct_store` / `SuccinctStore`, `SequenceAtlas`, `blind_a4.active_lab.ActiveScientist` |
| 5 | `cryptid_beaver` | Busy Beaver Ladder `BB_TIPL(b)`, Landmark Frontier Cryptids, Encoded Collatz/Syracuse & FRACTRAN Counter Machines, and AVX2 Rust Batch Frontier Hunting (`24–27b`) | `hunt_frontier_batch`, `encode` / `decode`, `Pool.inspect`, `first_zero_until`, flat & hierarchical `prove_never` |
| 6 | `petri_pop_protocols` | Petri Nets (`MCC`), Angluin Population Protocols (Majority, Leader Election, Threshold, Cyclic RPS), and Deterministic Chemical Reaction Networks (CRNs) | `encode` / `decode`, `first_zero_until`, `prove_never` (Lean 4 + SMT-LIB2 `z3`), conservation invariants, live `z3` BMC/Farkas |
| 7 | `matrix_mortality_jsr` | Matrix Mortality ($2\times 2$ / $3\times 3$), Kannan-Lipton Orbit Problem, Joint Spectral Radius (JSR) word growth, and `EdgeDd` v2 Switched Systems (`k = 4..32`) | `d0/semigroup_growth.rs`, `d0/mortality.rs`, `d0/edge_dd.rs`, `leaf_matrix_info`, `Pool.inspect`, `synthesize_matrix`, `synthesize_signed_matrix` |
| 8 | `sandpile_chipfiring` | Abelian Sandpile Stabilization ($10^{12}$ chip avalanches), Dhar Burning + Kirchhoff Matrix-Tree Sandpile Groups, and Non-Eulerian Digraph Infinite Avalanches | `ConeClosedL0`, `GeneralL0`, `GeneralHierarchical` bulk `CALL`, `first_zero_until`, `prove_never` (Lean 4 + SMT-LIB2 `z3`) |
| 9 | `ehrhart_polytopes` | Ehrhart Lattice-Point Polynomials (`LattE` / `Normaliz`: $B_3$, $H_3$, simplices, hypercubes), Exact Cone Densities (`Fraction`), and Frobenius Coin / Numerical Semigroups | `cone_densities` (`l0/ehrhart.rs`), `synthesize_sequence`, `synthesize_matrix`, unipotent/cyclotomic powering, optional `sympy` baseline |
| 10 | `quantized_relu_vnn` | Exact Quantized Integer ReLU Neural Network Verification (`VNN-COMP`) vs `z3` SMT/MILP, Tropical Takahashi-Satsuma Box-Ball Solitons (BBS), and Max-Plus Scheduling | Flat L0 delta-ReLU & BBS encodings, `prove_never` (Lean 4 + SMT-LIB2 `z3`), `PeriodicBlockPhase`, `LeafMatrix` v1 & `EdgeDd` v2 |
| 11 | `chc_svcomp_invariants` | `SV-COMP` (`ReachSafety-Loops`, `nla-digbench`: `$isqrt`, `$cohencu`, `$divmod`, `$gcd`) & `CHC-COMP` (`LIA-Lin`) head-to-head vs live `z3` Spacer (PDR/IC3) | `blind_a4.compiler` (`.xd`), `blind_a4.chemistry`, `prove_never` (Lean 4 + SMT-LIB2 `z3`), live `z3.Fixedpoint(engine="spacer")` |
| 12 | `antihydra_tag_cryptids` | `bbchallenge` Antihydra (`BB(6)` open cryptid), $5n+1$ Hydra, Conway Priority FRACTRAN / Minsky 2-Counter Machines, Post 2-Tag & 1921 Open 3-Tag `0100`, and 24–27b `v1.5.0` Cryptids | Canonical `depth=1` `CALL` & `L0` encodings, hierarchical `prove_never` + Lean 4 (`PeriodicOrbit`), `first_zero_until`, exact trajectory oracles |

---

## Running the Suite

Always invoke with `-B` (no `__pycache__`) and `PYTHONPATH=python`. All temporary stores and snapshots live in `tempfile.TemporaryDirectory()` and leave zero clutter in the repository.

### PowerShell (Windows)

```powershell
# Fast smoke check across all 5 challenges (< 15s total, optional z3/sympy enabled)
$env:PYTHONPATH = "python"
python -B benchmarks/challenges/run_all.py --mode smoke

# Medium / deep research runs
python -B benchmarks/challenges/run_all.py --mode quick
python -B benchmarks/challenges/run_all.py --mode full

# Run a subset of challenges and write consolidated + per-challenge JSON outside the repo
python -B benchmarks/challenges/run_all.py --mode quick --only slp_chains,tpdb_loops --json $env:TEMP\blind_challenges.json
python -B benchmarks/challenges/run_all.py --mode smoke --save-dir $env:TEMP\blind_challenge_dir --no-external

# Run a single challenge module directly
python -B benchmarks/challenges/tpdb_loops.py --mode smoke --json $env:TEMP\tpdb.json

# Force the ctypes fallback backend (verifies 100% parity with PyO3 _core)
$env:BLIND_A4_FORCE_CTYPES = "1"
python -B benchmarks/challenges/run_all.py --mode smoke --no-external
Remove-Item Env:BLIND_A4_FORCE_CTYPES

# Run the challenge unit test gate
python -B -m unittest tests.test_challenge_benchmarks -v
```

### Bash (Linux / macOS)

```bash
# Smoke / quick / full suite runs
PYTHONPATH=python python -B benchmarks/challenges/run_all.py --mode smoke
PYTHONPATH=python python -B benchmarks/challenges/run_all.py --mode quick
PYTHONPATH=python python -B benchmarks/challenges/run_all.py --mode full

# Subset + JSON output outside the repo + disabling optional z3/sympy baselines
PYTHONPATH=python python -B benchmarks/challenges/run_all.py --mode quick --only skolem_lrs,oeis_synthesis --no-external --json /tmp/blind_challenges.json

# Single challenge with ctypes backend
PYTHONPATH=python BLIND_A4_FORCE_CTYPES=1 python -B benchmarks/challenges/cryptid_beaver.py --mode smoke

# Unit test gate
PYTHONPATH=python python -B -m unittest tests.test_challenge_benchmarks -v
```

### CLI Flags (`run_all.py`)

| Flag | Default | Description |
|---|---|---|
| `--mode {smoke,quick,full}` | `smoke` | Scales case counts, matrix sizes, horizons, and SIMD census windows. |
| `--only <c1,c2,...>` | all 12 | Comma-separated subset of `CHALLENGE_ORDER` (any of the 12 challenge names above). |
| `--json <path>` | none | Writes one consolidated JSON report (`overall`, `per_challenge_summary`, `interesting_pids`, `optimization_targets`, `reports`). |
| `--save-dir <dir>` | none | Writes `<challenge>.json` for each executed challenge plus consolidated `summary.json`. |
| `--no-external` | false | Skips optional external baselines (`z3`, `sympy`) even when installed. |
| `--quiet` | false | Suppresses stdout Markdown tables (useful with `--json` / `--save-dir`). |

---

## Structured JSON Schema for AI Optimization Agents

All integers above 53 bits are serialized as exact decimal strings, and `fractions.Fraction` values serialize as `{"num": "...", "den": "...", "decimal": "..."}`.

### `interesting_pids` Entry

```json
{
  "pid": 7354741,
  "mode": "l0",
  "challenge": "cryptid_beaver",
  "category": "frontier_cryptid",
  "title": "Pisano modular epoch-doubler",
  "why_interesting": "Halts at t=17,187 on [18,2,2,2] and stays unproven Never on Lucas-mod-5 [1,6,4,1].",
  "metrics": { "bit_len": 23, "engine_class": "GeneralL0" },
  "decoded_tree": "..."
}
```

### `optimization_targets` Entry

```json
{
  "challenge": "slp_chains",
  "target": "addition_chain_12509",
  "reason": "Synthesized ops exceed A003313 optimal length 17; optimize d0/synth_dag.rs DAG sharing.",
  "metrics": { "ops": 21, "optimal": 17, "gap": 4 }
}
```

### Recommended Before/After Workflow for Optimization Agents

1. **Baseline measurement** (write JSON to a temporary folder outside Git):
   ```powershell
   $env:PYTHONPATH = "python"
   python -B benchmarks/challenges/run_all.py --mode quick --no-external --json $env:TEMP\before.json --quiet
   ```
2. **Pick a high-leverage target** from `optimization_targets` (e.g., synthesis op-count gaps, unproven `Never` frontier specimens, or huge-horizon latency bottlenecks).
3. **Implement in Rust** (`crates/`), respecting every invariant in `AGENTS.md` (exactness over $\mathbb{N}^W$, never promote heuristics to `Never`, max `1,000` LOC per file, zero `clippy` warnings).
4. **Verify parity & measure impact**:
   - Run `tests.test_challenge_benchmarks` under both PyO3 and `BLIND_A4_FORCE_CTYPES=1`.
   - Re-run `run_all.py --mode quick --no-external --json $env:TEMP\after.json` and diff case latencies, solved counts, and target metrics against `before.json`.
   - Confirm the `AGENTS.md` North Star ROI gate via `benchmarks/run.py --mode quick`.
5. **Repo hygiene (`AGENTS.md` Section 2)**: **NEVER commit benchmark JSON dumps (`*.json` outputs) or SQLite disk caches (`*.sqlite*`) to Git.** Always check `git status` before committing.
