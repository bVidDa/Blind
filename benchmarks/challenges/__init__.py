"""Twenty-challenge benchmark suite for Blind (`blind_tipl`) v1.8.0+.

Wave 1 Challenges (1–5):
 1. ``slp_chains``                 — Shortest Addition Chains & Linear SLP Matrix Synthesis over N.
 2. ``tpdb_loops``                 — Termination & Non-Termination of Integer Counter Loops (TPDB / LoAT-style).
 3. ``skolem_lrs``                 — Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering.
 4. ``oeis_synthesis``             — OEIS Inverse Problem, Program-from-Sequence, Chemistry & Solomonoff Induction.
 5. ``cryptid_beaver``             — Busy Beaver Ladder BB_TIPL(b) & Collatz/FRACTRAN Counter Cryptids.

Wave 2 Challenges (6–12):
 6. ``petri_pop_protocols``        — Petri Nets (MCC), Population Protocols & Chemical Reaction Networks (CRNs).
 7. ``matrix_mortality_jsr``       — Matrix Mortality, Orbit Problem, JSR & EdgeDd Switched Systems.
 8. ``sandpile_chipfiring``        — Abelian Sandpile Model, Dhar/Kirchhoff Groups & Non-Eulerian Chip-Firing.
 9. ``ehrhart_polytopes``          — Ehrhart Polynomials (LattE/Normaliz), Exact Cone Densities & Frobenius.
10. ``quantized_relu_vnn``         — Quantized Integer ReLU Verification (VNN-COMP) & Box-Ball Solitons (BBS).
11. ``chc_svcomp_invariants``      — SV-COMP (ReachSafety-Loops / nla-digbench) & CHC-COMP vs Z3 Spacer.
12. ``antihydra_tag_cryptids``     — Antihydra (BB(6)), Conway FRACTRAN/Minsky, Post Tag & 24-27b Cryptids.

Wave 3 External-Database Challenges (13–20):
13. ``termcomp_ari_real``          — TermCOMP 2025 (TPDB-ARI) Real .ari Integer Transition Systems.
14. ``chccomp_lia_lin``            — CHC-COMP 2024/2025 (LIA-Lin A-D) + SyGuS INV + SV-COMP loop-invgen (.smt2).
15. ``spiral_mcm_mds_slp``         — SPIRAL MCM/CMM + Cryptographic MDS Matrices + OEIS A003313 Chains.
16. ``mcc_pnml_biomodels_sbml``    — Model Checking Contest (.pnml) + BioModels (.sbml) Petri/CRN Suite.
17. ``normaliz_latte_ehrhart``     — Normaliz & LattE Official Ehrhart Polytope Benchmark Suite.
18. ``skolem_positivity_purser``   — Skolem & Positivity LRS Suite (Ouaknine-Worrell-Purser Corpus).
19. ``vnncomp_onnx_int8_relu``     — VNN-COMP 2024/2025 (.vnnlib / ONNX) & Exact INT8 ReLU Verification.
20. ``bb6_cryptids_lean4_kernel``  — bbchallenge BB(6) Holdouts + google-deepmind/cryptids + Lean 4 Kernel Audit.
"""

from __future__ import annotations

from .common import (
    CHALLENGE_ORDER,
    WAVE1_CHALLENGES,
    WAVE2_CHALLENGES,
    WAVE3_CHALLENGES,
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    json_safe,
    limits_for_mode,
    make_arg_parser,
    render_markdown_summary,
    resolve_blind_exe,
    time_us,
    write_json_report,
)

__all__ = [
    "CHALLENGE_ORDER",
    "WAVE1_CHALLENGES",
    "WAVE2_CHALLENGES",
    "WAVE3_CHALLENGES",
    "CaseResult",
    "ChallengeReport",
    "InterestingPid",
    "backend_name",
    "finalize_cli",
    "format_tipl_tree",
    "json_safe",
    "limits_for_mode",
    "make_arg_parser",
    "render_markdown_summary",
    "resolve_blind_exe",
    "time_us",
    "write_json_report",
]
