"""Twelve-challenge benchmark suite for Blind-A4 v1.5.0+.

Wave 1 Challenges (1–5):
 1. ``slp_chains``            — Shortest Addition Chains & Linear SLP Matrix Synthesis over N.
 2. ``tpdb_loops``            — Termination & Non-Termination of Integer Counter Loops (TPDB / LoAT-style).
 3. ``skolem_lrs``            — Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering.
 4. ``oeis_synthesis``        — OEIS Inverse Problem, Program-from-Sequence, Chemistry & Solomonoff Induction.
 5. ``cryptid_beaver``        — Busy Beaver Ladder BB_TIPL(b) & Collatz/FRACTRAN Counter Cryptids.

Wave 2 Challenges (6–12):
 6. ``petri_pop_protocols``   — Petri Nets (MCC), Population Protocols & Chemical Reaction Networks (CRNs).
 7. ``matrix_mortality_jsr``  — Matrix Mortality, Orbit Problem, JSR & EdgeDd Switched Systems.
 8. ``sandpile_chipfiring``   — Abelian Sandpile Model, Dhar/Kirchhoff Groups & Non-Eulerian Chip-Firing.
 9. ``ehrhart_polytopes``     — Ehrhart Polynomials (LattE/Normaliz), Exact Cone Densities & Frobenius.
10. ``quantized_relu_vnn``    — Quantized Integer ReLU Verification (VNN-COMP) & Box-Ball Solitons (BBS).
11. ``chc_svcomp_invariants`` — SV-COMP (ReachSafety-Loops / nla-digbench) & CHC-COMP vs Z3 Spacer.
12. ``antihydra_tag_cryptids``— Antihydra (BB(6)), Conway FRACTRAN/Minsky, Post Tag & 24-27b Cryptids.
"""

from __future__ import annotations

from .common import (
    CHALLENGE_ORDER,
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
