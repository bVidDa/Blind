"""Five-challenge benchmark suite for Blind-A4 v1.4.0+.

Challenges:
1. ``slp_chains``     — Shortest Addition Chains & Linear SLP Matrix Synthesis over N.
2. ``tpdb_loops``     — Termination & Non-Termination of Integer Counter Loops (TPDB / LoAT-style).
3. ``skolem_lrs``     — Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering.
4. ``oeis_synthesis`` — OEIS Inverse Problem, Program-from-Sequence, Chemistry & Solomonoff Induction.
5. ``cryptid_beaver`` — Busy Beaver Ladder BB_TIPL(b) & Collatz/FRACTRAN Counter Cryptids.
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
