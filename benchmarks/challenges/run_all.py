"""Unified CLI runner for the 20-challenge Blind (`blind_tipl`) benchmark suite."""

from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
PYTHON_SRC = REPO_ROOT / "python"
for _p in (str(REPO_ROOT), str(PYTHON_SRC)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_tipl as ba  # noqa: E402
from benchmarks.challenges.common import (  # noqa: E402
    CHALLENGE_ORDER,
    WAVE1_CHALLENGES,
    WAVE2_CHALLENGES,
    WAVE3_CHALLENGES,
    ChallengeReport,
    InterestingPid,
    backend_name,
    json_safe,
    write_json_report,
)


def _fmt_pid_short(pid: int | str | None) -> str:
    if pid is None:
        return "-"
    s = str(pid)
    return s if len(s) <= 22 else f"{s[:10]}...{s[-8:]} ({len(s)}d)"


def _parse_only(raw: str | None, wave: str = "all") -> list[str]:
    if not raw:
        if wave == "1":
            return list(WAVE1_CHALLENGES)
        if wave == "2":
            return list(WAVE2_CHALLENGES)
        if wave == "3":
            return list(WAVE3_CHALLENGES)
        return list(CHALLENGE_ORDER)
    selected: list[str] = []
    valid = set(CHALLENGE_ORDER)
    for token in raw.split(","):
        name = token.strip()
        if not name:
            continue
        if name not in valid:
            raise ValueError(f"unknown challenge {name!r}; expected subset of {', '.join(CHALLENGE_ORDER)}")
        if name not in selected:
            selected.append(name)
    if not selected:
        raise ValueError("--only must specify at least one challenge name")
    return selected


def _report_stats(report: ChallengeReport) -> dict[str, Any]:
    total = len(report.cases)
    verified = sum(1 for c in report.cases if c.verified)
    solved = sum(1 for c in report.cases if c.status == "ok")
    errors = sum(1 for c in report.cases if c.status == "error" or not c.verified)
    return {
        "title": report.title,
        "cases": total,
        "verified": verified,
        "solved": solved,
        "errors": errors,
        "passed": errors == 0 and total > 0,
        "elapsed_s": round(report.elapsed_s, 4),
        "interesting_pids": len(report.interesting_pids),
        "optimization_targets": len(report.optimization_targets),
        "summary": report.summary,
    }


def _round_robin_pick(groups: list[list[Any]], limit: int) -> list[Any]:
    picked: list[Any] = []
    idx = 0
    while len(picked) < limit:
        progressed = False
        for group in groups:
            if idx < len(group):
                picked.append(group[idx])
                progressed = True
                if len(picked) >= limit:
                    break
        if not progressed:
            break
        idx += 1
    return picked


def run_challenges(
    challenges: list[str], *, mode: str = "smoke", use_external: bool = True
) -> tuple[list[ChallengeReport], float]:
    """Lazily import and execute each selected challenge in order."""
    t0 = time.perf_counter()
    reports = [
        importlib.import_module(f"benchmarks.challenges.{name}").run_challenge(
            mode=mode, use_external=use_external
        )
        for name in challenges
    ]
    return reports, round(time.perf_counter() - t0, 4)


def build_consolidated_payload(
    reports: list[ChallengeReport], *, mode: str, use_external: bool, elapsed_s: float
) -> dict[str, Any]:
    """Assemble the consolidated cross-challenge JSON payload."""
    per_challenge: dict[str, dict[str, Any]] = {}
    all_pids: list[dict[str, Any]] = []
    all_targets: list[dict[str, Any]] = []
    report_dicts: dict[str, dict[str, Any]] = {}
    tot_cases = tot_ver = tot_solved = tot_err = 0

    for rep in reports:
        stats = _report_stats(rep)
        per_challenge[rep.challenge] = stats
        tot_cases += stats["cases"]
        tot_ver += stats["verified"]
        tot_solved += stats["solved"]
        tot_err += stats["errors"]

        rep_dict = rep.to_dict()
        report_dicts[rep.challenge] = rep_dict
        all_pids.extend(rep_dict.get("interesting_pids", []))
        for tgt in rep_dict.get("optimization_targets", []):
            entry = dict(tgt) if isinstance(tgt, dict) else {"target": str(tgt)}
            entry.setdefault("challenge", rep.challenge)
            all_targets.append(entry)

    return json_safe(
        {
            "suite": "blind_challenges",
            "mode": mode,
            "blind_version": getattr(ba, "__version__", "unknown"),
            "backend": backend_name(),
            "use_external": use_external,
            "elapsed_s": elapsed_s,
            "challenges_run": [r.challenge for r in reports],
            "overall": {
                "challenges": len(reports),
                "total_cases": tot_cases,
                "verified_cases": tot_ver,
                "solved_cases": tot_solved,
                "error_cases": tot_err,
                "all_passed": bool(reports) and all(s["passed"] for s in per_challenge.values()),
                "interesting_pid_count": len(all_pids),
                "optimization_target_count": len(all_targets),
            },
            "per_challenge_summary": per_challenge,
            "interesting_pids": all_pids,
            "optimization_targets": all_targets,
            "reports": report_dicts,
        }
    )


def render_executive_markdown(reports: list[ChallengeReport], *, mode: str, elapsed_s: float) -> str:
    """Render the cross-challenge executive Markdown summary tables."""
    ver = getattr(ba, "__version__", "unknown")
    lines: list[str] = [
        f"# Blind Challenge Benchmark Suite (`mode={mode}`)",
        f"- **Version:** `Blind v{ver}` (`{backend_name()}`) | **Challenges:** `{len(reports)}` | **Total Elapsed:** `{elapsed_s:.2f}s`",
        "",
        "| Challenge | Cases | Verified | Solved/Total | Elapsed (s) | Interesting PIDs | Targets |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    tot_cases = tot_ver = tot_solved = tot_pids = tot_tgts = 0
    for rep in reports:
        st = _report_stats(rep)
        tot_cases += st["cases"]
        tot_ver += st["verified"]
        tot_solved += st["solved"]
        tot_pids += st["interesting_pids"]
        tot_tgts += st["optimization_targets"]
        lines.append(
            f"| `{rep.challenge}` | {st['cases']} | {st['verified']}/{st['cases']} "
            f"| {st['solved']}/{st['cases']} | {rep.elapsed_s:.2f} "
            f"| {st['interesting_pids']} | {st['optimization_targets']} |"
        )
    lines.append(
        f"| **TOTAL** | **{tot_cases}** | **{tot_ver}/{tot_cases}** "
        f"| **{tot_solved}/{tot_cases}** | **{elapsed_s:.2f}** "
        f"| **{tot_pids}** | **{tot_tgts}** |"
    )

    pid_groups: list[list[InterestingPid]] = [rep.interesting_pids for rep in reports]
    top_pids = _round_robin_pick(pid_groups, limit=20)
    if top_pids:
        lines.extend(
            [
                "",
                "### Top Cross-Challenge Interesting PIDs",
                "| Challenge | PID | Mode | Category | Title | Why Interesting |",
                "|---|---|---|---|---|---|",
            ]
        )
        for item in top_pids:
            why = item.why_interesting.replace("|", "\\|")
            title = item.title.replace("|", "\\|")
            lines.append(
                f"| `{item.challenge}` | `{_fmt_pid_short(item.pid)}` | `{item.mode}` "
                f"| `{item.category}` | {title} | {why} |"
            )

    tgt_groups: list[list[tuple[str, dict[str, Any]]]] = [
        [(rep.challenge, tgt) for tgt in rep.optimization_targets] for rep in reports
    ]
    top_tgts = _round_robin_pick(tgt_groups, limit=15)
    if top_tgts:
        lines.extend(["", "### Top Optimization Targets for Future Agents"])
        for ch_name, tgt in top_tgts:
            label = tgt.get("target", "target") if isinstance(tgt, dict) else str(tgt)
            reason = tgt.get("reason", "") if isinstance(tgt, dict) else ""
            lines.append(f"- **`[{ch_name}]` {label}**: {reason}")

    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="benchmarks/challenges/run_all.py",
        description="Run the 20-challenge Blind benchmark suite and emit consolidated reports.",
    )
    parser.add_argument("--mode", choices=("smoke", "quick", "full"), default="smoke")
    parser.add_argument("--wave", choices=("1", "2", "3", "all"), default="all", help="Select Wave 1 (1-5), 2 (6-12), 3 (13-20), or all.")
    parser.add_argument("--only", type=str, default=None, help=f"Subset of {','.join(CHALLENGE_ORDER)}.")
    parser.add_argument("--json", type=Path, default=None, help="Consolidated JSON output path.")
    parser.add_argument("--save-dir", type=Path, default=None, help="Directory for per-challenge + summary JSON.")
    parser.add_argument("--no-external", action="store_true", help="Skip optional external baselines (z3/sympy).")
    parser.add_argument("--quiet", action="store_true", help="Suppress Markdown stdout output.")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    try:
        selected = _parse_only(args.only, wave=args.wave)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    use_external = not args.no_external
    reports, elapsed_s = run_challenges(selected, mode=args.mode, use_external=use_external)
    payload = build_consolidated_payload(reports, mode=args.mode, use_external=use_external, elapsed_s=elapsed_s)

    if not args.quiet:
        print(render_executive_markdown(reports, mode=args.mode, elapsed_s=elapsed_s))

    text = json.dumps(payload, indent=2, sort_keys=False) + "\n"
    if args.json is not None:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(text, encoding="utf-8")

    if args.save_dir is not None:
        args.save_dir.mkdir(parents=True, exist_ok=True)
        for rep in reports:
            write_json_report(rep, args.save_dir / f"{rep.challenge}.json")
        (args.save_dir / "summary.json").write_text(text, encoding="utf-8")

    return 0 if payload["overall"]["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
