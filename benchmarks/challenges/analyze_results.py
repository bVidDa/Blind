"""Diagnostic analysis, diffing, gap-ranking, and experiment-design CLI for Blind (`blind_tipl`) benchmarks.

Subcommands:
- `summarize <report.json>`          : Deep cross-challenge summary, latency hotspots, speedups, and failure taxonomy.
- `diff <base.json> <new.json>`      : Version-to-version breakthroughs, regressions, and speedup deltas.
- `gaps <report.json>`               : Rank capability/representation gaps exposed by external databases.
- `propose <report.json>`            : Generate a prioritized follow-up experiment & optimization plan.
- `scaffold --name <id> --format <f>`: Generate a new custom external-format benchmark module template.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import statistics
from typing import Any


def _load_report(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if "reports" in data:
        return data
    # Single-challenge report wrapped into consolidated shape
    ch = data.get("challenge", path.stem)
    return {
        "suite": "blind_challenges",
        "mode": data.get("mode", "unknown"),
        "blind_version": data.get("blind_version", "unknown"),
        "backend": data.get("backend", "unknown"),
        "elapsed_s": data.get("elapsed_s", 0.0),
        "challenges_run": [ch],
        "reports": {ch: data},
    }


def _iter_cases(payload: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    rows: list[tuple[str, dict[str, Any]]] = []
    for ch, rep in payload.get("reports", {}).items():
        for case in rep.get("cases", []):
            rows.append((ch, case))
    return rows


def _percentile(vals: list[float], q: float) -> float | None:
    if not vals:
        return None
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))
    return s[idx]


def analyze_payload(payload: dict[str, Any]) -> dict[str, Any]:
    """Compute structured cross-challenge analytics, gap rankings, and hotspots."""
    all_cases = _iter_cases(payload)
    total = len(all_cases)
    verified = sum(1 for _, c in all_cases if c.get("verified"))
    status_counts = Counter(c.get("status", "unknown") for _, c in all_cases)

    speedups: list[float] = []
    blind_times: list[tuple[float, str, str, str]] = []
    gap_cases: dict[str, list[str]] = defaultdict(list)
    record_candidates: list[dict[str, Any]] = []
    by_source_db: dict[str, dict[str, int]] = defaultdict(lambda: {"total": 0, "ok": 0, "partial": 0, "unsolved": 0})
    cert_stats = {"smt2_verified": 0, "lean4_structural_ok": 0, "lean4_kernel_checked": 0}
    per_ch: list[dict[str, Any]] = []

    for ch, rep in payload.get("reports", {}).items():
        cases = rep.get("cases", [])
        ch_ok = sum(1 for c in cases if c.get("status") == "ok")
        ch_part = sum(1 for c in cases if c.get("status") == "partial")
        ch_uns = sum(1 for c in cases if c.get("status") == "unsolved")
        ch_ver = sum(1 for c in cases if c.get("verified"))
        ch_sp = [float(c["speedup"]) for c in cases if c.get("speedup") is not None]
        per_ch.append(
            {
                "challenge": ch,
                "cases": len(cases),
                "verified": ch_ver,
                "ok": ch_ok,
                "partial": ch_part,
                "unsolved": ch_uns,
                "elapsed_s": rep.get("elapsed_s", 0.0),
                "median_speedup": round(statistics.median(ch_sp), 2) if ch_sp else None,
                "max_speedup": round(max(ch_sp), 2) if ch_sp else None,
            }
        )

    for ch, c in all_cases:
        cid = f"{ch}/{c.get('case_id', '?')}"
        bus = float(c.get("blind_us") or 0.0)
        blind_times.append((bus, ch, str(c.get("case_id")), str(c.get("status"))))
        if c.get("speedup") is not None:
            speedups.append(float(c["speedup"]))
        metrics = c.get("metrics") or {}
        src_db = str(metrics.get("source_db", ch))
        by_source_db[src_db]["total"] += 1
        st = c.get("status", "unknown")
        if st in by_source_db[src_db]:
            by_source_db[src_db][st] += 1

        gap = metrics.get("gap_tag")
        if gap:
            for g in (gap if isinstance(gap, list) else [gap]):
                gap_cases[str(g)].append(cid)
        elif st in ("unsolved", "partial", "budget"):
            gap_cases[f"{ch}:{c.get('family', 'general')}:{st}"].append(cid)

        rec_status = metrics.get("record_status")
        if rec_status in ("external_record_candidate", "matches_best_known", "beats_competitor", "open_frontier"):
            record_candidates.append(
                {
                    "case": cid,
                    "source_db": src_db,
                    "record_status": rec_status,
                    "status": st,
                    "blind_us": bus,
                    "speedup": c.get("speedup"),
                    "note": metrics.get("record_note", ""),
                }
            )

        if metrics.get("smt2_verified") is True:
            cert_stats["smt2_verified"] += 1
        if metrics.get("lean4_structural_ok") is True:
            cert_stats["lean4_structural_ok"] += 1
        if metrics.get("lean4_kernel_checked") is True:
            cert_stats["lean4_kernel_checked"] += 1

    blind_times.sort(reverse=True)
    ranked_gaps = sorted(
        (
            {"gap": g, "blocked_cases": len(lst), "examples": lst[:6]}
            for g, lst in gap_cases.items()
        ),
        key=lambda x: (-x["blocked_cases"], x["gap"]),
    )

    return {
        "blind_version": payload.get("blind_version", "unknown"),
        "mode": payload.get("mode", "unknown"),
        "backend": payload.get("backend", "unknown"),
        "total_cases": total,
        "verified_cases": verified,
        "status_counts": dict(status_counts),
        "speedup_p50": round(statistics.median(speedups), 2) if speedups else None,
        "speedup_p90": round(_percentile(speedups, 0.90) or 0.0, 2) if speedups else None,
        "speedup_max": round(max(speedups), 2) if speedups else None,
        "certificates": cert_stats,
        "per_challenge": per_ch,
        "by_source_db": dict(by_source_db),
        "top_latency_hotspots": [
            {"challenge": ch, "case_id": cid, "status": st, "blind_us": round(bus, 2)}
            for bus, ch, cid, st in blind_times[:10]
        ],
        "ranked_gaps": ranked_gaps,
        "record_candidates": record_candidates,
    }


def render_summary_markdown(analysis: dict[str, Any]) -> str:
    lines: list[str] = [
        f"# Blind Benchmark Diagnostic Report (`v{analysis['blind_version']}`, `mode={analysis['mode']}`)",
        (
            f"- **Cases:** `{analysis['total_cases']}` | **Verified:** `{analysis['verified_cases']}/{analysis['total_cases']}` | "
            f"**Statuses:** `{analysis['status_counts']}`"
        ),
        (
            f"- **Speedup vs Baselines:** `p50={analysis['speedup_p50']}x` | "
            f"`p90={analysis['speedup_p90']}x` | `max={analysis['speedup_max']}x`"
        ),
        (
            f"- **Formal Certificates:** `SMT-LIB2 live-Z3 verified={analysis['certificates']['smt2_verified']}` | "
            f"`Lean 4 structural OK={analysis['certificates']['lean4_structural_ok']}` | "
            f"`Lean 4 kernel checked={analysis['certificates']['lean4_kernel_checked']}`"
        ),
        "",
        "## Per-Challenge Breakdown",
        "| Challenge | Cases | Verified | OK | Partial | Unsolved | Elapsed (s) | p50 Speedup | Max Speedup |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in analysis["per_challenge"]:
        p50 = "-" if row["median_speedup"] is None else f"{row['median_speedup']}x"
        mx = "-" if row["max_speedup"] is None else f"{row['max_speedup']}x"
        lines.append(
            f"| `{row['challenge']}` | {row['cases']} | {row['verified']}/{row['cases']} "
            f"| {row['ok']} | {row['partial']} | {row['unsolved']} | {row['elapsed_s']:.2f} | {p50} | {mx} |"
        )

    if analysis["ranked_gaps"]:
        lines.extend(
            [
                "",
                "## Ranked Capability & Representation Gaps (What Blocks Higher Coverage)",
                "| Gap Tag | Blocked Cases | Sample Cases |",
                "|---|---:|---|",
            ]
        )
        for g in analysis["ranked_gaps"][:15]:
            lines.append(f"| `{g['gap']}` | {g['blocked_cases']} | {', '.join(f'`{x}`' for x in g['examples'][:4])} |")

    if analysis["record_candidates"]:
        lines.extend(
            [
                "",
                "## Notable External Competitiveness & Frontier Signals",
                "| Case | Source DB | Signal | Status | Blind (us) | Speedup | Note |",
                "|---|---|---|---|---:|---:|---|",
            ]
        )
        for rc in analysis["record_candidates"][:20]:
            sp = "-" if rc["speedup"] is None else f"{rc['speedup']}x"
            note = str(rc["note"]).replace("|", "\\|")
            lines.append(
                f"| `{rc['case']}` | `{rc['source_db']}` | `{rc['record_status']}` | `{rc['status']}` "
                f"| {rc['blind_us']:.2f} | {sp} | {note} |"
            )

    if analysis["top_latency_hotspots"]:
        lines.extend(
            [
                "",
                "## Top Latency Hotspots",
                "| Challenge | Case | Status | Blind (us) |",
                "|---|---|---|---:|",
            ]
        )
        for h in analysis["top_latency_hotspots"][:8]:
            lines.append(f"| `{h['challenge']}` | `{h['case_id']}` | `{h['status']}` | {h['blind_us']:.2f} |")

    return "\n".join(lines)


def diff_payloads(base: dict[str, Any], new: dict[str, Any]) -> dict[str, Any]:
    """Compare two benchmark JSON snapshots and surface breakthroughs, regressions, and speedup ratios."""
    base_map = {f"{ch}/{c['case_id']}": c for ch, c in _iter_cases(base)}
    new_map = {f"{ch}/{c['case_id']}": c for ch, c in _iter_cases(new)}
    shared = sorted(set(base_map) & set(new_map))

    newly_solved: list[str] = []
    regressions: list[str] = []
    speedups: list[dict[str, Any]] = []
    slowdowns: list[dict[str, Any]] = []

    for key in shared:
        b, n = base_map[key], new_map[key]
        if b.get("status") != "ok" and n.get("status") == "ok":
            newly_solved.append(key)
        if (b.get("status") == "ok" and n.get("status") != "ok") or (b.get("verified") and not n.get("verified")):
            regressions.append(key)
        bt = float(b.get("blind_us") or 0.0)
        nt = float(n.get("blind_us") or 0.0)
        if bt > 5.0 and nt > 0.0:
            ratio = bt / nt
            if ratio >= 1.5:
                speedups.append({"case": key, "base_us": bt, "new_us": nt, "ratio": round(ratio, 2)})
            elif ratio <= 1.0 / 1.5:
                slowdowns.append({"case": key, "base_us": bt, "new_us": nt, "ratio": round(ratio, 2)})

    speedups.sort(key=lambda x: -x["ratio"])
    slowdowns.sort(key=lambda x: x["ratio"])
    return {
        "base_version": base.get("blind_version"),
        "new_version": new.get("blind_version"),
        "shared_cases": len(shared),
        "added_cases": len(set(new_map) - set(base_map)),
        "newly_solved": newly_solved,
        "regressions": regressions,
        "top_speedups": speedups[:15],
        "top_slowdowns": slowdowns[:15],
    }


def propose_experiments_markdown(analysis: dict[str, Any]) -> str:
    """Turn a benchmark diagnostic analysis into a concrete next-experiment & engine roadmap."""
    lines = [
        f"# Next-Experiment & Engine Upgrade Proposal (from `Blind v{analysis['blind_version']}`)",
        "",
        "## 1. Highest-Leverage Engine Upgrades (Ordered by Unblocked External Cases)",
    ]
    if not analysis["ranked_gaps"]:
        lines.append("- No capability gaps detected in this snapshot; escalate to larger external corpora via `--external-dir`.")
    else:
        for i, g in enumerate(analysis["ranked_gaps"][:10], 1):
            lines.append(
                f"{i}. **`{g['gap']}`** — blocks **{g['blocked_cases']}** case(s) "
                f"(e.g., {', '.join(f'`{x}`' for x in g['examples'][:3])})."
            )

    lines.extend(
        [
            "",
            "## 2. Recommended External Corpus Sweeps (Real Records Hunt)",
            "- **TermCOMP 2025 (`TPDB-ARI`)**: `python benchmarks/challenges/termcomp_ari_real.py --mode full --external-dir <path-to-TPDB-ARI>`",
            "- **CHC-COMP (`LIA-Lin` Rating C/D)**: `python benchmarks/challenges/chccomp_lia_lin.py --mode full --external-dir <path-to-chc-comp24-benchmarks>`",
            "- **MCC (`PNML`) / BioModels (`SBML`)**: `python benchmarks/challenges/mcc_pnml_biomodels_sbml.py --mode full --external-dir <path-to-pnml-or-sbml>`",
            "- **Normaliz / LattE**: `python benchmarks/challenges/normaliz_latte_ehrhart.py --mode full --external-dir <path-to-Normaliz/example>`",
            "- **VNN-COMP (`VNNLIB`)**: `python benchmarks/challenges/vnncomp_onnx_int8_relu.py --mode full --external-dir <path-to-vnncomp2025_benchmarks>`",
            "",
            "## 3. Verification & Certification Hygiene",
            f"- Current snapshot has `{analysis['certificates']['smt2_verified']}` live-Z3 SMT-LIB2 proofs and "
            f"`{analysis['certificates']['lean4_kernel_checked']}` real Lean 4 kernel checks "
            f"(`{analysis['certificates']['lean4_structural_ok']}` structural Lean 4 checks).",
            "- Install `elan` + Lean 4 to flip `lean4_kernel_checked` from structural-only to live kernel verification in Challenge 20.",
        ]
    )
    return "\n".join(lines)


_SCAFFOLD_TEMPLATE = '''"""Custom Blind-A4 external benchmark: {name} (format: {fmt})."""

from __future__ import annotations

from pathlib import Path
import time
from typing import Any

import blind_tipl as ba
from benchmarks.challenges.common import (
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    make_arg_parser,
    time_us,
)


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    t0 = time.perf_counter()
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    targets: list[dict[str, Any]] = []

    # TODO: Load instances from inline corpus or `external_dir` (format: {fmt})
    with ba.Pool() as pool:
        res, p50_us, _ = time_us(lambda: pool.analyze(2, limits=ba.Limits(max_depth=0)), rounds=3, warmup=1)
        cases.append(
            CaseResult(
                case_id="{name}_seed",
                family="{fmt}",
                status="ok",
                verified=res.program_id == 2,
                blind_us=p50_us,
                pid=2,
                metrics={{"source_db": "{name}", "format": "{fmt}", "external_dir": str(external_dir or "")}},
            )
        )

    interesting.append(
        InterestingPid(
            pid=2,
            mode="l0",
            challenge="{name}",
            category="{fmt}",
            title="Seed template PID",
            why_interesting="Replace with surfaced PID from custom {fmt} corpus.",
        )
    )
    return ChallengeReport(
        challenge="{name}",
        title="Custom External Benchmark: {name} ({fmt})",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={{"cases": len(cases), "format": "{fmt}", "use_external": use_external}},
        cases=cases,
        interesting_pids=interesting,
        optimization_targets=targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("{name}", "Custom {fmt} benchmark for Blind-A4.")
    parser.add_argument("--external-dir", type=Path, default=None, help="Optional directory with .{fmt} files.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external, external_dir=args.external_dir)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
'''


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="benchmarks/challenges/analyze_results.py",
        description="Interpret Blind benchmark reports, diff versions, rank capability gaps, and scaffold tests.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_sum = sub.add_parser("summarize", help="Generate diagnostic Markdown/JSON summary from a report.")
    p_sum.add_argument("report", type=Path)
    p_sum.add_argument("--json", type=Path, default=None)

    p_diff = sub.add_parser("diff", help="Compare baseline and candidate benchmark reports.")
    p_diff.add_argument("baseline", type=Path)
    p_diff.add_argument("candidate", type=Path)
    p_diff.add_argument("--json", type=Path, default=None)

    p_gaps = sub.add_parser("gaps", help="Rank representation/engine capability gaps exposed by external corpora.")
    p_gaps.add_argument("report", type=Path)

    p_prop = sub.add_parser("propose", help="Generate a prioritized next-experiment & engine roadmap.")
    p_prop.add_argument("report", type=Path)
    p_prop.add_argument("--out", type=Path, default=None)

    p_scaf = sub.add_parser("scaffold", help="Scaffold a new custom external-format benchmark module.")
    p_scaf.add_argument("--name", required=True)
    p_scaf.add_argument(
        "--format",
        required=True,
        choices=("ari", "smt2", "pnml", "sbml", "vnnlib", "normaliz", "mcm", "lrs"),
    )
    p_scaf.add_argument("--out", type=Path, required=True)

    args = parser.parse_args(argv)

    if args.cmd == "summarize":
        analysis = analyze_payload(_load_report(args.report))
        print(render_summary_markdown(analysis))
        if args.json is not None:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(json.dumps(analysis, indent=2) + "\n", encoding="utf-8")
        return 0

    if args.cmd == "diff":
        d = diff_payloads(_load_report(args.baseline), _load_report(args.candidate))
        print(json.dumps(d, indent=2))
        if args.json is not None:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
        return 0

    if args.cmd == "gaps":
        analysis = analyze_payload(_load_report(args.report))
        print(json.dumps(analysis["ranked_gaps"], indent=2))
        return 0

    if args.cmd == "propose":
        analysis = analyze_payload(_load_report(args.report))
        md = propose_experiments_markdown(analysis)
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(md + "\n", encoding="utf-8")
        print(md)
        return 0

    if args.cmd == "scaffold":
        code = _SCAFFOLD_TEMPLATE.format(name=args.name, fmt=args.format)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(code, encoding="utf-8")
        print(f"Scaffolded custom benchmark at {args.out}")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
