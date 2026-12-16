"""Reproducible North Star benchmark runner for Blind."""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

from suites import (
    run_d0_core,
    run_hierarchy_tipl,
    run_l0_deltas,
    run_mnemotechnics,
    run_throughput_corpus,
)


def _fmt_delta_kib(cur_bytes: int, base_bytes: int, label: str) -> str:
    diff_kib = (cur_bytes - base_bytes) / 1024.0
    return f"d{label}={diff_kib:+.1f} KiB"


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Blind North Star benchmark suites")
    parser.add_argument("--mode", choices=("smoke", "quick", "full"), default="quick")
    parser.add_argument("--save", type=Path, default=None, help="Optional JSON output path")
    parser.add_argument(
        "--compare",
        type=Path,
        default=None,
        help="Optional baseline JSON path to compute speedup ratios and RAM/disk deltas",
    )
    args = parser.parse_args()

    rounds = {"smoke": 3, "quick": 15, "full": 50}[args.mode]
    rows = []
    rows.extend(run_d0_core(rounds))
    rows.extend(run_l0_deltas(rounds))
    rows.extend(run_hierarchy_tipl(rounds))
    rows.extend(run_mnemotechnics(rounds))
    rows.extend(run_throughput_corpus(rounds))

    base_map: dict[tuple[str, str], dict] = {}
    if args.compare is not None:
        baseline = json.loads(args.compare.read_text(encoding="utf-8"))
        base_map = {(r["suite"], r["case"]): r for r in baseline.get("rows", [])}

    if args.compare is not None:
        print("| Suite | Case | p50 (us) | p95 (us) | Speedup | Extra |")
        print("|---|---|---:|---:|---:|---|")
    else:
        print("| Suite | Case | p50 (us) | p95 (us) | Extra |")
        print("|---|---|---:|---:|---|")

    speedups: list[float] = []
    for r in rows:
        extra = []
        if "ram_bytes" in r:
            extra.append(f"RAM={r['ram_bytes'] / 1024:.1f} KiB")
        if "disk_bytes" in r:
            extra.append(f"Disk={r['disk_bytes'] / 1024:.1f} KiB")
        if "pids_per_sec" in r:
            extra.append(f"{r['pids_per_sec']:,.0f} PIDs/s")

        if args.compare is not None:
            b = base_map.get((r["suite"], r["case"]))
            if b is not None and r["p50_us"] > 0:
                sp = b["p50_us"] / r["p50_us"]
                speedups.append(sp)
                sp_str = f"{sp:.2f}x"
                if "ram_bytes" in r and "ram_bytes" in b:
                    extra.append(_fmt_delta_kib(r["ram_bytes"], b["ram_bytes"], "RAM"))
                if "disk_bytes" in r and "disk_bytes" in b:
                    extra.append(_fmt_delta_kib(r["disk_bytes"], b["disk_bytes"], "Disk"))
            else:
                sp_str = "new"
            print(
                f"| {r['suite']} | {r['case']} | {r['p50_us']:.2f} | {r['p95_us']:.2f} | {sp_str} | {', '.join(extra)} |"
            )
        else:
            print(
                f"| {r['suite']} | {r['case']} | {r['p50_us']:.2f} | {r['p95_us']:.2f} | {', '.join(extra)} |"
            )

    if speedups:
        geomean = math.exp(sum(math.log(s) for s in speedups) / len(speedups))
        print(f"\nMatched cases: {len(speedups)}, Geomean speedup: {geomean:.3f}x")

    if args.save is not None:
        args.save.parent.mkdir(parents=True, exist_ok=True)
        args.save.write_text(json.dumps({"mode": args.mode, "rows": rows}, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
