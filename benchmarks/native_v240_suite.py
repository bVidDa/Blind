"""Blind v2.4.0 Native Speed, Throughput & Universal-CTS Benchmark Suite.

Strictly native Blind v2.4.0 measurements covering Waves 73–75 (zero external dependencies):
1. Macro-Scale Grand Table Pyramid (`bt.render_macro_pyramid`) throughput (100k PIDs / 16 tiles,
   plus PhaseAtlas-sampled pyramid).
2. Structured `Blind Query` (`bt.query_programs`) multi-stage funnel throughput (prime + zero-test
   and prime + age-tube predicates).
3. Unified Causal Genealogy Tracer (`bt.trace_genealogy`) latency on `PID 6399` at `[3, 10**18, 0]`
   and hierarchical `PID 19` at `[0, 0]`.
4. 785-bit Guardless `UniversalCTS L0` build (`bt.build_universal_cts_l0`, with & without Lean 4.36.0
   export) and live CTS execution (`bt.eval_universal_cts_l0`).
5. Readable TIPL -> Canonical PID compiler (`bt.compile_tipl_source`) throughput with verified
   decode roundtrip and live `L1 -> L0` reduction.

Usage:
    python benchmarks/native_v240_suite.py --backend pyo3
    python benchmarks/native_v240_suite.py --backend ctypes
    python benchmarks/native_v240_suite.py --backend both --json out/v240_bench.json
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

_TIPL_BATCH_SOURCES: tuple[tuple[str, str, bool], ...] = (
    ("CALL (0) { (1) -> () }", "canonical", True),
    ("CALL (0) { CALL (1) { (2) -> () } }", "canonical", False),
    ("CALL (0) | (1) -> (2) { (3) -> (4); (4) -> (3) }", "canonical", False),
    ("(0, 1) | (2) -> (3); (3) -> (0)", "l0", False),
    ("x0 -> x1, x2; x2 -> x0; (x0, x1) -> x2", "l0", False),
    ("CALL (0) { (1) -> (2, 3); (2) -> (1); (3) -> (1) }", "canonical", True),
    ("((0,), (), (1,))", "d0", False),
    ("x0 | x1 -> _", "l0", False),
)


def _bench_fn(
    fn: Callable[[], Any],
    *,
    rounds: int,
    warmup: int = 2,
    items_per_call: int | None = None,
) -> tuple[dict[str, Any], Any]:
    last_val: Any = None
    for _ in range(max(0, warmup)):
        last_val = fn()
    samples_us: list[float] = []
    for _ in range(max(1, rounds)):
        t0 = time.perf_counter_ns()
        last_val = fn()
        t1 = time.perf_counter_ns()
        samples_us.append((t1 - t0) / 1000.0)
    samples_us.sort()
    p50_us = float(statistics.median(samples_us))
    p95_us = float(samples_us[min(len(samples_us) - 1, int(0.95 * len(samples_us)))])
    out: dict[str, Any] = {
        "p50_us": round(p50_us, 3),
        "p95_us": round(p95_us, 3),
        "samples": len(samples_us),
    }
    if items_per_call is not None and p50_us > 0.0:
        out["items_per_sec"] = round(items_per_call * 1_000_000.0 / p50_us, 1)
    return out, last_val


def run_v240_suite(bt: Any, *, rounds: int = 7, quick: bool = False) -> list[dict[str, Any]]:
    """Run all Blind v2.4.0 native speed, throughput, and Universal-CTS KPIs."""
    rows: list[dict[str, Any]] = []
    r_fast = max(3, rounds)
    r_med = max(2, rounds // 2) if not quick else 2
    r_heavy = max(2, min(rounds, 3)) if not quick else 1
    warmup_n = 1 if quick else 2

    def record(
        group: str,
        name: str,
        fn: Callable[[], Any],
        *,
        n_rounds: int,
        warmup: int = warmup_n,
        items: int | None = None,
        extra: dict[str, Any] | None = None,
    ) -> Any:
        metrics, val = _bench_fn(fn, rounds=n_rounds, warmup=warmup, items_per_call=items)
        row: dict[str, Any] = {"group": group, "case": name, **metrics}
        if extra:
            row.update(extra)
        rows.append(row)
        return val

    # ------------------------------------------------------------------
    # 1. Wave 73: Macro-Scale Grand Table Pyramid (`render_macro_pyramid`)
    # ------------------------------------------------------------------
    pyr_span = 10_000 if quick else 100_000
    pyr_tiles = 16
    pyr = record(
        "pyramid",
        f"macro_pyramid_{pyr_span}_x{pyr_tiles}",
        lambda: bt.render_macro_pyramid(
            p0=1,
            total_span=pyr_span,
            num_tiles=pyr_tiles,
            include_phase_sample=False,
        ),
        n_rounds=r_med,
        items=pyr_span,
    )
    assert int(pyr["total_scanned"]) == pyr_span
    rows[-1]["total_primes"] = int(pyr["total_primes"])

    phase_span = 2_000 if quick else 10_000
    pyr_phase = record(
        "pyramid",
        f"macro_pyramid_phase_{phase_span}_x8",
        lambda: bt.render_macro_pyramid(
            p0=1,
            total_span=phase_span,
            num_tiles=8,
            sample_per_tile=16,
            include_phase_sample=True,
        ),
        n_rounds=r_heavy,
        items=phase_span,
    )
    assert int(pyr_phase["total_scanned"]) == phase_span
    rows[-1]["total_primes"] = int(pyr_phase["total_primes"])

    # ------------------------------------------------------------------
    # 2. Wave 73: Blind Query Structured Search (`query_programs`)
    # ------------------------------------------------------------------
    q_span = 10_000 if quick else 100_000
    q_zt = record(
        "query",
        f"query_prime_zero_test_{q_span}",
        lambda: bt.query_programs(
            start=1,
            count=q_span,
            prime_only=True,
            zero_test_only=True,
            limit=64,
        ),
        n_rounds=r_med,
        items=q_span,
    )
    assert int(q_zt["scanned"]) == q_span
    rows[-1]["matched_total"] = int(q_zt["matched_total"])

    q_age_span = 2_000 if quick else 10_000
    q_age = record(
        "query",
        f"query_prime_age_tube_{q_age_span}",
        lambda: bt.query_programs(
            start=1,
            count=q_age_span,
            prime_only=True,
            require_age_tube=True,
            limit=32,
        ),
        n_rounds=r_heavy,
        items=q_age_span,
    )
    assert int(q_age["scanned"]) == q_age_span
    rows[-1]["matched_total"] = int(q_age["matched_total"])

    # ------------------------------------------------------------------
    # 3. Wave 73: Unified Causal Genealogy (`trace_genealogy`)
    # ------------------------------------------------------------------
    gen_6399 = record(
        "genealogy",
        "trace_genealogy_pid6399_1e18",
        lambda: bt.trace_genealogy(
            6399,
            [3, 10**18, 0],
            stop_variable=0,
            limits="l0",
            past_depth=4,
            future_steps=6,
        ),
        n_rounds=r_fast,
        items=1,
    )
    assert gen_6399["age_kind"] == "ExactFinite"
    assert str(gen_6399["exact_age"]) == "333333333333333334"
    rows[-1]["nodes"] = len(gen_6399["nodes"])
    rows[-1]["edges"] = len(gen_6399["edges"])

    gen_19 = record(
        "genealogy",
        "trace_genealogy_pid19_call",
        lambda: bt.trace_genealogy(
            19,
            [0, 0],
            stop_variable=0,
            limits="canonical",
            past_depth=3,
            future_steps=4,
        ),
        n_rounds=r_fast,
        items=1,
    )
    assert gen_19["pid"] == "19"
    rows[-1]["nodes"] = len(gen_19["nodes"])
    rows[-1]["edges"] = len(gen_19["edges"])

    # ------------------------------------------------------------------
    # 4. Wave 74: 785-bit Universal CTS L0 (`build_universal_cts_l0` & `eval_universal_cts_l0`)
    # ------------------------------------------------------------------
    cts_build = record(
        "univ_cts",
        "build_universal_cts_l0_785b",
        lambda: bt.build_universal_cts_l0(lean4=False),
        n_rounds=r_med,
        items=1,
    )
    assert int(cts_build["pid_bits"]) == 785
    assert int(cts_build["ops_count"]) == 52
    assert int(cts_build["guard_count"]) == 0
    rows[-1]["pid_bits"] = int(cts_build["pid_bits"])

    cts_lean = record(
        "univ_cts",
        "build_universal_cts_l0_lean4",
        lambda: bt.build_universal_cts_l0(lean4=True),
        n_rounds=r_heavy,
        items=1,
    )
    assert cts_lean.get("lean4")
    rows[-1]["lean4_lines"] = str(cts_lean["lean4"]).count("\n") + 1

    cts_eval = record(
        "univ_cts",
        "eval_universal_cts_halt_10",
        lambda: bt.eval_universal_cts_l0(["0", ""], "10", max_passes=5000),
        n_rounds=r_med,
        items=1,
    )
    assert bool(cts_eval["halted"]) is True
    assert bool(cts_eval["pool_agreed"]) is True
    rows[-1]["tipl_passes"] = int(cts_eval["tipl_passes"])

    cts_multi = record(
        "univ_cts",
        "eval_universal_cts_010_11",
        lambda: bt.eval_universal_cts_l0(["010", "11"], "1", max_passes=2000),
        n_rounds=r_heavy,
        items=1,
    )
    assert bool(cts_multi["pool_agreed"]) is True
    rows[-1]["tipl_passes"] = int(cts_multi["tipl_passes"])

    # ------------------------------------------------------------------
    # 5. Wave 75: Readable TIPL Compiler (`compile_tipl_source`)
    # ------------------------------------------------------------------
    def _compile_batch() -> list[dict[str, Any]]:
        return [
            bt.compile_tipl_source(src, limits=lim, reduce_l1=red)
            for src, lim, red in _TIPL_BATCH_SOURCES
        ]

    compiled = record(
        "tipl",
        f"compile_tipl_batch_x{len(_TIPL_BATCH_SOURCES)}",
        _compile_batch,
        n_rounds=r_fast,
        items=len(_TIPL_BATCH_SOURCES),
    )
    assert str(compiled[0]["pid"]) == "19"
    assert compiled[0]["l1_reduction"]["regime"] == "IdempotentPreGuard"

    return rows


def _run_single_backend(backend: str, *, rounds: int, quick: bool) -> dict[str, Any]:
    os.environ["BLIND_FORCE_CTYPES"] = "1" if backend == "ctypes" else "0"
    import blind_tipl as bt

    actual = "pyo3" if bt._core_mod is not None else "ctypes"
    if backend == "pyo3" and actual != "pyo3":
        raise RuntimeError("Requested `--backend pyo3`, but `blind_tipl._core` is unavailable.")

    speed_rows = run_v240_suite(bt, rounds=rounds, quick=quick)
    return {
        "backend": actual,
        "version": bt.__version__,
        "platform": platform.platform(),
        "python": platform.python_version(),
        "quick": quick,
        "speed": speed_rows,
    }


def _spawn_backend_worker(backend: str, *, rounds: int, quick: bool) -> dict[str, Any]:
    env = os.environ.copy()
    env["BLIND_FORCE_CTYPES"] = "1" if backend == "ctypes" else "0"
    cmd = [
        sys.executable,
        "-B",
        str(Path(__file__).resolve()),
        "--_backend-worker",
        backend,
        "--rounds",
        str(rounds),
    ]
    if quick:
        cmd.append("--quick")
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"backend worker {backend} failed:\n{proc.stderr or proc.stdout}")
    return json.loads(proc.stdout.strip().splitlines()[-1])


def _print_report(report: dict[str, Any]) -> None:
    for res in report["results"]:
        print(f"\n=== Blind {res['version']} Native v2.4.0 Benchmark [{res['backend']}] ===")
        print(f"{'Group':<12} {'Case':<36} {'p50 (us)':>12} {'p95 (us)':>12} {'Throughput':>16}")
        print("-" * 92)
        for row in res["speed"]:
            tp = f"{row['items_per_sec']:,.0f}/s" if "items_per_sec" in row else "-"
            print(
                f"{row['group']:<12} {row['case']:<36} "
                f"{row['p50_us']:>12.2f} {row['p95_us']:>12.2f} {tp:>16}"
            )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Blind v2.4.0 native benchmark suite.")
    parser.add_argument(
        "--backend",
        choices=("pyo3", "ctypes", "both"),
        default="pyo3",
        help="Native backend to benchmark (default: pyo3).",
    )
    parser.add_argument("--rounds", type=int, default=7, help="Measured rounds per KPI.")
    parser.add_argument("--quick", action="store_true", help="Reduced-size smoke run.")
    parser.add_argument("--json", dest="json_path", type=str, default=None, help="Write JSON file.")
    parser.add_argument("--_backend-worker", dest="backend_worker", type=str, default=None)
    args = parser.parse_args(argv)

    if args.backend_worker is not None:
        res = _run_single_backend(args.backend_worker, rounds=args.rounds, quick=args.quick)
        print(json.dumps(res))
        return 0

    backends = ("pyo3", "ctypes") if args.backend == "both" else (args.backend,)
    results = [_spawn_backend_worker(b, rounds=args.rounds, quick=args.quick) for b in backends]
    report = {"suite": "native_v240_suite", "results": results}
    _print_report(report)
    if args.json_path:
        out_path = Path(args.json_path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote JSON report to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
