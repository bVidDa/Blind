"""Blind v2.3.0 Native Speed, Throughput & Persistence Suite.

Strictly native Blind v2.3.0 measurements covering Waves 69-72 (zero external dependencies):
1. Hierarchical CALL-lift inverse synthesis (`bt.inverse_search_hier`) for Multiplication,
   `2^k * x`, and Fibonacci from ONLY `k >= 2` pairs + `None` scratch wildcards.
2. Exact symbolic `L1 -> L0` reduction (`bt.reduce_l1_to_l0`) throughput on Canonical `1..1000`
   depth-1 CALL programs plus Lean 4.36.0 proof emission latency.
3. Exact backward age $10^{18}$ accelerator (`bt.past_age`) on `L0 PID 6399` at `[3, 10**18, 0]`
   compared against measured literal single-step throughput.
4. Global zero-float `PhaseAtlas` (`bt.build_phase_atlas`) across all 176 L0 primes in `1..=10,000`
   and `bt.phase_atlas_classify` query latency.
5. La Gran Tabla `mode="age"` (`as_bytes=True`) 64x64 throughput (Godel & Morton).
6. DiskStore v5 warm load vs cold build speedup (`bt.save_prime_atlas_disk` vs
   `bt.load_prime_atlas_disk`, plus `save_phase_atlas_disk` / `load_phase_atlas_disk`).

Usage:
    python benchmarks/native_v230_suite.py --backend pyo3
    python benchmarks/native_v230_suite.py --backend ctypes
    python benchmarks/native_v230_suite.py --backend both --json out/v230_bench.json
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))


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


def _tree_depth(nodes: tuple[Any, ...], call_cls: type[Any]) -> int:
    max_d = 0
    for node in nodes:
        if isinstance(node, call_cls):
            sub = 1 + _tree_depth(node.body, call_cls)
            if sub > max_d:
                max_d = sub
    return max_d


def _collect_depth1_call_pids(bt: Any, limit_pid: int) -> list[int]:
    pids: list[int] = []
    call_cls = bt.Call
    for pid in range(1, limit_pid + 1):
        tree = bt.decode(pid)
        if _tree_depth(tree, call_cls) == 1:
            pids.append(pid)
    return pids


def _build_mul_pairs_k_ge_2(bt: Any) -> list[tuple[list[int], list[int | None]]]:
    """Generate k >= 2 multiplication I/O pairs from Canonical PID 260675 with a None wildcard."""
    with bt.Pool() as pool:
        prog = pool.analyze(260_675)
        w = int(prog.width)
        if w == 4:
            inputs = [[2, 3, 0, 0], [3, 5, 1, 0], [4, 2, 0, 0], [5, 4, 2, 0]]
        else:
            inputs = [
                [2 if i == 0 else i + 2 for i in range(w)],
                [3 if i == 0 else i + 3 for i in range(w)],
                [4 if i == 0 else i + 1 for i in range(w)],
            ]
        pairs: list[tuple[list[int], list[int | None]]] = []
        for inp in inputs:
            out_raw = [int(v) for v in prog.apply(tuple(inp), steps=1)]
            out_opt: list[int | None] = list(out_raw)
            if len(out_opt) >= 4:
                out_opt[3] = None
            pairs.append((inp, out_opt))
        return pairs


def _measure_literal_step_us(bt: Any, pid: int, state: tuple[int, ...], steps: int) -> float:
    """Measure per-step latency (us/step) of literal single-pass evaluation on PID 6399."""
    l0 = bt.Limits(max_depth=0)
    with bt.Pool() as pool:
        prog = pool.analyze(pid, limits=l0)
        cur = state
        # Warm up
        for _ in range(10):
            cur = tuple(int(v) for v in prog.apply(cur, steps=1))
        t0 = time.perf_counter_ns()
        for _ in range(steps):
            cur = tuple(int(v) for v in prog.apply(cur, steps=1))
        t1 = time.perf_counter_ns()
    return ((t1 - t0) / 1000.0) / max(1, steps)


def run_v230_suite(bt: Any, *, rounds: int = 7, quick: bool = False) -> list[dict[str, Any]]:
    """Run all Blind v2.3.0 native speed, throughput, and persistence KPIs."""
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
    # 1. Wave 69: Hierarchical CALL-Lift Inverse Synthesis (k >= 2 + None)
    # ------------------------------------------------------------------
    atlas_count = 2000 if quick else 10_000
    mul_pairs = _build_mul_pairs_k_ge_2(bt)
    res_mul = record(
        "hier_synth",
        "inverse_hier_mul_k_ge_2",
        lambda: bt.inverse_search_hier(
            mul_pairs, p0=1, count=atlas_count, max_timer=64, allow_guarded=True
        ),
        n_rounds=r_med,
        items=1,
    )
    assert res_mul["found"] is True, f"mul synthesis failed: {res_mul}"
    rows[-1]["kind"] = res_mul["kind"]
    rows[-1]["synthesized_pid"] = res_mul["pid"]

    exp2_pairs: list[tuple[list[int], list[int | None]]] = [
        ([2, 3, 0, 0], [0, 12, None, None]),
        ([3, 5, 0, 0], [0, 40, None, None]),
        ([5, 2, 0, 0], [0, 64, None, None]),
    ]
    res_exp2 = record(
        "hier_synth",
        "inverse_hier_pow2_k_ge_2",
        lambda: bt.inverse_search_hier(
            exp2_pairs, p0=1, count=atlas_count, max_timer=64, allow_guarded=True
        ),
        n_rounds=r_med,
        items=1,
    )
    assert res_exp2["found"] is True, f"2^k*x synthesis failed: {res_exp2}"
    rows[-1]["kind"] = res_exp2["kind"]
    rows[-1]["synthesized_pid"] = res_exp2["pid"]

    fib_pairs: list[tuple[list[int], list[int | None]]] = [
        ([2, 1, 0, 0], [0, 2, 1, None]),
        ([4, 1, 0, 0], [0, 5, 3, None]),
        ([6, 1, 0, 0], [0, 13, 8, None]),
    ]
    res_fib = record(
        "hier_synth",
        "inverse_hier_fib_k_ge_2",
        lambda: bt.inverse_search_hier(
            fib_pairs, p0=1, count=atlas_count, max_timer=64, allow_guarded=True
        ),
        n_rounds=r_med,
        items=1,
    )
    assert res_fib["found"] is True, f"Fibonacci synthesis failed: {res_fib}"
    rows[-1]["kind"] = res_fib["kind"]
    rows[-1]["synthesized_pid"] = res_fib["pid"]

    # ------------------------------------------------------------------
    # 2. Wave 69: Exact Symbolic L1 -> L0 Reduction (Canonical 1..1000)
    # ------------------------------------------------------------------
    l1_limit = 300 if quick else 1000
    d1_pids = _collect_depth1_call_pids(bt, l1_limit)

    def _reduce_batch() -> dict[str, int]:
        counts: dict[str, int] = {"reducible": 0, "none": 0}
        for pid in d1_pids:
            r = bt.reduce_l1_to_l0(pid, lean4=False)
            if r is None:
                counts["none"] += 1
            else:
                counts["reducible"] += 1
                reg = str(r.get("regime", "other"))
                counts[reg] = counts.get(reg, 0) + 1
        return counts

    red_counts = record(
        "l1_reduce",
        f"reduce_l1_canonical_1_{l1_limit}",
        _reduce_batch,
        n_rounds=r_med,
        items=len(d1_pids),
    )
    rows[-1]["depth1_call_count"] = len(d1_pids)
    rows[-1]["regime_counts"] = red_counts

    red_lean = record(
        "l1_reduce",
        "reduce_l1_pid19_lean4",
        lambda: bt.reduce_l1_to_l0(19, lean4=True),
        n_rounds=r_fast,
        items=1,
    )
    assert red_lean is not None and red_lean.get("lean4") is not None
    rows[-1]["regime"] = red_lean["regime"]

    # ------------------------------------------------------------------
    # 3. Wave 70: Exact Past Age 10^18 Accelerator vs Literal Step Speed
    # ------------------------------------------------------------------
    age_1e18 = record(
        "past_age",
        "past_age_pid6399_1e18",
        lambda: bt.past_age(6399, [3, 10**18, 0], limits="l0"),
        n_rounds=r_fast,
        items=1,
    )
    assert age_1e18["kind"] == "ExactFinite", f"unexpected age result: {age_1e18}"
    assert str(age_1e18["age"]) == "333333333333333334"
    assert [str(x) for x in age_1e18["primordial"]] == ["2", "0", "1"]

    literal_steps = 200 if quick else 1000
    us_per_step = _measure_literal_step_us(bt, 6399, (2, 0, 1), literal_steps)
    age_int = int(age_1e18["age"])
    accel_p50_us = float(rows[-1]["p50_us"])
    extrap_literal_us = us_per_step * float(age_int)
    rows[-1]["age"] = str(age_1e18["age"])
    rows[-1]["primordial"] = age_1e18["primordial"]
    rows[-1]["literal_us_per_step"] = round(us_per_step, 4)
    rows[-1]["extrapolated_speedup"] = (
        f"{extrap_literal_us / accel_p50_us:.3e}x" if accel_p50_us > 0.0 else "inf"
    )

    age_cycle = record(
        "past_age",
        "past_age_pid6399_fixed_cycle",
        lambda: bt.past_age(6399, [3, 0, 0], limits="l0"),
        n_rounds=r_fast,
        items=1,
    )
    assert age_cycle["kind"] == "InfiniteCycle"

    # ------------------------------------------------------------------
    # 4. Wave 71: Global PhaseAtlas across 176 L0 Primes in 1..=10,000
    # ------------------------------------------------------------------
    prime_atlas_10k = bt.build_prime_atlas(1, 10_000, "l0")
    all_prime_entries = prime_atlas_10k["entries"]
    prime_entries = all_prime_entries[:40] if quick else all_prime_entries
    prime_pids = [(int(e["pid"]), int(e["width"])) for e in prime_entries]

    def _build_all_phase_atlases() -> dict[str, int]:
        built = 0
        total_regions = 0
        zero_open = 0
        for p, _w in prime_pids:
            pa = bt.build_phase_atlas(p, stop_variable=0, limits="l0")
            if pa is not None:
                built += 1
                total_regions += int(pa["region_count"])
                if str(pa["open_density"]["num"]) == "0":
                    zero_open += 1
        return {"built": built, "total_regions": total_regions, "zero_open": zero_open}

    pa_summary = record(
        "phase_atlas",
        f"phase_atlas_l0_primes_{len(prime_pids)}",
        _build_all_phase_atlases,
        n_rounds=r_heavy,
        items=len(prime_pids),
    )
    rows[-1].update(pa_summary)

    classify_probes = [
        (2, [5, 3]),
        (2, [2, 9]),
        (8, [10, 4, 0]),
        (6399, [3, 100, 0]),
    ]
    cls_reps = 25 if quick else 100

    def _classify_batch() -> int:
        never_hits = 0
        for _ in range(cls_reps):
            for p, st in classify_probes:
                res = bt.phase_atlas_classify(p, st, stop_variable=0, limits="l0")
                if res.get("proven_never"):
                    never_hits += 1
        return never_hits

    record(
        "phase_atlas",
        f"phase_atlas_classify_{cls_reps * len(classify_probes)}",
        _classify_batch,
        n_rounds=r_med,
        items=cls_reps * len(classify_probes),
    )

    # ------------------------------------------------------------------
    # 5. Wave 70: La Gran Tabla mode="age" (as_bytes=True)
    # ------------------------------------------------------------------
    age_godel = record(
        "gran_tabla",
        "table_age_godel_64x64_bytes",
        lambda: bt.render_table_window(
            1, 1, 64, 64, coord="godel", mode="age", limits="l0", as_bytes=True
        ),
        n_rounds=r_med,
        items=64 * 64,
    )
    assert isinstance(age_godel["codes"], (bytes, bytearray))
    rows[-1]["age_counts"] = age_godel["stats"]["age_counts"]

    age_morton = record(
        "gran_tabla",
        "table_age_morton_64x64_bytes",
        lambda: bt.render_table_window(
            1, 1, 64, 64, coord="morton", mode="age", limits="l0", as_bytes=True
        ),
        n_rounds=r_med,
        items=64 * 64,
    )
    assert isinstance(age_morton["codes"], (bytes, bytearray))
    rows[-1]["age_counts"] = age_morton["stats"]["age_counts"]

    # ------------------------------------------------------------------
    # 6. Wave 72: DiskStore v5 Persistence (Cold Build vs Warm Load)
    # ------------------------------------------------------------------
    disk_count = 2000 if quick else 10_000
    with tempfile.TemporaryDirectory(prefix="blind_v230_bench_") as tmpdir:
        db_path = str(Path(tmpdir) / "v230_bench.sqlite")

        cold_atlas = record(
            "disk_v5",
            f"prime_atlas_cold_build_{disk_count}",
            lambda: bt.build_prime_atlas(1, disk_count, "l0"),
            n_rounds=r_med,
            items=disk_count,
        )
        cold_us = float(rows[-1]["p50_us"])

        saved_info = record(
            "disk_v5",
            f"prime_atlas_disk_save_{disk_count}",
            lambda: bt.save_prime_atlas_disk(db_path, p0=1, count=disk_count, limits="l0"),
            n_rounds=r_med,
            items=disk_count,
        )
        assert saved_info is not None

        loaded_atlas = record(
            "disk_v5",
            f"prime_atlas_disk_warm_load_{disk_count}",
            lambda: bt.load_prime_atlas_disk(db_path, p0=1, count=disk_count, limits="l0"),
            n_rounds=r_fast,
            items=disk_count,
        )
        assert loaded_atlas is not None
        assert int(loaded_atlas["entry_count"]) == int(cold_atlas["entry_count"])
        warm_us = float(rows[-1]["p50_us"])
        rows[-1]["entry_count"] = int(loaded_atlas["entry_count"])
        rows[-1]["warm_load_speedup_x"] = round(cold_us / warm_us, 2) if warm_us > 0.0 else 0.0

        bt.save_phase_atlas_disk(db_path, 2, stop_variable=0, limits="l0")
        loaded_pa = record(
            "disk_v5",
            "phase_atlas_disk_warm_load_pid2",
            lambda: bt.load_phase_atlas_disk(db_path, 2, stop_variable=0, limits="l0"),
            n_rounds=r_fast,
            items=1,
        )
        assert loaded_pa is not None

    return rows


def _run_single_backend(backend: str, *, rounds: int, quick: bool) -> dict[str, Any]:
    os.environ["BLIND_FORCE_CTYPES"] = "1" if backend == "ctypes" else "0"
    import blind_tipl as bt

    actual = "pyo3" if bt._core_mod is not None else "ctypes"
    if backend == "pyo3" and actual != "pyo3":
        raise RuntimeError("Requested `--backend pyo3`, but `blind_tipl._core` is unavailable.")

    speed_rows = run_v230_suite(bt, rounds=rounds, quick=quick)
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
        print(f"\n=== Blind {res['version']} Native v2.3.0 Benchmark [{res['backend']}] ===")
        print(f"{'Group':<12} {'Case':<36} {'p50 (us)':>12} {'p95 (us)':>12} {'Throughput':>16}")
        print("-" * 92)
        for row in res["speed"]:
            tp = f"{row['items_per_sec']:,.0f}/s" if "items_per_sec" in row else "-"
            print(
                f"{row['group']:<12} {row['case']:<36} "
                f"{row['p50_us']:>12.2f} {row['p95_us']:>12.2f} {tp:>16}"
            )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Blind v2.3.0 native benchmark suite.")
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
    report = {"suite": "native_v230_suite", "results": results}
    _print_report(report)
    if args.json_path:
        out_path = Path(args.json_path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote JSON report to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
