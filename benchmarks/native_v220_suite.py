"""Blind v2.2.0 Native Speed, Throughput & Memory Regression Suite.

Zero external dependencies (uses Win32 `psapi.GetProcessMemoryInfo` on Windows with
`/proc/self/status` fallback on Linux and `resource.getrusage` fallback elsewhere).

Usage:
    python benchmarks/native_v220_suite.py --backend pyo3
    python benchmarks/native_v220_suite.py --backend ctypes
    python benchmarks/native_v220_suite.py --backend both --json out/v220_bench.json
"""

from __future__ import annotations

import argparse
import ctypes
import gc
import inspect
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

MEMORY_CASES: tuple[str, ...] = (
    "pool_50k_unbounded",
    "pool_50k_cap_4mb",
    "table_512x512",
    "prime_atlas_100k",
    "mitm_d3_miss_4v",
    "simd_census_1m",
)


# ============================================================================
# Zero-Dependency Process Memory Measurement (Win32 psapi / Linux /proc)
# ============================================================================


class _ProcessMemoryCountersEx(ctypes.Structure):
    _fields_ = [
        ("cb", ctypes.c_ulong),
        ("PageFaultCount", ctypes.c_ulong),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
        ("PrivateUsage", ctypes.c_size_t),
    ]


def get_process_memory_bytes() -> dict[str, int]:
    """Return current process RSS, Peak RSS, and Private bytes without external deps."""
    if sys.platform == "win32":
        kernel32 = ctypes.windll.kernel32  # type: ignore[attr-defined]
        kernel32.GetCurrentProcess.restype = ctypes.c_void_p
        proc = kernel32.GetCurrentProcess()
        pmc = _ProcessMemoryCountersEx()
        pmc.cb = ctypes.sizeof(_ProcessMemoryCountersEx)
        get_info = None
        try:
            psapi = ctypes.windll.psapi  # type: ignore[attr-defined]
            get_info = psapi.GetProcessMemoryInfo
        except AttributeError:
            get_info = getattr(kernel32, "K32GetProcessMemoryInfo", None)
        if get_info is not None:
            get_info.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(_ProcessMemoryCountersEx),
                ctypes.c_ulong,
            ]
            get_info.restype = ctypes.c_int
            if get_info(proc, ctypes.byref(pmc), pmc.cb):
                return {
                    "rss_bytes": int(pmc.WorkingSetSize),
                    "peak_rss_bytes": int(pmc.PeakWorkingSetSize),
                    "private_bytes": int(pmc.PrivateUsage),
                }

    proc_status = Path("/proc/self/status")
    if proc_status.is_file():
        rss = peak = priv = 0
        for line in proc_status.read_text(encoding="utf-8", errors="ignore").splitlines():
            if line.startswith("VmRSS:"):
                rss = int(line.split()[1]) * 1024
            elif line.startswith("VmHWM:"):
                peak = int(line.split()[1]) * 1024
            elif line.startswith("VmData:"):
                priv = int(line.split()[1]) * 1024
        return {
            "rss_bytes": rss,
            "peak_rss_bytes": max(peak, rss),
            "private_bytes": priv or rss,
        }

    try:
        import resource  # type: ignore[import-not-found]

        ru = resource.getrusage(resource.RUSAGE_SELF)
        scale = 1 if sys.platform == "darwin" else 1024
        rss = int(ru.ru_maxrss) * scale
        return {"rss_bytes": rss, "peak_rss_bytes": rss, "private_bytes": rss}
    except Exception:
        return {"rss_bytes": 0, "peak_rss_bytes": 0, "private_bytes": 0}


def _supports_table_as_bytes(bt: Any) -> bool:
    try:
        return "as_bytes" in inspect.signature(bt.render_table_window).parameters
    except (TypeError, ValueError):
        return False


def _bench_fn(
    fn: Callable[[], Any],
    *,
    rounds: int,
    warmup: int = 2,
    items_per_call: int | None = None,
) -> dict[str, Any]:
    last_val: Any = None
    for _ in range(warmup):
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
    return out, last_val  # type: ignore[return-value]


def _build_jordan_w12(bt: Any) -> tuple[int, tuple[int, ...]]:
    ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
    for i in range(9, -1, -1):
        ops.append(((i,), (), (i + 1, 11)))
        ops.append(((11,), (), (i,)))
    pid, names = bt.encode(tuple(ops), limits=bt.Limits(max_depth=0), index_to_name=True)
    orig = [1] * 11 + [0]
    return int(pid), tuple(orig[v] for v in names)


def _build_fib_2x2(bt: Any) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
    pid, names = bt.encode(fib, index_to_name=True)
    orig = [1, 1, 0]
    return int(pid), tuple(orig[v] for v in names), tuple(names)


# ============================================================================
# Speed & Throughput Benchmark Suite
# ============================================================================


def run_speed_suite(bt: Any, *, rounds: int = 7, quick: bool = False) -> list[dict[str, Any]]:
    """Run all Blind v2.2.0 native speed & throughput KPI benchmarks."""
    rows: list[dict[str, Any]] = []
    l0 = bt.Limits(max_depth=0)
    r_fast = max(3, rounds)
    r_med = max(2, rounds // 2) if not quick else 2
    r_heavy = max(2, min(rounds, 3)) if not quick else 1

    def record(
        group: str,
        name: str,
        fn: Callable[[], Any],
        *,
        n_rounds: int,
        warmup: int = 2,
        items: int | None = None,
        extra: dict[str, Any] | None = None,
    ) -> Any:
        metrics, val = _bench_fn(
            fn, rounds=n_rounds, warmup=1 if quick else warmup, items_per_call=items
        )
        row: dict[str, Any] = {"group": group, "case": name, **metrics}
        if extra:
            row.update(extra)
        rows.append(row)
        return val

    # 1. Codec & Pool & Core Evaluation
    decode_n = 250 if quick else 1000
    record(
        "codec_pool",
        f"codec_decode_l0_{decode_n}",
        lambda: [bt.decode(p, limits=l0) for p in range(1, decode_n + 1)],
        n_rounds=r_med,
        items=decode_n,
    )
    fib_tree = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
    record(
        "codec_pool",
        "codec_encode_fib",
        lambda: bt.encode(fib_tree),
        n_rounds=r_fast,
        items=1,
    )

    cold_n = 50 if quick else 200
    def _pool_cold() -> int:
        with bt.Pool() as p:
            for pid in range(1, cold_n + 1):
                p.analyze(pid, limits=l0)
            return cold_n

    record("codec_pool", f"pool_cold_analyze_{cold_n}", _pool_cold, n_rounds=r_med, items=cold_n)

    with bt.Pool() as pool:
        warm_n = 250 if quick else 1000
        for pid in range(1, warm_n + 1):
            pool.analyze(pid, limits=l0)
        record(
            "codec_pool",
            f"pool_warm_analyze_{warm_n}",
            lambda: [pool.analyze(pid, limits=l0) for pid in range(1, warm_n + 1)],
            n_rounds=r_med,
            items=warm_n,
        )

        # Jordan w=12 @ 2^512
        j_pid, j_init = _build_jordan_w12(bt)
        pj = pool.analyze(j_pid, limits=l0)
        j_steps = (1 << 512) + 7
        j_out = record(
            "core_eval",
            "jordan_w12_2p512",
            lambda: pj.apply(j_init, steps=j_steps),
            n_rounds=r_fast,
        )
        assert max(j_out) > (1 << 512)

        # Fibonacci @ 10k
        f_pid, f_init, f_names = _build_fib_2x2(bt)
        pf = pool.analyze(f_pid)
        f_steps = 2000 if quick else 10_000
        f_out = record(
            "core_eval",
            f"fibonacci_{f_steps}",
            lambda: pf.apply(f_init, steps=f_steps),
            n_rounds=r_med,
        )
        assert f_out[f_names.index(0)].bit_length() > f_steps // 2

        # CALL PID 19 @ 10^12
        p19 = pool.analyze(19)
        c19_out = record(
            "core_eval",
            "call_pid19_1e12",
            lambda: p19.apply((10**12, 7), steps=1),
            n_rounds=r_fast,
        )
        assert c19_out == (0, 0)

    # 2. blind-cone v2.1
    cone_path = [([1, -1, 0, 0], "gt"), ([0, 1, -1, 0], "gt"), ([0, 0, 1, -1], "gt")]
    cone_delta = [1, 0, 0, -1]
    cone_res = record(
        "blind_cone",
        "resolve_delta_sign_4d",
        lambda: bt.resolve_delta_sign(cone_delta, cone_path),
        n_rounds=r_fast,
    )
    assert cone_res == 3

    def _pathcone_4d_split() -> tuple[int | None, int | None, int | None]:
        c0 = bt.PathCone.positive_orthant(4)
        c1 = c0.intersect([1, -1, 0, 0], "gt")
        c_lt, c_eq, c_gt = c1.split_ternary([1, -1, 1, -1])
        return (c_lt.num_rays, c_eq.num_rays, c_gt.num_rays)

    record("blind_cone", "pathcone_4d_split_ternary", _pathcone_4d_split, n_rounds=r_fast)

    # 3. Past-Forest
    p7_past = record(
        "past_forest",
        "past_predecessors_l0_pid7",
        lambda: bt.past_predecessors(7, [0, 7], limits="l0"),
        n_rounds=r_fast,
    )
    assert p7_past.get("in_degree_kind", p7_past.get("kind")) == "Finite"

    try:
        p19_probe = bt.past_predecessors(19, [0, 0], limits="full")
    except Exception:
        p19_probe = None
    if p19_probe is not None:
        p19_past = record(
            "past_forest",
            "past_predecessors_call_pid19",
            lambda: bt.past_predecessors(19, [0, 0], limits="full"),
            n_rounds=r_fast,
        )
        assert p19_past.get("in_degree_kind", p19_past.get("kind")) == "InfiniteRay"
    else:
        rows.append(
            {
                "group": "past_forest",
                "case": "past_predecessors_call_pid19",
                "p50_us": 0.0,
                "p95_us": 0.0,
                "samples": 0,
                "skipped": "requires_hier_past_surface",
            }
        )

    prof2 = record(
        "past_forest",
        "past_forest_profile_pid2",
        lambda: bt.past_forest_profile(2, stop_variable=0, limits="l0"),
        n_rounds=r_fast,
    )
    assert "box_goe_permille" in prof2

    basin28 = record(
        "past_forest",
        "backward_basin_prove_pid28",
        lambda: bt.backward_basin_prove(
            28, [13, 11, 9, 7, 5], stop_variable=0, lean4=False, smt2=False
        ),
        n_rounds=r_med,
    )
    assert basin28.get("proven") is True

    # 4. La Gran Tabla (256x256, 512x512, + auto as_bytes=True check)
    has_as_bytes = _supports_table_as_bytes(bt)
    record(
        "gran_tabla",
        "table_256x256",
        lambda: bt.render_table_window(1, 1, 256, 256, "godel", "one_step", 1, "l0"),
        n_rounds=r_med,
        items=256 * 256,
        extra={"as_bytes_supported": has_as_bytes},
    )
    if not quick:
        record(
            "gran_tabla",
            "table_512x512",
            lambda: bt.render_table_window(1, 1, 512, 512, "godel", "one_step", 1, "l0"),
            n_rounds=r_heavy,
            items=512 * 512,
            extra={"as_bytes_supported": has_as_bytes},
        )
    if has_as_bytes:
        record(
            "gran_tabla",
            "table_256x256_bytes",
            lambda: bt.render_table_window(
                1, 1, 256, 256, "godel", "one_step", 1, "l0", as_bytes=True
            ),
            n_rounds=r_med,
            items=256 * 256,
        )
        if not quick:
            record(
                "gran_tabla",
                "table_512x512_bytes",
                lambda: bt.render_table_window(
                    1, 1, 512, 512, "godel", "one_step", 1, "l0", as_bytes=True
                ),
                n_rounds=r_heavy,
                items=512 * 512,
            )

    # 5. PrimeAtlas + MITM depth 1/2/3 & batch
    atlas_n = 2000 if quick else 10_000
    record(
        "prime_mitm",
        f"prime_atlas_{atlas_n}",
        lambda: bt.build_prime_atlas(1, atlas_n, "l0"),
        n_rounds=r_med,
        items=atlas_n,
    )
    record(
        "prime_mitm",
        "mitm_depth1",
        lambda: bt.inverse_search_primes([([3, 4], [0, 7])], 1, atlas_n, "l0", 1),
        n_rounds=r_med,
    )
    record(
        "prime_mitm",
        "mitm_depth2",
        lambda: bt.inverse_search_primes([([3, 4, 5], [0, 0, 12])], 1, atlas_n, "l0", 2),
        n_rounds=r_med,
    )
    record(
        "prime_mitm",
        "mitm_depth3",
        lambda: bt.inverse_search_primes([([2, 3, 5, 7], [11, 13, 17, 19])], 1, atlas_n, "l0", 3),
        n_rounds=r_heavy,
    )
    batch_queries = [
        [([3, 4], [0, 7])],
        [([5, 2], [0, 7])],
        [([1, 2, 3], [0, 2, 4])],
        [([4, 1, 2], [0, 5, 2])],
        [([3, 4, 5], [0, 0, 12])],
        [([2, 2, 2], [0, 4, 2])],
        [([6, 3], [3, 0])],
        [([7, 5], [2, 0])],
    ]
    record(
        "prime_mitm",
        "mitm_batch_8",
        lambda: bt.inverse_search_primes_batch(batch_queries, 1, atlas_n, "l0", 2),
        n_rounds=r_med,
        items=len(batch_queries),
    )

    # 6. SIMD Census & Frontier Hunting
    census_n = 25_000 if quick else 100_000
    record(
        "frontier",
        f"simd_census_l0_{census_n}",
        lambda: bt.simd_census_l0(1 << 28, census_n, threads=None, collect_frontier=False),
        n_rounds=r_med,
        items=census_n,
    )
    hunt_n = 5000 if quick else 20_000
    record(
        "frontier",
        f"hunt_frontier_batch_{hunt_n}",
        lambda: bt.hunt_frontier_batch(1 << 20, hunt_n),
        n_rounds=r_heavy,
        items=hunt_n,
    )
    prime_n = 10_000 if quick else 50_000
    pf_res = record(
        "frontier",
        f"hunt_prime_frontier_{prime_n}_28b",
        lambda: bt.hunt_prime_frontier(1 << 28, prime_n, prove_primes=False),
        n_rounds=r_heavy,
        items=prime_n,
    )
    rows[-1]["irreducible_primes"] = int(pf_res["irreducible_primes"])
    rows[-1]["native_pids_per_sec"] = round(float(pf_res["pids_per_sec"]), 1)

    return rows


# ============================================================================
# Isolated Subprocess Real Memory Tests
# ============================================================================


def _run_memory_worker(case_name: str, *, quick: bool = False) -> dict[str, Any]:
    import blind_tipl as bt

    l0 = bt.Limits(max_depth=0)
    gc.collect()
    before = get_process_memory_bytes()
    t0 = time.perf_counter()
    note = ""
    retained: Any = None

    if case_name == "pool_50k_unbounded":
        n = 10_000 if quick else 50_000
        pool = bt.Pool(max_ram_bytes=0)
        for pid in range(1, n + 1):
            pool.analyze(pid, limits=l0)
        retained = pool
        stats = pool.stats()
        note = f"n={n} tracked_bytes={stats.get('tracked_bytes')} evictions={stats.get('evictions')}"
    elif case_name == "pool_50k_cap_4mb":
        n = 10_000 if quick else 50_000
        pool = bt.Pool(max_ram_bytes=4 * 1024 * 1024)
        for pid in range(1, n + 1):
            pool.analyze(pid, limits=l0)
        retained = pool
        stats = pool.stats()
        note = f"n={n} tracked_bytes={stats.get('tracked_bytes')} evictions={stats.get('evictions')}"
    elif case_name == "table_512x512":
        side = 256 if quick else 512
        kwargs: dict[str, Any] = {}
        if _supports_table_as_bytes(bt):
            kwargs["as_bytes"] = True
        retained = bt.render_table_window(1, 1, side, side, "godel", "one_step", 1, "l0", **kwargs)
        note = f"side={side}x{side} as_bytes={kwargs.get('as_bytes', False)}"
    elif case_name == "prime_atlas_100k":
        n = 20_000 if quick else 100_000
        retained = bt.build_prime_atlas(1, n, "l0")
        note = f"count={n} entries={retained.get('entry_count')}"
    elif case_name == "mitm_d3_miss_4v":
        n = 2000 if quick else 10_000
        retained = bt.inverse_search_primes(
            [([2, 3, 5, 7], [11, 13, 17, 19])], 1, n, "l0", max_compose_depth=3
        )
        note = f"count={n} found={retained.get('found')}"
    elif case_name == "simd_census_1m":
        n = 200_000 if quick else 1_000_000
        retained = bt.simd_census_l0(1 << 28, n, threads=None, collect_frontier=False)
        note = f"count={n} ztc={retained.get('zero_test_count')}"
    else:
        raise ValueError(f"unknown memory case: {case_name}")

    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    after = get_process_memory_bytes()
    _ = retained  # keep alive until after measurement
    return {
        "case": case_name,
        "backend": "pyo3" if bt._core_mod is not None else "ctypes",
        "elapsed_ms": elapsed_ms,
        "baseline_rss_mb": round(before["rss_bytes"] / (1024 * 1024), 2),
        "after_rss_mb": round(after["rss_bytes"] / (1024 * 1024), 2),
        "delta_rss_mb": round((after["rss_bytes"] - before["rss_bytes"]) / (1024 * 1024), 2),
        "peak_rss_mb": round(after["peak_rss_bytes"] / (1024 * 1024), 2),
        "private_mb": round(after["private_bytes"] / (1024 * 1024), 2),
        "note": note,
    }


def _spawn_memory_case(case_name: str, backend: str, *, quick: bool) -> dict[str, Any]:
    env = os.environ.copy()
    env["BLIND_FORCE_CTYPES"] = "1" if backend == "ctypes" else "0"
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "--_mem-worker", case_name]
    if quick:
        cmd.append("--quick")
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"memory worker {case_name} ({backend}) failed:\n{proc.stderr or proc.stdout}"
        )
    return json.loads(proc.stdout.strip().splitlines()[-1])


def _run_single_backend(
    backend: str,
    *,
    rounds: int,
    quick: bool,
    skip_memory: bool,
) -> dict[str, Any]:
    os.environ["BLIND_FORCE_CTYPES"] = "1" if backend == "ctypes" else "0"
    import blind_tipl as bt

    actual = "pyo3" if bt._core_mod is not None else "ctypes"
    if backend == "pyo3" and actual != "pyo3":
        raise RuntimeError("Requested `--backend pyo3`, but `blind_tipl._core` is unavailable.")

    speed_rows = run_speed_suite(bt, rounds=rounds, quick=quick)
    mem_rows: list[dict[str, Any]] = []
    if not skip_memory:
        for case_name in MEMORY_CASES:
            mem_rows.append(_spawn_memory_case(case_name, actual, quick=quick))

    return {
        "backend": actual,
        "version": bt.__version__,
        "platform": platform.platform(),
        "python": platform.python_version(),
        "quick": quick,
        "speed": speed_rows,
        "memory": mem_rows,
    }


def _spawn_backend_worker(
    backend: str, *, rounds: int, quick: bool, skip_memory: bool
) -> dict[str, Any]:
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
    if skip_memory:
        cmd.append("--skip-memory")
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"backend worker {backend} failed:\n{proc.stderr or proc.stdout}")
    return json.loads(proc.stdout.strip().splitlines()[-1])


def _print_report(report: dict[str, Any]) -> None:
    for res in report["results"]:
        print(f"\n=== Blind {res['version']} Native Benchmark [{res['backend']}] ===")
        print(f"{'Group':<14} {'Case':<34} {'p50 (us)':>12} {'p95 (us)':>12} {'Throughput':>16}")
        print("-" * 92)
        for row in res["speed"]:
            tp = f"{row['items_per_sec']:,.0f}/s" if "items_per_sec" in row else "-"
            print(
                f"{row['group']:<14} {row['case']:<34} "
                f"{row['p50_us']:>12.2f} {row['p95_us']:>12.2f} {tp:>16}"
            )
        if res["memory"]:
            print(
                f"\n{'Memory Case':<24} {'Time(ms)':>10} {'DeltaMB':>9} "
                f"{'PeakMB':>9} {'PrivMB':>9}  Note"
            )
            print("-" * 92)
            for m in res["memory"]:
                print(
                    f"{m['case']:<24} {m['elapsed_ms']:>10.1f} {m['delta_rss_mb']:>9.2f} "
                    f"{m['peak_rss_mb']:>9.2f} {m['private_mb']:>9.2f}  {m['note']}"
                )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Blind v2.2.0 native speed & memory suite.")
    parser.add_argument(
        "--backend",
        choices=("pyo3", "ctypes", "both"),
        default="pyo3",
        help="Native backend to benchmark (default: pyo3).",
    )
    parser.add_argument("--rounds", type=int, default=7, help="Measured rounds per KPI.")
    parser.add_argument("--quick", action="store_true", help="Reduced-size smoke run.")
    parser.add_argument("--skip-memory", action="store_true", help="Skip subprocess memory tests.")
    parser.add_argument("--json", dest="json_path", type=str, default=None, help="Write JSON file.")
    parser.add_argument("--_mem-worker", dest="mem_worker", type=str, default=None)
    parser.add_argument("--_backend-worker", dest="backend_worker", type=str, default=None)
    args = parser.parse_args(argv)

    if args.mem_worker is not None:
        print(json.dumps(_run_memory_worker(args.mem_worker, quick=args.quick)))
        return 0

    if args.backend_worker is not None:
        res = _run_single_backend(
            args.backend_worker,
            rounds=args.rounds,
            quick=args.quick,
            skip_memory=args.skip_memory,
        )
        print(json.dumps(res))
        return 0

    backends = ("pyo3", "ctypes") if args.backend == "both" else (args.backend,)
    results = [
        _spawn_backend_worker(
            b, rounds=args.rounds, quick=args.quick, skip_memory=args.skip_memory
        )
        for b in backends
    ]
    report = {"suite": "native_v220_suite", "results": results}
    _print_report(report)
    if args.json_path:
        out_path = Path(args.json_path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote JSON report to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
