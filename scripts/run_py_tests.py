"""Parallel per-module Python unittest runner for Blind (zero external dependencies).

Runs each `tests/test_*.py` module in its own isolated subprocess across a worker pool,
supporting `--backend pyo3|ctypes|both` and printing a per-module timing breakdown.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REPO_ROOT = Path(__file__).resolve().parents[1]
TESTS_DIR = REPO_ROOT / "tests"
_RAN_RE = re.compile(r"Ran (\d+) tests? in ")
_LPT_WEIGHTS: dict[str, int] = {
    "test_circuit_mcm_and_k2": 100,
    "test_gf2_cmm_and_k3": 80,
    "test_its_verification": 60,
    "test_seq_and_bb_bridge": 45,
    "test_circuit_bindings": 40,
    "test_qdq_and_skolem": 35,
    "test_petri_and_slicing": 25,
    "test_hier_and_hankel": 20,
}


@dataclass(frozen=True)
class ModuleResult:
    module: str
    backend: str
    passed: bool
    test_count: int
    elapsed_s: float
    output: str
    start_t: float = 0.0
    end_t: float = 0.0


def _shared_lib_name() -> str:
    if sys.platform == "win32":
        return "blind_ffi.dll"
    if sys.platform == "darwin":
        return "libblind_ffi.dylib"
    return "libblind_ffi.so"


def _resolve_blind_lib() -> Path | None:
    lib_name = _shared_lib_name()
    built = [
        REPO_ROOT / "target" / "release-fast" / lib_name,
        REPO_ROOT / "target" / "release" / lib_name,
    ]
    existing = [cand for cand in built if cand.is_file()]
    if existing:
        return max(existing, key=lambda p: p.stat().st_mtime_ns)
    bundled = REPO_ROOT / "python" / "blind_tipl" / lib_name
    if bundled.is_file():
        return bundled
    return None


def _run_module(module: str, backend: str, *, run_both: bool = False) -> ModuleResult:
    env = os.environ.copy()
    py_path = f"{REPO_ROOT / 'python'}{os.pathsep}{REPO_ROOT}"
    env["PYTHONPATH"] = py_path
    if not env.get("BLIND_LIB"):
        dll = _resolve_blind_lib()
        if dll is not None:
            env["BLIND_LIB"] = str(dll)
    if backend == "ctypes":
        env["BLIND_FORCE_CTYPES"] = "1"
    else:
        env.pop("BLIND_FORCE_CTYPES", None)
    if run_both:
        env["BLIND_RUN_BOTH_BACKENDS"] = "1"
    else:
        env.pop("BLIND_RUN_BOTH_BACKENDS", None)

    t0 = time.perf_counter()
    proc = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", f"tests.{module}"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    t1 = time.perf_counter()
    dt = t1 - t0
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    m = _RAN_RE.search(combined)
    count = int(m.group(1)) if m else 0
    return ModuleResult(
        module=module,
        backend=backend,
        passed=(proc.returncode == 0),
        test_count=count,
        elapsed_s=dt,
        output=combined,
        start_t=t0,
        end_t=t1,
    )


def _print_backend_report(
    backend: str,
    modules_count: int,
    workers: int,
    results: list[ModuleResult],
) -> bool:
    results.sort(key=lambda r: r.elapsed_s, reverse=True)
    ok = all(r.passed for r in results)
    total_tests = sum(r.test_count for r in results)
    wall = (max(r.end_t for r in results) - min(r.start_t for r in results)) if results else 0.0

    print(f"=== Python tests ({backend}, workers={workers}) ===")
    print(f"  Result: {'OK' if ok else 'FAIL'} | {total_tests} tests across {modules_count} modules in {wall:.2f}s")
    for r in results[:5]:
        tag = "OK" if r.passed else "FAIL"
        print(f"    {r.elapsed_s:6.2f}s  [{tag}] tests.{r.module} ({r.test_count} tests)")
    for r in results:
        if not r.passed:
            print(f"\n--- FAILURE: tests.{r.module} ({backend}) ---\n{r.output}\n")
    return ok


def _run_pool(modules: list[str], backends: tuple[str, ...], jobs: int) -> tuple[bool, float]:
    run_both = len(backends) > 1
    tasks = [(m, b) for m in modules for b in backends]
    tasks.sort(key=lambda item: (-_LPT_WEIGHTS.get(item[0], 0), 0 if item[1] == "pyo3" else 1, item[0]))
    workers = max(1, min(jobs, len(tasks)))

    t_all = time.perf_counter()
    by_backend: dict[str, list[ModuleResult]] = {b: [] for b in backends}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_run_module, mod, backend, run_both=run_both) for mod, backend in tasks]
        for fut in as_completed(futs):
            res = fut.result()
            by_backend[res.backend].append(res)
    total_wall = time.perf_counter() - t_all

    all_ok = True
    for backend in backends:
        all_ok &= _print_backend_report(backend, len(modules), workers, by_backend[backend])
    return all_ok, total_wall


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Blind Python test modules in parallel.")
    parser.add_argument(
        "--backend",
        choices=("pyo3", "ctypes", "both"),
        default="pyo3",
        help="Backend(s) to verify (default: pyo3).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(8, max(2, os.cpu_count() or 4)),
        help="Parallel module worker count (default: min(8, cpu_count)).",
    )
    parser.add_argument(
        "--filter",
        default="",
        help="Optional substring filter on test module names.",
    )
    args = parser.parse_args(argv)

    modules = sorted(p.stem for p in TESTS_DIR.glob("test_*.py"))
    if args.filter:
        modules = [m for m in modules if args.filter in m]
    if not modules:
        print("No matching test modules found.", file=sys.stderr)
        return 1

    backends = ("pyo3", "ctypes") if args.backend == "both" else (args.backend,)
    all_ok, total_wall = _run_pool(modules, backends, args.jobs)
    if len(backends) > 1:
        print(f"Total wall ({'+'.join(backends)}): {total_wall:.2f}s")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
