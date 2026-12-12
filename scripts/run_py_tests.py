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


@dataclass(frozen=True)
class ModuleResult:
    module: str
    backend: str
    passed: bool
    test_count: int
    elapsed_s: float
    output: str


def _run_module(module: str, backend: str) -> ModuleResult:
    env = os.environ.copy()
    py_path = f"{REPO_ROOT / 'python'}{os.pathsep}{REPO_ROOT}"
    env["PYTHONPATH"] = py_path
    dll = REPO_ROOT / "target" / "release" / "blind_ffi.dll"
    if dll.is_file():
        env.setdefault("BLIND_LIB", str(dll))
    if backend == "ctypes":
        env["BLIND_FORCE_CTYPES"] = "1"
    else:
        env.pop("BLIND_FORCE_CTYPES", None)

    t0 = time.perf_counter()
    proc = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", f"tests.{module}"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    dt = time.perf_counter() - t0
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
    )


def _run_backend(modules: list[str], backend: str, jobs: int) -> tuple[bool, int, float, list[ModuleResult]]:
    t0 = time.perf_counter()
    results: list[ModuleResult] = []
    workers = max(1, min(jobs, len(modules)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(_run_module, mod, backend) for mod in modules]
        for fut in as_completed(futs):
            results.append(fut.result())
    wall = time.perf_counter() - t0
    results.sort(key=lambda r: r.elapsed_s, reverse=True)
    ok = all(r.passed for r in results)
    total_tests = sum(r.test_count for r in results)

    print(f"=== Python tests ({backend}, workers={workers}) ===")
    print(f"  Result: {'OK' if ok else 'FAIL'} | {total_tests} tests across {len(modules)} modules in {wall:.2f}s")
    for r in results[:5]:
        tag = "OK" if r.passed else "FAIL"
        print(f"    {r.elapsed_s:6.2f}s  [{tag}] tests.{r.module} ({r.test_count} tests)")
    for r in results:
        if not r.passed:
            print(f"\n--- FAILURE: tests.{r.module} ({backend}) ---\n{r.output}\n")
    return ok, total_tests, wall, results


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
    all_ok = True
    t_all = time.perf_counter()
    for backend in backends:
        ok, _, _, _ = _run_backend(modules, backend, args.jobs)
        all_ok &= ok
    if len(backends) > 1:
        print(f"Total wall ({'+'.join(backends)}): {time.perf_counter() - t_all:.2f}s")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
