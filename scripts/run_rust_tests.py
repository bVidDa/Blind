"""Parallel LPT runner for all Cargo workspace test binaries."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent

# Priority rank (lower = scheduled earlier) based on measured runtime of workspace test binaries.
LPT_PRIORITY: dict[tuple[str, str], int] = {
    ("blind-core", "suite"): 0,
    ("blind-circuit", "blind-circuit"): 1,
    ("blind-circuit", "blind_circuit"): 1,
    ("blind-circuit", "suite"): 2,
    ("blind-core", "blind-core"): 3,
    ("blind-core", "blind_core"): 3,
    ("blind-bb", "bb_lean4"): 4,
    ("blind-store", "suite"): 5,
    ("blind-table", "suite"): 6,
    ("blind-cli", "suite"): 7,
    ("blind-ir", "suite"): 8,
    ("blind-its", "suite"): 9,
    ("blind-ehrhart", "suite"): 10,
}

SUMMARY_RE = re.compile(
    r"test result:\s+(\w+)\.\s+(\d+)\s+passed;\s+(\d+)\s+failed;\s+(\d+)\s+ignored;"
)


@dataclass(frozen=True)
class TestBinary:
    package: str
    target: str
    kind: str
    exe: Path
    manifest_dir: Path


@dataclass
class RunResult:
    binary: TestBinary
    returncode: int
    elapsed_s: float
    passed: int
    failed: int
    ignored: int
    stdout: str
    stderr: str


def default_jobs() -> int:
    return min(6, max(2, (os.cpu_count() or 4) // 2))


def package_name_from_id(pkg_id: str, manifest_path: str) -> str:
    if manifest_path:
        parent = Path(manifest_path).parent.name
        if parent:
            return parent
    if "#" in pkg_id:
        return pkg_id.split("#", 1)[0].rstrip("/").rsplit("/", 1)[-1]
    return pkg_id.split(" ", 1)[0]


def build_test_binaries(profile: str) -> tuple[list[TestBinary], float]:
    cmd = [
        "cargo",
        "test",
        "--profile",
        profile,
        "--workspace",
        "--no-run",
        "--message-format=json",
    ]
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    build_s = time.perf_counter() - t0
    if proc.returncode != 0:
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        for line in proc.stdout.splitlines():
            try:
                msg = json.loads(line)
            except json.JSONDecodeError:
                continue
            rendered = (msg.get("message") or {}).get("rendered")
            if rendered:
                sys.stderr.write(rendered)
        sys.exit(proc.returncode)

    seen: set[Path] = set()
    binaries: list[TestBinary] = []
    for line in proc.stdout.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") != "compiler-artifact" or not (msg.get("profile") or {}).get("test"):
            continue
        exe_str = msg.get("executable")
        if not exe_str:
            continue
        exe = Path(exe_str)
        if exe in seen:
            continue
        seen.add(exe)
        manifest = msg.get("manifest_path") or ""
        pkg = package_name_from_id(msg.get("package_id", ""), manifest)
        target_info = msg.get("target") or {}
        target = target_info.get("name") or exe.stem
        kinds = target_info.get("kind") or ["test"]
        manifest_dir = Path(manifest).parent if manifest else REPO_ROOT
        binaries.append(TestBinary(pkg, target, kinds[0], exe, manifest_dir))

    binaries.sort(
        key=lambda b: (
            LPT_PRIORITY.get((b.package, b.target), 100),
            0 if b.kind == "test" else 1,
            b.package,
            b.target,
        )
    )
    return binaries, build_s


def run_one(binary: TestBinary, test_args: list[str]) -> RunResult:
    env = os.environ.copy()
    env["CARGO_MANIFEST_DIR"] = str(binary.manifest_dir)
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(binary.exe), *test_args],
        cwd=binary.manifest_dir,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    elapsed_s = time.perf_counter() - t0
    passed = failed = ignored = 0
    for m in SUMMARY_RE.finditer(proc.stdout):
        passed += int(m.group(2))
        failed += int(m.group(3))
        ignored += int(m.group(4))
    return RunResult(
        binary, proc.returncode, elapsed_s, passed, failed, ignored, proc.stdout, proc.stderr
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Parallel LPT Rust workspace test runner.")
    parser.add_argument("--profile", default="release-fast", help="Cargo profile (default: release-fast).")
    parser.add_argument("--jobs", type=int, default=default_jobs(), help="Concurrent test binaries.")
    parser.add_argument("--filter", default=None, help="Optional package/target substring filter.")
    parser.add_argument("--test-arg", action="append", default=[], help="Extra arg for each test binary.")
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)

    t_total = time.perf_counter()
    binaries, build_s = build_test_binaries(args.profile)
    if args.filter:
        needle = args.filter.lower()
        binaries = [b for b in binaries if needle in b.package.lower() or needle in b.target.lower()]
    if not binaries:
        print("No test binaries matched.", file=sys.stderr)
        return 1

    jobs = max(1, min(args.jobs, len(binaries)))
    print(
        f"Built {len(binaries)} test binaries (--profile {args.profile}) in {build_s:.2f}s; "
        f"running with --jobs {jobs}...",
        flush=True,
    )

    t_exec = time.perf_counter()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = [f.result() for f in as_completed(pool.submit(run_one, b, args.test_arg) for b in binaries)]
    exec_s = time.perf_counter() - t_exec
    total_s = time.perf_counter() - t_total

    results.sort(key=lambda r: (-r.elapsed_s, r.binary.package, r.binary.target))
    print(f"\n{'Package':<18} {'Target':<20} {'Kind':<6} {'Pass':>6} {'Fail':>5} {'Ign':>5} {'Time(s)':>8}  Status")
    print("-" * 80)
    tot_pass = tot_fail = tot_ign = 0
    failures: list[RunResult] = []
    for r in results:
        tot_pass += r.passed
        tot_fail += r.failed
        tot_ign += r.ignored
        status = "OK" if r.returncode == 0 else f"FAIL({r.returncode})"
        if r.returncode != 0:
            failures.append(r)
        print(
            f"{r.binary.package:<18} {r.binary.target:<20} {r.binary.kind:<6} "
            f"{r.passed:>6} {r.failed:>5} {r.ignored:>5} {r.elapsed_s:>8.2f}  {status}"
        )
    print("-" * 80)
    print(
        f"TOTAL ({len(results)} binaries): {tot_pass} passed, {tot_fail} failed, {tot_ign} ignored | "
        f"build={build_s:.2f}s exec={exec_s:.2f}s wall={total_s:.2f}s"
    )
    for fail in failures:
        print(f"\n=== FAILURE: {fail.binary.package}::{fail.binary.target} (exit {fail.returncode}) ===", file=sys.stderr)
        sys.stderr.write(fail.stdout)
        sys.stderr.write(fail.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
