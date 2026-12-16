"""Live real-kernel Lean 4 verifier across ALL Blind proof families (110 certificates).

Discovers `lean` on PATH, generates Lean 4
certificates spanning every flat, hierarchical, compositional ITS, MultiLocIts, FlattenedL1,
HierarchicalMultiLocIts, parametric, Comparator-split, Petri, NondetIts, BlindUniversal,
BlindCircuit, BlindQdq, BlindBB, PrimeFrontier 28b-30b, ConeRouterLock (Axiom 17),
BackwardBasinSaturation (Axiom 18), HierPast InfiniteRay/FiniteExact, and BB bridge family,
audits ZERO `axiom`/`sorry`/`admit`/Mathlib/`native_decide`, runs the real Lean 4 kernel in
a temporary directory, prints a summary table, and exits 0 iff 100% PASS (`>= 110/110`).
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = Path(__file__).resolve().parent
PYTHON_DIR = REPO_ROOT / "python"
for _p in (str(PYTHON_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_tipl as ba  # noqa: E402
from blind_tipl import Limits, prove_never  # noqa: E402
from lean4_corpus import (  # noqa: E402
    build_external_domain_cases,
    build_flat_and_hier_cases,
    build_its_and_multiloc_cases,
)

L0 = Limits(max_depth=0)
FORBIDDEN_TOKENS = (
    "axiom ",
    "\naxiom",
    "sorry",
    "admit",
    "import Mathlib",
    "native_decide",
    "unsafe ",
    "implemented_by",
)
SPEC_FORBIDDEN_TACTICS = ("theorem ", ":= by", "omega", "decide", "induction ")


@dataclass(frozen=True)
class LeanCertCase:
    name: str
    family: str
    lean_src: str
    spec_src: str | None = None
    quick: bool = False


@dataclass(frozen=True)
class LeanVerifyResult:
    name: str
    family: str
    passed: bool
    elapsed_ms: float
    lines: int
    error: str = ""


def find_lean_executable() -> Path | None:
    """Locate the Lean executable on PATH or under `~/.elan/bin`."""
    on_path = shutil.which("lean")
    if on_path:
        return Path(on_path)
    cand = Path.home() / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return cand if cand.is_file() else None


def _remap_init(order: dict[int, int], orig: list[int]) -> list[int]:
    out = [0] * len(order)
    for orig_v, canon_v in order.items():
        out[canon_v] = orig[orig_v]
    return out


def _audit_lean_source(src: str, *, is_spec: bool = False) -> str | None:
    for lineno, raw in enumerate(src.splitlines(), start=1):
        code = raw.split("--", 1)[0]
        for tok in FORBIDDEN_TOKENS:
            if tok.strip() and tok in code:
                return f"forbidden token {tok!r} on line {lineno}"
        if is_spec:
            for tac in SPEC_FORBIDDEN_TACTICS:
                if tac in code:
                    return f"proof tactic {tac!r} in spec on line {lineno}"
    return None


def _prove_flat_case(
    name: str,
    family: str,
    pid: int,
    init: list[int],
    sv: int,
    *,
    limits: Limits | None = L0,
    parametric: bool = False,
    split_spec: bool = False,
    quick: bool = False,
) -> LeanCertCase:
    res = prove_never(
        pid,
        init,
        sv,
        limits=limits,
        lean4=True,
        parametric=parametric,
        split_spec=split_spec,
    )
    if res is None or not res.get("lean4"):
        raise RuntimeError(f"prove_never returned no Lean 4 proof for {name} (PID {pid})")
    if split_spec:
        spec_src = res.get("lean4_spec")
        proof_src = res.get("lean4_proof")
        if not spec_src or not proof_src:
            raise RuntimeError(f"missing split_spec bundle for {name}")
        return LeanCertCase(
            name=name,
            family=family,
            lean_src=spec_src + "\n\n" + proof_src,
            spec_src=spec_src,
            quick=quick,
        )
    return LeanCertCase(name=name, family=family, lean_src=res["lean4"], quick=quick)


def _encode_and_prove(
    name: str,
    family: str,
    tree: tuple[Any, ...],
    orig_init: list[int],
    orig_sv: int,
    *,
    limits: Limits | None = L0,
    parametric: bool = False,
    split_spec: bool = False,
    quick: bool = False,
) -> LeanCertCase:
    pid, order = ba.encode(tree, limits=limits)
    init = _remap_init(order, orig_init)
    sv = order[orig_sv]
    return _prove_flat_case(
        name,
        family,
        pid,
        init,
        sv,
        limits=limits,
        parametric=parametric,
        split_spec=split_spec,
        quick=quick,
    )


def build_certificate_corpus(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 110 Lean 4 formal certificates (or 18 fast representative certs when `quick=True`)."""
    cases: list[LeanCertCase] = []
    cases.extend(build_flat_and_hier_cases(LeanCertCase, _prove_flat_case, _encode_and_prove, quick=quick))
    cases.extend(build_its_and_multiloc_cases(LeanCertCase, _prove_flat_case, _encode_and_prove, quick=quick))
    cases.extend(build_external_domain_cases(LeanCertCase, quick=quick))
    return cases


def verify_case_in_lean4(lean_bin: Path, tmp_dir: Path, case: LeanCertCase) -> LeanVerifyResult:
    """Audit tokens and type-check a single certificate in the real Lean 4 kernel."""
    t0 = time.perf_counter()
    lines = case.lean_src.count("\n") + 1

    if case.spec_src is not None:
        audit_spec = _audit_lean_source(case.spec_src, is_spec=True)
        if audit_spec is not None:
            return LeanVerifyResult(
                case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, audit_spec
            )
    audit_err = _audit_lean_source(case.lean_src, is_spec=False)
    if audit_err is not None:
        return LeanVerifyResult(
            case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, audit_err
        )

    files_to_check: list[tuple[str, str]] = []
    if case.spec_src is not None:
        files_to_check.append((f"{case.name}_spec.lean", case.spec_src))
    files_to_check.append((f"{case.name}.lean", case.lean_src))

    for fname, content in files_to_check:
        fpath = tmp_dir / fname
        fpath.write_text(content, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_bin), str(fpath)],
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        if proc.returncode != 0:
            err_msg = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
            return LeanVerifyResult(
                case.name,
                case.family,
                False,
                (time.perf_counter() - t0) * 1000.0,
                lines,
                err_msg[:400],
            )

    return LeanVerifyResult(
        case.name, case.family, True, (time.perf_counter() - t0) * 1000.0, lines
    )


def _default_jobs() -> int:
    return min(12, max(4, os.cpu_count() or 8))


def run_verification(
    *,
    quick: bool = False,
    jobs: int | None = None,
    limit: int | None = None,
    verbose: bool = True,
) -> tuple[list[LeanVerifyResult], str]:
    """Run real-kernel Lean 4 verification across the Blind certificate corpus."""
    lean_bin = find_lean_executable()
    if lean_bin is None:
        raise FileNotFoundError("Lean 4.37.0 executable not found on PATH")
    ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, encoding="utf-8")
    if ver_proc.returncode or not ver_proc.stdout.strip():
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr.strip() or ver_proc.returncode}")
    lean_version = ver_proc.stdout.strip().splitlines()[0]

    cases = build_certificate_corpus(quick=quick)
    if limit is not None and limit > 0:
        cases = cases[:limit]
    eff_jobs = _default_jobs() if jobs is None else jobs
    wall_t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="blind_lean4_") as td:
        tmp_dir = Path(td)
        max_workers = max(1, min(eff_jobs, len(cases)))
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            results = list(pool.map(lambda c: verify_case_in_lean4(lean_bin, tmp_dir, c), cases))
    wall_s = time.perf_counter() - wall_t0

    if verbose:
        print(f"Lean 4 kernel: {lean_version} ({lean_bin}) | workers={max_workers}")
        print(f"{'Certificate':<36} {'Family':<34} {'Lines':>6} {'Time(ms)':>9}  Status")
        print("-" * 98)
        for r in results:
            status = "PASS" if r.passed else f"FAIL: {r.error}"
            print(f"{r.name:<36} {r.family:<34} {r.lines:>6} {r.elapsed_ms:>9.1f}  {status}")
        passed = sum(1 for r in results if r.passed)
        total_ms = sum(r.elapsed_ms for r in results)
        print("-" * 98)
        print(
            f"Summary: {passed}/{len(results)} PASS "
            f"(wall {wall_s:.2f}s, cumulative kernel time {total_ms:.1f} ms)"
        )
    return results, lean_version


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Blind Lean 4 certificates in real Lean 4 kernel.")
    parser.add_argument("--quick", action="store_true", help="Run representative fast subset (18 certs).")
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel Lean 4 worker count (default: min(12, cpu_count)).",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Optional cap on number of certificates to check (useful for CLI smoke tests).",
    )
    args = parser.parse_args(argv)

    try:
        results, _ = run_verification(quick=args.quick, jobs=args.jobs, limit=args.limit, verbose=True)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    passed = sum(1 for r in results if r.passed)
    min_required = 1 if args.quick else 110
    if passed == len(results) and passed >= min_required:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
