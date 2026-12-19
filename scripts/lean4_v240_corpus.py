"""Unified live Lean 4.37.0 kernel verification corpus for Blind v2.4.0 (>= 132/132 theorems).

Verifies EVERY certificate against a real `lean` / `lean.exe` binary (auto-detected on PATH or
under `~/.elan/bin`) and audits EVERY `.lean` file for ZERO `axiom`, `sorry`, `admit`,
`import Mathlib`, `native_decide`, `unsafe`, or `implemented_by`:

1. Reuses all 87 base Blind certificates via `verify_lean4_kernel.build_certificate_corpus`
   (consolidated under `scripts/lean4_corpus/`).
2. Wave 69 `L1 -> L0` Equivalence (`13+` live proofs via `bt.reduce_l1_to_l0(..., lean4=True)`
   covering `DeadCallElim`, `IdempotentPreGuard`, and `StutteringFlatten`, incl. `PID 260675` & `81595`).
3. Wave 70 Hierarchical Axiom 18 (`3+` live proofs via `bt.hier_backward_basin_prove(..., lean4=True)`
   covering both `StutteringFlatBasin` and `DirectCallPreservingBasin`).
4. Wave 71 Parametric Global `PhaseAtlas` (`11+` live proofs via `bt.build_phase_atlas(..., lean4=True)`
   across `PID 2, 8, 6399, 7303, 7627, 2402, 1771, 28, 38, 1223239`).
5. Wave 74 `UniversalCTS L0` (`785`-bit full machine proof via `bt.build_universal_cts_l0(lean4=True)`),
   verifying the complete standalone module and counting its `>= 18` named core/gadget theorems inside
   `namespace BlindUniversalCTS`.

Usage:
    python scripts/lean4_v240_corpus.py
    python scripts/lean4_v240_corpus.py --quick
    python scripts/lean4_v240_corpus.py --json out/lean4_v240_corpus.json
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from dataclasses import asdict
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = Path(__file__).resolve().parent
PYTHON_DIR = REPO_ROOT / "python"
for _p in (str(PYTHON_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_tipl as bt  # noqa: E402
from lean4_corpus import (  # noqa: E402
    build_w69_l1_reduce_cases as _build_w69_l1_reduce_cases,
    build_w70_hier_basin_cases as _build_w70_hier_basin_cases,
    build_w71_phase_atlas_cases as _build_w71_phase_atlas_cases,
    build_w74_universal_cts_case as _build_w74_universal_cts_case,
    count_named_theorems,
)
from verify_lean4_kernel import (  # noqa: E402
    LeanCertCase,
    build_certificate_corpus,
    build_certificate_groups,
    find_lean_executable,
    verify_pipelined_groups,
)

__all__ = [
    "build_v240_corpus",
    "build_w69_l1_reduce_cases",
    "build_w70_hier_basin_cases",
    "build_w71_phase_atlas_cases",
    "build_w74_universal_cts_case",
    "count_named_theorems",
    "main",
    "run_v240_corpus",
]


def build_w69_l1_reduce_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 13+ live Wave 69 `L1 -> L0` reduction proofs spanning all 3 regimes."""
    return _build_w69_l1_reduce_cases(LeanCertCase, quick=quick)


def build_w70_hier_basin_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 3+ live Wave 70 Hierarchical Axiom 18 proofs (Stuttering + DirectCall)."""
    return _build_w70_hier_basin_cases(LeanCertCase, quick=quick)


def build_w71_phase_atlas_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 11+ live Wave 71 parametric global PhaseAtlas proofs."""
    return _build_w71_phase_atlas_cases(LeanCertCase, quick=quick)


def build_w74_universal_cts_case() -> tuple[LeanCertCase, dict[str, Any]]:
    """Generate the Wave 74 785-bit guardless UniversalCTS L0 standalone Lean 4.37.0 proof."""
    return _build_w74_universal_cts_case(LeanCertCase)


def build_v240_corpus(*, quick: bool = False) -> tuple[list[LeanCertCase], dict[str, Any]]:
    """Assemble the complete unified v2.4.0 Lean 4.37.0 corpus."""
    base_cases = build_certificate_corpus(quick=quick)
    v220_count = sum(1 for c in base_cases if c.name.startswith("w68_"))
    w69_cases = build_w69_l1_reduce_cases(quick=quick)
    w70_cases = build_w70_hier_basin_cases(quick=quick)
    w71_cases = build_w71_phase_atlas_cases(quick=quick)
    w74_case, w74_meta = build_w74_universal_cts_case()

    all_cases = [*base_cases, *w69_cases, *w70_cases, *w71_cases, w74_case]
    breakdown = {
        "v220_base_modules": len(base_cases),
        "v220_w68_subset": v220_count,
        "w69_l1_reduce_modules": len(w69_cases),
        "w70_hier_axiom18_modules": len(w70_cases),
        "w71_phase_atlas_modules": len(w71_cases),
        "w74_universal_cts_modules": 1,
        "w74_universal_cts": w74_meta,
    }
    return all_cases, breakdown


def run_v240_corpus(
    *,
    quick: bool = False,
    jobs: int | None = None,
    verbose: bool = True,
) -> dict[str, Any]:
    """Execute the full unified v2.4.0 Lean 4.37.0 corpus against live `lean`."""
    lean_bin = find_lean_executable()
    if lean_bin is None:
        raise FileNotFoundError("Lean 4.37.0 executable not found on PATH or ~/.elan/bin")
    ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, encoding="utf-8")
    if ver_proc.returncode != 0 or not ver_proc.stdout.strip():
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr.strip() or ver_proc.returncode}")
    lean_version = ver_proc.stdout.strip().splitlines()[0]

    eff_jobs = min(16, max(4, os.cpu_count() or 8)) if jobs is None else max(1, jobs)
    w74_meta_box: list[dict[str, Any]] = []

    def _build_w74() -> list[LeanCertCase]:
        case, meta = build_w74_universal_cts_case()
        w74_meta_box.append(meta)
        return [case]

    base_groups = build_certificate_groups(quick=quick)
    # Order generation submission so ultra-fast heavy modules (`w74`, `flat_core`, `nondet_ml`,
    # `w70`, `w71`, `w69`) feed `lean_pool` immediately while slower Rust searches run in parallel.
    # Group indices preserve exact canonical output order (`base` 0..4, `w69` 10, `w70` 11, `w71` 12, `w74` 13).
    groups: list[tuple[int, Callable[[], list[LeanCertCase]]]] = [
        (13, _build_w74),
        base_groups[0],
        base_groups[2],
        (11, lambda: build_w70_hier_basin_cases(quick=quick)),
        (12, lambda: build_w71_phase_atlas_cases(quick=quick)),
        (10, lambda: build_w69_l1_reduce_cases(quick=quick)),
        base_groups[1],
        base_groups[3],
        base_groups[4],
    ]

    wall_t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="blind_lean4_v240_") as td:
        tmp_dir = Path(td)
        results, by_group = verify_pipelined_groups(
            lean_bin, tmp_dir, groups, max_workers=eff_jobs, gen_workers=len(groups)
        )
    wall_s = time.perf_counter() - wall_t0

    base_cases = [c for g_idx, _ in base_groups for c in by_group[g_idx]]
    breakdown = {
        "v220_base_modules": len(base_cases),
        "v220_w68_subset": sum(1 for c in base_cases if c.name.startswith("w68_")),
        "w69_l1_reduce_modules": len(by_group[10]),
        "w70_hier_axiom18_modules": len(by_group[11]),
        "w71_phase_atlas_modules": len(by_group[12]),
        "w74_universal_cts_modules": len(by_group[13]),
        "w74_universal_cts": w74_meta_box[0],
    }
    max_workers = max(1, min(eff_jobs, len(results)))

    passed_modules = sum(1 for r in results if r.passed)
    w74_res = next((r for r in results if r.name == "w74_universal_cts_l0_785b"), None)
    w74_core = int(breakdown["w74_universal_cts"]["named_core_theorems"])
    non_w74_passed = sum(1 for r in results if r.passed and r.name != "w74_universal_cts_l0_785b")
    total_theorems_passed = non_w74_passed + (w74_core if (w74_res and w74_res.passed) else 0)
    total_theorems = (len(results) - 1) + w74_core

    if verbose:
        print(f"Lean 4 kernel: {lean_version} ({lean_bin}) | workers={max_workers}")
        print(f"{'Certificate':<38} {'Family':<34} {'Lines':>6} {'Time(ms)':>9}  Status")
        print("-" * 100)
        for r in results:
            status = "PASS" if r.passed else f"FAIL: {r.error}"
            print(f"{r.name:<38} {r.family:<34} {r.lines:>6} {r.elapsed_ms:>9.1f}  {status}")
        total_ms = sum(r.elapsed_ms for r in results)
        axioms_checked = sum(r.theorems_checked for r in results)
        print("-" * 100)
        print(
            f"Modules: {passed_modules}/{len(results)} PASS | "
            f"Theorems: {total_theorems_passed}/{total_theorems} PASS "
            f"(incl. {w74_core} core/gadget theorems in BlindUniversalCTS 785b, "
            f"{axioms_checked} public theorems `#print axioms` clean) | "
            f"wall {wall_s:.2f}s (kernel {total_ms:.1f} ms)"
        )

    return {
        "suite": "lean4_v240_corpus",
        "version": getattr(bt, "__version__", "2.4.0"),
        "lean_version": lean_version,
        "lean_bin": str(lean_bin),
        "quick": quick,
        "modules_total": len(results),
        "modules_passed": passed_modules,
        "theorems_total": total_theorems,
        "theorems_passed": total_theorems_passed,
        "wall_seconds": round(wall_s, 3),
        "breakdown": breakdown,
        "results": [asdict(r) for r in results],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Unified Blind v2.4.0 live Lean 4.37.0 corpus.")
    parser.add_argument("--quick", action="store_true", help="Run fast representative subset.")
    parser.add_argument("--jobs", type=int, default=None, help="Parallel Lean 4 worker count.")
    parser.add_argument("--json", dest="json_path", type=str, default=None, help="Write JSON report.")
    args = parser.parse_args(argv)

    try:
        report = run_v240_corpus(quick=args.quick, jobs=args.jobs, verbose=True)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json_path:
        out_path = Path(args.json_path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote JSON report to {out_path}")

    min_theorems = 14 if args.quick else 132
    ok = (
        report["modules_passed"] == report["modules_total"]
        and report["theorems_passed"] == report["theorems_total"]
        and report["theorems_passed"] >= min_theorems
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
