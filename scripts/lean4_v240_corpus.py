"""Unified live Lean 4.36.0 kernel verification corpus for Blind v2.4.0 (>= 155/155 theorems).

Verifies EVERY certificate against a real `lean` / `lean.exe` binary (auto-detected on PATH or
under `~/.elan/bin`) and audits EVERY `.lean` file for ZERO `axiom`, `sorry`, `admit`,
`import Mathlib`, `native_decide`, `unsafe`, or `implemented_by`:

1. Reuses all 110 Blind v1.x–v2.2.0 certificates (via `verify_lean4_kernel.build_certificate_corpus`
   + `lean4_v220_certs.build_v220_cases`).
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
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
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
from lean4_v220_certs import build_v220_cases  # noqa: E402
from verify_lean4_kernel import (  # noqa: E402
    LeanCertCase,
    LeanVerifyResult,
    build_certificate_corpus,
    find_lean_executable,
    verify_case_in_lean4,
)

_PUBLIC_THEOREM_RE = re.compile(r"^\s*theorem\s+([A-Za-z0-9_']+)", re.MULTILINE)
_STEP_OP_ZERO_RE = re.compile(r"^stepOp\d+_zero$")

_W69_CURATED_PIDS: tuple[int, ...] = (
    903,
    909,
    915,
    19,
    20,
    21,
    41,
    260_675,
    81_595,
)

_W71_ATLAS_PIDS: tuple[int, ...] = (
    2,
    8,
    6399,
    7303,
    7627,
    2402,
    1771,
    28,
    38,
    1_223_239,
)


def count_named_theorems(lean_src: str, *, exclude_step_op_zero: bool = False) -> list[str]:
    """Extract all public named `theorem` identifiers from a standalone Lean 4 file."""
    names = _PUBLIC_THEOREM_RE.findall(lean_src)
    if exclude_step_op_zero:
        return [n for n in names if not _STEP_OP_ZERO_RE.match(n)]
    return names


def build_w69_l1_reduce_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 13+ live Wave 69 `L1 -> L0` reduction proofs spanning all 3 regimes."""
    cases: list[LeanCertCase] = []
    seen_pids: set[int] = set()
    regimes_seen: set[str] = set()

    def _try_add(pid: int, tag: str | None = None) -> bool:
        if pid in seen_pids:
            return False
        rep = bt.reduce_l1_to_l0(pid, lean4=True)
        if not rep or not rep.get("lean4"):
            return False
        regime = str(rep.get("regime", "L1Reduce"))
        seen_pids.add(pid)
        regimes_seen.add(regime)
        cases.append(
            LeanCertCase(
                name=tag or f"w69_l1_reduce_pid{pid}",
                family=f"W69::L1Reduce::{regime}",
                lean_src=str(rep["lean4"]),
                quick=pid in (19, 903, 260_675),
            )
        )
        return True

    for pid in _W69_CURATED_PIDS:
        _try_add(pid)

    # Explicit non-idempotent StutteringFlatten witness (matches test_v230.py)
    stutter_node = bt.Call(((0,), (), ()), (((1,), (), (2, 3)), ((3,), (), (1,))))
    stutter_pid, _ = bt.encode((stutter_node,), index_to_name=True)
    _try_add(int(stutter_pid), tag="w69_l1_reduce_stutter_inc")

    if quick:
        return [c for c in cases if c.quick] or cases[:3]

    # Top up deterministically from Canonical 22..1000 until >= 13 proofs covering all 3 regimes
    for cand in range(22, 1001):
        if len(cases) >= 13 and len(regimes_seen) >= 3:
            break
        _try_add(cand)

    if len(cases) < 13:
        raise RuntimeError(f"Expected >= 13 W69 L1->L0 proofs, got {len(cases)}")
    if len(regimes_seen) < 3:
        raise RuntimeError(f"Expected all 3 W69 regimes, only saw {sorted(regimes_seen)}")
    return cases


def build_w70_hier_basin_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 3+ live Wave 70 Hierarchical Axiom 18 proofs (Stuttering + DirectCall)."""
    direct_guarded_prog = (
        ((0,), (), (1,)),
        bt.Call(((2,), (3,), ()), (((4,), (), (1,)),)),
        ((0, 1), (), ()),
    )
    pid_direct_g, _ = bt.encode(direct_guarded_prog, index_to_name=True)

    direct_unguarded_prog = (
        ((0,), (), (1,)),
        bt.Call(((2,), (), ()), (((3,), (), (1,)),)),
        ((0, 1), (), ()),
    )
    pid_direct_u, _ = bt.encode(direct_unguarded_prog, index_to_name=True)

    specs: list[tuple[str, int, list[int], int, bool]] = [
        ("w70_hier_basin_pid21_stutter", 21, [2, 1, 3], 1, True),
        ("w70_hier_basin_direct_guarded", int(pid_direct_g), [1, 5, 2, 1, 2], 1, True),
        ("w70_hier_basin_direct_unguarded", int(pid_direct_u), [1, 5, 2, 2], 1, False),
        ("w70_hier_basin_pid20_guard", 20, [2, 1, 3], 1, False),
    ]

    cases: list[LeanCertCase] = []
    for name, pid, initial, sv, is_quick in specs:
        if quick and not is_quick:
            continue
        rep = bt.hier_backward_basin_prove(pid, initial, stop_variable=sv, lean4=True)
        if rep and rep.get("proven") and rep.get("lean4"):
            path = str(rep.get("path", "HierBasin"))
            cases.append(
                LeanCertCase(
                    name=name,
                    family=f"W70::HierAxiom18::{path}",
                    lean_src=str(rep["lean4"]),
                    quick=is_quick,
                )
            )

    min_needed = 2 if quick else 3
    if len(cases) < min_needed:
        raise RuntimeError(f"Expected >= {min_needed} W70 HierAxiom18 proofs, got {len(cases)}")
    return cases


def build_w71_phase_atlas_cases(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 11+ live Wave 71 parametric global PhaseAtlas proofs."""
    cases: list[LeanCertCase] = []
    pids = (2, 8, 6399) if quick else _W71_ATLAS_PIDS
    per_pid_cap = 1 if quick else 3

    for pid in pids:
        rep = bt.build_phase_atlas(pid, stop_variable=0, limits="l0", lean4=True, smt2=False)
        if not rep:
            continue
        lean_list = rep.get("lean4") or []
        for idx, src in enumerate(lean_list[:per_pid_cap]):
            cases.append(
                LeanCertCase(
                    name=f"w71_phase_atlas_pid{pid}_r{idx}",
                    family="W71::PhaseAtlas::Parametric",
                    lean_src=str(src),
                    quick=pid in (2, 8, 6399) and idx == 0,
                )
            )

    if not quick and len(cases) < 11:
        ops_delta = [((0, 1), (), (2,))]
        rep = bt.build_phase_atlas(ops_delta, stop_variable=0, limits="l0", lean4=True, smt2=False)
        if rep and rep.get("lean4"):
            cases.append(
                LeanCertCase(
                    name="w71_phase_atlas_ops_delta_r0",
                    family="W71::PhaseAtlas::Parametric",
                    lean_src=str(rep["lean4"][0]),
                )
            )

    min_needed = 2 if quick else 11
    if len(cases) < min_needed:
        raise RuntimeError(f"Expected >= {min_needed} W71 PhaseAtlas proofs, got {len(cases)}")
    return cases


def build_w74_universal_cts_case() -> tuple[LeanCertCase, dict[str, Any]]:
    """Generate the Wave 74 785-bit guardless UniversalCTS L0 standalone Lean 4.36.0 proof."""
    if not hasattr(bt, "build_universal_cts_l0"):
        raise RuntimeError(
            "blind_tipl.build_universal_cts_l0 is unavailable; install/build v2.4.0 bindings first."
        )
    rep = bt.build_universal_cts_l0(lean4=True)
    lean_src = rep.get("lean4")
    if not lean_src:
        raise RuntimeError("build_universal_cts_l0(lean4=True) returned no Lean 4 source")
    pid_bits = int(rep.get("pid_bits", 0))
    if pid_bits != 785:
        raise RuntimeError(f"Expected 785-bit UniversalCTS L0 record, got {pid_bits} bits")

    major_theorems = count_named_theorems(lean_src, exclude_step_op_zero=True)
    all_theorems = count_named_theorems(lean_src, exclude_step_op_zero=False)
    if len(major_theorems) < 18:
        raise RuntimeError(
            f"Expected >= 18 named core/gadget theorems in BlindUniversalCTS, got {len(major_theorems)}"
        )
    case = LeanCertCase(
        name="w74_universal_cts_l0_785b",
        family="W74::UniversalCTS::785b",
        lean_src=str(lean_src),
        quick=True,
    )
    meta = {
        "pid": str(rep.get("pid", "")),
        "pid_bits": pid_bits,
        "ops_count": int(rep.get("ops_count", 0)),
        "width": int(rep.get("width", 0)),
        "guard_count": int(rep.get("guard_count", 0)),
        "named_core_theorems": len(major_theorems),
        "named_all_theorems": len(all_theorems),
        "core_theorem_names": major_theorems,
    }
    return case, meta


def build_v240_corpus(*, quick: bool = False) -> tuple[list[LeanCertCase], dict[str, Any]]:
    """Assemble the complete unified v2.4.0 Lean 4.36.0 corpus."""
    # Ensure v2.2.0 helper is directly verified and included via base corpus
    base_cases = build_certificate_corpus(quick=quick)
    v220_count = len(build_v220_cases(LeanCertCase, quick=quick))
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
    """Execute the full unified v2.4.0 Lean 4.36.0 corpus against live `lean.exe`."""
    lean_bin = find_lean_executable()
    if lean_bin is None:
        raise FileNotFoundError("Lean 4.36.0 executable not found on PATH or ~/.elan/bin")
    ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, encoding="utf-8")
    if ver_proc.returncode != 0 or not ver_proc.stdout.strip():
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr.strip() or ver_proc.returncode}")
    lean_version = ver_proc.stdout.strip().splitlines()[0]

    cases, breakdown = build_v240_corpus(quick=quick)
    eff_jobs = min(12, max(4, os.cpu_count() or 8)) if jobs is None else max(1, jobs)

    wall_t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="blind_lean4_v240_") as td:
        tmp_dir = Path(td)
        max_workers = max(1, min(eff_jobs, len(cases)))
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            results: list[LeanVerifyResult] = list(
                pool.map(lambda c: verify_case_in_lean4(lean_bin, tmp_dir, c), cases)
            )
    wall_s = time.perf_counter() - wall_t0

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
        print("-" * 100)
        print(
            f"Modules: {passed_modules}/{len(results)} PASS | "
            f"Theorems: {total_theorems_passed}/{total_theorems} PASS "
            f"(incl. {w74_core} core/gadget theorems in BlindUniversalCTS 785b) | "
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
    parser = argparse.ArgumentParser(description="Unified Blind v2.4.0 live Lean 4.36.0 corpus.")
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

    min_theorems = 20 if args.quick else 155
    ok = (
        report["modules_passed"] == report["modules_total"]
        and report["theorems_passed"] == report["theorems_total"]
        and report["theorems_passed"] >= min_theorems
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
