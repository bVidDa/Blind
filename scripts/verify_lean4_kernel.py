"""Live real-kernel Lean 4 verifier across ALL Blind proof families.

Discovers `lean` on PATH, generates Lean 4 certificates spanning every flat, hierarchical,
compositional ITS, MultiLocIts, FlattenedL1, HierarchicalMultiLocIts, parametric,
Comparator-split, Petri, NondetIts, BlindUniversal, PrimeFrontier 28b-30b, ConeRouterLock,
BackwardBasinSaturation, and HierPast InfiniteRay family, audits ZERO
`sorry`/`axiom`/`admit`/`unsafe`/`implemented_by`/`ofReduceBool`/`trustCompiler`/`native_decide`/
`partial`/`Mathlib` via full comment- and string-aware stripping, runs the real Lean 4 kernel in
a temporary directory with `#print axioms` appended for EVERY public theorem (verifying 1-to-1
coverage, standard axioms only, and zero warnings), prints a summary table, and exits 0 iff 100% PASS.
"""

from __future__ import annotations

import argparse
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor, as_completed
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
    build_flat_core_cases,
    build_flat_extended_cases,
    build_nondet_and_multiloc_cases,
    build_w50_hier_its_cases,
    build_w54b_hml_cases,
)

L0 = Limits(max_depth=0)
ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_RE = re.compile(
    r"\b(sorry|axiom|admit|unsafe|implemented_by|ofReduceBool|trustCompiler|native_decide|partial|Mathlib)\b"
)
DISALLOWED_AXIOM_RE = re.compile(r"\b(sorryAx|ofReduceBool|trustCompiler)\b")
SPEC_FORBIDDEN_TACTICS = ("theorem ", ":= by", "omega", "decide", "induction ")
_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\b")
_SEC_RE = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b")
_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b")
_THM_RE = re.compile(
    r"^\s*(?:(?:set_option\s+\S+\s+\S+\s+in\s+)|(?:protected\s+))*theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
_NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms$", re.MULTILINE)
_DEPENDS_AXIOMS_RE = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", re.DOTALL)

_LPT_HEAVY_HINTS: tuple[tuple[str, int], ...] = (
    ("w64b_cone_router_branched", 600_000),
    ("w74_universal_cts", 550_000),
    ("modular_epoch_pid121", 520_000),
    ("w54b_l1_flatten", 500_000),
    ("sink_projected_pid130", 480_000),
    ("w64b_cone_router_period3", 460_000),
    ("sink_projected_pid123", 440_000),
    ("v320_mod_cone", 420_000),
    ("w54b_hml", 400_000),
    ("pass_linear", 390_000),
    ("modular_epoch", 380_000),
    ("v320rc2_pisano", 370_000),
    ("v320rc2_onehot_ring", 360_000),
    ("v320rc2_hier_sink", 350_000),
    ("w49_universal_minsky_double", 340_000),
    ("petri_enzymatic", 330_000),
    ("petri_dimer", 300_000),
)


def lpt_weight(case: LeanCertCase) -> int:
    """Return Longest-Processing-Time scheduling weight (higher runs earlier)."""
    bonus = 0
    for needle, weight in _LPT_HEAVY_HINTS:
        if needle in case.name:
            bonus = max(bonus, weight)
    return bonus + len(case.lean_src)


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
    theorems_checked: int = 0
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


def strip_lean_comments(src: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literal bodies.

    Preserves all newlines so line numbers remain 1-to-1 with the original source.
    """
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line = False
    in_string = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append(c)
            i += 1
        elif block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif in_string:
            if c == "\\" and i + 1 < n:
                i += 2
            else:
                if c == '"':
                    in_string = False
                    out.append('"')
                elif c == "\n":
                    out.append(c)
                i += 1
        else:
            if c == "-" and nxt == "-":
                in_line = True
                i += 2
            elif c == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif c == '"':
                in_string = True
                out.append('"')
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def extract_public_theorems(stripped_src: str) -> list[str]:
    """Extract fully-qualified public `theorem` names tracking `namespace`/`section`/`end`."""
    scopes: list[tuple[str, list[str]]] = []
    theorems: list[str] = []
    seen: set[str] = set()

    for line in stripped_src.splitlines():
        m_ns = _NS_RE.match(line)
        if m_ns:
            scopes.append(("ns", m_ns.group(1).split(".")))
            continue
        m_sec = _SEC_RE.match(line)
        if m_sec:
            sec_name = m_sec.group(1)
            scopes.append(("sec", sec_name.split(".") if sec_name else []))
            continue
        m_end = _END_RE.match(line)
        if m_end:
            end_name = m_end.group(1)
            if not end_name:
                if scopes:
                    scopes.pop()
            else:
                parts = end_name.split(".")
                rem = list(parts)
                while rem and scopes:
                    kind, sp = scopes[-1]
                    if not sp:
                        scopes.pop()
                        continue
                    if len(rem) >= len(sp) and rem[-len(sp) :] == sp:
                        scopes.pop()
                        rem = rem[: -len(sp)]
                    elif kind == "ns" and len(sp) > len(rem) and sp[-len(rem) :] == rem:
                        scopes[-1] = (kind, sp[: -len(rem)])
                        rem = []
                    else:
                        scopes.pop()
                        break
            continue
        m_thm = _THM_RE.match(line)
        if m_thm:
            prefix: list[str] = []
            for kind, sp in scopes:
                if kind == "ns":
                    prefix.extend(sp)
            qual = ".".join([*prefix, m_thm.group(1)])
            if qual not in seen:
                seen.add(qual)
                theorems.append(qual)
    return theorems


def _audit_lean_source(src: str, *, is_spec: bool = False) -> tuple[str | None, str]:
    stripped = strip_lean_comments(src)
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        m = FORBIDDEN_RE.search(line)
        if m:
            return f"forbidden token {m.group(1)!r} on line {lineno}", stripped
        if is_spec:
            for tac in SPEC_FORBIDDEN_TACTICS:
                if tac in line:
                    return f"proof tactic {tac!r} in spec on line {lineno}", stripped
    return None, stripped


def _verify_axioms_output(stdout: str, expected_theorems: list[str]) -> str | None:
    if DISALLOWED_AXIOM_RE.search(stdout):
        return f"disallowed axiom in output: {stdout[:300]}"
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if ": error:" in line or line.startswith("error:"):
            return f"Lean error in output: {line[:300]}"

    seen: set[str] = set()
    for m_none in _NO_AXIOMS_RE.finditer(stdout):
        seen.add(m_none.group(1))
    for m_dep in _DEPENDS_AXIOMS_RE.finditer(stdout):
        seen.add(m_dep.group(1))
        axioms = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if bad:
            return f"non-standard axioms {bad} in: {m_dep.group(0)[:300]}"

    expected_set = set(expected_theorems)
    missing = [t for t in expected_theorems if t not in seen]
    if missing:
        return f"missing #print axioms coverage for {len(missing)} theorem(s): {missing[:3]}"
    if len(seen) != len(expected_set):
        extra = sorted(seen - expected_set)
        return f"axiom count mismatch: expected {len(expected_set)}, saw {len(seen)} (extra: {extra[:3]})"
    return None


def _extract_axiom_name(res: dict[str, Any]) -> str:
    cert = res.get("certificate") or {}
    ax = cert.get("axiom")
    if isinstance(ax, str):
        return ax
    if isinstance(ax, dict) and len(ax) == 1:
        return next(iter(ax.keys()))
    return str(ax)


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
    expected_axiom: str | None = None,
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
    if expected_axiom is not None:
        got_axiom = _extract_axiom_name(res)
        if got_axiom != expected_axiom:
            raise RuntimeError(
                f"axiom drift for {name} (PID {pid}): expected {expected_axiom!r}, got {got_axiom!r}"
            )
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
    expected_axiom: str | None = None,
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
        expected_axiom=expected_axiom,
    )


def build_certificate_groups(
    *, quick: bool = False
) -> list[tuple[int, Callable[[], list[LeanCertCase]]]]:
    """Return canonical `(group_idx, builder)` pairs for pipelined base-corpus generation."""
    return [
        (0, lambda: build_flat_core_cases(LeanCertCase, _prove_flat_case, quick=quick)),
        (1, lambda: build_flat_extended_cases(_prove_flat_case, _encode_and_prove, quick=quick)),
        (2, lambda: build_nondet_and_multiloc_cases(LeanCertCase, _prove_flat_case, quick=quick)),
        (3, lambda: build_w50_hier_its_cases(_prove_flat_case, _encode_and_prove, quick=quick)),
        (4, lambda: build_w54b_hml_cases(_prove_flat_case, _encode_and_prove, quick=quick)),
    ]


def build_certificate_corpus(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate the base Lean 4 formal certificate corpus."""
    groups = build_certificate_groups(quick=quick)
    by_group: dict[int, list[LeanCertCase]] = {}
    with ThreadPoolExecutor(max_workers=len(groups)) as gen_pool:
        futs = {gen_pool.submit(fn): g_idx for g_idx, fn in groups}
        for fut in as_completed(futs):
            by_group[futs[fut]] = fut.result()
    cases: list[LeanCertCase] = []
    for g_idx, _ in groups:
        cases.extend(by_group[g_idx])
    return cases


def verify_batch_in_lean4(
    lean_bin: Path, tmp_dir: Path, batch_id: int, cases: list[LeanCertCase]
) -> list[LeanVerifyResult]:
    """Verify a batch of small self-contained certs in one Lean 4 kernel process.

    Each cert is isolated inside `namespace BlindBatch_{i} ... end BlindBatch_{i}` with
    1-to-1 `#print axioms` verification for every public theorem. If any cert fails static
    audit or the combined Lean invocation fails, falls back to solo `verify_case_in_lean4`.
    """
    if len(cases) == 1:
        return [verify_case_in_lean4(lean_bin, tmp_dir, cases[0])]

    t0 = time.perf_counter()
    per_case_thms: list[list[str]] = []
    expected_map: dict[str, int] = {}
    chunks: list[str] = []

    for idx, case in enumerate(cases):
        audit_err, stripped = _audit_lean_source(case.lean_src, is_spec=False)
        if audit_err is not None:
            return [verify_case_in_lean4(lean_bin, tmp_dir, c) for c in cases]
        thms = extract_public_theorems(stripped)
        if not thms:
            return [verify_case_in_lean4(lean_bin, tmp_dir, c) for c in cases]
        per_case_thms.append(thms)
        ns = f"B{idx}"
        body = case.lean_src.replace("\r\n", "\n")
        chunks.append(f"namespace {ns}\n{body}\nend {ns}\n")
        for t in thms:
            expected_map[f"{ns}.{t}"] = idx

    footer = "\n".join(f"#print axioms {q}" for q in expected_map) + "\n"
    batch_path = tmp_dir / f"batch_{batch_id}.lean"
    batch_path.write_text("\n".join(chunks) + "\n" + footer, encoding="utf-8", newline="\n")
    proc = subprocess.run(
        [str(lean_bin), str(batch_path)],
        capture_output=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0 or proc.stderr.strip():
        return [verify_case_in_lean4(lean_bin, tmp_dir, c) for c in cases]

    ax_err = _verify_axioms_output(proc.stdout, list(expected_map.keys()))
    if ax_err is not None:
        return [verify_case_in_lean4(lean_bin, tmp_dir, c) for c in cases]

    per_ms = ((time.perf_counter() - t0) * 1000.0) / len(cases)
    return [
        LeanVerifyResult(
            case.name,
            case.family,
            True,
            per_ms,
            case.lean_src.count("\n") + 1,
            len(thms),
        )
        for case, thms in zip(cases, per_case_thms, strict=True)
    ]


def _is_batchable_case(case: LeanCertCase) -> bool:
    if case.spec_src is not None:
        return False
    if len(case.lean_src) > 24_000:
        return False
    if "macro " in case.lean_src or "syntax " in case.lean_src:
        return False
    for needle, _ in _LPT_HEAVY_HINTS:
        if needle in case.name:
            return False
    return True


def verify_pipelined_groups(
    lean_bin: Path,
    tmp_dir: Path,
    groups: list[tuple[int, Callable[[], list[LeanCertCase]]]],
    *,
    max_workers: int,
    gen_workers: int = 6,
    limit: int | None = None,
) -> tuple[list[LeanVerifyResult], dict[int, list[LeanCertCase]]]:
    """Overlap parallel certificate generation with LPT-prioritized Lean 4 kernel checking."""
    if limit is not None and limit > 0:
        by_group: dict[int, list[LeanCertCase]] = {}
        with ThreadPoolExecutor(max_workers=max(1, min(gen_workers, len(groups)))) as gen_pool:
            futs = {gen_pool.submit(fn): g_idx for g_idx, fn in groups}
            for fut in as_completed(futs):
                by_group[futs[fut]] = fut.result()
        cases: list[LeanCertCase] = []
        for g_idx, _ in sorted(groups, key=lambda item: item[0]):
            cases.extend(by_group[g_idx])
        cases = cases[:limit]
        order = sorted(range(len(cases)), key=lambda i: -lpt_weight(cases[i]))
        out: list[LeanVerifyResult | None] = [None] * len(cases)
        eff_w = max(1, min(max_workers, len(cases)))
        with ThreadPoolExecutor(max_workers=eff_w) as lean_pool:
            lfuts = {lean_pool.submit(verify_case_in_lean4, lean_bin, tmp_dir, cases[i]): i for i in order}
            for fut in as_completed(lfuts):
                out[lfuts[fut]] = fut.result()
        return [r for r in out if r is not None], by_group

    work_q: queue.PriorityQueue[
        tuple[int, int, int, int, list[tuple[tuple[int, int], LeanCertCase]] | None]
    ] = queue.PriorityQueue()
    eff_w = max(1, max_workers)

    def _worker() -> list[tuple[tuple[int, int], LeanVerifyResult]]:
        local: list[tuple[tuple[int, int], LeanVerifyResult]] = []
        while True:
            _, _, _, bid, items = work_q.get()
            if items is None:
                return local
            if len(items) == 1:
                key, case = items[0]
                local.append((key, verify_case_in_lean4(lean_bin, tmp_dir, case)))
            else:
                res_list = verify_batch_in_lean4(
                    lean_bin, tmp_dir, bid, [case for _, case in items]
                )
                for (key, _), res in zip(items, res_list, strict=True):
                    local.append((key, res))

    cases_by_group: dict[int, list[LeanCertCase]] = {}
    seq = 0
    batch_seq = 0
    pending_small: list[tuple[tuple[int, int], LeanCertCase]] = []
    batch_target = 12

    def _flush_pending() -> None:
        nonlocal seq, batch_seq, pending_small
        if not pending_small:
            return
        chunk = pending_small
        pending_small = []
        seq += 1
        batch_seq += 1
        w = sum(len(c.lean_src) for _, c in chunk)
        work_q.put((0, -w, seq, batch_seq, chunk))

    with ThreadPoolExecutor(max_workers=eff_w) as lean_pool:
        worker_futs = [lean_pool.submit(_worker) for _ in range(eff_w)]
        try:
            with ThreadPoolExecutor(max_workers=max(1, min(gen_workers, len(groups)))) as gen_pool:
                gen_futs = {gen_pool.submit(fn): g_idx for g_idx, fn in groups}
                for fut in as_completed(gen_futs):
                    g_idx = gen_futs[fut]
                    g_cases = fut.result()
                    cases_by_group[g_idx] = g_cases
                    for l_idx, case in enumerate(g_cases):
                        if _is_batchable_case(case):
                            pending_small.append(((g_idx, l_idx), case))
                            if len(pending_small) >= batch_target:
                                _flush_pending()
                        else:
                            seq += 1
                            work_q.put((0, -lpt_weight(case), seq, 0, [((g_idx, l_idx), case)]))
            _flush_pending()
        finally:
            for _ in range(eff_w):
                seq += 1
                work_q.put((1, 0, seq, 0, None))

        keyed: list[tuple[tuple[int, int], LeanVerifyResult]] = []
        for wf in worker_futs:
            keyed.extend(wf.result())
    keyed.sort(key=lambda item: item[0])
    return [res for _, res in keyed], cases_by_group


def verify_case_in_lean4(lean_bin: Path, tmp_dir: Path, case: LeanCertCase) -> LeanVerifyResult:
    """Audit tokens, type-check in the real Lean 4 kernel, and verify `#print axioms` 1-to-1."""
    t0 = time.perf_counter()
    lines = case.lean_src.count("\n") + 1

    if case.spec_src is not None:
        audit_spec, _ = _audit_lean_source(case.spec_src, is_spec=True)
        if audit_spec is not None:
            return LeanVerifyResult(
                case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, 0, audit_spec
            )
    audit_err, stripped_main = _audit_lean_source(case.lean_src, is_spec=False)
    if audit_err is not None:
        return LeanVerifyResult(
            case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, 0, audit_err
        )

    public_theorems = extract_public_theorems(stripped_main)
    if not public_theorems:
        return LeanVerifyResult(
            case.name,
            case.family,
            False,
            (time.perf_counter() - t0) * 1000.0,
            lines,
            0,
            "certificate contains 0 public theorems",
        )

    if case.spec_src is not None:
        spec_path = tmp_dir / f"{case.name}_spec.lean"
        spec_path.write_text(
            case.spec_src.replace("\r\n", "\n"), encoding="utf-8", newline="\n"
        )
        spec_proc = subprocess.run(
            [str(lean_bin), str(spec_path)],
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        if spec_proc.returncode != 0 or spec_proc.stderr.strip():
            err_msg = (
                spec_proc.stderr or spec_proc.stdout or f"exit code {spec_proc.returncode}"
            ).strip()
            return LeanVerifyResult(
                case.name,
                case.family,
                False,
                (time.perf_counter() - t0) * 1000.0,
                lines,
                0,
                f"spec check failed: {err_msg[:360]}",
            )

    axiom_footer = "\n" + "\n".join(f"#print axioms {t}" for t in public_theorems) + "\n"
    main_path = tmp_dir / f"{case.name}.lean"
    main_path.write_text(
        case.lean_src.replace("\r\n", "\n") + axiom_footer,
        encoding="utf-8",
        newline="\n",
    )
    proc = subprocess.run(
        [str(lean_bin), str(main_path)],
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
            0,
            err_msg[:400],
        )
    if proc.stderr.strip():
        return LeanVerifyResult(
            case.name,
            case.family,
            False,
            (time.perf_counter() - t0) * 1000.0,
            lines,
            0,
            f"Lean stderr warning: {proc.stderr.strip()[:360]}",
        )
    ax_err = _verify_axioms_output(proc.stdout, public_theorems)
    if ax_err is not None:
        return LeanVerifyResult(
            case.name,
            case.family,
            False,
            (time.perf_counter() - t0) * 1000.0,
            lines,
            0,
            ax_err[:400],
        )

    return LeanVerifyResult(
        case.name,
        case.family,
        True,
        (time.perf_counter() - t0) * 1000.0,
        lines,
        len(public_theorems),
    )


def _default_jobs() -> int:
    return min(16, max(4, os.cpu_count() or 8))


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

    eff_jobs = _default_jobs() if jobs is None else max(1, jobs)
    groups = build_certificate_groups(quick=quick)
    wall_t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="blind_lean4_") as td:
        tmp_dir = Path(td)
        results, _ = verify_pipelined_groups(
            lean_bin, tmp_dir, groups, max_workers=eff_jobs, limit=limit
        )
    wall_s = time.perf_counter() - wall_t0
    max_workers = max(1, min(eff_jobs, len(results)))

    if verbose:
        print(f"Lean 4 kernel: {lean_version} ({lean_bin}) | workers={max_workers}")
        print(f"{'Certificate':<36} {'Family':<34} {'Lines':>6} {'Thms':>5} {'Time(ms)':>9}  Status")
        print("-" * 104)
        for r in results:
            status = "PASS" if r.passed else f"FAIL: {r.error}"
            print(
                f"{r.name:<36} {r.family:<34} {r.lines:>6} {r.theorems_checked:>5} {r.elapsed_ms:>9.1f}  {status}"
            )
        passed = sum(1 for r in results if r.passed)
        total_ms = sum(r.elapsed_ms for r in results)
        total_thms = sum(r.theorems_checked for r in results)
        print("-" * 104)
        print(
            f"Summary: {passed}/{len(results)} PASS ({total_thms} theorems `#print axioms` clean, "
            f"wall {wall_s:.2f}s, cumulative kernel time {total_ms:.1f} ms)"
        )
    return results, lean_version


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Blind Lean 4 certificates in real Lean 4 kernel.")
    parser.add_argument("--quick", action="store_true", help="Run representative fast subset (12 certs).")
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel Lean 4 worker count (default: min(16, max(4, cpu_count))).",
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
    min_required = 1 if (args.limit is not None and args.limit < 12) else (12 if args.quick else 87)
    if passed == len(results) and passed >= min_required:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
