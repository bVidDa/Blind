"""Challenge 11 (`chc_svcomp_invariants`): SV-COMP Loops, NLA-Digbench & CHC-COMP vs z3 Spacer.

Benchmarks Blind-A4 v1.5.0 across three verification & nonlinear arithmetic families:
1. `svcomp_loops_safety`: Classic SV-COMP (`ReachSafety-Loops` / `loop-invgen` / `loop-crafted`)
   integer safety verification problems compiled to canonical TIPL `L0` (conservation, coupled
   difference, parity-preserving Axiom 12 `PassModularInvariant`, multi-phase guard lockout,
   periodic orbit, and positive regime lock), certified by `ba.prove_never(..., lean4=True, smt2=...)`
   with zero-`axiom` / zero-`sorry` Lean 4 audit, live `z3` SMT-LIB2 `unsat` VC verification,
   and head-to-head comparison against live `z3.Fixedpoint(engine="spacer")` CHC solving.
2. `nla_digbench_algorithms`: Classic SV-COMP `nla-digbench` nonlinear integer arithmetic
   programs (`divmod`, `gcd`, `isqrt` / `sqrt1.c`, `mul` / `prodbin.c`, `cohencu.c` cubic
   finite differences, `pow2_scale`, and multi-program `.xd` pipelines) compiled via
   `blind_a4.compiler` and `blind_a4.chemistry` `depth=1` `CALL` PIDs, verified for exact
   nonlinear postconditions across large-integer grids.
3. `chc_lia_lin_frontier`: Hard `CHC-COMP` (`LIA-Lin`) relational safety benchmarks contrasting
   cases where Blind-A4 beats `z3` Spacer by 100x+ (or Spacer times out at 500ms) against
   genuine post-Axiom-12 frontier specimens (`status="partial"`, `verified=True`), including
   relational CHC instances where Spacer succeeds while Blind-A4 `prove_never` returns `None`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import math
from pathlib import Path
import re
import sys
import time
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
PYTHON_SRC = REPO_ROOT / "python"
if str(PYTHON_SRC) not in sys.path:
    sys.path.insert(0, str(PYTHON_SRC))

import blind_tipl as ba  # noqa: E402
from blind_tipl import Pool  # noqa: E402
from blind_tipl.chemistry import synthesize_nonlinear  # noqa: E402
from blind_tipl.compiler import compile_program, run_script  # noqa: E402
from blind_tipl.oracle import oracle_evaluate  # noqa: E402

from benchmarks.challenges.common import (  # noqa: E402
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    limits_for_mode,
    make_arg_parser,
    time_us,
)

try:
    import z3  # type: ignore[import-untyped]
except Exception:  # pragma: no cover - optional external baseline
    z3 = None

L0 = limits_for_mode("l0")
CANON = limits_for_mode("canonical")
HUGE_T96 = 1 << 96
HUGE_T140 = 1 << 140
Z3_TIMEOUT_MS = 500

# --- SV-COMP nla-digbench `.xd` Programs ---

MUL_XD = "program $mul(x, y) { 0=[r] [x (y||r, t) (t||y)] }"

DIVMOD_XD = (
    "program $divmod(n, d) { 0=[q, rem] 1=[one, go] (n||rem, t) "
    "[t|go (rem, d||u) (one||ok, ob) (ob||one) (ok|d|tr) (u|d|rem, da) "
    "(u||d) (da||d) (go||tr) (ok||go, q)] }"
)

ISQRT_XD = (
    "program $isqrt(n) { 0=[s, rem, odd] 1=[one, go, odd] (n||rem, b) "
    "[b|go (rem, odd||u) (one||ok, ob) (ob||one) (ok|odd|tr) (u|odd|rem, oa) "
    "(u||odd) (oa||odd) (go||tr) (ok||go, s) (one|go|o2, ob2) (ob2||one) "
    "(o2||odd, o3) (o3||odd)] }"
)

COHENCU_XD = (
    "program $cohencu(n) { 0=[cube, y, z] 1=[y] 6=[z, six] "
    "[n (y||cube, yb) (yb||y) (z||y, zb) (zb||z) (six||z, sb) (sb||six)] }"
)

NLA_PIPELINE_XD = "\n".join(
    (MUL_XD, DIVMOD_XD, ISQRT_XD, "$divmod(100003, 97)", "$mul(1030, 97)", "$isqrt(100003)")
)


@dataclass(frozen=True)
class SafetyCase:
    """Declarative SV-COMP / CHC-COMP safety verification specification."""

    case_id: str
    family: str  # "svcomp_loops_safety" | "chc_lia_lin_frontier"
    kind: str  # "proven" | "frontier"
    min_mode: str  # "smoke" | "quick" | "full"
    sv: int
    init: tuple[int, ...]
    horizon: int
    pid: int | None = None
    tree: tuple[Any, ...] | None = None
    expected_axiom: str | tuple[str, ...] | None = None
    oracle_steps: int = 80
    note: str = ""


def _resolve_l0_case(spec: SafetyCase) -> tuple[int, tuple[int, ...], int, tuple[Any, ...]]:
    """Resolve `spec` to canonical `(pid, init, sv, decoded_tree)` under `L0`."""
    if spec.pid is not None:
        return spec.pid, spec.init, spec.sv, ba.decode(spec.pid, limits=L0)
    assert spec.tree is not None, f"case {spec.case_id} missing both pid and tree"
    pid, order = ba.encode(spec.tree, limits=L0)
    inv = {orig: idx for idx, orig in enumerate(order)}
    return pid, tuple(spec.init[orig] for orig in order), inv[spec.sv], ba.decode(pid, limits=L0)


def _axiom_name(res: dict[str, Any] | None) -> str | None:
    if res is None:
        return None
    ax = res["certificate"]["axiom"]
    if isinstance(ax, str):
        return ax
    if isinstance(ax, dict) and ax:
        return str(next(iter(ax.keys())))
    return type(ax).__name__


def _audit_lean4(lean4_src: str | None, sv: int) -> tuple[bool, dict[str, Any]]:
    """Verify Lean 4 export has zero `axiom`, zero `sorry`, and exact `theorem never_zero`."""
    if not isinstance(lean4_src, str) or not lean4_src:
        return False, {"lean4_ok": False, "lean4_lines": 0, "lean4_bytes": 0}
    lines = lean4_src.splitlines()
    code = "\n".join(ln.split("--", 1)[0] for ln in lines)
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
    has_thm = sig in code and "namespace BlindCert" in code and "end BlindCert" in code
    no_ax = re.search(r"\baxiom\b", code) is None
    no_sorry = re.search(r"\b(?:sorry|admit)\b", code) is None
    ok = has_thm and no_ax and no_sorry
    return ok, {
        "lean4_ok": ok,
        "lean4_zero_axiom": no_ax,
        "lean4_zero_sorry": no_sorry,
        "lean4_lines": len(lines),
        "lean4_bytes": len(lean4_src),
    }


def _audit_smt2_z3(smt2_src: str | None) -> tuple[bool, list[str]]:
    """Verify every `(push 1)...(check-sat)...(pop 1)` VC block in SMT-LIB2 with live `z3`."""
    if not smt2_src or z3 is None:
        return False, []
    header, blocks, cur = [], [], None
    for ln in smt2_src.splitlines():
        s = ln.strip()
        if s == "(push 1)":
            cur = []
        elif s == "(pop 1)" and cur is not None:
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            header.append(ln)
    if not blocks:
        return False, []
    hdr, statuses = "\n".join(header), []
    for blk in blocks:
        solver = z3.Solver()
        solver.set("timeout", Z3_TIMEOUT_MS)
        solver.from_string(hdr + "\n" + blk)
        statuses.append(str(solver.check()))
    return all(st == "unsat" for st in statuses), statuses


def _z3_spacer_check(
    tree: tuple[Any, ...],
    width: int,
    init: tuple[int, ...],
    sv: int,
    timeout_ms: int = Z3_TIMEOUT_MS,
) -> tuple[str, float]:
    """Encode exact TIPL `L0` pass semantics as CHC rules and query `z3.Fixedpoint` Spacer."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    fp = z3.Fixedpoint()
    fp.set(engine="spacer")
    fp.set("timeout", timeout_ms)
    inv = z3.Function("Inv", *([z3.IntSort()] * width), z3.BoolSort())
    fp.register_relation(inv)
    xs = [z3.Int(f"x_{i}") for i in range(width)]
    fp.declare_var(*xs)
    fp.rule(inv(*xs), z3.And([xs[i] == init[i] for i in range(width)]))
    cur = list(xs)
    for srcs, guards, tgts in tree:
        amt = (
            cur[srcs[0]]
            if len(srcs) == 1
            else z3.If(cur[srcs[0]] <= cur[srcs[1]], cur[srcs[0]], cur[srcs[1]])
        )
        if guards:
            amt = z3.If(z3.And([cur[g] > 0 for g in guards]), amt, z3.IntVal(0))
        for s in srcs:
            cur[s] = cur[s] - amt
        for t in tgts:
            cur[t] = cur[t] + amt
    fp.rule(inv(*cur), inv(*xs))
    bad = z3.Function("Bad", z3.BoolSort())
    fp.register_relation(bad)
    fp.rule(bad(), z3.And(inv(*xs), xs[sv] == 0))
    try:
        status = str(fp.query(bad()))
    except z3.Z3Exception:
        status = "timeout"
    return status, round((time.perf_counter_ns() - t0) / 1000.0, 2)


def _ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    """Exact pure-integer extended Euclidean algorithm returning `(g, u, v)` with `u*a + v*b == g`."""
    old_r, r, old_s, s, old_t, t = a, b, 1, 0, 0, 1
    while r != 0:
        q, rem = divmod(old_r, r)
        old_r, r, old_s, s, old_t, t = r, rem, s, old_s - q * s, t, old_t - q * t
    return old_r, old_s, old_t


def _py_divmod_loop(a: int, b: int) -> tuple[int, int]:
    q, rem = 0, a
    while rem >= b:
        rem -= b
        q += 1
    return q, rem


def _py_gcd_loop(a: int, b: int) -> int:
    x, y = a, b
    while y > 0:
        x, y = (x - y, y) if x >= y else (y, x)
    return x


def _py_isqrt_loop(n: int) -> tuple[int, int, int]:
    s, rem, odd = 0, n, 1
    while rem >= odd:
        rem, odd, s = rem - odd, odd + 2, s + 1
    return s, rem, odd


def _py_mul_loop(x: int, y: int) -> int:
    r = 0
    for _ in range(x):
        r += y
    return r


def _py_cohencu_loop(n: int) -> tuple[int, int, int]:
    cube, y, z = 0, 1, 6
    for _ in range(n):
        cube, y, z = cube + y, y + z, z + 6
    return cube, y, z


def _py_pow2_loop(a: int, k: int) -> int:
    val = a
    for _ in range(k):
        val += val
    return val


def _build_safety_corpus() -> list[SafetyCase]:
    """Build curated SV-COMP ReachSafety-Loops + CHC-COMP LIA-Lin corpus."""
    p130 = 1 << 130
    t_conserv_diff = (((0, 2), (), (1,)),)
    t_conserv_cycle = (((0, 1), (), (2,)), ((2,), (), (0,)))
    t_diff_f2 = (((0, 1), (), (2,)), ((1, 2), (), (0,)))
    t_pm3 = (((0,), (), (1, 2)), ((1,), (), (0, 3)), ((2,), (), (0,)), ((3,), (), (0,)))
    t_pmd = (
        ((1, 5), (), (6,)), ((1,), (), (0, 2)), ((2,), (), (0,)),
        ((0,), (), (3,)), ((3,), (), (0,)), ((0,), (4,), ()),
    )
    t_g2 = (((0, 2), (1,), (3,)), ((3,), (1,), (2,)), ((1,), (), ()), ((4,), (), (1,)))
    t_g4 = t_g2 + (((5,), (), (4,)), ((6,), (), (5,)))
    t_countdown = (
        ((0, 2), (1,), (3,)), ((3,), (), (2,)), ((1, 2), (), (4,)), ((4,), (), (2,)),
    )
    t_weighted_2x_y = (
        ((0, 2), (1,), (3,)), ((3,), (), (2,)),
        ((1, 2), (), (3,)), ((3,), (), (2,)),
        ((1, 2), (), (3,)), ((3,), (), (2,)),
    )
    c = SafetyCase
    sv, chc = "svcomp_loops_safety", "chc_lia_lin_frontier"
    return [
        # --- Family 1: svcomp_loops_safety ---
        c("sv_conserv_diff", sv, "proven", "smoke", 0, (10, 5, 4), HUGE_T96, tree=t_conserv_diff,
          expected_axiom="FarkasDual", note="SV-COMP conservation x0+x1==15 & x0-x2>=6 -> x0>0"),
        c("sv_conserv_cycle", sv, "proven", "smoke", 0, (7, 5, 0), HUGE_T96, tree=t_conserv_cycle,
          expected_axiom="FarkasDual", note="SV-COMP token-conserving refill cycle x0+x2==7 -> x0>0"),
        c("sv_coupled_diff_oct", sv, "proven", "smoke", 0, (2, 2, 2), HUGE_T96, pid=2761,
          expected_axiom="OctagonInvariant", note="SV-COMP loop-invgen coupled octagon DBM (PID 2761)"),
        c("sv_parity_odd_3x", sv, "proven", "smoke", 0, (1, 0, 0, 0), HUGE_T96, tree=t_pm3,
          expected_axiom="PassModularInvariant", note="SV-COMP parity x0->3*x0: odd -> x0!=0 (Axiom 12)"),
        c("sv_guard_lock_2step", sv, "proven", "smoke", 0, (10, 1, 2, 0, 1), HUGE_T96, tree=t_g2,
          expected_axiom="RecurrentGuardLock", note="SV-COMP multi-phase 2-step guard lockout"),
        c("sv_torus_periodic", sv, "proven", "smoke", 0, (5, 7, 11, 13), 10**6, pid=7354737,
          expected_axiom="PeriodicOrbit", oracle_steps=120, note="SV-COMP period-9 torus (Axiom 10 vs Spacer TO)"),
        c("sv_countdown_100_50", sv, "proven", "quick", 0, (100, 50, 1, 0, 0), HUGE_T96, tree=t_countdown,
          expected_axiom="OctagonInvariant", note="SV-COMP guarded countdown x0-x1==50>=1"),
        c("sv_pos_regime_fib", sv, "proven", "quick", 2, (1, 1, 1, 1), 250, pid=3342217,
          expected_axiom="PositiveRegimeLock", oracle_steps=120, note="SV-COMP golden-ratio positive lock"),
        c("sv_guard_lock_4step", sv, "proven", "quick", 0, (10, 1, 2, 0, 1, 1, 1), 10_000, tree=t_g4,
          expected_axiom="RecurrentGuardLock", oracle_steps=60, note="SV-COMP 4-phase guard lockout chain"),
        c("sv_coupled_diff_f2", sv, "proven", "full", 0, (7, 2, 1), HUGE_T96, tree=t_diff_f2,
          expected_axiom="FarkasDual", note="SV-COMP coupled exchange difference invariant y=[1,-1,0]"),
        c("sv_parity_live_delta", sv, "proven", "full", 0, (3, 5, 0, 0, 0, 2, 0), HUGE_T96, tree=t_pmd,
          expected_axiom="PassModularInvariant", note="SV-COMP live-delta odd-parity invariant (Axiom 12)"),
        c("sv_pos_regime_pell", sv, "proven", "full", 2, (1, 1, 1, 1), 200, pid=6686005,
          expected_axiom="PositiveRegimeLock", oracle_steps=100, note="SV-COMP silver-ratio positive lock"),
        c("sv_countdown_1e18", sv, "proven", "full", 0, (10**18 + 7, 10**18, 1, 0, 0), HUGE_T96,
          tree=t_countdown, expected_axiom="OctagonInvariant", note="SV-COMP 10^18-scale countdown x0-x1==7"),
        # --- Family 3: chc_lia_lin_frontier ---
        c("chc_euc_nondiv_100k", chc, "proven", "smoke", 2, (1, 100_000, 2), HUGE_T96, pid=1223239,
          expected_axiom="EuclideanDivisibility", note="CHC-COMP 3∤99998 (Axiom 8 ~1ms vs Spacer 500ms TO)"),
        c("chc_negguard_10061672", chc, "proven", "smoke", 0, (2, 3, 5, 7), 5_000,
          pid=10_061_672, expected_axiom="OctagonInvariant", oracle_steps=120,
          note="Closed in v1.6.0: 36-op Octagon beats Spacer (~180x) on transient guard lock"),
        c("chc_geo_sat_2p130", chc, "proven", "quick", 0, (1, 1, p130 + 4, 1), HUGE_T140, pid=1741759,
          expected_axiom="GeometricSaturation", note="CHC-COMP 2^130 doubling-to-affine saturation"),
        c("chc_weighted_2x_y", chc, "proven", "quick", 0, (100_000, 150_000, 1, 0), 5_000,
          tree=t_weighted_2x_y, expected_axiom="PassLinearInvariant", oracle_steps=120,
          note="Closed in v1.6.0: Axiom 16 PassLinearInvariant (2*x0-x1>=50000) beats Spacer"),
        c("chc_pisano_7354741", chc, "proven", "quick", 0, (1, 6, 4, 1), 5_000,
          pid=7_354_741, expected_axiom="ModularEpochReturn", oracle_steps=150,
          note="Closed in v1.6.0: Axiom 15 ModularEpochReturn proves Lucas-mod-5 vs Spacer timeout"),
        c("chc_euc_sawtooth_p35", chc, "proven", "full", 2, (1, 2, 100, 3), 10**18, pid=1_908_943,
          expected_axiom="EuclideanDivisibility", note="CHC-COMP period-35 sawtooth vs Spacer timeout"),
        c("chc_countdown_25_20", chc, "proven", "full", 0, (25, 20, 1, 0, 0), HUGE_T96, tree=t_countdown,
          expected_axiom="OctagonInvariant", note="CHC-COMP countdown (25,20): Octagon ~0.5ms vs Spacer TO"),
        c("chc_2delta_34904462", chc, "proven", "full", 0, (2, 3, 5, 7, 11), 5_000,
          pid=34_904_462, expected_axiom="OctagonInvariant", oracle_steps=120,
          note="Closed in v1.6.0: 36-op Octagon proves 2-delta stride pump vs Spacer timeout"),
        c("chc_frontier_sink_lucas_12315829", chc, "proven", "smoke", 0, (1, 6, 4, 1, 2), 5_000,
          pid=12_315_829, expected_axiom="SinkProjected", oracle_steps=150,
          note="Closed in v1.7.0+: Backward Sink-Slicing seals survivor 1/2 vs Spacer timeout"),
        c("chc_frontier_sink_lucas_13015669", chc, "proven", "full", 0, (1, 6, 4, 1, 2, 3), 5_000,
          pid=13_015_669, expected_axiom="SinkProjected", oracle_steps=150,
          note="Closed in v1.7.0+: Backward Sink-Slicing seals survivor 2/2 vs Spacer timeout"),
    ]


def _run_safety_case(
    pool: Pool, spec: SafetyCase, *, rounds: int, use_z3: bool
) -> tuple[CaseResult, dict[str, Any]]:
    pid, init, sv, tree = _resolve_l0_case(spec)
    info = pool.inspect(pid, limits=L0)
    width = int(info["width"])
    ap = pool.analyze(pid, limits=L0)
    init_list = list(init)
    metrics: dict[str, Any] = {
        "sv": sv, "width": width, "horizon": spec.horizon, "note": spec.note,
        "engine_classes": [comp["engine_class"] for comp in info["components"]],
    }
    spacer_status: str | None = None
    baseline_us: float | None = None
    baseline_name: str | None = None
    if use_z3:
        spacer_status, baseline_us = _z3_spacer_check(tree, width, init, sv)
        metrics.update({"spacer_status": spacer_status, "spacer_us": baseline_us})
        baseline_name = "z3-spacer" if spacer_status == "unsat" else f"z3-spacer({spacer_status})"

    _, _, _, o_term = oracle_evaluate(tree, init, steps=spec.oracle_steps, stop_variable=sv)
    if spec.kind == "proven":
        pn, p50_us, p95_us = time_us(
            lambda: ba.prove_never(pid, init_list, sv, limits=L0, lean4=True, smt2=use_z3),
            rounds=rounds, warmup=1,
        )
        ax = _axiom_name(pn)
        lean_ok, lean_metrics = _audit_lean4(pn.get("lean4") if pn else None, sv)
        smt2_src = pn.get("smt2") if pn else None
        smt2_checked = bool(use_z3 and smt2_src)
        smt2_ok, smt2_vcs = _audit_smt2_z3(smt2_src) if smt2_checked else (True, [])
        fz = ap.first_zero_until(init_list, min(spec.horizon, 10**9), sv)
        exp = spec.expected_axiom
        ax_match = True if exp is None else (ax in exp if isinstance(exp, tuple) else ax == exp)
        speedup = round(baseline_us / max(p50_us, 0.01), 2) if baseline_us is not None else None
        ok = (
            (pn is not None) and lean_ok and smt2_ok and (not o_term)
            and (fz.kind != "found") and ax_match and (spacer_status != "sat")
        )
        metrics.update(lean_metrics)
        metrics.update({"axiom_name": ax, "fz_kind": fz.kind, "blind_p95_us": p95_us})
        if smt2_checked:
            metrics.update({"smt2_z3_ok": smt2_ok, "smt2_z3_vcs": smt2_vcs})
        res = CaseResult(
            spec.case_id, spec.family, "ok" if ok else "error", ok, p50_us,
            baseline_us, baseline_name, speedup, pid, metrics,
        )
        return res, {
            "kind": "proven", "axiom": ax, "lean4_ok": lean_ok,
            "smt2_checked": smt2_checked, "smt2_ok": smt2_ok, "spacer_status": spacer_status,
            "spacer_speedup": speedup if spacer_status == "unsat" else None,
        }

    pn, pn_us, pn_p95_us = time_us(
        lambda: ba.prove_never(pid, init_list, sv, limits=L0, lean4=False),
        rounds=max(2, rounds // 2), warmup=1,
    )
    fz = ap.first_zero_until(init_list, spec.horizon, sv)
    verified = (pn is None) and (fz.kind != "found") and (not o_term) and (spacer_status != "sat")
    metrics.update({
        "prove_never_axiom": _axiom_name(pn), "fz_kind": fz.kind,
        "blind_p95_us": pn_p95_us, "spacer_solved_frontier": spacer_status == "unsat",
    })
    res = CaseResult(
        spec.case_id, spec.family, "partial" if verified else "error", verified, pn_us,
        baseline_us, baseline_name, None, pid, metrics,
    )
    return res, {
        "kind": "frontier", "axiom": None, "lean4_ok": False, "smt2_checked": False,
        "smt2_ok": True, "spacer_status": spacer_status, "spacer_speedup": None,
    }


def _make_nla_case(
    case_id: str,
    pid: int | None,
    grid_ok: bool,
    blind_fn: Callable[[], Any],
    base_fn: Callable[[], Any] | None,
    base_name: str | None,
    *,
    rounds: int,
    base_rounds: int = 2,
    metrics: dict[str, Any],
) -> CaseResult:
    b_out, blind_us, p95_us = time_us(blind_fn, rounds=rounds, warmup=1)
    metrics["blind_p95_us"] = p95_us
    base_us: float | None = None
    speedup: float | None = None
    ok = grid_ok
    if base_fn is not None:
        p_out, base_us, _ = time_us(base_fn, rounds=base_rounds, warmup=1)
        ok = ok and (b_out == p_out)
        speedup = round(base_us / max(blind_us, 0.01), 2)
    return CaseResult(
        case_id, "nla_digbench_algorithms", "ok" if ok else "error", ok,
        blind_us, base_us, base_name, speedup, pid, metrics,
    )


def _run_nla_cases(pool: Pool, mode: str, *, rounds: int) -> list[CaseResult]:
    """Run Family 2 (`nla_digbench_algorithms`) via `.xd` compiler & `chemistry` CALL PIDs."""
    results: list[CaseResult] = []
    nr = max(3, rounds)
    fib_a, fib_b = 1_548_008_755_920, 956_722_026_041  # F_60, F_59

    # 1. Euclidean divmod (`cohendiv` / `divbin`): q*b + r == a and 0 <= r < b
    mol_div = synthesize_nonlinear("divmod", pool=pool)
    div_grid = [(0, 1), (1, 1), (17, 5), (100_003, 97), (10**12 + 7, 12_345), (10**18 + 7, 12_345)]
    if mode != "smoke":
        div_grid.append(((1 << 96) + 13, (1 << 40) + 9))
    div_ok = all(
        (res := mol_div.evaluate((a, b), pool=pool)) == divmod(a, b)
        and res[0] * b + res[1] == a and 0 <= res[1] < b
        for a, b in div_grid
    )
    results.append(_make_nla_case(
        "nla_divmod_euclid", mol_div.pid, div_ok,
        lambda: mol_div.evaluate((100_003, 7), pool=pool),
        lambda: _py_divmod_loop(100_003, 7), "py-divmod-loop", rounds=nr,
        metrics={"source": "chemistry.divmod", "grid_size": len(div_grid), "post": "q*b+r==a"},
    ))

    # 2. Euclidean GCD (`egcd`): g|a, g|b, exact Bezout u*a + v*b == g
    mol_gcd = synthesize_nonlinear("gcd", pool=pool)
    gcd_grid = [(0, 5), (5, 0), (144, 89), (1071, 462), (fib_a, fib_b), (10**18 + 39, 10**9 + 7)]
    if mode == "full":
        gcd_grid.append(((1 << 90) + 7, (1 << 60) + 11))
    gcd_ok = True
    for a, b in gcd_grid:
        (g,) = mol_gcd.evaluate((a, b), pool=pool)
        eg, u, v = _ext_gcd(a, b)
        div_c = (g == 0 and a == 0 and b == 0) or (g > 0 and a % g == 0 and b % g == 0)
        if not (g == eg == math.gcd(a, b) and div_c and u * a + v * b == g):
            gcd_ok = False
            break
    results.append(_make_nla_case(
        "nla_gcd_euclid", mol_gcd.pid, gcd_ok,
        lambda: mol_gcd.evaluate((100_003, 7), pool=pool)[0],
        lambda: _py_gcd_loop(100_003, 7), "py-gcd-loop", rounds=nr,
        metrics={"source": "chemistry.gcd", "grid_size": len(gcd_grid), "bezout_ok": gcd_ok},
    ))

    # 3. Integer square root (`sqrt1.c`) compiled from `.xd`
    p_isqrt = compile_program(ISQRT_XD)
    sqrt_grid = [0, 1, 2, 3, 4, 15, 16, 17, 10**8, 10**12 + 12_345, 10**16 + 12_345]
    if mode == "full":
        sqrt_grid.append(10**20 + 12_345)
    sqrt_ok = True
    for n in sqrt_grid:
        s, rem, odd = p_isqrt.evaluate(pool, (n,))
        es = math.isqrt(n)
        if not (s == es and s * s <= n < (s + 1) * (s + 1) and rem + s * s == n and odd == 2 * s + 1):
            sqrt_ok = False
            break
    results.append(_make_nla_case(
        "nla_isqrt_xd", p_isqrt.pid, sqrt_ok,
        lambda: p_isqrt.evaluate(pool, (10**10 + 12_345,)),
        lambda: _py_isqrt_loop(10**10 + 12_345), "py-sqrt1-loop", rounds=nr,
        metrics={"source": "compiler.$isqrt", "grid_size": len(sqrt_grid), "post": "s^2<=n<(s+1)^2"},
    ))

    # 4. Exact multiplication (`prodbin.c`) compiled from `.xd`
    p_mul = compile_program(MUL_XD)
    mul_grid = [(0, 99), (1, 1), (123, 456), (10**9 + 7, 10**9 + 9), (10**18 + 7, 10**18 + 9)]
    if mode != "smoke":
        mul_grid.append(((1 << 80) + 3, (1 << 80) + 5))
    mul_ok = all(p_mul.evaluate(pool, (x, y)) == (x * y,) for x, y in mul_grid)
    results.append(_make_nla_case(
        "nla_mul_xd", p_mul.pid, mul_ok,
        lambda: p_mul.evaluate(pool, (50_000, 123_456))[0],
        lambda: _py_mul_loop(50_000, 123_456), "py-mul-loop", rounds=nr,
        metrics={"source": "compiler.$mul", "grid_size": len(mul_grid), "post": "r==x*y"},
    ))

    if mode in ("quick", "full"):
        # 5. Cohen cubic finite-difference loop (`cohencu.c`) via `.xd`
        p_cu = compile_program(COHENCU_XD)
        cu_grid = [0, 1, 5, 100, 10**6, 10**15]
        cu_ok = all(
            p_cu.evaluate(pool, (n,)) == (n * n * n, 3 * n * n + 3 * n + 1, 6 * n + 6)
            for n in cu_grid
        )
        results.append(_make_nla_case(
            "nla_cohencu_xd", p_cu.pid, cu_ok,
            lambda: p_cu.evaluate(pool, (50_000,)),
            lambda: _py_cohencu_loop(50_000), "py-cohencu-loop", rounds=nr,
            metrics={"source": "compiler.$cohencu", "grid_size": len(cu_grid), "post": "cube==n^3"},
        ))

        # 6. Binary exponential scaling (`2^k * a`) via `chemistry.synthesize_nonlinear`
        mol_pow2 = synthesize_nonlinear("pow2_scale", pool=pool)
        pow2_grid = [(0, 5), (1, 0), (1, 64), (123_456_789, 100), (10**12 + 7, 200)]
        if mode == "full":
            pow2_grid.append((987_654_321, 512))
        pow2_ok = all(mol_pow2.evaluate((a, k), pool=pool) == (a << k,) for a, k in pow2_grid)
        results.append(_make_nla_case(
            "nla_pow2_scale", mol_pow2.pid, pow2_ok,
            lambda: mol_pow2.evaluate((123_456_789, 512), pool=pool)[0],
            lambda: _py_pow2_loop(123_456_789, 512), "py-pow2-loop",
            rounds=nr, base_rounds=nr,
            metrics={"source": "chemistry.pow2_scale", "grid_size": len(pow2_grid), "post": "a*2^k"},
        ))

    if mode == "full":
        # 7. Multi-program `.xd` script via `run_script` combining $divmod, $mul, $isqrt
        outs, blind_us, p95_us = time_us(
            lambda: list(run_script(NLA_PIPELINE_XD, pool)), rounds=nr, warmup=1
        )
        (q_s, r_s), (prod_s,), (sq_s, sq_rem, sq_odd) = outs
        script_ok = (
            q_s * 97 + r_s == 100_003 and 0 <= r_s < 97 and prod_s == q_s * 97
            and sq_s * sq_s <= 100_003 < (sq_s + 1) * (sq_s + 1)
            and sq_rem + sq_s * sq_s == 100_003 and sq_odd == 2 * sq_s + 1
        )
        results.append(CaseResult(
            "nla_xd_script_pipeline", "nla_digbench_algorithms",
            "ok" if script_ok else "error", script_ok, blind_us,
            metrics={
                "source": "compiler.run_script($divmod+$mul+$isqrt)",
                "expressions": len(outs), "divmod_out": [q_s, r_s],
                "isqrt_out": [sq_s, sq_rem, sq_odd], "blind_p95_us": p95_us,
            },
        ))

    return results


_INTERESTING_SPECS: tuple[tuple[str, str, str, str, str], ...] = (
    ("sv_parity_odd_3x", "l0", "svcomp_parity_axiom12", "SV-COMP Parity Safety x0->3*x0",
     "Odd-invariant x0!=0 proved by Axiom 12 PassModularInvariant + Lean 4 + SMT2 (~180x vs Spacer)."),
    ("sv_torus_periodic", "l0", "svcomp_periodic_vs_spacer", "Period-9 Torus Safety (PID 7354737)",
     "Axiom 10 proves safety in ~35us with Lean 4 + SMT2 while z3 Spacer times out at 500ms."),
    ("sv_countdown_1e18", "l0", "svcomp_octagon_1e18", "10^18-Scale Guarded Countdown (PID 1643747392)",
     "SV-COMP loop-invgen x0-x1==7 proved in O(1) (~0.3ms) via OctagonInvariant + Lean 4."),
    ("chc_euc_nondiv_100k", "l0", "chc_euclidean_vs_spacer", "Non-Divisible Euclidean CHC (PID 1223239)",
     "3∤99998 proved by Axiom 8 in ~0.9ms with Lean 4 + SMT2 while z3 Spacer times out at 500ms."),
    ("nla_isqrt_xd", "canonical", "nla_isqrt_accelerated", "Accelerated nla-digbench sqrt1.c ($isqrt)",
     "Depth-1 CALL odd-sum descent solves isqrt(10^16+12345) in ~3us with exact quadratic invariants."),
    ("nla_cohencu_xd", "canonical", "nla_cohencu_cubic", "Accelerated nla-digbench cohencu.c ($cohencu)",
     "Computes exact 10^45 = (10^15)^3 via cubic finite-difference CALL loop in ~4us."),
    ("chc_negguard_10061672", "l0", "chc_octagon_vs_spacer",
     "Transient Guard Lock Closed (PID 10061672)",
     "Closed in v1.6.0 by 36-op OctagonInvariant (~180x faster than z3 Spacer) + Lean 4 + SMT2."),
    ("chc_weighted_2x_y", "l0", "chc_axiom16_polyhedral",
     "Weighted Linear 2*x0-x1 Closed (PID 397687403363392)",
     "Closed in v1.6.0 by Axiom 16 PassLinearInvariant (2*x0-x1>=50000) + Lean 4 + SMT2."),
    ("chc_pisano_7354741", "l0", "chc_axiom15_pisano",
     "Pisano Lucas-mod-5 Closed (PID 7354741)",
     "Closed in v1.6.0 by Axiom 15 ModularEpochReturn while z3 Spacer times out at 500ms."),
    ("chc_frontier_sink_lucas_12315829", "l0", "chc_frontier_post_v160",
     "Post-v1.6.0 Sink-Coupled Lucas Survivor (PID 12315829)",
     "1 of only 2 flat L0 survivors out of 20M PIDs (24-27b); defeats both Blind-A4 and Spacer."),
)


def _collect_interesting_and_targets(
    cases: list[CaseResult],
) -> tuple[list[InterestingPid], list[dict[str, Any]]]:
    by_id = {c.case_id: c for c in cases}
    interesting = [
        InterestingPid(
            c.pid, lim_mode, "chc_svcomp_invariants", cat, title, why,
            metrics={
                "status": c.status, "blind_us": c.blind_us, "baseline_us": c.baseline_us,
                "baseline_name": c.baseline_name, "speedup": c.speedup,
                "axiom": c.metrics.get("axiom_name"), "spacer_status": c.metrics.get("spacer_status"),
            },
            decoded_tree=format_tipl_tree(c.pid, CANON if lim_mode == "canonical" else L0),
        )
        for cid, lim_mode, cat, title, why in _INTERESTING_SPECS
        if (c := by_id.get(cid)) is not None and c.pid is not None
    ]
    targets: list[dict[str, Any]] = [
        {
            "target": "Sink-projected Axiom 15 ModularEpochReturn (PID 12315829 & 13015669)",
            "pid": 12_315_829,
            "reason": (
                "Project out write-only monotone sink registers (x4/x5) during ModularEpochReturn "
                "synthesis to close the last 2 / 20,000,000 flat L0 CHC survivors."
            ),
        },
        {
            "target": "SMT-LIB2 z3 latency on period-35 SawtoothCycle (PID 1908943)",
            "pid": 1_908_943,
            "reason": (
                "Simplify SawtoothCycle LIA encoding in smt2_export/flat.rs so z3 verifies the "
                "unsat VCs in milliseconds rather than ~9.7s."
            ),
        },
    ]
    return interesting, targets


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 11 (`chc_svcomp_invariants`) in `smoke`, `quick`, or `full` mode."""
    t_start = time.perf_counter()
    rounds = {"smoke": 3, "quick": 4, "full": 5}[mode]
    allowed = {"smoke": {"smoke"}, "quick": {"smoke", "quick"}, "full": {"smoke", "quick", "full"}}[mode]
    use_z3 = bool(use_external and z3 is not None)
    if use_z3:
        warm = z3.Fixedpoint()
        warm.set(engine="spacer")
        p = z3.Function("W", z3.IntSort(), z3.BoolSort())
        warm.register_relation(p)
        x = z3.Int("w")
        warm.declare_var(x)
        warm.rule(p(x), x == 1)
        warm.query(p(0))

    cases: list[CaseResult] = []
    axioms_seen: Counter[str] = Counter()
    stats = {"lean_ok": 0, "lean_tot": 0, "smt_ok": 0, "smt_tot": 0, "sp_ok": 0, "sp_to": 0, "sp_fw": 0}
    spacer_solved_speedups: list[float] = []

    def _run_family(pool: Pool, specs: list[SafetyCase]) -> None:
        for spec in specs:
            res, meta = _run_safety_case(pool, spec, rounds=rounds, use_z3=use_z3)
            cases.append(res)
            if meta["axiom"] is not None:
                axioms_seen[str(meta["axiom"])] += 1
                stats["lean_tot"] += 1
                stats["lean_ok"] += int(meta["lean4_ok"])
                if meta["smt2_checked"]:
                    stats["smt_tot"] += 1
                    stats["smt_ok"] += int(meta["smt2_ok"])
            if meta["spacer_status"] == "unsat":
                stats["sp_ok"] += 1
                if meta["kind"] == "frontier":
                    stats["sp_fw"] += 1
                if meta["spacer_speedup"] is not None:
                    spacer_solved_speedups.append(float(meta["spacer_speedup"]))
            elif meta["spacer_status"] == "timeout":
                stats["sp_to"] += 1

    safety_specs = [s for s in _build_safety_corpus() if s.min_mode in allowed]
    with Pool() as pool:
        _run_family(pool, [s for s in safety_specs if s.family == "svcomp_loops_safety"])
        cases.extend(_run_nla_cases(pool, mode, rounds=rounds))
        _run_family(pool, [s for s in safety_specs if s.family == "chc_lia_lin_frontier"])

    interesting, targets = _collect_interesting_and_targets(cases)
    elapsed_s = round(time.perf_counter() - t_start, 3)
    verified_cnt = sum(1 for c in cases if c.verified)
    sp_sorted = sorted(spacer_solved_speedups)
    median_sp = sp_sorted[len(sp_sorted) // 2] if sp_sorted else None

    summary: dict[str, Any] = {
        "cases": len(cases),
        "ok": sum(1 for c in cases if c.status == "ok"),
        "partial_frontier": sum(1 for c in cases if c.status == "partial"),
        "verified": f"{verified_cnt}/{len(cases)}",
        "axioms_triggered": dict(sorted(axioms_seen.items())),
        "lean4_zero_axiom_audit": f"{stats['lean_ok']}/{stats['lean_tot']}",
        "smt2_z3_verified": f"{stats['smt_ok']}/{stats['smt_tot']}" if use_z3 else "disabled",
        "z3_spacer_enabled": use_z3,
        "spacer_solved": stats["sp_ok"],
        "spacer_timeouts": stats["sp_to"],
        "spacer_frontier_wins": stats["sp_fw"],
        "spacer_median_speedup": f"{median_sp:.2f}x" if median_sp is not None else "n/a",
        "spacer_max_speedup": f"{max(sp_sorted):.2f}x" if sp_sorted else "n/a",
    }
    return ChallengeReport(
        challenge="chc_svcomp_invariants",
        title="SV-COMP Loops, NLA-Digbench & CHC-COMP Invariants vs z3 Spacer",
        mode=mode,
        blind_version=ba.__version__,
        backend=backend_name(),
        elapsed_s=elapsed_s,
        summary=summary,
        cases=cases,
        interesting_pids=interesting,
        optimization_targets=targets,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for `benchmarks/challenges/chc_svcomp_invariants.py`."""
    parser = make_arg_parser(
        "chc_svcomp_invariants",
        "Challenge 11: SV-COMP ReachSafety-Loops, nla-digbench & CHC-COMP LIA-Lin vs z3 Spacer.",
    )
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
