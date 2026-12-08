"""Challenge 2 (`tpdb_loops`): Termination & Non-Termination of Integer Counter Loops.

Benchmarks Blind-A4 v1.4.0+ on a curated `termCOMP` / `TPDB` / `LoAT`-style corpus of
canonical TIPL counter loops spanning:
- Terminating lexicographic / subtractive GCD / resource / Euclidean draining loops
  (verified against `oracle.py` and exact closed-form bounds up to `T = 2^140`),
- All 7 non-termination proof axiom families (`NoReachableConsumer`, `FarkasDual`,
  `ModularInvariant` [with pass-level vs per-op gap surfaced], `RecurrentGuardLock`,
  `OctagonInvariant`, Axiom 8 `EuclideanDivisibility`, Axiom 9 `GeometricSaturation`),
- Zero-`axiom` / zero-`sorry` Lean 4 proof export auditing for every proven `Never` case,
- Optional live `z3` Farkas-LP and bounded-model-checking (`z3-bmc`) baselines,
- Genuine unproven `GeneralL0` non-halting frontier specimens (`7354737`, `7354741`,
  `3342217`, `6686005`, 4-step guard-lock chain) surfaced as optimization targets.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
PYTHON_SRC = REPO_ROOT / "python"
if str(PYTHON_SRC) not in sys.path:
    sys.path.insert(0, str(PYTHON_SRC))

import blind_a4 as ba  # noqa: E402
from blind_a4 import Pool  # noqa: E402
from blind_a4.oracle import oracle_evaluate  # noqa: E402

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
HUGE_T96 = 1 << 96
HUGE_T140 = 1 << 140
Z3_TIMEOUT_MS = 500


@dataclass(frozen=True)
class LoopCase:
    """Declarative specification for one TPDB-style counter-loop benchmark case."""

    case_id: str
    family: str
    kind: str  # "terminating" | "never" | "frontier"
    min_mode: str  # "smoke" | "quick" | "full"
    sv: int
    init: tuple[int, ...]
    horizon: int
    pid: int | None = None
    tree: tuple[Any, ...] | None = None
    expected_step: int | None = None
    expected_axiom: str | None = None
    oracle_steps: int = 80
    z3_mode: str | None = None  # "farkas" | "bmc" | None
    note: str = ""


def _subtractive_gcd_steps(a: int, b: int) -> int:
    """Exact halting step for PID 518858 `(x0,x1)->x2; x0->x1; x2->x0` with `init=[a,b,0]`, `sv=0`."""
    steps = 0
    while a > 0:
        if b == 0:
            return steps + 1
        if a >= b:
            q, r = divmod(a, b)
            steps += q
            a, b = b, r
        else:
            return steps + 2
    return steps


def _resolve_case(spec: LoopCase) -> tuple[int, tuple[int, ...], int, tuple[Any, ...]]:
    """Resolve `spec` to `(pid, canonical_init, canonical_sv, decoded_tree)` respecting `order`."""
    if spec.pid is not None:
        return spec.pid, spec.init, spec.sv, ba.decode(spec.pid, limits=L0)
    assert spec.tree is not None, f"case {spec.case_id} missing both pid and tree"
    pid, order = ba.encode(spec.tree, limits=L0)
    inv = {orig: idx for idx, orig in enumerate(order)}
    canon_init = tuple(spec.init[orig] for orig in order)
    return pid, canon_init, inv[spec.sv], ba.decode(pid, limits=L0)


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
    """Audit Lean 4 export for zero `axiom`, zero `sorry`, and exact `theorem never_zero`."""
    if not isinstance(lean4_src, str) or not lean4_src:
        return False, {"lean4_ok": False, "lean4_lines": 0, "lean4_bytes": 0}
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
    has_thm = "theorem never_zero" in lean4_src and sig in lean4_src
    has_ns = "namespace BlindA4Cert" in lean4_src and "end BlindA4Cert" in lean4_src
    has_axiom = ("axiom " in lean4_src) or ("\naxiom" in lean4_src)
    has_sorry = ("sorry" in lean4_src) or ("admit" in lean4_src)
    ok = has_thm and has_ns and (not has_axiom) and (not has_sorry)
    return ok, {
        "lean4_ok": ok,
        "lean4_theorem": has_thm,
        "lean4_zero_axiom": not has_axiom,
        "lean4_zero_sorry": not has_sorry,
        "lean4_lines": len(lean4_src.splitlines()),
        "lean4_bytes": len(lean4_src),
    }


def _reachable_ops(tree: tuple[Any, ...], width: int, init: tuple[int, ...]) -> list[Any]:
    """Exact monotone Boolean support closure over flat L0 TIPL ops."""
    pos = [v > 0 for v in init] + [False] * max(0, width - len(init))
    active = [False] * len(tree)
    changed = True
    while changed:
        changed = False
        for idx, (srcs, guards, tgts) in enumerate(tree):
            if active[idx]:
                continue
            if all(pos[s] for s in srcs) and all(pos[g] for g in guards):
                active[idx] = True
                changed = True
                for t in tgts:
                    if not pos[t]:
                        pos[t] = True
    return [op for op, on in zip(tree, active) if on]


def _z3_farkas_check(
    tree: tuple[Any, ...], width: int, init: tuple[int, ...], sv: int, timeout_ms: int = Z3_TIMEOUT_MS
) -> tuple[str, float]:
    """Search for an integer Farkas separating hyperplane `y . delta >= 0, y . x0 > 0` in z3."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    ys = [z3.Int(f"y_{i}") for i in range(width)]
    solver.add(ys[sv] >= 1)
    for i in range(width):
        if i != sv:
            solver.add(ys[i] <= 0)
    solver.add(z3.Sum([ys[i] * init[i] for i in range(width)]) > 0)
    for srcs, _guards, tgts in _reachable_ops(tree, width, init):
        delta = [0] * width
        for s in srcs:
            delta[s] -= 1
        for t in tgts:
            delta[t] += 1
        terms = [ys[i] * delta[i] for i in range(width) if delta[i] != 0]
        if terms:
            solver.add(z3.Sum(terms) >= 0)
    status = str(solver.check())
    return status, round((time.perf_counter_ns() - t0) / 1000.0, 2)


def _z3_bmc_first_zero(
    tree: tuple[Any, ...],
    width: int,
    init: tuple[int, ...],
    sv: int,
    max_steps: int,
    timeout_ms: int = Z3_TIMEOUT_MS,
) -> tuple[int | None, float]:
    """Exact step-by-step bounded model check in `z3.Solver()` for `x[sv] == 0`."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    if init[sv] == 0:
        return 0, round((time.perf_counter_ns() - t0) / 1000.0, 2)
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    cur = [z3.IntVal(v) for v in init]
    found: int | None = None
    for step in range(1, max_steps + 1):
        nxt = list(cur)
        for srcs, guards, tgts in tree:
            amt = (
                nxt[srcs[0]]
                if len(srcs) == 1
                else z3.If(nxt[srcs[0]] <= nxt[srcs[1]], nxt[srcs[0]], nxt[srcs[1]])
            )
            if guards:
                amt = z3.If(z3.And([nxt[g] > 0 for g in guards]), amt, z3.IntVal(0))
            for s in srcs:
                nxt[s] = nxt[s] - amt
            for t in tgts:
                nxt[t] = nxt[t] + amt
        st = [z3.Int(f"x_{step}_{i}") for i in range(width)]
        for i in range(width):
            solver.add(st[i] == nxt[i])
        cur = st
        solver.push()
        solver.add(cur[sv] == 0)
        res = solver.check()
        solver.pop()
        if res == z3.sat:
            found = step
            break
        if res == z3.unknown:
            break
    return found, round((time.perf_counter_ns() - t0) / 1000.0, 2)


def _build_corpus() -> list[LoopCase]:
    """Build the curated 34-case corpus (`smoke`=12, `quick`=20, `full`=34)."""
    p130 = 1 << 130
    euc_a, euc_c, euc_q = p130 + 7, p130 + 11, (1 << 129) + 12_345
    euc_s = euc_a + euc_c
    gcd_a, gcd_b = (1 << 90) + 7, 10**9 + 3
    gcd_step = _subtractive_gcd_steps(gcd_a, gcd_b)
    res96_c = (1 << 96) + 1

    # Canonical custom trees (encoded via `ba.encode(..., limits=L0)` with order remap)
    t_nrc = (((0,), (2,), (1,)), ((1,), (), (0,)))
    t_f2 = (((0, 1), (), (2,)), ((1, 2), (), (0,)))
    t_f3 = (((0, 1), (), (2,)), ((2, 3), (), (4,)), ((0, 4), (), (5,)))
    t_m2 = (((1,), (), (0, 2)), ((2,), (), (0,)), ((0,), (3,), ()))
    t_m3 = (((1,), (), (0, 2)), ((2,), (), (0, 3)), ((3,), (), (0,)), ((0,), (4,), ()))
    t_g1 = (((1,), (), ()), ((0, 2), (1, 3), (4,)))
    t_g2 = (((0, 2), (1,), (3,)), ((3,), (1,), (2,)), ((1,), (), ()), ((4,), (), (1,)))
    t_g3 = t_g2 + (((5,), (), (4,)),)
    t_g4 = t_g3 + (((6,), (), (5,)),)

    c = LoopCase
    return [
        # 1. Terminating draining / GCD / Euclidean loops
        c("term_gcd_518858_small", "terminating_drain", "terminating", "smoke", 0, (100, 35, 0),
          1_000, pid=518858, expected_step=10, z3_mode="bmc",
          note="Subtractive GCD halting at t=10 (oracle + z3-bmc verified)"),
        c("term_res_1771_huge", "terminating_drain", "terminating", "smoke", 2, (7, 5, 10**18 + 11),
          HUGE_T96, pid=1771, expected_step=83_333_333_333_333_335,
          note="Resource loop draining 10^18+11 by 12/step at T=2^96"),
        c("term_euc_1223239_div", "terminating_drain", "terminating", "smoke", 2, (1, 1003, 3),
          10**9, pid=1223239, expected_step=252, z3_mode="bmc",
          note="Divisible Euclidean descent (a+c)|(b-c) halting at exact t=252"),
        c("term_gcd_518858_huge", "terminating_drain", "terminating", "quick", 0, (gcd_a, gcd_b, 0),
          HUGE_T96, pid=518858, expected_step=gcd_step,
          note="2^90-scale subtractive GCD halting at t=1.237e18 in O(log n)"),
        c("term_res_1771_small", "terminating_drain", "terminating", "quick", 2, (3, 2, 100),
          1_000, pid=1771, expected_step=20, z3_mode="bmc",
          note="Resource loop draining 100 by 5/step (oracle + z3-bmc verified)"),
        c("term_euc_1223239_2p130", "terminating_drain", "terminating", "full", 2,
          (euc_a, euc_c + euc_q * euc_s, euc_c), HUGE_T140, pid=1223239, expected_step=euc_q + 2,
          note="2^130-scale exact divisible Euclidean halting at t=2^129+12347"),
        c("term_res_1771_2p96", "terminating_drain", "terminating", "full", 2, (2, 3, res96_c),
          HUGE_T96, pid=1771, expected_step=(res96_c + 4) // 5,
          note="2^96-scale resource loop draining 2^96+1 by 5/step"),
        c("term_torus_7354737_primes", "terminating_drain", "terminating", "full", 0, (2, 3, 5, 7),
          1_000, pid=7354737, expected_step=2, z3_mode="bmc",
          note="Torus oscillator on [2,3,5,7] hits x0=0 at t=2 (period-17 orbit)"),
        # 2. Support & Farkas dual separating hyperplanes
        c("never_nrc_guarded", "never_support_farkas", "never", "smoke", 0, (5, 3, 0), HUGE_T96,
          tree=t_nrc, expected_axiom="NoReachableConsumer", z3_mode="farkas",
          note="Monotone Boolean support closure: dead guard x2=0 blocks consumer"),
        c("never_farkas_pid2", "never_support_farkas", "never", "smoke", 0, (3, 2), HUGE_T96,
          pid=2, expected_axiom="FarkasDual", z3_mode="farkas",
          note="Minimal continuous-VASS Farkas separator y=[1,-1], y.x0=1 > 0"),
        c("never_farkas_2op_coupled", "never_support_farkas", "never", "quick", 0, (7, 2, 1),
          HUGE_T96, tree=t_f2, expected_axiom="FarkasDual", z3_mode="farkas",
          note="2-op coupled draining loop with exact Farkas hyperplane"),
        c("never_farkas_3op_chain", "never_support_farkas", "never", "full", 0, (20, 3, 2, 5, 1, 0),
          HUGE_T96, tree=t_f3, expected_axiom="FarkasDual", z3_mode="farkas",
          note="3-op 6-var draining counter loop proved via y=[1,-2,-1,0,-1,0]"),
        c("never_farkas_huge_2p96", "never_support_farkas", "never", "full", 0,
          (HUGE_T96 + 7, HUGE_T96 + 3), HUGE_T96, pid=2, expected_axiom="FarkasDual",
          z3_mode="farkas", note="2^96-scale big-int Farkas proof y.x0 = 4 > 0"),
        # 3. Modular residue-preserving loops
        c("never_modular_parity2", "never_modular", "never", "smoke", 0, (3, 5, 0, 0), HUGE_T96,
          tree=t_m2, expected_axiom="NoReachableConsumer", z3_mode="farkas",
          note="Canonical +2*x1 parity loop (x0=3 mod 2); per-op ModularInvariant preempted"),
        c("never_modular_parity3", "never_modular", "never", "full", 0, (4, 2, 0, 0, 0), HUGE_T96,
          tree=t_m3, expected_axiom="NoReachableConsumer", z3_mode="farkas",
          note="Canonical +3*x1 mod-3 residue loop (x0=4 == 1 mod 3)"),
        # 4. LoAT-style RecurrentGuardLock loops
        c("never_guard_lock_1step", "never_guard_lock", "never", "smoke", 0, (2, 3, 10, 5, 0),
          HUGE_T96, tree=t_g1, expected_axiom="RecurrentGuardLock", z3_mode="farkas",
          note="1-step consumer lockout (x0=2 < x2=10 defeats Farkas; guard dies at t=1)"),
        c("never_guard_lock_2step", "never_guard_lock", "never", "quick", 0, (10, 1, 2, 0, 1),
          HUGE_T96, tree=t_g2, expected_axiom="RecurrentGuardLock", z3_mode="farkas",
          note="2-step recurrent guard lockout with live x2<->x3 refill defeating Farkas"),
        c("never_guard_lock_3step", "never_guard_lock", "never", "full", 0, (10, 1, 2, 0, 1, 1),
          HUGE_T96, tree=t_g3, expected_axiom="RecurrentGuardLock",
          note="3-step guard-lock chain hitting current cvass_never prefix limit"),
        # 5. Octagon DBM invariant loops
        c("never_octagon_2761", "never_octagon", "never", "smoke", 0, (2, 2, 2), HUGE_T96,
          pid=2761, expected_axiom="OctagonInvariant", z3_mode="farkas",
          note="Coupled DBM invariant on PID 2761 defeating linear Farkas"),
        c("never_octagon_1223239", "never_octagon", "never", "quick", 2, (1, 2, 3), HUGE_T96,
          pid=1223239, expected_axiom="OctagonInvariant", z3_mode="farkas",
          note="PID 1223239 on [1,2,3] sv=2 closed directly by Octagon DBM"),
        c("never_octagon_2797", "never_octagon", "never", "full", 0, (2, 2, 2, 2), HUGE_T96,
          pid=2797, expected_axiom="OctagonInvariant",
          note="4-var GuardFlowD0 PID 2797 closed by Octagon DBM"),
        c("never_octagon_2548519", "never_octagon", "never", "full", 0, (2, 3, 5, 7), HUGE_T96,
          pid=2548519, expected_axiom="OctagonInvariant",
          note="Double-Euclidean PID 2548519 on [2,3,5,7] sv=0 closed by Octagon"),
        # 6. Axiom 8 (EuclideanDivisibility) & Axiom 9 (GeometricSaturation)
        c("never_euc_1223239", "never_parametric_euc_geo", "never", "smoke", 2, (1, 3, 2), HUGE_T96,
          pid=1223239, expected_axiom="EuclideanDivisibility", z3_mode="farkas",
          note="Axiom 8 EuclideanDivisibility: (1+2) does not divide (3-2) -> period-2"),
        c("never_geo_1741759", "never_parametric_euc_geo", "never", "smoke", 0,
          (1, 1, p130 + 4, 1), HUGE_T140, pid=1741759, expected_axiom="GeometricSaturation",
          note="Axiom 9 GeometricSaturation: 2^130 doubling-to-affine saturation"),
        c("never_euc_2548519_dbl", "never_parametric_euc_geo", "never", "quick", 2,
          (1, 100, 2, 100), HUGE_T96, pid=2548519, expected_axiom="EuclideanDivisibility",
          note="Axiom 8 double-Euclidean alternating machine PID 2548519 sv=2"),
        c("never_geo_2440309_fib", "never_parametric_euc_geo", "never", "quick", 0,
          (1, 1, p130 + 4, 1), HUGE_T140, pid=2440309, expected_axiom="GeometricSaturation",
          note="Axiom 9 Fibonacci-to-saturation PID 2440309 at 2^130 scale"),
        c("never_euc_1908943_saw", "never_parametric_euc_geo", "never", "full", 2, (1, 2, 100, 3),
          10**18, pid=1908943, expected_axiom="EuclideanDivisibility",
          note="Axiom 8 parametric-period SawtoothCycle (period 35) on PID 1908943"),
        c("never_euc_1223239_2p130", "never_parametric_euc_geo", "never", "full", 2,
          (euc_a, euc_c + euc_q * euc_s + 5, euc_c), HUGE_T140, pid=1223239,
          expected_axiom="EuclideanDivisibility",
          note="Axiom 8 O(1)-size zero-axiom Lean 4 proof for q > 2^129 descent"),
        c("never_geo_2292457_p2", "never_parametric_euc_geo", "never", "full", 0,
          (1, 1, p130 + 4, 1), HUGE_T140, pid=2292457, expected_axiom="GeometricSaturation",
          note="Axiom 9 period-2 affine-drift saturation on PID 2292457"),
        # 7. Genuine unproven non-halting frontier specimens
        c("frontier_torus_7354737", "frontier_unproven", "frontier", "smoke", 0, (5, 7, 11, 13),
          10**6, pid=7354737, oracle_steps=120,
          note="GeneralL0 torus oscillator (period 9, min x0=1 > 0); prove_never=None"),
        c("frontier_pisano_7354741", "frontier_unproven", "frontier", "smoke", 0, (1, 6, 4, 1),
          5_000, pid=7354741, oracle_steps=150,
          note="Pisano modular Fibonacci Lucas-mod-5 witness (M_k mod 5 != 0); prove_never=None"),
        c("frontier_fib_3342217", "frontier_unproven", "frontier", "quick", 2, (1, 1, 1, 1), 250,
          pid=3342217, oracle_steps=120,
          note="Ungraded GeneralL0 golden-ratio phi^t exponential growth; prove_never=None"),
        c("frontier_pell_6686005", "frontier_unproven", "frontier", "full", 2, (1, 1, 1, 1), 200,
          pid=6686005, oracle_steps=100,
          note="Ungraded GeneralL0 Pell silver-ratio (1+sqrt(2))^t growth; prove_never=None"),
        c("frontier_guard_lock_4step", "frontier_unproven", "frontier", "full", 0,
          (10, 1, 2, 0, 1, 1, 1), 10_000, tree=t_g4, oracle_steps=60,
          note="4-step guard-lock chain exceeding current 3-step cvass_never prefix cap"),
    ]


def _cases_for_mode(mode: str) -> list[LoopCase]:
    allowed = {"smoke": {"smoke"}, "quick": {"smoke", "quick"}, "full": {"smoke", "quick", "full"}}[mode]
    return [spec for spec in _build_corpus() if spec.min_mode in allowed]


def _run_one_case(
    pool: Pool, spec: LoopCase, *, rounds: int, use_z3: bool
) -> tuple[CaseResult, dict[str, Any]]:
    pid, init, sv, tree = _resolve_case(spec)
    info = pool.inspect(pid, limits=L0)
    width = int(info["width"])
    engine_classes = [comp["engine_class"] for comp in info["components"]]
    ap = pool.analyze(pid, limits=L0)
    init_list = list(init)
    metrics: dict[str, Any] = {
        "sv": sv,
        "width": width,
        "engine_classes": engine_classes,
        "horizon": spec.horizon,
        "note": spec.note,
    }
    baseline_us: float | None = None
    baseline_name: str | None = None
    speedup: float | None = None

    if spec.kind == "terminating":
        fz, p50_us, p95_us = time_us(
            lambda: ap.first_zero_until(init_list, spec.horizon, sv), rounds=rounds, warmup=1
        )
        step = int(fz.step) if fz.step is not None else None
        ok = fz.kind == "found" and step == spec.expected_step
        if ok and spec.expected_step is not None and spec.expected_step <= 300:
            _, _, o_fz, o_term = oracle_evaluate(tree, init, steps=spec.expected_step, stop_variable=sv)
            ok = o_term and o_fz == spec.expected_step
            metrics["oracle_verified"] = ok
        elif ok:
            neg_ctrl = ba.prove_never(pid, init_list, sv, limits=L0, lean4=False) is None
            ok = ok and neg_ctrl
            metrics["negative_ctrl_ok"] = neg_ctrl
        metrics.update({"fz_kind": fz.kind, "step": step, "blind_p95_us": p95_us})

        if use_z3 and spec.z3_mode == "bmc" and spec.expected_step is not None:
            z_step, z_us = _z3_bmc_first_zero(tree, width, init, sv, spec.expected_step + 4)
            metrics["z3_bmc_step"] = z_step
            if z_step == spec.expected_step:
                baseline_us, baseline_name = z_us, "z3-bmc"
                speedup = round(z_us / max(p50_us, 0.01), 2)

        return (
            CaseResult(
                case_id=spec.case_id,
                family=spec.family,
                status="ok" if ok else "error",
                verified=ok,
                blind_us=p50_us,
                baseline_us=baseline_us,
                baseline_name=baseline_name,
                speedup=speedup,
                pid=pid,
                metrics=metrics,
            ),
            {"pid": pid, "axiom": None, "lean4_ok": False},
        )

    if spec.kind == "never":
        pn, p50_us, p95_us = time_us(
            lambda: ba.prove_never(pid, init_list, sv, limits=L0, lean4=True), rounds=rounds, warmup=1
        )
        ax = _axiom_name(pn)
        lean_ok, lean_metrics = _audit_lean4(pn.get("lean4") if pn else None, sv)
        _, _, _, o_term = oracle_evaluate(tree, init, steps=spec.oracle_steps, stop_variable=sv)
        fz = ap.first_zero_until(init_list, min(spec.horizon, 10**9), sv)
        ax_match = spec.expected_axiom is None or ax == spec.expected_axiom
        ok = (pn is not None) and lean_ok and (not o_term) and (fz.kind != "found") and ax_match
        metrics.update(lean_metrics)
        metrics.update(
            {
                "axiom_name": ax,
                "expected_axiom": spec.expected_axiom,
                "fz_kind": fz.kind,
                "oracle_nonzero_steps": spec.oracle_steps,
                "blind_p95_us": p95_us,
            }
        )
        if use_z3 and spec.z3_mode == "farkas":
            z_status, z_us = _z3_farkas_check(tree, width, init, sv)
            metrics.update({"z3_farkas_status": z_status, "z3_farkas_us": z_us})
            if z_status == "sat":
                baseline_us, baseline_name = z_us, "z3-farkas"
                speedup = round(z_us / max(p50_us, 0.01), 2)

        return (
            CaseResult(
                case_id=spec.case_id,
                family=spec.family,
                status="ok" if ok else "error",
                verified=ok,
                blind_us=p50_us,
                baseline_us=baseline_us,
                baseline_name=baseline_name,
                speedup=speedup,
                pid=pid,
                metrics=metrics,
            ),
            {"pid": pid, "axiom": ax, "lean4_ok": lean_ok},
        )

    # Frontier unproven non-halting specimen
    f_rounds = max(2, rounds // 2)
    pn, pn_us, _ = time_us(
        lambda: ba.prove_never(pid, init_list, sv, limits=L0, lean4=False), rounds=f_rounds, warmup=1
    )
    fz, fz_p50_us, fz_p95_us = time_us(
        lambda: ap.first_zero_until(init_list, spec.horizon, sv), rounds=f_rounds, warmup=1
    )
    _, _, _, o_term = oracle_evaluate(tree, init, steps=spec.oracle_steps, stop_variable=sv)
    verified = (pn is None) and (fz.kind != "found") and (not o_term)
    metrics.update(
        {
            "prove_never_us": pn_us,
            "prove_never_axiom": _axiom_name(pn),
            "fz_kind": fz.kind,
            "oracle_nonzero_steps": spec.oracle_steps,
            "blind_p95_us": fz_p95_us,
        }
    )
    return (
        CaseResult(
            case_id=spec.case_id,
            family=spec.family,
            status="partial" if verified else "error",
            verified=verified,
            blind_us=fz_p50_us,
            pid=pid,
            metrics=metrics,
        ),
        {"pid": pid, "axiom": None, "lean4_ok": False},
    )


_INTERESTING_SPECS: tuple[tuple[str, str, str, str], ...] = (
    ("never_euc_1223239", "axiom8_euclidean", "Euclidean Divisibility Descent (PID 1223239)",
     "Non-divisible (1+2) ∤ (3-2) defeats Farkas/Octagon; proved by Axiom 8 + zero-axiom Lean 4."),
    ("never_geo_1741759", "axiom9_geometric", "Geometric Saturation at 2^130 (PID 1741759)",
     "Exponential doubling saturating to affine drift at 2^130; proved by Axiom 9 + Lean 4."),
    ("never_euc_2548519_dbl", "axiom8_double_euclidean", "Double-Euclidean Core (PID 2548519)",
     "Minimal 2-delta alternating Euclidean machine closed by Axiom 8 + zero-axiom Lean 4."),
    ("never_euc_1908943_saw", "axiom8_sawtooth", "Parametric-Period Sawtooth (PID 1908943)",
     "Period-35 sawtooth cycle closed in O(1) at T=10^18 by Axiom 8 + Lean 4."),
    ("never_octagon_2761", "axiom5_octagon", "Coupled Difference-Bound Octagon (PID 2761)",
     "Defeats continuous-VASS Farkas LP (z3-farkas unsat); closed by Octagon DBM + Lean 4."),
    ("never_guard_lock_1step", "axiom4_guard_lock", "LoAT Recurrent Guard Lock (PID 865)",
     "Consumer guard dies at t=1 before sv drains; defeats linear Farkas LP (z3 unsat)."),
    ("never_farkas_pid2", "axiom2_farkas", "Minimal Farkas Hyperplane (PID 2)",
     "Canonical y=[1,-1] continuous-VASS separator with zero-axiom Lean 4 proof."),
    ("frontier_torus_7354737", "frontier_unproven", "Unproven Torus Oscillator (PID 7354737)",
     "GeneralL0 period-9 non-zero orbit on [5,7,11,13] sv=0: first_zero=never yet prove_never=None."),
    ("frontier_pisano_7354741", "frontier_unproven", "Unproven Pisano Lucas-mod-5 (PID 7354741)",
     "GeneralL0 Lucas-mod-5 residue invariant on [1,6,4,1] sv=0: never zero, prove_never=None."),
    ("frontier_fib_3342217", "frontier_unproven", "Unproven Golden-Ratio Growth (PID 3342217)",
     "Ungraded GeneralL0 phi^t exponential growth on [1,1,1,1] sv=2: prove_never=None."),
    ("frontier_guard_lock_4step", "frontier_unproven", "4-Step Guard-Lock Prefix Cap",
     "Consumer guard dies at t=4, exceeding cvass_never's hardcoded 3-step prefix cap."),
)


def _collect_interesting_and_targets(
    cases: list[CaseResult],
) -> tuple[list[InterestingPid], list[dict[str, Any]]]:
    by_id = {c.case_id: c for c in cases}
    interesting = [
        InterestingPid(
            pid=c.pid,
            mode="l0",
            challenge="tpdb_loops",
            category=cat,
            title=title,
            why_interesting=why,
            metrics={
                "status": c.status,
                "blind_us": c.blind_us,
                "axiom": c.metrics.get("axiom_name"),
                "lean4_lines": c.metrics.get("lean4_lines"),
            },
            decoded_tree=format_tipl_tree(c.pid, L0),
        )
        for cid, cat, title, why in _INTERESTING_SPECS
        if (c := by_id.get(cid)) is not None and c.pid is not None
    ]
    targets: list[dict[str, Any]] = [
        {
            "target": "PID 7354737 (Torus Oscillator, GeneralL0)",
            "pid": 7354737,
            "reason": (
                "Periodic orbit certificate axiom needed: on [5,7,11,13] sv=0, period is 9 with "
                "min(x0)=1 > 0 (`first_zero_until` proves `never`), yet `prove_never` returns None."
            ),
        },
        {
            "target": "PID 7354741 (Pisano Modular Fibonacci, GeneralL0)",
            "pid": 7354741,
            "reason": (
                "Epoch-level modular residue invariant needed: on [1,6,4,1] sv=0, M_k mod 5 avoids 0 "
                "forever via Lucas-mod-5 recurrence, defeating all 7 current axioms."
            ),
        },
        {
            "target": "ModularInvariant pass-level lattice upgrade",
            "reason": (
                "TIPL enforces disjoint unique roles per instruction (|d| <= 1), so per-op "
                "gcd(|d|) >= 2 in `find_modular_never_cert` is unreachable on canonical PIDs. "
                "Lifting to pass-level net-step affine-lattice congruence unlocks true Mod-m proofs."
            ),
        },
        {
            "target": "Ungraded exponential GeneralL0 (PID 3342217 / 6686005)",
            "pid": 3342217,
            "reason": (
                "Nonlinear Perron-Frobenius / Lyapunov cone witness needed for ungraded golden-ratio "
                "(3342217) and Pell (6686005) machines where `prove_never` returns None."
            ),
        },
        {
            "target": "RecurrentGuardLock >3-step prefix & Octagon i128 PyO3 serialization",
            "reason": (
                "Raise `cvass_never` guard-lock prefix search past 3 steps (verifier allows <=16), "
                "and serialize `OctagonBound.rhs_const: i128` as string in `blind-py/inspect_py.rs` "
                "to avoid `serde_json` `number out of range` panic on 63..127-bit inputs."
            ),
        },
    ]
    return interesting, targets


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 2 (`tpdb_loops`) in `smoke`, `quick`, or `full` mode."""
    t_start = time.perf_counter()
    rounds = {"smoke": 3, "quick": 5, "full": 7}[mode]
    use_z3 = bool(use_external and z3 is not None)
    if use_z3:
        warm = z3.Solver()
        warm.add(z3.Int("w") > 0)
        warm.check()

    cases: list[CaseResult] = []
    axioms_seen: Counter[str] = Counter()
    lean4_passed = lean4_total = 0
    z3_speedups: list[float] = []

    with Pool() as pool:
        for spec in _cases_for_mode(mode):
            res, meta = _run_one_case(pool, spec, rounds=rounds, use_z3=use_z3)
            cases.append(res)
            if meta["axiom"] is not None:
                axioms_seen[str(meta["axiom"])] += 1
                lean4_total += 1
                if meta["lean4_ok"]:
                    lean4_passed += 1
            if res.speedup is not None:
                z3_speedups.append(res.speedup)

    interesting, targets = _collect_interesting_and_targets(cases)
    elapsed_s = round(time.perf_counter() - t_start, 3)
    verified_cnt = sum(1 for c in cases if c.verified)
    z3_sorted = sorted(z3_speedups)
    median_sp = z3_sorted[len(z3_sorted) // 2] if z3_sorted else None

    summary: dict[str, Any] = {
        "cases": len(cases),
        "ok": sum(1 for c in cases if c.status == "ok"),
        "partial_frontier": sum(1 for c in cases if c.status == "partial"),
        "verified": f"{verified_cnt}/{len(cases)}",
        "axioms_triggered": dict(sorted(axioms_seen.items())),
        "lean4_zero_axiom_audit": f"{lean4_passed}/{lean4_total}",
        "z3_enabled": use_z3,
        "z3_compared": len(z3_speedups),
        "z3_median_speedup": f"{median_sp:.2f}x" if median_sp is not None else "n/a",
        "z3_max_speedup": f"{max(z3_speedups):.2f}x" if z3_speedups else "n/a",
    }
    return ChallengeReport(
        challenge="tpdb_loops",
        title="Termination & Non-Termination of Integer Counter Loops (TPDB / LoAT-Style)",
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
    """CLI entry point for `benchmarks/challenges/tpdb_loops.py`."""
    parser = make_arg_parser(
        "tpdb_loops",
        "Challenge 2: Termination & Non-Termination of Integer Counter Loops (TPDB / LoAT-style).",
    )
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
