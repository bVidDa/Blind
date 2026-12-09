"""Challenge 5: Busy Beaver Ladder BB_TIPL(b) & Collatz / FRACTRAN Counter Cryptids.

Three benchmark families exercising Blind-A4's frontier analyzer, verifier, and SIMD census:
- Family A (``known_tipl_cryptids``): Exact verification of landmark L0 & Canonical specimens.
- Family B (``encoded_collatz_fractran``): Canonically encoded FRACTRAN 3/2 & Collatz/Syracuse PIDs.
- Family C (``bb_ladder_and_hunter``): Exact tiny BB_TIPL(b) ladder + AVX2 SIMD frontier hunter.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
for _p in (str(_REPO_ROOT), str(_REPO_ROOT / "python")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_a4 as ba  # noqa: E402
from blind_a4 import Call, Limits  # noqa: E402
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

CHALLENGE_ID = "cryptid_beaver"
CHALLENGE_TITLE = "Busy Beaver Ladder BB_TIPL(b) & Collatz / FRACTRAN Counter Cryptids"
_L0 = limits_for_mode("l0")
_CANON = limits_for_mode("canonical")
_PRIMES: list[int] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
]
_MODE_CONFIG: dict[str, dict[str, Any]] = {
    "smoke": {
        "exact_max_bits": 11, "horizon": 500, "exp_steps": (40, 80), "mod_grid": (4, 4, 5, 10),
        "lucas_h": 1_000, "windows": (("19b_win", 518_000, 2_000), ("23b_win", 7_354_000, 2_000)),
    },
    "quick": {
        "exact_max_bits": 14, "horizon": 2_000, "exp_steps": (80, 160), "mod_grid": (5, 5, 8, 16),
        "lucas_h": 5_000,
        "windows": (
            ("19b_100k", 518_000, 100_000), ("21b_100k", 1_200_000, 100_000),
            ("23b_100k", 7_300_000, 100_000), ("24b_100k", 1 << 23, 100_000),
        ),
    },
    "full": {
        "exact_max_bits": 15, "horizon": 5_000, "exp_steps": (100, 200), "mod_grid": (6, 6, 10, 24),
        "lucas_h": 20_000,
        "windows": (
            ("24b_2m", 1 << 23, 2_000_000),
            ("25b_2m", 1 << 24, 2_000_000),
            ("26b_1m", 1 << 25, 1_000_000),
            ("27b_1m", 1 << 26, 1_000_000),
        ),
    },
}


def _primes_probe(width: int) -> list[int]:
    cand = _PRIMES[-1] + 2
    while len(_PRIMES) < width:
        if all(cand % p != 0 for p in _PRIMES if p * p <= cand):
            _PRIMES.append(cand)
        cand += 2
    return _PRIMES[:width]


def _standard_probes(width: int) -> tuple[tuple[str, list[int]], ...]:
    asym = ([3, 2] + [2] * max(0, width - 2))[:width]
    return (("sym2", [2] * width), ("asym32", asym), ("primes", _primes_probe(width)))


def _classes(info: dict[str, Any], key: str = "engine_class") -> list[str]:
    return [str(c.get(key, "")) for c in info.get("components", [])]


def _prep(pool: ba.Pool, pid: int, lim: Limits | None = None) -> tuple[dict[str, Any], Any, tuple]:
    return pool.inspect(pid, limits=lim), pool.analyze(pid, limits=lim), ba.decode(pid, limits=lim)


def _axiom_name(proof: dict[str, Any] | None) -> str | None:
    if proof is None:
        return None
    axiom = proof.get("certificate", {}).get("axiom")
    if isinstance(axiom, dict) and axiom:
        return next(iter(axiom.keys()))
    return str(axiom) if axiom is not None else "Proven"


def _safe_prove_never(
    pid: int, initial: list[int], stop_var: int, *, limits: Limits | None
) -> tuple[str | None, str | None]:
    try:
        return _axiom_name(ba.prove_never(pid, initial, stop_var, limits=limits)), None
    except ValueError as exc:
        return None, str(exc)


def _find_cycle(ap: Any, init: list[int], limit: int = 200) -> tuple[int, int]:
    cur = list(init)
    seen: dict[tuple[int, ...], int] = {tuple(cur): 0}
    for step in range(1, limit + 1):
        cur = list(ap.apply(cur, 1))
        key = tuple(cur)
        if key in seen:
            return seen[key], step - seen[key]
        seen[key] = step
    return -1, -1


def _pred_7900273(a: int, b: int, c: int, d: int) -> list[int]:
    """Closed-form 1-step map for Canonical PID 7900273 (hardware MOD)."""
    n = a + b
    if n == 0 or c == 0:
        return [0, 0, c, d]
    q, r = divmod(d, c)
    if n <= q:
        return [c, 0, 0, d - n * c]
    return [r, 0, c - r, 0] if n == q + 1 else [0, 0, c, 0]


def _case(
    case_id: str, family: str, ok: bool, blind_us: float, *, pid: int | None = None,
    base_us: float | None = None, base_name: str | None = None, metrics: dict[str, Any] | None = None,
) -> CaseResult:
    spd = round(base_us / blind_us, 2) if (base_us is not None and blind_us > 0.0) else None
    return CaseResult(
        case_id=case_id, family=family, status="ok" if ok else "error", verified=ok, blind_us=blind_us,
        baseline_us=base_us, baseline_name=base_name, speedup=spd, pid=pid, metrics=metrics or {},
    )


def _add_interesting(
    bucket: list[InterestingPid], seen: set[tuple[int, str]], *, pid: int, space: str,
    category: str, title: str, why: str, info: dict[str, Any], extra: dict[str, Any],
) -> None:
    if (pid, space) in seen:
        return
    seen.add((pid, space))
    lim = _L0 if space == "l0" else _CANON
    bucket.append(InterestingPid(
        pid=pid, mode=space, challenge=CHALLENGE_ID, category=category, title=title, why_interesting=why,
        metrics={
            "bit_len": pid.bit_length(), "width": info["width"],
            "op_count": info["op_count"], "engine_class": _classes(info), **extra,
        },
        decoded_tree=format_tipl_tree(pid, lim),
    ))


# ---------------------------------------------------------------------------
# Family A: Landmark Frontier Specimens & Exact Behavior Verification
# ---------------------------------------------------------------------------


def _run_family_a(
    pool: ba.Pool, mode: str, cfg: dict[str, Any],
    interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> list[CaseResult]:
    fam = "known_tipl_cryptids"
    cases: list[CaseResult] = []

    # A1: PID 518858 (19b L0 subtractive Euclidean GCD)
    inf518, ap518, tr518 = _prep(pool, 518858, _L0)
    fz518, b_us, _ = time_us(lambda: ap518.first_zero_until([1, 1003, 3], 1_000, 0), rounds=5, warmup=1)
    (_, _, o518, _), o_us, _ = time_us(
        lambda: oracle_evaluate(tr518, [1, 1003, 3], 300, 0), rounds=3, warmup=1
    )
    ok518 = fz518.kind == "found" and int(fz518.step) == 254 and o518 == 254
    cases.append(_case(
        "pid_518858_gcd", fam, ok518, b_us, pid=518858, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": 19, "engine_class": _classes(inf518), "halt_step": fz518.step},
    ))
    _add_interesting(
        interesting, seen_pids, pid=518858, space="l0", category="landmark_gcd",
        title="19b Subtractive Euclidean GCD",
        why="Halts at step 254 on [1,1003,3]; closed via GradedKerFaceL0.",
        info=inf518, extra={"witness_halt": {"init": [1, 1003, 3], "sv": 0, "step": 254}},
    )

    # A2: PID 1223239 (21b L0 Euclidean divisibility)
    inf12, ap12, tr12 = _prep(pool, 1223239, _L0)
    fz_h, b_us, _ = time_us(lambda: ap12.first_zero_until([1, 1003, 3], 1_000, 2), rounds=5, warmup=1)
    (_, _, o12, _), o_us, _ = time_us(
        lambda: oracle_evaluate(tr12, [1, 1003, 3], 300, 2), rounds=3, warmup=1
    )
    fz_n = ap12.first_zero_until([1, 3, 2], 1_000, 2)
    ax12, _ = _safe_prove_never(1223239, [1, 3, 2], 2, limits=_L0)
    ok12 = (
        fz_h.kind == "found" and int(fz_h.step) == 252 and o12 == 252
        and fz_n.kind == "never" and ax12 == "EuclideanDivisibility"
    )
    cases.append(_case(
        "pid_1223239_divisibility", fam, ok12, b_us, pid=1223239, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": 21, "engine_class": _classes(inf12),
            "halt_step_sv2": fz_h.step, "prove_never_axiom": ax12,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=1223239, space="l0", category="landmark_divisibility",
        title="21b Euclidean Divisibility",
        why="Halts at 252 on [1,1003,3] (sv=2); proves EuclideanDivisibility on [1,3,2].",
        info=inf12, extra={"halt_sv2": 252, "prove_never_axiom": ax12},
    )

    # A3..A5: Tri-spectral ungraded algebraic exponentials (phi^t, 2^t, (1+sqrt(2))^t)
    t1, t2 = cfg["exp_steps"]
    for cid, sp, law, exact_r in (
        ("pid_3342217_exp_phi", 3342217, "phi^t", math.log2((1.0 + math.sqrt(5.0)) / 2.0)),
        ("pid_3343513_exp_2", 3343513, "2^t", 1.0),
        ("pid_6686005_exp_silver", 6686005, "(1+sqrt(2))^t", math.log2(1.0 + math.sqrt(2.0))),
    ):
        inf_e, ap_e, tr_e = _prep(pool, sp, _L0)
        ungraded = all(c.get("lyapunov_grading") is None for c in inf_e["components"])
        s_t2, b_us, _ = time_us(lambda ap=ap_e: ap.apply([1, 1, 1, 1], t2), rounds=5, warmup=1)
        s_t1 = ap_e.apply([1, 1, 1, 1], t1)
        (o_t2, _, _, _), o_us, _ = time_us(
            lambda tr=tr_e: oracle_evaluate(tr, [1, 1, 1, 1], t2), rounds=3, warmup=1
        )
        emp_r = (math.log2(sum(s_t2)) - math.log2(sum(s_t1))) / float(t2 - t1)
        err = abs(emp_r - exact_r)
        fz_e = ap_e.first_zero_until([1, 1, 1, 1], 100, 0)
        ax_e, _ = _safe_prove_never(sp, [1, 1, 1, 1], 0, limits=_L0)
        ok_e = (
            "GeneralL0" in _classes(inf_e) and ungraded and tuple(s_t2) == tuple(o_t2)
            and err < 1e-5 and fz_e.kind == "never"
        )
        cases.append(_case(
            cid, fam, ok_e, b_us, pid=sp, base_us=o_us, base_name="py_oracle",
            metrics={
                "growth_law": law, "bit_len": sp.bit_length(), "engine_class": _classes(inf_e),
                "ungraded": ungraded, "empirical_log2_rate": round(emp_r, 8),
                "theoretical_log2_rate": round(exact_r, 8), "abs_err": round(err, 12),
                "prove_never_axiom": ax_e,
            },
        ))

    # A6: PID 7354737 (23b doubly-guarded torus oscillator — closed by Axiom 10 PeriodicOrbit)
    inf737, ap737 = pool.inspect(7354737, limits=_L0), pool.analyze(7354737, limits=_L0)
    (tr737, per737), b_us, _ = time_us(lambda: _find_cycle(ap737, [2, 3, 5, 7], 100), rounds=5, warmup=1)
    fz_unp = ap737.first_zero_until([5, 1, 5, 1], 500, 0)
    ax_unp, _ = _safe_prove_never(7354737, [5, 1, 5, 1], 0, limits=_L0)
    ax_sym, _ = _safe_prove_never(7354737, [2, 2, 2, 2], 0, limits=_L0)
    ok737 = per737 == 17 and fz_unp.kind == "never" and ax_unp == "PeriodicOrbit" and ax_sym == "OctagonInvariant"
    cases.append(_case(
        "pid_7354737_torus_osc", fam, ok737, b_us, pid=7354737,
        metrics={
            "bit_len": 23, "engine_class": _classes(inf737), "transient": tr737, "period_2357": per737,
            "torus_probe": [5, 1, 5, 1], "torus_kind": fz_unp.kind,
            "torus_prove_never": ax_unp, "sym_prove_never": ax_sym,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=7354737, space="l0", category="axiom10_torus_cryptid",
        title="23b Doubly-Guarded Torus Oscillator",
        why="Exact period 17 on [2,3,5,7]; [5,1,5,1] closed by Axiom 10 PeriodicOrbit.",
        info=inf737, extra={"period_2357": per737, "torus_axiom": ax_unp},
    )

    # A7: PID 7354741 (23b Pisano modular epoch-doubler)
    inf741, ap741, tr741 = _prep(pool, 7354741, _L0)
    fz_s, b_us, _ = time_us(lambda: ap741.first_zero_until([3, 2, 2, 2], 1_000, 0), rounds=5, warmup=1)
    (_, _, o741, _), o_us, _ = time_us(
        lambda: oracle_evaluate(tr741, [3, 2, 2, 2], 100, 0), rounds=3, warmup=1
    )
    fz_big = ap741.first_zero_until([18, 2, 2, 2], 25_000, 0) if mode in ("quick", "full") else None
    big_ok = True if fz_big is None else (fz_big.kind == "found" and int(fz_big.step) == 17_187)
    fz_luc = ap741.first_zero_until([1, 6, 4, 1], cfg["lucas_h"], 0)
    ax_luc, _ = _safe_prove_never(7354741, [1, 6, 4, 1], 0, limits=_L0)
    ok741 = (
        fz_s.kind == "found" and int(fz_s.step) == 24 and o741 == 24
        and big_ok and fz_luc.kind == "up_to" and ax_luc is None
    )
    cases.append(_case(
        "pid_7354741_pisano_doubler", fam, ok741, b_us, pid=7354741, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": 23, "engine_class": _classes(inf741), "halt_3222": fz_s.step,
            "halt_18222": fz_big.step if fz_big else None, "lucas_mod5_kind": fz_luc.kind,
            "lucas_mod5_horizon": cfg["lucas_h"], "lucas_prove_never": ax_luc,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=7354741, space="l0", category="pisano_cryptid",
        title="23b Pisano Modular Epoch-Doubler",
        why="Exponential halting (24 on [3,2,2,2]; 17,187 on [18,2,2,2]); unproven [1,6,4,1].",
        info=inf741, extra={"halt_3222": 24, "unproven_witness": [1, 6, 4, 1]},
    )

    # A8: PID 7900273 (23b Canonical hardware MOD + depth-1 hierarchical prove_never)
    inf790, ap790 = pool.inspect(7900273), pool.analyze(7900273)
    out1, b_us, _ = time_us(lambda: list(ap790.apply([1, 1, 3, 7], 1)), rounds=5, warmup=1)
    out2 = list(ap790.apply([2, 1, 3, 7], 1))
    ga, gb, gc, gd = cfg["mod_grid"]
    grid_checked = ga * gb * gc * gd
    grid_ok = all(
        list(ap790.apply([a, bv, c, d], 1)) == _pred_7900273(a, bv, c, d)
        for a in range(ga) for bv in range(gb) for c in range(gc) for d in range(gd)
    )
    pn790 = ba.prove_never(7900273, [2, 1, 3, 7], 2, limits=_CANON, lean4=True)
    ax790 = _axiom_name(pn790)
    lean790 = (pn790 or {}).get("lean4") or ""
    lean790_ok = ("theorem never_zero" in lean790) and ("sorry" not in lean790)
    ok790 = (
        out1 == [3, 0, 0, 1] and out2 == [1, 0, 2, 0] and grid_ok
        and "GeneralHierarchical" in _classes(inf790, "sub_class")
        and ax790 == "PeriodicOrbit" and lean790_ok
    )
    cases.append(_case(
        "pid_7900273_canonical_mod", fam, ok790, b_us, pid=7900273,
        metrics={
            "bit_len": 23, "engine_class": _classes(inf790), "sub_class": _classes(inf790, "sub_class"),
            "out_1137": out1, "out_2137": out2, "grid_checked": grid_checked,
            "hier_prove_never_axiom": ax790, "hier_lean4_ok": lean790_ok,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=7900273, space="canonical", category="canonical_mod",
        title="23b Canonical Hardware MOD",
        why="Exact 1-step divmod/MOD operator; depth-1 prove_never + zero-axiom Lean 4 verified.",
        info=inf790, extra={"grid_checked": grid_checked, "hier_axiom": ax790},
    )
    return cases


# ---------------------------------------------------------------------------
# Family B: Classic Counter Cryptids Encoded into TIPL (FRACTRAN & Collatz)
# ---------------------------------------------------------------------------


def _map_state(var_map: dict[int, int], values: dict[int, int]) -> list[int]:
    state = [0] * len(var_map)
    for logical, val in values.items():
        state[var_map[logical]] = val
    return state


def _fractran_3_2_ref(a0: int) -> tuple[int | None, int]:
    """Reference simulator for L0 FRACTRAN 3/2 with odd-parity reload (2a->3b, a==1->b+1)."""
    if a0 == 1:
        return None, 0
    a, b, steps = a0, 0, 0
    while a > 0:
        steps += 1
        a, b = (a - 2, b + 3) if a >= 2 else (b + 1, 0)
    return steps, b


def _syracuse_step(n: int) -> int:
    return 0 if n <= 1 else (n // 2 if n % 2 == 0 else (3 * n + 1) // 2)


def _collatz_step(n: int) -> int:
    return 0 if n == 0 else (n // 2 if n % 2 == 0 else 3 * n + 1)


def _run_family_b(
    pool: ba.Pool, mode: str, interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> list[CaseResult]:
    fam = "encoded_collatz_fractran"
    cases: list[CaseResult] = []
    parity_call = Call(
        ((2,), (3,), ()),
        (((3, 1), (), (4,)), ((4,), (3,), (5, 1)), ((3, 5), (), (6,))),
    )

    # B1: Pure L0 FRACTRAN 3/2 guarded rational-ratio transfer with odd-parity reload
    # Logical vars: 0=a, 1=b, 2=one, 3=rem, 4=tmp, 5=c, 6=d
    frac_tree = (
        ((0, 2), (), (3,)), ((3,), (0,), (4, 2)), ((0, 4), (), (1, 5)),
        ((5,), (), (1, 6)), ((6,), (), (1,)), ((1,), (3,), (0,)), ((3,), (), (0, 2)),
    )
    pid_f, map_f = ba.encode(frac_tree, limits=_L0)
    inf_f, ap_f, dec_f = _prep(pool, pid_f, _L0)
    f_inputs = (2, 3, 5, 9, 17) if mode == "smoke" else (2, 3, 5, 9, 17, 33)
    f_ok = "GeneralL0" in _classes(inf_f)
    f_wit: dict[str, list[int]] = {}
    for a0 in f_inputs:
        st = _map_state(map_f, {0: a0, 1: 0, 2: 1})
        exp_s, exp_b = _fractran_3_2_ref(a0)
        fz = ap_f.first_zero_until(st, 1_000, map_f[0])
        end_st = ap_f.apply(st, int(fz.step)) if fz.kind == "found" else ()
        if fz.kind != "found" or int(fz.step) != exp_s or end_st[map_f[1]] != exp_b:
            f_ok = False
        f_wit[str(a0)] = [int(fz.step or -1), int(end_st[map_f[1]]) if end_st else -1]
    st_f1 = _map_state(map_f, {0: 1, 1: 0, 2: 1})
    fz_f1 = ap_f.first_zero_until(st_f1, 200, map_f[0])
    ax_f1, _ = _safe_prove_never(pid_f, st_f1, map_f[0], limits=_L0)
    bench_st = _map_state(map_f, {0: 17, 1: 0, 2: 1})
    _, b_us, _ = time_us(lambda: ap_f.first_zero_until(bench_st, 500, map_f[0]), rounds=5, warmup=1)
    (_, _, o_fz, _), o_us, _ = time_us(
        lambda: oracle_evaluate(dec_f, bench_st, 120, map_f[0]), rounds=3, warmup=1
    )
    f_ok = f_ok and fz_f1.kind == "never" and ax_f1 is not None and o_fz == 110
    cases.append(_case(
        "fractran_3_2_iter_l0", fam, f_ok, b_us, pid=pid_f, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": pid_f.bit_length(), "engine_class": _classes(inf_f),
            "var_map": map_f, "witnesses_steps_b": f_wit, "a0_1_prove_never": ax_f1,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_f, space="l0", category="encoded_fractran",
        title="Encoded L0 FRACTRAN 3/2 Counter Loop",
        why="2a->3b with odd reload; a0=2^m+1 halts exponentially (17->110 steps); a0=1 proved Never.",
        info=inf_f, extra={"halt_a17": 110, "a0_1_axiom": ax_f1},
    )

    # B2: Canonical depth-1 Call Halting Syracuse loop (0=n, 1=one, 2=t, 3=a, 4=rem, 5=tmp, 6=q)
    syr_tree = (
        ((0,), (), (2, 3)), parity_call,
        ((2,), (1,), ()), ((2,), (4,), (0, 3)), ((3,), (), (0,)),
        ((4,), (6,), (0, 3)), ((6,), (), (0,)), ((3,), (), (0, 1)),
    )
    pid_s, map_s = ba.encode(syr_tree)
    inf_s, ap_s, dec_s = _prep(pool, pid_s)
    syr_inputs = (3, 6, 7, 11, 27) if mode == "smoke" else (3, 6, 7, 11, 27, 31)
    s_ok = "GeneralHierarchical" in _classes(inf_s, "sub_class")
    syr_steps: dict[str, int] = {}
    for n0 in syr_inputs:
        st = _map_state(map_s, {0: n0, 1: 1})
        cur, ref_n, step_cnt = list(st), n0, 0
        while ref_n > 0:
            cur, ref_n, step_cnt = list(ap_s.apply(cur, 1)), _syracuse_step(ref_n), step_cnt + 1
            if cur[map_s[0]] != ref_n:
                s_ok = False
                break
        fz = ap_s.first_zero_until(st, 200, map_s[0])
        if fz.kind != "found" or int(fz.step) != step_cnt:
            s_ok = False
        syr_steps[str(n0)] = step_cnt
    st_27 = _map_state(map_s, {0: 27, 1: 1})
    _, b_us, _ = time_us(lambda: ap_s.first_zero_until(st_27, 100, map_s[0]), rounds=5, warmup=1)
    (_, _, o_fz27, _), o_us, _ = time_us(
        lambda: oracle_evaluate(dec_s, st_27, 80, map_s[0]), rounds=3, warmup=1
    )
    s_ok = s_ok and o_fz27 == 71
    cases.append(_case(
        "collatz_syracuse_call", fam, s_ok, b_us, pid=pid_s, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": pid_s.bit_length(), "engine_class": _classes(inf_s),
            "sub_class": _classes(inf_s, "sub_class"), "var_map": map_s, "stopping_steps": syr_steps,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_s, space="canonical", category="encoded_collatz",
        title="Encoded Halting Syracuse (Collatz) Loop",
        why="Exact 1-pass Syracuse parity loop (n=3->6, 6->7, 7->12, 11->11, 27->71 steps).",
        info=inf_s, extra={"stopping_steps": syr_steps},
    )

    # B3: Canonical depth-1 Call Classical 3n+1 / n/2 Collatz (cycles 1->4->2->1; never hits 0)
    col_tree = (
        ((0,), (), (2, 3)), parity_call,
        ((2,), (1,), ()), ((2,), (4,), (0, 3)), ((3,), (), (0, 5)), ((5,), (), (0, 3)),
        ((3,), (), (0, 5)), ((5,), (), (0,)), ((6,), (), (0,)),
        ((4,), (), (0, 3)), ((3,), (), (0, 5)), ((5,), (), (0, 3)), ((3,), (), (0, 1)),
    )
    pid_c, map_c = ba.encode(col_tree)
    inf_c, ap_c, dec_c = _prep(pool, pid_c)
    c_ok = "GeneralHierarchical" in _classes(inf_c, "sub_class")
    col_traces: dict[str, list[int]] = {}
    for n0 in (3, 6, 7, 11):
        st = _map_state(map_c, {0: n0, 1: 1})
        cur, ref_n, tr = list(st), n0, [n0]
        for _ in range(12):
            cur, ref_n = list(ap_c.apply(cur, 1)), _collatz_step(ref_n)
            tr.append(cur[map_c[0]])
            if cur[map_c[0]] != ref_n:
                c_ok = False
        col_traces[str(n0)] = tr[:8]
    st_c7, st_c27 = _map_state(map_c, {0: 7, 1: 1}), _map_state(map_c, {0: 27, 1: 1})
    fz_c7, b_us, _ = time_us(lambda: ap_c.first_zero_until(st_c7, 60, map_c[0]), rounds=5, warmup=1)
    (_, _, o_fzc, _), o_us, _ = time_us(
        lambda: oracle_evaluate(dec_c, st_c7, 60, map_c[0]), rounds=3, warmup=1
    )
    fz_c27 = ap_c.first_zero_until(st_c27, 60, map_c[0])
    pn_c7 = ba.prove_never(pid_c, st_c7, map_c[0], limits=_CANON, lean4=True)
    ax_c7 = _axiom_name(pn_c7)
    lean_c7 = (pn_c7 or {}).get("lean4") or ""
    lean_c7_ok = ("theorem never_zero" in lean_c7) and ("sorry" not in lean_c7)
    ax_c27, _ = _safe_prove_never(pid_c, st_c27, map_c[0], limits=_CANON)
    c_ok = (
        c_ok and fz_c7.kind == "never" and fz_c27.kind == "up_to" and o_fzc is None
        and ax_c7 == "PeriodicOrbit" and lean_c7_ok
    )
    cases.append(_case(
        "collatz_3n1_nonhalting_call", fam, c_ok, b_us, pid=pid_c, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": pid_c.bit_length(), "engine_class": _classes(inf_c),
            "sub_class": _classes(inf_c, "sub_class"), "var_map": map_c,
            "first_zero_n7_60": fz_c7.kind, "first_zero_n27_60": fz_c27.kind,
            "prove_never_n7_axiom": ax_c7, "prove_never_n7_lean4_ok": lean_c7_ok,
            "prove_never_n27_axiom": ax_c27, "traces_prefix": col_traces,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_c, space="canonical", category="encoded_collatz_nonhalting",
        title="Encoded Classical 3n+1 Collatz Loop",
        why="Exact 3n+1/n/2 depth-1 Call loop; n=7 formally proved Never (PeriodicOrbit + Lean 4).",
        info=inf_c,
        extra={"first_zero_n7": fz_c7.kind, "prove_never_n7": ax_c7, "first_zero_n27_60": fz_c27.kind},
    )
    return cases


# ---------------------------------------------------------------------------
# Family C: Parameterized Bit-Slice Busy Beaver Ladder & SIMD Cryptid Hunter
# ---------------------------------------------------------------------------


def _hunt_window(
    pool: ba.Pool, label: str, start: int, count: int, horizon: int,
    interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> tuple[CaseResult, dict[str, Any]]:
    probes = [
        [2, 3, 5, 7, 11, 13, 17, 19],
        [3, 2, 2, 2, 2, 2, 2, 2],
        [1, 6, 4, 1, 2, 3, 5, 7],
    ]
    t0 = time.perf_counter_ns()
    res = ba.hunt_frontier_batch(start, count, probe_inputs=probes, max_steps=horizon, threads=0)
    elapsed_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)

    best_step = int(res["best_steps"])
    best_pid = int(res["best_pid"]) if res.get("best_pid") is not None else None
    best_probe = list(res.get("best_probe") or [])
    unproven = list(res.get("unproven_cryptids") or [])
    unproven_up_to = [u for u in unproven if u.get("kind") == "up_to"]
    unproven_never = [u for u in unproven if u.get("kind") == "never"]

    if best_pid is not None:
        _add_interesting(
            interesting, seen_pids, pid=best_pid, space="l0", category="bb_frontier_winner",
            title=f"BB Window Winner ({label})",
            why=f"Halts in {best_step} steps on {best_probe} inside [{start}..+{count}].",
            info=pool.inspect(best_pid, limits=_L0),
            extra={"bb_steps": best_step, "probe": best_probe, "window": label},
        )
    for item in (unproven_up_to + unproven_never)[:2]:
        upid = int(item["pid"])
        kind_tag = str(item.get("kind", "unknown"))
        _add_interesting(
            interesting, seen_pids, pid=upid, space="l0", category="post_axiom12_cryptid",
            title=f"{upid.bit_length()}b Post-Axiom-12 Cryptid ({label})",
            why=f"first_zero={kind_tag} on {item.get('probe')} with prove_never=None.",
            info=pool.inspect(upid, limits=_L0),
            extra={"unproven_kind": kind_tag, "witness_init": item.get("probe")},
        )

    case = _case(
        f"simd_hunt_{label}", "bb_ladder_and_hunter", int(res["count"]) == count, elapsed_us,
        pid=best_pid,
        metrics={
            "start": start, "count": count, "used_avx2": bool(res["used_avx2"]),
            "engine_elapsed_ms": round(float(res["elapsed_ms"]), 3),
            "census_elapsed_ms": round(float(res["census_elapsed_ms"]), 3),
            "simd_pids_per_sec": round(float(res["pids_per_sec"]), 1),
            "frontier_count": int(res["frontier_count"]),
            "parametric_closed_count": int(res["parametric_closed_count"]),
            "general_l0_count": int(res["general_l0_count"]),
            "best_steps": best_step, "best_pid": best_pid, "best_probe": best_probe,
            "unproven_up_to": len(unproven_up_to), "unproven_never": len(unproven_never),
            "unproven_samples": (unproven_up_to + unproven_never)[:4],
        },
    )
    meta = {
        "scanned": count, "best_steps": best_step, "best_pid": best_pid,
        "unproven_count": len(unproven),
    }
    return case, meta


def _run_family_c(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> tuple[list[CaseResult], dict[str, Any]]:
    cases: list[CaseResult] = []
    max_bits, horizon = int(cfg["exact_max_bits"]), int(cfg["horizon"])

    t0 = time.perf_counter_ns()
    ladder: list[dict[str, Any]] = []
    peak_exact: tuple[int, int | None, str | None] = (0, None, None)
    for bits in range(1, max_bits + 1):
        best_s, best_p, best_tag = 0, None, None
        for pid in range(1 << (bits - 1), 1 << bits):
            ap = pool.analyze(pid, limits=_L0)
            for tag, init in _standard_probes(ap.width):
                fz = ap.first_zero_until(init, horizon, 0)
                if fz.kind == "found" and int(fz.step) > best_s:
                    best_s, best_p, best_tag = int(fz.step), pid, tag
        ladder.append({"bits": bits, "steps": best_s, "pid": best_p, "probe": best_tag})
        if best_s > peak_exact[0]:
            peak_exact = (best_s, best_p, best_tag)
    ladder_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)

    ladder_ok = len(ladder) == max_bits and ladder[0]["steps"] >= 1 and peak_exact[0] >= 2
    if peak_exact[1] is not None:
        _add_interesting(
            interesting, seen_pids, pid=peak_exact[1], space="l0", category="bb_exact_record",
            title=f"Exact BB_TIPL(1..{max_bits}) Champion",
            why=f"Max finite halting step ({peak_exact[0]}) across all L0 PIDs up to {max_bits} bits.",
            info=pool.inspect(peak_exact[1], limits=_L0),
            extra={"bb_steps": peak_exact[0], "probe": peak_exact[2], "max_bits": max_bits},
        )
    cases.append(_case(
        f"bb_exact_ladder_1_{max_bits}", "bb_ladder_and_hunter", ladder_ok, ladder_us, pid=peak_exact[1],
        metrics={
            "exact_max_bits": max_bits, "exact_pids_scanned": (1 << max_bits) - 1,
            "horizon": horizon, "peak_steps": peak_exact[0], "peak_pid": peak_exact[1],
            "peak_probe": peak_exact[2], "ladder": ladder,
        },
    ))

    total_simd, total_unp = 0, 0
    best_steps, best_pid = peak_exact[0], peak_exact[1]
    for label, start, count in cfg["windows"]:
        w_case, w_meta = _hunt_window(pool, label, start, count, horizon, interesting, seen_pids)
        cases.append(w_case)
        total_simd += w_meta["scanned"]
        total_unp += w_meta["unproven_count"]
        if w_meta["best_steps"] > best_steps:
            best_steps, best_pid = w_meta["best_steps"], w_meta["best_pid"]

    return cases, {
        "exact_max_bits": max_bits, "simd_pids_scanned": total_simd,
        "unproven_cryptids_found": total_unp, "peak_bb_steps": best_steps, "peak_bb_pid": best_pid,
    }


# ---------------------------------------------------------------------------
# Entry Points
# ---------------------------------------------------------------------------


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 5 (`cryptid_beaver`) at `smoke`, `quick`, or `full` scale."""
    del use_external  # Self-contained pure-Python reference baselines; no external solver needed.
    if mode not in _MODE_CONFIG:
        raise ValueError(f"unknown mode {mode!r}; expected 'smoke', 'quick', or 'full'")

    t0 = time.perf_counter()
    cfg = _MODE_CONFIG[mode]
    interesting: list[InterestingPid] = []
    seen_pids: set[tuple[int, str]] = set()

    with ba.Pool() as pool:
        cases_a = _run_family_a(pool, mode, cfg, interesting, seen_pids)
        cases_b = _run_family_b(pool, mode, interesting, seen_pids)
        cases_c, c_stats = _run_family_c(pool, cfg, interesting, seen_pids)

    all_cases = cases_a + cases_b + cases_c
    opt_targets = [
        {
            "target": "Axiom 13 — NegativeRegimeLock / Transient FarkasDual (24-27b cryptids)",
            "reason": (
                "Generalize Axiom 11 PositiveRegimeLock to guards locked FALSE (`g == 0`) after a "
                "finite transient prefix (e.g. 24b PID 10061672), sealing >50% of post-Axiom-12 survivors."
            ),
        },
        {
            "target": "Axiom 14 — MultiPhaseQuasiAffine macro-stride invariants",
            "reason": (
                "Certify p-step macro-transitions T^p(x) = x + Delta with bounded core coordinates "
                "(25b period-6 sawtooth PID 20598152, 26b 2-delta stride pump PID 34904462)."
            ),
        },
        {
            "target": "Axiom 15 — ModularEpochInvariant (Pisano & dyadic epoch-doublers)",
            "reason": (
                "Certify epoch-level return maps E(r, M) = (f(r), 2M + c(r)) over zero-free modular "
                "residue cycles (PID 7354741 Lucas mod 5, 24b PID 12160868 mod 10, 27b PID 68090162)."
            ),
        },
    ]
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode, blind_version=ba.__version__,
        backend=backend_name(), elapsed_s=round(time.perf_counter() - t0, 3),
        summary={
            "total_cases": len(all_cases),
            "verified_cases": sum(1 for c in all_cases if c.verified and c.status == "ok"),
            "encoded_cryptids": len(cases_b), "bb_exact_max_bits": c_stats["exact_max_bits"],
            "simd_pids_scanned": c_stats["simd_pids_scanned"],
            "unproven_cryptids_found": c_stats["unproven_cryptids_found"],
            "peak_bb_steps": c_stats["peak_bb_steps"], "peak_bb_pid": c_stats["peak_bb_pid"],
        },
        cases=all_cases, interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(CHALLENGE_ID, CHALLENGE_TITLE)
    args = parser.parse_args(argv)
    return finalize_cli(run_challenge(args.mode, use_external=not args.no_external), args)


if __name__ == "__main__":
    raise SystemExit(main())
