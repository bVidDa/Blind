"""Challenge 12: Antihydra (BB(6)), Conway FRACTRAN / Minsky Machines, Post Tag Systems & 24-27b Cryptids.

Three benchmark families exercising Blind-A4 v1.5.0 across canonical depth-1 CALL encodings,
pure-L0 counter machines, and the post-Axiom-12 24-27 bit cryptid frontier:
- Family 1 (``bbchallenge_antihydra_collatz``): June 2024 BB(6) Antihydra cryptid + 5n+1 Hydra.
- Family 2 (``fractran_primegame_minsky``): Conway FRACTRAN, Minsky 2^k machine & Trial-Div Primality.
- Family 3 (``post_tag_and_v150_cryptids``): Post 2-Tag, Post's 1921 3-Tag & 5 landmark 24-27b cryptids.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
for _p in (str(_REPO_ROOT), str(_REPO_ROOT / "python")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_tipl as ba  # noqa: E402
from blind_tipl import Call, Limits  # noqa: E402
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

CHALLENGE_ID = "antihydra_tag_cryptids"
CHALLENGE_TITLE = "Antihydra (BB(6)), Conway FRACTRAN / Minsky Machines, Post Tag Systems & 24-27b Cryptids"
_L0, _CANON = limits_for_mode("l0"), limits_for_mode("canonical")

_MODE_CONFIG: dict[str, dict[str, Any]] = {
    "smoke": {
        "ah_halt_n0": (3, 6, 10, 14, 16, 24), "ah_open_steps": 40, "c5_div_steps": 40,
        "ft_pairs": ((5, 3), (7, 2), (10, 4), (4, 9), (12, 1)),
        "minsky_max_k": 6, "prime_max_n": 29, "tag3_prefix": 30,
        "v150_horizon": 2_000, "dyadic_max_k": 11, "rounds": 3,
    },
    "quick": {
        "ah_halt_n0": (3, 6, 10, 14, 16, 20, 24, 30, 36), "ah_open_steps": 80, "c5_div_steps": 80,
        "ft_pairs": ((5, 3), (7, 2), (10, 4), (4, 9), (12, 1), (15, 6), (8, 8), (19, 3)),
        "minsky_max_k": 8, "prime_max_n": 37, "tag3_prefix": 60,
        "v150_horizon": 5_000, "dyadic_max_k": 12, "rounds": 5,
    },
    "full": {
        "ah_halt_n0": (3, 6, 10, 14, 16, 20, 22, 24, 30, 36, 38), "ah_open_steps": 120, "c5_div_steps": 120,
        "ft_pairs": (
            (5, 3), (7, 2), (10, 4), (4, 9), (12, 1), (15, 6),
            (8, 8), (19, 3), (21, 5), (6, 14), (25, 4), (17, 11),
        ),
        "minsky_max_k": 9, "prime_max_n": 53, "tag3_prefix": 100,
        "v150_horizon": 20_000, "dyadic_max_k": 13, "rounds": 5,
    },
}

_PARITY_CALL_23 = Call(((2,), (3,), ()), (((3, 1), (), (4,)), ((4,), (3,), (5, 1)), ((3, 5), (), (6,))))
_DIV2_CALL_34 = Call(((3,), (4,), ()), (((4, 2), (), (5,)), ((5,), (4,), (6, 2)), ((4, 6), (), (7,))))


def _classes(info: dict[str, Any], key: str = "engine_class") -> list[str]:
    return [str(c.get(key, "")) for c in info.get("components", [])]


def _prep(pool: ba.Pool, pid: int, lim: Limits | None = None) -> tuple[dict[str, Any], Any, tuple]:
    return pool.inspect(pid, limits=lim), pool.analyze(pid, limits=lim), ba.decode(pid, limits=lim)


def _map_state(var_map: dict[int, int], values: dict[int, int]) -> list[int]:
    state = [0] * len(var_map)
    for logical, val in values.items():
        state[var_map[logical]] = val
    return state


def _safe_prove_never(
    pid: int, initial: list[int], stop_var: int, *, limits: Limits | None = None, lean4: bool = False
) -> tuple[str | None, bool]:
    try:
        proof = ba.prove_never(pid, initial, stop_var, limits=limits, lean4=lean4)
    except ValueError:
        return None, False
    if proof is None:
        return None, False
    axiom = proof.get("certificate", {}).get("axiom")
    name = next(iter(axiom.keys())) if isinstance(axiom, dict) and axiom else (str(axiom) if axiom else "Proven")
    code = proof.get("lean4") or ""
    clean = ("theorem never_zero" in code) and ("sorry" not in code) and ("\naxiom " not in code)
    return name, (clean if lean4 else True)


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
    bucket.append(InterestingPid(
        pid=pid, mode=space, challenge=CHALLENGE_ID, category=category, title=title, why_interesting=why,
        metrics={
            "bit_len": pid.bit_length(), "width": info["width"],
            "op_count": info["op_count"], "engine_class": _classes(info), **extra,
        },
        decoded_tree=format_tipl_tree(pid, _L0 if space == "l0" else _CANON),
    ))


# ---------------------------------------------------------------------------
# Exact Integer / Fraction Reference Oracles (Zero Floating-Point Arithmetic)
# ---------------------------------------------------------------------------


def _antihydra_trace(n0: int, bal0: int, max_steps: int) -> tuple[int | None, list[tuple[int, int]]]:
    n, bal, trace = n0, bal0, [(n0, bal0)]
    for step in range(1, max_steps + 1):
        k, rem = divmod(n, 2)
        n, bal = (3 * k, bal + 2) if rem == 0 else (3 * k + 1, bal - 1)
        trace.append((n, bal))
        if bal == 0:
            return step, trace
    return None, trace


def _collatz_5n1_step(n: int) -> int:
    k, rem = divmod(n, 2)
    return k if rem == 0 else 10 * k + 6


def _fractran_oracle(e2: int, e3: int) -> tuple[int, list[int]]:
    """Exact Fraction-based Conway FRACTRAN [5/6, 7/5, 3/2] simulator over primes (2, 3, 5, 7)."""
    fracs = (Fraction(5, 6), Fraction(7, 5), Fraction(3, 2))
    n, steps = (1 << e2) * (3**e3), 0
    while True:
        for frac in fracs:
            prod = n * frac
            if prod.denominator == 1:
                n, steps = prod.numerator, steps + 1
                break
        else:
            break
    exps: list[int] = []
    for p in (2, 3, 5, 7):
        cnt = 0
        while n % p == 0:
            n, cnt = n // p, cnt + 1
        exps.append(cnt)
    return steps, exps


def _minsky_exp2_oracle(k0: int) -> tuple[int, int]:
    """Exact 3-state Minsky counter simulator computing 2^k0 step-by-step."""
    k, c1, c2, st, steps = k0, 1, 0, 0, 0
    while True:
        steps += 1
        if st == 0:
            if k == 0:
                return steps, c1
            k, st = k - 1, 1
        elif st == 1:
            c1, c2, st = (c1 - 1, c2 + 2, 1) if c1 > 0 else (0, c2, 2)
        else:
            c1, c2, st = (c1 + 1, c2 - 1, 2) if c2 > 0 else (c1, 0, 0)


def _smallest_prime_factor(n: int) -> int:
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def _word_to_wq(word: str, delete_len: int) -> tuple[int, int]:
    """Encode binary word LSB-first as (W = sum s_i 2^i, Q = 2^(len-v) or 0 if halted)."""
    return sum((1 << i) for i, ch in enumerate(word) if ch == "1"), (
        (1 << (len(word) - delete_len)) if len(word) >= delete_len else 0
    )


def _tag_oracle(word: str, delete_len: int, r0: str, r1: str, max_steps: int) -> tuple[int | None, list[str]]:
    cur, hist = word, [word]
    for step in range(1, max_steps + 1):
        if len(cur) < delete_len:
            return step - 1, hist
        cur = cur[delete_len:] + (r0 if cur[0] == "0" else r1)
        hist.append(cur)
        if len(cur) < delete_len:
            return step, hist
    return None, hist


# ---------------------------------------------------------------------------
# Family 1: bbchallenge Antihydra (BB(6)) & Generalized 5n+1 Collatz / Hydra
# ---------------------------------------------------------------------------


def _run_family_1(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> list[CaseResult]:
    fam, cases, rounds = "bbchallenge_antihydra_collatz", [], int(cfg["rounds"])

    # 1A/1B: Canonical depth-1 CALL Antihydra (0=n, 1=one, 2=t, 3=a, 4=rem, 5=tmp, 6=q, 7=B)
    ah_tree = (
        ((0,), (), (2, 3)), _PARITY_CALL_23, ((2,), (), (0, 3)), ((3,), (), (0,)), ((6,), (), (0,)),
        ((1,), (), (5, 7)), ((5,), (), (1, 7)), ((4,), (), (0, 5)), ((7, 5), (), (1,)),
    )
    pid_ah, map_ah = ba.encode(ah_tree)
    inf_ah, ap_ah, dec_ah = _prep(pool, pid_ah)
    idx_n, idx_b = map_ah[0], map_ah[7]

    # Case 1A: Exact halting witnesses for Antihydra (B0 = 1, halts iff B == 0)
    halt_ok, halt_wit = "GeneralHierarchical" in _classes(inf_ah, "sub_class"), {}
    for n0 in cfg["ah_halt_n0"]:
        st0 = _map_state(map_ah, {0: n0, 1: 1, 7: 1})
        exp_step, exp_tr = _antihydra_trace(n0, 1, 60)
        fz = ap_ah.first_zero_until(st0, 60, idx_b)
        if exp_step is None or fz.kind != "found" or int(fz.step) != exp_step:
            halt_ok = False
        else:
            cur = list(st0)
            for t in range(1, exp_step + 1):
                cur = list(ap_ah.apply(cur, 1))
                if (cur[idx_n], cur[idx_b]) != exp_tr[t]:
                    halt_ok = False
                    break
            halt_wit[str(n0)] = [exp_step, exp_tr[-1][0]]
    st16 = _map_state(map_ah, {0: 16, 1: 1, 7: 1})
    fz16, b_us, _ = time_us(lambda: ap_ah.first_zero_until(st16, 40, idx_b), rounds=rounds, warmup=1)
    (_, _, o16, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_ah, st16, 25, idx_b), rounds=2, warmup=1)
    halt_ok = halt_ok and fz16.kind == "found" and int(fz16.step) == 22 and o16 == 22
    cases.append(_case(
        "antihydra_halting_witnesses", fam, halt_ok, b_us, pid=pid_ah, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": pid_ah.bit_length(), "witnesses_step_final_n": halt_wit},
    ))

    # Case 1B: Famous open June 2024 BB(6) Antihydra trajectory (n0 = 8, B0 = 1)
    h_open = int(cfg["ah_open_steps"])
    st8 = _map_state(map_ah, {0: 8, 1: 1, 7: 1})
    ref_halt, ref_tr = _antihydra_trace(8, 1, h_open)
    cur, open_ok, even_cnt, odd_cnt = list(st8), ref_halt is None, 0, 0
    for t in range(1, h_open + 1):
        even_cnt += int(ref_tr[t - 1][0] % 2 == 0)
        odd_cnt += int(ref_tr[t - 1][0] % 2 == 1)
        cur = list(ap_ah.apply(cur, 1))
        if (cur[idx_n], cur[idx_b]) != ref_tr[t]:
            open_ok = False
            break
    fz_open, b_us, _ = time_us(lambda: ap_ah.first_zero_until(st8, h_open, idx_b), rounds=rounds, warmup=1)
    _, o_us, _ = time_us(lambda: _antihydra_trace(8, 1, h_open), rounds=rounds, warmup=1)
    ax_open, _ = _safe_prove_never(pid_ah, st8, idx_b, limits=_CANON)
    final_n, final_b = ref_tr[-1]
    open_ok = (
        open_ok and fz_open.kind == "up_to" and int(fz_open.step) == h_open
        and ax_open is None and final_b == 1 + 2 * even_cnt - odd_cnt
    )
    cases.append(_case(
        "antihydra_bb6_open_n8", fam, open_ok, b_us, pid=pid_ah, base_us=o_us, base_name="py_antihydra",
        metrics={
            "horizon": h_open, "first_zero_kind": fz_open.kind, "prove_never_axiom": ax_open,
            "final_n_bits": final_n.bit_length(), "final_B": final_b, "even_steps": even_cnt, "odd_steps": odd_cnt,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_ah, space="canonical", category="bb6_antihydra",
        title="BB(6) Antihydra Cryptid (depth=1 CALL)",
        why=f"Exact 9-node CALL: halts at t=22 on n0=16; open n0=8 reaches {final_n.bit_length()}b / B={final_b} at t={h_open}.",
        info=inf_ah, extra={"n0_16_halt": 22, "n0_8_horizon": h_open, "n0_8_final_B": final_b},
    )

    # Case 1C: Generalized 5n+1 / n/2 Collatz Hydra (period-10 cycle on n0=13 + divergent n0=7)
    c5_tree = (
        ((0,), (), (2, 3)), _PARITY_CALL_23, ((2,), (1,), ()), ((6,), (), (0,)),
        ((2,), (), (0, 3)), ((3,), (), (2, 5)), ((2,), (), (3, 6)), ((5,), (), (3, 6)),
        ((3,), (), (0, 5)), ((5,), (), (0, 6)), ((6,), (), (0,)),
        ((4,), (), (1, 3)), ((3,), (), (5, 6)), ((5,), (), (3, 6)),
        ((3,), (), (6,)), ((6,), (), (0, 3)), ((3,), (), (0,)),
    )
    pid_c5, map_c5 = ba.encode(c5_tree)
    inf_c5, ap_c5, dec_c5 = _prep(pool, pid_c5)
    c5_ok, c5_traces = "GeneralHierarchical" in _classes(inf_c5, "sub_class"), {}
    for n0, steps in ((1, 8), (13, 11), (17, 11), (7, 10)):
        cur, ref_n, tr = _map_state(map_c5, {0: n0, 1: 1}), n0, [n0]
        for _ in range(steps):
            cur, ref_n = list(ap_c5.apply(cur, 1)), _collatz_5n1_step(ref_n)
            tr.append(cur[map_c5[0]])
            if cur[map_c5[0]] != ref_n:
                c5_ok = False
        c5_traces[str(n0)] = tr
    st13, st7 = _map_state(map_c5, {0: 13, 1: 1}), _map_state(map_c5, {0: 7, 1: 1})
    fz13, b_us, _ = time_us(lambda: ap_c5.first_zero_until(st13, 80, map_c5[0]), rounds=rounds, warmup=1)
    (_, _, o13, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_c5, st13, 30, map_c5[0]), rounds=2, warmup=1)
    ax13, lean13 = _safe_prove_never(pid_c5, st13, map_c5[0], limits=_CANON, lean4=True)
    ax1, lean1 = _safe_prove_never(pid_c5, _map_state(map_c5, {0: 1, 1: 1}), map_c5[0], limits=_CANON, lean4=True)
    fz7 = ap_c5.first_zero_until(st7, int(cfg["c5_div_steps"]), map_c5[0])
    c5_ok = (
        c5_ok and fz13.kind == "never" and o13 is None and fz7.kind == "up_to"
        and ax13 == "PeriodicOrbit" and lean13 and ax1 == "PeriodicOrbit" and lean1
    )
    cases.append(_case(
        "collatz_5n1_hydra_call", fam, c5_ok, b_us, pid=pid_c5, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": pid_c5.bit_length(), "n13_cycle_trace": c5_traces["13"],
            "prove_never_n13_axiom": ax13, "lean4_n13_ok": lean13,
            "prove_never_n1_axiom": ax1, "n7_divergent_kind": fz7.kind,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_c5, space="canonical", category="collatz_5n1_hydra",
        title="5n+1 Collatz / Hydra (depth=1 CALL)",
        why="Period-10 (n0=13) & period-7 (n0=1) cycles proved Never (PeriodicOrbit + Lean 4); n0=7 up_to.",
        info=inf_c5, extra={"n13_axiom": ax13, "n1_axiom": ax1, "n7_kind": fz7.kind},
    )
    return cases


# ---------------------------------------------------------------------------
# Family 2: Conway FRACTRAN, Minsky Counter Machine & Trial-Division Primality
# ---------------------------------------------------------------------------


def _run_family_2(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> list[CaseResult]:
    fam, cases, rounds = "fractran_primegame_minsky", [], int(cfg["rounds"])

    # Case 2A: Pure-L0 Conway FRACTRAN [5/6, 7/5, 3/2] (0=fired, 1=e2, 2=e3, 3=e5, 4=e7, 5=tok, 6=tmp)
    ft_tree = (
        ((0,), (), (5,)), ((1, 5), (2,), (6,)), ((2, 6), (), (3, 0)),
        ((3, 5), (), (6,)), ((6,), (), (4, 0)), ((1, 5), (), (6,)), ((6,), (), (2, 0)), ((5,), (), ()),
    )
    pid_ft, map_ft = ba.encode(ft_tree, limits=_L0)
    inf_ft, ap_ft, dec_ft = _prep(pool, pid_ft, _L0)
    ft_ok, ft_samples = True, {}
    for a, b in cfg["ft_pairs"]:
        st = _map_state(map_ft, {0: 1, 1: a, 2: b})
        exp_s, exp_ex = _fractran_oracle(a, b)
        fz = ap_ft.first_zero_until(st, exp_s + 20, map_ft[0])
        end_st = ap_ft.apply(st, int(fz.step)) if fz.kind == "found" else ()
        got_ex = [int(end_st[map_ft[i]]) for i in (1, 2, 3, 4)] if end_st else []
        closed_e7 = min(a, b) + max(0, a - b) // 2
        if fz.kind != "found" or int(fz.step) != exp_s + 1 or got_ex != exp_ex or got_ex[3] != closed_e7:
            ft_ok = False
        ft_samples[f"{a},{b}"] = [exp_s, closed_e7]
    ba_in, bb_in = cfg["ft_pairs"][-1]
    st_ft = _map_state(map_ft, {0: 1, 1: ba_in, 2: bb_in})
    exp_sb, _ = _fractran_oracle(ba_in, bb_in)
    _, b_us, _ = time_us(lambda: ap_ft.first_zero_until(st_ft, exp_sb + 20, map_ft[0]), rounds=rounds, warmup=1)
    (_, _, o_ft, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_ft, st_ft, exp_sb + 5, map_ft[0]), rounds=2, warmup=1)
    cases.append(_case(
        "fractran_conway_priority_l0", fam, ft_ok and o_ft == exp_sb + 1, b_us,
        pid=pid_ft, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": pid_ft.bit_length(), "program": ["5/6", "7/5", "3/2"], "samples_steps_e7": ft_samples},
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_ft, space="l0", category="conway_fractran",
        title="Pure-L0 Conway FRACTRAN [5/6, 7/5, 3/2]",
        why="77b pure-L0 priority dispatcher with composite denominator 6=2*3; exact 1:1 FRACTRAN parity.",
        info=inf_ft, extra={"pairs_checked": len(cfg["ft_pairs"])},
    )

    # Case 2B: Pure-L0 3-state Minsky counter machine computing exact 2^k
    minsky_tree = (
        ((0,), (), ()),
        ((1, 4), (), (7,)), ((7,), (), (10, 0)), ((4,), (), ()),
        ((2, 5), (), (7, 8)), ((7,), (), (3, 10)), ((8,), (), (3, 0)), ((5,), (), (11, 0)),
        ((3, 6), (), (7,)), ((7,), (), (2, 8)), ((8,), (), (11, 0)), ((6,), (), (9, 0)),
        ((9,), (), (4,)), ((10,), (), (5,)), ((11,), (), (6,)),
    )
    pid_m, map_m = ba.encode(minsky_tree, limits=_L0)
    inf_m, ap_m, dec_m = _prep(pool, pid_m, _L0)
    max_k, m_ok, m_tbl = int(cfg["minsky_max_k"]), True, {}
    for k in range(0, max_k + 1):
        st = _map_state(map_m, {0: 1, 1: k, 2: 1, 4: 1})
        exp_s, exp_v = _minsky_exp2_oracle(k)
        closed_s = 3 * ((1 << k) + k) - 2
        fz = ap_m.first_zero_until(st, closed_s + 20, map_m[0])
        got_v = int(ap_m.apply(st, int(fz.step))[map_m[2]]) if fz.kind == "found" else -1
        if fz.kind != "found" or int(fz.step) != exp_s or exp_s != closed_s or got_v != exp_v:
            m_ok = False
        m_tbl[str(k)] = [exp_s, got_v]
    st_mk = _map_state(map_m, {0: 1, 1: max_k, 2: 1, 4: 1})
    max_sm = 3 * ((1 << max_k) + max_k) - 2
    _, b_us, _ = time_us(lambda: ap_m.first_zero_until(st_mk, max_sm + 20, map_m[0]), rounds=rounds, warmup=1)
    (_, _, o_m, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_m, st_mk, max_sm + 5, map_m[0]), rounds=2, warmup=1)
    cases.append(_case(
        "minsky_2counter_exp2_l0", fam, m_ok and o_m == max_sm, b_us,
        pid=pid_m, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": pid_m.bit_length(), "max_k": max_k, "formula": "3*(2^k+k)-2", "results": m_tbl},
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_m, space="l0", category="minsky_counter_machine",
        title="Pure-L0 3-State Minsky 2^k Machine",
        why=f"Exact exponential-step Minsky machine (k={max_k} -> 2^{max_k}={1<<max_k} in {max_sm} steps).",
        info=inf_m, extra={"max_k": max_k, "max_steps": max_sm},
    )

    # Case 2C: Canonical depth-1 CALL exact trial-division primality & SPF engine
    prime_tree = (
        ((1,), (3,), (6, 9)), ((9,), (), (1, 7)), ((2,), (3,), (8, 9)), ((9,), (), (2,)),
        Call(((6,), (7,), ()), (((7, 8), (), (9,)), ((9,), (7,), (8,)))),
        ((6,), (), ()), ((9,), (), ()), ((0,), (), (6,)), ((6,), (8,), (0,)), ((4,), (6, 3), ()),
        ((6,), (), ()), ((8,), (), ()), ((3, 5), (0,), (9,)), ((9,), (), (2, 5)),
    )
    pid_p, map_p = ba.encode(prime_tree)
    inf_p, ap_p, dec_p = _prep(pool, pid_p)
    max_n = int(cfg["prime_max_n"])
    p_ok, primes = "GeneralHierarchical" in _classes(inf_p, "sub_class"), []
    for n in range(2, max_n + 1):
        st = _map_state(map_p, {0: 1, 1: n, 2: 2, 3: n - 2, 4: 1, 5: 1})
        fz = ap_p.first_zero_until(st, n + 5, map_p[0])
        end_st = ap_p.apply(st, int(fz.step)) if fz.kind == "found" else ()
        spf = _smallest_prime_factor(n)
        if (
            fz.kind != "found" or int(fz.step) != spf - 1
            or int(end_st[map_p[4]]) != int(spf == n) or int(end_st[map_p[2]]) != spf
        ):
            p_ok = False
        elif spf == n:
            primes.append(n)
    st_pm = _map_state(map_p, {0: 1, 1: max_n, 2: 2, 3: max_n - 2, 4: 1, 5: 1})
    _, b_us, _ = time_us(lambda: ap_p.first_zero_until(st_pm, max_n + 5, map_p[0]), rounds=rounds, warmup=1)
    (_, _, o_p, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_p, st_pm, max_n + 2, map_p[0]), rounds=2, warmup=1)
    cases.append(_case(
        "trial_div_primality_call", fam, p_ok and o_p == max_n - 1, b_us,
        pid=pid_p, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": pid_p.bit_length(), "tested_range": f"2..{max_n}", "primes_found": primes},
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_p, space="canonical", category="tipl_primality_engine",
        title="Trial-Division Primality & SPF Engine (CALL)",
        why=f"2-op divisibility CALL verifies exact primality & SPF over 2..{max_n} ({len(primes)} primes).",
        info=inf_p, extra={"tested_max_n": max_n, "primes_count": len(primes)},
    )
    return cases


# ---------------------------------------------------------------------------
# Family 3: Post Tag Systems & 5 Landmark 24-27b Post-Axiom-12 TIPL Cryptids
# ---------------------------------------------------------------------------


def _run_family_3(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> list[CaseResult]:
    fam, cases, rounds, horizon = "post_tag_and_v150_cryptids", [], int(cfg["rounds"]), int(cfg["v150_horizon"])

    # Case 3A: Post 2-Tag System (v=2, 0->0, 1->101) via exact (W, Q=2^(L-2)) registers
    tag2_tree = (
        ((1,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2, 8)), ((3,), (), ()),
        ((7,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2,)), ((3,), (), ()), ((7,), (), (1,)),
        ((0,), (8,), (3, 4)), ((0,), (), (9,)), ((3,), (), (0, 6)), ((6,), (), (0, 1)),
        ((4,), (), (1, 6)), ((6,), (), (1, 3)), ((3,), (), (1, 6)), ((6,), (), (1,)),
        ((9,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2,)), ((3,), (), ()), ((7,), (), (0,)), ((8,), (), ()),
    )
    pid_t2, map_t2 = ba.encode(tag2_tree)
    inf_t2, ap_t2, dec_t2 = _prep(pool, pid_t2)
    t2_ok, t2_halts = "GeneralHierarchical" in _classes(inf_t2, "sub_class"), {}
    for word in ("00", "0100", "100", "0110"):
        wv, qv = _word_to_wq(word, 2)
        exp_h, _ = _tag_oracle(word, 2, "0", "101", 30)
        fz = ap_t2.first_zero_until(_map_state(map_t2, {0: qv, 1: wv, 2: 1}), 30, map_t2[0])
        if exp_h is None or fz.kind != "found" or int(fz.step) != exp_h:
            t2_ok = False
        t2_halts[word] = int(fz.step or -1)
    w10, q10 = _word_to_wq("10", 2)
    st_t2 = _map_state(map_t2, {0: q10, 1: w10, 2: 1})
    fz_t2, b_us, _ = time_us(lambda: ap_t2.first_zero_until(st_t2, 60, map_t2[0]), rounds=rounds, warmup=1)
    (_, _, o_t2, _), o_us, _ = time_us(lambda: oracle_evaluate(dec_t2, st_t2, 25, map_t2[0]), rounds=2, warmup=1)
    ax_t2, lean_t2 = _safe_prove_never(pid_t2, st_t2, map_t2[0], limits=_CANON, lean4=True)
    t2_ok = t2_ok and fz_t2.kind == "never" and o_t2 is None and ax_t2 == "PeriodicOrbit" and lean_t2
    cases.append(_case(
        "post_2tag_system_call", fam, t2_ok, b_us, pid=pid_t2, base_us=o_us, base_name="py_oracle",
        metrics={
            "bit_len": pid_t2.bit_length(), "rules": {"0": "0", "1": "101"},
            "halting_steps": t2_halts, "periodic_seed": "10", "prove_never_axiom": ax_t2, "lean4_ok": lean_t2,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_t2, space="canonical", category="post_2tag_system",
        title="Post 2-Tag System (0->0, 1->101)",
        why="Exact (W, 2^(L-2)) encoding; halts on 0100/100/0110, proves '10' Never (PeriodicOrbit + Lean 4).",
        info=inf_t2, extra={"halting_steps": t2_halts, "seed_10_axiom": ax_t2},
    )

    # Case 3B: Post's 1921 open 0100 3-Tag System (v=3, 0->00, 1->1101)
    tag3_tree = (
        ((1,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2, 8)), ((3,), (), ()),
        ((7,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2,)), ((3,), (), ()),
        ((7,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2,)), ((3,), (), ()), ((7,), (), (1,)),
        ((0,), (8,), (3, 4)), ((0,), (), (9,)), ((3,), (), (0, 6)), ((6,), (), (0, 1)),
        ((4,), (), (3, 6)), ((3,), (), (1, 4)), ((6,), (), (1, 4)),
        ((4,), (), (3, 6)), ((3,), (), (1, 4)), ((6,), (), (1, 4)), ((4,), (), (1,)),
        ((9,), (), (3, 4)), _DIV2_CALL_34, ((5,), (), (2,)), ((3,), (), ()), ((7,), (), (0,)), ((8,), (), ()),
    )
    pid_t3, map_t3 = ba.encode(tag3_tree)
    inf_t3, ap_t3, _ = _prep(pool, pid_t3)
    t3_ok = "GeneralHierarchical" in _classes(inf_t3, "sub_class")
    w_h3, q_h3 = _word_to_wq("0100", 3)
    fz_h3 = ap_t3.first_zero_until(_map_state(map_t3, {0: q_h3, 1: w_h3, 2: 1}), 20, map_t3[0])
    w_c3, q_c3 = _word_to_wq("110", 3)
    ax_c3, lean_c3 = _safe_prove_never(pid_t3, _map_state(map_t3, {0: q_c3, 1: w_c3, 2: 1}), map_t3[0], limits=_CANON, lean4=True)
    open_seed, pref_n = "100" * 11, int(cfg["tag3_prefix"])
    w_o3, q_o3 = _word_to_wq(open_seed, 3)
    st_o3 = _map_state(map_t3, {0: q_o3, 1: w_o3, 2: 1})
    ref_h3, ref_hist3 = _tag_oracle(open_seed, 3, "00", "1101", pref_n)
    cur = list(st_o3)
    for t in range(1, pref_n + 1):
        cur = list(ap_t3.apply(cur, 1))
        ew, eq = _word_to_wq(ref_hist3[t], 3)
        if cur[map_t3[1]] != ew or cur[map_t3[0]] != eq:
            t3_ok = False
            break
    fz_o3, b_us, _ = time_us(lambda: ap_t3.first_zero_until(st_o3, pref_n, map_t3[0]), rounds=rounds, warmup=1)
    _, o_us, _ = time_us(lambda: _tag_oracle(open_seed, 3, "00", "1101", pref_n), rounds=rounds, warmup=1)
    ax_o3, _ = _safe_prove_never(pid_t3, st_o3, map_t3[0], limits=_CANON)
    t3_ok = (
        t3_ok and fz_h3.kind == "found" and int(fz_h3.step) == 2 and ax_c3 == "PeriodicOrbit"
        and lean_c3 and ref_h3 is None and fz_o3.kind == "up_to" and int(fz_o3.step) == pref_n and ax_o3 is None
    )
    cases.append(_case(
        "post_3tag_0100_open_call", fam, t3_ok, b_us, pid=pid_t3, base_us=o_us, base_name="py_tag3",
        metrics={
            "bit_len": pid_t3.bit_length(), "halt_0100_step": fz_h3.step, "periodic_110_axiom": ax_c3,
            "lean4_110_ok": lean_c3, "open_seed": "(100)^11", "prefix_steps": pref_n,
            "end_word_len": len(ref_hist3[-1]), "open_kind": fz_o3.kind, "open_prove_never": ax_o3,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=pid_t3, space="canonical", category="post_3tag_0100",
        title="Post 1921 Open 3-Tag System (0->00, 1->1101)",
        why=f"Halts on '0100' (t=2), proves '110' Never (PeriodicOrbit + Lean 4); (100)^11 exact to {pref_n} steps.",
        info=inf_t3, extra={"prefix_steps": pref_n, "end_len": len(ref_hist3[-1])},
    )

    # Case 3C: PID 11,811,272 (24b BB_TIPL(24..27) = 235 mod-10 Pisano halting theorem)
    inf118, ap118, dec118 = _prep(pool, 11_811_272, _L0)
    fz118, b_us, _ = time_us(lambda: ap118.first_zero_until([1, 6, 4, 1], 500, 0), rounds=rounds, warmup=1)
    (_, _, o118, _), o_us, _ = time_us(lambda: oracle_evaluate(dec118, [1, 6, 4, 1], 240, 0), rounds=2, warmup=1)
    got_r118 = [list(ap118.apply([1, 6, 4, 1], t_r)) for t_r in (1, 2, 3, 5, 9, 17, 32, 61, 119, 235)]
    r_seq = [st[0] for st in got_r118]
    ok118 = (
        fz118.kind == "found" and int(fz118.step) == 235 and o118 == 235
        and r_seq == [2, 7, 9, 6, 5, 1, 6, 7, 3, 0] and got_r118[-1] == [0, 10, 0, 2303]
        and all(st[1] == 10 and st[2] == 0 for st in got_r118)
        and all((r_seq[i] + r_seq[i + 1]) % 10 == r_seq[i + 2] for i in range(8))
    )
    cases.append(_case(
        "v150_pid_11811272_bb235", fam, ok118, b_us, pid=11_811_272, base_us=o_us, base_name="py_oracle",
        metrics={"bit_len": 24, "halt_step": fz118.step, "terminal_state": got_r118[-1], "pisano_residues": r_seq},
    ))
    _add_interesting(
        interesting, seen_pids, pid=11_811_272, space="l0", category="v150_bb235_champion",
        title="24b BB_TIPL(24..27)=235 Mod-10 Pisano Doubler",
        why="10 Fibonacci mod-10 resets [2,7,9,6,5,1,6,7,3,0] halt at exact t=235 on [1,6,4,1].",
        info=inf118, extra={"bb_steps": 235, "terminal": got_r118[-1]},
    )

    # Case 3D: PID 12,160,868 (24b dual Lucas mod-10 zero-free orbit — closed by Axiom 15 in v1.6.0)
    inf121, ap121 = pool.inspect(12_160_868, limits=_L0), pool.analyze(12_160_868, limits=_L0)
    fz121, b_us, _ = time_us(lambda: ap121.first_zero_until([2, 3, 5, 7], horizon, 0), rounds=rounds, warmup=1)
    ax121, lean121 = _safe_prove_never(12_160_868, [2, 3, 5, 7], 0, limits=_L0, lean4=True)
    exp_lucas = [9, 7, 6, 3, 9, 2, 1, 3, 4, 7, 1, 8]
    sts121 = [list(ap121.apply([2, 3, 5, 7], t_r)) for t_r in (1, 2, 4, 8, 15, 29, 57, 112, 221, 438, 872, 1739)]
    ok121 = (
        fz121.kind != "found" and ax121 == "ModularEpochReturn" and lean121
        and [st[2] for st in sts121] == exp_lucas
        and [st[0] % 10 for st in sts121] == (exp_lucas[1:] + exp_lucas[:1])
        and all(st[1] == 10 and st[3] == 0 and st[0] > 0 for st in sts121)
        and all((exp_lucas[i] + exp_lucas[(i + 1) % 12]) % 10 == exp_lucas[(i + 2) % 12] for i in range(12))
    )
    cases.append(_case(
        "v150_pid_12160868_lucas_mod10", fam, ok121, b_us, pid=12_160_868,
        metrics={
            "bit_len": 24, "horizon": horizon, "first_zero_kind": fz121.kind,
            "prove_never_axiom": ax121, "lean4_ok": lean121, "lucas_orbit": exp_lucas,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=12_160_868, space="l0", category="v160_axiom15_closed",
        title="24b Dual Lucas Mod-10 Zero-Free Orbit",
        why="Period-12 Lucas mod-10 orbit [9,7,6,3,9,2,1,3,4,7,1,8] closed by Axiom 15 + Lean 4.",
        info=inf121, extra={"orbit_period": 12, "prove_never": ax121},
    )

    # Case 3E: PID 10,061,672 (24b transient negative-guard lock — closed by 36-op Octagon in v1.6.0)
    inf100, ap100 = pool.inspect(10_061_672, limits=_L0), pool.analyze(10_061_672, limits=_L0)
    fz100, b_us, _ = time_us(lambda: ap100.first_zero_until([2, 3, 5, 7], horizon, 0), rounds=rounds, warmup=1)
    ax100_2357, lean100_2357 = _safe_prove_never(10_061_672, [2, 3, 5, 7], 0, limits=_L0, lean4=True)
    ax100_fd, lean100 = _safe_prove_never(10_061_672, [3, 2, 2, 2], 0, limits=_L0, lean4=True)
    ok100 = (
        fz100.kind == "never" and ax100_2357 == "OctagonInvariant" and lean100_2357
        and ax100_fd == "FarkasDual" and lean100
        and all(list(ap100.apply([2, 3, 5, 7], t)) == [16, 8, 0, 8 * (t - 1)] for t in (1, 2, 5, 25, 200, 500))
    )
    cases.append(_case(
        "v150_pid_10061672_axiom13_lock", fam, ok100, b_us, pid=10_061_672,
        metrics={
            "bit_len": 24, "probe_2357_kind": fz100.kind, "probe_2357_axiom": ax100_2357,
            "probe_3222_axiom": ax100_fd, "lean4_ok": lean100 and lean100_2357, "formula": "[16,8,0,8*(t-1)]",
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=10_061_672, space="l0", category="v160_octagon36_closed",
        title="24b Transient Negative-Guard Affine Lock",
        why="Locks x1'=0 at t>=1 yielding [16,8,0,8(t-1)]; formally closed by 36-op Octagon + Lean 4.",
        info=inf100, extra={"farkas_3222": ax100_fd, "axiom_2357": ax100_2357},
    )

    # Case 3F: PID 67,504,929 (27b mod-9 rotating counter — closed by Axiom 16 PassLinearInvariant)
    inf675, ap675 = pool.inspect(67_504_929, limits=_L0), pool.analyze(67_504_929, limits=_L0)
    fz675, b_us, _ = time_us(lambda: ap675.first_zero_until([2, 3, 5, 7, 11], horizon, 0), rounds=rounds, warmup=1)
    ax675, lean675 = _safe_prove_never(67_504_929, [2, 3, 5, 7, 11], 0, limits=_L0, lean4=True)
    resets_675 = (
        (1, 3, 10, 6), (3, 4, 19, 5), (6, 5, 37, 4), (11, 6, 73, 3), (20, 7, 145, 2), (37, 8, 289, 1),
        (70, 9, 577, 0), (136, 1, 1162, 8), (266, 2, 2323, 7), (525, 3, 4645, 6), (1042, 4, 9289, 5),
    )
    sts675 = [list(ap675.apply([2, 3, 5, 7, 11], t_r)) for t_r, *_ in resets_675]
    ok675 = fz675.kind != "found" and ax675 == "PassLinearInvariant" and lean675 and all(
        st == [ex0, 0, ex2, ex3, 11] and st[0] + st[3] == 9 for st, (_, ex0, ex2, ex3) in zip(sts675, resets_675)
    )
    cases.append(_case(
        "v150_pid_67504929_mod9_doubler", fam, ok675, b_us, pid=67_504_929,
        metrics={
            "bit_len": 27, "horizon": horizon, "prove_never_axiom": ax675, "lean4_ok": lean675,
            "invariant": "x0+x3==9,x4==11", "x0_cycle": [s[0] for s in sts675],
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=67_504_929, space="l0", category="v160_axiom16_closed",
        title="27b Mod-9 Rotating Counter Epoch-Doubler",
        why="Conserves x0+x3=9; formally closed by Axiom 16 PassLinearInvariant + Lean 4.",
        info=inf675, extra={"resets_verified": len(resets_675), "axiom": ax675},
    )

    # Case 3G: PID 68,090,162 (27b dyadic lock 396 * 2^(k-7) — closed by Axiom 16 PassLinearInvariant)
    inf680, ap680 = pool.inspect(68_090_162, limits=_L0), pool.analyze(68_090_162, limits=_L0)
    fz680, b_us, _ = time_us(lambda: ap680.first_zero_until([3, 2, 2, 2, 2], horizon, 0), rounds=rounds, warmup=1)
    ax680, lean680 = _safe_prove_never(68_090_162, [3, 2, 2, 2, 2], 0, limits=_L0, lean4=True)
    trans_680 = (
        (1, [7, 2, 0, 2, 6]), (3, [13, 2, 0, 2, 12]), (7, [25, 1, 0, 3, 25]),
        (14, [50, 1, 0, 3, 50]), (27, [100, 2, 0, 2, 99]), (52, [199, 3, 0, 1, 197]),
    )
    ok680 = fz680.kind != "found" and ax680 == "PassLinearInvariant" and lean680 and all(
        list(ap680.apply([3, 2, 2, 2, 2], t_r)) == exp_st for t_r, exp_st in trans_680
    )
    dyadic_epochs, t_cur = [], 102
    for k in range(7, int(cfg["dyadic_max_k"]) + 1):
        exp_m = 396 << (k - 7)
        st = list(ap680.apply([3, 2, 2, 2, 2], t_cur))
        if st != [exp_m, 1, 0, 3, exp_m] or st[1] + st[3] != 4:
            ok680 = False
        dyadic_epochs.append([k, t_cur, exp_m])
        t_cur += exp_m // 4 + 1
    cases.append(_case(
        "v150_pid_68090162_dyadic_lock", fam, ok680, b_us, pid=68_090_162,
        metrics={
            "bit_len": 27, "horizon": horizon, "prove_never_axiom": ax680, "lean4_ok": lean680,
            "invariant": "M_k=396*2^(k-7)", "epochs": dyadic_epochs,
        },
    ))
    _add_interesting(
        interesting, seen_pids, pid=68_090_162, space="l0", category="v160_axiom16_closed",
        title="27b Self-Synchronizing Dyadic-Lock Doubler",
        why=f"M_k=396*2^(k-7) (k=7..{cfg['dyadic_max_k']}) formally closed by Axiom 16 + Lean 4.",
        info=inf680, extra={"dyadic_max_k": cfg["dyadic_max_k"], "axiom": ax680},
    )
    return cases


# ---------------------------------------------------------------------------
# Entry Points
# ---------------------------------------------------------------------------


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 12 (`antihydra_tag_cryptids`) at `smoke`, `quick`, or `full` scale."""
    del use_external  # Self-contained pure-Python exact integer/Fraction baselines; no external solver needed.
    if mode not in _MODE_CONFIG:
        raise ValueError(f"unknown mode {mode!r}; expected 'smoke', 'quick', or 'full'")

    t0, cfg = time.perf_counter(), _MODE_CONFIG[mode]
    interesting: list[InterestingPid] = []
    seen_pids: set[tuple[int, str]] = set()
    with ba.Pool() as pool:
        all_cases = (
            _run_family_1(pool, cfg, interesting, seen_pids)
            + _run_family_2(pool, cfg, interesting, seen_pids)
            + _run_family_3(pool, cfg, interesting, seen_pids)
        )

    opt_targets = [
        {
            "target": "Sink-projected Axiom 15 ModularEpochReturn (PID 12,315,829 & 13,015,669)",
            "reason": "Close the final 2 / 20,000,000 flat L0 survivors (write-only sink x4/x5 outside mod-5 core).",
        },
        {
            "target": "Hierarchical PeriodicOrbit budget extension (Post 3-Tag seed '10010')",
            "reason": "Expand hierarchical prove_never cycle detection slightly to certify transient=16, period=6.",
        },
        {
            "target": "Open BB(6) Antihydra & Post 1921 3-Tag Frontiers",
            "reason": "Antihydra (n0=8, B0=1), 5n+1 (n0=7), and Post 3-Tag ((100)^11) remain open halting frontiers.",
        },
    ]
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode, blind_version=ba.__version__,
        backend=backend_name(), elapsed_s=round(time.perf_counter() - t0, 3),
        summary={
            "total_cases": len(all_cases),
            "verified_cases": sum(1 for c in all_cases if c.verified and c.status == "ok"),
            "antihydra_open_steps": cfg["ah_open_steps"], "primality_tested_max_n": cfg["prime_max_n"],
            "post_3tag_prefix_steps": cfg["tag3_prefix"], "v150_cryptids_audited": 5,
            "interesting_pids_count": len(interesting),
        },
        cases=all_cases, interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(CHALLENGE_ID, CHALLENGE_TITLE)
    args = parser.parse_args(argv)
    return finalize_cli(run_challenge(args.mode, use_external=not args.no_external), args)


if __name__ == "__main__":
    raise SystemExit(main())
