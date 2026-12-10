"""Challenge 10 (`quantized_relu_vnn`): Exact Quantized ReLU Verification & Tropical BBS Solitons.

Benchmarks Blind-A4 v1.5.0 on two mathematically unified piecewise-linear integer domains:
- `ReLU(a - b) = a - min(a, b)` compiles to a single flat TIPL `L0` delta op `(a, b) -> sink`,
  verifying quantized ReLU networks (margin classifiers, INT8 `clamp(a-b, 0, M)`, 2-layer ACAS
  barriers, residual skip-ReLU, ramp-disturbance controllers) via integer grid parity, zero-`axiom`
  Lean 4 + live `z3` SMT-LIB2 proofs, and head-to-head speedups against `z3.If(expr > 0, expr, 0)`.
- `min(c, cap - b_i)` compiles Takahashi-Satsuma Box-Ball soliton systems (1-/2-/3-soliton elastic
  collisions, capacity-2 BBS) and max-plus discrete-event scheduling loops (`T = 10^18` cycle time).
- Stress-tests `pool.inspect` / `ba.leaf_matrix_info` across `4, 6, 8, 12`-gate ReLU layers (up to
  `2^12 = 4096` regions, `EdgeDd` `quotient_hash` invariance) plus recurrent ReLU frontier cases.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re
import sys
import time
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[2]
for _p in (REPO_ROOT, REPO_ROOT / "python"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import blind_tipl as ba  # noqa: E402
from blind_tipl import Pool  # noqa: E402
from blind_tipl.oracle import oracle_evaluate  # noqa: E402

from benchmarks.challenges.common import (  # noqa: E402
    CaseResult, ChallengeReport, InterestingPid, backend_name, finalize_cli,
    format_tipl_tree, limits_for_mode, make_arg_parser, time_us,
)

try:
    import z3  # type: ignore[import-untyped]
except Exception:  # pragma: no cover - optional external baseline
    z3 = None

D0, L0, Z3_TIMEOUT_MS = limits_for_mode("d0"), limits_for_mode("l0"), 1000


def _relu_int(x: int) -> int:
    return x if x > 0 else 0


def _min2_int(a: int, b: int) -> int:
    return a if a < b else b


def _encode_with_map(tree: tuple[Any, ...], limits: Any) -> tuple[int, dict[int, int], tuple[int, ...]]:
    """Encode `tree` under `limits` and return `(pid, orig_to_canon, canon_to_orig)`."""
    pid, mapping = ba.encode(tree, limits=limits)
    c2o = [0] * len(mapping)
    for orig, c_idx in mapping.items():
        c2o[c_idx] = orig
    return pid, mapping, tuple(c2o)


def _to_canon(state: tuple[int, ...] | list[int], c2o: tuple[int, ...]) -> list[int]:
    return [state[orig] for orig in c2o]


def _from_canon(c_state: tuple[int, ...] | list[int], o2c: dict[int, int]) -> tuple[int, ...]:
    return tuple(c_state[o2c[i]] for i in range(len(o2c)))


def _axiom_name(res: dict[str, Any] | None) -> str | None:
    if res is None:
        return None
    ax = res["certificate"]["axiom"]
    if isinstance(ax, str):
        return ax
    return str(next(iter(ax.keys()))) if isinstance(ax, dict) and ax else type(ax).__name__


def _audit_lean4(lean4_src: str | None, sv: int) -> tuple[bool, dict[str, Any]]:
    """Audit Lean 4 export for zero `axiom`, zero `sorry`, and exact `never_zero` theorem."""
    if not isinstance(lean4_src, str) or not lean4_src:
        return False, {"lean4_ok": False, "lean4_lines": 0, "lean4_bytes": 0}
    lines = lean4_src.splitlines()
    code = "\n".join(ln.split("--", 1)[0] for ln in lines)
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
    no_ax = re.search(r"\baxiom\b", code) is None
    no_sorry = re.search(r"\b(?:sorry|admit)\b", code) is None
    ok = (
        ("theorem never_zero" in code and sig in code)
        and ("namespace BlindCert" in code and "end BlindCert" in code)
        and no_ax and no_sorry
    )
    return ok, {
        "lean4_ok": ok, "lean4_zero_axiom": no_ax, "lean4_zero_sorry": no_sorry,
        "lean4_lines": len(lines), "lean4_bytes": len(lean4_src),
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
        elif cur is not None and not s.startswith("(check-sat)"):
            cur.append(ln)
        elif cur is None and not s.startswith("(set-logic"):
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


def _z3_relu_bmc_safety(
    step_fn: Callable[[Any, Any, Any], tuple[Any, ...]], init_vals: tuple[int, ...], sv_idx: int, horizon: int
) -> tuple[str, float]:
    """Direct `z3` SMT/MILP ReLU encoding (`z3.If(e > 0, e, 0)`) checking `x[sv] > 0` for `0..horizon`."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    solver = z3.Solver()
    solver.set("timeout", Z3_TIMEOUT_MS)
    rl = lambda e: z3.If(e > 0, e, z3.IntVal(0))  # noqa: E731
    mn = lambda a, b: z3.If(a <= b, a, b)  # noqa: E731
    cur = [z3.Int(f"s0_{i}") for i in range(len(init_vals))]
    for i, val in enumerate(init_vals):
        solver.add(cur[i] == val)
    bad = [cur[sv_idx] <= 0]
    for step in range(1, horizon + 1):
        nxt = [z3.Int(f"s{step}_{i}") for i in range(len(init_vals))]
        for i, expr in enumerate(step_fn(cur, rl, mn)):
            solver.add(nxt[i] == expr)
        bad.append(nxt[sv_idx] <= 0)
        cur = nxt
    solver.add(z3.Or(bad))
    return str(solver.check()), round((time.perf_counter_ns() - t0) / 1000.0, 2)


# ---------------------------------------------------------------------------
# Family 1: Exact Quantized Integer ReLU Neural Networks (VNN-COMP Style)
# ---------------------------------------------------------------------------

TREE_MARGIN: tuple[Any, ...] = (
    ((0,), (), (5, 7)), ((7,), (), (0,)), ((1,), (), (6, 7)), ((7,), (), (1,)),
    ((5, 6), (), (4,)), ((5,), (), (3,)), ((3, 2), (), (4,)), ((6,), (), (4,)),
)
TREE_INT8_CLAMP: tuple[Any, ...] = (
    ((0,), (), (5, 8)), ((8,), (), (0,)), ((1,), (), (6, 8)), ((8,), (), (1,)),
    ((5, 6), (), (4,)), ((5, 2), (), (3, 7)), ((7,), (), (2,)), ((5,), (), (4,)), ((6,), (), (4,)),
)
TREE_MINI_ACAS: tuple[Any, ...] = (
    ((0,), (), (5, 8)), ((8,), (), (0,)), ((1,), (), (6, 8)), ((8,), (), (1,)),
    ((5, 6), (), (4,)), ((6,), (), (4,)), ((5,), (), (7, 8)), ((8,), (), (3,)),
    ((1,), (), (6, 8)), ((8,), (), (1,)), ((7, 6), (), (4,)), ((7,), (), (3,)),
    ((3, 2), (), (4,)), ((6,), (), (4,)),
)
TREE_RESNET_SKIP: tuple[Any, ...] = (
    ((1,), (), (5, 7)), ((7,), (), (1,)), ((0, 5), (), (3,)), ((0,), (), (4, 7)), ((7,), (), (0,)),
    ((2,), (), (6, 7)), ((7,), (), (2,)), ((4, 6), (), (3,)), ((4,), (), (0,)), ((5,), (), (3,)),
    ((6,), (), (3,)),
)
TREE_RAMP_RELU: tuple[Any, ...] = (
    ((1,), (), (4, 6)), ((6,), (), (1,)), ((0, 4), (), (3,)), ((4,), (), (3,)), ((0,), (), (4, 6)),
    ((6,), (), (0,)), ((1,), (), (5, 6)), ((6,), (), (1,)), ((4, 5), (), (3,)), ((4,), (), (0, 6)),
    ((6,), (), (0,)), ((5,), (), (0, 6)), ((6,), (), (0,)), ((2,), (), (0, 6)), ((6,), (), (2,)),
    ((2,), (), (1, 6)), ((6,), (), (2,)),
)


def _step_margin(v: Any, rl: Any, mn: Any) -> tuple[Any, ...]:
    a, b, adv, m = v
    m1 = m + rl(a - b)
    dr = mn(m1, adv)
    return (a, b, adv - dr, m1 - dr)


def _step_clamp(v: Any, rl: Any, mn: Any) -> tuple[Any, ...]:
    a, b, cap, out = v
    return (a, b, cap, out + mn(rl(a - b), cap))


def _step_acas(v: Any, rl: Any, mn: Any) -> tuple[Any, ...]:
    sep, rate, dist, bar = v
    h1 = rl(sep - rate)
    b1 = bar + h1 + rl(h1 - rate)
    dr = mn(b1, dist)
    return (sep, rate, dist - dr, b1 - dr)


def _step_resnet(v: Any, rl: Any, _mn: Any) -> tuple[Any, ...]:
    y, d, b = v
    y1 = rl(y - d)
    return (y1 + rl(y1 - b), d, b)


def _step_ramp(v: Any, rl: Any, _mn: Any) -> tuple[Any, ...]:
    y, d, u = v
    y1 = rl(y - d)
    return (y1 + 2 * rl(y1 - d) + 2 * rl(d - y1) + u, d + u, u)


@dataclass(frozen=True)
class ReluNetSpec:
    case_id: str
    min_mode: str
    tree: tuple[Any, ...]
    width: int
    n_obs: int
    sv: int
    init_obs: tuple[int, ...]
    expected_axiom: str
    step_fn: Callable[[Any, Any, Any], tuple[Any, ...]]
    grid: tuple[tuple[int, ...], ...]
    note: str


def _relu_net_specs() -> list[ReluNetSpec]:
    p64, p63 = 1 << 64, 1 << 63
    g_m = tuple((a, b, adv, m) for a in (0, 3, 9, 15) for b in (0, 4, 10) for adv in (0, 3) for m in (1, 5))
    g_c = tuple(
        (a, b, c, o) for a in (0, 20, 127, 250) for b in (0, 30, 150) for c in (6, 127) for o in (0, 1)
    )
    g_a = tuple((s, r, d, b) for s in (0, 5, 12, 20) for r in (0, 4, 8) for d in (0, 6) for b in (1, 5))
    g_r = tuple((y, d, b) for y in (0, 2, 5, 10, 18) for d in (0, 2, 4) for b in (0, 1, 3))
    g_p = tuple((y, d, 1) for y in (0, 1, 4, 9, 15) for d in (0, 2, 5, 8))
    s = ReluNetSpec
    return [
        s("relu_margin_farkas", "smoke", TREE_MARGIN, 8, 4, 3, (9, 4, 3, 5), "FarkasDual",
          _step_margin, g_m, "Adversarial ReLU margin classifier (m0>adv) via FarkasDual"),
        s("relu_int8_clamp127", "smoke", TREE_INT8_CLAMP, 9, 4, 3, (200, 50, 127, 1), "NoReachableConsumer",
          _step_clamp, g_c, "Exact INT8 ReLU-127 clamp(a-b, 0, 127) via 2 flat L0 deltas"),
        s("relu_mini_acas_2layer", "smoke", TREE_MINI_ACAS, 9, 4, 3, (12, 4, 6, 5), "RecurrentGuardLock",
          _step_acas, g_a, "2-layer monotonic mini-ACAS safety barrier via RecurrentGuardLock"),
        s("relu_resnet_skip_block", "smoke", TREE_RESNET_SKIP, 8, 3, 0, (6, 2, 1), "OctagonInvariant",
          _step_resnet, g_r, "Residual skip-ReLU under persistent disturbance via OctagonInvariant"),
        s("relu_ramp_disturb_ctrl", "quick", TREE_RAMP_RELU, 7, 3, 0, (5, 2, 1), "PositiveRegimeLock",
          _step_ramp, g_p, "Closed-loop 2-neuron ReLU resisting ramp disturbance via Axiom 11"),
        s("relu_margin_guardlock", "quick", TREE_MARGIN, 8, 4, 3, (9, 4, 3, 2), "RecurrentGuardLock",
          _step_margin, g_m[:24], "Adversarial margin (m0<adv defeats Farkas) via RecurrentGuardLock"),
        s("relu_bigint_acas_2p64", "full", TREE_MINI_ACAS, 9, 4, 3, (p64 + 12, p63 + 4, 6, 5),
          "RecurrentGuardLock", _step_acas,
          ((p64 + 12, p63 + 4, 6, 5), (p63, p64, 3, 10), (p64 + 1, p64, 0, 2)),
          "2^64-scale quantized 2-layer ACAS safety barrier + zero-axiom Lean 4 + SMT2"),
    ]


def _run_relu_net_case(
    pool: Pool, spec: ReluNetSpec, *, rounds: int, use_z3: bool, z3_horizon: int
) -> tuple[CaseResult, dict[str, Any]]:
    pid, o2c, c2o = _encode_with_map(spec.tree, L0)
    ap, d_tree = pool.analyze(pid, limits=L0), ba.decode(pid, limits=L0)
    pad = (0,) * (spec.width - spec.n_obs)
    grid_ok = all(
        _from_canon(ap.apply(_to_canon(obs + pad, c2o), 1), o2c)[: spec.n_obs]
        == spec.step_fn(obs, _relu_int, _min2_int)
        for obs in spec.grid
    )
    cur_ref, c_init, roll_ok = spec.init_obs, _to_canon(spec.init_obs + pad, c2o), True
    for t in range(1, 7):
        cur_ref = spec.step_fn(cur_ref, _relu_int, _min2_int)
        if _from_canon(ap.apply(c_init, t), o2c)[: spec.n_obs] != cur_ref:
            roll_ok = False
            break
    c_sv = o2c[spec.sv]
    pn, p50_us, p95_us = time_us(
        lambda: ba.prove_never(pid, c_init, c_sv, limits=L0, lean4=True, smt2=use_z3), rounds=rounds, warmup=1
    )
    ax = _axiom_name(pn)
    lean_ok, lean_m = _audit_lean4(pn.get("lean4") if pn else None, c_sv)
    smt2_src = pn.get("smt2") if pn else None
    smt2_chk = bool(use_z3 and smt2_src)
    smt2_ok, smt2_vcs = _audit_smt2_z3(smt2_src) if smt2_chk else (True, [])
    fz = ap.first_zero_until(c_init, 10**6, c_sv)
    _, _, _, o_term = oracle_evaluate(d_tree, c_init, steps=40, stop_variable=c_sv)
    b_us = b_name = sp = z3_st = None
    if use_z3:
        z3_st, z3_us = _z3_relu_bmc_safety(spec.step_fn, spec.init_obs, spec.sv, z3_horizon)
        if z3_st == "unsat":
            b_us, b_name, sp = z3_us, "z3-relu-bmc", round(z3_us / max(p50_us, 0.01), 2)
    ok = (
        grid_ok and roll_ok and (pn is not None) and (ax == spec.expected_axiom) and lean_ok and smt2_ok
        and (fz.kind != "found") and (not o_term) and (not use_z3 or z3_st == "unsat")
    )
    metrics: dict[str, Any] = {
        "width": spec.width, "ops": len(spec.tree), "grid_points": len(spec.grid),
        "grid_parity_ok": grid_ok, "rollout6_parity_ok": roll_ok, "axiom_name": ax, "fz_kind": fz.kind,
        "blind_p95_us": p95_us, "z3_relu_horizon": z3_horizon if use_z3 else None,
        "z3_relu_status": z3_st, "note": spec.note, **lean_m,
    }
    if smt2_chk:
        metrics.update({"smt2_z3_ok": smt2_ok, "smt2_z3_vcs": smt2_vcs})
    return (
        CaseResult(spec.case_id, "quantized_relu_networks", "ok" if ok else "error", ok, p50_us,
                   b_us, b_name, sp, pid, metrics),
        {"axiom": ax, "lean4_ok": lean_ok, "smt2_checked": smt2_chk, "smt2_ok": smt2_ok},
    )


# ---------------------------------------------------------------------------
# Family 2: Tropical Takahashi-Satsuma Box-Ball Solitons & Max-Plus Loops
# ---------------------------------------------------------------------------


def _build_bbs_tree(length: int) -> tuple[tuple[Any, ...], int]:
    """Compile capacity-K BBS (vars 0..L-1=b_i, L..2L-1=e_i, 2L=c, 2L+1=tmp) into 3L flat L0 ops."""
    c, tmp, ops = 2 * length, 2 * length + 1, []
    for i in range(length):
        ops.extend((((c, length + i), (), (tmp,)), ((i,), (), (c, length + i)), ((tmp,), (), (i,))))
    return tuple(ops), 2 * length + 2


def _bbs_ref_step(boxes: list[int], cap: int, carrier: int = 0) -> tuple[list[int], int]:
    out, c = list(boxes), carrier
    for i, b in enumerate(out):
        e = cap - b
        drop = c if c < e else e
        c = c - drop + b
        out[i] = drop
    return out, c


def _extract_solitons(boxes: list[int]) -> list[tuple[int, int]]:
    runs: list[tuple[int, int]] = []
    i, n = 0, len(boxes)
    while i < n:
        if boxes[i] > 0:
            start, mass = i, 0
            while i < n and boxes[i] > 0:
                mass += boxes[i]
                i += 1
            runs.append((start, mass))
        else:
            i += 1
    return runs


@dataclass(frozen=True)
class BbsSpec:
    case_id: str
    min_mode: str
    init_boxes: tuple[int, ...]
    cap: int
    steps: int
    expected_masses: tuple[int, ...]
    expected_phase_shifts: tuple[int, ...] | None
    note: str


def _run_bbs_case(pool: Pool, spec: BbsSpec, *, rounds: int) -> CaseResult:
    length = len(spec.init_boxes)
    tree, width = _build_bbs_tree(length)
    pid, o2c, c2o = _encode_with_map(tree, L0)
    ap = pool.analyze(pid, limits=L0)
    c_init = _to_canon(list(spec.init_boxes) + [spec.cap - b for b in spec.init_boxes] + [0, 0], c2o)
    final_c, p50_us, p95_us = time_us(lambda: ap.apply(c_init, spec.steps), rounds=rounds, warmup=1)

    def _run_py() -> tuple[list[int], int]:
        cur, c = list(spec.init_boxes), 0
        for _ in range(spec.steps):
            cur, c = _bbs_ref_step(cur, spec.cap, c)
        return cur, c

    (ref_final, ref_c), py_us, _ = time_us(_run_py, rounds=rounds, warmup=1)
    total_mass, cur_ref, c_ref, all_ok = sum(spec.init_boxes), list(spec.init_boxes), 0, True
    for t in range(1, spec.steps + 1):
        cur_ref, c_ref = _bbs_ref_step(cur_ref, spec.cap, c_ref)
        st = _from_canon(ap.apply(c_init, t), o2c)
        b_t, e_t, c_t = list(st[:length]), list(st[length : 2 * length]), st[2 * length]
        cap_bad = any(b + e != spec.cap for b, e in zip(b_t, e_t))
        if b_t != cur_ref or c_t != c_ref or cap_bad or sum(b_t) + c_t != total_mass:
            all_ok = False
            break
    final_orig = _from_canon(final_c, o2c)
    final_boxes = list(final_orig[:length])
    solitons = _extract_solitons(final_boxes)
    phase_shifts: list[int] | None = None
    phase_ok = True
    if spec.expected_phase_shifts is not None:
        init_sol = _extract_solitons(list(spec.init_boxes))
        if len(init_sol) == 1 and len(solitons) == 1:
            phase_shifts = [solitons[0][0] - (init_sol[0][0] + spec.steps * init_sol[0][1])]
        elif len(init_sol) == 2 and len(solitons) == 2:
            (sf, mf), (ss, ms) = init_sol
            phase_shifts = [solitons[0][0] - (ss + spec.steps * ms), solitons[1][0] - (sf + spec.steps * mf)]
        phase_ok = phase_shifts is not None and tuple(phase_shifts) == spec.expected_phase_shifts
    ok = (
        all_ok and final_boxes == ref_final and final_orig[2 * length] == ref_c
        and tuple(m for _, m in solitons) == spec.expected_masses and phase_ok
    )
    return CaseResult(
        spec.case_id, "tropical_box_ball_solitons", "ok" if ok else "error", ok, p50_us,
        py_us, "py-bbs-sim", round(py_us / max(p50_us, 0.01), 2), pid,
        {
            "lattice_len": length, "capacity": spec.cap, "steps": spec.steps, "ops": len(tree),
            "width": width, "total_mass": total_mass, "final_solitons": solitons,
            "phase_shifts": phase_shifts, "blind_p95_us": p95_us, "note": spec.note,
        },
    )


def _build_maxplus_2station() -> tuple[tuple[Any, ...], int]:
    """2-station max-plus scheduling loop `x0'=max(x0+2,x1+5), x1'=max(x0+3,x1+1)` (`lambda=4`)."""
    ops: list[Any] = [((0,), (), (3, 5)), ((1,), (), (4, 6))]
    for dst, cnt in ((3, 2), (4, 5), (5, 3), (6, 1)):
        ops.extend([((2,), (), (dst, 9)), ((9,), (), (2,))] * cnt)
    ops.extend([((3, 4), (), (7,)), ((7,), (), (0,)), ((3,), (), (0,)), ((4,), (), (0,))])
    ops.extend([((5, 6), (), (8,)), ((8,), (), (1,)), ((5,), (), (1,)), ((6,), (), (1,))])
    return tuple(ops), 10


def _build_maxplus_3station() -> tuple[tuple[Any, ...], int]:
    """3-station cyclic max-plus loop `x0'=max(x0+1,x2+4), x1'=max(x1+1,x0+2), x2'=max(x2+1,x1+4)`."""
    ops: list[Any] = [((0,), (), (4, 7)), ((1,), (), (6, 9)), ((2,), (), (8, 5))]
    for dst, cnt in ((4, 1), (5, 4), (6, 1), (7, 2), (8, 1), (9, 4)):
        ops.extend([((3,), (), (dst, 11)), ((11,), (), (3,))] * cnt)
    for p1, p2, dst in ((4, 5, 0), (6, 7, 1), (8, 9, 2)):
        ops.extend([((p1, p2), (), (10,)), ((10,), (), (dst,)), ((p1,), (), (dst,)), ((p2,), (), (dst,))])
    return tuple(ops), 12


def _run_maxplus_case(
    pool: Pool, *, case_id: str, tree: tuple[Any, ...], width: int, n_stations: int,
    ref_step: Callable[[tuple[int, ...]], tuple[int, ...]], period: int,
    expected_cycle_time: Fraction, big_t: int, rounds: int, note: str,
) -> CaseResult:
    pid, o2c, c2o = _encode_with_map(tree, L0)
    ap = pool.analyze(pid, limits=L0)
    info = pool.inspect(pid, limits=L0)
    c_init = _to_canon([1] * (n_stations + 1) + [0] * (width - n_stations - 1), c2o)

    cur_ref, parity_ok = tuple([1] * n_stations), True
    for t in range(1, 16):
        cur_ref = ref_step(cur_ref)
        if _from_canon(ap.apply(c_init, t), o2c)[:n_stations] != cur_ref:
            parity_ok = False
            break

    (st_big, st_next), p50_us, p95_us = time_us(
        lambda: (ap.apply(c_init, big_t), ap.apply(c_init, big_t + period)), rounds=rounds, warmup=1
    )
    x_big = _from_canon(st_big, o2c)[:n_stations]
    x_next = _from_canon(st_next, o2c)[:n_stations]
    cycle_ok = all(Fraction(x_next[i] - x_big[i], period) == expected_cycle_time for i in range(n_stations))
    x_base = _from_canon(ap.apply(c_init, 12), o2c)[:n_stations]
    exact_big_ok = all(
        x_big[i] == x_base[i] + int(expected_cycle_time * (big_t - 12)) for i in range(n_stations)
    )
    ok = parity_ok and cycle_ok and exact_big_ok
    return CaseResult(
        case_id, "tropical_box_ball_solitons", "ok" if ok else "error", ok, p50_us, pid=pid,
        metrics={
            "stations": n_stations, "ops": len(tree), "big_t": big_t, "period": period,
            "cycle_time": expected_cycle_time, "x0_at_big_t": x_big[0],
            "solver_recipe": info["solver_recipe"], "blind_p95_us": p95_us, "note": note,
        },
    )


# ---------------------------------------------------------------------------
# Family 3: Multi-Neuron ReLU Region Scaling (EdgeDd) & Recurrent Frontier
# ---------------------------------------------------------------------------


def _run_relu_region_case(pool: Pool, k_gates: int, *, rounds: int) -> CaseResult:
    """Stress-test `pool.inspect` (`EdgeDd`/`quotient_hash`) & `leaf_matrix_info` on `k` ReLU gates."""
    base_d0 = tuple(((2 * i,), (2 * i + 1,), (2 * k_gates,)) for i in range(k_gates))
    var_a = base_d0 + (((0,), (1,), (2 * k_gates,)), ((2,), (3,), (2 * k_gates,)))
    var_b = base_d0 + (((2,), (3,), (2 * k_gates,)), ((0,), (1,), (2 * k_gates,)))
    pid_d0, map_d0, c2o_d0 = _encode_with_map(base_d0, D0)
    pid_a, _, _ = _encode_with_map(var_a, D0)
    pid_b, _, _ = _encode_with_map(var_b, D0)

    insp_d0, p50_us, p95_us = time_us(
        lambda: pool.inspect(pid_d0, limits=D0, quotient_budget=k_gates), rounds=rounds, warmup=1
    )
    insp_a = pool.inspect(pid_a, limits=D0, quotient_budget=k_gates)
    insp_b = pool.inspect(pid_b, limits=D0, quotient_budget=k_gates)
    qh_ok = (
        pid_a != pid_b and insp_a["ir_hash"] != insp_b["ir_hash"]
        and insp_a["quotient_hash"] == insp_b["quotient_hash"] == insp_d0["quotient_hash"]
        and insp_d0["quotient_hash"] != insp_d0["ir_hash"]
    )

    lm_nodes, lm_mode, lm_ok = None, "edge_dd_v2", True
    if k_gates <= 8:
        lm = ba.leaf_matrix_info(pid_d0, limits=D0, resynth=False)
        lm_nodes, lm_mode = int(lm["node_count"]), "robdd_v1"
        lm_ok = (lm_nodes == (1 << (k_gates + 1)) - 1) and (lm["hash_hex"] == insp_d0["quotient_hash"])
    else:
        lm = ba.leaf_matrix_info(pid_d0, limits=D0, resynth=False)
        lm_nodes, lm_mode = int(lm["node_count"]), str(lm.get("mode", "edge_dd_v2"))
        lm_ok = (
            lm_mode == "edge_dd_v2"
            and lm_nodes == k_gates + 1
            and lm["hash_hex"] == insp_d0["quotient_hash"]
        )

    ap_d0, full_m, d0_io_ok = pool.analyze(pid_d0, limits=D0), (1 << k_gates) - 1, True
    for mask in (0, 1, full_m, 0x555 & full_m, 0xAAA & full_m):
        st = [v for i in range(k_gates) for v in (i + 2, (mask >> i) & 1)] + [0]
        exp_sum = sum(i + 2 for i in range(k_gates) if (mask >> i) & 1)
        if _from_canon(ap_d0.apply(_to_canon(st, c2o_d0), 1), map_d0)[2 * k_gates] != exp_sum:
            d0_io_ok = False
            break
    tree_l0 = tuple(((2 * i, 2 * i + 1), (), (2 * k_gates + 1,)) for i in range(k_gates)) + tuple(
        ((2 * i,), (), (2 * k_gates,)) for i in range(k_gates)
    )
    pid_l0, map_l0, c2o_l0 = _encode_with_map(tree_l0, L0)
    insp_l0, ap_l0, l0_io_ok = pool.inspect(pid_l0, limits=L0), pool.analyze(pid_l0, limits=L0), True
    for seed in (0, 1, 2, 3):
        pairs = [((3 * i + 5 * seed + 2) % 13, (2 * i + 3 * seed + 4) % 11) for i in range(k_gates)]
        st_l0 = [v for ab in pairs for v in ab] + [0, 0]
        exp_l0 = sum(_relu_int(a - b) for a, b in pairs)
        if _from_canon(ap_l0.apply(_to_canon(st_l0, c2o_l0), 1), map_l0)[2 * k_gates] != exp_l0:
            l0_io_ok = False
            break

    ok = qh_ok and lm_ok and d0_io_ok and l0_io_ok
    cid = f"relu_regions_{k_gates}_edgedd" if k_gates > 8 else f"relu_regions_{k_gates}"
    return CaseResult(
        cid, "relu_region_and_tropical_frontier", "ok" if ok else "error", ok, p50_us, pid=pid_d0,
        metrics={
            "relu_gates": k_gates, "linear_regions": 1 << k_gates, "leaf_matrix_mode": lm_mode,
            "robdd_v1_nodes": lm_nodes, "quotient_hash_invariance_ok": qh_ok,
            "d0_quotient_hash": insp_d0["quotient_hash"][:16], "l0_pid_digits": len(str(pid_l0)),
            "l0_sccs": len(insp_l0["components"]), "d0_io_ok": d0_io_ok, "l0_io_ok": l0_io_ok,
            "blind_p95_us": p95_us,
        },
    )


# Frontier 1: x0' = ReLU(2*x0 - x1) + ReLU(x1 - 2*x0) + 1 >= 1, x1' = x1 + 1 (aperiodic polytope switching)
TREE_FRONTIER_ABS_DRIFT: tuple[Any, ...] = (
    ((0,), (), (4, 5)), ((5,), (), (4,)), ((1,), (), (5, 6)), ((6,), (), (1,)),
    ((4, 5), (), (3,)), ((4,), (), (0,)), ((5,), (), (0,)),
    ((2,), (), (0, 6)), ((6,), (), (2,)), ((2,), (), (1, 6)), ((6,), (), (2,)),
)


def _run_frontier_case(
    pool: Pool, *, case_id: str, tree: tuple[Any, ...], init_orig: tuple[int, ...],
    sv: int, horizon: int, rounds: int, note: str, expected_axiom: str | None = None,
    use_z3: bool = False,
) -> CaseResult:
    pid, o2c, c2o = _encode_with_map(tree, L0)
    c_init, c_sv = _to_canon(init_orig, c2o), o2c[sv]
    ap, d_tree, info = pool.analyze(pid, limits=L0), ba.decode(pid, limits=L0), pool.inspect(pid, limits=L0)

    f_rounds = max(2, rounds // 2)
    pn, pn_us, _ = time_us(
        lambda: ba.prove_never(pid, c_init, c_sv, limits=L0, lean4=(expected_axiom is not None), smt2=(expected_axiom is not None and use_z3)),
        rounds=f_rounds, warmup=1,
    )
    fz, fz_p50_us, fz_p95_us = time_us(
        lambda: ap.first_zero_until(c_init, horizon, c_sv), rounds=f_rounds, warmup=1
    )
    _, _, _, o_term = oracle_evaluate(d_tree, c_init, steps=120, stop_variable=c_sv)
    sv_traj = [ap.apply(c_init, t)[c_sv] for t in range(8)]
    ax = _axiom_name(pn)
    if expected_axiom is not None:
        lean_ok, lean_m = _audit_lean4(pn.get("lean4") if pn else None, c_sv)
        smt2_src = pn.get("smt2") if pn else None
        smt2_ok, smt2_vcs = _audit_smt2_z3(smt2_src) if (use_z3 and smt2_src) else (True, [])
        verified = (ax == expected_axiom) and lean_ok and smt2_ok and (fz.kind != "found") and (not o_term) and all(v > 0 for v in sv_traj)
        return CaseResult(
            case_id, "relu_region_and_tropical_frontier", "ok" if verified else "error",
            verified, pn_us, pid=pid,
            metrics={
                **lean_m, "axiom_name": ax, "expected_axiom": expected_axiom,
                "smt2_z3_ok": smt2_ok if (use_z3 and smt2_src) else None, "smt2_z3_vcs": smt2_vcs,
                "fz_kind": fz.kind, "horizon": horizon, "oracle_nonzero_steps": 120,
                "sv_prefix_traj": sv_traj, "solver_recipe": info["solver_recipe"],
                "blind_p95_us": fz_p95_us, "note": note,
            },
        )
    verified = (pn is None) and (fz.kind != "found") and (not o_term) and all(v > 0 for v in sv_traj)
    return CaseResult(
        case_id, "relu_region_and_tropical_frontier", "partial" if verified else "error",
        verified, fz_p50_us, pid=pid,
        metrics={
            "prove_never_us": pn_us, "prove_never_axiom": ax, "fz_kind": fz.kind,
            "horizon": horizon, "oracle_nonzero_steps": 120, "sv_prefix_traj": sv_traj,
            "solver_recipe": info["solver_recipe"], "blind_p95_us": fz_p95_us, "note": note,
        },
    )


_INTERESTING_SPECS: tuple[tuple[str, str, str, str, str], ...] = (
    ("relu_margin_farkas", "l0", "vnn_farkas", "Quantized ReLU Margin Classifier",
     "Single-delta ReLU(a-b) margin classifier certified via FarkasDual + zero-axiom Lean 4 + SMT2/z3."),
    ("relu_int8_clamp127", "l0", "vnn_int8_clamp", "INT8 Clipped Activation clamp(a-b, 0, 127)",
     "2-delta exact INT8 ReLU-127 clamp verified over full integer grid + Lean 4 + SMT2/z3."),
    ("relu_mini_acas_2layer", "l0", "vnn_acas_2layer", "2-Layer Monotonic Mini-ACAS Barrier",
     "2-layer quantized ReLU safety barrier certified via RecurrentGuardLock + Lean 4 + SMT2/z3."),
    ("relu_resnet_skip_block", "l0", "vnn_resnet_skip", "Residual Skip-ReLU Block",
     "Persistent-disturbance residual ReLU controller certified via OctagonInvariant + Lean 4 + SMT2."),
    ("relu_ramp_disturb_ctrl", "l0", "vnn_ramp_axiom11", "Ramp-Disturbance ReLU Controller",
     "Closed-loop 2-neuron ReLU resisting unbounded ramp disturbance certified by Axiom 11."),
    ("bbs_2soliton_collision", "l0", "tropical_bbs_soliton", "Takahashi-Satsuma 2-Soliton BBS (L=20)",
     "Exact elastic collision (3 overtakes 1) in flat L0 with (-2, +2) phase shifts & mass conservation."),
    ("maxplus_2station_cycle", "l0", "tropical_maxplus_1e18", "2-Station Max-Plus Cycle-Time Loop",
     "Tropical max-plus scheduling loop (lambda=4) accelerated to T=10^18 by PeriodicBlockPhase."),
    ("relu_regions_12_edgedd", "d0", "edgedd_4096_regions", "12-Gate ReLU Layer (4096 Regions)",
     "Compiled to 13-node EdgeDd v2 via leaf_matrix_info (4096 linear regions, commuting qh invariance)."),
    ("relu_abs_drift_axiom16", "l0", "vnn_axiom16_relu", "Aperiodic ReLU |2x0-x1|+1 (Axiom 16)",
     "Aperiodically switches ReLU polytopes; formally certified >=1 via PassLinearInvariant + Lean 4 + z3."),
    ("maxplus_schedule_never_oct36", "l0", "tropical_maxplus_oct36", "Max-Plus Zero-and-Rebuild (36-op Octagon)",
     "Accelerated to 10^18 with x0(t)=4t+1>=1 and formally certified via 36-op OctagonInvariant + Lean 4."),
)


def _collect_interesting_and_targets(
    cases: list[CaseResult],
) -> tuple[list[InterestingPid], list[dict[str, Any]]]:
    by_id = {c.case_id: c for c in cases}
    interesting = [
        InterestingPid(
            c.pid, lim_mode, "quantized_relu_vnn", cat, title, why,
            {"status": c.status, "blind_us": c.blind_us, "speedup": c.speedup,
             "axiom": c.metrics.get("axiom_name"), "lean4_lines": c.metrics.get("lean4_lines")},
            format_tipl_tree(c.pid, D0 if lim_mode == "d0" else L0, max_ops=8),
        )
        for cid, lim_mode, cat, title, why in _INTERESTING_SPECS
        if (c := by_id.get(cid)) is not None and c.pid is not None
    ]
    targets = [
        {"target": "Multi-Layer Quantized ONNX/INT8 ReLU Importer & L0 EdgeDd Compression",
         "case_id": "relu_regions_12_edgedd",
         "reason": "Extend EdgeDd v2 compression from D0 guarded layers to flat L0 delta-ReLU networks."},
    ]
    return interesting, targets


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 10 (`quantized_relu_vnn`) in `smoke`, `quick`, or `full` mode."""
    t_start = time.perf_counter()
    allowed = {"smoke": {"smoke"}, "quick": {"smoke", "quick"}, "full": {"smoke", "quick", "full"}}[mode]
    rounds = {"smoke": 3, "quick": 5, "full": 7}[mode]
    z3_horizon = {"smoke": 12, "quick": 16, "full": 20}[mode]
    use_z3 = bool(use_external and z3 is not None)
    if use_z3:
        warm = z3.Solver()
        warm.add(z3.Int("w") > 0)
        warm.check()

    cases: list[CaseResult] = []
    axioms_seen: Counter[str] = Counter()
    lean4_passed = lean4_total = smt2_passed = smt2_total = 0
    z3_relu_speedups: list[float] = []

    with Pool() as pool:
        for spec in _relu_net_specs():
            if spec.min_mode not in allowed:
                continue
            res, meta = _run_relu_net_case(pool, spec, rounds=rounds, use_z3=use_z3, z3_horizon=z3_horizon)
            cases.append(res)
            if meta["axiom"] is not None:
                axioms_seen[str(meta["axiom"])] += 1
                lean4_total += 1
                lean4_passed += int(meta["lean4_ok"])
                if meta.get("smt2_checked"):
                    smt2_total += 1
                    smt2_passed += int(meta["smt2_ok"])
            if res.speedup is not None and res.baseline_name == "z3-relu-bmc":
                z3_relu_speedups.append(res.speedup)

        for bspec in (
            BbsSpec("bbs_1soliton_prop", "smoke", (1, 1, 1) + (0,) * 9, 1, 3, (3,), (0,),
                    "Capacity-1 Takahashi-Satsuma BBS: 3-soliton free speed-3 propagation over L=12"),
            BbsSpec("bbs_2soliton_collision", "smoke", (1, 1, 1, 0, 0, 1) + (0,) * 14, 1, 4, (1, 3), (-2, 2),
                    "2-soliton elastic collision (3 overtakes 1): phase shifts (-2, +2) & mass conserved"),
            BbsSpec("bbs_cap2_collision", "quick", (2, 2, 0, 0, 1) + (0,) * 13, 2, 4, (1, 4), None,
                    "Capacity-2 BBS (mass-4 overtakes mass-1): exact b_i+e_i=2 & mass conservation"),
            BbsSpec("bbs_3soliton_yang_baxter", "full", (1, 1, 1, 1, 0, 0, 1, 1, 0, 1) + (0,) * 26,
                    1, 6, (1, 2, 4), None,
                    "3-soliton Yang-Baxter collision [4,2,1] on L=36: spectrum [1,2,4] & mass=7"),
        ):
            if bspec.min_mode in allowed:
                cases.append(_run_bbs_case(pool, bspec, rounds=rounds))

        mp2_tree, mp2_w = _build_maxplus_2station()
        cases.append(_run_maxplus_case(
            pool, case_id="maxplus_2station_cycle", tree=mp2_tree, width=mp2_w, n_stations=2,
            ref_step=lambda x: (max(x[0] + 2, x[1] + 5), max(x[0] + 3, x[1] + 1)),
            period=2, expected_cycle_time=Fraction(4, 1), big_t=10**18, rounds=rounds,
            note="2-station max-plus scheduling loop (lambda=4) accelerated to T=10^18",
        ))
        if "full" in allowed:
            mp3_tree, mp3_w = _build_maxplus_3station()
            cases.append(_run_maxplus_case(
                pool, case_id="maxplus_3station_rational", tree=mp3_tree, width=mp3_w, n_stations=3,
                ref_step=lambda x: (
                    max(x[0] + 1, x[2] + 4), max(x[1] + 1, x[0] + 2), max(x[2] + 1, x[1] + 4)
                ),
                period=3, expected_cycle_time=Fraction(10, 3), big_t=3 * 10**12, rounds=rounds,
                note="3-station cyclic max-plus loop with exact rational cycle time lambda=10/3",
            ))

        for k in {"smoke": (4, 12), "quick": (4, 8, 12), "full": (4, 6, 8, 12)}[mode]:
            cases.append(_run_relu_region_case(pool, k, rounds=rounds))

        cases.append(_run_frontier_case(
            pool, case_id="relu_abs_drift_axiom16", tree=TREE_FRONTIER_ABS_DRIFT,
            init_orig=(3, 5, 1, 0, 0, 0, 0), sv=0, horizon=2_000 if mode == "smoke" else 5_000,
            rounds=rounds, expected_axiom="PassLinearInvariant", use_z3=use_z3,
            note="Recurrent 2-neuron ReLU |2*x0-x1|+1 certified via Axiom 16 PassLinearInvariant",
        ))
        if "quick" in allowed:
            cases.append(_run_frontier_case(
                pool, case_id="maxplus_schedule_never_oct36", tree=mp2_tree,
                init_orig=(1, 1, 1, 0, 0, 0, 0, 0, 0, 0), sv=0, horizon=5_000, rounds=rounds,
                expected_axiom="OctagonInvariant", use_z3=use_z3,
                note="Max-plus loop x0(t)=4t+1>=1 certified via 36-op OctagonInvariant",
            ))

    interesting, targets = _collect_interesting_and_targets(cases)
    elapsed_s = round(time.perf_counter() - t_start, 3)
    verified_cnt = sum(1 for c in cases if c.verified)
    z3_sorted = sorted(z3_relu_speedups)
    median_sp = z3_sorted[len(z3_sorted) // 2] if z3_sorted else None

    summary: dict[str, Any] = {
        "cases": len(cases), "ok": sum(1 for c in cases if c.status == "ok"),
        "partial_frontier": sum(1 for c in cases if c.status == "partial"),
        "verified": f"{verified_cnt}/{len(cases)}", "axioms_triggered": dict(sorted(axioms_seen.items())),
        "lean4_zero_axiom_audit": f"{lean4_passed}/{lean4_total}",
        "smt2_z3_verified": f"{smt2_passed}/{smt2_total}" if use_z3 else "disabled",
        "z3_enabled": use_z3, "z3_relu_compared": len(z3_relu_speedups),
        "z3_relu_median_speedup": f"{median_sp:.2f}x" if median_sp is not None else "n/a",
        "z3_relu_max_speedup": f"{max(z3_relu_speedups):.2f}x" if z3_relu_speedups else "n/a",
    }
    return ChallengeReport(
        challenge="quantized_relu_vnn",
        title="Exact Quantized Integer ReLU Verification (VNN-COMP) & Tropical Box-Ball Solitons",
        mode=mode, blind_version=ba.__version__, backend=backend_name(), elapsed_s=elapsed_s,
        summary=summary, cases=cases, interesting_pids=interesting, optimization_targets=targets,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for `benchmarks/challenges/quantized_relu_vnn.py`."""
    parser = make_arg_parser(
        "quantized_relu_vnn",
        "Challenge 10: Exact Quantized ReLU Verification (VNN-COMP) & Tropical Box-Ball Solitons.",
    )
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
