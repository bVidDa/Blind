"""Challenge 8 (`sandpile_chipfiring`): Abelian Sandpile Model & Chip-Firing Games.

Three benchmark families exercising exact chip-firing toppling in flat L0 and depth-1 Call TIPL,
exact Abelian Sandpile group algebra (Dhar's burning + Kirchhoff's Matrix-Tree Theorem), and
formal Lean 4 + Z3 SMT-LIB2 proofs of infinite avalanches on sinkless & non-Eulerian digraphs:
- Family 1 (`abelian_sandpile_stabilization`): P2, P3, P4, Star S3, Triangle K3 with sink,
  1D draining cascade, and depth-1 Call bulk relaxation — verified up to 10^12+5 chips.
- Family 2 (`dhar_recurrent_identity`): Exact Dhar burning + fraction-free Bareiss det + TIPL
  sandpile addition & identity (`e + e == e`, `r + e == r`, exact `|Jac(G)|`) on P2, P3, C3, K3.
- Family 3 (`non_eulerian_digraph_frontier`): Sinkless cycles & non-Eulerian digraphs proved
  non-stabilizing via `prove_never(..., lean4=True, smt2=use_z3)` + GeneralL0/Hierarchical frontier.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import re
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
for _p in (str(_REPO_ROOT), str(_REPO_ROOT / "python")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_a4 as ba  # noqa: E402
from blind_a4 import Call  # noqa: E402

from benchmarks.challenges.common import (  # noqa: E402
    CaseResult, ChallengeReport, InterestingPid, backend_name, finalize_cli,
    format_tipl_tree, limits_for_mode, make_arg_parser, time_us,
)

try:
    import z3  # type: ignore[import-untyped]
except Exception:  # pragma: no cover - optional external baseline
    z3 = None

CHALLENGE_ID = "sandpile_chipfiring"
CHALLENGE_TITLE = "Abelian Sandpile Model & Chip-Firing Games"
_L0 = limits_for_mode("l0")
_CANON = limits_for_mode("canonical")
_Z3_TIMEOUT_MS = 500

_MODE_CONFIG: dict[str, dict[str, Any]] = {
    "smoke": {
        "n_small": 47, "n_bench_fast": 8_000, "n_bench_med": 3_000, "n_bench_hier": 2_000,
        "n_huge": 10**8 + 7, "rounds": 3, "dhar_graphs": ("P2", "P3", "C3_sink", "K3_sink"),
        "check_closure": False, "extra_digraphs": False, "frontier_l0_h": 200, "frontier_hier_h": 18,
    },
    "quick": {
        "n_small": 73, "n_bench_fast": 40_000, "n_bench_med": 20_000, "n_bench_hier": 6_000,
        "n_huge": 10**10 + 13, "rounds": 3, "dhar_graphs": ("P2", "P3", "C3_sink", "K3_sink", "P4", "S3"),
        "check_closure": True, "extra_digraphs": True, "frontier_l0_h": 400, "frontier_hier_h": 26,
    },
    "full": {
        "n_small": 113, "n_bench_fast": 120_000, "n_bench_med": 60_000, "n_bench_hier": 20_000,
        "n_huge": 10**12 + 5, "rounds": 5, "dhar_graphs": ("P2", "P3", "C3_sink", "K3_sink", "P4", "S3"),
        "check_closure": True, "extra_digraphs": True, "frontier_l0_h": 1_000, "frontier_hier_h": 34,
    },
}


@dataclass(frozen=True)
class SandpileGraph:
    name: str
    label: str
    degrees: tuple[int, ...]
    adj: tuple[tuple[int, ...], ...]
    fast_bench: bool = True

    @property
    def n(self) -> int:
        return len(self.degrees)


_SANDPILE_GRAPHS: dict[str, SandpileGraph] = {
    "P2": SandpileGraph("P2", "Path P2 (boundary sinks)", (2, 2), ((1,), (0,)), True),
    "P3": SandpileGraph("P3", "Path P3 (boundary sinks)", (2, 2, 2), ((1,), (0, 2), (1,)), False),
    "P4": SandpileGraph("P4", "Path P4 (boundary sinks)", (2, 2, 2, 2), ((1,), (0, 2), (1, 3), (2,)), False),
    "S3": SandpileGraph("S3", "Star S3 (center deg 3, sinks)", (3, 2, 2, 2), ((1, 2, 3), (0,), (0,), (0,)), False),
    "C3_sink": SandpileGraph("C3_sink", "Cycle C3 (pendent sink at v0)", (3, 2, 2), ((1, 2), (0, 2), (0, 1)), True),
    "K3_sink": SandpileGraph("K3_sink", "Triangle K3 (universal sink)", (3, 3, 3), ((1, 2), (0, 2), (0, 1)), True),
    "cascade_3": SandpileGraph("cascade_3", "1D Discrete Diffusion Cascade", (2, 2, 2), ((1,), (2,), ()), True),
}


# Exact Pure-Python Sandpile, Kirchhoff & Dhar Oracles (Zero Floats)


def _laplacian_matrix(g: SandpileGraph) -> list[list[int]]:
    m = [[0] * g.n for _ in range(g.n)]
    for v in range(g.n):
        m[v][v] = g.degrees[v]
        for nb in g.adj[v]:
            m[nb][v] -= 1
    return m


def _bareiss_det(matrix: list[list[int]]) -> int:
    """Exact fraction-free integer determinant via Bareiss elimination (zero floats)."""
    n, a, sign, prev = len(matrix), [list(r) for r in matrix], 1, 1
    for k in range(n):
        if a[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap], sign = a[swap], a[k], -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = piv
    return sign * a[n - 1][n - 1]


def _solve_exact_linear(matrix: list[list[int]], rhs: list[int]) -> list[Fraction]:
    n = len(matrix)
    aug = [[Fraction(matrix[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def _sim_gauss_seidel(
    degrees: tuple[int, ...], adj: tuple[tuple[int, ...], ...], init: tuple[int, ...] | list[int]
) -> tuple[tuple[int, ...], int, tuple[int, ...]]:
    n, c, u, passes = len(degrees), list(init), [0] * len(degrees), 0
    while True:
        fired, passes = False, passes + 1
        for v in range(n):
            if c[v] >= degrees[v]:
                c[v] -= degrees[v]
                u[v] += 1
                fired = True
                for nb in adj[v]:
                    c[nb] += 1
        if not fired:
            return tuple(c), passes, tuple(u)


def _sim_parallel(
    degrees: tuple[int, ...], adj: tuple[tuple[int, ...], ...], init: tuple[int, ...] | list[int]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    c, u = list(init), [0] * len(degrees)
    while firing := [v for v in range(len(degrees)) if c[v] >= degrees[v]]:
        for v in firing:
            c[v] -= degrees[v]
            u[v] += 1
            for nb in adj[v]:
                c[nb] += 1
    return tuple(c), tuple(u)


def _sim_digraph_steps(
    degrees: tuple[int, ...], adj: tuple[tuple[int, ...], ...], init: list[int], steps: int
) -> list[tuple[int, ...]]:
    c, trace = list(init), [tuple(init)]
    for _ in range(steps):
        for v in range(len(degrees)):
            if c[v] >= degrees[v]:
                c[v] -= degrees[v]
                for nb in adj[v]:
                    c[nb] += 1
        trace.append(tuple(c))
    return trace


def _predict_huge_drop(g: SandpileGraph, n_chips: int) -> tuple[tuple[int, ...], int, tuple[int, ...], int]:
    """Exact O(1) Laplacian-period predictor for huge single-source drop `[n_chips, 0, ...]`."""
    m = _laplacian_matrix(g)
    sol = _solve_exact_linear(m, [1] + [0] * (g.n - 1))
    period = 1
    for f in sol:
        period = period * f.denominator // gcd(period, f.denominator)
    w = [int(f * period) for f in sol]
    rem = (n_chips % period) + 4 * period
    quot = (n_chips - rem) // period
    c_st, p_small, u_small = _sim_gauss_seidel(g.degrees, g.adj, [rem] + [0] * (g.n - 1))
    u_huge = tuple(u_small[i] + quot * w[i] for i in range(g.n))
    for i in range(g.n):
        assert sum(m[i][j] * u_huge[j] for j in range(g.n)) == (n_chips if i == 0 else 0) - c_st[i]
    return c_st, p_small + quot * w[0], u_huge, period


def _dhar_is_recurrent(g: SandpileGraph, cfg: tuple[int, ...]) -> bool:
    """Exact Dhar's burning algorithm for undirected sandpile graph `g`."""
    n = g.n
    if any(cfg[i] < 0 or cfg[i] >= g.degrees[i] for i in range(n)):
        return False
    burned_nbrs = [g.degrees[i] - len(g.adj[i]) for i in range(n)]
    burned, cnt, changed = [False] * n, 0, True
    while changed:
        changed = False
        for i in range(n):
            if not burned[i] and cfg[i] >= g.degrees[i] - burned_nbrs[i]:
                burned[i], cnt, changed = True, cnt + 1, True
                for nb in g.adj[i]:
                    burned_nbrs[nb] += 1
    return cnt == n


# Canonical TIPL Compilers (Flat L0 & Depth-1 Call Bulk Chip-Firing)


def _build_chipfiring_l0(
    degrees: tuple[int, ...], adj: tuple[tuple[int, ...], ...], *, track_fired: bool = True
) -> tuple[tuple[Any, ...], dict[str, Any]]:
    """Compile exact sequential chip-firing toppling into flat L0 TIPL (`max_depth=0`)."""
    n = len(degrees)
    one, a, b, fcnt, f0, f1 = n, n + 1, n + 2, n + 3, n + 4, n + 5
    const_vars = {d - 1: n + 6 + idx for idx, d in enumerate(sorted(d for d in set(degrees) if d >= 3))}
    ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = [((fcnt,), (), ())] if track_fired else []

    def emit_chain(cur: int, alt: int, targets: list[int]) -> None:
        rem = list(targets)
        while len(rem) > 2 or (len(rem) == 2 and rem[0] == rem[1]):
            ops.append(((cur,), (), (rem.pop(0), alt)))
            cur, alt = alt, cur
        ops.append(((cur,), (), tuple(rem)))

    def emit_fanout(src: tuple[int, ...], targets: list[int]) -> None:
        if len(targets) <= 2 and len(set(targets)) == len(targets) and not (set(src) & set(targets)):
            ops.append((src, (), tuple(targets)))
            return
        cur, alt = (f0, f1) if f0 not in src else (f1, f0)
        ops.append((src, (), (cur,)))
        emit_chain(cur, alt, targets)

    for v, d in enumerate(degrees):
        tlist = list(adj[v]) + ([fcnt] if track_fired else [])
        if d == 1:
            ops.append(((v, one), (), (f0,)))
            if len(tlist) <= 1:
                ops.append(((f0,), (), (one,) + tuple(tlist)))
            else:
                ops.append(((f0,), (), (one, f1)))
                emit_chain(f1, a, tlist)
        elif d == 2:
            ops.extend((((v, one), (), (a,)), ((a,), (v,), (b, one)), ((a,), (), (v, one))))
            emit_fanout((v, b), tlist)
        else:
            cd = const_vars[d - 1]
            ops.extend((
                ((v, cd), (), (a,)), ((a,), (v,), (b, cd)), ((a,), (), (v, cd)),
                ((b, one), (), (f0,)), ((f0,), (), (f1, one)), ((b,), (), ()),
            ))
            emit_fanout((v, f1), tlist)
    return tuple(ops), {"one": one, "fcnt": fcnt, "consts": const_vars}


def _build_hier_bulk_2node(out_mult: tuple[int, int]) -> tuple[tuple[Any, ...], dict[str, Any]]:
    """Build depth-1 `Call` bulk-firing 2-node graph (q = x_v // 2, send out_mult[v]*q)."""
    v0, v1, one, a, b, fcnt, f0, f1, timer, cont = range(10)

    def bulk_node(v: int, nbr: int, mult: int) -> tuple[Any, ...]:
        body: list[Any] = [
            ((cont,), (), ()), ((v, one), (), (a,)), ((a,), (v,), (b, one)),
            ((a,), (), (v, one)), ((v, b), (), (f0, cont)),
        ]
        cur, alt = f0, f1
        for _ in range(mult - 1):
            body.append(((cur,), (), (nbr, alt)))
            cur, alt = alt, cur
        body.append(((cur,), (), (nbr, fcnt)))
        return (
            ((v,), (), (a, timer)), ((a,), (), (v,)), ((one,), (), (a, cont)), ((a,), (), (one,)),
            Call(((timer,), (cont,), ()), tuple(body)), ((timer,), (), ()), ((cont,), (), ()),
        )

    ops = (((fcnt,), (), ()),) + bulk_node(v0, v1, out_mult[0]) + bulk_node(v1, v0, out_mult[1])
    return ops, {"one": one, "fcnt": fcnt, "consts": {}}


def _make_state(vmap: dict[int, int], meta: dict[str, Any], chips: tuple[int, ...] | list[int]) -> list[int]:
    st = [0] * len(vmap)
    for i, val in enumerate(chips):
        st[vmap[i]] = val
    st[vmap[meta["one"]]] = 1
    if meta["fcnt"] in vmap:
        st[vmap[meta["fcnt"]]] = 1
    for cval, vid in meta["consts"].items():
        st[vmap[vid]] = cval
    return st


# Proof Auditors, Helpers & Report Constructors


def _classes(info: dict[str, Any], key: str = "engine_class") -> list[str]:
    return [str(c.get(key, "")) for c in info.get("components", [])]


def _axiom_name(res: dict[str, Any] | None) -> str | None:
    ax = (res or {}).get("certificate", {}).get("axiom")
    if isinstance(ax, dict) and ax:
        return str(next(iter(ax.keys())))
    return str(ax) if ax is not None else None


def _audit_lean4(lean4_src: str | None, sv: int) -> tuple[bool, dict[str, Any]]:
    if not isinstance(lean4_src, str) or not lean4_src:
        return False, {"lean4_ok": False, "lean4_lines": 0}
    lines = lean4_src.splitlines()
    code = "\n".join(ln.split("--", 1)[0] for ln in lines)
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
    zero_ax = re.search(r"\baxiom\b", code) is None
    zero_sorry = re.search(r"\b(?:sorry|admit)\b", code) is None
    ok = sig in code and "namespace BlindA4Cert" in code and "end BlindA4Cert" in code and zero_ax and zero_sorry
    return ok, {"lean4_ok": ok, "lean4_zero_axiom": zero_ax, "lean4_zero_sorry": zero_sorry, "lean4_lines": len(lines)}


def _audit_smt2_z3(smt2_src: str | None) -> tuple[bool, list[str]]:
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
        sv = z3.Solver()
        sv.set("timeout", _Z3_TIMEOUT_MS)
        sv.from_string(hdr + "\n" + blk)
        statuses.append(str(sv.check()))
    return all(st == "unsat" for st in statuses), statuses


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
            "bit_len": pid.bit_length(), "width": info["width"], "op_count": info["op_count"],
            "engine_class": _classes(info), "sub_class": _classes(info, "sub_class"), **extra,
        },
        decoded_tree=format_tipl_tree(pid, _L0 if space == "l0" else _CANON),
    ))


def _tipl_stabilize(
    ap: Any, vmap: dict[int, int], meta: dict[str, Any], n_verts: int, chips: tuple[int, ...] | list[int],
    horizon: int,
) -> tuple[tuple[int, ...] | None, int | None, str]:
    st = _make_state(vmap, meta, chips)
    fz = ap.first_zero_until(st, horizon, vmap[meta["fcnt"]])
    if fz.kind != "found" or fz.step is None:
        return None, None, fz.kind
    step = int(fz.step)
    end = ap.apply(st, step)
    return tuple(int(end[vmap[i]]) for i in range(n_verts)), step, fz.kind


# Family 1: Abelian Sandpile Stabilization & Huge-Drop Acceleration


def _py_bulk_p2(n_chips: int) -> tuple[tuple[int, int], int]:
    x0, x1, sweeps = n_chips, 0, 0
    while True:
        sweeps += 1
        q0, x0 = divmod(x0, 2)
        q1, x1 = divmod(x1 + q0, 2)
        x0 += q1
        if q0 == 0 and q1 == 0:
            return (x0, x1), sweeps


def _run_family_1(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> tuple[list[CaseResult], dict[str, Any]]:
    fam, cases = "abelian_sandpile_stabilization", []
    n_small, n_huge, rounds = int(cfg["n_small"]), int(cfg["n_huge"]), int(cfg["rounds"])
    max_huge_steps, best_speedup = 0, 0.0
    for key in ("P2", "P3", "P4", "S3", "K3_sink", "cascade_3"):
        g = _SANDPILE_GRAPHS[key]
        tree, meta = _build_chipfiring_l0(g.degrees, g.adj)
        pid, vmap = ba.encode(tree, limits=_L0)
        info, ap = pool.inspect(pid, limits=_L0), pool.analyze(pid, limits=_L0)
        init_s = [n_small] + [0] * (g.n - 1)
        c_gs, p_gs, u_gs = _sim_gauss_seidel(g.degrees, g.adj, init_s)
        c_par, u_par = _sim_parallel(g.degrees, g.adj, init_s)
        c_tipl, p_tipl, _ = _tipl_stabilize(ap, vmap, meta, g.n, init_s, 10_000)
        n_bench = int(cfg["n_bench_fast"] if g.fast_bench else cfg["n_bench_med"])
        init_b = [n_bench] + [0] * (g.n - 1)
        (c_b, p_b, _), blind_us, _ = time_us(
            lambda a_=ap, v_=vmap, m_=meta, n_=g.n, i_=init_b: _tipl_stabilize(a_, v_, m_, n_, i_, 10**9),
            rounds=rounds, warmup=1,
        )
        (c_py, p_py, _), base_us, _ = time_us(
            lambda d_=g.degrees, a_=g.adj, i_=init_b: _sim_gauss_seidel(d_, a_, i_),
            rounds=max(1, min(3, rounds)), warmup=1,
        )
        c_exp, p_exp, u_exp, period = _predict_huge_drop(g, n_huge)
        init_h = [n_huge] + [0] * (g.n - 1)
        (c_h, p_h, kind_h), huge_us, _ = time_us(
            lambda a_=ap, v_=vmap, m_=meta, n_=g.n, i_=init_h: _tipl_stabilize(a_, v_, m_, n_, i_, 10**15),
            rounds=max(2, rounds - 1), warmup=1,
        )
        ok = (
            c_tipl == c_gs == c_par and u_gs == u_par and p_tipl == p_gs
            and c_b == c_py and p_b == p_py and kind_h == "found" and c_h == c_exp and p_h == p_exp
        )
        max_huge_steps = max(max_huge_steps, int(p_h or 0))
        case = _case(
            f"sandpile_{key.lower()}_stab", fam, ok, blind_us, pid=pid, base_us=base_us, base_name="py_topple",
            metrics={
                "graph": g.label, "engine_class": _classes(info), "sub_class": _classes(info, "sub_class"),
                "n_small": n_small, "small_passes": p_tipl, "abelian_par_match": c_gs == c_par,
                "n_bench": n_bench, "n_huge": n_huge, "huge_passes": p_h, "huge_stable": list(c_h or ()),
                "huge_odometer": list(u_exp), "huge_blind_us": huge_us, "jac_generator_order": period,
            },
        )
        best_speedup = max(best_speedup, case.speedup or 0.0)
        cases.append(case)
        if key in ("P2", "P4", "K3_sink", "S3"):
            _add_interesting(
                interesting, seen_pids, pid=pid, space="l0", category="abelian_sandpile",
                title=f"Abelian Sandpile {g.name} (L0)",
                why=f"Exact {n_huge}-chip drop ({p_h} sweeps) in {huge_us:.1f}us ({_classes(info)[0]}).",
                info=info, extra={"n_huge": n_huge, "huge_passes": p_h, "huge_blind_us": huge_us},
            )

    h_tree, h_meta = _build_hier_bulk_2node((1, 1))
    pid_h, vm_h = ba.encode(h_tree, limits=_CANON)
    inf_h, ap_h = pool.inspect(pid_h, limits=_CANON), pool.analyze(pid_h, limits=_CANON)
    n_hb = int(cfg["n_bench_hier"])
    (hc_b, hp_b, hkind), h_blind_us, _ = time_us(
        lambda: _tipl_stabilize(ap_h, vm_h, h_meta, 2, [n_hb, 0], 100), rounds=rounds, warmup=1
    )
    (hc_py, hp_py, _), h_base_us, _ = time_us(
        lambda: _sim_gauss_seidel((2, 2), ((1,), (0,)), [n_hb, 0]), rounds=max(1, min(3, rounds)), warmup=1
    )
    hc_bulk, hp_bulk = _py_bulk_p2(n_hb)
    h_ok = (
        hkind == "found" and hc_b == hc_bulk == hc_py and hp_b == hp_bulk
        and "GeneralHierarchical" in _classes(inf_h, "sub_class")
    )
    h_case = _case(
        "sandpile_p2_hier_bulk_call", fam, h_ok, h_blind_us, pid=pid_h, base_us=h_base_us,
        base_name="py_single_topple",
        metrics={
            "n_bench": n_hb, "bulk_sweeps": hp_b, "single_topple_sweeps": hp_py, "stable": list(hc_b or ()),
            "engine_class": _classes(inf_h), "sub_class": _classes(inf_h, "sub_class"),
        },
    )
    best_speedup = max(best_speedup, h_case.speedup or 0.0)
    cases.append(h_case)
    _add_interesting(
        interesting, seen_pids, pid=pid_h, space="canonical", category="hier_bulk_sandpile",
        title="Depth-1 Call Bulk Sandpile P2",
        why=f"Exact q=floor(x/2) inner Call loop stabilizes {n_hb} chips in {hp_b} outer sweeps.",
        info=inf_h, extra={"n_bench": n_hb, "bulk_sweeps": hp_b},
    )
    return cases, {"max_huge_steps": max_huge_steps, "best_measured_speedup": best_speedup}


# Family 2: Dhar's Burning Algorithm, Kirchhoff Matrix-Tree & Sandpile Identity


def _run_family_2(
    pool: ba.Pool, cfg: dict[str, Any], interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> tuple[list[CaseResult], dict[str, Any]]:
    fam, cases, total_recurrent = "dhar_recurrent_identity", [], 0
    rounds, check_closure = int(cfg["rounds"]), bool(cfg["check_closure"])

    for key in cfg["dhar_graphs"]:
        g = _SANDPILE_GRAPHS[key]
        trees = _bareiss_det(_laplacian_matrix(g))
        recurrent = [c for c in product(*(range(d) for d in g.degrees)) if _dhar_is_recurrent(g, c)]
        rec_set = set(recurrent)
        total_recurrent += len(recurrent)
        tree, meta = _build_chipfiring_l0(g.degrees, g.adj)
        pid, vmap = ba.encode(tree, limits=_L0)
        info, ap = pool.inspect(pid, limits=_L0), pool.analyze(pid, limits=_L0)

        def t_relax(chips: list[int] | tuple[int, ...]) -> tuple[int, ...]:
            c_out, _, kind = _tipl_stabilize(ap, vmap, meta, g.n, chips, 2_000)
            assert kind == "found" and c_out is not None
            return c_out

        def t_add(c1: tuple[int, ...], c2: tuple[int, ...]) -> tuple[int, ...]:
            return t_relax([c1[i] + c2[i] for i in range(g.n)])

        two_max = [2 * (d - 1) for d in g.degrees]

        def verify_group(relax: Any) -> tuple[tuple[int, ...], bool]:
            s_two = relax(two_max)
            ident = relax([two_max[i] - s_two[i] for i in range(g.n)])
            ok_i = ident in rec_set and relax([2 * x for x in ident]) == ident
            return ident, ok_i and all(relax([r[i] + ident[i] for i in range(g.n)]) == r for r in recurrent)

        (ident_t, id_ok_t), blind_us, _ = time_us(lambda: verify_group(t_relax), rounds=rounds, warmup=1)
        (ident_p, id_ok_p), base_us, _ = time_us(
            lambda: verify_group(lambda ch: _sim_gauss_seidel(g.degrees, g.adj, ch)[0]),
            rounds=rounds, warmup=1,
        )
        closure_ok, orders = True, []
        if check_closure:
            sample = recurrent[:6]
            for r1 in sample:
                for r2 in sample:
                    s12, s21 = t_add(r1, r2), t_add(r2, r1)
                    if s12 != s21 or s12 not in rec_set:
                        closure_ok = False
                cur, ord_r = r1, 1
                while cur != ident_t and ord_r <= trees:
                    cur, ord_r = t_add(cur, r1), ord_r + 1
                orders.append(ord_r)
                if cur != ident_t or trees % ord_r != 0:
                    closure_ok = False

        ok = len(recurrent) == trees > 0 and id_ok_t and id_ok_p and ident_t == ident_p and closure_ok
        cases.append(_case(
            f"dhar_identity_{key.lower()}", fam, ok, blind_us, pid=pid, base_us=base_us, base_name="py_dhar_group",
            metrics={
                "graph": g.label, "kirchhoff_det": trees, "dhar_recurrent_count": len(recurrent),
                "identity_element": list(ident_t), "all_recurrent_identity_ok": id_ok_t,
                "closure_and_lagrange_ok": closure_ok, "sample_element_orders": orders,
            },
        ))
        if key == "C3_sink":
            _add_interesting(
                interesting, seen_pids, pid=pid, space="l0", category="sandpile_group_identity",
                title="Cycle C3 Sandpile Group (|Jac|=3)",
                why=f"Bareiss det=3 matches Dhar burning; TIPL confirms e={list(ident_t)} (e+e=e, r+e=r).",
                info=info, extra={"jac_order": trees, "identity": list(ident_t)},
            )
    return cases, {"dhar_graphs_verified": len(cases), "total_recurrent_verified": total_recurrent}


# Family 3: Sinkless Cycles, Non-Eulerian Digraphs & Formal Never Proofs


_L0_DIGRAPHS: tuple[tuple[Any, ...], ...] = (
    ("sinkless_c2_cycle", "Sinkless 2-Cycle (deg 2)", (2, 2), ((1, 1), (0, 0)), (2, 1), True, False,
     "2-node sinkless cycle with 3 chips fires forever; proved via OctagonInvariant."),
    ("sinkless_c3_cycle", "Sinkless 3-Cycle C3 (|E|=3 chips)", (2, 2, 2), ((1, 2), (0, 2), (0, 1)), (2, 1, 0),
     True, False, "Minimal non-stabilizing C3 config (3 chips=|E|); proved Never + Lean 4 + Z3."),
    ("directed_c3_token_ring", "Directed 3-Cycle Token Ring (deg 1)", (1, 1, 1), ((1,), (2,), (0,)), (1, 0, 0),
     True, False, "Single-chip directed token ring; ConeClosedL0 + OctagonInvariant Lean 4 + Z3."),
    ("non_euler_amp2_growth", "Non-Eulerian Amplifying 2-Digraph (2->2, 2->3)", (2, 2), ((1, 1), (0, 0, 0)), (2, 0),
     True, False, "Unbounded linear avalanche x0(t)=2+t on asymmetric 2-digraph; OctagonInvariant + Lean 4."),
    ("non_euler_asym_2_3", "Non-Eulerian Asymmetric Threshold Digraph (2->3, 3->2)", (2, 3), ((1, 1, 1), (0, 0)),
     (2, 1), True, False, "Mixed deg-2/deg-3 non-Eulerian feedback digraph; proved Never + Lean 4 + Z3."),
    ("non_euler_amp3_growth", "Non-Eulerian Amplifying 3-Digraph", (2, 2, 2), ((1, 2), (2, 0), (0, 0, 1)), (2, 1, 0),
     True, True, "3-node non-Eulerian digraph with +1 gain at v2; proved Never + Lean 4 + Z3."),
    ("non_euler_mixed3_osc", "Non-Eulerian Mixed Sink+Amplifier 3-Digraph", (2, 2, 2), ((1, 1, 1), (0, 2), (0,)),
     (2, 1, 1), True, True, "Partial sink at v2 balanced by amplifier at v0; oscillating infinite avalanche proved."),
    ("frontier_sinkless_c4_w10", "Frontier: Sinkless 4-Cycle C4 (width 10)", (2, 2, 2, 2),
     ((1, 3), (0, 2), (1, 3), (2, 0)), (2, 1, 1, 0), False, False,
     "first_zero_until proves Never, but width=10 exceeds current OctagonInvariant verifier cap."),
    ("frontier_non_euler_amp4_l0", "Frontier: 4-Node Non-Eulerian Amplifying Digraph (width 10)", (2, 2, 2, 2),
     ((1, 2), (2, 3), (3, 0), (0, 0, 1)), (2, 1, 1, 0), False, False,
     "Unbounded avalanche x0(t)=2+t in width-10 GeneralL0; exposes Farkas/Octagon frontier."),
)


def _run_family_3(
    pool: ba.Pool, cfg: dict[str, Any], use_external: bool,
    interesting: list[InterestingPid], seen_pids: set[tuple[int, str]],
) -> tuple[list[CaseResult], dict[str, Any]]:
    fam, cases = "non_eulerian_digraph_frontier", []
    use_z3, rounds = bool(use_external and z3 is not None), int(cfg["rounds"])
    proven_cnt = lean4_cnt = smt2_cnt = frontier_cnt = 0

    def eval_digraph(
        cid: str, title: str, pid: int, space: str, info: dict[str, Any], ap: Any,
        st: list[int], sv: int, hor: int, expect_p: bool, trace_ok: bool, x0_pre: list[int],
        cat: str, why: str, record_pid: bool, require_hier: bool = False,
    ) -> None:
        nonlocal proven_cnt, lean4_cnt, smt2_cnt, frontier_cnt
        lim = _L0 if space == "l0" else _CANON
        fz, fz_us, _ = time_us(lambda: ap.first_zero_until(st, hor, sv), rounds=rounds, warmup=1)
        pn, pn_us, _ = time_us(
            lambda: ba.prove_never(pid, st, sv, limits=lim, lean4=True, smt2=use_z3),
            rounds=max(1, min(3, rounds)), warmup=0,
        )
        ax = _axiom_name(pn)
        lean_ok, lean_meta = _audit_lean4((pn or {}).get("lean4"), sv)
        smt_ok, smt_st = _audit_smt2_z3((pn or {}).get("smt2")) if (use_z3 and space == "l0") else (True, [])
        sub_ok = (not require_hier) or ("GeneralHierarchical" in _classes(info, "sub_class"))
        if expect_p:
            ok = trace_ok and sub_ok and fz.kind == "never" and ax is not None and lean_ok and (smt_ok or not use_z3)
            proven_cnt += int(ok)
            lean4_cnt += int(ok)
            smt2_cnt += int(ok and use_z3 and space == "l0" and smt_ok)
        else:
            frontier_cnt += 1
            ok = trace_ok and sub_ok and fz.kind in ("never", "up_to") and (lean_ok if ax else True)
        cases.append(_case(
            cid, fam, ok, round(fz_us + pn_us, 2) if expect_p else fz_us, pid=pid,
            metrics={
                "title": title, "width": info["width"], "engine_class": _classes(info),
                "sub_class": _classes(info, "sub_class"), "first_zero_kind": fz.kind,
                "first_zero_horizon": hor, "prove_never_axiom": ax, "prove_never_us": pn_us,
                "smt2_z3_ok": smt_ok if (use_z3 and space == "l0" and ax) else None,
                "smt2_z3_statuses": smt_st if (use_z3 and space == "l0" and ax) else [],
                "x0_prefix": x0_pre, "frontier_case": not expect_p, **lean_meta,
            },
        ))
        if record_pid:
            _add_interesting(
                interesting, seen_pids, pid=pid, space=space, category=cat, title=title, why=why, info=info,
                extra={"axiom": ax, "first_zero": fz.kind, "x0_prefix": x0_pre[:6]},
            )

    featured = {"non_euler_amp2_growth", "sinkless_c3_cycle", "frontier_sinkless_c4_w10", "frontier_non_euler_amp4_l0"}
    for cid, title, degs, adj, init, expect_p, extra_only, why in _L0_DIGRAPHS:
        if extra_only and not cfg["extra_digraphs"]:
            continue
        tree, meta = _build_chipfiring_l0(degs, adj)
        pid, vmap = ba.encode(tree, limits=_L0)
        info, ap = pool.inspect(pid, limits=_L0), pool.analyze(pid, limits=_L0)
        st, sv = _make_state(vmap, meta, init), vmap[meta["fcnt"]]
        py_tr = _sim_digraph_steps(degs, adj, list(init), 10)
        tr_ok = all(tuple(int(ap.apply(st, t)[vmap[i]]) for i in range(len(degs))) == py_tr[t] for t in range(11))
        eval_digraph(
            cid, title, pid, "l0", info, ap, st, sv, 400 if expect_p else int(cfg["frontier_l0_h"]),
            expect_p, tr_ok, [r[0] for r in py_tr[:7]],
            "proven_infinite_avalanche" if expect_p else "digraph_l0_frontier", why, cid in featured,
        )

    mahler_ref = [2]
    for _ in range(10):
        mahler_ref.append((3 * mahler_ref[-1]) // 2)
    hier_specs = (
        ("hier_c2_sinkless_call", (2, 2), (3, 0), 100, True, [3] * 11, "hier_proven_never",
         "Depth-1 Call Sinkless 2-Cycle (Proven)",
         "Bulk-firing sinkless C2 closed by depth-1 hierarchical PeriodicOrbit + zero-axiom Lean 4."),
        ("frontier_hier_mahler32_call", (2, 3), (2, 0), int(cfg["frontier_hier_h"]), False, mahler_ref,
         "digraph_hier_frontier", "Frontier: Depth-1 Call Mahler (3/2)^t Digraph",
         f"Bulk 2-digraph yields exact x_(t+1)=floor(3*x_t/2) ({mahler_ref[:7]}); GeneralHierarchical frontier."),
    )
    for cid, mults, init_c, hor, expect_p, ref_x0, cat, title, why in hier_specs:
        h_tree, h_meta = _build_hier_bulk_2node(mults)
        pid_h, vm_h = ba.encode(h_tree, limits=_CANON)
        inf_h, ap_h = pool.inspect(pid_h, limits=_CANON), pool.analyze(pid_h, limits=_CANON)
        st_h, sv_h = _make_state(vm_h, h_meta, init_c), vm_h[h_meta["fcnt"]]
        got_x0 = [int(ap_h.apply(st_h, t)[vm_h[0]]) for t in range(11)]
        eval_digraph(
            cid, title, pid_h, "canonical", inf_h, ap_h, st_h, sv_h, hor,
            expect_p, got_x0 == ref_x0, got_x0[:9], cat, why, True, require_hier=True,
        )

    return cases, {
        "never_proven": proven_cnt, "lean4_zero_axiom_verified": lean4_cnt,
        "smt2_z3_verified": smt2_cnt, "frontier_cases": frontier_cnt,
    }


# Entry Points


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 8 (`sandpile_chipfiring`) at `smoke`, `quick`, or `full` scale."""
    if mode not in _MODE_CONFIG:
        raise ValueError(f"unknown mode {mode!r}; expected 'smoke', 'quick', or 'full'")

    t0, cfg = time.perf_counter(), _MODE_CONFIG[mode]
    interesting: list[InterestingPid] = []
    seen_pids: set[tuple[int, str]] = set()
    with ba.Pool() as pool:
        cases_1, stats_1 = _run_family_1(pool, cfg, interesting, seen_pids)
        cases_2, stats_2 = _run_family_2(pool, cfg, interesting, seen_pids)
        cases_3, stats_3 = _run_family_3(pool, cfg, use_external, interesting, seen_pids)

    all_cases = cases_1 + cases_2 + cases_3
    opt_targets = [
        {
            "target": "GeneralL0 multi-node Laplacian ker-face caching (P3, P4, S3)",
            "reason": "K3_sink solves 10^12-chip drops in <100us; P3/P4/S3 spend 7-30ms in GradedKerFace.",
        },
        {
            "target": "Width-10+ OctagonInvariant / PeriodicOrbit verification (C4 & 4-node amp digraphs)",
            "reason": "4-node C4 & amp digraphs require width 10 in L0, exceeding current verifier width cap.",
        },
        {
            "target": "GeneralHierarchical inductive lower-bound invariants (Mahler 3/2 bulk digraph)",
            "reason": "Depth-1 Call prove_never closes PeriodicOrbit, not monotone floor growth floor(3*x/2).",
        },
    ]
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode, blind_version=ba.__version__,
        backend=backend_name(), elapsed_s=round(time.perf_counter() - t0, 3),
        summary={
            "total_cases": len(all_cases),
            "verified_cases": sum(1 for c in all_cases if c.verified and c.status == "ok"),
            "max_huge_chip_passes": stats_1["max_huge_steps"],
            "best_measured_speedup_x": stats_1["best_measured_speedup"],
            **stats_2, **stats_3,
        },
        cases=all_cases, interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(CHALLENGE_ID, CHALLENGE_TITLE)
    args = parser.parse_args(argv)
    return finalize_cli(run_challenge(args.mode, use_external=not args.no_external), args)


if __name__ == "__main__":
    raise SystemExit(main())
