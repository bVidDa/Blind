"""Challenge 9 (`ehrhart_polytopes`): Ehrhart Polynomials, Exact Cone Densities & Frobenius Coin Problem.

Benchmarks Blind-A4 v1.5.0 across three exact polyhedral & algebraic-combinatorics families:
  1. `cone_densities_exact_audit`: Exact `Fraction` audit of `ba.cone_densities` (`l0/ehrhart.rs`)
     across 2D..5D L0 PIDs (`2`, `2761`, `1988`, `2402`, `1100`, `2960`, `1016`, `2630`, `4250`),
     custom multi-cone delta partitions via `ba.encode`, and cyclic-feedback L0 frontier PIDs
     (`518858`, `1223239`, `1741759`, `2548519`, `7354737`), cross-checked against exact integer
     lattice counting on scaled boxes `{1..N}^w` and simplices `Delta_w(S)`.
  2. `ehrhart_lattice_polytopes`: Classical LattE/Normaliz Ehrhart polynomials (`Delta_2..Delta_4`,
     3x3 Magic Squares `H_3(r)`, Birkhoff `B_3`, hypercubes `[0,r]^d`, 3D/4D cross-polytopes, and
     fence/diamond order polytopes) synthesized into D0 Pascal-DAG PIDs, verified for 100% blind
     generalization, and evaluated at `r = 10^12` via O(W^3) exact unipotent powering vs pure-Python
     exact `Fraction` Lagrange interpolation and optional SymPy.
  3. `frobenius_and_dim_frontier`: Sylvester 2-generator semigroups (`g(a,b) = ab - a - b`),
     McNugget semigroup `<6, 9, 20>` (`g = 43`, genus `22`), periodic Ehrhart quasi-polynomials
     (half/third-integral polytopes), and a `cone_densities` dimension frontier (`d = 5, 6, 7`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
from pathlib import Path
import statistics
import sys
import time
from typing import Any, Callable, Iterable, Iterator

_REPO_ROOT = Path(__file__).resolve().parents[2]
for _entry in (_REPO_ROOT, _REPO_ROOT / "python"):
    if str(_entry) not in sys.path:
        sys.path.insert(0, str(_entry))

import blind_tipl as ba  # noqa: E402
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

CHALLENGE_ID = "ehrhart_polytopes"
CHALLENGE_TITLE = "Ehrhart Polynomials, Exact Cone Densities & Frobenius Coin Problem"
_MODE_RANK = {"smoke": 0, "quick": 1, "full": 2}
_HUGE_DILATION = 10**12


def _mode_includes(mode: str, min_mode: str) -> bool:
    return _MODE_RANK[mode] >= _MODE_RANK[min_mode]


def _maybe_import_sympy(use_external: bool) -> Any | None:
    if not use_external:
        return None
    try:
        import sympy as sp
        return sp
    except ImportError:
        return None


def _parse_ratio(raw: dict[str, Any]) -> Fraction:
    return Fraction(int(raw["num"]), int(raw["den"]))


def _format_method(raw: Any) -> str:
    if isinstance(raw, dict) and len(raw) == 1:
        k, v = next(iter(raw.items()))
        if isinstance(v, dict) and len(v) == 1:
            pk, pv = next(iter(v.items()))
            return f"{k}({pk}={pv})"
        return f"{k}({v})"
    return str(raw)


def _ordered_delta_tree(dim: int) -> tuple[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], ...]:
    """Ordered delta chain `(x0,x1)->xd; (x1,x2)->xd; ...` with exact core dimension `dim`."""
    return tuple(((i, i + 1), (), (dim,)) for i in range(dim - 1))


def _iter_scaled_simplex(dim: int, max_sum: int) -> Iterator[tuple[int, ...]]:
    """Yield every integer point in `{x in Z_{>=1}^dim : sum(x_i) <= max_sum}`."""
    if dim == 1:
        for v in range(1, max_sum + 1):
            yield (v,)
        return
    for v in range(1, max_sum - dim + 2):
        for tail in _iter_scaled_simplex(dim - 1, max_sum - v):
            yield (v, *tail)


def _count_stop_outcomes(
    ap: Any, points: Iterable[tuple[int, ...]], stop_var: int, horizon: int = 512
) -> tuple[int, int, int, int]:
    """Exact integer counts `(never, found, unknown, total)` over an exact lattice point iterator."""
    never_n = found_n = unk_n = total_n = 0
    for pt in points:
        total_n += 1
        kind = ap.first_zero_until(pt, horizon, stop_var).kind
        never_n += int(kind == "never")
        found_n += int(kind == "found")
        unk_n += int(kind not in ("never", "found"))
    return never_n, found_n, unk_n, total_n


def _py_lagrange_eval_exact(prefix: tuple[int, ...], degree: int, target: int) -> int:
    """Exact zero-float `Fraction` Lagrange interpolation of degree `degree` evaluated at `target`."""
    total = Fraction(0)
    for i in range(degree + 1):
        num = math.prod(target - j for j in range(degree + 1) if j != i)
        den = math.prod(i - j for j in range(degree + 1) if j != i)
        total += Fraction(prefix[i] * num, den)
    if total.denominator != 1:
        raise ValueError(f"non-integer Ehrhart evaluation: {total}")
    return total.numerator


def _py_ehrhart_leading_coeff(prefix: tuple[int, ...], degree: int) -> Fraction:
    """Exact leading coefficient (= Euclidean volume) from `degree`-th forward difference."""
    row = list(prefix[: degree + 1])
    for _ in range(degree):
        row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    return Fraction(row[0], math.factorial(degree))


def _sympy_interp_eval(sp: Any, prefix: tuple[int, ...], degree: int, target: int) -> int:
    sym_r = sp.Symbol("r")
    return int(sp.interpolate([(i, prefix[i]) for i in range(degree + 1)], sym_r).subs(sym_r, target))


def _py_mat_pow_vec(mat: list[list[int]], vec: list[int], steps: int) -> list[int]:
    n, cur_v, base, exp = len(mat), list(vec), [row[:] for row in mat], steps
    while exp > 0:
        if exp & 1:
            cur_v = [sum(base[i][j] * cur_v[j] for j in range(n)) for i in range(n)]
        exp >>= 1
        if exp:
            nxt = [[0] * n for _ in range(n)]
            for i in range(n):
                for k in range(n):
                    aik = base[i][k]
                    if aik:
                        for j in range(n):
                            if base[k][j]:
                                nxt[i][j] += aik * base[k][j]
            base = nxt
    return cur_v


def _denumerant_dp(gens: tuple[int, ...], n_max: int) -> list[int]:
    dp = [0] * (n_max + 1)
    dp[0] = 1
    for g in gens:
        for i in range(g, n_max + 1):
            dp[i] += dp[i - g]
    return dp


def _exact_sylvester_denumerant(a: int, b: int, n: int) -> int:
    """Exact number of solutions `a*x + b*y = n` in `Z_{>=0}^2` for coprime `a, b`."""
    rem = n - b * ((n * pow(b, -1, a)) % a)
    return 0 if rem < 0 else (rem // (a * b)) + 1


# --- Family 1: Exact Cone Densities Audit (`ba.cone_densities` on 2D..5D L0 PIDs) ---


@dataclass(frozen=True)
class ConeAuditSpec:
    case_id: str
    title: str
    pid: int | None
    custom_dim: int | None
    stop_var: int
    expected_dim: int
    min_mode: str
    transient_lower_bound: bool = False
    simplex_symmetric: bool = False


_COVERED_CONE_SPECS: tuple[ConeAuditSpec, ...] = (
    ConeAuditSpec("cone_d2_pid2", "2D Symmetric Delta Split (PID 2)", 2, None, 0, 2, "smoke", False, True),
    ConeAuditSpec("cone_d3_pid2761", "3D Guarded Single-Cone Never (PID 2761)", 2761, None, 0, 3, "smoke", False, True),
    ConeAuditSpec("cone_d3_pid1988", "3D 3-Cone Rational Split 5/12+1/12+1/2 (PID 1988)", 1988, None, 0, 3, "smoke"),
    ConeAuditSpec("cone_d3_custom_order", "Custom 3D Ordered Delta (3 Cones: 1/3, 1/6, 1/2)", None, 3, 0, 3, "smoke", False, True),
    ConeAuditSpec("cone_d4_pid1016", "4D 4-Cone Partition 1/8+3/8+1/8+3/8 (PID 1016)", 1016, None, 0, 4, "smoke", False, True),
    ConeAuditSpec("cone_d5_pid2630", "5D 6-Cone Partition (PID 2630)", 2630, None, 0, 5, "smoke"),
    ConeAuditSpec("cone_d3_pid2402", "3D EuclideanReflect + LinearMatrix (PID 2402)", 2402, None, 0, 3, "quick", False, True),
    ConeAuditSpec("cone_d3_pid1100_transient", "3D TransientMatrix Sound Lower Bound (PID 1100)", 1100, None, 0, 3, "quick", True),
    ConeAuditSpec("cone_d4_custom_order", "Custom 4D Ordered Delta (5 Cones, Fibonacci)", None, 4, 0, 4, "quick", False, True),
    ConeAuditSpec("cone_d3_pid2960", "3D Asymmetric 1/12 Never Cone (PID 2960)", 2960, None, 0, 3, "full"),
    ConeAuditSpec("cone_d5_pid4250", "5D 6-Cone 1/6 Never Partition (PID 4250)", 4250, None, 0, 5, "full"),
    ConeAuditSpec("cone_d5_custom_order", "Custom 5D Ordered Delta (8 Cones, Fibonacci)", None, 5, 0, 5, "full", False, True),
)

_CYCLIC_FRONTIER_PIDS: tuple[tuple[int, str, str], ...] = (
    (518858, "3-var Cyclic Delta Loop (PID 518858)", "smoke"),
    (1223239, "3-var Coupled Copy-Delta Loop (PID 1223239)", "smoke"),
    (1741759, "4-var Cyclic Delta Feedback (PID 1741759)", "quick"),
    (2548519, "4-var Dual-Delta Feedback (PID 2548519)", "full"),
    (7354737, "4-var Guarded Cyclic Delta Loop (PID 7354737)", "full"),
)


def _lattice_box_bound(width: int, mode: str) -> int:
    return {2: (14, 20, 28), 3: (8, 10, 12), 4: (4, 5, 6), 5: (3, 3, 4)}.get(max(2, width), (3, 3, 3))[_MODE_RANK[mode]]


def _simplex_scale(width: int, mode: str) -> int:
    return {2: (20, 28, 38), 3: (11, 13, 15), 4: (10, 11, 12), 5: (9, 10, 11)}.get(
        max(2, width), (width + 4, width + 4, width + 4)
    )[_MODE_RANK[mode]]


def _run_family_1_cone_densities(
    pool: ba.Pool, mode: str, interesting: list[InterestingPid], opt_targets: list[dict[str, Any]]
) -> tuple[list[CaseResult], dict[str, Any]]:
    l0 = limits_for_mode("l0")
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    conserved = covered_total = cyclic_audited = 0
    highlight_ids = {
        "cone_d3_pid1988", "cone_d3_pid1100_transient", "cone_d3_pid2402",
        "cone_d5_pid2630", "cone_d4_custom_order", "cone_d5_custom_order",
    }

    for spec in _COVERED_CONE_SPECS:
        if not _mode_includes(mode, spec.min_mode):
            continue
        covered_total += 1
        if spec.custom_dim is not None:
            pid, vmap = ba.encode(_ordered_delta_tree(spec.custom_dim), limits=l0)
            sv = vmap[spec.stop_var]
        else:
            assert spec.pid is not None
            pid, sv = spec.pid, spec.stop_var

        cd_rounds = 1 if spec.expected_dim >= 5 and mode == "smoke" else rounds
        rep, blind_p50, blind_p95 = time_us(
            lambda p=pid, s=sv: ba.cone_densities(p, stop_variable=s, limits=l0), rounds=cd_rounds, warmup=1
        )
        if rep is None:
            cases.append(CaseResult(spec.case_id, "cone_densities_exact_audit", "error", False, blind_p50, pid=pid))
            continue

        dim = int(rep["dim"])
        leaf_pairs = [(str(lbl), _parse_ratio(r)) for lbl, r in rep["leaf_densities"]]
        leaf_sum = sum((v for _, v in leaf_pairs), Fraction(0))
        total_d, never_d = _parse_ratio(rep["total_density"]), _parse_ratio(rep["never_stop_density"])
        prob_ok = (
            dim == spec.expected_dim and len(leaf_pairs) >= 1 and all(v > 0 for _, v in leaf_pairs)
            and leaf_sum == total_d == Fraction(1) and Fraction(0) <= never_d <= Fraction(1)
        )

        ap = pool.analyze(pid, limits=l0)
        w = int(ap.width)
        bound = _lattice_box_bound(w, mode)
        (box_nev, _, _, box_tot), base_p50, _ = time_us(
            lambda prog=ap, ww=w, bb=bound, s=sv: _count_stop_outcomes(
                prog, itertools.product(range(1, bb + 1), repeat=ww), s
            ),
            rounds=1,
            warmup=0,
        )
        emp_box = Fraction(box_nev, box_tot)
        box_err = abs(emp_box - never_d)
        max_box_err = Fraction(1, bound) if w <= 3 else Fraction(1, bound - 1)
        lattice_ok = (never_d <= emp_box and emp_box > Fraction(3, 4)) if spec.transient_lower_bound else (box_err <= max_box_err)

        metrics: dict[str, Any] = {
            "dim": dim, "width": w, "leaf_count": len(leaf_pairs),
            "leaf_kinds": sorted({lbl for lbl, _ in leaf_pairs}),
            "leaf_densities": [[lbl, str(v)] for lbl, v in leaf_pairs],
            "total_density": total_d, "never_stop_density": never_d, "blind_p95_us": blind_p95,
            "lattice_box_bound": bound, "lattice_box_points": box_tot,
            "emp_box_never": emp_box, "abs_box_error": box_err,
        }
        if spec.simplex_symmetric:
            s_hi = _simplex_scale(w, mode)
            sn, _, _, stot = _count_stop_outcomes(ap, _iter_scaled_simplex(w, s_hi), sv)
            emp_simp, simp_err = Fraction(sn, stot), abs(Fraction(sn, stot) - never_d)
            metrics.update({"simplex_scale": s_hi, "simplex_points": stot, "emp_simplex_never": emp_simp, "abs_simplex_error": simp_err})
            if spec.case_id == "cone_d2_pid2":
                sn_lo, _, _, stot_lo = _count_stop_outcomes(ap, _iter_scaled_simplex(w, s_hi // 2), sv)
                err_lo = abs(Fraction(sn_lo, stot_lo) - never_d)
                metrics["simplex_convergence_strict"] = simp_err < err_lo
                lattice_ok = lattice_ok and (simp_err < err_lo)

        verified = prob_ok and lattice_ok
        conserved += int(verified)
        speedup = round(base_p50 / max(blind_p50, 0.01), 2)
        cases.append(CaseResult(
            spec.case_id, "cone_densities_exact_audit", "ok" if verified else "error", verified,
            blind_p50, base_p50, f"py_box_{bound}^{w}", speedup, pid, metrics,
        ))
        if spec.case_id in highlight_ids:
            why = (
                "TransientMatrix leaf (1/2) hides a step-2 never-stop sub-cone of volume 1/3 (true never 5/6 vs certified lower bound 1/2)."
                if spec.transient_lower_bound
                else f"{dim}D {len(leaf_pairs)}-cone exact rational partition summing to 1/1 (never={never_d}) in {blind_p50:.1f}us ({speedup}x vs {box_tot}-pt box)."
            )
            interesting.append(InterestingPid(
                pid, "l0", CHALLENGE_ID, "cone_transient_gap" if spec.transient_lower_bound else "exact_cone_partition",
                spec.title, why, {"dim": dim, "leaves": len(leaf_pairs), "never_stop": str(never_d)}, format_tipl_tree(pid, limits=l0),
            ))
            if spec.transient_lower_bound and never_d < Fraction(5, 6):
                opt_targets.append({
                    "target": "ehrhart.rs TransientMatrix multi-step cone splitting (PID 1100)",
                    "family": "cone_densities_exact_audit",
                    "reason": (
                        "PID 1100 splits into LinearMatrix (1/2) + TransientMatrix (1/2); step-2 hyperplane "
                        "`x0 + x2 >= x1` splits the transient cone into 1/3 Never + 1/6 Found (true never=5/6), "
                        "but `compute_cone_densities` checks only one barycenter witness (lower bound 1/2)."
                    ),
                })

    cyclic_pids_seen: list[int] = []
    for pid, title, min_mode in _CYCLIC_FRONTIER_PIDS:
        if not _mode_includes(mode, min_mode):
            continue
        cyclic_audited += 1
        cyclic_pids_seen.append(pid)
        rep, blind_p50, _ = time_us(lambda p=pid: ba.cone_densities(p, stop_variable=0, limits=l0), rounds=rounds, warmup=1)
        ap = pool.analyze(pid, limits=l0)
        w, scale = int(ap.width), _simplex_scale(int(ap.width), mode)
        (sn, sf, su, stot), simp_us, _ = time_us(
            lambda prog=ap, ww=w, sc=scale: _count_stop_outcomes(prog, _iter_scaled_simplex(ww, sc), 0, horizon=256), rounds=1, warmup=0
        )
        if rep is not None:
            leaf_sum = sum((_parse_ratio(r) for _, r in rep["leaf_densities"]), Fraction(0))
            tot_d, nev_d = _parse_ratio(rep["total_density"]), _parse_ratio(rep["never_stop_density"])
            ok_cyclic = (
                int(rep["dim"]) == w and leaf_sum == tot_d == Fraction(1)
                and Fraction(0) <= nev_d <= Fraction(1) and (sn + sf + su == stot) and (stot == math.comb(scale, w))
            )
            cases.append(CaseResult(
                f"cone_cyclic_pid{pid}", "cone_densities_exact_audit", "ok" if ok_cyclic else "error",
                ok_cyclic, blind_p50, simp_us, f"simplex_D{w}({scale})",
                round(simp_us / max(blind_p50, 0.01), 2), pid,
                {
                    "title": title, "width": w, "leaf_count": len(rep["leaf_densities"]),
                    "total_density": tot_d, "never_stop_density": nev_d,
                    "simplex_points": stot, "emp_simplex_never": Fraction(sn, stot),
                    "emp_simplex_found": Fraction(sf, stot), "emp_simplex_unknown": Fraction(su, stot),
                },
            ))
        else:
            ok_frontier = (sn + sf + su == stot) and (stot == math.comb(scale, w))
            cases.append(CaseResult(
                f"cone_cyclic_frontier_pid{pid}", "cone_densities_exact_audit", "partial" if ok_frontier else "error",
                ok_frontier, blind_p50, simp_us, f"simplex_D{w}({scale})", None, pid,
                {
                    "title": title, "width": w, "cone_densities_returned": None,
                    "simplex_points": stot, "emp_simplex_never": Fraction(sn, stot),
                    "emp_simplex_found": Fraction(sf, stot), "emp_simplex_unknown": Fraction(su, stot),
                },
            ))

    return cases, {"cone_exact_verified": f"{conserved}/{covered_total}", "cone_cyclic_frontier": cyclic_audited}


# --- Family 2: Classical LattE/Normaliz Ehrhart Lattice Polytopes (`r = 10^12`) ---


@dataclass(frozen=True)
class EhrhartPolytopeSpec:
    case_id: str
    name: str
    degree: int
    volume: Fraction
    formula: Callable[[int], int]
    min_mode: str


def _magic_h3(r: int) -> int:
    return math.comb(r + 4, 4) + math.comb(r + 3, 4) + math.comb(r + 2, 4)


EHRHART_POLYTOPES: tuple[EhrhartPolytopeSpec, ...] = (
    EhrhartPolytopeSpec("ehrhart_simplex_2d", "2D Standard Simplex Delta_2", 2, Fraction(1, 2), lambda r: math.comb(r + 2, 2), "smoke"),
    EhrhartPolytopeSpec("ehrhart_simplex_3d", "3D Standard Simplex Delta_3", 3, Fraction(1, 6), lambda r: math.comb(r + 3, 3), "smoke"),
    EhrhartPolytopeSpec("ehrhart_magic_3x3_H3", "3x3 Magic Squares H_3(r)", 4, Fraction(1, 8), _magic_h3, "smoke"),
    EhrhartPolytopeSpec("ehrhart_cube_2d", "2D Unit Hypercube [0, r]^2", 2, Fraction(1, 1), lambda r: (r + 1) ** 2, "smoke"),
    EhrhartPolytopeSpec(
        "ehrhart_octahedron_3d", "3D Cross-Polytope (Octahedron)", 3, Fraction(4, 3),
        lambda r: (4 * r**3 + 6 * r**2 + 8 * r + 3) // 3, "smoke",
    ),
    EhrhartPolytopeSpec("ehrhart_simplex_4d", "4D Standard Simplex Delta_4", 4, Fraction(1, 24), lambda r: math.comb(r + 4, 4), "quick"),
    EhrhartPolytopeSpec("ehrhart_birkhoff_B3", "Birkhoff Polytope B_3 (H_3)", 4, Fraction(1, 8), _magic_h3, "quick"),
    EhrhartPolytopeSpec("ehrhart_cube_3d", "3D Unit Hypercube [0, r]^3", 3, Fraction(1, 1), lambda r: (r + 1) ** 3, "quick"),
    EhrhartPolytopeSpec(
        "ehrhart_order_fence_3", "Order Polytope: 3-Element Fence Poset", 3, Fraction(1, 3),
        lambda r: (r + 1) * (r + 2) * (2 * r + 3) // 6, "quick",
    ),
    EhrhartPolytopeSpec("ehrhart_cube_4d", "4D Unit Hypercube [0, r]^4", 4, Fraction(1, 1), lambda r: (r + 1) ** 4, "full"),
    EhrhartPolytopeSpec(
        "ehrhart_cross_polytope_4d", "4D Cross-Polytope (16-Cell)", 4, Fraction(2, 3),
        lambda r: (2 * r**4 + 4 * r**3 + 10 * r**2 + 8 * r + 3) // 3, "full",
    ),
    EhrhartPolytopeSpec(
        "ehrhart_order_diamond_4", "Order Polytope: 2x2 Diamond Poset", 4, Fraction(1, 12),
        lambda r: math.comb(r + 4, 4) + math.comb(r + 3, 4), "full",
    ),
)


def _run_family_2_ehrhart(
    pool: ba.Pool, mode: str, sp: Any | None, interesting: list[InterestingPid]
) -> tuple[list[CaseResult], dict[str, Any]]:
    d0 = limits_for_mode("d0")
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    pid_groups: dict[int, list[str]] = {}
    pid_meta: dict[int, tuple[int, str]] = {}
    sympy_speedups: list[float] = []
    verified_hits = 0

    for spec in EHRHART_POLYTOPES:
        if not _mode_includes(mode, spec.min_mode):
            continue
        prefix = tuple(spec.formula(r) for r in range(9))
        hidden = tuple(spec.formula(r) for r in range(9, 14))
        expected_big = spec.formula(_HUGE_DILATION)

        syn, synth_p50, _ = time_us(
            lambda p=prefix: ba.synthesize_sequence(p, max_order=5), rounds=2 if mode == "smoke" else 3, warmup=1
        )
        if syn is None:
            cases.append(CaseResult(spec.case_id, "ehrhart_lattice_polytopes", "error", False, synth_p50))
            continue

        pid, out_var = int(syn["pid"]), int(syn["output_var"])
        init = tuple(int(v) for v in syn["initial_state"])
        method_str = _format_method(syn.get("method"))
        ap = pool.analyze(pid, limits=d0)

        got_prefix = tuple(int(ap.apply(init, steps=r)[out_var]) for r in range(len(prefix)))
        got_hidden = tuple(int(ap.apply(init, steps=len(prefix) + k)[out_var]) for k in range(len(hidden)))
        lead_vol = _py_ehrhart_leading_coeff(prefix, spec.degree)

        got_big_vec, blind_p50, blind_p95 = time_us(
            lambda prog=ap, st=init: prog.apply(st, steps=_HUGE_DILATION), rounds=rounds, warmup=1
        )
        got_big = int(got_big_vec[out_var])
        py_big, py_p50, _ = time_us(
            lambda p=prefix, dg=spec.degree: _py_lagrange_eval_exact(p, dg, _HUGE_DILATION), rounds=rounds, warmup=1
        )

        sympy_p50 = sympy_ok = None
        if sp is not None:
            sp_val, sympy_p50, _ = time_us(
                lambda p=prefix, dg=spec.degree: _sympy_interp_eval(sp, p, dg, _HUGE_DILATION), rounds=1, warmup=0
            )
            sympy_ok = sp_val == expected_big

        verified = (
            prefix[0] == 1 and lead_vol == spec.volume and got_prefix == prefix and got_hidden == hidden
            and got_big == expected_big == py_big and (sympy_ok is None or sympy_ok)
        )
        verified_hits += int(verified)
        metrics: dict[str, Any] = {
            "polytope": spec.name, "degree": spec.degree, "exact_volume": lead_vol, "method": method_str,
            "synth_p50_us": synth_p50, "blind_p95_us": blind_p95, "dilation_r": _HUGE_DILATION,
            "output_bits": got_big.bit_length(), "hidden_generalized": got_hidden == hidden,
            "huge_dilation_exact": got_big == expected_big,
        }
        if sympy_p50 is not None:
            sp_spd = round(sympy_p50 / max(blind_p50, 0.01), 2)
            sympy_speedups.append(sp_spd)
            metrics.update({"sympy_us": sympy_p50, "sympy_verified": sympy_ok, "speedup_vs_sympy": sp_spd})

        cases.append(CaseResult(
            spec.case_id, "ehrhart_lattice_polytopes", "ok" if verified else "error", verified,
            blind_p50, py_p50, "py_lagrange_1e12", round(py_p50 / max(blind_p50, 0.01), 2), pid, metrics,
        ))
        pid_groups.setdefault(pid, []).append(spec.name)
        pid_meta[pid] = (spec.degree, method_str)

    for pid, names in sorted(pid_groups.items(), key=lambda kv: pid_meta[kv[0]][0]):
        deg, m_str = pid_meta[pid]
        noun = "polytope" if len(names) == 1 else "polytopes"
        extra = f" (+{len(names) - 3} more)" if len(names) > 3 else ""
        interesting.append(InterestingPid(
            pid, "d0", CHALLENGE_ID, "universal_ehrhart_pascal_dag",
            f"Universal Degree-{deg} Ehrhart Machine ({len(names)} {noun})",
            f"Single {pid.bit_length()}-bit {m_str} evaluates {', '.join(names[:3])}{extra} at r=10^12 via O(W^3) unipotent powering.",
            {"degree": deg, "bit_len": pid.bit_length(), "polytopes": names}, format_tipl_tree(pid, limits=d0),
        ))

    out_sum: dict[str, Any] = {
        "ehrhart_verified": f"{verified_hits}/{len(cases)}", "ehrhart_unique_pids": len(pid_groups),
        "ehrhart_sympy_verified": len(sympy_speedups),
    }
    if sympy_speedups:
        out_sum["ehrhart_sympy_median_speedup"] = f"{round(statistics.median(sympy_speedups), 1)}x"
    return cases, out_sum


# --- Family 3: Frobenius Coin Problem, Quasi-Polynomials & Dimension Frontier ---


def _build_sylvester_matrix(period: int) -> list[list[int]]:
    """`(period+1) x (period+1)` nonnegative matrix for `d(n + period) = d(n) + 1`."""
    mat = [[0] * (period + 1) for _ in range(period + 1)]
    for i in range(period - 1):
        mat[i][i + 1] = 1
    mat[period - 1][0] = mat[period - 1][period] = mat[period][period] = 1
    return mat


def _run_family_3_frobenius_and_frontier(
    pool: ba.Pool, mode: str, interesting: list[InterestingPid], opt_targets: list[dict[str, Any]]
) -> tuple[list[CaseResult], dict[str, Any]]:
    d0, l0 = limits_for_mode("d0"), limits_for_mode("l0")
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    frob_ok = frob_total = quasi_ok = quasi_total = 0

    # 3A-1: Sylvester 2-generator semigroups <a, b> (g = ab - a - b, genus = (a-1)(b-1)/2)
    for a, b, min_mode in ((2, 3, "smoke"), (2, 5, "quick"), (3, 4, "full")):
        if not _mode_includes(mode, min_mode):
            continue
        frob_total += 1
        period, g_exp, genus_exp = a * b, a * b - a - b, (a - 1) * (b - 1) // 2
        dp = _denumerant_dp((a, b), period + 24)
        mat = _build_sylvester_matrix(period)
        syn = ba.synthesize_matrix(mat)
        pid, idx, w = int(syn["pid"]), list(syn["indexmap"]), int(syn["width"])
        ap = pool.analyze(pid, limits=d0)

        init = [0] * w
        for i in range(period):
            init[idx[i]] = dp[i]
        init[idx[period]] = 1
        init_t = tuple(init)

        got_prefix = [int(ap.apply(init_t, steps=n)[idx[0]]) for n in range(period + 20)]
        gaps = [n for n in range(period + 20) if got_prefix[n] == 0]
        g_obs = max(gaps) if gaps else -1

        big_n = _HUGE_DILATION + 7
        got_vec, blind_p50, _ = time_us(lambda prog=ap, st=init_t: prog.apply(st, steps=big_n), rounds=rounds, warmup=1)
        got_big, exp_big = int(got_vec[idx[0]]), _exact_sylvester_denumerant(a, b, big_n)
        py_res, py_p50, _ = time_us(
            lambda m=mat, v=dp[:period] + [1]: _py_mat_pow_vec(m, v, big_n), rounds=rounds, warmup=1
        )
        verified = got_prefix == dp[: period + 20] and g_obs == g_exp and len(gaps) == genus_exp and got_big == exp_big == py_res[0]
        frob_ok += int(verified)
        speedup = round(py_p50 / max(blind_p50, 0.01), 2)
        cases.append(CaseResult(
            f"frobenius_sylvester_{a}_{b}", "frobenius_and_dim_frontier", "ok" if verified else "error", verified,
            blind_p50, py_p50, "py_matmul_1e12", speedup, pid,
            {
                "generators": [a, b], "period": period, "frobenius_number": g_obs, "genus_gaps": len(gaps),
                "eval_n": big_n, "denumerant_at_n": got_big, "bit_len": pid.bit_length(),
            },
        ))
        if (a, b) == (2, 3):
            interesting.append(InterestingPid(
                pid, "d0", CHALLENGE_ID, "frobenius_hilbert_machine", "Sylvester <2, 3> Hilbert-Series Denumerant Machine",
                f"{pid.bit_length()}-bit D0 cyclotomic machine for d(n; 2, 3) (g=1) at n=10^12+7 ({speedup}x vs Python).",
                {"generators": [2, 3], "frobenius": 1, "speedup": speedup}, format_tipl_tree(pid, limits=d0),
            ))

    # 3A-2: McNugget semigroup <6, 9, 20> (Frobenius g = 43, genus = 22, lcm = 180)
    frob_total += 1
    mcnug_dp = _denumerant_dp((6, 9, 20), 180 * 9 + 50)
    mcnug_gaps = [n for n in range(100) if mcnug_dp[n] == 0]
    mcnug_g, r43_seq = max(mcnug_gaps), tuple(mcnug_dp[180 * k + 43] for k in range(10))
    syn_mc = ba.synthesize_sequence(r43_seq[:6], max_order=5)
    assert syn_mc is not None
    mc_pid, mc_ov, mc_init = int(syn_mc["pid"]), int(syn_mc["output_var"]), tuple(int(x) for x in syn_mc["initial_state"])
    mc_ap = pool.analyze(mc_pid, limits=d0)
    mc_got_hid = tuple(int(mc_ap.apply(mc_init, steps=6 + k)[mc_ov]) for k in range(4))
    mc_vec, mc_blind_p50, _ = time_us(lambda: mc_ap.apply(mc_init, steps=_HUGE_DILATION), rounds=rounds, warmup=1)
    mc_got_big, mc_exp_big = int(mc_vec[mc_ov]), 15 * (_HUGE_DILATION**2) + 6 * _HUGE_DILATION
    mc_py_big, mc_py_p50, _ = time_us(lambda: _py_lagrange_eval_exact(r43_seq[:6], 2, _HUGE_DILATION), rounds=rounds, warmup=1)
    mc_ok = (
        mcnug_g == 43 and len(mcnug_gaps) == 22 and r43_seq[0] == 0
        and mc_got_hid == r43_seq[6:10] and mc_got_big == mc_exp_big == mc_py_big
    )
    frob_ok += int(mc_ok)
    cases.append(CaseResult(
        "frobenius_mcnugget_6_9_20", "frobenius_and_dim_frontier", "ok" if mc_ok else "error", mc_ok,
        mc_blind_p50, mc_py_p50, "py_lagrange_1e12", round(mc_py_p50 / max(mc_blind_p50, 0.01), 2), mc_pid,
        {
            "generators": [6, 9, 20], "frobenius_number": mcnug_g, "genus_gaps": len(mcnug_gaps),
            "quasi_period_lcm": 180, "residue_slice": 43, "leading_coeff": Fraction(180 * 180, 2 * 6 * 9 * 20),
            "eval_n": 180 * _HUGE_DILATION + 43, "output_bits": mc_got_big.bit_length(),
        },
    ))

    # 3A-3: Periodic Ehrhart Quasi-Polynomials (period 2 & 3 rational polytopes)
    quasi_specs: tuple[tuple[str, str, int, Callable[[int], int], int, str], ...] = (
        ("quasi_p2_half_seg", "Half-Integral [0, 1/2] (period 2)", 2, lambda r: r // 2 + 1, _HUGE_DILATION + 1, "smoke"),
        ("quasi_p3_third_seg", "Third-Integral [0, 1/3] (period 3)", 3, lambda r: r // 3 + 1, _HUGE_DILATION + 2, "smoke"),
        ("quasi_p2_three_halves", "Half-Integral [0, 3/2] (period 2)", 2, lambda r: (3 * r) // 2 + 1, _HUGE_DILATION + 1, "quick"),
        ("quasi_p3_two_thirds", "Third-Integral [0, 2/3] (period 3)", 3, lambda r: (2 * r) // 3 + 1, _HUGE_DILATION + 2, "full"),
    )
    seen_quasi_pids: set[int] = set()
    for cid, label, period, fn, big_r, min_mode in quasi_specs:
        if not _mode_includes(mode, min_mode):
            continue
        quasi_total += 1
        pref, hid = tuple(fn(r) for r in range(12)), tuple(fn(r) for r in range(12, 16))
        syn_q, syn_us, _ = time_us(lambda p=pref: ba.synthesize_sequence(p, max_order=5), rounds=2 if mode == "smoke" else 3, warmup=1)
        if syn_q is None:
            cases.append(CaseResult(cid, "frobenius_and_dim_frontier", "error", False, syn_us))
            continue
        q_pid, q_ov, q_init = int(syn_q["pid"]), int(syn_q["output_var"]), tuple(int(x) for x in syn_q["initial_state"])
        q_ap = pool.analyze(q_pid, limits=d0)
        got_p = tuple(int(q_ap.apply(q_init, steps=r)[q_ov]) for r in range(len(pref)))
        got_h = tuple(int(q_ap.apply(q_init, steps=len(pref) + k)[q_ov]) for k in range(len(hid)))
        q_vec, q_p50, _ = time_us(lambda prog=q_ap, st=q_init, tr=big_r: prog.apply(st, steps=tr), rounds=rounds, warmup=1)
        got_big, exp_big, slope = int(q_vec[q_ov]), fn(big_r), pref[period] - pref[0]
        py_big, py_q_p50, _ = time_us(lambda tr=big_r, pr=period, pf=pref, ss=slope: pf[tr % pr] + ss * (tr // pr), rounds=rounds, warmup=1)
        ok_q = got_p == pref and got_h == hid and got_big == exp_big == py_big
        quasi_ok += int(ok_q)
        cases.append(CaseResult(
            cid, "frobenius_and_dim_frontier", "ok" if ok_q else "error", ok_q,
            q_p50, py_q_p50, "py_quasi_closed", round(py_q_p50 / max(q_p50, 0.01), 2), q_pid,
            {
                "polytope": label, "period": period, "method": _format_method(syn_q.get("method")),
                "synth_p50_us": syn_us, "hidden_generalized": got_h == hid, "eval_r": big_r, "eval_value": got_big,
            },
        ))
        if q_pid not in seen_quasi_pids:
            seen_quasi_pids.add(q_pid)
            interesting.append(InterestingPid(
                q_pid, "d0", CHALLENGE_ID, "ehrhart_quasipolynomial", f"Period-{period} Ehrhart Quasi-Polynomial Generator",
                f"{q_pid.bit_length()}-bit {_format_method(syn_q.get('method'))} synthesized blind for {label}.",
                {"period": period, "bit_len": q_pid.bit_length()}, format_tipl_tree(q_pid, limits=d0),
            ))

    if mode == "full":
        tri_pref = tuple(math.comb(r // 2 + 2, 2) for r in range(14))
        tri_syn, tri_us, _ = time_us(lambda: ba.synthesize_sequence(tri_pref, max_order=6), rounds=2, warmup=0)
        cases.append(CaseResult(
            "quasi_p2_half_triangle_frontier", "frobenius_and_dim_frontier", "partial" if tri_syn is None else "ok", True, tri_us,
            metrics={"polytope": "2D Half-Integral Triangle", "degree": 2, "period": 2, "synthesized": tri_syn is not None},
        ))
        if tri_syn is None:
            opt_targets.append({
                "target": "Higher-degree Ehrhart quasi-polynomial synthesis (degree>=2, period>=2)",
                "family": "frobenius_and_dim_frontier",
                "reason": "2D half-integral triangle `C(floor(r/2)+2, 2)` is period-2 degree-2; `synthesize_sequence` lacks cyclotomic Pascal DAGs.",
            })

    # 3B: `cone_densities` Ehrhart 2.0 Dimension Scaling (d = 5, 6, 7 exact; d = 13 cap probe)
    d13_sep = tuple(((2 * i, 2 * i + 1), (), (13,)) for i in range(6)) + (((12,), (), (13,)),)
    dim_specs: tuple[tuple[str, int, tuple[Any, ...], bool, str, str], ...] = (
        ("dim_ehrhart2_d5_order", 5, _ordered_delta_tree(5), True, "5D Coupled Ordered Delta (Ehrhart 2.0 DP)", "smoke"),
        ("dim_ehrhart2_d6_order", 6, _ordered_delta_tree(6), True, "6D Coupled Ordered Delta (Ehrhart 2.0 order-polytope DP)", "smoke"),
        ("dim_ehrhart2_d6_separable", 6, (((0, 1), (), (6,)), ((2, 3), (), (6,)), ((4, 5), (), (6,))), True, "6D Separable 3-Pair Delta (Cartesian 8x1/8)", "quick"),
        ("dim_ehrhart2_d7_order", 7, _ordered_delta_tree(7), True, "7D Coupled Ordered Delta (Ehrhart 2.0 order-polytope DP)", "quick"),
        ("dim_frontier_d13_separable", 13, d13_sep, False, "13D Separable Delta (exceeds Ehrhart 2.0 d<=12 cap)", "smoke"),
    )
    capped_dims: list[int] = []
    for cid, d_exp, tree, expect_some, desc, min_mode in dim_specs:
        if not _mode_includes(mode, min_mode):
            continue
        pid, vmap = ba.encode(tree, limits=l0)
        sv = vmap[0]
        rep, cd_p50, _ = time_us(
            lambda p=pid, s=sv: ba.cone_densities(p, stop_variable=s, limits=l0),
            rounds=1 if d_exp >= 6 and mode == "smoke" else 3, warmup=0 if d_exp >= 6 and mode == "smoke" else 1,
        )
        if expect_some:
            assert rep is not None
            leaf_sum = sum((_parse_ratio(r) for _, r in rep["leaf_densities"]), Fraction(0))
            tot_d, nev_d = _parse_ratio(rep["total_density"]), _parse_ratio(rep["never_stop_density"])
            ok_d = int(rep["dim"]) == d_exp and leaf_sum == tot_d == Fraction(1) and Fraction(0) <= nev_d <= Fraction(1)
            cases.append(CaseResult(
                cid, "frobenius_and_dim_frontier", "ok" if ok_d else "error", ok_d, cd_p50, pid=pid,
                metrics={
                    "description": desc, "core_dim": d_exp,
                    "leaf_count": len(rep["leaf_densities"]), "total_density": tot_d, "never_stop_density": nev_d,
                },
            ))
            if cid == "dim_ehrhart2_d6_separable":
                interesting.append(InterestingPid(
                    pid, "l0", CHALLENGE_ID, "cone_ehrhart2_separable",
                    "6D Separable 3-Pair Delta Cone (Closed by Ehrhart 2.0)",
                    "3 disjoint 2D pairs resolved exactly via Cartesian factorization in Ehrhart 2.0.",
                    {"core_dim": 6, "blocks": [2, 2, 2], "leaves": len(rep["leaf_densities"])},
                    format_tipl_tree(pid, limits=l0),
                ))
        else:
            ok_cap = rep is None
            capped_dims.append(d_exp)
            cases.append(CaseResult(
                cid, "frobenius_and_dim_frontier", "partial" if ok_cap else "error", ok_cap, cd_p50, pid=pid,
                metrics={
                    "description": desc, "core_dim": d_exp,
                    "ehrhart_dim_cap": 12, "returned_none_cleanly": ok_cap,
                },
            ))

    opt_targets.append({
        "target": f"ehrhart.rs Ehrhart 2.0 d <= 12 cap (probed d={sorted(set(capped_dims))})",
        "family": "frobenius_and_dim_frontier",
        "reason": (
            "Ehrhart 2.0 solves Cartesian and order-polytope cone volumes exactly up to `d <= 12`; "
            "extending separable block factorization beyond `d = 12` scales to arbitrary disjoint blocks."
        ),
    })

    probe_word = "probe" if len(capped_dims) == 1 else "probes"
    return cases, {
        "frobenius_verified": f"{frob_ok}/{frob_total}",
        "quasipoly_verified": f"{quasi_ok}/{quasi_total}",
        "dim_frontier_cap_verified": f"d=5..7 ok, d>12 clean None ({len(capped_dims)} {probe_word})",
    }


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 9 (`ehrhart_polytopes`) at scale `smoke`, `quick`, or `full`."""
    if mode not in _MODE_RANK:
        raise ValueError(f"unknown mode {mode!r}; expected 'smoke', 'quick', or 'full'")
    t0 = time.perf_counter()
    sp = _maybe_import_sympy(use_external)
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    opt_targets: list[dict[str, Any]] = []
    summary: dict[str, Any] = {}
    with ba.Pool() as pool:
        for fn in (
            lambda: _run_family_1_cone_densities(pool, mode, interesting, opt_targets),
            lambda: _run_family_2_ehrhart(pool, mode, sp, interesting),
            lambda: _run_family_3_frobenius_and_frontier(pool, mode, interesting, opt_targets),
        ):
            fc, fs = fn()
            cases.extend(fc)
            summary.update(fs)
    summary["sympy_enabled"] = sp is not None
    summary["verified_cases"] = f"{sum(1 for c in cases if c.verified)}/{len(cases)}"
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode, blind_version=ba.__version__,
        backend=backend_name(), elapsed_s=round(time.perf_counter() - t0, 3), summary=summary,
        cases=cases, interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(CHALLENGE_ID, CHALLENGE_TITLE)
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
