"""Challenge 3 (`skolem_lrs`): Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering.

Benchmarks Blind-A4 across three exact linear-recurrence & stopping-problem families:
  A. `cfinite_order2_to_5`: Classical order 2..5 C-finite recurrences synthesized via
     `synthesize_sequence`, evaluated at large horizons with exact BigInt verification
     against pure-Python matrix binary exponentiation and optional SymPy `Matrix ** T`.
  B. `jordan_and_cyclotomic`: Sparse unipotent/scaled Jordan chains `(rI + N)^T` and
     Wave-27 cyclotomic permutation+unipotent lifts (`M^p` unipotent) at `T = 2^96 + 19`
     and `T = 2^512 + 7`.
  C. `skolem_positivity_stop`: Strictly positive `first_zero_until` + `prove_never` at
     `T = 2^96`, late-stopping reservoir / `PositiveFirClock` / algebraic-ring crossings,
     tri-spectral ungraded frontier audits (`3342217`, `3343513`, `6686005`), and honest
     synthesis / `BitBudget` frontier probes.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from pathlib import Path
import statistics
import sys
import time
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[2]
for _entry in (REPO_ROOT, REPO_ROOT / "python"):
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

CHALLENGE_ID = "skolem_lrs"
CHALLENGE_TITLE = "Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering"
_MODE_RANK = {"smoke": 0, "quick": 1, "full": 2}


@dataclass(frozen=True)
class CFiniteSpec:
    name: str
    order: int
    prefix: tuple[int, ...]
    coeffs: tuple[int, ...]
    min_mode: str = "smoke"


CFINITE_SPECS: tuple[CFiniteSpec, ...] = (
    CFiniteSpec("fibonacci", 2, (1, 1, 2, 3, 5, 8, 13, 21), (1, 1)),
    CFiniteSpec("lucas", 2, (2, 1, 3, 4, 7, 11, 18, 29), (1, 1)),
    CFiniteSpec("pell", 2, (1, 2, 5, 12, 29, 70, 169), (2, 1)),
    CFiniteSpec("jacobsthal", 2, (1, 1, 3, 5, 11, 21, 43, 85), (1, 2)),
    CFiniteSpec("tribonacci", 3, (1, 1, 2, 4, 7, 13, 24, 44), (1, 1, 1)),
    CFiniteSpec("padovan", 3, (1, 1, 1, 2, 2, 3, 4, 5, 7, 9), (0, 1, 1)),
    CFiniteSpec("narayana", 3, (1, 1, 1, 2, 3, 4, 6, 9, 13, 19), (1, 0, 1)),
    CFiniteSpec("tetranacci", 4, (1, 1, 2, 4, 8, 15, 29, 56, 108, 208), (1, 1, 1, 1), "quick"),
    CFiniteSpec("pentanacci", 5, (1, 1, 2, 4, 8, 16, 31, 61, 120, 236, 464), (1, 1, 1, 1, 1), "quick"),
)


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


def _companion_matrix(coeffs: tuple[int, ...]) -> list[list[int]]:
    d = len(coeffs)
    mat = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        mat[i][i + 1] = 1
    for j in range(d):
        mat[d - 1][j] = coeffs[d - 1 - j]
    return mat


def _jordan_matrix(width: int, scalar: int = 1) -> list[list[int]]:
    return [[scalar if r == c else int(c == r + 1) for c in range(width)] for r in range(width)]


def _cyclotomic_jordan_matrix(period: int, depth: int = 2) -> list[list[int]]:
    """Block matrix with `depth` coupled `period`-cycles so `M^period` is unipotent."""
    n = period * depth
    mat = [[0] * n for _ in range(n)]
    for blk in range(depth):
        off = blk * period
        for i in range(period):
            mat[off + i][off + (i + 1) % period] = 1
            if blk + 1 < depth:
                mat[off + i][off + period + i] = 1
    return mat


def _py_mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        ra, ro = a[i], out[i]
        for k in range(n):
            aik = ra[k]
            if aik:
                rb = b[k]
                for j in range(n):
                    if rb[j]:
                        ro[j] += aik * rb[j]
    return out


def _py_mat_pow_vec(mat: list[list[int]], vec: list[int], exp: int) -> list[int]:
    """Exact arbitrary-precision integer matrix binary exponentiation `M^exp * v`."""
    n = len(mat)
    base, res, e = [row[:] for row in mat], list(vec), exp
    while e > 0:
        if e & 1:
            res = [sum(base[i][j] * res[j] for j in range(n)) for i in range(n)]
        e >>= 1
        if e > 0:
            base = _py_mat_mul(base, base)
    return res


def _py_jordan_binomial_vec(width: int, scalar: int, exp: int) -> list[int]:
    """Independent exact binomial closed form for `(rI + N)^exp * e_{width-1}`."""
    return [
        math.comb(exp, k) * (1 if scalar == 1 else pow(scalar, exp - k)) if k <= exp else 0
        for r in range(width)
        for k in ((width - 1) - r,)
    ]


def _sympy_mat_pow_vec(sp: Any, mat: list[list[int]], vec: list[int], exp: int) -> list[int]:
    res = (sp.Matrix(mat) ** exp) * sp.Matrix(vec)
    return [int(res[i]) for i in range(len(vec))]


def _eval_uncached_p50(ap: Any, init: list[int], horizon: int, *, rounds: int) -> tuple[ba.EvalResult, float, float]:
    """Time `ap.evaluate` across distinct horizons ending on `horizon` (defeats `(pid, T)` cache)."""
    ap.evaluate(init, steps=max(1, horizon - rounds - 1))
    offsets, idx = list(range(rounds - 1, -1, -1)), 0

    def _step() -> ba.EvalResult:
        nonlocal idx
        step_t = max(1, horizon - offsets[idx])
        idx += 1
        return ap.evaluate(init, steps=step_t)

    return time_us(_step, rounds=rounds, warmup=0)


def _axiom_name(cert_res: dict[str, Any] | None) -> str | None:
    if cert_res is None:
        return None
    axiom = cert_res.get("certificate", {}).get("axiom")
    if isinstance(axiom, dict) and axiom:
        return next(iter(axiom.keys()))
    return str(axiom) if axiom is not None else None


def _add_interesting(
    out: list[InterestingPid], pid: int, mode_name: str, category: str, title: str,
    why: str, metrics: dict[str, Any], *, max_ops: int = 12,
) -> None:
    out.append(InterestingPid(
        pid=pid, mode=mode_name, challenge=CHALLENGE_ID, category=category, title=title,
        why_interesting=why, metrics=metrics,
        decoded_tree=format_tipl_tree(pid, limits_for_mode(mode_name), max_ops=max_ops),
    ))


def _run_family_a(
    pool: ba.Pool, mode: str, sp: Any | None, cases: list[CaseResult], interesting: list[InterestingPid],
) -> None:
    """Family A: Classical order 2..5 C-finite recurrences at large horizons."""
    d0 = limits_for_mode("d0")
    horizon = {"smoke": 200, "quick": 2_000, "full": 20_000}[mode]
    rounds = {"smoke": 5, "quick": 5, "full": 3}[mode]
    seen_pids: set[int] = set()

    for spec in CFINITE_SPECS:
        if not _mode_includes(mode, spec.min_mode):
            continue
        syn = ba.synthesize_sequence(spec.prefix, max_order=5)
        if syn is None:
            cases.append(CaseResult(
                f"cfinite_{spec.name}_T{horizon}", "cfinite_order2_to_5", "unsolved", True, 0.0,
                metrics={"order": spec.order, "horizon": horizon},
            ))
            continue

        pid, out_var = int(syn["pid"]), int(syn["output_var"])
        init = [int(x) for x in syn["initial_state"]]
        ap, ins = pool.analyze(pid, limits=d0), pool.inspect(pid, limits=d0)

        eval_res, blind_p50, blind_p95 = _eval_uncached_p50(ap, init, horizon, rounds=rounds)
        got_val = eval_res.values[out_var]
        comp_mat, v0 = _companion_matrix(spec.coeffs), list(spec.prefix[: spec.order])
        py_vec, py_p50, _ = time_us(
            lambda m=comp_mat, v=v0, t=horizon: _py_mat_pow_vec(m, v, t), rounds=rounds, warmup=1
        )
        verified = got_val == py_vec[0]

        sympy_p50: float | None = None
        sympy_ok: bool | None = None
        if sp is not None and (mode != "full" or spec.order <= 3):
            sp_rounds = 1 if (mode == "full" or spec.order >= 4) else 2
            sp_vec, sympy_p50, _ = time_us(
                lambda m=comp_mat, v=v0, t=horizon: _sympy_mat_pow_vec(sp, m, v, t),
                rounds=sp_rounds, warmup=0,
            )
            sympy_ok = sp_vec[0] == got_val
            verified = verified and sympy_ok

        fz_2p96 = ap.first_zero_until(init, steps=1 << 96, stop_variable=out_var)
        verified = verified and fz_2p96.kind == "never"
        speedup = round(py_p50 / max(blind_p50, 0.01), 2)
        metrics: dict[str, Any] = {
            "order": spec.order, "horizon": horizon, "width": ap.width, "ops_count": syn["ops_count"],
            "output_bits": got_val.bit_length(), "blind_p95_us": blind_p95, "first_zero_2p96": fz_2p96.kind,
            "growth_laws": [c.get("growth_law") for c in ins.get("components", [])],
            "solver_recipe": ins.get("solver_recipe", []),
        }
        if sympy_p50 is not None:
            metrics.update({
                "sympy_us": sympy_p50, "sympy_verified": sympy_ok,
                "speedup_vs_sympy": round(sympy_p50 / max(blind_p50, 0.01), 2),
            })

        cases.append(CaseResult(
            f"cfinite_{spec.name}_T{horizon}", "cfinite_order2_to_5", "ok" if verified else "error",
            verified, blind_p50, py_p50, "py_matmul", speedup, pid, metrics,
        ))
        if pid not in seen_pids:
            seen_pids.add(pid)
            shared = " (also generates Lucas from [1, 2, 0])" if spec.name == "fibonacci" else ""
            _add_interesting(
                interesting, pid, "d0", "cfinite_minimal_pid",
                f"Minimal order-{spec.order} {spec.name.title()} C-finite PID",
                (
                    f"Synthesized from {len(spec.prefix)} terms into {syn['ops_count']}-op "
                    f"width-{ap.width} D0 companion DAG{shared}; {got_val.bit_length()}-bit "
                    f"exact output at T={horizon} and proven Never at T=2^96."
                ),
                {"order": spec.order, "width": ap.width, "output_bits": got_val.bit_length(), "speedup_vs_py": speedup},
            )


def _bench_matrix_case(
    pool: ba.Pool, *, case_id: str, mat: list[list[int]], seed_idx: int, horizon: int,
    rounds: int, py_rounds: int, sp: Any | None, run_sympy: bool,
    extra_expected: list[int] | None = None, extra_metrics: dict[str, Any] | None = None,
) -> tuple[CaseResult, int, int, float]:
    """Synthesize `mat`, evaluate at `horizon`, verify vs Python/SymPy."""
    d0 = limits_for_mode("d0")
    dim = len(mat)
    syn = ba.synthesize_matrix(mat)
    pid, sw, imap = int(syn["pid"]), int(syn["width"]), list(syn["indexmap"])
    ap = pool.analyze(pid, limits=d0)
    init, vec = [0] * sw, [0] * dim
    init[imap[seed_idx]] = vec[seed_idx] = 1

    eval_res, blind_p50, blind_p95 = _eval_uncached_p50(ap, init, horizon, rounds=rounds)
    got = [eval_res.values[imap[i]] for i in range(dim)]
    py_res, py_p50, _ = time_us(
        lambda: _py_mat_pow_vec(mat, vec, horizon), rounds=py_rounds, warmup=int(py_rounds > 1)
    )
    verified = got == py_res and (extra_expected is None or got == extra_expected)

    sympy_p50: float | None = None
    sympy_ok: bool | None = None
    if sp is not None and run_sympy:
        sp_res, sympy_p50, _ = time_us(
            lambda: _sympy_mat_pow_vec(sp, mat, vec, horizon), rounds=1, warmup=0
        )
        sympy_ok = sp_res == got
        verified = verified and sympy_ok

    max_bits = max(v.bit_length() for v in got)
    speedup = round(py_p50 / max(blind_p50, 0.01), 2)
    metrics: dict[str, Any] = {
        "matrix_dim": dim, "synthesized_width": sw, "horizon_bits": horizon.bit_length(),
        "output_max_bits": max_bits, "blind_p95_us": blind_p95, **(extra_metrics or {}),
    }
    if sympy_p50 is not None:
        metrics.update({
            "sympy_us": sympy_p50, "sympy_verified": sympy_ok,
            "speedup_vs_sympy": round(sympy_p50 / max(blind_p50, 0.01), 2),
        })
    case = CaseResult(
        case_id, "jordan_and_cyclotomic", "ok" if verified else "error",
        verified, blind_p50, py_p50, "py_matmul", speedup, pid, metrics,
    )
    return case, pid, max_bits, speedup


def _run_family_b(
    pool: ba.Pool, mode: str, sp: Any | None,
    cases: list[CaseResult], interesting: list[InterestingPid], opt_targets: list[dict[str, Any]],
) -> None:
    """Family B: Unipotent/scaled Jordan `(rI + N)^T` & Wave-27 cyclotomic lifts."""
    t_huge = (1 << 512) + 7 if mode == "full" else (1 << 96) + 19
    t_tag = "2p512" if mode == "full" else "2p96"
    t_scaled = {"smoke": 200, "quick": 2_000, "full": 8_000}[mode]
    rounds = {"smoke": 5, "quick": 5, "full": 3}[mode]

    for width in (4, 8, 12):
        case, pid, max_bits, speedup = _bench_matrix_case(
            pool, case_id=f"jordan_unipotent_w{width}_T{t_tag}", mat=_jordan_matrix(width, 1),
            seed_idx=width - 1, horizon=t_huge, rounds=rounds,
            py_rounds=1 if (mode == "full" or width >= 8) else 3, sp=sp,
            run_sympy=(mode != "full" or width == 4),
            extra_expected=_py_jordan_binomial_vec(width, 1, t_huge),
        )
        cases.append(case)
        if width in (4, 12):
            _add_interesting(
                interesting, pid, "d0", "unipotent_jordan",
                f"Width-{width} Unipotent Jordan `(I+N)^T` at T={t_tag}",
                f"Exact {max_bits}-bit binomial evaluation in {case.blind_us:.1f}us ({speedup:.1f}x vs Python).",
                {"matrix_dim": width, "output_max_bits": max_bits, "speedup_vs_py": speedup, "speedup_vs_sympy": case.metrics.get("speedup_vs_sympy")},
                max_ops=8,
            )

    sc_case, _, _, _ = _bench_matrix_case(
        pool, case_id=f"jordan_scaled_2I_w4_T{t_scaled}", mat=_jordan_matrix(4, 2),
        seed_idx=3, horizon=t_scaled, rounds=rounds, py_rounds=rounds, sp=sp,
        run_sympy=(mode != "full"), extra_expected=_py_jordan_binomial_vec(4, 2, t_scaled),
        extra_metrics={"scalar": 2, "horizon": t_scaled},
    )
    cases.append(sc_case)

    for label, period, depth, min_mode in (
        ("cyc_p2_d2", 2, 2, "smoke"), ("cyc_p3_d3", 3, 3, "smoke"),
        ("cyc_p5_d2", 5, 2, "smoke"), ("cyc_p6_d2", 6, 2, "quick"),
    ):
        if not _mode_includes(mode, min_mode):
            continue
        dim = period * depth
        case, pid, max_bits, speedup = _bench_matrix_case(
            pool, case_id=f"{label}_T{t_tag}", mat=_cyclotomic_jordan_matrix(period, depth),
            seed_idx=(depth - 1) * period, horizon=t_huge, rounds=rounds,
            py_rounds=1 if (mode == "full" or dim >= 9) else 3, sp=sp,
            run_sympy=(mode != "full" and dim <= 9),
            extra_metrics={"period": period, "jordan_depth": depth},
        )
        cases.append(case)
        if label == "cyc_p3_d3":
            _add_interesting(
                interesting, pid, "d0", "cyclotomic_unipotent_lift",
                f"Period-3 Depth-3 Cyclotomic Jordan Lift at T={t_tag}",
                f"9x9 periodic-torsion matrix whose cube M^3 is degree-2 unipotent; {max_bits}-bit exact output in {case.blind_us:.1f}us ({speedup:.1f}x vs Python).",
                {"period": period, "output_max_bits": max_bits, "speedup_vs_py": speedup},
                max_ops=8,
            )

    opt_targets.append({
        "target": "rational_spectrum::try_eval_cyclotomic_power width > 24 SCC cap",
        "reason": (
            "SCC-factorized Berkowitz lifts cyclotomic unipotent power blocks up to `rows <= 24` "
            "(crates/blind-core/src/l0/rational_spectrum.rs); lifting dense SCC blocks beyond "
            "width 24 extends huge-horizon O(W^3) powering to even larger periodic DAGs."
        ),
        "metric": {"current_row_cap": 24},
    })


def _py_quad_countdown(reservoir: int) -> int:
    t, rem, rate = 0, reservoir, 1
    while rem > 0:
        t, rem, rate = t + 1, rem - rate, rate + 1
    return t


def _py_fib_drain(reservoir: int) -> int:
    t, rem, f_cur, f_nxt = 0, reservoir, 1, 1
    while rem > 0:
        t, rem, f_cur, f_nxt = t + 1, rem - f_cur, f_cur + f_nxt, f_cur
    return t


def _fib_pair(n: int) -> tuple[int, int]:
    """Return `(F_{n+1}, F_{n+2})` with `F_1 = F_2 = 1` via exact O(log n) fast doubling."""
    if n == 0:
        return (1, 1)
    a, b = 0, 1
    for bit in bin(n + 1)[2:]:
        c, d = a * (2 * b - a), a * a + b * b
        a, b = (d, c + d) if bit == "1" else (c, d)
    return (a, b)


def _bench_stop_case(
    ap: Any, *, case_id: str, pid: int, init: list[int] | tuple[int, ...], horizon: int,
    stop_var: int, expected_step: int, rounds: int,
    py_sim: Callable[[], int] | None = None, extra_metrics: dict[str, Any] | None = None,
) -> CaseResult:
    fz, us_p50, _ = time_us(
        lambda: ap.first_zero_until(init, steps=horizon, stop_variable=stop_var), rounds=rounds, warmup=1
    )
    py_us: float | None = None
    if py_sim is not None:
        py_step, py_us, _ = time_us(py_sim, rounds=min(3, rounds), warmup=1)
        verified = fz.kind == "found" and fz.step == expected_step == py_step
    else:
        pre, hit = ap.evaluate(init, steps=expected_step - 1), ap.evaluate(init, steps=expected_step)
        verified = (
            fz.kind == "found" and fz.step == expected_step
            and pre.values[stop_var] > 0 and hit.values[stop_var] == 0
        )
    return CaseResult(
        case_id, "skolem_positivity_stop", "ok" if verified else "error", verified, us_p50,
        py_us, "py_sim" if py_us is not None else None,
        round(py_us / max(us_p50, 0.01), 2) if py_us is not None else None,
        pid, {"stop_step": fz.step, **(extra_metrics or {})},
    )


def _run_family_c(
    pool: ba.Pool, mode: str,
    cases: list[CaseResult], interesting: list[InterestingPid], opt_targets: list[dict[str, Any]],
) -> None:
    """Family C: Positivity (`prove_never`), late crossings, and ungraded frontier audits."""
    d0, l0 = limits_for_mode("d0"), limits_for_mode("l0")
    rounds = {"smoke": 5, "quick": 5, "full": 3}[mode]

    # 1. Strictly positive LRS `first_zero_until` + `prove_never` at T = 2^96
    for name, prefix in (
        ("fibonacci", (1, 1, 2, 3, 5, 8, 13, 21)),
        ("tribonacci", (1, 1, 2, 4, 7, 13, 24, 44)),
        ("pentanacci", (1, 1, 2, 4, 8, 16, 31, 61, 120, 236, 464)),
    ):
        syn = ba.synthesize_sequence(prefix, max_order=5)
        assert syn is not None
        pid, out_var = int(syn["pid"]), int(syn["output_var"])
        init = [int(x) for x in syn["initial_state"]]
        ap = pool.analyze(pid, limits=d0)
        fz, fz_us, _ = time_us(
            lambda a=ap, x=init, sv=out_var: a.first_zero_until(x, steps=1 << 96, stop_variable=sv),
            rounds=rounds, warmup=1,
        )
        pn = ba.prove_never(pid, init, out_var, limits=d0)
        ok = fz.kind == "never" and pn is not None
        cases.append(CaseResult(
            f"positivity_never_{name}_T2p96", "skolem_positivity_stop", "ok" if ok else "error",
            ok, fz_us, pid=pid,
            metrics={"first_zero_kind": fz.kind, "prove_never": pn is not None, "proof_axiom": _axiom_name(pn)},
        ))

    # 2. PID 1771 late reservoir stop at T = 10^12 (exact t* = 250,000,000,000)
    t1771 = 10**12
    c1771 = _bench_stop_case(
        pool.analyze(1771, limits=l0), case_id="stop_pid1771_T1e12", pid=1771,
        init=(1, 3, t1771), horizon=t1771, stop_var=2, expected_step=t1771 // 4, rounds=rounds,
        extra_metrics={"solver_recipe": pool.inspect(1771, limits=l0).get("solver_recipe", [])},
    )
    cases.append(c1771)
    _add_interesting(
        interesting, 1771, "l0", "late_reservoir_stop", "PID 1771 Exact T=10^12 Reservoir Stop",
        f"Resolves exact stopping step t*={t1771 // 4:,} in {c1771.blind_us:.1f}us via ResourceLoopDeltaClosed.",
        {"stop_step": t1771 // 4, "blind_us": c1771.blind_us},
    )

    # 3. Quadratic countdown reservoir (L0 AutonomousD0 clock)
    quad_ops = (((0, 1), (), (3,)), ((3,), (), (1,)), ((2,), (), (1, 4)), ((4,), (), (2,)))
    pid_q, ord_q = ba.encode(quad_ops, limits=l0, index_to_name=True)
    t_star_q = {"smoke": 1_000, "quick": 1_000_000, "full": 10_000_000}[mode]
    r_quad = t_star_q * (t_star_q + 1) // 2
    orig_q = [r_quad, 1, 1, 0, 0]
    cases.append(_bench_stop_case(
        pool.analyze(pid_q, limits=l0), case_id=f"stop_quad_countdown_t{t_star_q}", pid=int(pid_q),
        init=[orig_q[o] for o in ord_q], horizon=t_star_q * 2, stop_var=ord_q.index(0),
        expected_step=t_star_q, rounds=rounds,
        py_sim=(lambda: _py_quad_countdown(r_quad)) if mode == "smoke" else None,
        extra_metrics={"reservoir_bits": r_quad.bit_length()},
    ))

    # 4. Fibonacci PositiveFirClock / algebraic-ring degree-2 threshold crossing
    fib_drain_ops = (((0, 1), (), (3,)), ((2,), (), (1,)), ((3,), (), (1, 2)))
    pid_fd, ord_fd = ba.encode(fib_drain_ops, limits=l0, index_to_name=True)
    t_star_fd = {"smoke": 200, "quick": 2_000, "full": 10_000}[mode]
    r_fd = _fib_pair(t_star_fd)[1] - 1
    orig_fd = [r_fd, 1, 1, 0]
    c_fd = _bench_stop_case(
        pool.analyze(pid_fd, limits=l0), case_id=f"stop_positive_fir_fib_t{t_star_fd}", pid=int(pid_fd),
        init=[orig_fd[o] for o in ord_fd], horizon=t_star_fd * 2, stop_var=ord_fd.index(0),
        expected_step=t_star_fd, rounds=rounds,
        py_sim=(lambda: _py_fib_drain(r_fd)) if mode in ("smoke", "quick") else None,
        extra_metrics={"reservoir_bits": r_fd.bit_length()},
    )
    cases.append(c_fd)
    _add_interesting(
        interesting, int(pid_fd), "l0", "positive_fir_crossing",
        f"Fibonacci PositiveFir Algebraic-Ring Crossing (t*={t_star_fd})",
        f"Drains {r_fd.bit_length()}-bit reservoir R=F_{{t*+2}}-1 via Fibonacci clock in {c_fd.blind_us:.1f}us (zero-float quadratic ring).",
        {"stop_step": t_star_fd, "reservoir_bits": r_fd.bit_length()},
    )

    # 5. Tri-spectral ungraded frontier specimens (phi^t, 2^t, (1+sqrt(2))^t)
    frontier_h = {"smoke": 500, "quick": 2_000, "full": 5_000}[mode]
    tri_gaps: list[dict[str, Any]] = []
    for sp_pid, tag, exp_rate in (
        (3342217, "phi_golden", math.log2((1.0 + math.sqrt(5.0)) / 2.0)),
        (3343513, "binary_2x", 1.0),
        (6686005, "silver_pell", math.log2(1.0 + math.sqrt(2.0))),
    ):
        ap_sp, ins_sp = pool.analyze(sp_pid, limits=l0), pool.inspect(sp_pid, limits=l0)
        init_sp = (2, 2, 2, 2)
        t0 = time.perf_counter_ns()
        fzs = [ap_sp.first_zero_until(init_sp, steps=frontier_h, stop_variable=v) for v in range(ap_sp.width)]
        pns = [ba.prove_never(sp_pid, init_sp, v, limits=l0) for v in range(ap_sp.width)]
        elapsed_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)

        v80, v140 = sum(ap_sp.evaluate(init_sp, steps=80).values), sum(ap_sp.evaluate(init_sp, steps=140).values)
        emp_rate = (math.log2(v140) - math.log2(v80)) / 60.0
        rate_ok = abs(emp_rate - exp_rate) < 0.02
        fz_kinds, pn_flags = [f.kind for f in fzs], [p is not None for p in pns]
        unproven = [v for v, f in enumerate(fzs) if f.kind == "up_to"]
        cert_gap = [v for v, (f, p) in enumerate(zip(fzs, pns)) if f.kind == "never" and p is None]
        decided = not unproven and not cert_gap
        if not decided:
            tri_gaps.append({"pid": sp_pid, "unproven": unproven, "cert_gap": cert_gap})
        cases.append(CaseResult(
            f"frontier_{sp_pid}_{tag}", "skolem_positivity_stop",
            "ok" if (rate_ok and decided) else ("partial" if rate_ok else "error"),
            rate_ok, elapsed_us, pid=sp_pid,
            metrics={
                "horizon": frontier_h, "empirical_log2_rate": round(emp_rate, 6),
                "expected_log2_rate": round(exp_rate, 6), "first_zero_kinds": fz_kinds,
                "prove_never_flags": pn_flags, "unproven_up_to_vars": unproven,
                "cert_gap_vars": cert_gap,
                "engine_classes": [c.get("engine_class") for c in ins_sp.get("components", [])],
            },
        ))
        _add_interesting(
            interesting, sp_pid, "l0", "trispectral_frontier",
            f"Ungraded GeneralL0 Specimen PID {sp_pid} ({tag})",
            f"Ungraded exponential GeneralL0 (log2 rate={emp_rate:.4f}); first_zero={fz_kinds}, prove_never={pn_flags}.",
            {"empirical_log2_rate": round(emp_rate, 6), "unproven_vars": unproven, "cert_gap_vars": cert_gap},
        )

    if tri_gaps:
        opt_targets.append({
            "target": "GeneralL0 ungraded exponential positivity (`PID 3342217`, `3343513`, `6686005`)",
            "reason": "Remaining ungraded exponential variables lacking formal prove_never certificates.",
            "metric": {"gaps": tri_gaps},
        })

    # 6. Signed-coefficient C-finite synthesis frontier (Mersenne 2^n - 1)
    t0 = time.perf_counter_ns()
    m_syn = ba.synthesize_sequence((0, 1, 3, 7, 15, 31, 63, 127), max_order=5)
    m_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
    cases.append(CaseResult(
        "frontier_synth_signed_mersenne", "skolem_positivity_stop",
        "ok" if m_syn is not None else "unsolved", True, m_us,
        pid=int(m_syn["pid"]) if m_syn is not None else None,
        metrics={"recurrence": "a_{n+2} = 3*a_{n+1} - 2*a_n", "synthesized": m_syn is not None},
    ))
    if m_syn is None:
        opt_targets.append({
            "target": "seq_synth signed-coefficient C-finite compilation (L0 delta encoding)",
            "reason": (
                "`synthesize_sequence` returns None for Mersenne `2^n - 1` (`a_{n+2} = 3a_{n+1} - 2a_n`) "
                "because negative recurrence coefficients require L0 delta/difference compilation."
            ),
            "metric": {"example_prefix": [0, 1, 3, 7, 15, 31, 63, 127]},
        })

    # 7. BitBudget vs date-only support boundary probe on Fibonacci PID 299189 at T = 2^21
    ap_fib = pool.analyze(299189, limits=d0)
    t0 = time.perf_counter_ns()
    hit_budget, budget_msg = False, ""
    try:
        ap_fib.evaluate([1, 1, 0], steps=1 << 21)
    except ba.BudgetError as exc:
        hit_budget, budget_msg = True, str(exc)
    budget_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
    fz_fib, fz_fib_us, _ = time_us(
        lambda: ap_fib.first_zero_until([1, 1, 0], steps=1 << 96, stop_variable=1), rounds=3, warmup=1
    )
    ok_budget = hit_budget and fz_fib.kind == "never"
    cases.append(CaseResult(
        "frontier_bitbudget_fib_T2p21", "skolem_positivity_stop",
        "budget" if ok_budget else "error", ok_budget, budget_us, pid=299189,
        metrics={"budget_error": budget_msg, "date_only_2p96_us": fz_fib_us, "date_only_kind": fz_fib.kind},
    ))
    if hit_budget and budget_us > 1_000.0:
        opt_targets.append({
            "target": "d0::power upfront GrowthLaw::Exponential BitBudget pre-check",
            "reason": (
                f"Evaluating Fibonacci PID 299189 at T=2^21 spent {budget_us / 1000.0:.1f}ms "
                f"squaring matrices before raising BudgetError, whereas date-only "
                f"`first_zero_until` at T=2^96 resolved in {fz_fib_us:.1f}us."
            ),
            "metric": {"budget_reject_us": budget_us, "date_only_us": fz_fib_us},
        })


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 3 (`skolem_lrs`) at `mode` (`smoke` | `quick` | `full`)."""
    t_start = time.perf_counter()
    sp = _maybe_import_sympy(use_external)
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    opt_targets: list[dict[str, Any]] = []

    with ba.Pool() as pool:
        _run_family_a(pool, mode, sp, cases, interesting)
        _run_family_b(pool, mode, sp, cases, interesting, opt_targets)
        _run_family_c(pool, mode, cases, interesting, opt_targets)

    py_sp = [c.speedup for c in cases if c.speedup is not None]
    sym_sp = [float(c.metrics["speedup_vs_sympy"]) for c in cases if c.metrics.get("speedup_vs_sympy") is not None]
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode,
        blind_version=ba.__version__, backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t_start, 3),
        summary={
            "total_cases": len(cases),
            "verified": sum(1 for c in cases if c.verified),
            "ok": sum(1 for c in cases if c.status == "ok"),
            "partial": sum(1 for c in cases if c.status == "partial"),
            "unsolved": sum(1 for c in cases if c.status == "unsolved"),
            "budget": sum(1 for c in cases if c.status == "budget"),
            "sympy_enabled": sp is not None,
            "median_speedup_vs_py": round(statistics.median(py_sp), 2) if py_sp else None,
            "max_speedup_vs_py": round(max(py_sp), 2) if py_sp else None,
            "median_speedup_vs_sympy": round(statistics.median(sym_sp), 2) if sym_sp else None,
            "max_speedup_vs_sympy": round(max(sym_sp), 2) if sym_sp else None,
        },
        cases=cases, interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(
        CHALLENGE_ID, "Challenge 3: Skolem Problem, Order <= 5 LRS Positivity & Huge-Horizon Powering."
    )
    args = parser.parse_args(argv)
    return finalize_cli(run_challenge(mode=args.mode, use_external=not args.no_external), args)


if __name__ == "__main__":
    raise SystemExit(main())
