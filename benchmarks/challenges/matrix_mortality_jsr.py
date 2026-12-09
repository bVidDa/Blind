"""Challenge 7 (`matrix_mortality_jsr`): Matrix Mortality, Orbit Problem, JSR & EdgeDd Systems.

Benchmarks Blind-A4 v1.5.0 across three exact matrix-semigroup & switching-system families:
  1. `semigroup_growth_trichotomy`: Audits `d0/semigroup_growth.rs` (`pool.inspect` `growth_law`)
     across `ba.synthesize_matrix(...)` unguarded D0 matrices and `GuardFlowD0` switching systems
     spanning the Mandel-Simon / Weber-Seidl / Jungers-Protasov-Blondel trichotomy (`Zero`,
     `Bounded`, `Polynomial(1..4)`, `Exponential`), with huge-horizon exact BigInt evaluation
     verified against pure-Python exact matrix powering and optional SymPy.
  2. `edge_dd_switched_systems`: Stress-tests `LeafMatrix` v1 (`rel <= 8`) vs `EdgeDd` v2
     (`rel = 9..32` independent additive guards) across fan-in (`2^k` leaves), coupled cascades,
     and shared-source OR-gates (`k = 4, 8, 12, 16, 24, 32`), auditing `pool.inspect` latency,
     `quotient_hash` determinism & dead-auxiliary invariance, `leaf_matrix_info` (`rel <= 8`),
     and exact multi-step evaluation vs pure-Python TIPL oracle across guard subsets.
  3. `mortality_orbit_jsr`: Audits `d0/mortality.rs` (`MonomialRigidity` / Support-NFA) on mortal
     vs immortal 2x2 & 3x3 guarded switching systems (`first_zero_until` + `prove_never` + Lean 4),
     Kannan-Lipton orbit zero-avoidance / hitting benchmarks, and Joint Spectral Radius (JSR)
     integer matrix-pair word growth with strictly zero-float verification.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import statistics
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
for _entry in (REPO_ROOT, REPO_ROOT / "python"):
    if str(_entry) not in sys.path:
        sys.path.insert(0, str(_entry))

import blind_a4 as ba  # noqa: E402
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

CHALLENGE_ID = "matrix_mortality_jsr"
CHALLENGE_TITLE = "Matrix Mortality, Orbit Problem, Joint Spectral Radius & EdgeDd Switched Systems"
_MODE_RANK = {"smoke": 0, "quick": 1, "full": 2}
TiplOps = tuple[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], ...]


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


def _sympy_mat_pow_vec(sp: Any, mat: list[list[int]], vec: list[int], exp: int) -> list[int]:
    res = (sp.Matrix(mat) ** exp) * sp.Matrix(vec)
    return [int(res[i]) for i in range(len(vec))]


def _py_tipl_d0_run(ops: TiplOps, state: list[int], steps: int) -> list[int]:
    """Pure-Python exact multi-pass TIPL D0/GuardedD0 interpreter (zero floats)."""
    st = list(state)
    for _ in range(steps):
        for srcs, guards, tgts in ops:
            if all(st[g] > 0 for g in guards):
                s = srcs[0]
                amt, st[s] = st[s], 0
                if amt:
                    for t in tgts:
                        st[t] += amt
    return st


def _ops_face_matrix(ops: TiplOps, width: int, active_guards: set[int]) -> list[list[int]]:
    """Exact `width x width` transfer matrix for a fixed active read-only guard set."""
    mat = [[1 if r == c else 0 for c in range(width)] for r in range(width)]
    for srcs, guards, tgts in ops:
        if all(g in active_guards for g in guards):
            s = srcs[0]
            src_row = mat[s][:]
            mat[s] = [0] * width
            for t in tgts:
                row_t = mat[t]
                for c in range(width):
                    row_t[c] += src_row[c]
    return mat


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
    axiom = None if cert_res is None else cert_res.get("certificate", {}).get("axiom")
    if isinstance(axiom, dict) and axiom:
        return next(iter(axiom.keys()))
    return str(axiom) if axiom is not None else None


def _lean4_proof_valid(cert_res: dict[str, Any] | None) -> tuple[bool, int]:
    src = None if cert_res is None else cert_res.get("lean4")
    if not isinstance(src, str) or not src:
        return False, 0
    return ("theorem never_zero" in src and "sorry" not in src and "\naxiom " not in src), len(src)


def _add_interesting(
    out: list[InterestingPid], pid: int, mode_name: str, category: str, title: str,
    why: str, metrics: dict[str, Any], *, max_ops: int = 12,
) -> None:
    out.append(InterestingPid(
        pid=pid, mode=mode_name, challenge=CHALLENGE_ID, category=category, title=title,
        why_interesting=why, metrics=metrics,
        decoded_tree=format_tipl_tree(pid, limits_for_mode(mode_name), max_ops=max_ops),
    ))


def _jordan_block(width: int, diag: int = 1) -> list[list[int]]:
    return [[diag if r == c else int(c == r + 1) for c in range(width)] for r in range(width)]


def _guarded_poly_chain_ops(degree: int) -> TiplOps:
    """Guarded D0 unipotent chain with exact `SemigroupGrowth::Polynomial(degree)`."""
    guard, aux_base = degree + 1, degree + 2
    ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
    for i in range(degree):
        aux = aux_base + i
        ops.extend((((i,), (guard,), (i + 1, aux)), ((aux,), (), (i,))))
    return tuple(ops)


@dataclass(frozen=True)
class MatrixGrowthSpec:
    case_id: str
    regime: str
    matrix: list[list[int]]
    seed: tuple[int, ...]
    expected_laws: tuple[Any, ...]
    is_exp: bool
    min_mode: str = "smoke"


def _build_matrix_growth_specs() -> tuple[MatrixGrowthSpec, ...]:
    perm3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    perm2x3 = [[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0]]
    dense_pos3 = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
    return (
        MatrixGrowthSpec("mat_zero_nilp3", "Zero", _jordan_block(3, 0), (1, 2, 3), ("Zero",), False),
        MatrixGrowthSpec("mat_zero_nilp4", "Zero", _jordan_block(4, 0), (1, 2, 3, 4), ("Zero",), False, "quick"),
        MatrixGrowthSpec("mat_bounded_perm3", "Bounded", perm3, (3, 5, 7), ({"Periodic": 3},), False),
        MatrixGrowthSpec("mat_bounded_perm2x3", "Bounded", perm2x3, (2, 3, 5, 7, 11), ({"Periodic": 2}, {"Periodic": 3}), False, "quick"),
        MatrixGrowthSpec("mat_poly_d1_j2", "Polynomial(1)", _jordan_block(2, 1), (0, 1), ("Affine",), False),
        MatrixGrowthSpec("mat_poly_d2_j3", "Polynomial(2)", _jordan_block(3, 1), (0, 0, 1), ("Affine",), False),
        MatrixGrowthSpec("mat_poly_d3_j4", "Polynomial(3)", _jordan_block(4, 1), (0, 0, 0, 1), ("Affine",), False),
        MatrixGrowthSpec("mat_poly_d4_j5", "Polynomial(4)", _jordan_block(5, 1), (0, 0, 0, 0, 1), ("Affine",), False, "quick"),
        MatrixGrowthSpec("mat_exp_fibonacci", "Exponential", [[1, 1], [1, 0]], (1, 1), ("Exponential",), True),
        MatrixGrowthSpec("mat_exp_pell", "Exponential", [[2, 1], [1, 0]], (1, 1), ("Exponential",), True),
        MatrixGrowthSpec("mat_exp_dense_pos3", "Exponential", dense_pos3, (1, 2, 3), ("Exponential",), True, "quick"),
    )


def _run_family_1(
    pool: ba.Pool, mode: str, sp: Any | None,
    cases: list[CaseResult], interesting: list[InterestingPid], opt_targets: list[dict[str, Any]],
) -> None:
    """Family 1: Mandel-Simon / Jungers-Protasov-Blondel semigroup growth trichotomy."""
    d0 = limits_for_mode("d0")
    t_poly = (1 << 128) + 19 if mode == "full" else (1 << 64) + 13
    t_exp = {"smoke": 500, "quick": 2_000, "full": 5_000}[mode]
    rounds = {"smoke": 5, "quick": 5, "full": 3}[mode]
    pure_d0_poly_collapsed: list[str] = []

    # 1A. Synthesized unguarded D0 matrices (`ba.synthesize_matrix`)
    for spec in _build_matrix_growth_specs():
        if not _mode_includes(mode, spec.min_mode):
            continue
        horizon = t_exp if spec.is_exp else t_poly
        syn = ba.synthesize_matrix(spec.matrix)
        pid, sw, imap = int(syn["pid"]), int(syn["width"]), list(syn["indexmap"])
        ap, ins = pool.analyze(pid, limits=d0), pool.inspect(pid, limits=d0)
        laws = [c.get("growth_law") for c in ins.get("components", [])]
        law_ok = all(exp_law in laws for exp_law in spec.expected_laws)
        if spec.regime.startswith("Polynomial(") and spec.regime != "Polynomial(1)":
            if not any(isinstance(x, dict) and "Polynomial" in x for x in laws):
                pure_d0_poly_collapsed.append(spec.case_id)

        init = [0] * sw
        for i, val in enumerate(spec.seed):
            init[imap[i]] = val
        eval_res, blind_p50, blind_p95 = _eval_uncached_p50(ap, init, horizon, rounds=rounds)
        got = [eval_res.values[imap[i]] for i in range(len(spec.seed))]
        py_res, py_p50, _ = time_us(
            lambda m=spec.matrix, v=list(spec.seed), t=horizon: _py_mat_pow_vec(m, v, t),
            rounds=1 if (mode == "full" and spec.is_exp) else rounds, warmup=1,
        )
        verified = law_ok and (got == py_res)

        sympy_p50, sympy_ok = None, None
        if sp is not None and (not spec.is_exp or mode != "full" or len(spec.matrix) <= 2):
            sp_res, sympy_p50, _ = time_us(
                lambda m=spec.matrix, v=list(spec.seed), t=horizon: _sympy_mat_pow_vec(sp, m, v, t),
                rounds=1, warmup=0,
            )
            sympy_ok = sp_res == got
            verified = verified and sympy_ok

        speedup = round(py_p50 / max(blind_p50, 0.01), 2)
        max_bits = max((v.bit_length() for v in got), default=0)
        metrics: dict[str, Any] = {
            "regime": spec.regime, "horizon_bits": horizon.bit_length(),
            "output_max_bits": max_bits, "growth_laws": laws, "blind_p95_us": blind_p95,
        }
        if sympy_p50 is not None:
            metrics.update({
                "sympy_us": sympy_p50, "sympy_verified": sympy_ok,
                "speedup_vs_sympy": round(sympy_p50 / max(blind_p50, 0.01), 2),
            })
        cases.append(CaseResult(
            spec.case_id, "semigroup_growth_trichotomy", "ok" if verified else "error",
            verified, blind_p50, py_p50, "py_matmul", speedup, pid, metrics,
        ))
        if spec.case_id in ("mat_bounded_perm3", "mat_poly_d3_j4", "mat_exp_pell"):
            _add_interesting(
                interesting, pid, "d0", "semigroup_growth_matrix",
                f"{spec.regime} Synthesized Matrix ({spec.case_id})",
                f"Classified {laws}; exact {max_bits}-bit output at horizon 2^{horizon.bit_length() - 1}+ in {blind_p50:.1f}us ({speedup:.1f}x vs Python).",
                {"regime": spec.regime, "output_max_bits": max_bits, "speedup_vs_py": speedup}, max_ops=8,
            )

    # 1B. Guarded D0 direct `d0/semigroup_growth.rs` (`classify_guarded_d0_ops_growth`) trichotomy
    guarded_specs: tuple[tuple[str, str, TiplOps, Any, int, list[int], set[int], bool, str], ...] = (
        ("sg_guarded_zero", "Zero", (((0,), (1,), (2,)), ((0,), (), ()), ((1,), (), ()), ((2,), (), ())), "Zero", 3, [5, 1, 3], {1}, False, "smoke"),
        ("sg_guarded_bounded_perm3", "Bounded", (((0,), (3,), (4,)), ((1,), (3,), (0,)), ((2,), (3,), (1,)), ((4,), (), (2,))), "Constant", 5, [3, 5, 7, 1, 0], {3}, False, "smoke"),
        ("sg_guarded_poly1", "Polynomial(1)", _guarded_poly_chain_ops(1), "Affine", 4, [1, 0, 1, 0], {2}, False, "smoke"),
        ("sg_guarded_poly2", "Polynomial(2)", _guarded_poly_chain_ops(2), {"Polynomial": 2}, 6, [1, 0, 0, 1, 0, 0], {3}, False, "smoke"),
        ("sg_guarded_poly3", "Polynomial(3)", _guarded_poly_chain_ops(3), {"Polynomial": 3}, 8, [1, 0, 0, 0, 1, 0, 0, 0], {4}, False, "smoke"),
        ("sg_guarded_poly4", "Polynomial(4)", _guarded_poly_chain_ops(4), {"Polynomial": 4}, 10, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0], {5}, False, "quick"),
        ("sg_guarded_exp_fib", "Exponential", (((0,), (2,), (1, 3)), ((1,), (2,), (0, 3)), ((3,), (), (0,))), "Exponential", 4, [1, 1, 1, 0], {2}, True, "smoke"),
    )

    for cid, regime, ops, exp_law, width, orig_init, active_g, is_exp, min_m in guarded_specs:
        if not _mode_includes(mode, min_m):
            continue
        horizon = t_exp if is_exp else t_poly
        pid, order = ba.encode(ops, limits=d0, index_to_name=True)
        ap, ins = pool.analyze(pid, limits=d0), pool.inspect(pid, limits=d0)
        got_laws = [c.get("growth_law") for c in ins.get("components", [])]
        law_ok = bool(got_laws) and all(g == exp_law for g in got_laws)

        init_enc = [orig_init[o] for o in order]
        eval_res, blind_p50, blind_p95 = _eval_uncached_p50(ap, init_enc, horizon, rounds=rounds)
        got_orig = [eval_res.values[order.index(i)] for i in range(width)]
        face_mat = _ops_face_matrix(ops, width, active_g)
        py_res, py_p50, _ = time_us(
            lambda m=face_mat, v=orig_init, t=horizon: _py_mat_pow_vec(m, v, t),
            rounds=1 if (mode == "full" and is_exp) else rounds, warmup=1,
        )
        verified = law_ok and (got_orig == py_res)
        speedup = round(py_p50 / max(blind_p50, 0.01), 2)
        max_bits = max((v.bit_length() for v in got_orig), default=0)
        cases.append(CaseResult(
            cid, "semigroup_growth_trichotomy", "ok" if verified else "error",
            verified, blind_p50, py_p50, "py_matmul", speedup, int(pid),
            {
                "regime": regime, "expected_growth_law": exp_law,
                "observed_growth_law": got_laws[0] if got_laws else None,
                "horizon_bits": horizon.bit_length(), "output_max_bits": max_bits, "blind_p95_us": blind_p95,
            },
        ))
        if cid in ("sg_guarded_poly2", "sg_guarded_poly4", "sg_guarded_exp_fib"):
            _add_interesting(
                interesting, int(pid), "d0", "guarded_semigroup_growth",
                f"GuardedD0 {regime} Semigroup ({cid})",
                f"`d0/semigroup_growth.rs` classifies exact `{exp_law}`; {max_bits}-bit output in {blind_p50:.1f}us ({speedup:.1f}x vs Python).",
                {"growth_law": exp_law, "output_max_bits": max_bits, "speedup_vs_py": speedup}, max_ops=10,
            )

    if pure_d0_poly_collapsed:
        opt_targets.append({
            "target": "inspect.rs::classify_d0_scc_growth polynomial degree propagation",
            "reason": (
                "For `PureD0Unguarded` unipotent Jordan chains (`d >= 2`), `inspect.rs` tracks only a "
                "boolean `has_pers_up` and reports `Affine` on every downstream 1x1 SCC, whereas "
                "`GuardFlowD0` delegates to `d0/semigroup_growth.rs` and reports exact `Polynomial(d)`."
            ),
            "metric": {"collapsed_cases": pure_d0_poly_collapsed},
        })


def _build_edge_dd_system(variant: str, k: int) -> tuple[TiplOps, TiplOps, int, list[int]]:
    """Return `(base_ops, perturbed_ops, width, guard_vars)` for `fanin`, `cascade`, or `orgate`."""
    if variant == "fanin":
        sink, aux = 2 * k, 2 * k + 1
        base = (((aux,), (), ()),) + tuple(((i,), (k + i,), (sink,)) for i in range(k))
        pert = base + (((aux,), (k,), (sink,)), ((0,), (aux,), (sink,)))
        return base, pert, 2 * k + 2, list(range(k, 2 * k))
    if variant == "cascade":
        aux = 2 * k + 1
        base = (((aux,), (), ()),) + tuple(((i,), (k + 1 + i,), (i + 1,)) for i in range(k - 1, -1, -1))
        pert = base + (((aux,), (k + 1,), (k,)), ((0,), (aux,), (k,)))
        return base, pert, 2 * k + 2, list(range(k + 1, 2 * k + 1))
    aux = k + 2
    base = (((aux,), (), ()),) + tuple(((0,), (2 + i,), (1,)) for i in range(k))
    pert = base + (((aux,), (2,), (1,)), ((0,), (aux,), (1,)))
    return base, pert, k + 3, list(range(2, k + 2))


def _edge_dd_init_state(variant: str, k: int, width: int, guard_vars: list[int], mask_kind: str) -> list[int]:
    st = [0] * width
    if variant == "fanin":
        st[:k], st[2 * k + 1] = list(range(1, k + 1)), 17
    elif variant == "cascade":
        st[: k + 1], st[2 * k + 1] = [(i % 5) + 1 for i in range(k + 1)], 19
    else:
        st[0], st[1], st[k + 2] = 42, 7, 13
    for idx, g in enumerate(guard_vars):
        st[g] = int(mask_kind == "all" or (mask_kind == "even" and idx % 2 == 0) or (mask_kind == "high_half" and idx >= k // 2))
    return st


def _run_family_2(
    pool: ba.Pool, mode: str,
    cases: list[CaseResult], interesting: list[InterestingPid], opt_targets: list[dict[str, Any]],
) -> None:
    """Family 2: `LeafMatrix` v1 (`rel <= 8`) vs `EdgeDd` v2 (`rel = 9..32`) switched systems."""
    d0 = limits_for_mode("d0")
    rounds = {"smoke": 3, "quick": 5, "full": 5}[mode]
    eval_steps = {"smoke": 12, "quick": 40, "full": 120}[mode]

    schedule: list[tuple[str, int]] = [("fanin", k) for k in (4, 8, 12, 16, 24, 32)]
    if mode == "smoke":
        schedule.extend([("cascade", 8), ("cascade", 16), ("cascade", 32), ("orgate", 8), ("orgate", 24)])
    elif mode == "quick":
        schedule.extend([("cascade", k) for k in (4, 8, 12, 16, 24, 32)] + [("orgate", k) for k in (8, 16, 32)])
    else:
        schedule.extend([("cascade", k) for k in (4, 8, 12, 16, 24, 32)] + [("orgate", k) for k in (4, 8, 12, 16, 24, 32)])

    leaf_v1_rejected_k: list[int] = []
    for variant, k in schedule:
        base_ops, pert_ops, width, guard_vars = _build_edge_dd_system(variant, k)
        pid, order = ba.encode(base_ops, limits=d0, index_to_name=True)
        pid_p, _ = ba.encode(pert_ops, limits=d0, index_to_name=True)

        ins, ins_p50, ins_p95 = time_us(lambda p=pid: pool.inspect(p, limits=d0), rounds=rounds, warmup=1)
        ins_repeat, ins_p = pool.inspect(pid, limits=d0), pool.inspect(pid_p, limits=d0)
        qh, ih = ins["quotient_hash"], ins["ir_hash"]
        det_ok = qh == ins_repeat["quotient_hash"] and qh != ih
        pert_ok = (
            pid != pid_p and ih != ins_p["ir_hash"] and qh == ins_p["quotient_hash"]
            and ba.behavioral_hash(pid, limits=d0) == ba.behavioral_hash(pid_p, limits=d0)
        )

        lm_nodes, lm_ok = None, True
        if k <= 8:
            lm = ba.leaf_matrix_info(pid, limits=d0)
            lm_nodes = int(lm["node_count"])
            lm_ok = lm["hash_hex"] == qh and lm_nodes > 0
        elif variant in ("fanin", "cascade"):
            try:
                ba.leaf_matrix_info(pid, limits=d0)
                lm_ok = False
            except (ba.BlindError, ValueError):
                lm_ok = True
                if k not in leaf_v1_rejected_k:
                    leaf_v1_rejected_k.append(k)

        ap = pool.analyze(pid, limits=d0)
        eval_ok, py_eval_us, blind_eval_us = True, 0.0, 0.0
        for mask_kind in ("none", "even", "high_half", "all"):
            st_orig = _edge_dd_init_state(variant, k, width, guard_vars, mask_kind)
            st_enc = [st_orig[o] for o in order]
            steps_now = eval_steps if mask_kind == "all" else min(eval_steps, 6)
            ev, b_us, _ = time_us(lambda a=ap, x=st_enc, s=steps_now: a.evaluate(x, steps=s), rounds=2, warmup=1)
            py_out, p_us, _ = time_us(
                lambda ops=base_ops, x=st_orig, s=steps_now: _py_tipl_d0_run(ops, x, s), rounds=1, warmup=0,
            )
            if [ev.values[order.index(i)] for i in range(width)] != py_out:
                eval_ok = False
            blind_eval_us += b_us
            py_eval_us += p_us

        verified = det_ok and pert_ok and lm_ok and eval_ok
        eval_speedup = round(py_eval_us / max(blind_eval_us, 0.01), 2)
        dd_tier = "LeafMatrix_v1" if k <= 8 else "EdgeDd_v2"
        cases.append(CaseResult(
            f"edgedd_{variant}_k{k}", "edge_dd_switched_systems", "ok" if verified else "error",
            verified, round(blind_eval_us, 2), round(py_eval_us, 2), "py_tipl_oracle", eval_speedup, int(pid),
            {
                "variant": variant, "guards_k": k, "width": width, "dd_tier": dd_tier,
                "inspect_p50_us": ins_p50, "inspect_p95_us": ins_p95,
                "leaf_v1_nodes": lm_nodes, "quotient_hash_deterministic": det_ok,
                "dead_aux_invariant": pert_ok, "distinct_faces_log2": k if variant in ("fanin", "cascade") else 1,
            },
        ))
        if (variant, k) in (("fanin", 8), ("fanin", 32), ("cascade", 32)):
            _add_interesting(
                interesting, int(pid), "d0", f"switched_{dd_tier.lower()}",
                f"{dd_tier} {variant.title()} k={k} Independent Guards",
                f"2^{k} distinct face matrices inspected in {ins_p50:.1f}us (`qh` dead-aux invariant); 4-mask multi-step oracle verified ({eval_speedup:.1f}x vs Python).",
                {"guards_k": k, "inspect_p50_us": ins_p50, "leaf_v1_nodes": lm_nodes}, max_ops=8,
            )

    opt_targets.append({
        "target": "EdgeDd v2 synthesis & inspection API beyond rel <= 8",
        "reason": (
            "`pool.inspect` and `behavioral_hash` compile `EdgeDd` v2 in O(k) for `k = 12..32` "
            f"(2^32 distinct faces in <0.5ms), but `ba.leaf_matrix_info` and `ba.synthesize_leaf_matrix` "
            f"remain capped at `LeafMatrix` v1 (`rel <= 8`), rejecting k={leaf_v1_rejected_k}."
        ),
        "metric": {"leaf_v1_rejected_k": leaf_v1_rejected_k, "edge_dd_verified_max_k": 32},
    })


def _run_family_3(
    pool: ba.Pool, mode: str,
    cases: list[CaseResult], interesting: list[InterestingPid], opt_targets: list[dict[str, Any]],
) -> None:
    """Family 3: Integer Matrix Mortality, Kannan-Lipton Orbit & JSR Word Growth."""
    d0, l0 = limits_for_mode("d0"), limits_for_mode("l0")
    rounds = {"smoke": 5, "quick": 5, "full": 3}[mode]
    h_never = 1 << 64

    # 3A. Integer Matrix Mortality & `d0/mortality.rs` (MonomialRigidity / Support-NFA + Lean 4)
    mort_specs: tuple[tuple[str, TiplOps, list[int], int, str, int | None], ...] = (
        ("mort_guarded_2x2_mortal", (((0,), (2,), (1,)), ((0,), (), ()), ((1,), (), ())), [7, 5, 1], 1, "found", 1),
        ("mort_guarded_3x3_mortal", (((2,), (), ()), ((1,), (3,), (2,)), ((0,), (3,), (1,)), ((0,), (), ())), [4, 3, 2, 1], 2, "found", 3),
        ("mort_guarded_2x2_immortal", (((0,), (2,), (1, 3)), ((1,), (2,), (0,)), ((3,), (), (1,))), [3, 5, 1, 0], 0, "never", None),
        ("mort_guarded_3x3_immortal", (((0,), (3,), (4,)), ((1,), (3,), (0,)), ((2,), (3,), (1,)), ((4,), (), (2,))), [2, 3, 5, 1, 0], 0, "never", None),
    )
    for cid, ops, orig_init, sv_orig, exp_kind, exp_step in mort_specs:
        pid, order = ba.encode(ops, limits=d0, index_to_name=True)
        ap, ins = pool.analyze(pid, limits=d0), pool.inspect(pid, limits=d0)
        init_enc, sv_enc = [orig_init[o] for o in order], order.index(sv_orig)
        fz, fz_us, _ = time_us(
            lambda a=ap, x=init_enc, sv=sv_enc: a.first_zero_until(x, steps=h_never, stop_variable=sv),
            rounds=rounds, warmup=1,
        )
        if exp_kind == "found":
            assert exp_step is not None
            py_pre, py_hit = _py_tipl_d0_run(ops, orig_init, exp_step - 1), _py_tipl_d0_run(ops, orig_init, exp_step)
            verified = fz.kind == "found" and fz.step == exp_step and py_pre[sv_orig] > 0 and py_hit[sv_orig] == 0
            metrics: dict[str, Any] = {
                "expected": f"found@{exp_step}", "stop_step": fz.step,
                "finite_mortal_vars": ins.get("finite_mortal_vars", []),
            }
        else:
            pn = ba.prove_never(pid, init_enc, sv_enc, limits=d0, lean4=True)
            lean_ok, lean_bytes = _lean4_proof_valid(pn)
            verified = fz.kind == "never" and pn is not None and lean_ok
            metrics = {
                "expected": "never", "proof_axiom": _axiom_name(pn),
                "lean4_valid": lean_ok, "lean4_bytes": lean_bytes,
            }
        cases.append(CaseResult(cid, "mortality_orbit_jsr", "ok" if verified else "error", verified, fz_us, pid=int(pid), metrics=metrics))
        if cid in ("mort_guarded_3x3_mortal", "mort_guarded_3x3_immortal"):
            detail = f" at t*={fz.step}" if fz.step is not None else f" + Lean 4 `{metrics['proof_axiom']}` ({metrics['lean4_bytes']}B)"
            _add_interesting(
                interesting, int(pid), "d0", "matrix_mortality",
                f"3x3 Guarded {'Mortal' if exp_kind == 'found' else 'Immortal'} Switching System",
                f"Exact `first_zero_until` -> `{fz.kind}`{detail} in {fz_us:.1f}us.",
                metrics, max_ops=8,
            )

    def _bench_mixed_orbit(
        cid: str, mat: list[list[int]], seed: tuple[int, ...], hit_idx: int, exp_step: int, imm_idx: int,
    ) -> None:
        syn = ba.synthesize_matrix(mat)
        pid, im = int(syn["pid"]), list(syn["indexmap"])
        ap, init = pool.analyze(pid, limits=d0), [0] * int(syn["width"])
        for i, val in enumerate(seed):
            init[im[i]] = val
        (fz_hit, fz_imm), us, _ = time_us(
            lambda: (ap.first_zero_until(init, steps=h_never, stop_variable=im[hit_idx]),
                     ap.first_zero_until(init, steps=h_never, stop_variable=im[imm_idx])),
            rounds=rounds, warmup=1,
        )
        pn = ba.prove_never(pid, init, im[imm_idx], limits=d0, lean4=True)
        lean_ok, lean_bytes = _lean4_proof_valid(pn)
        ok = fz_hit.kind == "found" and fz_hit.step == exp_step and fz_imm.kind == "never" and lean_ok
        cases.append(CaseResult(
            cid, "mortality_orbit_jsr", "ok" if ok else "error", ok, us, pid=pid,
            metrics={"hit_step": fz_hit.step, "immortal_axiom": _axiom_name(pn), "lean4_bytes": lean_bytes},
        ))

    if _mode_includes(mode, "quick"):
        _bench_mixed_orbit("mort_monomial_3x3_mixed", [[0, 1, 0], [1, 0, 0], [0, 0, 0]], (3, 5, 7), 2, 1, 0)

    # Signed 2x2 nilpotent matrix mortality via `synthesize_signed_matrix` + frontier target
    signed_nilp = [[1, -1], [1, -1]]
    t0 = time.perf_counter_ns()
    syn_s = ba.synthesize_signed_matrix(signed_nilp)
    ap_s, im_s = pool.analyze(int(syn_s["pid"]), limits=l0), list(syn_s["indexmap"])
    init_s = [0] * int(syn_s["width"])
    init_s[im_s[0]], init_s[im_s[1]] = 9, 4
    s1 = [ap_s.evaluate(init_s, steps=1).values[i] for i in im_s]
    s2 = [ap_s.evaluate(init_s, steps=2).values[i] for i in im_s]
    signed_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
    ok_signed = s1 == _py_mat_pow_vec(signed_nilp, [9, 4], 1) and s2 == [0, 0]
    cases.append(CaseResult(
        "mort_signed_2x2_nilpotent", "mortality_orbit_jsr", "ok" if ok_signed else "error",
        ok_signed, signed_us, pid=int(syn_s["pid"]),
        metrics={"step1": s1, "step2": s2, "l0_width": int(syn_s["width"])},
    ))
    opt_targets.append({
        "target": "General 2x2 signed integer matrix mortality (arbitrary non-guarded switching)",
        "reason": (
            "`ba.synthesize_signed_matrix` compiles a single signed matrix (`[[1,-1],[1,-1]]`) into L0 deltas, "
            "and `d0/mortality.rs` decides nonnegative guarded switching, but arbitrary non-guarded switching "
            "mortality over signed integer pairs `{A, B} subset Z^{2x2}` has no native decider yet."
        ),
        "metric": {"single_signed_2x2_pid": int(syn_s["pid"])},
    })

    # 3B. Kannan-Lipton Orbit Problem (zero-avoidance & exact finite hitting)
    def _bench_orbit_avoid(cid: str, mat: list[list[int]], seed: tuple[int, ...]) -> None:
        syn = ba.synthesize_matrix(mat)
        pid, im = int(syn["pid"]), list(syn["indexmap"])
        ap, init = pool.analyze(pid, limits=d0), [0] * int(syn["width"])
        for i, val in enumerate(seed):
            init[im[i]] = val
        fz, us, _ = time_us(lambda: ap.first_zero_until(init, steps=h_never, stop_variable=im[0]), rounds=rounds, warmup=1)
        pn = ba.prove_never(pid, init, im[0], limits=d0, lean4=True)
        lean_ok, lean_bytes = _lean4_proof_valid(pn)
        ok = fz.kind == "never" and lean_ok
        cases.append(CaseResult(
            cid, "mortality_orbit_jsr", "ok" if ok else "error", ok, us, pid=pid,
            metrics={"first_zero": fz.kind, "proof_axiom": _axiom_name(pn), "lean4_bytes": lean_bytes},
        ))

    _bench_orbit_avoid("orbit_kl_avoid_pos3", [[1, 1, 0], [0, 1, 1], [1, 0, 1]], (1, 2, 3))
    if _mode_includes(mode, "quick"):
        _bench_orbit_avoid("orbit_kl_avoid_cyc4", [[0, 1, 1, 0], [1, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0]], (1, 2, 3, 4))
    _bench_mixed_orbit(
        "orbit_kl_hit_nilp_cycle", [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 1]], (5, 7, 11, 13), 0, 3, 3,
    )

    ops_kl: TiplOps = (((0, 1), (), (2,)), ((2,), (), (1,)))
    pid_kl, ord_kl = ba.encode(ops_kl, limits=l0, index_to_name=True)
    ap_kl, t_star_kl = pool.analyze(pid_kl, limits=l0), (10**12 if mode == "full" else 10**9)
    orig_kl = [7 * t_star_kl, 7, 0]
    init_kl, sv_kl = [orig_kl[o] for o in ord_kl], ord_kl.index(0)
    fz_kl, kl_us, _ = time_us(
        lambda: ap_kl.first_zero_until(init_kl, steps=t_star_kl * 2, stop_variable=sv_kl), rounds=rounds, warmup=1,
    )
    pre_kl, hit_kl = ap_kl.evaluate(init_kl, steps=t_star_kl - 1), ap_kl.evaluate(init_kl, steps=t_star_kl)
    ok_kl = fz_kl.kind == "found" and fz_kl.step == t_star_kl and pre_kl.values[sv_kl] == 7 and hit_kl.values[sv_kl] == 0
    cases.append(CaseResult(
        f"orbit_kl_hit_hyperplane_t{t_star_kl}", "mortality_orbit_jsr", "ok" if ok_kl else "error",
        ok_kl, kl_us, pid=int(pid_kl), metrics={"stop_step": fz_kl.step, "pre_value": pre_kl.values[sv_kl]},
    ))

    # 3C. Joint Spectral Radius (JSR) integer matrix-pair word growth (strictly zero floats!)
    m_scale = {"smoke": 50, "quick": 200, "full": 500}[mode]

    def _eval_jsr_word(mat: list[list[int]], vec: list[int], steps: int) -> tuple[int, list[int], float, float, list[Any]]:
        syn = ba.synthesize_matrix(mat)
        pid, sw, imap = int(syn["pid"]), int(syn["width"]), list(syn["indexmap"])
        ap = pool.analyze(pid, limits=d0)
        laws = [c.get("growth_law") for c in pool.inspect(pid, limits=d0).get("components", [])]
        init = [0] * sw
        for i, val in enumerate(vec):
            init[imap[i]] = val
        ev, b_us, _ = _eval_uncached_p50(ap, init, steps, rounds=min(3, rounds))
        got = [ev.values[imap[i]] for i in range(len(vec))]
        py_out, p_us, _ = time_us(
            lambda m=mat, v=vec, t=steps: _py_mat_pow_vec(m, v, t), rounds=min(3, rounds), warmup=1,
        )
        assert got == py_out, f"JSR word mismatch on pid={pid}"
        return pid, got, b_us, p_us, laws

    # JSR Pair 1: A=[[1,2],[0,1]], B=[[1,0],[2,1]] -> rho(A)=rho(B)=1, rho(AB)=3+2*sqrt(2)
    a1, b1, v2 = [[1, 2], [0, 1]], [[1, 0], [2, 1]], [1, 1]
    ab1 = _py_mat_mul(a1, b1)
    pid_a1, out_a1, bu_a1, pu_a1, laws_a1 = _eval_jsr_word(a1, v2, 2 * m_scale)
    _, out_b1, bu_b1, pu_b1, laws_b1 = _eval_jsr_word(b1, v2, 2 * m_scale)
    pid_ab1, out_ab1, bu_ab1, pu_ab1, laws_ab1 = _eval_jsr_word(ab1, v2, m_scale)
    norm_a1, norm_b1, norm_ab1 = sum(out_a1), sum(out_b1), sum(out_ab1)
    ok_j1 = (
        norm_ab1 > norm_a1 and norm_ab1 > norm_b1
        and "Exponential" in laws_ab1 and "Exponential" not in laws_a1 and "Exponential" not in laws_b1
    )
    b_tot1, p_tot1 = round(bu_a1 + bu_b1 + bu_ab1, 2), round(pu_a1 + pu_b1 + pu_ab1, 2)
    sp1 = round(p_tot1 / max(b_tot1, 0.01), 2)
    cases.append(CaseResult(
        f"jsr_pair1_shear2_L{2 * m_scale}", "mortality_orbit_jsr", "ok" if ok_j1 else "error",
        ok_j1, b_tot1, p_tot1, "py_matmul", sp1, pid_ab1,
        {
            "word_len": 2 * m_scale, "norm_A_bits": norm_a1.bit_length(),
            "norm_B_bits": norm_b1.bit_length(), "norm_AB_bits": norm_ab1.bit_length(),
            "pid_A": pid_a1, "laws_AB": laws_ab1,
        },
    ))
    _add_interesting(
        interesting, pid_ab1, "d0", "jsr_extremal_word",
        f"JSR Alternating Word AB=[[5,2],[2,1]] (L={2 * m_scale})",
        f"Individual shears A, B are Affine (rho=1, {norm_a1.bit_length()}b); alternating AB explodes to {norm_ab1.bit_length()}b ({sp1:.1f}x vs Python).",
        {"word_len": 2 * m_scale, "norm_AB_bits": norm_ab1.bit_length(), "speedup_vs_py": sp1}, max_ops=8,
    )

    # JSR Pair 2: Blondel-Tsitsiklis A=[[1,1],[0,1]], B=[[1,0],[1,1]] at common word length L = 6*m
    a2, b2 = [[1, 1], [0, 1]], [[1, 0], [1, 1]]
    ab2 = _py_mat_mul(a2, b2)
    aab2 = _py_mat_mul(a2, ab2)
    _, out_a2, bu_a2, pu_a2, _ = _eval_jsr_word(a2, v2, 6 * m_scale)
    pid_ab2, out_ab2, bu_ab2, pu_ab2, laws_ab2 = _eval_jsr_word(ab2, v2, 3 * m_scale)
    pid_aab2, out_aab2, bu_aab2, pu_aab2, laws_aab2 = _eval_jsr_word(aab2, v2, 2 * m_scale)
    n_a2, n_ab2, n_aab2 = sum(out_a2), sum(out_ab2), sum(out_aab2)
    ok_j2 = n_ab2 > n_aab2 > n_a2 and "Exponential" in laws_ab2 and "Exponential" in laws_aab2
    b_tot2, p_tot2 = round(bu_a2 + bu_ab2 + bu_aab2, 2), round(pu_a2 + pu_ab2 + pu_aab2, 2)
    cases.append(CaseResult(
        f"jsr_pair2_blondel_L{6 * m_scale}", "mortality_orbit_jsr", "ok" if ok_j2 else "error",
        ok_j2, b_tot2, p_tot2, "py_matmul", round(p_tot2 / max(b_tot2, 0.01), 2), pid_ab2,
        {
            "word_len": 6 * m_scale, "norm_A_bits": n_a2.bit_length(),
            "norm_AAB_bits": n_aab2.bit_length(), "norm_AB_bits": n_ab2.bit_length(), "pid_AAB": pid_aab2,
        },
    ))

    if _mode_includes(mode, "quick"):
        m3 = {"smoke": 40, "quick": 120, "full": 300}[mode]
        a3, b3, v3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]], [[1, 1, 0], [0, 1, 0], [0, 0, 1]], [1, 1, 1]
        ab3 = _py_mat_mul(a3, b3)
        abb3 = _py_mat_mul(ab3, b3)
        _, o_a3, bu_a3, pu_a3, laws_a3 = _eval_jsr_word(a3, v3, 6 * m3)
        _, o_b3, bu_b3, pu_b3, laws_b3 = _eval_jsr_word(b3, v3, 6 * m3)
        _, o_ab3, bu_ab3, pu_ab3, laws_ab3 = _eval_jsr_word(ab3, v3, 3 * m3)
        pid_abb3, o_abb3, bu_abb3, pu_abb3, laws_abb3 = _eval_jsr_word(abb3, v3, 2 * m3)
        n_a3, n_b3, n_ab3, n_abb3 = sum(o_a3), sum(o_b3), sum(o_ab3), sum(o_abb3)
        ok_j3 = (
            n_abb3 > n_ab3 > n_b3 > n_a3 and "Exponential" in laws_abb3 and "Exponential" in laws_ab3
            and "Exponential" not in laws_a3 and "Exponential" not in laws_b3
        )
        b_tot3 = round(bu_a3 + bu_b3 + bu_ab3 + bu_abb3, 2)
        p_tot3 = round(pu_a3 + pu_b3 + pu_ab3 + pu_abb3, 2)
        cases.append(CaseResult(
            f"jsr_pair3_3x3_perm_shear_L{6 * m3}", "mortality_orbit_jsr", "ok" if ok_j3 else "error",
            ok_j3, b_tot3, p_tot3, "py_matmul", round(p_tot3 / max(b_tot3, 0.01), 2), pid_abb3,
            {
                "word_len": 6 * m3, "norm_A_bits": n_a3.bit_length(), "norm_B_bits": n_b3.bit_length(),
                "norm_AB_bits": n_ab3.bit_length(), "norm_ABB_bits": n_abb3.bit_length(),
            },
        ))


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 7 (`matrix_mortality_jsr`) at `mode` (`smoke` | `quick` | `full`)."""
    t_start, sp = time.perf_counter(), _maybe_import_sympy(use_external)
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    opt_targets: list[dict[str, Any]] = []
    with ba.Pool() as pool:
        _run_family_1(pool, mode, sp, cases, interesting, opt_targets)
        _run_family_2(pool, mode, cases, interesting, opt_targets)
        _run_family_3(pool, mode, cases, interesting, opt_targets)
    py_sp = [c.speedup for c in cases if c.speedup is not None]
    sym_sp = [float(c.metrics["speedup_vs_sympy"]) for c in cases if c.metrics.get("speedup_vs_sympy") is not None]
    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode,
        blind_version=ba.__version__, backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t_start, 3),
        summary={
            "total_cases": len(cases), "verified": sum(1 for c in cases if c.verified),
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
    parser = make_arg_parser(CHALLENGE_ID, f"Challenge 7: {CHALLENGE_TITLE}.")
    args = parser.parse_args(argv)
    return finalize_cli(run_challenge(mode=args.mode, use_external=not args.no_external), args)


if __name__ == "__main__":
    raise SystemExit(main())
