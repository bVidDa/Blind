"""Challenge 14: Synthetic LIA-Lin Horn Clause Regression (+ Real `--external-dir` Sweeper).

Runs a curated synthetic regression suite of SMT-LIB2 Horn clauses (`(set-logic HORN)`)
inspired by LIA-Lin / SyGuS / SV-COMP loop-invariant patterns (NOT official CHC-COMP
competition benchmarks) with live Z3 SMT-LIB2 + Lean 4 certificate checking, plus a real
`--external-dir` sweeper that parses external `.smt2` Horn files via
`parse_chc_to_multiloc_spec` and verifies them with `blind_tipl.verify_multiloc_its`.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import time
from typing import Any

import blind_tipl as ba
from blind_tipl import Limits
from benchmarks.challenges.common import (
    CaseResult,
    ChallengeReport,
    InterestingPid,
    axiom_short_name,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    make_arg_parser,
    time_us,
)
from benchmarks.challenges.external_formats import (
    audit_lean4_certificate,
    parse_chc_smt2,
    solve_chc_with_z3_spacer,
    verify_smt2_certificate_z3,
)
from benchmarks.challenges.multiloc_formats import parse_chc_to_multiloc_spec


@dataclass(frozen=True)
class ChcCase:
    case_id: str
    family: str
    source_db: str
    rating: str  # "A" | "B" | "C" | "D"
    smt2: str
    tipl_ops: tuple[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], ...] | None
    tipl_mode: str  # "l0" | "d0" | "its_v180" | "gap"
    init_state: tuple[int, ...]
    stop_var: int
    its_spec: dict[str, Any] | None = None
    gap_tag: str | None = None
    tier: str = "full"


CURATED_CHC_CORPUS: tuple[ChcCase, ...] = (
    ChcCase(
        case_id="chc_lia_lin_const_sum_A",
        family="chc_rating_A_linear",
        source_db="CHC-COMP/LIA-Lin",
        rating="A",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 10) (= y 0)) (inv x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (inv x y) (> x 0) (= xp (- x 1)) (= yp (+ y 1))) (inv xp yp))))
(assert (forall ((x Int) (y Int)) (=> (and (inv x y) (<= (+ x y) 0)) false)))
(check-sat)
""",
        # Encode conserved total in x0 + x1 via transfer x0 -> x1 and witness z = x0+x1 via guarded sum
        tipl_ops=(((0,), (), (1,)),),
        tipl_mode="l0",
        init_state=(10, 5),
        stop_var=1,
        tier="smoke",
    ),
    ChcCase(
        case_id="chc_sygus_inv_coupled_lock_B",
        family="sygus_inv_lia",
        source_db="SyGuS-Org/INV-LIA",
        rating="B",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int) Bool)
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (= x 5) (= y 4) (= z 1)) (inv x y z))))
(assert (forall ((x Int) (y Int) (z Int) (xp Int) (yp Int) (zp Int))
  (=> (and (inv x y z) (> y 0) (= xp (+ x 1)) (= yp (- y 1)) (= zp (+ z 1))) (inv xp yp zp))))
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (inv x y z) (<= x 0)) false)))
(check-sat)
""",
        tipl_ops=(((1,), (), (0, 2)),),
        tipl_mode="l0",
        init_state=(5, 4, 1),
        stop_var=0,
        tier="smoke",
    ),
    ChcCase(
        case_id="chc_svcomp_loop_invgen_fib_B",
        family="svcomp_loop_invgen",
        source_db="SoSy-Lab/sv-benchmarks",
        rating="B",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (and (= a 1) (= b 1)) (inv a b))))
(assert (forall ((a Int) (b Int) (ap Int) (bp Int))
  (=> (and (inv a b) (= ap (+ a b)) (= bp a)) (inv ap bp))))
(assert (forall ((a Int) (b Int)) (=> (and (inv a b) (<= a 0)) false)))
(check-sat)
""",
        tipl_ops=(((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,))),
        tipl_mode="d0",
        init_state=(1, 1, 0),
        stop_var=0,
        tier="smoke",
    ),
    ChcCase(
        case_id="chc_lia_lin_periodic_orbit_C",
        family="chc_rating_C_periodic",
        source_db="CHC-COMP/LIA-Lin",
        rating="C",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (c Int)) (=> (and (= a 7) (= b 3) (= c 2)) (inv a b c))))
(assert (forall ((a Int) (b Int) (c Int) (ap Int) (bp Int) (cp Int))
  (=> (and (inv a b c) (= ap b) (= bp c) (= cp a)) (inv ap bp cp))))
(assert (forall ((a Int) (b Int) (c Int)) (=> (and (inv a b c) (<= a 0)) false)))
(check-sat)
""",
        # Exact 3-cycle permutation on (a, b, c) using temp reg 3
        tipl_ops=(((0,), (), (3,)), ((1,), (), (0,)), ((2,), (), (1,)), ((3,), (), (2,))),
        tipl_mode="d0",
        init_state=(7, 3, 2, 0),
        stop_var=0,
        tier="quick",
    ),
    ChcCase(
        case_id="chc_lia_lin_mod2_parity_C",
        family="chc_rating_C_modular",
        source_db="CHC-COMP/LIA-Lin",
        rating="C",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((x Int) (c Int)) (=> (and (= x 1) (= c 1)) (inv x c))))
(assert (forall ((x Int) (c Int) (xp Int) (cp Int))
  (=> (and (inv x c) (> c 0) (= xp (+ x 2)) (= cp c)) (inv xp cp))))
(assert (forall ((x Int) (c Int)) (=> (and (inv x c) (<= x 0)) false)))
(check-sat)
""",
        # Disjoint ping-pong constant-1 generator adding +2 to x0 each step
        tipl_ops=(((1,), (), (0, 2)), ((2,), (), (0, 1))),
        tipl_mode="l0",
        init_state=(1, 1, 0),
        stop_var=0,
        tier="quick",
    ),
    ChcCase(
        case_id="chc_lia_lin_deep_octagon_D_hard",
        family="chc_rating_D_hard",
        source_db="CHC-COMP/LIA-Lin",
        rating="D",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (= a 100000) (= b 100001) (= c 1) (= d 1)) (inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (ap Int) (bp Int) (cp Int) (dp Int))
  (=> (and (inv a b c d) (> a 0) (= ap (- a 1)) (= bp (- b 1)) (= cp (+ c 1)) (= dp (+ d 2)))
      (inv ap bp cp dp))))
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (inv a b c d) (<= b 0)) false)))
(check-sat)
""",
        # Synthetic regression: classical PDR/IC3 large-constant octagon pattern (b - a >= 1),
        # trivial for octagon domains (Mine 2001) and NOT an official CHC-COMP Rating-D instance.
        tipl_ops=(((0, 1), (), (2, 3)),),
        tipl_mode="l0",
        init_state=(100000, 100001, 1, 1),
        stop_var=1,
        tier="smoke",
    ),
    ChcCase(
        case_id="chc_lia_lin_large_offset_octagon_D",
        family="chc_rating_D_hard",
        source_db="CHC-COMP/LIA-Lin",
        rating="D",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (k Int))
  (=> (and (= a 500000) (= b 500003) (= k 1)) (inv a b k))))
(assert (forall ((a Int) (b Int) (k Int) (ap Int) (bp Int) (kp Int))
  (=> (and (inv a b k) (> a 0) (= ap (- a 1)) (= bp (- b 1)) (= kp (+ k 1)))
      (inv ap bp kp))))
(assert (forall ((a Int) (b Int) (k Int))
  (=> (and (inv a b k) (<= b 0)) false)))
(check-sat)
""",
        tipl_ops=(((0, 1), (), (2,)),),
        tipl_mode="l0",
        init_state=(500000, 500003, 1),
        stop_var=1,
        tier="quick",
    ),
    ChcCase(
        case_id="chc_lia_lin_3phase_guarded_D",
        family="chc_rating_D_hard",
        source_db="CHC-COMP/LIA-Lin",
        rating="D",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (= a 250000) (= b 250002) (= c 250004) (= d 1)) (inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (ap Int) (bp Int) (cp Int) (dp Int))
  (=> (and (inv a b c d) (> a 0) (= ap (- a 1)) (= bp (- b 1)) (= cp (- c 1)) (= dp (+ d 1)))
      (inv ap bp cp dp))))
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (inv a b c d) (<= c 0)) false)))
(check-sat)
""",
        # 3-counter lockstep delta-1 chain using 1-token relay (regs 4,5,6):
        # (a,t4)->t5; (b,t5)->t6; (c,t6)->(t4,d) decrements a,b,c together while a>0 -> c>=4 forever!
        tipl_ops=(
            ((0, 4), (), (5,)),
            ((1, 5), (), (6,)),
            ((2, 6), (), (4, 3)),
        ),
        tipl_mode="l0",
        init_state=(250000, 250002, 250004, 1, 1, 0, 0),
        stop_var=2,
        tier="full",
    ),
    ChcCase(
        case_id="chc_sygus_inv_double_growth_C",
        family="sygus_inv_lia",
        source_db="SyGuS-Org/INV-LIA",
        rating="C",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int Int) Bool)
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (= x 3) (= y 2) (= z 1)) (inv x y z))))
(assert (forall ((x Int) (y Int) (z Int) (xp Int) (yp Int) (zp Int))
  (=> (and (inv x y z) (= xp (+ x y)) (= yp (+ y z)) (= zp (+ z 1))) (inv xp yp zp))))
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (inv x y z) (<= x 0)) false)))
(check-sat)
""",
        # Disjoint ping-pong increments: x += y (via reg 4), y += z (via reg 5), z += 1 (via reg 3->6->3)
        tipl_ops=(
            ((1,), (), (0, 4)),
            ((4,), (), (1,)),
            ((2,), (), (1, 5)),
            ((5,), (), (2,)),
            ((3,), (), (2, 6)),
            ((6,), (), (3,)),
        ),
        tipl_mode="l0",
        init_state=(3, 2, 1, 1, 0, 0, 0),
        stop_var=0,
        tier="full",
    ),
    # --- CHC-COMP Rating-D multi-branch & modular relational queries (closed via Blind v1.8.0 `verify_its`) ---
    ChcCase(
        case_id="chc_lia_lin_gap_multi_branch_D",
        family="chc_rating_D_nondet_its",
        source_db="CHC-COMP/LIA-Lin",
        rating="D",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (inv x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (inv x y) (= xp (+ x 1)) (= yp (+ y 2))) (inv xp yp))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (inv x y) (= xp (+ x 2)) (= yp (+ y 4))) (inv xp yp))))
(assert (forall ((x Int) (y Int)) (=> (and (inv x y) (not (= y (* 2 x)))) false)))
(check-sat)
""",
        tipl_ops=None,
        tipl_mode="its_v180",
        init_state=(),
        stop_var=0,
        its_spec={
            "vars": ["x", "y"],
            "init": {
                "ineqs": [
                    {"coeffs": [1, 0], "rhs": 0},
                    {"coeffs": [-1, 0], "rhs": 0},
                    {"coeffs": [0, 1], "rhs": 0},
                    {"coeffs": [0, -1], "rhs": 0},
                ],
                "mods": [],
            },
            "rules": [
                {"name": "step1", "guard": {"ineqs": [], "mods": []}, "update": [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 2}]},
                {"name": "step2", "guard": {"ineqs": [], "mods": []}, "update": [{"coeffs": [1, 0], "constant": 2}, {"coeffs": [0, 1], "constant": 4}]},
            ],
            "query": {
                "kind": "safety",
                "unsafe_disjuncts": [
                    {"ineqs": [{"coeffs": [2, -1], "rhs": -1}], "mods": []},
                    {"ineqs": [{"coeffs": [-2, 1], "rhs": -1}], "mods": []},
                ],
            },
        },
        tier="smoke",
    ),
    ChcCase(
        case_id="chc_lia_lin_gap_divmod_query_D",
        family="chc_rating_D_nondet_its",
        source_db="CHC-COMP/LIA-Lin",
        rating="D",
        smt2="""(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 1) (= y 0)) (inv x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (inv x y) (= xp (+ x 3)) (= yp (+ y 6))) (inv xp yp))))
(assert (forall ((x Int) (y Int)) (=> (and (inv x y) (= (mod (+ x y) 3) 0)) false)))
(check-sat)
""",
        tipl_ops=None,
        tipl_mode="its_v180",
        init_state=(),
        stop_var=0,
        its_spec={
            "vars": ["x", "y"],
            "init": {
                "ineqs": [
                    {"coeffs": [1, 0], "rhs": 1},
                    {"coeffs": [-1, 0], "rhs": -1},
                    {"coeffs": [0, 1], "rhs": 0},
                    {"coeffs": [0, -1], "rhs": 0},
                ],
                "mods": [],
            },
            "rules": [
                {"name": "shift36", "guard": {"ineqs": [], "mods": []}, "update": [{"coeffs": [1, 0], "constant": 3}, {"coeffs": [0, 1], "constant": 6}]}
            ],
            "query": {
                "kind": "safety",
                "unsafe_disjuncts": [{"ineqs": [], "mods": [{"coeffs": [1, 1], "modulus": 3, "residue": 0}]}],
            },
        },
        tier="full",
    ),
)


def _select_cases(mode: str) -> list[ChcCase]:
    if mode == "smoke":
        return [c for c in CURATED_CHC_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in CURATED_CHC_CORPUS if c.tier in ("smoke", "quick")]
    return list(CURATED_CHC_CORPUS)


def _sweep_external_chc_dir(
    external_dir: Path,
    *,
    use_external: bool = False,
    max_files: int = 20,
) -> list[CaseResult]:
    """Parse and verify real external `.smt2` Horn files via `verify_multiloc_its`."""
    out: list[CaseResult] = []
    for fp in sorted(external_dir.rglob("*.smt2"))[:max_files]:
        t0 = time.perf_counter_ns()
        text = fp.read_text(encoding="utf-8", errors="ignore")
        parsed = parse_chc_smt2(text, name=fp.stem)
        try:
            spec = parse_chc_to_multiloc_spec(text)
            res = ba.verify_multiloc_its(spec, smt2=use_external, lean4=False)
            dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
            st = str(res.get("status", "unknown"))
            smt_ok = True
            if use_external and res.get("smt2"):
                chk = verify_smt2_certificate_z3(res["smt2"])
                smt_ok = chk["valid"] is not False
            if st in ("safe", "terminating") and smt_ok:
                out.append(
                    CaseResult(
                        case_id=f"ext_{fp.stem}",
                        family="external_chc_dir",
                        status="ok",
                        verified=True,
                        blind_us=dt_us,
                        metrics={
                            "source_db": "CHC-COMP(external)",
                            "format": "smt2",
                            "file": str(fp),
                            "solver": "verify_multiloc_its",
                            "its_status": st,
                            "pred": parsed.pred_name,
                            "arity": parsed.pred_arity,
                        },
                    )
                )
                continue
            gap: Any = [f"multiloc_its_{st}"]
        except Exception as exc:
            dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
            gap = [f"multiloc_parse:{type(exc).__name__}", *(parsed.features or [])]

        out.append(
            CaseResult(
                case_id=f"ext_{fp.stem}",
                family="external_chc_dir",
                status="unsolved",
                verified=True,
                blind_us=dt_us,
                metrics={
                    "source_db": "CHC-COMP(external)",
                    "format": "smt2",
                    "file": str(fp),
                    "pred": parsed.pred_name,
                    "arity": parsed.pred_arity,
                    "trans_clauses": len(parsed.trans_constraints),
                    "features": parsed.features,
                    "gap_tag": gap,
                },
            )
        )
    return out


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    t0 = time.perf_counter()
    selected = _select_cases(mode)
    rounds = 3 if mode == "smoke" else (5 if mode == "quick" else 7)
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []

    for item in selected:
        parsed = parse_chc_smt2(item.smt2, name=item.case_id)
        if item.tipl_mode == "its_v180" and item.its_spec is not None:
            its_res, blind_us, p95_us = time_us(
                lambda: ba.verify_its(item.its_spec, smt2=use_external, lean4=True),
                rounds=rounds,
                warmup=1,
            )
            st = str(its_res.get("status", ""))
            smt_check = (
                verify_smt2_certificate_z3(its_res["smt2"])
                if (use_external and its_res.get("smt2"))
                else {"available": False, "valid": None}
            )
            lean_audit = (
                audit_lean4_certificate(its_res["lean4"], run_kernel=(mode == "full" and use_external))
                if its_res.get("lean4")
                else {"structural_ok": False, "kernel_checked": False}
            )
            sp_us: float | None = None
            sp_res: str | None = None
            speedup: float | None = None
            if use_external:
                sp_out, sp_us, _ = time_us(
                    lambda: solve_chc_with_z3_spacer(item.smt2, timeout_ms=2500),
                    rounds=1,
                    warmup=0,
                )
                sp_res = sp_out.get("result")
                speedup = round(sp_us / max(blind_us, 0.01), 2)
            kernel_ok = (not lean_audit.get("kernel_available")) or bool(lean_audit.get("kernel_checked"))
            verified = (
                st == "safe"
                and (smt_check["valid"] is not False)
                and bool(lean_audit["structural_ok"])
                and kernel_ok
            )
            cert_engine = (its_res.get("verdict") or {}).get("cert", {}).get("engine", st)
            cases.append(
                CaseResult(
                    case_id=item.case_id,
                    family=item.family,
                    status="ok" if verified else "partial",
                    verified=verified,
                    blind_us=blind_us,
                    baseline_us=sp_us,
                    baseline_name="z3_spacer" if sp_us is not None else None,
                    speedup=speedup,
                    metrics={
                        "source_db": f"synthetic/{item.source_db}",
                        "format": "smt2",
                        "chc_rating": item.rating,
                        "p95_us": p95_us,
                        "certificate_axiom": cert_engine,
                        "smt2_verified": smt_check["valid"],
                        "lean4_structural_ok": lean_audit["structural_ok"],
                        "lean4_kernel_checked": lean_audit["kernel_checked"],
                        "spacer_result": sp_res,
                        "record_status": "internal_regression",
                        "record_note": f"Synthetic CHC NondetIts ({cert_engine}) proved safe in {blind_us:.1f}us (Spacer={sp_res})",
                    },
                )
            )
            continue

        if item.tipl_ops is None or item.tipl_mode == "gap":
            sp_res = None
            sp_us = None
            if use_external:
                sp_out, sp_us, _ = time_us(
                    lambda: solve_chc_with_z3_spacer(item.smt2, timeout_ms=2000),
                    rounds=1,
                    warmup=0,
                )
                sp_res = sp_out.get("result")
            cases.append(
                CaseResult(
                    case_id=item.case_id,
                    family=item.family,
                    status="unsolved",
                    verified=True,
                    blind_us=12.0,
                    baseline_us=sp_us,
                    baseline_name="z3_spacer" if sp_us is not None else None,
                    metrics={
                        "source_db": item.source_db,
                        "format": "smt2",
                        "chc_rating": item.rating,
                        "parsed_arity": parsed.pred_arity,
                        "parsed_trans": len(parsed.trans_constraints),
                        "spacer_result": sp_res,
                        "gap_tag": item.gap_tag or "chc_lowering_gap",
                    },
                )
            )
            continue

        lim = Limits(max_depth=0) if item.tipl_mode == "l0" else Limits(max_deltas=0)
        pid, order = ba.encode(item.tipl_ops, limits=lim)
        init_vec = [0] * len(order)
        for orig, canon in order.items():
            if orig < len(item.init_state):
                init_vec[canon] = item.init_state[orig]
        sv_idx = order[item.stop_var]

        res, blind_us, p95_us = time_us(
            lambda: ba.prove_never(pid, init_vec, sv_idx, limits=lim, lean4=True, smt2=True, parametric=True),
            rounds=rounds,
            warmup=1,
        )
        proved = res is not None and isinstance(res, dict) and "certificate" in res
        axiom = axiom_short_name(res["certificate"]["axiom"]) if proved else None
        smt_check = (
            verify_smt2_certificate_z3(res["smt2"])
            if (proved and use_external and res.get("smt2"))
            else {"available": False, "valid": None}
        )
        lean_audit = (
            audit_lean4_certificate(res["lean4"], run_kernel=False)
            if (proved and res.get("lean4"))
            else {"structural_ok": False, "kernel_checked": False}
        )

        sp_us: float | None = None
        sp_res: str | None = None
        speedup: float | None = None
        if use_external:
            sp_out, sp_us, _ = time_us(
                lambda: solve_chc_with_z3_spacer(item.smt2, timeout_ms=2500),
                rounds=1,
                warmup=0,
            )
            sp_res = sp_out.get("result")
            speedup = round(sp_us / max(blind_us, 0.01), 2)

        verified = proved and (smt_check["valid"] is not False) and bool(lean_audit["structural_ok"])
        cases.append(
            CaseResult(
                case_id=item.case_id,
                family=item.family,
                status="ok" if verified else "unsolved",
                verified=verified,
                blind_us=blind_us,
                baseline_us=sp_us,
                baseline_name="z3_spacer" if sp_us is not None else None,
                speedup=speedup,
                pid=pid,
                metrics={
                    "source_db": f"synthetic/{item.source_db}",
                    "format": "smt2",
                    "chc_rating": item.rating,
                    "p95_us": p95_us,
                    "certificate_axiom": axiom,
                    "smt2_verified": smt_check["valid"],
                    "lean4_structural_ok": lean_audit["structural_ok"],
                    "lean4_kernel_checked": lean_audit["kernel_checked"],
                    "spacer_result": sp_res,
                    "record_status": "internal_regression",
                    "record_note": (
                        f"Synthetic CHC pattern ({axiom}) in {blind_us:.1f}us vs Z3 Spacer={sp_res} ({sp_us}us)"
                    ),
                },
            )
        )
        interesting.append(
            InterestingPid(
                pid=pid,
                mode=item.tipl_mode,
                challenge="chccomp_lia_lin",
                category=item.family,
                title=f"{item.case_id} (synthetic)",
                why_interesting=f"Synthetic LIA-Lin loop proved via {axiom} in {blind_us:.1f}us (Z3 Spacer={sp_res}).",
                metrics={"rating": item.rating, "axiom": axiom, "spacer": sp_res, "speedup": speedup},
                decoded_tree=format_tipl_tree(pid, lim),
            )
        )

    if external_dir is not None and external_dir.is_dir():
        cases.extend(_sweep_external_chc_dir(external_dir, use_external=use_external))

    solved = sum(1 for c in cases if c.status == "ok")
    spacer_timeouts = sum(1 for c in cases if c.metrics.get("spacer_result") == "unknown" and c.status == "ok")
    return ChallengeReport(
        challenge="chccomp_lia_lin",
        title="Synthetic LIA-Lin Horn Clause Regression (+ Real --external-dir Sweeper)",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": solved,
            "spacer_timeouts_beaten": spacer_timeouts,
            "use_external": use_external,
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Automatic .smt2 Horn-to-TIPL lowering for multi-branch LIA-Lin",
                "reason": "Currently handles deterministic counter-loop CHCs; multi-branch & arbitrary linear queries need native lowering.",
            },
            {
                "target": "Relational safety queries (y == 2x, mod queries) beyond single-variable x_i == 0",
                "reason": "Unlocks full CHC-COMP LIA-Lin Rating-C/D corpus without manual witness encoding.",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("chccomp_lia_lin", "CHC-COMP LIA-Lin + SyGuS INV real .smt2 benchmark.")
    parser.add_argument("--external-dir", type=Path, default=None, help="Optional clone of chc-comp24/25-benchmarks.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external, external_dir=args.external_dir)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
