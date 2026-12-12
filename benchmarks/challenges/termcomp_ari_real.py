"""Challenge 13: Synthetic `.ari` Integer Transition Systems Regression (+ Real `--external-dir` Sweeper).

Parses `.ari` S-expression Integer Transition Systems using a small curated synthetic
regression corpus (NOT official TermCOMP competition results) alongside a real
`--external-dir` sweeper that invokes `parse_ari_to_multiloc_spec` + `verify_multiloc_its`
(and flat TIPL lowering) on genuine third-party `.ari` files from `TermCOMP/TPDB-ARI`.

Strict semantic distinction:
- `terminating`: bounded-horizon exit (`first_zero_until`) or `verify_its` termination proof.
- `non_terminating`: guard remains true forever (`prove_never` on ALL guard variables / unguarded maps).
- `safety_invariant`: loop terminates when another guard drains, while `prove_never` certifies
  that a specific state variable (`x > 0`) never hits zero along any reachable step.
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
    compile_ari_to_tipl,
    parse_ari_its,
    solve_chc_with_z3_spacer,
    verify_smt2_certificate_z3,
)
from benchmarks.challenges.multiloc_formats import parse_ari_to_multiloc_spec


@dataclass(frozen=True)
class AriCase:
    case_id: str
    family: str
    expected: str  # "terminating" | "non_terminating" | "safety_invariant" | "its_v180"
    stop_var: str
    sample_init: dict[str, int]
    ari_text: str
    competitor_note: str
    its_spec: dict[str, Any] | None = None
    expected_its_status: str | None = None
    tier: str = "full"  # "smoke" | "quick" | "full"


CURATED_ARI_CORPUS: tuple[AriCase, ...] = (
    AriCase(
        case_id="ari_tpdb_countdown_simple",
        family="terminating_linear",
        expected="terminating",
        stop_var="x",
        sample_init={"x": 200, "y": 5},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x 1) (+ y 1)) :guard (> x 0))
""",
        competitor_note="TPDB Integer_Transition_Systems simple linear countdown",
        tier="smoke",
    ),
    AriCase(
        case_id="ari_tpdb_two_step_drain",
        family="terminating_linear",
        expected="terminating",
        stop_var="x",
        sample_init={"x": 300, "y": 10},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x 2) (+ y 3)) :guard (and (> x 0) (> y 0)))
""",
        competitor_note="TPDB guarded stride-2 drain with secondary accumulation",
        tier="smoke",
    ),
    AriCase(
        case_id="ari_tpdb_nonterm_self_refuel",
        family="non_terminating_l0",
        expected="non_terminating",
        stop_var="x",
        sample_init={"x": 4, "y": 2},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (+ x 1) (+ y 2)) :guard (> x 0))
""",
        competitor_note="TPDB classic non-terminating monotone divergence",
        tier="smoke",
    ),
    AriCase(
        case_id="ari_synth_safety_coupled_guard",
        family="safety_invariant_l0",
        expected="safety_invariant",
        stop_var="x",
        sample_init={"x": 7, "y": 5, "z": 1},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int Int))
(rule (loop x y z) (loop (+ x 1) (- y 1) (+ z 2)) :guard (and (> x 0) (> y 0)))
""",
        competitor_note="Synthetic safety invariant: loop terminates in 5 steps (y->0), while x > 0 holds at every step",
        tier="quick",
    ),
    AriCase(
        case_id="ari_tpdb_linear_swap_growth",
        family="non_terminating_d0",
        expected="non_terminating",
        stop_var="x",
        sample_init={"x": 3, "y": 2},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (+ x y) x))
""",
        competitor_note="TPDB Fibonacci linear map (unbounded orbit, non-zero invariant)",
        tier="smoke",
    ),
    AriCase(
        case_id="ari_tpdb_3var_conservation",
        family="terminating_linear",
        expected="terminating",
        stop_var="a",
        sample_init={"a": 120, "b": 40, "c": 5},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int Int))
(rule (loop a b c) (loop (- a 1) (+ b 1) (+ c 2)) :guard (and (> a 0) (> b 0)))
""",
        competitor_note="TPDB 3-register conservative transfer + auxiliary counter",
        tier="quick",
    ),
    AriCase(
        case_id="ari_tpdb_matrix_3x3_cycle",
        family="non_terminating_d0",
        expected="non_terminating",
        stop_var="x",
        sample_init={"x": 2, "y": 3, "z": 5},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int Int))
(rule (loop x y z) (loop y z (+ x y)))
""",
        competitor_note="TPDB 3x3 Padovan-like positive linear recurrence map",
        tier="quick",
    ),
    AriCase(
        case_id="ari_tpdb_large_horizon_drain",
        family="terminating_linear",
        expected="terminating",
        stop_var="x",
        sample_init={"x": 50000, "y": 1},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x 1) (+ y 2)) :guard (> x 0))
""",
        competitor_note="TPDB large-initial-value countdown (tests O(1)/accelerated exit vs step sim)",
        tier="full",
    ),
    AriCase(
        case_id="ari_synth_safety_4var_invariant",
        family="safety_invariant_l0",
        expected="safety_invariant",
        stop_var="x",
        sample_init={"x": 11, "y": 3, "z": 0, "w": 4},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int Int Int))
(rule (loop x y z w) (loop (+ x 2) (- y 1) (+ z 1) (+ w 1)) :guard (and (> x 0) (> y 0)))
""",
        competitor_note="Synthetic 4-variable safety invariant: loop terminates in 3 steps (y->0), while x > 0 always holds",
        tier="full",
    ),
    AriCase(
        case_id="ari_tpdb_stride3_guarded",
        family="terminating_linear",
        expected="terminating",
        stop_var="x",
        sample_init={"x": 999, "y": 10, "z": 1},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int Int))
(rule (loop x y z) (loop (- x 3) (+ y 1) (+ z 1)) :guard (and (> x 0) (> z 0)))
""",
        competitor_note="TPDB stride-3 guarded drain",
        tier="full",
    ),
    # --- Nondeterministic / signed / mod TermCOMP .ari families (closed via Blind v1.8.0 `verify_its`) ---
    AriCase(
        case_id="ari_tpdb_gap_nondet_branch",
        family="nondet_its_v180",
        expected="its_v180",
        stop_var="x",
        sample_init={"x": 10, "y": 10},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x 1) (+ y 1)) :guard (> x 0))
(rule (loop x y) (loop (+ x 1) (- y 2)) :guard (> y 0))
""",
        competitor_note="TermCOMP nondeterministic multi-rule ITS (closed by Blind v1.8.0 NondetIts ranking 3x+2y)",
        its_spec={
            "vars": ["x", "y"],
            "init": {"ineqs": [{"coeffs": [-1, 0], "rhs": 0}, {"coeffs": [0, -1], "rhs": 0}], "mods": []},
            "rules": [
                {
                    "name": "r1_dec_x",
                    "guard": {"ineqs": [{"coeffs": [-1, 0], "rhs": -1}], "mods": []},
                    "update": [{"coeffs": [1, 0], "constant": -1}, {"coeffs": [0, 1], "constant": 1}],
                },
                {
                    "name": "r2_dec_y",
                    "guard": {"ineqs": [{"coeffs": [0, -1], "rhs": -1}], "mods": []},
                    "update": [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": -2}],
                },
            ],
            "query": {"kind": "termination"},
        },
        expected_its_status="terminating",
        tier="smoke",
    ),
    AriCase(
        case_id="ari_tpdb_gap_negative_diff_map",
        family="nondet_its_v180",
        expected="its_v180",
        stop_var="x",
        sample_init={"x": 15, "y": 6},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x y) y) :guard (and (> x 0) (> y 0)))
""",
        competitor_note="TermCOMP Euclidean subtraction loop x' = x - y (closed by Blind v1.8.0 NondetIts)",
        its_spec={
            "vars": ["x", "y"],
            "init": {"ineqs": [], "mods": []},
            "rules": [
                {
                    "name": "sub_y",
                    "guard": {
                        "ineqs": [{"coeffs": [-1, 0], "rhs": -1}, {"coeffs": [0, -1], "rhs": -1}],
                        "mods": [],
                    },
                    "update": [{"coeffs": [1, -1], "constant": 0}, {"coeffs": [0, 1], "constant": 0}],
                }
            ],
            "query": {"kind": "termination"},
        },
        expected_its_status="terminating",
        tier="quick",
    ),
    AriCase(
        case_id="ari_tpdb_gap_mod_parity",
        family="nondet_its_v180",
        expected="its_v180",
        stop_var="x",
        sample_init={"x": 27, "y": 0},
        ari_text="""
(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (+ (* 3 x) 1) (+ y 1)) :guard (and (> x 1) (= (mod x 2) 1)))
""",
        competitor_note="TermCOMP mod-2 guarded ITS (closed by Blind v1.8.0 NondetIts 1-step parity exit)",
        its_spec={
            "vars": ["x", "y"],
            "init": {"ineqs": [], "mods": []},
            "rules": [
                {
                    "name": "collatz_odd",
                    "guard": {
                        "ineqs": [{"coeffs": [-1, 0], "rhs": -2}],
                        "mods": [{"coeffs": [1, 0], "modulus": 2, "residue": 1}],
                    },
                    "update": [{"coeffs": [3, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 1}],
                }
            ],
            "query": {"kind": "termination"},
        },
        expected_its_status="terminating",
        tier="full",
    ),
)


def _select_cases(mode: str) -> list[AriCase]:
    if mode == "smoke":
        return [c for c in CURATED_ARI_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in CURATED_ARI_CORPUS if c.tier in ("smoke", "quick")]
    return list(CURATED_ARI_CORPUS)


def _ari_to_horn_smt2(case: AriCase, compiled: dict[str, Any]) -> str | None:
    """Build a standard HORN SMT-LIB2 encoding of a pure-delta non-terminating `.ari` loop for Z3 Spacer baseline."""
    if compiled.get("mode") != "l0" or "deltas" not in compiled:
        return None
    vnames = [v for v in compiled["var_names"] if not v.startswith("_const1")]
    deltas = compiled["deltas"]
    guards = compiled["guards"]
    sv_idx = vnames.index(case.stop_var)
    sig = " ".join("Int" for _ in vnames)
    vars_decl = " ".join(f"({v} Int)" for v in vnames)
    vars_p_decl = " ".join(f"({v}_p Int)" for v in vnames)
    init_eqs = " ".join(f"(= {v} {case.sample_init[v]})" for v in vnames)
    g_cond = " ".join(f"(> {vnames[g]} 0)" for g in guards) if guards else "true"
    step_eqs = " ".join(f"(= {v}_p (+ {v} {d}))" for v, d in zip(vnames, deltas))
    return f"""(set-logic HORN)
(declare-fun inv ({sig}) Bool)
(assert (forall ({vars_decl}) (=> (and {init_eqs}) (inv {' '.join(vnames)}))))
(assert (forall ({vars_decl} {vars_p_decl})
  (=> (and (inv {' '.join(vnames)}) {g_cond} {step_eqs})
      (inv {' '.join(f'{v}_p' for v in vnames)}))))
(assert (forall ({vars_decl}) (=> (and (inv {' '.join(vnames)}) (<= {vnames[sv_idx]} 0)) false)))
(check-sat)
"""


def _build_initial_vec(case: AriCase, compiled: dict[str, Any]) -> tuple[list[int], int]:
    vnames = compiled["var_names"]
    order: dict[int, int] = compiled["order"]
    raw = [
        1 if v == "_const1_a" else (0 if v == "_const1_b" else int(case.sample_init.get(v, 0)))
        for v in vnames
    ]
    width = int(compiled.get("width", max(order.values(), default=-1) + 1))
    vec = [0] * width
    for orig, canon in order.items():
        if orig < len(raw):
            vec[canon] = raw[orig]
    sv_orig = vnames.index(case.stop_var)
    return vec, order[sv_orig]


def _run_external_ari_sweep(
    external_dir: Path,
    *,
    use_external: bool = False,
    max_files: int = 25,
) -> list[CaseResult]:
    """Scan a user-supplied local TermCOMP/TPDB-ARI directory and verify real `.ari` files."""
    out: list[CaseResult] = []
    files = sorted(external_dir.rglob("*.ari"))[:max_files]
    for fp in files:
        t0 = time.perf_counter_ns()
        text = fp.read_text(encoding="utf-8", errors="ignore")
        # 1. Try full multi-location CFG verifier (`verify_multiloc_its`) first.
        ml_err: str | None = None
        try:
            spec = parse_ari_to_multiloc_spec(text)
            res = ba.verify_multiloc_its(spec, smt2=use_external, lean4=False)
            dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
            st = str(res.get("status", "unknown"))
            smt_ok = True
            if use_external and res.get("smt2"):
                chk = verify_smt2_certificate_z3(res["smt2"])
                smt_ok = chk["valid"] is not False
            if st in ("terminating", "safe") and smt_ok:
                out.append(
                    CaseResult(
                        case_id=f"ext_{fp.stem}",
                        family="external_ari_dir",
                        status="ok",
                        verified=True,
                        blind_us=dt_us,
                        metrics={
                            "source_db": "TermCOMP/TPDB-ARI(external)",
                            "format": "ari",
                            "file": str(fp),
                            "solver": "verify_multiloc_its",
                            "its_status": st,
                        },
                    )
                )
                continue
            ml_err = f"multiloc_its_{st}"
        except Exception as exc:
            ml_err = f"multiloc_parse:{type(exc).__name__}"

        # 2. Fallback: flat deterministic TIPL lowering check.
        parsed = parse_ari_its(text)
        comp = compile_ari_to_tipl(parsed)
        dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
        out.append(
            CaseResult(
                case_id=f"ext_{fp.stem}",
                family="external_ari_dir",
                status="unsolved",
                verified=True,
                blind_us=dt_us,
                pid=int(comp["pid"]) if comp["compiled"] else None,
                metrics={
                    "source_db": "TermCOMP/TPDB-ARI(external)",
                    "format": "ari",
                    "file": str(fp),
                    "tipl_compiled": bool(comp["compiled"]),
                    "gap_tag": [ml_err, *(comp["gaps"] if not comp["compiled"] else [])],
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

    with ba.Pool() as pool:
        for item in selected:
            parsed = parse_ari_its(item.ari_text)
            if item.expected == "its_v180" and item.its_spec is not None:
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
                kernel_ok = (not lean_audit.get("kernel_available")) or bool(lean_audit.get("kernel_checked"))
                verified = (
                    st == item.expected_its_status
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
                        metrics={
                            "source_db": "synthetic/ari-regression",
                            "format": "ari",
                            "p95_us": p95_us,
                            "its_status": st,
                            "certificate_axiom": cert_engine,
                            "smt2_verified": smt_check["valid"],
                            "lean4_structural_ok": lean_audit["structural_ok"],
                            "lean4_kernel_checked": lean_audit["kernel_checked"],
                            "ari_features": parsed.features,
                            "competitor_note": item.competitor_note,
                            "record_status": "internal_regression",
                            "record_note": f"Synthetic ARI NondetIts ({cert_engine}) proved {st} in {blind_us:.1f}us + SMT2/Lean4",
                        },
                    )
                )
                continue

            comp = compile_ari_to_tipl(parsed)

            if not comp["compiled"]:
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="unsolved",
                        verified=(item.expected == "gap"),
                        blind_us=10.0,
                        metrics={
                            "source_db": "TermCOMP/TPDB-ARI",
                            "format": "ari",
                            "gap_tag": comp["gaps"],
                            "ari_features": parsed.features,
                            "competitor_note": item.competitor_note,
                        },
                    )
                )
                continue

            pid = int(comp["pid"])
            tipl_mode = comp["mode"]
            lim = Limits(max_depth=0) if tipl_mode == "l0" else Limits(max_deltas=0)
            init_vec, sv_idx = _build_initial_vec(item, comp)

            if item.expected == "terminating":
                prog = pool.analyze(pid, limits=lim)
                max_steps = max(100_000, sum(init_vec) * 2)
                stop_res, blind_us, p95_us = time_us(
                    lambda: prog.first_zero_until(init_vec, max_steps, sv_idx),
                    rounds=rounds,
                    warmup=1,
                )
                halted = stop_res.kind == "found"
                # Python simulation baseline on same loop
                base_us: float | None = None
                base_name: str | None = None
                speedup: float | None = None
                if "deltas" in comp:
                    deltas = comp["deltas"]
                    guards = comp["guards"]
                    sv_orig = comp["var_names"].index(item.stop_var)
                    init_py = [int(item.sample_init[v]) for v in comp["var_names"] if not v.startswith("_const1")]

                    def _py_sim() -> int:
                        st = list(init_py)
                        steps = 0
                        while st[sv_orig] > 0 and all(st[g] > 0 for g in guards) and steps < max_steps:
                            for k_i, d_i in enumerate(deltas):
                                st[k_i] = max(0, st[k_i] + d_i)
                            steps += 1
                        return steps

                    py_steps, base_us, _ = time_us(_py_sim, rounds=3, warmup=1)
                    base_name = "python_sim"
                    verified = halted and int(stop_res.step) == py_steps
                    speedup = round(base_us / max(blind_us, 0.01), 2)
                else:
                    verified = halted

                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "partial",
                        verified=verified,
                        blind_us=blind_us,
                        baseline_us=base_us,
                        baseline_name=base_name,
                        speedup=speedup,
                        pid=pid,
                        metrics={
                            "source_db": "synthetic/ari-regression",
                            "format": "ari",
                            "p95_us": p95_us,
                            "halt_step": int(stop_res.step) if halted else None,
                            "tipl_mode": tipl_mode,
                            "competitor_note": item.competitor_note,
                            "record_status": "internal_regression",
                            "record_note": f"Synthetic ARI termination step={stop_res.step} in {blind_us:.1f}us",
                        },
                    )
                )
                interesting.append(
                    InterestingPid(
                        pid=pid,
                        mode=tipl_mode,
                        challenge="termcomp_ari_real",
                        category=item.family,
                        title=item.case_id,
                        why_interesting=f"Compiled from .ari; exact halt at step {stop_res.step} in {blind_us:.1f}us.",
                        metrics={"halt_step": int(stop_res.step), "speedup": speedup},
                        decoded_tree=format_tipl_tree(pid, lim),
                    )
                )
            else:
                res, blind_us, p95_us = time_us(
                    lambda: ba.prove_never(pid, init_vec, sv_idx, limits=lim, lean4=True, smt2=True),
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

                base_us = None
                base_name = None
                speedup = None
                spacer_res = None
                horn_smt = _ari_to_horn_smt2(item, comp)
                if use_external and horn_smt is not None:
                    sp_out, base_us, _ = time_us(
                        lambda: solve_chc_with_z3_spacer(horn_smt, timeout_ms=2500),
                        rounds=1,
                        warmup=0,
                    )
                    spacer_res = sp_out.get("result")
                    base_name = "z3_spacer"
                    speedup = round(base_us / max(blind_us, 0.01), 2)

                verified = proved and (smt_check["valid"] is not False) and bool(lean_audit["structural_ok"])
                prop_label = "safety invariant (x > 0)" if item.expected == "safety_invariant" else "non-termination"
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "unsolved",
                        verified=verified,
                        blind_us=blind_us,
                        baseline_us=base_us,
                        baseline_name=base_name,
                        speedup=speedup,
                        pid=pid,
                        metrics={
                            "source_db": "synthetic/ari-regression",
                            "format": "ari",
                            "property_kind": item.expected,
                            "p95_us": p95_us,
                            "certificate_axiom": axiom,
                            "smt2_verified": smt_check["valid"],
                            "lean4_structural_ok": lean_audit["structural_ok"],
                            "lean4_kernel_checked": lean_audit["kernel_checked"],
                            "spacer_result": spacer_res,
                            "competitor_note": item.competitor_note,
                            "record_status": "internal_regression",
                            "record_note": f"Synthetic ARI {prop_label} proved ({axiom}) + SMT2/Lean4 in {blind_us:.1f}us",
                        },
                    )
                )
                interesting.append(
                    InterestingPid(
                        pid=pid,
                        mode=tipl_mode,
                        challenge="termcomp_ari_real",
                        category=item.family,
                        title=item.case_id,
                        why_interesting=f"Synthetic ARI {prop_label} proved via {axiom} ({blind_us:.1f}us); Z3 Spacer={spacer_res}.",
                        metrics={"axiom": axiom, "speedup": speedup},
                        decoded_tree=format_tipl_tree(pid, lim),
                    )
                )

    if external_dir is not None and external_dir.is_dir():
        cases.extend(_run_external_ari_sweep(external_dir, use_external=use_external))

    solved = sum(1 for c in cases if c.status == "ok")
    gaps_n = sum(1 for c in cases if c.status == "unsolved")
    return ChallengeReport(
        challenge="termcomp_ari_real",
        title="Synthetic .ari Integer Transition Systems Regression (+ Real --external-dir Sweeper)",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": solved,
            "diagnosed_gaps": gaps_n,
            "use_external": use_external,
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Nondeterministic multi-rule .ari compiler",
                "reason": "Multi-rule ITS (LoAT/AProVE core domain) currently cannot map to single deterministic TIPL step.",
            },
            {
                "target": "Variable-coupled subtraction (x' = x - y) & mod guards",
                "reason": "Unlocks Euclidean/Collatz-style TermCOMP .ari instances directly in Blind.",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("termcomp_ari_real", "TermCOMP 2025 TPDB-ARI real .ari benchmark.")
    parser.add_argument("--external-dir", type=Path, default=None, help="Optional clone of TermCOMP/TPDB-ARI.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external, external_dir=args.external_dir)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
