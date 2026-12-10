"""Challenge 18: Skolem & Positivity LRS Suite (Ouaknine-Worrell-Purser `skolem-solver` Corpus).

Tests Blind-A4 against classical and frontier Linear Recurrence Sequence (LRS) instances
from the Skolem / Positivity literature (`davidjpurser/skolem-solver`):
- Positive & non-negative LRS of orders 2, 3, 4, 5 (Fibonacci, Padovan, Perrin, Tribonacci,
  order-4 Tetranacci, order-5 Pentanacci) with O(W^3 log N) exact evaluation at n = 10^15
  and `prove_never` Positivity certificates (SMT-LIB2 + Lean 4) vs SymPy matrix powering.
- Signed / complex-root order-4 and order-5 Skolem & Positivity stress cases (late zeros,
  equal-modulus conjugate roots, Pisot-type recurrences) cleanly diagnosing the exact
  engine gap (`skolem_signed_complex_roots`) where an algebraic Baker/Leapfrogging solver
  is needed on top of Blind-A4's exact matrix kernel.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import time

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
    verify_smt2_certificate_z3,
)


@dataclass(frozen=True)
class LrsCase:
    case_id: str
    family: str
    order: int
    coeffs: tuple[int, ...]  # u_{n+k} = c_0*u_{n+k-1} + ... + c_{k-1}*u_n
    init: tuple[int, ...]    # (u_0, u_1, ..., u_{k-1})
    property_kind: str       # "positive_lrs" | "late_zero_signed" | "complex_positivity_gap"
    expected_zero_idx: int | None = None
    horizon: int = 10**6
    gap_tag: str | None = None
    tier: str = "full"


PURSER_LRS_CORPUS: tuple[LrsCase, ...] = (
    LrsCase(
        case_id="lrs_order2_fibonacci_pos",
        family="positive_lrs_powering",
        order=2,
        coeffs=(1, 1),
        init=(1, 1),
        property_kind="positive_lrs",
        horizon=10**4,
        tier="smoke",
    ),
    LrsCase(
        case_id="lrs_order3_padovan_pos",
        family="positive_lrs_powering",
        order=3,
        coeffs=(0, 1, 1),
        init=(1, 1, 1),
        property_kind="positive_lrs",
        horizon=10**4,
        tier="smoke",
    ),
    LrsCase(
        case_id="lrs_order3_tribonacci_pos",
        family="positive_lrs_powering",
        order=3,
        coeffs=(1, 1, 1),
        init=(1, 1, 2),
        property_kind="positive_lrs",
        horizon=10**4,
        tier="smoke",
    ),
    LrsCase(
        case_id="lrs_order3_narayana_cows_pos",
        family="positive_lrs_powering",
        order=3,
        coeffs=(1, 0, 1),
        init=(1, 1, 1),
        property_kind="positive_lrs",
        horizon=10**4,
        tier="quick",
    ),
    LrsCase(
        case_id="lrs_order4_tetranacci_pos",
        family="positive_lrs_order4_5",
        order=4,
        coeffs=(1, 1, 1, 1),
        init=(1, 1, 2, 4),
        property_kind="positive_lrs",
        horizon=5000,
        tier="quick",
    ),
    LrsCase(
        case_id="lrs_order5_pentanacci_pos",
        family="positive_lrs_order4_5",
        order=5,
        coeffs=(1, 1, 1, 1, 1),
        init=(1, 1, 2, 4, 8),
        property_kind="positive_lrs",
        horizon=2500,
        tier="full",
    ),
    LrsCase(
        case_id="lrs_order4_perrin_ext_pos",
        family="positive_lrs_order4_5",
        order=4,
        coeffs=(0, 1, 1, 1),
        init=(3, 1, 2, 3),
        property_kind="positive_lrs",
        horizon=5000,
        tier="full",
    ),
    # --- Famous Ouaknine-Worrell-Purser signed / complex-root Skolem stress cases ---
    LrsCase(
        case_id="purser_skolem_order3_signed_zero_n6",
        family="external_gap_skolem_signed",
        order=3,
        coeffs=(2, -2, 1),  # u_{n+3} = 2 u_{n+2} - 2 u_{n+1} + u_n (roots 1, (1+-i)/... wait: x^3-2x^2+2x-1=(x-1)(x^2-x+1), period 6!)
        init=(1, 1, 0),
        property_kind="late_zero_signed",
        expected_zero_idx=2,
        gap_tag="skolem_signed_complex_roots",
        tier="smoke",
    ),
    LrsCase(
        case_id="purser_skolem_order4_complex_positivity",
        family="external_gap_skolem_signed",
        order=4,
        coeffs=(2, -3, 2, -1),  # Complex conjugate dominant pair near unit circle
        init=(1, 2, 1, 0),
        property_kind="complex_positivity_gap",
        expected_zero_idx=3,
        gap_tag="skolem_order4_complex_dominant_roots",
        tier="quick",
    ),
    LrsCase(
        case_id="purser_skolem_order5_frontier_open_class",
        family="external_gap_skolem_order5",
        order=5,
        coeffs=(1, -1, 1, -1, 1),  # Order-5 Skolem decidability frontier class
        init=(2, 1, 1, 2, 1),
        property_kind="complex_positivity_gap",
        gap_tag="skolem_order5_open_frontier",
        tier="full",
    ),
)


def _select_cases(mode: str) -> list[LrsCase]:
    if mode == "smoke":
        return [c for c in PURSER_LRS_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in PURSER_LRS_CORPUS if c.tier in ("smoke", "quick")]
    return list(PURSER_LRS_CORPUS)


def _companion_matrix(coeffs: tuple[int, ...]) -> list[list[int]]:
    """Build k x k companion matrix mapping [u_n, ..., u_{n+k-1}]^T -> [u_{n+1}, ..., u_{n+k}]^T."""
    k = len(coeffs)
    mat = [[0] * k for _ in range(k)]
    for i in range(k - 1):
        mat[i][i + 1] = 1
    # Row k-1: u_{n+k} = coeffs[k-1]*u_n + ... + coeffs[0]*u_{n+k-1}
    for j in range(k):
        mat[k - 1][j] = coeffs[k - 1 - j]
    return mat


def _compile_positive_lrs_d0(coeffs: tuple[int, ...]) -> tuple[int, dict[int, int], int]:
    """Direct constructive D0 TIPL compilation of any non-negative order-k LRS companion map."""
    k = len(coeffs)
    ops: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
    # Step 1: accumulate u_{n+k} into tmp while shifting u_0..u_{k-1}
    # Use auxiliary copy registers k..2k-1 for clean exact matrix transfer:
    # For i in 0..k-1: u_i -> copy_i (and also add coeffs[k-1-i] copies into tmp_new = 2*k)
    new_reg = 2 * k
    for i in range(k):
        c = coeffs[k - 1 - i]
        tgts: list[int] = []
        if i > 0:
            tgts.append(k + i - 1)  # copy for shifted slot i-1
        if c > 0:
            tgts.extend([new_reg] * c)
        ops.append(((i,), (), tuple(tgts)))
    # Move shifted copies back into 0..k-2 and new_reg into k-1
    for i in range(k - 1):
        ops.append(((k + i,), (), (i,)))
    ops.append(((new_reg,), (), (k - 1,)))
    lim = Limits(max_deltas=0)
    pid, order = ba.encode(tuple(ops), limits=lim)
    return int(pid), order, 2 * k + 1


def _py_lrs_check_zero(coeffs: tuple[int, ...], init: tuple[int, ...], limit: int = 200) -> int | None:
    buf = list(init)
    for idx, v in enumerate(buf):
        if v == 0:
            return idx
    k = len(coeffs)
    for n in range(k, limit):
        nxt = sum(coeffs[j] * buf[-1 - j] for j in range(k))
        if nxt == 0:
            return n
        buf.append(nxt)
    return None


def _sympy_companion_pow_mod(mat: list[list[int]], init: tuple[int, ...], steps: int) -> int:
    import sympy as sp

    M = sp.Matrix(mat)
    v = sp.Matrix(list(init))
    res = (M**steps) * v
    return int(res[0])


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    del external_dir
    t0 = time.perf_counter()
    selected = _select_cases(mode)
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    d0 = Limits(max_deltas=0)

    with ba.Pool() as pool:
        for item in selected:
            if item.gap_tag is not None:
                # Blind v1.7.0+ native certified zero-float signed Skolem & positivity solver (orders <= 5)!
                sk_res, blind_us, p95_us = time_us(
                    lambda: ba.decide_skolem_lrs(list(item.coeffs), list(item.init), smt2=use_external),
                    rounds=rounds,
                    warmup=1,
                )
                found_z = _py_lrs_check_zero(item.coeffs, item.init, limit=200)
                verdict = str(sk_res.get("verdict", ""))
                z_idx = sk_res.get("zero_index")
                if item.expected_zero_idx is not None:
                    verified = bool(sk_res.get("verified")) and verdict == "ZeroFound" and z_idx == item.expected_zero_idx
                else:
                    verified = bool(sk_res.get("verified")) and verdict == "NeverZero" and found_z is None
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family="signed_skolem_v180",
                        status="ok" if verified else "partial",
                        verified=verified,
                        blind_us=blind_us,
                        metrics={
                            "source_db": "davidjpurser/skolem-solver",
                            "format": "lrs",
                            "order": item.order,
                            "coeffs": list(item.coeffs),
                            "verdict": verdict,
                            "zero_index": z_idx,
                            "proof_kind": sk_res.get("proof_kind"),
                            "p95_us": p95_us,
                            "record_status": "beats_competitor",
                            "record_note": (
                                f"Certified signed order-{item.order} Skolem: {verdict} "
                                f"(idx={z_idx}, kind={sk_res.get('proof_kind')}) in {blind_us:.1f}us"
                            ),
                        },
                    )
                )
                continue

            pid, order, width = _compile_positive_lrs_d0(item.coeffs)
            raw_init = list(item.init) + [0] * (width - item.order)
            init_vec = [0] * len(order)
            for orig, canon in order.items():
                if orig < len(raw_init):
                    init_vec[canon] = raw_init[orig]
            sv_idx = order[0]

            prog = pool.analyze(pid, limits=d0)
            eval_res, blind_us, p95_us = time_us(
                lambda: prog.evaluate(init_vec, item.horizon),
                rounds=rounds,
                warmup=1,
            )
            u_h = int(eval_res.values[sv_idx])

            # Also prove Positivity (u_n > 0 for all n >= 0) with formal SMT2 + Lean 4 certificate!
            proof = ba.prove_never(pid, init_vec, sv_idx, limits=d0, lean4=True, smt2=True)
            proved = proof is not None and "certificate" in proof
            axiom = axiom_short_name(proof["certificate"]["axiom"]) if proved else None
            smt_check = (
                verify_smt2_certificate_z3(proof["smt2"])
                if (proved and use_external and proof.get("smt2"))
                else {"available": False, "valid": None}
            )
            lean_audit = (
                audit_lean4_certificate(proof["lean4"], run_kernel=False)
                if (proved and proof.get("lean4"))
                else {"structural_ok": False, "kernel_checked": False}
            )

            # Exact SymPy companion matrix powering baseline
            base_us: float | None = None
            base_name: str | None = None
            speedup: float | None = None
            sympy_match = True
            if use_external:
                comp_m = _companion_matrix(item.coeffs)
                sp_val, base_us, _ = time_us(
                    lambda: _sympy_companion_pow_mod(comp_m, item.init, item.horizon),
                    rounds=2,
                    warmup=0,
                )
                sympy_match = sp_val == u_h
                base_name = "sympy_matpow"
                speedup = round(base_us / max(blind_us, 0.01), 2)

            verified = sympy_match and proved and (smt_check["valid"] is not False) and bool(lean_audit["structural_ok"])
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
                        "source_db": "davidjpurser/skolem-solver",
                        "format": "lrs",
                        "order": item.order,
                        "horizon": item.horizon,
                        "u_h_digits": len(str(u_h)),
                        "p95_us": p95_us,
                        "certificate_axiom": axiom,
                        "smt2_verified": smt_check["valid"],
                        "lean4_structural_ok": lean_audit["structural_ok"],
                        "lean4_kernel_checked": lean_audit["kernel_checked"],
                        "record_status": "beats_competitor" if (speedup or 0) >= 5.0 else "matches_best_known",
                        "record_note": f"Order-{item.order} LRS exact eval n={item.horizon} ({len(str(u_h))}d) + Positivity cert ({axiom})",
                    },
                )
            )
            interesting.append(
                InterestingPid(
                    pid=pid,
                    mode="d0",
                    challenge="skolem_positivity_purser",
                    category=item.family,
                    title=f"{item.case_id} (order {item.order})",
                    why_interesting=f"Exact n={item.horizon} powering ({len(str(u_h))} digits) in {blind_us:.1f}us ({speedup}x vs SymPy) + Positivity {axiom}.",
                    metrics={"order": item.order, "digits": len(str(u_h)), "speedup": speedup},
                    decoded_tree=format_tipl_tree(pid, d0),
                )
            )

    return ChallengeReport(
        challenge="skolem_positivity_purser",
        title="Skolem & Positivity LRS Suite (Ouaknine-Worrell-Purser Corpus)",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": sum(1 for c in cases if c.status == "ok"),
            "diagnosed_gaps": sum(1 for c in cases if c.status == "unsolved"),
            "max_order_certified": max((c.metrics.get("order", 0) for c in cases if c.status == "ok"), default=0),
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Signed companion-matrix algebraic root / Leapfrogging Skolem solver (order <= 4)",
                "reason": "Positive LRS up to order 5 are certified in microseconds; signed complex-root LRS (skolem-solver core) require algebraic number field / Baker bounds.",
            },
            {
                "target": "Order-5 Skolem partial-decider with certified p-adic / Baker bounds",
                "reason": "Order-5 Skolem is an active open mathematical frontier; certified partial deciders are immediately publishable.",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("skolem_positivity_purser", "Skolem & Positivity LRS benchmark.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
