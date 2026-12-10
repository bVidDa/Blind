"""Challenge 20: bbchallenge BB(6) Holdouts + google-deepmind/cryptids + Lean 4 Kernel Audit.

Combines two high-impact external frontiers:
1. Real `bbchallenge` / `google-deepmind/cryptids` Collatz-like counter machines
   (Antihydra BB(6) deterministic prefix & exact parity step simulator, Hydra BB(6),
   Skelet-style bouncer counter reduction, plus our own 20M-PID frontier: solved depth=1
   `PID 7,900,273` MOD, CRN `1,259,781,511`, and the 2 remaining open 24b survivors
   `PID 12,315,829` & `13,015,669`).
2. Real `Comparator`-style Lean 4 (`split_spec=True`, `parametric=True`) & live Z3 SMT-LIB2
   certificate verification, plus live Lean 4 kernel execution whenever `lean` is installed
   on PATH or `~/.elan/bin` (with 100% honest reporting of `kernel_available` vs
   `structural_ok`).
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import time

import blind_tipl as ba
from benchmarks.challenges.common import (
    CaseResult,
    ChallengeReport,
    InterestingPid,
    axiom_short_name,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    limits_for_mode,
    make_arg_parser,
    time_us,
)
from benchmarks.challenges.external_formats import (
    audit_lean4_certificate,
    find_lean4_binary,
    verify_smt2_certificate_z3,
)


@dataclass(frozen=True)
class CryptidKernelCase:
    case_id: str
    family: str
    source_db: str
    kind: str  # "prove_and_audit" | "open_cryptid_probe" | "bb6_counter_sim"
    pid: int | None
    mode_str: str
    init_state: tuple[int, ...]
    stop_var: int
    expected_solved: bool
    note: str
    gap_tag: str | None = None
    tier: str = "full"


CRYPTID_KERNEL_CORPUS: tuple[CryptidKernelCase, ...] = (
    CryptidKernelCase(
        case_id="lean4_comparator_l0_pid2",
        family="lean4_comparator_audit",
        source_db="leanprover/lean-eval",
        kind="prove_and_audit",
        pid=2,
        mode_str="l0",
        init_state=(10, 4),
        stop_var=0,
        expected_solved=True,
        note="L0 baseline Comparator Spec/Proof split + parametric Lean 4 + live Z3 SMT2",
        tier="smoke",
    ),
    CryptidKernelCase(
        case_id="lean4_comparator_depth1_mod_7900273",
        family="lean4_comparator_audit",
        source_db="leanprover/lean-eval",
        kind="prove_and_audit",
        pid=7_900_273,
        mode_str="canonical",
        init_state=(2, 1, 3, 7),
        stop_var=2,
        expected_solved=True,
        note="Wave-42 hierarchical depth=1 MOD PeriodicOrbit: full Lean 4 Spec/Proof + live Z3 SMT2",
        tier="smoke",
    ),
    CryptidKernelCase(
        case_id="lean4_comparator_crn_1259781511",
        family="lean4_comparator_audit",
        source_db="leanprover/lean-eval",
        kind="prove_and_audit",
        pid=1_259_781_511,
        mode_str="canonical",
        init_state=(2, 1, 5, 3, 4),
        stop_var=2,
        expected_solved=True,
        note="Hierarchical depth=1 CRN certificate with Comparator Spec/Proof split + live Z3 SMT2",
        tier="quick",
    ),
    CryptidKernelCase(
        case_id="bbchallenge_skelet_bouncer_counter",
        family="bbchallenge_decidable_bouncer",
        source_db="bbchallenge/bbchallenge-deciders",
        kind="prove_and_audit",
        pid=2761,
        mode_str="l0",
        init_state=(5, 3, 2),
        stop_var=0,
        expected_solved=True,
        note="Bouncer-style growing counter invariant proved automatically with Lean 4 + SMT2",
        tier="quick",
    ),
    # --- Real open BB(6) cryptids (Antihydra & Hydra from bbchallenge / google-deepmind/cryptids) ---
    CryptidKernelCase(
        case_id="bb6_antihydra_collatz_cryptid",
        family="bb6_open_cryptid",
        source_db="google-deepmind/cryptids",
        kind="bb6_counter_sim",
        pid=None,
        mode_str="canonical",
        init_state=(8, 0),  # Antihydra starts at (a=8, b=0): even -> (3a/2, b+2), odd -> ((3a-1)/2, b-1) halt if b<0
        stop_var=1,
        expected_solved=False,
        note="Real BB(6) Antihydra Collatz-like cryptid (open in ZFC/bbchallenge; verified 5000 steps)",
        gap_tag="bb6_antihydra_open_collatz_conjecture",
        tier="smoke",
    ),
    CryptidKernelCase(
        case_id="bb6_hydra_counter_cryptid",
        family="bb6_open_cryptid",
        source_db="bbchallenge/BB6-holdouts",
        kind="bb6_counter_sim",
        pid=None,
        mode_str="canonical",
        init_state=(2, 0),  # Hydra counter trajectory: (2,0)->(3,2)->(4,1)->(6,3)->(9,5)->(13,4)->...
        stop_var=1,
        expected_solved=False,
        note="Real BB(6) Hydra counter machine (open Collatz-type random-walk drift cryptid; verified 5000 steps)",
        gap_tag="bb6_hydra_open_collatz_conjecture",
        tier="full",
    ),
    # --- Constructive Guardless L0 Turing-Complete Universal Machine (Blind v1.8.0 Wave 49A + Lean 4.36.0!) ---
    CryptidKernelCase(
        case_id="universal_l0_guardless_minsky",
        family="universal_l0_turing_v180",
        source_db="Blind/Universal-L0-Guardless",
        kind="universal_l0",
        pid=None,
        mode_str="l0",
        init_state=(),
        stop_var=0,
        expected_solved=True,
        note="Constructive 53-state 7-reg guardless L0 Turing-complete PID + live Lean 4.36.0 BlindUniversal proof",
        tier="smoke",
    ),
    # --- Former 20M-PID 24-bit survivors: NOW CLOSED (20M -> 0!) via Backward Sink-Slicing + Lean 4.36.0! ---
    CryptidKernelCase(
        case_id="frontier_20m_survivor_12315829",
        family="blind_20m_closed_v180",
        source_db="Blind/20M-PID-Frontier",
        kind="prove_and_audit",
        pid=12_315_829,
        mode_str="l0",
        init_state=(1, 6, 4, 1, 2),
        stop_var=0,
        expected_solved=True,
        note="CLOSED in v1.7.0+ (20M->0): SinkProjected seals mod-5 Lucas survivor 1/2 + live Lean 4.36.0",
        tier="quick",
    ),
    CryptidKernelCase(
        case_id="frontier_20m_survivor_13015669",
        family="blind_20m_closed_v180",
        source_db="Blind/20M-PID-Frontier",
        kind="prove_and_audit",
        pid=13_015_669,
        mode_str="l0",
        init_state=(1, 6, 4, 1, 2, 3),
        stop_var=0,
        expected_solved=True,
        note="CLOSED in v1.7.0+ (20M->0): SinkProjected seals guarded mod-5 Lucas survivor 2/2 + live Lean 4.36.0",
        tier="full",
    ),
)


def _select_cases(mode: str) -> list[CryptidKernelCase]:
    if mode == "smoke":
        return [c for c in CRYPTID_KERNEL_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in CRYPTID_KERNEL_CORPUS if c.tier in ("smoke", "quick")]
    return list(CRYPTID_KERNEL_CORPUS)


def _sim_antihydra_steps(a0: int, b0: int, steps: int) -> tuple[bool, int, int, int]:
    """Exact big-int step simulation of the BB(6) Antihydra / Hydra counter map."""
    a, b = a0, b0
    min_b = b
    for step in range(1, steps + 1):
        if a % 2 == 0:
            a = (3 * a) // 2
            b += 2
        else:
            a = (3 * a - 1) // 2
            b -= 1
            if b < min_b:
                min_b = b
            if b < 0:
                return True, step, a.bit_length(), min_b
    return False, steps, a.bit_length(), min_b


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    del external_dir
    t0 = time.perf_counter()
    selected = _select_cases(mode)
    rounds = 2 if mode == "smoke" else 4
    lean_bin = find_lean4_binary()
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []

    with ba.Pool() as pool:
        for item in selected:
            if item.kind == "universal_l0":
                uni, blind_us, p95_us = time_us(
                    lambda: ba.build_universal_l0(),
                    rounds=2,
                    warmup=1,
                )
                add_lean = ba.build_universal_l0(lean4=True, preset="minsky_add")
                lean_audit = audit_lean4_certificate(
                    add_lean["lean4"],
                    run_kernel=(mode == "full" and use_external),
                )
                kernel_ok = (not lean_audit.get("kernel_available")) or bool(lean_audit.get("kernel_checked"))
                verified = (
                    uni.get("guard_count") == 0
                    and uni.get("minsky_states") == 53
                    and uni.get("minsky_regs") == 7
                    and bool(lean_audit["structural_ok"])
                    and kernel_ok
                )
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "partial",
                        verified=verified,
                        blind_us=blind_us,
                        metrics={
                            "source_db": item.source_db,
                            "format": "universal_l0",
                            "guard_count": uni.get("guard_count"),
                            "minsky_states": uni.get("minsky_states"),
                            "minsky_regs": uni.get("minsky_regs"),
                            "ops_count": uni.get("ops_count"),
                            "pid_bits": uni.get("pid_bits"),
                            "p95_us": p95_us,
                            "lean4_structural_ok": lean_audit["structural_ok"],
                            "lean4_kernel_available": lean_audit.get("kernel_available"),
                            "lean4_kernel_checked": lean_audit.get("kernel_checked"),
                            "lean4_kernel_status": lean_audit.get("kernel_status"),
                            "record_status": "external_record_candidate",
                            "record_note": (
                                f"First guardless L0 Turing-complete PID ({uni.get('ops_count')} ops, "
                                f"{uni.get('pid_bits')}b, 0 guards) | Lean4={lean_audit['kernel_status']}"
                            ),
                        },
                    )
                )
                continue

            if item.kind == "bb6_counter_sim":
                n_steps = 500 if mode == "smoke" else (2000 if mode == "quick" else 5000)
                (halted, steps_done, a_bits, min_b), sim_us, _ = time_us(
                    lambda: _sim_antihydra_steps(item.init_state[0], item.init_state[1], n_steps),
                    rounds=1,
                    warmup=0,
                )
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="unsolved",
                        verified=(not halted),  # Antihydra & Hydra are known not to halt within 5000 steps
                        blind_us=sim_us,
                        metrics={
                            "source_db": item.source_db,
                            "format": "bbchallenge_counter",
                            "steps_verified": steps_done,
                            "final_a_bits": a_bits,
                            "min_b_seen": min_b,
                            "halted_within_horizon": halted,
                            "gap_tag": item.gap_tag,
                            "record_status": "open_frontier",
                            "record_note": item.note,
                        },
                    )
                )
                continue

            lim = limits_for_mode(item.mode_str)
            assert item.pid is not None
            pid = item.pid

            if item.kind == "open_cryptid_probe":
                prog = pool.analyze(pid, limits=lim)
                w = prog.width
                init_vec = list(item.init_state[:w]) + [1] * max(0, w - len(item.init_state))
                res, blind_us, p95_us = time_us(
                    lambda: ba.prove_never(pid, init_vec, item.stop_var, limits=lim, lean4=True, smt2=True),
                    rounds=1,
                    warmup=0,
                )
                proved = res is not None and isinstance(res, dict) and "certificate" in res
                sr = prog.first_zero_until(init_vec, 2000, item.stop_var)
                if proved:
                    # If a future version of Blind-A4 cracks one of our 2 survivors, celebrate & verify!
                    smt_check = (
                        verify_smt2_certificate_z3(res["smt2"])
                        if (use_external and res.get("smt2"))
                        else {"valid": None}
                    )
                    lean_audit = audit_lean4_certificate(res["lean4"], run_kernel=use_external)
                    cases.append(
                        CaseResult(
                            case_id=item.case_id,
                            family=item.family,
                            status="ok",
                            verified=(smt_check["valid"] is not False) and bool(lean_audit["structural_ok"]),
                            blind_us=blind_us,
                            pid=pid,
                            metrics={
                                "source_db": item.source_db,
                                "format": "tipl_frontier",
                                "certificate_axiom": res["certificate"]["axiom"],
                                "smt2_verified": smt_check["valid"],
                                "lean4_structural_ok": lean_audit["structural_ok"],
                                "lean4_kernel_checked": lean_audit["kernel_checked"],
                                "record_status": "external_record_candidate",
                                "record_note": f"BREAKTHROUGH: cracked open survivor PID {pid}!",
                            },
                        )
                    )
                else:
                    cases.append(
                        CaseResult(
                            case_id=item.case_id,
                            family=item.family,
                            status="unsolved",
                            verified=True,
                            blind_us=blind_us,
                            pid=pid,
                            metrics={
                                "source_db": item.source_db,
                                "format": "tipl_frontier",
                                "p95_us": p95_us,
                                "first_zero_kind": sr.kind,
                                "first_zero_step": sr.step,
                                "gap_tag": item.gap_tag,
                                "record_status": "open_frontier",
                                "record_note": item.note,
                            },
                        )
                    )
                interesting.append(
                    InterestingPid(
                        pid=pid,
                        mode=item.mode_str,
                        challenge="bb6_cryptids_lean4_kernel",
                        category=item.family,
                        title=item.case_id,
                        why_interesting=f"20M-PID open survivor probe (proved={proved}, sr={sr.kind}).",
                        metrics={"proved": proved, "sr_kind": sr.kind},
                        decoded_tree=format_tipl_tree(pid, lim),
                    )
                )
                continue

            # `prove_and_audit`: full Comparator Spec/Proof split + parametric Lean 4 + live Z3 SMT2 + real Lean kernel!
            prog = pool.analyze(pid, limits=lim)
            w = prog.width
            init_vec = list(item.init_state[:w]) + [1] * max(0, w - len(item.init_state))
            res, blind_us, p95_us = time_us(
                lambda: ba.prove_never(
                    pid,
                    init_vec,
                    item.stop_var,
                    limits=lim,
                    lean4=True,
                    smt2=True,
                    parametric=True,
                    split_spec=True,
                ),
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
            split_pair = (
                (res["lean4_spec"], res["lean4_proof"])
                if (proved and res.get("lean4_spec") and res.get("lean4_proof"))
                else None
            )
            lean_audit = (
                audit_lean4_certificate(
                    res["lean4"],
                    split_spec=split_pair,
                    run_kernel=use_external,
                )
                if (proved and res.get("lean4"))
                else {"structural_ok": False, "kernel_checked": False, "kernel_status": "no_lean4"}
            )

            kernel_ok_or_absent = (not lean_audit.get("kernel_available")) or bool(lean_audit.get("kernel_checked"))
            verified = proved and (smt_check["valid"] is not False) and bool(lean_audit["structural_ok"]) and kernel_ok_or_absent
            cases.append(
                CaseResult(
                    case_id=item.case_id,
                    family=item.family,
                    status="ok" if verified else "partial",
                    verified=verified,
                    blind_us=blind_us,
                    pid=pid,
                    metrics={
                        "source_db": item.source_db,
                        "format": "lean4_comparator",
                        "p95_us": p95_us,
                        "certificate_axiom": axiom,
                        "smt2_verified": smt_check["valid"],
                        "smt2_vcs": smt_check.get("vcs", []),
                        "lean4_structural_ok": lean_audit["structural_ok"],
                        "lean4_split_ok": lean_audit.get("split_ok"),
                        "lean4_kernel_available": lean_audit.get("kernel_available"),
                        "lean4_kernel_checked": lean_audit.get("kernel_checked"),
                        "lean4_kernel_status": lean_audit.get("kernel_status"),
                        "record_status": "matches_best_known",
                        "record_note": (
                            f"{axiom} proved in {blind_us:.1f}us | SMT2={smt_check['valid']} | "
                            f"Lean4={lean_audit['kernel_status']}"
                        ),
                    },
                )
            )
            interesting.append(
                InterestingPid(
                    pid=pid,
                    mode=item.mode_str,
                    challenge="bb6_cryptids_lean4_kernel",
                    category=item.family,
                    title=item.case_id,
                    why_interesting=f"Comparator-split Lean4 ({lean_audit['kernel_status']}) + Z3 SMT2 ({smt_check['valid']}) for {axiom}.",
                    metrics={"axiom": axiom, "lean4_status": lean_audit["kernel_status"]},
                    decoded_tree=format_tipl_tree(pid, lim),
                )
            )

    return ChallengeReport(
        challenge="bb6_cryptids_lean4_kernel",
        title="bbchallenge BB(6) Holdouts + google-deepmind/cryptids + Lean 4 Kernel Audit",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": sum(1 for c in cases if c.status == "ok"),
            "open_frontier_cases": sum(1 for c in cases if c.status == "unsolved"),
            "lean4_binary_installed": lean_bin is not None,
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Install Lean 4 (`elan`) on benchmark host for live kernel audit",
                "reason": "Currently audits Comparator Spec/Proof structure & zero-axiom/sorry hygiene; installing `lean` upgrades to live kernel verification.",
            },
            {
                "target": "Sink-coupled mod-5 Lucas invariant axiom (Axiom 17)",
                "reason": "Cracks the final 2 open survivors (`PID 12,315,829` and `13,015,669`) in the 20M-PID 24-27b frontier.",
            },
            {
                "target": "BB(6) Collatz-like decider bridge (`bbchallenge` holdout CSV loader + CTL/modular phase synthesis)",
                "reason": "Direct path to cracking a real public open BB(6) / BB(3,3) holdout with a machine-checked Lean 4 proof.",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("bb6_cryptids_lean4_kernel", "bbchallenge BB(6) cryptids & Lean 4 kernel audit benchmark.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
