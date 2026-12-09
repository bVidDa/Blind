"""Challenge 6 (`petri_pop_protocols`): Petri Nets (MCC), Population Protocols & CRNs.

Benchmarks Blind-A4 v1.5.0 on three canonical reaction-system families compiled to
L0 / Canonical TIPL PIDs via `ba.encode(..., limits=...)` (with exact `order` remapping):
1. `population_protocols`: Angluin / Esparza-Blondin Exact Majority (bulk & rate-paced
   up to `N = 10^18` agents), Pairwise Leader Election (`L >= 1` safety & excess halting),
   Threshold-k predicate, and 3-species Cyclic Dominance / Rock-Paper-Scissors CRNs.
2. `mcc_petri_nets`: MCC-style Producer-Consumer bounded buffer, 4-station Token Ring,
   3-Philosopher Dijkstra Footman mutual exclusion, and 2-stage Manufacturing Assembly
   Pipeline with exact integer place-invariant / token-conservation verification.
3. `chemical_reaction_networks`: Deterministic Michaelis-Menten enzymatic depletion at
   `10^18` molecules (flat L0 + hierarchical depth-1 `Call` batch CRN), reversible
   catalytic equilibrium, 3-species catalytic cycle, autocatalytic doubling (`X+F -> 2X`
   and `X -> 2X`), plus two genuine unproven multi-species CRN frontier specimens.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
for _p in (str(REPO_ROOT), str(REPO_ROOT / "python")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_a4 as ba  # noqa: E402
from blind_a4 import Call, Pool  # noqa: E402
from blind_a4.oracle import oracle_evaluate  # noqa: E402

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

try:
    import z3  # type: ignore[import-untyped]
except Exception:  # pragma: no cover - optional external baseline
    z3 = None

L0 = limits_for_mode("l0")
CANON = limits_for_mode("canonical")
HUGE_N = 10**18
HUGE_T = 10**20
Z3_TIMEOUT_MS = 500
InvariantSpec = tuple[str, tuple[tuple[int, int], ...]]


@dataclass(frozen=True)
class ProtocolCase:
    """Declarative specification for one Petri Net / Population Protocol / CRN case."""

    case_id: str
    family: str  # "population_protocols" | "mcc_petri_nets" | "chemical_reaction_networks"
    kind: str  # "terminating" | "never" | "frontier"
    min_mode: str  # "smoke" | "quick" | "full"
    tree: tuple[Any, ...]
    init: tuple[int, ...]
    sv: int
    horizon: int
    expected_step: int | None = None
    expected_axiom: str | tuple[str, ...] | None = None
    invariants: tuple[InvariantSpec, ...] = ()
    oracle_steps: int = 32
    z3_mode: str | None = None  # "farkas" | "bmc" | None
    limits_mode: str = "l0"  # "l0" | "canonical"
    note: str = ""


def _resolve_case(
    spec: ProtocolCase,
) -> tuple[int, tuple[int, ...], int, tuple[int, ...], tuple[Any, ...]]:
    """Compile `spec.tree` via `ba.encode` and remap `init` & `sv` using `order`."""
    lim = L0 if spec.limits_mode == "l0" else CANON
    pid, order = ba.encode(spec.tree, limits=lim)
    inv = {orig: idx for idx, orig in enumerate(order)}
    canon_init = tuple(spec.init[orig] for orig in order)
    return pid, canon_init, inv[spec.sv], tuple(order), ba.decode(pid, limits=lim)


def _axiom_name(res: dict[str, Any] | None) -> str | None:
    if res is None:
        return None
    ax = res["certificate"]["axiom"]
    if isinstance(ax, str):
        return ax
    if isinstance(ax, dict) and ax:
        return str(next(iter(ax.keys())))
    return type(ax).__name__


def _linear_val(state: tuple[int, ...] | list[int], terms: tuple[tuple[int, int], ...]) -> int:
    """Exact integer linear form `sum(weight * state[idx])` (zero floating point)."""
    return sum(weight * state[idx] for idx, weight in terms)


def _check_invariants_on_state(
    init: tuple[int, ...], state: tuple[int, ...] | list[int], invariants: tuple[InvariantSpec, ...]
) -> bool:
    return all(_linear_val(state, terms) == _linear_val(init, terms) for _, terms in invariants)


def _oracle_verify_invariants(
    tree: tuple[Any, ...],
    init: tuple[int, ...],
    sv: int,
    steps: int,
    invariants: tuple[InvariantSpec, ...],
) -> tuple[bool, int | None, bool]:
    """Step pure-Python `oracle_evaluate` and verify every integer conservation law at every step."""
    state = tuple(init)
    if state[sv] == 0:
        return True, 0, True
    for t in range(1, steps + 1):
        state, _, _, _ = oracle_evaluate(tree, state, steps=1)
        if invariants and not _check_invariants_on_state(init, state, invariants):
            return False, None, False
        if state[sv] == 0:
            return True, t, True
    return True, None, False


def _audit_lean4(lean4_src: str | None, sv: int) -> tuple[bool, dict[str, Any]]:
    """Audit Lean 4 export for zero `axiom`, zero `sorry`, and exact `theorem never_zero`."""
    if not isinstance(lean4_src, str) or not lean4_src:
        return False, {"lean4_ok": False, "lean4_lines": 0, "lean4_bytes": 0}
    lines = lean4_src.splitlines()
    code_text = "\n".join(ln.split("--", 1)[0] for ln in lines)
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
    has_thm = "theorem never_zero" in code_text and sig in code_text
    has_ns = "namespace BlindA4Cert" in code_text and "end BlindA4Cert" in code_text
    has_axiom = re.search(r"\baxiom\b", code_text) is not None
    has_sorry = re.search(r"\b(?:sorry|admit)\b", code_text) is not None
    ok = has_thm and has_ns and (not has_axiom) and (not has_sorry)
    return ok, {
        "lean4_ok": ok, "lean4_theorem": has_thm, "lean4_zero_axiom": not has_axiom,
        "lean4_zero_sorry": not has_sorry, "lean4_lines": len(lines), "lean4_bytes": len(lean4_src),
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
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            header.append(ln)
    if not blocks:
        return False, []
    hdr = "\n".join(header)
    statuses: list[str] = []
    for blk in blocks:
        sv = z3.Solver()
        sv.set("timeout", Z3_TIMEOUT_MS)
        sv.from_string(hdr + "\n" + blk)
        statuses.append(str(sv.check()))
    return all(st == "unsat" for st in statuses), statuses


def _reachable_ops(tree: tuple[Any, ...], width: int, init: tuple[int, ...]) -> list[Any]:
    """Exact monotone Boolean support closure over flat L0 TIPL transitions."""
    pos = [v > 0 for v in init] + [False] * max(0, width - len(init))
    active = [False] * len(tree)
    changed = True
    while changed:
        changed = False
        for idx, (srcs, guards, tgts) in enumerate(tree):
            if active[idx]:
                continue
            if all(pos[s] for s in srcs) and all(pos[g] for g in guards):
                active[idx] = True
                changed = True
                for t in tgts:
                    if not pos[t]:
                        pos[t] = True
    return [op for op, on in zip(tree, active) if on]


def _z3_farkas_check(
    tree: tuple[Any, ...], width: int, init: tuple[int, ...], sv: int, timeout_ms: int = Z3_TIMEOUT_MS
) -> tuple[str, float]:
    """Search for an integer Farkas separating hyperplane `y . delta >= 0, y . x0 > 0` in z3."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    ys = [z3.Int(f"y_{i}") for i in range(width)]
    solver.add(ys[sv] >= 1)
    for i in range(width):
        if i != sv:
            solver.add(ys[i] <= 0)
    solver.add(z3.Sum([ys[i] * init[i] for i in range(width)]) > 0)
    for srcs, _guards, tgts in _reachable_ops(tree, width, init):
        delta = [0] * width
        for s in srcs:
            delta[s] -= 1
        for t in tgts:
            delta[t] += 1
        terms = [ys[i] * delta[i] for i in range(width) if delta[i] != 0]
        if terms:
            solver.add(z3.Sum(terms) >= 0)
    return str(solver.check()), round((time.perf_counter_ns() - t0) / 1000.0, 2)


def _z3_bmc_first_zero(
    tree: tuple[Any, ...],
    width: int,
    init: tuple[int, ...],
    sv: int,
    max_steps: int,
    timeout_ms: int = Z3_TIMEOUT_MS,
) -> tuple[int | None, float]:
    """Exact step-by-step bounded model check in `z3.Solver()` for `x[sv] == 0`."""
    assert z3 is not None
    t0 = time.perf_counter_ns()
    if init[sv] == 0:
        return 0, round((time.perf_counter_ns() - t0) / 1000.0, 2)
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    cur = [z3.IntVal(v) for v in init]
    found: int | None = None
    for step in range(1, max_steps + 1):
        nxt = list(cur)
        for srcs, guards, tgts in tree:
            amt = (
                nxt[srcs[0]]
                if len(srcs) == 1
                else z3.If(nxt[srcs[0]] <= nxt[srcs[1]], nxt[srcs[0]], nxt[srcs[1]])
            )
            if guards:
                amt = z3.If(z3.And([nxt[g] > 0 for g in guards]), amt, z3.IntVal(0))
            for s in srcs:
                nxt[s] = nxt[s] - amt
            for t in tgts:
                nxt[t] = nxt[t] + amt
        st = [z3.Int(f"x_{step}_{i}") for i in range(width)]
        for i in range(width):
            solver.add(st[i] == nxt[i])
        cur = st
        solver.push()
        solver.add(cur[sv] == 0)
        res = solver.check()
        solver.pop()
        if res == z3.sat:
            found = step
            break
        if res == z3.unknown:
            break
    return found, round((time.perf_counter_ns() - t0) / 1000.0, 2)


def _build_corpus() -> list[ProtocolCase]:
    """Build the 32-case Challenge 6 corpus (`smoke`=11, `quick`=21, `full`=32)."""
    # Family 1: Population Protocols
    t_maj_bulk = (((0, 1), (), (2,)),)
    inv_maj_bulk = (("A-B", ((0, 1), (1, -1))), ("A+P", ((0, 1), (2, 1))), ("B+P", ((1, 1), (2, 1))))
    t_maj_paced = (((0, 2), (), (3,)), ((1, 3), (), (4,)), ((3,), (), (0, 2)), ((4,), (), (2, 5)))
    inv_maj_paced = (("A-B", ((0, 1), (1, -1))), ("A+P", ((0, 1), (5, 1))), ("rate", ((2, 1),)))
    t_leader_ref = (((0, 1), (), (3,)), ((0, 2), (), (4,)), ((4,), (), (2, 5)), ((3,), (), (0, 1)))
    inv_leader_ref = (("L+F", ((0, 1), (5, 1))), ("ref", ((1, 1),)), ("cap", ((2, 1),)))
    t_leader_ex = (((1, 2), (0,), (3,)), ((3,), (), (2, 4)))
    inv_leader_ex = (("L_win", ((0, 1),)), ("E+F", ((1, 1), (4, 1))), ("cap", ((2, 1),)))
    t_thresh = (((0, 2), (), (3,)), ((1, 3), (), (2, 4)), ((3,), (), (0, 2)))
    inv_thresh = (("A+met", ((0, 1), (4, 1))), ("T+met", ((1, 1), (4, 1))), ("rate", ((2, 1),)))
    t_rps_bulk = (
        ((0, 1), (), (3, 4)), ((3,), (), (1,)), ((4,), (), (1,)),
        ((1, 2), (), (3, 4)), ((3,), (), (2,)), ((4,), (), (2,)),
        ((2, 0), (), (3, 4)), ((3,), (), (0,)), ((4,), (), (0,)),
    )
    inv_rps_bulk = (("Pop_ABC", ((0, 1), (1, 1), (2, 1))),)
    t_rps_paced = (
        ((0, 3), (), (4,)), ((1, 4), (), (5,)), ((4,), (), (0, 3)), ((5,), (), (1, 6)), ((6,), (), (1, 3)),
        ((1, 3), (), (4,)), ((2, 4), (), (5,)), ((4,), (), (1, 3)), ((5,), (), (2, 6)), ((6,), (), (2, 3)),
        ((2, 3), (), (4,)), ((0, 4), (), (5,)), ((4,), (), (2, 3)), ((5,), (), (0, 6)), ((6,), (), (0, 3)),
    )
    inv_rps_paced = (("Pop_ABC", ((0, 1), (1, 1), (2, 1))), ("rate", ((3, 1),)))

    # Family 2: MCC Petri Nets
    t_pc_fin = (((0, 1), (), (2,)), ((2, 3), (), (4,)), ((4,), (), (1, 6)), ((6,), (), (3, 5)))
    inv_pc_fin = (("Buf_cap", ((1, 1), (2, 1))), ("Tasks", ((0, 1), (2, 1), (5, 1))), ("C", ((3, 1),)))
    t_pc_loop = (((0, 2), (), (1,)), ((1,), (), (0, 3)), ((4, 3), (), (5,)), ((5,), (), (4, 2)))
    inv_pc_loop = (("Buf_cap", ((2, 1), (3, 1))), ("Prod", ((0, 1), (1, 1))), ("Cons", ((4, 1), (5, 1))))
    t_ring4 = (((0,), (), (4,)), ((3,), (), (0,)), ((2,), (), (3,)), ((1,), (), (2,)), ((4,), (), (1,)))
    inv_ring4 = (("Ring_tok", ((0, 1), (1, 1), (2, 1), (3, 1))),)
    t_phil3 = (
        ((3,), (), (0, 7)), ((4,), (), (1, 8)), ((5,), (), (2, 9)),
        ((1, 7), (6,), (4,)), ((2, 8), (6,), (5,)), ((0, 9), (6,), (3,)),
    )
    inv_phil3 = (
        ("P0", ((0, 1), (3, 1))), ("P1", ((1, 1), (4, 1))), ("P2", ((2, 1), (5, 1))),
        ("Mutex_eat", ((3, 1), (4, 1), (5, 1))), ("Footman", ((6, 1),)),
    )
    t_mfg2 = (
        ((0, 2), (), (6,)), ((6,), (), (3, 2)),
        ((3, 4), (), (7,)), ((1, 7), (), (8,)), ((7,), (), (3, 4)), ((8,), (), (5, 4)),
    )
    inv_mfg2 = (
        ("Mass_A", ((0, 1), (3, 1), (5, 1))), ("Mass_B", ((1, 1), (5, 1))),
        ("M1", ((2, 1),)), ("M2", ((4, 1),)),
    )

    # Family 3: Deterministic CRNs
    t_enz = (((0, 1), (), (2,)), ((2,), (), (0, 3)))
    inv_enz = (("E", ((0, 1),)), ("S+P", ((1, 1), (3, 1))))
    t_hier_enz = (Call(((0,), (), (1,)), (((2, 3), (), (4,)), ((4,), (), (2, 5)))), ((1,), (), (0,)))
    inv_hier_enz = (("Epochs", ((0, 1),)), ("E", ((2, 1),)), ("S+P", ((3, 1), (5, 1))))
    t_rev = (((0, 2), (), (4,)), ((4,), (), (1, 2)), ((1, 3), (), (5,)), ((5,), (), (0, 3)))
    inv_rev = (("A+B", ((0, 1), (1, 1))), ("kf", ((2, 1),)), ("kr", ((3, 1),)))
    t_cat3 = (
        ((0, 3), (), (6,)), ((6,), (), (1, 3)),
        ((1, 4), (), (6,)), ((6,), (), (2, 4)),
        ((2, 5), (), (6,)), ((6,), (), (0, 5)),
    )
    inv_cat3 = (("ABC", ((0, 1), (1, 1), (2, 1))), ("k1", ((3, 1),)), ("k2", ((4, 1),)), ("k3", ((5, 1),)))
    t_auto_fuel = (((0, 1), (), (2, 3)), ((2,), (), (0,)), ((3,), (), (0,)))
    inv_auto_fuel = (("X+F", ((0, 1), (1, 1))),)
    t_auto_dbl = (((0,), (), (1, 2)), ((1,), (), (0,)), ((2,), (), (0,)))

    c = ProtocolCase
    pc_huge_step = 1 + (HUGE_N + 3 - 1000 + 6) // 7
    hier_step = (10**12 + 3 + 7 * 1000 - 1) // (7 * 1000)
    pp, pn, crn = "population_protocols", "mcc_petri_nets", "chemical_reaction_networks"

    return [
        # --- Family 1: population_protocols (11 cases) ---
        c("pop_maj_bulk_win", pp, "never", "smoke", t_maj_bulk, (HUGE_N + 7, HUGE_N, 0), 0, HUGE_T,
          expected_axiom="FarkasDual", invariants=inv_maj_bulk, z3_mode="farkas",
          note="Exact Majority A+B->P at N=10^18: winner A>=7 proved by FarkasDual + Lean4 + z3"),
        c("pop_maj_paced_halt", pp, "terminating", "smoke", t_maj_paced,
          (HUGE_N + 7, HUGE_N, 10**6, 0, 0, 0), 1, HUGE_T, expected_step=10**12, invariants=inv_maj_paced,
          note="Rate-paced Exact Majority at N=10^18 (rate 10^6): minority B halts at exact t=10^12"),
        c("pop_maj_paced_win", pp, "never", "quick", t_maj_paced, (HUGE_N + 7, HUGE_N, 10**6, 0, 0, 0),
          0, HUGE_T, expected_axiom="OctagonInvariant", invariants=inv_maj_paced, z3_mode="farkas",
          note="Rate-paced Majority winner A>0 at N=10^18 proved by Octagon DBM (defeats Farkas)"),
        c("pop_maj_paced_small", pp, "terminating", "full", t_maj_paced, (53, 37, 4, 0, 0, 0), 1, 1000,
          expected_step=10, invariants=inv_maj_paced, z3_mode="bmc",
          note="Small rate-paced Majority (53 vs 37, r=4) halting at t=10 (oracle + z3-bmc)"),
        c("pop_leader_referee_safe", pp, "never", "smoke", t_leader_ref, (HUGE_N, 1, 10**6, 0, 0, 0),
          0, HUGE_T, expected_axiom="EuclideanDivisibility", invariants=inv_leader_ref, z3_mode="farkas",
          note="Referee Leader Election at N=10^18: L>=1 safety proved by Axiom 8 + Lean4 + z3"),
        c("pop_leader_excess_halt", pp, "terminating", "quick", t_leader_ex, (1, HUGE_N, 10**6, 0, 0),
          1, HUGE_T, expected_step=10**12, invariants=inv_leader_ex,
          note="Excess-leader tournament at N=10^18: excess E drains to 0 at exact t=10^12"),
        c("pop_leader_win_safe", pp, "never", "full", t_leader_ex, (1, HUGE_N, 10**6, 0, 0), 0, HUGE_T,
          expected_axiom="NoReachableConsumer", invariants=inv_leader_ex, z3_mode="farkas",
          note="Excess-leader tournament: survivor L_win>=1 proved by NoReachableConsumer + z3"),
        c("pop_threshold_k_above", pp, "terminating", "quick", t_thresh, (HUGE_N + 5, HUGE_N, 10**9, 0, 0),
          1, HUGE_T, expected_step=10**9, invariants=inv_thresh,
          note="Angluin Threshold-k (A=10^18+5 >= k=10^18): threshold deficit T hits 0 at t=10^9"),
        c("pop_threshold_k_below", pp, "never", "smoke", t_thresh, (HUGE_N - 5, HUGE_N, 10**9, 0, 0),
          1, HUGE_T, expected_axiom="FarkasDual", invariants=inv_thresh, z3_mode="farkas",
          note="Angluin Threshold-k (A=10^18-5 < k=10^18): deficit T>0 forever via FarkasDual"),
        c("pop_rps_bulk_extinct", pp, "terminating", "quick", t_rps_bulk, (7, 5, 3, 0, 0), 0, 1000,
          expected_step=2, invariants=inv_rps_bulk, z3_mode="bmc",
          note="3-species RPS CRN (A+B->2B, B+C->2C, C+A->2A): A extinct at t=2, A+B+C=15 conserved"),
        c("pop_rps_paced_coexist", pp, "never", "full", t_rps_paced, (5, 3, 2, 1, 0, 0, 0), 0, 10**9,
          expected_axiom="OctagonInvariant", invariants=inv_rps_paced,
          note="Paced 3-species Cyclic Dominance preserving A+B+C=10: coexistence via Octagon"),
        # --- Family 2: mcc_petri_nets (10 cases) ---
        c("petri_pc_bounded_small", pn, "terminating", "smoke", t_pc_fin, (73, 10, 0, 3, 0, 0, 0), 0,
          1000, expected_step=22, invariants=inv_pc_fin, z3_mode="bmc",
          note="MCC Producer-Consumer bounded buffer (K=10, C=3): Tasks=73 drains at t=22"),
        c("petri_pc_bounded_huge", pn, "terminating", "quick", t_pc_fin,
          (HUGE_N + 3, 1000, 0, 7, 0, 0, 0), 0, HUGE_T, expected_step=pc_huge_step, invariants=inv_pc_fin,
          note="MCC Producer-Consumer at Tasks=10^18+3 (K=1000, C=7): exact halting + K-boundedness"),
        c("petri_pc_loop_live", pn, "never", "smoke", t_pc_loop, (3, 0, 10, 0, 2, 0), 2, 10**9,
          expected_axiom="PeriodicOrbit", invariants=inv_pc_loop, z3_mode="farkas",
          note="Closed-loop Producer-Consumer (K=10): buffer deadlock-freedom via PeriodicOrbit"),
        c("petri_token_ring4_live", pn, "never", "quick", t_ring4, (2, 3, 5, 7, 0), 0, 10**9,
          expected_axiom="PeriodicOrbit", invariants=inv_ring4,
          note="4-station MCC Token Ring conserving sum=17: perpetual liveness via PeriodicOrbit"),
        c("petri_phil3_mutex_safe", pn, "never", "smoke", t_phil3, (0, 1, 1, 1, 0, 0, 1, 0, 0, 0), 6,
          10**9, expected_axiom="NoReachableConsumer", invariants=inv_phil3, z3_mode="farkas",
          note="3-Philosopher Dijkstra Footman mutex (E0+E1+E2=1): footman deadlock-freedom"),
        c("petri_phil3_reach_eat", pn, "terminating", "full", t_phil3, (1, 0, 1, 0, 1, 0, 1, 0, 0, 0),
          0, 100, expected_step=2, invariants=inv_phil3, z3_mode="bmc",
          note="3-Philosopher reachability: P0 enters critical eating state (T0=0) at exact t=2"),
        c("petri_mfg_pipeline_small", pn, "terminating", "quick", t_mfg2, (60, 75, 7, 0, 5, 0, 0, 0, 0),
          0, 1000, expected_step=9, invariants=inv_mfg2, z3_mode="bmc",
          note="2-stage Manufacturing Pipeline (RawA=60, M1=7, M2=5): RawA drains at t=9"),
        c("petri_mfg_pipeline_huge", pn, "terminating", "full", t_mfg2,
          (HUGE_N, HUGE_N + 50, 250, 0, 100, 0, 0, 0, 0), 0, HUGE_T, expected_step=4 * 10**15,
          invariants=inv_mfg2,
          note="2-stage Manufacturing Pipeline at 10^18 scale: RawA halts at t=4e15, mass conserved"),
        c("petri_mfg_surplus_safe", pn, "never", "full", t_mfg2,
          (HUGE_N, HUGE_N + 50, 250, 0, 100, 0, 0, 0, 0), 1, HUGE_T, expected_axiom="FarkasDual",
          invariants=inv_mfg2, z3_mode="farkas",
          note="2-stage Manufacturing Pipeline: surplus feedstock RawB>=50 proved by FarkasDual"),
        c("petri_mfg_pallet_safe", pn, "never", "full", t_mfg2,
          (HUGE_N, HUGE_N + 50, 250, 0, 100, 0, 0, 0, 0), 2, HUGE_T,
          expected_axiom="PassModularInvariant", invariants=inv_mfg2,
          note="2-stage Manufacturing Pipeline: Stage-1 machine token M1>0 via PassModularInvariant"),
        # --- Family 3: chemical_reaction_networks (11 cases) ---
        c("crn_enzyme_deplete_huge", crn, "terminating", "smoke", t_enz, (10**6, HUGE_N + 7, 0, 0), 1,
          HUGE_T, expected_step=10**12 + 1, invariants=inv_enz,
          note="Michaelis-Menten E+S->ES->E+P at S=10^18+7, E=10^6: depletes at exact t=10^12+1"),
        c("crn_enzyme_catalyst_safe", crn, "never", "smoke", t_enz, (10**6, HUGE_N + 7, 0, 0), 0,
          HUGE_T, expected_axiom="PassModularInvariant", invariants=inv_enz,
          note="Michaelis-Menten CRN: enzyme conservation E>0 proved by Axiom 12 PassModularInvariant"),
        c("crn_enzyme_deplete_small", crn, "terminating", "full", t_enz, (7, 100, 0, 0), 1, 1000,
          expected_step=15, invariants=inv_enz, z3_mode="bmc",
          note="Michaelis-Menten small scale (E=7, S=100): depletes at t=15 (oracle + z3-bmc)"),
        c("crn_enzyme_hier_batch", crn, "terminating", "quick", t_hier_enz,
          (1000, 0, 7, 10**12 + 3, 0, 0), 3, 10**12, expected_step=hier_step, invariants=inv_hier_enz,
          oracle_steps=4, limits_mode="canonical",
          note="Hierarchical depth-1 Call batch enzyme CRN (1000 turns/step): S=10^12+3 halts in O(1)"),
        c("crn_enzyme_hier_safe", crn, "never", "full", t_hier_enz, (10, 0, 7, 1000, 0, 0), 2, 10**6,
          expected_axiom="PeriodicOrbit", invariants=inv_hier_enz, oracle_steps=8,
          limits_mode="canonical",
          note="Hierarchical depth-1 Call batch enzyme CRN: E>0 via hierarchical prove_never + Lean4"),
        c("crn_rev_equilibrium_A", crn, "never", "quick", t_rev, (100, 50, 7, 5, 0, 0), 0, 10**9,
          expected_axiom="PeriodicOrbit", invariants=inv_rev,
          note="Reversible catalytic CRN A+7<->B+5 (A+B=150): locks at equilibrium A=5 via PeriodicOrbit"),
        c("crn_cat3_cycle_safe", crn, "never", "full", t_cat3, (10, 11, 13, 2, 3, 5, 0), 0, 10**9,
          expected_axiom="OctagonInvariant", invariants=inv_cat3,
          note="3-species catalytic cycle A->B->C->A (A+B+C=34): A>0 forever via OctagonInvariant"),
        c("crn_autocat_fuel_huge", crn, "terminating", "smoke", t_auto_fuel, (1, HUGE_N, 0, 0), 1, 1000,
          expected_step=60, invariants=inv_auto_fuel, oracle_steps=60,
          note="Fuel-limited autocatalytic doubling X+F->2X at F=10^18: fuel hits 0 at exact t=60"),
        c("crn_autocat_unbounded", crn, "never", "full", t_auto_dbl, (3, 0, 0), 0, 10**9,
          expected_axiom="OctagonInvariant",
          note="Unbounded autocatalytic doubling X->2X (X_t=3*2^t): X>0 forever via OctagonInvariant"),
        c("frontier_crn_rev_huge_eq", crn, "frontier", "smoke", t_rev, (HUGE_N, 50, 7, 5, 0, 0), 0,
          5_000, invariants=inv_rev, oracle_steps=40,
          note="Frontier CRN: A+7<->B+5 at A=10^18; mass sum forces A>=5, 5e17 transient defeats Axioms 1-12"),
        c("frontier_crn_cat3_huge_cycle", crn, "frontier", "quick", t_cat3,
          (HUGE_N + 3, HUGE_N + 7, HUGE_N + 11, 5, 3, 7, 0), 0, 5_000, invariants=inv_cat3,
          oracle_steps=40,
          note="Frontier CRN: 3-species cycle k=(5,3,7) at 10^18; A>=3 across 2-phase 7.5e17 transient"),
    ]


def _cases_for_mode(mode: str) -> list[ProtocolCase]:
    allowed = {"smoke": {"smoke"}, "quick": {"smoke", "quick"}, "full": {"smoke", "quick", "full"}}[mode]
    return [spec for spec in _build_corpus() if spec.min_mode in allowed]


def _run_one_case(
    pool: Pool, spec: ProtocolCase, *, rounds: int, use_z3: bool
) -> tuple[CaseResult, dict[str, Any]]:
    lim = L0 if spec.limits_mode == "l0" else CANON
    pid, init, sv, order, tree = _resolve_case(spec)
    inv_map = {orig: idx for idx, orig in enumerate(order)}
    info = pool.inspect(pid, limits=lim)
    width = int(info["width"])
    ap = pool.analyze(pid, limits=lim)
    init_list = list(init)
    metrics: dict[str, Any] = {
        "sv": sv, "width": width,
        "engine_classes": [comp["engine_class"] for comp in info["components"]],
        "horizon": spec.horizon, "invariants_checked": len(spec.invariants), "note": spec.note,
    }
    baseline_us: float | None = None
    baseline_name: str | None = None
    speedup: float | None = None

    if spec.kind == "terminating":
        fz, p50_us, p95_us = time_us(
            lambda: ap.first_zero_until(init_list, spec.horizon, sv), rounds=rounds, warmup=1
        )
        step = int(fz.step) if fz.step is not None else None
        ok = fz.kind == "found" and step == spec.expected_step
        inv_ok = True
        if ok and spec.expected_step is not None and spec.expected_step <= 100:
            inv_ok, o_fz, o_term = _oracle_verify_invariants(
                spec.tree, spec.init, spec.sv, spec.expected_step, spec.invariants
            )
            ok = inv_ok and o_term and o_fz == spec.expected_step
            metrics["oracle_verified"] = ok
        elif ok and spec.expected_step is not None:
            inv_ok, _, o_term = _oracle_verify_invariants(
                spec.tree, spec.init, spec.sv, spec.oracle_steps, spec.invariants
            )
            ev_end = ap.evaluate(init_list, spec.expected_step)
            orig_end = [ev_end.values[inv_map[i]] for i in range(len(spec.init))]
            end_inv_ok = (not spec.invariants) or _check_invariants_on_state(
                spec.init, orig_end, spec.invariants
            )
            prev_ok = spec.expected_step <= 1 or ap.evaluate(init_list, spec.expected_step - 1).values[sv] > 0
            neg_ctrl = ba.prove_never(pid, init_list, sv, limits=lim, lean4=False) is None
            ok = inv_ok and (not o_term) and (orig_end[spec.sv] == 0) and end_inv_ok and prev_ok and neg_ctrl
            metrics.update(
                {"oracle_prefix_ok": inv_ok and (not o_term), "final_conservation_ok": end_inv_ok, "negative_ctrl_ok": neg_ctrl}
            )
        metrics.update({"fz_kind": fz.kind, "step": step, "conservation_ok": inv_ok, "blind_p95_us": p95_us})

        if use_z3 and spec.z3_mode == "bmc" and spec.expected_step is not None and spec.limits_mode == "l0":
            z_step, z_us = _z3_bmc_first_zero(tree, width, init, sv, spec.expected_step + 4)
            metrics["z3_bmc_step"] = z_step
            if z_step == spec.expected_step:
                baseline_us, baseline_name = z_us, "z3-bmc"
                speedup = round(z_us / max(p50_us, 0.01), 2)

        return (
            CaseResult(
                spec.case_id, spec.family, "ok" if ok else "error", ok, p50_us,
                baseline_us, baseline_name, speedup, pid, metrics,
            ),
            {"pid": pid, "axiom": None, "lean4_ok": False},
        )

    if spec.kind == "never":
        pn, p50_us, p95_us = time_us(
            lambda: ba.prove_never(pid, init_list, sv, limits=lim, lean4=True, smt2=use_z3),
            rounds=rounds,
            warmup=1,
        )
        ax = _axiom_name(pn)
        lean_ok, lean_metrics = _audit_lean4(pn.get("lean4") if pn else None, sv)
        smt2_src = pn.get("smt2") if pn else None
        smt2_checked = bool(use_z3 and smt2_src)
        smt2_ok, smt2_vcs = _audit_smt2_z3(smt2_src) if smt2_checked else (True, [])
        inv_ok, _, o_term = _oracle_verify_invariants(
            spec.tree, spec.init, spec.sv, spec.oracle_steps, spec.invariants
        )
        fz = ap.first_zero_until(init_list, min(spec.horizon, 10**9), sv)
        ax_match = (
            True if spec.expected_axiom is None else
            (ax in spec.expected_axiom if isinstance(spec.expected_axiom, tuple) else ax == spec.expected_axiom)
        )
        ok = (pn is not None) and lean_ok and smt2_ok and inv_ok and (not o_term) and (fz.kind != "found") and ax_match
        metrics.update(lean_metrics)
        metrics.update({
            "axiom_name": ax,
            "expected_axiom": list(spec.expected_axiom) if isinstance(spec.expected_axiom, tuple) else spec.expected_axiom,
            "fz_kind": fz.kind, "conservation_ok": inv_ok,
            "oracle_nonzero_steps": spec.oracle_steps, "blind_p95_us": p95_us,
        })
        if smt2_checked:
            metrics.update({"smt2_z3_ok": smt2_ok, "smt2_z3_vcs": smt2_vcs})
        if use_z3 and spec.z3_mode == "farkas" and spec.limits_mode == "l0":
            z_status, z_us = _z3_farkas_check(tree, width, init, sv)
            metrics.update({"z3_farkas_status": z_status, "z3_farkas_us": z_us})
            if z_status == "sat":
                baseline_us, baseline_name = z_us, "z3-farkas"
                speedup = round(z_us / max(p50_us, 0.01), 2)

        return (
            CaseResult(
                spec.case_id, spec.family, "ok" if ok else "error", ok, p50_us,
                baseline_us, baseline_name, speedup, pid, metrics,
            ),
            {"pid": pid, "axiom": ax, "lean4_ok": lean_ok, "smt2_checked": smt2_checked, "smt2_ok": smt2_ok},
        )

    # Genuine unproven multi-species CRN frontier specimen
    f_rounds = max(2, rounds // 2)
    pn, pn_us, _ = time_us(
        lambda: ba.prove_never(pid, init_list, sv, limits=lim, lean4=False), rounds=f_rounds, warmup=1
    )
    fz, fz_p50_us, fz_p95_us = time_us(
        lambda: ap.first_zero_until(init_list, spec.horizon, sv), rounds=f_rounds, warmup=1
    )
    inv_ok, _, o_term = _oracle_verify_invariants(
        spec.tree, spec.init, spec.sv, spec.oracle_steps, spec.invariants
    )
    verified = (pn is None) and inv_ok and (fz.kind != "found") and (not o_term)
    metrics.update({
        "prove_never_us": pn_us, "prove_never_axiom": _axiom_name(pn), "fz_kind": fz.kind,
        "conservation_ok": inv_ok, "oracle_nonzero_steps": spec.oracle_steps, "blind_p95_us": fz_p95_us,
    })
    return (
        CaseResult(spec.case_id, spec.family, "partial" if verified else "error", verified, fz_p50_us, pid=pid, metrics=metrics),
        {"pid": pid, "axiom": None, "lean4_ok": False},
    )


_INTERESTING_SPECS: tuple[tuple[str, str, str, str, str], ...] = (
    ("pop_maj_paced_halt", "l0", "population_majority", "Rate-Paced Exact Majority (N=10^18)",
     "Annihilates 10^18 pairs in O(1) via PostPass1PrefixL0; Octagon proves winner A>0 forever."),
    ("pop_leader_referee_safe", "l0", "leader_election", "Referee Pairwise Leader Election (N=10^18)",
     "Preserves L+F=10^18 and proves L>=1 safety via Axiom 8 EuclideanDivisibility + Lean4 + z3."),
    ("pop_threshold_k_below", "l0", "threshold_protocol", "Angluin Threshold-k Counter (k=10^18)",
     "3-op canonical counter deciding A>=10^18 vs A<10^18 with exact FarkasDual + Lean4 certificate."),
    ("petri_pc_bounded_huge", "l0", "mcc_producer_consumer", "MCC Producer-Consumer Buffer (10^18 tasks)",
     "Exact K-boundedness Buf_free+Buf_full=1000 & halting at t=1.428e17 in microseconds."),
    ("petri_phil3_mutex_safe", "l0", "mcc_dining_philosophers", "3-Philosopher Dijkstra Footman Mutex",
     "Enforces strict mutual exclusion E0+E1+E2=1 and certifies footman deadlock-freedom."),
    ("petri_mfg_pipeline_huge", "l0", "mcc_manufacturing", "2-Stage Manufacturing Assembly Pipeline",
     "Conserves RawA+WIP+Done and M1/M2 pallet capacities across 4e15 steps with Farkas & Axiom 12."),
    ("crn_enzyme_hier_batch", "canonical", "hierarchical_crn", "Hierarchical Batch Michaelis-Menten CRN",
     "Depth-1 Call executes 1000 catalytic turns/step, depleting S=10^12+3 in O(1) + Lean4 proof."),
    ("crn_autocat_fuel_huge", "l0", "autocatalytic_crn", "Fuel-Limited Autocatalytic Doubling (10^18)",
     "X+F->2X doubles exponentially and halts at exact t=60 while conserving X+F=10^18+1."),
    ("frontier_crn_rev_huge_eq", "l0", "crn_frontier_equilibrium", "Unproven Reversible Equilibrium (A=10^18)",
     "Mass conservation A+B=10^18+50 forces A(t)>=5 forever, but 5e17 transient defeats Axioms 1-12."),
    ("frontier_crn_cat3_huge_cycle", "l0", "crn_frontier_cycle", "Unproven 3-Species Catalytic Cycle (10^18)",
     "2-phase 7.5e17-step transient locks at A=3>0 forever; prime target for flux-floor invariants."),
)


def _collect_interesting_and_targets(
    cases: list[CaseResult],
) -> tuple[list[InterestingPid], list[dict[str, Any]]]:
    by_id = {c.case_id: c for c in cases}
    interesting = [
        InterestingPid(
            pid=c.pid,
            mode=lim_mode,
            challenge="petri_pop_protocols",
            category=cat,
            title=title,
            why_interesting=why,
            metrics={
                "status": c.status, "blind_us": c.blind_us, "axiom": c.metrics.get("axiom_name"),
                "lean4_lines": c.metrics.get("lean4_lines"), "smt2_z3_ok": c.metrics.get("smt2_z3_ok"),
            },
            decoded_tree=format_tipl_tree(c.pid, CANON if lim_mode == "canonical" else L0),
        )
        for cid, lim_mode, cat, title, why in _INTERESTING_SPECS
        if (c := by_id.get(cid)) is not None and c.pid is not None
    ]
    targets: list[dict[str, Any]] = [
        {
            "target": "Conservation-Coupled Equilibrium Floor Axiom (Reversible CRNs)",
            "pid": by_id["frontier_crn_rev_huge_eq"].pid if "frontier_crn_rev_huge_eq" in by_id else None,
            "reason": (
                "Synthesize P-invariant mass sums (A+B=M) with post-pass refill lower bounds "
                "(B_mid>=k_r => A'>=min(M,k_r)>0) to certify reversible equilibria in O(1) without O(M) transients."
            ),
        },
        {
            "target": "Multi-Phase Cyclic CRN Flux-Acceleration & Fixed-Point Lower-Bound Axiom",
            "pid": by_id["frontier_crn_cat3_huge_cycle"].pid if "frontier_crn_cat3_huge_cycle" in by_id else None,
            "reason": (
                "Accelerate piecewise-linear multi-species catalytic cycles (A->B->C->A with unequal rates) "
                "across phase transitions where one species saturates/empties, closing 2-phase 10^18 transients."
            ),
        },
        {
            "target": "Hierarchical SMT-LIB2 Certificate Export for depth>=1 Call Protocols",
            "pid": by_id["crn_enzyme_hier_safe"].pid if "crn_enzyme_hier_safe" in by_id else None,
            "reason": (
                "Extend `prove_never(..., smt2=True)` to emit pure-LIA SMT-LIB2 VCs for depth-1 Call "
                "hierarchical batch CRNs (Lean 4 is exported & zero-axiom audited, while smt2 is None)."
            ),
        },
    ]
    return interesting, targets


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 6 (`petri_pop_protocols`) in `smoke`, `quick`, or `full` mode."""
    t_start = time.perf_counter()
    rounds = {"smoke": 3, "quick": 5, "full": 7}[mode]
    use_z3 = bool(use_external and z3 is not None)
    if use_z3:
        warm = z3.Solver()
        warm.add(z3.Int("w") > 0)
        warm.check()

    cases: list[CaseResult] = []
    axioms_seen: Counter[str] = Counter()
    lean4_passed = lean4_total = smt2_passed = smt2_total = 0
    z3_speedups: list[float] = []

    with Pool() as pool:
        for spec in _cases_for_mode(mode):
            res, meta = _run_one_case(pool, spec, rounds=rounds, use_z3=use_z3)
            cases.append(res)
            if meta["axiom"] is not None:
                axioms_seen[str(meta["axiom"])] += 1
                lean4_total += 1
                lean4_passed += int(bool(meta["lean4_ok"]))
                if meta.get("smt2_checked"):
                    smt2_total += 1
                    smt2_passed += int(bool(meta.get("smt2_ok")))
            if res.speedup is not None:
                z3_speedups.append(res.speedup)

    interesting, targets = _collect_interesting_and_targets(cases)
    elapsed_s = round(time.perf_counter() - t_start, 3)
    verified_cnt = sum(1 for c in cases if c.verified)
    z3_sorted = sorted(z3_speedups)
    median_sp = z3_sorted[len(z3_sorted) // 2] if z3_sorted else None

    summary: dict[str, Any] = {
        "cases": len(cases),
        "ok": sum(1 for c in cases if c.status == "ok"),
        "partial_frontier": sum(1 for c in cases if c.status == "partial"),
        "verified": f"{verified_cnt}/{len(cases)}",
        "axioms_triggered": dict(sorted(axioms_seen.items())),
        "lean4_zero_axiom_audit": f"{lean4_passed}/{lean4_total}",
        "smt2_z3_verified": f"{smt2_passed}/{smt2_total}" if use_z3 else "disabled",
        "z3_enabled": use_z3,
        "z3_compared": len(z3_speedups),
        "z3_median_speedup": f"{median_sp:.2f}x" if median_sp is not None else "n/a",
        "z3_max_speedup": f"{max(z3_speedups):.2f}x" if z3_speedups else "n/a",
    }
    return ChallengeReport(
        challenge="petri_pop_protocols",
        title="Petri Nets (MCC), Population Protocols & Chemical Reaction Networks (CRNs)",
        mode=mode, blind_version=ba.__version__, backend=backend_name(), elapsed_s=elapsed_s,
        summary=summary, cases=cases, interesting_pids=interesting, optimization_targets=targets,
    )


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for `benchmarks/challenges/petri_pop_protocols.py`."""
    parser = make_arg_parser(
        "petri_pop_protocols",
        "Challenge 6: Petri Nets (MCC), Population Protocols & Chemical Reaction Networks (CRNs).",
    )
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
