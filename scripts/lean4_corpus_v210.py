"""Wave 61-64 (Blind v2.1.0) Lean 4.36.0 live-kernel certificate corpus additions (10 theorems -> 102 total).

Adds:
- 2 Axiom 17 `ConeRouterLock` theorems (period-3 homogeneous cone cycle + branched 2-cone router)
- 8 Axiom 18 `BackwardBasinSaturation` theorems (`prog1_2layer_relay`, `prog2_guarded_delta`,
  and 6 real decoded L0 PIDs with multi-cone saturated backward halting basins)
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba

_PERIOD3_ROT_OPS: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = [
    ((0, 1), (), (3, 4)),
    ((3,), (), (0, 1)),
    ((0,), (), (3,)),
    ((1,), (), (0,)),
    ((2,), (), (1,)),
    ((3,), (), (2,)),
    ((4,), (), (0, 3)),
    ((3,), (), (1, 2)),
]

_BRANCHED_2CONE_OPS: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = [
    ((0, 1), (), (4, 5)),
    ((5,), (), (0, 1)),
    ((0,), (), (5,)),
    ((1,), (), (0,)),
    ((5,), (), (1,)),
    ((2,), (), (5,)),
    ((3,), (), (2,)),
    ((5,), (), (3,)),
    ((4,), (), (0, 5)),
    ((5,), (), (1, 1)),
]

_PROG1_2LAYER_RELAY: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = [
    ((0, 1), (), ()),
    ((2,), (), (1,)),
]

_PROG2_GUARDED_DELTA: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = [
    ((0, 1), (3,), (2,)),
    ((3, 2), (), ()),
]


def _cone_router_case(
    case_cls: Callable[..., Any],
    name: str,
    family: str,
    ops: Any,
    initial: list[int],
    sv: int = 0,
    *,
    quick: bool = False,
) -> Any:
    rep = ba.cone_router_prove(ops, initial, stop_variable=sv, lean4=True, smt2=False)
    if not rep.get("proven") or rep.get("axiom") != "ConeRouterLock" or not rep.get("lean4"):
        raise RuntimeError(f"cone_router_prove failed for {name}: {rep}")
    return case_cls(name=name, family=family, lean_src=rep["lean4"], quick=quick)


def _basin_case(
    case_cls: Callable[..., Any],
    name: str,
    family: str,
    program: Any,
    initial: list[int],
    sv: int = 0,
    *,
    quick: bool = False,
) -> Any:
    rep = ba.backward_basin_prove(program, initial, stop_variable=sv, lean4=True, smt2=False)
    if (
        not rep.get("proven")
        or rep.get("axiom") != "BackwardBasinSaturation"
        or not rep.get("lean4")
    ):
        raise RuntimeError(f"backward_basin_prove failed for {name}: {rep}")
    return case_cls(name=name, family=family, lean_src=rep["lean4"], quick=quick)


def build_v210_cases(
    case_cls: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 10 Wave 61-64 Lean 4.36.0 certificates (or 2 fast representative certs in `--quick`)."""
    cases: list[Any] = [
        _cone_router_case(
            case_cls,
            "w64b_cone_router_period3_rot",
            "ConeRouterLock::Period3",
            _PERIOD3_ROT_OPS,
            [1, 2, 3, 0, 0],
            0,
            quick=True,
        ),
        _basin_case(
            case_cls,
            "w64b_basin_prog1_2layer_relay",
            "BackwardBasinSaturation::Relay2",
            _PROG1_2LAYER_RELAY,
            [9, 3, 4],
            0,
            quick=True,
        ),
    ]
    if quick:
        return cases

    cases.append(
        _cone_router_case(
            case_cls,
            "w64b_cone_router_branched_2cone",
            "ConeRouterLock::Branched2Cone",
            _BRANCHED_2CONE_OPS,
            [1, 10, 5, 0, 0, 0],
            0,
        )
    )
    cases.append(
        _basin_case(
            case_cls,
            "w64b_basin_prog2_guarded_delta",
            "BackwardBasinSaturation::Guarded",
            _PROG2_GUARDED_DELTA,
            [7, 4, 2, 5],
            0,
        )
    )

    real_pid_specs: tuple[tuple[str, int, list[int]], ...] = (
        ("w64b_basin_pid4", 4, [13, 11, 9]),
        ("w64b_basin_pid6", 6, [13, 11, 9, 7]),
        ("w64b_basin_pid10", 10, [13, 11, 9, 7]),
        ("w64b_basin_pid12", 12, [13, 11, 9, 7, 5]),
        ("w64b_basin_pid16", 16, [13, 11, 9, 7, 5]),
        ("w64b_basin_pid22", 22, [13, 11, 9, 7]),
    )
    for name, pid, init in real_pid_specs:
        cases.append(
            _basin_case(
                case_cls,
                name,
                "BackwardBasinSaturation::RealPID",
                pid,
                init,
                0,
            )
        )

    return cases
