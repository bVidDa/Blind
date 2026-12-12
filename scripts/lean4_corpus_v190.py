"""Wave 54A/54B Lean 4.36.0 live-kernel certificate corpus additions (15 theorems -> 76 total)."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba
from blind_tipl import Call, Limits


def _eq(coeffs: list[int], rhs: int) -> list[dict[str, Any]]:
    return [
        {"coeffs": list(coeffs), "rhs": rhs},
        {"coeffs": [-c for c in coeffs], "rhs": -rhs},
    ]


def _rule(
    name: str,
    from_loc: int,
    to_loc: int,
    update: list[dict[str, Any]],
    *,
    ineqs: list[dict[str, Any]] | None = None,
    mod_guards: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {
        "name": name,
        "from_loc": from_loc,
        "to_loc": to_loc,
        "guard": {"ineqs": ineqs or [], "mods": []},
        "mod_guards": mod_guards or [],
        "update": update,
    }


def _ml_case(
    case_cls: Callable[..., Any],
    name: str,
    family: str,
    spec: dict[str, Any],
    expected_status: str,
    expected_axiom: str,
    *,
    quick: bool = False,
) -> Any:
    rep = ba.verify_multiloc_its(spec, smt2=False, lean4=True)
    if rep["status"] != expected_status or rep.get("axiom") != expected_axiom or not rep.get("lean4"):
        raise RuntimeError(
            f"verify_multiloc_its failed for {name}: status={rep['status']!r}, axiom={rep.get('axiom')!r}"
        )
    return case_cls(name=name, family=family, lean_src=rep["lean4"], quick=quick)


def build_v190_cases(
    case_cls: Callable[..., Any],
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 15 Wave 54A/54B Lean 4.36.0 certificates across MultiLocIts, FlattenedL1, and HierMultiLoc."""
    cases: list[Any] = []

    # 24. Wave 54A MultiLocIts::PerLocOctagon (1)
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_octagon_outer_incall",
            "MultiLocIts::PerLocOctagon",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 2,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [{"coeffs": [-1, 0], "rhs": -1}], "mods": []},
                    "rules": [
                        _rule("enter", 0, 1, [{"coeffs": [0, 0], "constant": 0}, {"coeffs": [1, 0], "constant": 0}]),
                        _rule("work", 1, 1, [{"coeffs": [0, 0], "constant": 0}, {"coeffs": [0, 1], "constant": 1}]),
                        _rule("ret", 1, 0, [{"coeffs": [0, 1], "constant": 0}, {"coeffs": [0, 1], "constant": 0}]),
                    ],
                },
                "mode": {
                    "kind": "safety",
                    "bad_loc": 0,
                    "bad_guard": {"ineqs": _eq([1, 0], 0), "mods": []},
                    "bad_mod_guards": [],
                },
            },
            "safe",
            "per_loc_octagon",
            quick=True,
        )
    )
    if quick:
        cases.append(
            prove_flat_fn(
                "w54b_hml_pid342709206928087_sv0",
                "HierMultiLocIts::TimerRestore",
                342_709_206_928_087,
                [2, 3, 5, 7, 11],
                0,
                limits=None,
                quick=True,
            )
        )
        return cases

    # 25. Wave 54A MultiLocIts::PerLocFarkasPolyhedron (1)
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_farkas_three_phase",
            "MultiLocIts::PerLocFarkas",
            {
                "its": {
                    "num_locs": 3,
                    "num_vars": 2,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
                    "rules": [
                        _rule("phase0_to_1", 0, 1, [{"coeffs": [1, 0], "constant": 0}, {"coeffs": [0, 1], "constant": 1}]),
                        _rule("phase1_to_2", 1, 2, [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 1}]),
                        _rule("phase2_to_0", 2, 0, [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 2}]),
                    ],
                },
                "mode": {
                    "kind": "safety",
                    "bad_loc": 1,
                    "bad_guard": {"ineqs": [{"coeffs": [-2, 1], "rhs": 0}], "mods": []},
                    "bad_mod_guards": [],
                },
            },
            "safe",
            "per_loc_farkas_polyhedron",
            quick=True,
        )
    )

    # 26. Wave 54A MultiLocIts::PerLocModular (2)
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_modular_parity",
            "MultiLocIts::PerLocModular",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": _eq([1], 0), "mods": []},
                    "rules": [
                        _rule("to_odd", 0, 1, [{"coeffs": [1], "constant": 1}]),
                        _rule("to_even", 1, 0, [{"coeffs": [1], "constant": 1}]),
                    ],
                },
                "mode": {
                    "kind": "safety",
                    "bad_loc": 0,
                    "bad_guard": {"ineqs": [], "mods": []},
                    "bad_mod_guards": [{"coeffs": [1], "modulus": 2, "residue": 1}],
                },
            },
            "safe",
            "per_loc_modular",
            quick=True,
        )
    )
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_modular_mod3_multi",
            "MultiLocIts::PerLocModular",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": _eq([1], 1), "mods": []},
                    "rules": [
                        _rule("keep1", 0, 1, [{"coeffs": [1], "constant": 0}]),
                        _rule("shift2", 0, 1, [{"coeffs": [1], "constant": 1}]),
                        _rule(
                            "ret_from_1",
                            1,
                            0,
                            [{"coeffs": [1], "constant": 3}],
                            mod_guards=[{"coeffs": [1], "modulus": 3, "residue": 1}],
                        ),
                        _rule(
                            "ret_from_2",
                            1,
                            0,
                            [{"coeffs": [1], "constant": 2}],
                            mod_guards=[{"coeffs": [1], "modulus": 3, "residue": 2}],
                        ),
                    ],
                },
                "mode": {
                    "kind": "safety",
                    "bad_loc": 1,
                    "bad_guard": {"ineqs": [], "mods": []},
                    "bad_mod_guards": [{"coeffs": [1], "modulus": 3, "residue": 0}],
                },
            },
            "safe",
            "per_loc_modular",
        )
    )

    # 27. Wave 54A MultiLocIts::PerLocRanking (4)
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_ranking_two_phase",
            "MultiLocIts::PerLocRanking",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule("check", 0, 1, [{"coeffs": [1], "constant": 0}], ineqs=[{"coeffs": [-1], "rhs": -1}]),
                        _rule("dec", 1, 0, [{"coeffs": [1], "constant": -1}]),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "per_loc_ranking",
            quick=True,
        )
    )
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_ranking_multi_scc",
            "MultiLocIts::PerLocRanking",
            {
                "its": {
                    "num_locs": 3,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule("setup", 0, 1, [{"coeffs": [1], "constant": 5}]),
                        _rule("bump", 1, 2, [{"coeffs": [1], "constant": 1}], ineqs=[{"coeffs": [-1], "rhs": -1}]),
                        _rule("drop2", 2, 1, [{"coeffs": [1], "constant": -2}]),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "per_loc_ranking",
        )
    )
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_ranking_weighted_2var",
            "MultiLocIts::PerLocRanking",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 2,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule(
                            "r_dec_x",
                            0,
                            1,
                            [{"coeffs": [1, 0], "constant": -1}, {"coeffs": [0, 1], "constant": 1}],
                            ineqs=[{"coeffs": [-1, 0], "rhs": -1}, {"coeffs": [0, -1], "rhs": 0}],
                        ),
                        _rule(
                            "r_dec_y",
                            1,
                            0,
                            [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": -2}],
                            ineqs=[{"coeffs": [-1, 0], "rhs": 0}, {"coeffs": [0, -1], "rhs": -1}],
                        ),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "per_loc_ranking",
        )
    )
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_ranking_var_swap",
            "MultiLocIts::PerLocRanking",
            {
                "its": {
                    "num_locs": 2,
                    "num_vars": 2,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule(
                            "to_y",
                            0,
                            1,
                            [{"coeffs": [1, 0], "constant": 0}, {"coeffs": [1, 0], "constant": 0}],
                            ineqs=[{"coeffs": [-1, 0], "rhs": -1}],
                        ),
                        _rule(
                            "to_x",
                            1,
                            0,
                            [{"coeffs": [0, 1], "constant": -1}, {"coeffs": [0, 1], "constant": 0}],
                            ineqs=[{"coeffs": [0, -1], "rhs": -1}],
                        ),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "per_loc_ranking",
        )
    )

    # 28. Wave 54A MultiLocIts::FinitePathTermination (2)
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_finite_dag_3loc",
            "MultiLocIts::FinitePath",
            {
                "its": {
                    "num_locs": 3,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule("e01", 0, 1, [{"coeffs": [1], "constant": 1}]),
                        _rule("e12", 1, 2, [{"coeffs": [1], "constant": 1}]),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "finite_path_termination",
            quick=True,
        )
    )
    cases.append(
        _ml_case(
            case_cls,
            "w54a_ml_finite_parity_lock",
            "MultiLocIts::FinitePath",
            {
                "its": {
                    "num_locs": 1,
                    "num_vars": 1,
                    "init_loc": 0,
                    "init_constraints": {"ineqs": [], "mods": []},
                    "rules": [
                        _rule(
                            "collatz_odd",
                            0,
                            0,
                            [{"coeffs": [3], "constant": 1}],
                            ineqs=[{"coeffs": [-1], "rhs": -2}],
                            mod_guards=[{"coeffs": [1], "modulus": 2, "residue": 1}],
                        ),
                    ],
                },
                "mode": {"kind": "termination"},
            },
            "terminating",
            "finite_path_termination",
        )
    )

    # 29. Wave 54B L1 -> L0 Stuttering Flattening on PID 342,709,206,928,087 (1)
    flat = ba.flatten_l1_to_l0(342_709_206_928_087)
    if flat is None or not flat.get("pid_dec"):
        raise RuntimeError("flatten_l1_to_l0(342709206928087) failed to encode flat L0 PID")
    l1_init = [2, 3, 5, 7, 11]
    flat_init = [0] * int(flat["flat_width"])
    for orig_v, val in enumerate(l1_init):
        flat_init[int(flat["orig_to_flat"][orig_v])] = val
    flat_init[int(flat["phase_one_var"])] = 1
    flat_init[int(flat["phase_active_var"])] = 0
    cases.append(
        prove_flat_fn(
            "w54b_l1_flatten_342709206928087",
            "FlattenedL1::StutteringL0",
            int(flat["pid_dec"]),
            flat_init,
            int(flat["orig_to_flat"][2]),
            limits=Limits(max_depth=0),
            quick=True,
        )
    )

    # 30. Wave 54B HierarchicalMultiLocIts (4)
    cases.append(
        prove_flat_fn(
            "w54b_hml_pid342709206928087_sv0",
            "HierMultiLocIts::TimerRestore",
            342_709_206_928_087,
            [2, 3, 5, 7, 11],
            0,
            limits=None,
            quick=True,
        )
    )
    cases.append(
        prove_flat_fn(
            "w54b_hml_pid342709206928087_sv2",
            "HierMultiLocIts::GrowingBody",
            342_709_206_928_087,
            [2, 3, 5, 7, 11],
            2,
            limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w54b_hml_two_guard_call_body",
            "HierMultiLocIts::TwoGuardCall",
            (
                Call(
                    ((0,), (), (1,)),
                    (
                        ((4,), (2, 3), (5, 6)),
                        ((5,), (), (4,)),
                        ((6,), (2, 3), (5, 4)),
                        ((5,), (), (6,)),
                    ),
                ),
                ((1,), (), (0,)),
            ),
            [3, 0, 2, 3, 5, 0, 1],
            0,
            limits=None,
            quick=True,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w54b_hml_midpass_zero_drop",
            "HierMultiLocIts::MidPassZeroDrop",
            (
                ((0,), (), (1,)),
                Call(
                    ((2,), (), (3,)),
                    (
                        ((1, 4), (), (5,)),
                        ((5,), (), (1, 4)),
                        ((4,), (1,), (5,)),
                        ((5,), (), (1, 4)),
                    ),
                ),
                ((1,), (), (0,)),
                ((3,), (), (2,)),
            ),
            [2, 3, 5, 0, 7, 0],
            0,
            limits=None,
            quick=True,
        )
    )

    return cases
