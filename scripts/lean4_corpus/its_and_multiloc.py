"""ITS safety/termination, MultiLocIts, HierarchicalMultiLocIts, and L1->L0 reduction corpus."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba
from blind_tipl import Call, Limits

_W69_CURATED_PIDS: tuple[int, ...] = (903, 909, 915, 19, 20, 21, 41, 107, 4291, 260_675, 81_595)


def _eq(coeffs: list[int], rhs: int) -> list[dict[str, Any]]:
    return [{"coeffs": list(coeffs), "rhs": rhs}, {"coeffs": [-c for c in coeffs], "rhs": -rhs}]


def _ineq(coeffs: list[int], rhs: int) -> dict[str, Any]:
    return {"coeffs": coeffs, "rhs": rhs}


def _mod(coeffs: list[int], modulus: int, residue: int) -> dict[str, Any]:
    return {"coeffs": coeffs, "modulus": modulus, "residue": residue}


def _upd(coeffs: list[int], constant: int) -> dict[str, Any]:
    return {"coeffs": coeffs, "constant": constant}


def _ml_rule(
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


def _ml_spec(
    num_locs: int,
    num_vars: int,
    rules: list[dict[str, Any]],
    mode: dict[str, Any],
    *,
    init_ineqs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {
        "its": {
            "num_locs": num_locs,
            "num_vars": num_vars,
            "init_loc": 0,
            "init_constraints": {"ineqs": init_ineqs or [], "mods": []},
            "rules": rules,
        },
        "mode": mode,
    }


def _ml_safety(
    bad_loc: int,
    *,
    bad_ineqs: list[dict[str, Any]] | None = None,
    bad_mods: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {
        "kind": "safety",
        "bad_loc": bad_loc,
        "bad_guard": {"ineqs": bad_ineqs or [], "mods": []},
        "bad_mod_guards": bad_mods or [],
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


def _nondet_rule(
    name: str,
    update: list[dict[str, Any]],
    *,
    ineqs: list[dict[str, Any]] | None = None,
    mods: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    return {"name": name, "guard": {"ineqs": ineqs or [], "mods": mods or []}, "update": update}


def _build_nondet_its_cases(case_cls: Callable[..., Any]) -> list[Any]:
    its_specs: list[tuple[str, str, dict[str, Any], bool]] = [
        (
            "its_gap1_nondet_branch_term",
            "NondetIts::RankingTermination",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": [_ineq([-1, 0], 0), _ineq([0, -1], 0)], "mods": []},
                "rules": [
                    _nondet_rule("r1_dec_x", [_upd([1, 0], -1), _upd([0, 1], 1)], ineqs=[_ineq([-1, 0], -1)]),
                    _nondet_rule("r2_dec_y", [_upd([1, 0], 1), _upd([0, 1], -2)], ineqs=[_ineq([0, -1], -1)]),
                ],
                "query": {"kind": "termination"},
            },
            True,
        ),
        (
            "its_gap2_neg_diff_term",
            "NondetIts::RankingTermination",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": [], "mods": []},
                "rules": [
                    _nondet_rule(
                        "sub_y",
                        [_upd([1, -1], 0), _upd([0, 1], 0)],
                        ineqs=[_ineq([-1, 0], -1), _ineq([0, -1], -1)],
                    )
                ],
                "query": {"kind": "termination"},
            },
            False,
        ),
        (
            "its_gap3_mod_parity_term",
            "NondetIts::FiniteStepTermination",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": [], "mods": []},
                "rules": [
                    _nondet_rule(
                        "collatz_odd",
                        [_upd([3, 0], 1), _upd([0, 1], 1)],
                        ineqs=[_ineq([-1, 0], -2)],
                        mods=[_mod([1, 0], 2, 1)],
                    )
                ],
                "query": {"kind": "termination"},
            },
            False,
        ),
        (
            "its_gap4_hyperplane_safe",
            "NondetIts::FarkasPolyhedron",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
                "rules": [
                    _nondet_rule("step1", [_upd([1, 0], 1), _upd([0, 1], 2)]),
                    _nondet_rule("step2", [_upd([1, 0], 2), _upd([0, 1], 4)]),
                ],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [
                        {"ineqs": [_ineq([2, -1], -1)], "mods": []},
                        {"ineqs": [_ineq([-2, 1], -1)], "mods": []},
                    ],
                },
            },
            False,
        ),
        (
            "its_gap5_divmod_safe",
            "NondetIts::ModularInvariant",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": _eq([1, 0], 1) + _eq([0, 1], 0), "mods": []},
                "rules": [_nondet_rule("shift36", [_upd([1, 0], 3), _upd([0, 1], 6)])],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [{"ineqs": [], "mods": [_mod([1, 1], 3, 0)]}],
                },
            },
            True,
        ),
        (
            "its_octagon_safe",
            "NondetIts::OctagonSafety",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
                "rules": [
                    _nondet_rule("inc_both", [_upd([1, 0], 1), _upd([0, 1], 1)], ineqs=[_ineq([1, 0], 9)]),
                    _nondet_rule("dec_both", [_upd([1, 0], -1), _upd([0, 1], -1)], ineqs=[_ineq([0, -1], -1)]),
                ],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [
                        {"ineqs": [_ineq([-1, 0], -11)], "mods": []},
                        {"ineqs": [_ineq([-1, 1], -1)], "mods": []},
                    ],
                },
            },
            False,
        ),
    ]
    out: list[Any] = []
    for name, family, spec, is_quick in its_specs:
        rep = ba.verify_its(spec, smt2=False, lean4=True)
        if not rep.get("lean4"):
            raise RuntimeError(f"verify_its returned no Lean 4 proof for {name}: {rep['status']}")
        out.append(case_cls(name=name, family=family, lean_src=rep["lean4"], quick=is_quick))
    return out


def _build_multiloc_remaining(case_cls: Callable[..., Any]) -> list[Any]:
    term = {"kind": "termination"}
    specs: list[tuple[str, str, dict[str, Any], str, str]] = [
        (
            "w54a_ml_farkas_three_phase",
            "MultiLocIts::PerLocFarkas",
            _ml_spec(
                3, 2,
                [
                    _ml_rule("phase0_to_1", 0, 1, [_upd([1, 0], 0), _upd([0, 1], 1)]),
                    _ml_rule("phase1_to_2", 1, 2, [_upd([1, 0], 1), _upd([0, 1], 1)]),
                    _ml_rule("phase2_to_0", 2, 0, [_upd([1, 0], 1), _upd([0, 1], 2)]),
                ],
                _ml_safety(1, bad_ineqs=[_ineq([-2, 1], 0)]),
                init_ineqs=_eq([1, 0], 0) + _eq([0, 1], 0),
            ),
            "safe",
            "per_loc_farkas_polyhedron",
        ),
        (
            "w54a_ml_modular_parity",
            "MultiLocIts::PerLocModular",
            _ml_spec(
                2, 1,
                [_ml_rule("to_odd", 0, 1, [_upd([1], 1)]), _ml_rule("to_even", 1, 0, [_upd([1], 1)])],
                _ml_safety(0, bad_mods=[_mod([1], 2, 1)]),
                init_ineqs=_eq([1], 0),
            ),
            "safe",
            "per_loc_modular",
        ),
        (
            "w54a_ml_modular_mod3_multi",
            "MultiLocIts::PerLocModular",
            _ml_spec(
                2, 1,
                [
                    _ml_rule("keep1", 0, 1, [_upd([1], 0)]),
                    _ml_rule("shift2", 0, 1, [_upd([1], 1)]),
                    _ml_rule("ret_from_1", 1, 0, [_upd([1], 3)], mod_guards=[_mod([1], 3, 1)]),
                    _ml_rule("ret_from_2", 1, 0, [_upd([1], 2)], mod_guards=[_mod([1], 3, 2)]),
                ],
                _ml_safety(1, bad_mods=[_mod([1], 3, 0)]),
                init_ineqs=_eq([1], 1),
            ),
            "safe",
            "per_loc_modular",
        ),
        (
            "w54a_ml_ranking_two_phase",
            "MultiLocIts::PerLocRanking",
            _ml_spec(
                2, 1,
                [
                    _ml_rule("check", 0, 1, [_upd([1], 0)], ineqs=[_ineq([-1], -1)]),
                    _ml_rule("dec", 1, 0, [_upd([1], -1)]),
                ],
                term,
            ),
            "terminating",
            "per_loc_ranking",
        ),
        (
            "w54a_ml_ranking_multi_scc",
            "MultiLocIts::PerLocRanking",
            _ml_spec(
                3, 1,
                [
                    _ml_rule("setup", 0, 1, [_upd([1], 5)]),
                    _ml_rule("bump", 1, 2, [_upd([1], 1)], ineqs=[_ineq([-1], -1)]),
                    _ml_rule("drop2", 2, 1, [_upd([1], -2)]),
                ],
                term,
            ),
            "terminating",
            "per_loc_ranking",
        ),
        (
            "w54a_ml_ranking_weighted_2var",
            "MultiLocIts::PerLocRanking",
            _ml_spec(
                2, 2,
                [
                    _ml_rule(
                        "r_dec_x", 0, 1, [_upd([1, 0], -1), _upd([0, 1], 1)],
                        ineqs=[_ineq([-1, 0], -1), _ineq([0, -1], 0)],
                    ),
                    _ml_rule(
                        "r_dec_y", 1, 0, [_upd([1, 0], 1), _upd([0, 1], -2)],
                        ineqs=[_ineq([-1, 0], 0), _ineq([0, -1], -1)],
                    ),
                ],
                term,
            ),
            "terminating",
            "per_loc_ranking",
        ),
        (
            "w54a_ml_ranking_var_swap",
            "MultiLocIts::PerLocRanking",
            _ml_spec(
                2, 2,
                [
                    _ml_rule("to_y", 0, 1, [_upd([1, 0], 0), _upd([1, 0], 0)], ineqs=[_ineq([-1, 0], -1)]),
                    _ml_rule("to_x", 1, 0, [_upd([0, 1], -1), _upd([0, 1], 0)], ineqs=[_ineq([0, -1], -1)]),
                ],
                term,
            ),
            "terminating",
            "per_loc_ranking",
        ),
        (
            "w54a_ml_finite_dag_3loc",
            "MultiLocIts::FinitePath",
            _ml_spec(3, 1, [_ml_rule("e01", 0, 1, [_upd([1], 1)]), _ml_rule("e12", 1, 2, [_upd([1], 1)])], term),
            "terminating",
            "finite_path_termination",
        ),
        (
            "w54a_ml_finite_parity_lock",
            "MultiLocIts::FinitePath",
            _ml_spec(
                1, 1,
                [
                    _ml_rule(
                        "collatz_odd", 0, 0, [_upd([3], 1)],
                        ineqs=[_ineq([-1], -2)], mod_guards=[_mod([1], 2, 1)],
                    )
                ],
                term,
            ),
            "terminating",
            "finite_path_termination",
        ),
    ]
    return [_ml_case(case_cls, n, fam, spec, st, ax) for n, fam, spec, st, ax in specs]


def build_nondet_and_multiloc_cases(
    case_cls: Callable[..., Any],
    prove_flat_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate NondetIts, MultiLocIts, and L1->L0 FlattenedL1 cases."""
    cases: list[Any] = [
        _ml_case(
            case_cls,
            "w54a_ml_octagon_outer_incall",
            "MultiLocIts::PerLocOctagon",
            _ml_spec(
                2, 2,
                [
                    _ml_rule("enter", 0, 1, [_upd([0, 0], 0), _upd([1, 0], 0)]),
                    _ml_rule("work", 1, 1, [_upd([0, 0], 0), _upd([0, 1], 1)]),
                    _ml_rule("ret", 1, 0, [_upd([0, 1], 0), _upd([0, 1], 0)]),
                ],
                _ml_safety(0, bad_ineqs=_eq([1, 0], 0)),
                init_ineqs=[_ineq([-1, 0], -1)],
            ),
            "safe",
            "per_loc_octagon",
            quick=True,
        ),
        prove_flat_fn(
            "w54b_hml_pid342709206928087_sv0", "HierMultiLocIts::TimerRestore",
            342_709_206_928_087, [2, 3, 5, 7, 11], 0, limits=None, quick=True,
        ),
    ]
    if quick:
        return cases

    cases.extend(_build_nondet_its_cases(case_cls))
    cases.extend(_build_multiloc_remaining(case_cls))

    # Wave 54B L1 -> L0 Stuttering Flattening on PID 342,709,206,928,087 (1)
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
            "w54b_l1_flatten_342709206928087", "FlattenedL1::StutteringL0",
            int(flat["pid_dec"]), flat_init, int(flat["orig_to_flat"][2]),
            limits=Limits(max_depth=0),
        )
    )
    return cases


def build_w50_hier_its_cases(
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate Wave 50 HierarchicalItsSummary cases."""
    if quick:
        return []
    cases: list[Any] = []

    # Wave 50 HierarchicalItsSummary (6)
    primes9 = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000023_sv0", "HierarchicalItsSummary::SingleStep",
            1_000_000_000_023, primes9[:7], 0, limits=None,
        )
    )
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000067_sv0", "HierarchicalItsSummary::DeadCall",
            1_000_000_000_067, primes9, 0, limits=None,
        )
    )
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000067_sv4", "HierarchicalItsSummary::DeadCall",
            1_000_000_000_067, primes9, 4, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_affine_drain_call", "HierarchicalItsSummary::AffineDrain",
            (
                Call(((1,), (), (4,)), (((2,), (), (3, 0)), ((3,), (), (2, 0)))),
                ((4,), (), (1,)),
                ((0, 5), (), (6,)),
                ((6,), (), (5,)),
            ),
            [2, 3, 1, 0, 0, 1, 0], 0, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_divmod_conserve_call", "HierarchicalItsSummary::DivMod",
            (
                Call(((0,), (), (5,)), (((2,), (), (1, 4)), ((3,), (), (2,)), ((4,), (), (3,)))),
                ((1,), (), (0, 4)),
                ((4,), (), (0,)),
                ((2,), (), (0, 3)),
            ),
            [7, 0, 0, 1, 0, 0], 0, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_divmod_halving_call", "HierarchicalItsSummary::DivMod",
            (
                Call(((0,), (), (5,)), (((2,), (), (1, 4)), ((3,), (), (2,)), ((4,), (), (3,)))),
                ((1,), (), (0,)),
                ((2,), (), (3,)),
                ((6,), (), (4, 0)),
                ((4,), (), (6,)),
            ),
            [9, 0, 0, 1, 0, 0, 1], 0, limits=None,
        )
    )
    return cases


def build_w54b_hml_cases(
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate Wave 54B & v3.2.0-rc2 HierarchicalMultiLocIts cases."""
    if quick:
        return []
    cases: list[Any] = []

    # Wave 54B HierarchicalMultiLocIts remaining cases (3) + v3.2.0-rc2 L2/L3 (2)
    cases.append(
        prove_flat_fn(
            "w54b_hml_pid342709206928087_sv2", "HierMultiLocIts::GrowingBody",
            342_709_206_928_087, [2, 3, 5, 7, 11], 2, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w54b_hml_two_guard_call_body", "HierMultiLocIts::TwoGuardCall",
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
            [3, 0, 2, 3, 5, 0, 1], 0, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w54b_hml_midpass_zero_drop", "HierMultiLocIts::MidPassZeroDrop",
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
            [2, 3, 5, 0, 7, 0], 0, limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "v320rc2_hml_l2_nested_tree",
            "HierMultiLocIts::L2Tree",
            (
                Call(((0,), (), (1,)), (Call(((2,), (), ()), (((3,), (), ()),)),)),
                ((1,), (), (0, 3)),
                ((3,), (), (0,)),
            ),
            [2, 0, 3, 1],
            0,
            limits=None,
            expected_axiom="HierarchicalMultiLocIts",
        )
    )
    cases.append(
        encode_and_prove_fn(
            "v320rc2_hml_l3_nested_tree",
            "HierMultiLocIts::L3Tree",
            (
                Call(
                    ((0,), (), (1,)),
                    (Call(((2,), (), ()), (Call(((3,), (), ()), (((4,), (), ()),)),)),),
                ),
                ((1,), (), (0, 4)),
                ((4,), (), (0,)),
            ),
            [2, 0, 2, 2, 1],
            0,
            limits=None,
            expected_axiom="HierarchicalMultiLocIts",
        )
    )
    return cases


def build_its_and_multiloc_cases(
    case_cls: Callable[..., Any],
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate NondetIts, HierarchicalItsSummary, MultiLocIts, FlattenedL1, and HierMultiLoc cases."""
    return [
        *build_nondet_and_multiloc_cases(case_cls, prove_flat_fn, quick=quick),
        *build_w50_hier_its_cases(prove_flat_fn, encode_and_prove_fn, quick=quick),
        *build_w54b_hml_cases(prove_flat_fn, encode_and_prove_fn, quick=quick),
    ]


def build_w69_l1_reduce_cases(case_cls: Callable[..., Any], *, quick: bool = False) -> list[Any]:
    """Generate 13+ live Wave 69 `L1 -> L0` reduction proofs spanning all 3 regimes."""
    cases: list[Any] = []
    seen_pids: set[int] = set()
    regimes_seen: set[str] = set()

    def _try_add(pid: int, tag: str | None = None) -> bool:
        if pid in seen_pids:
            return False
        rep = ba.reduce_l1_to_l0(pid, lean4=True)
        if not rep or not rep.get("lean4"):
            return False
        regime = str(rep.get("regime", "L1Reduce"))
        seen_pids.add(pid)
        regimes_seen.add(regime)
        cases.append(
            case_cls(
                name=tag or f"w69_l1_reduce_pid{pid}",
                family=f"W69::L1Reduce::{regime}",
                lean_src=str(rep["lean4"]),
                quick=pid in (19, 903, 260_675),
            )
        )
        return True

    for pid in _W69_CURATED_PIDS:
        _try_add(pid)

    stutter_node = Call(((0,), (), ()), (((1,), (), (2, 3)), ((3,), (), (1,))))
    stutter_pid, _ = ba.encode((stutter_node,), index_to_name=True)
    _try_add(int(stutter_pid), tag="w69_l1_reduce_stutter_inc")

    multi_call_tree = (
        Call(((0,), (), (1,)), (((2,), (), (3,)),)),
        Call(((4,), (), ()), (((3,), (), (5,)),)),
        Call(((0,), (), ()), (((5,), (), ()),)),
    )
    multi_call_pid, _ = ba.encode(multi_call_tree, index_to_name=True)
    if not _try_add(int(multi_call_pid), tag="v320rc2_l1_reduce_multi_call"):
        raise RuntimeError(f"Expected Multi-CALL L1Reduce proof for PID {multi_call_pid}")

    if quick:
        return [c for c in cases if c.quick] or cases[:3]

    for cand in range(22, 1001):
        if len(cases) >= 15 and len(regimes_seen) >= 4:
            break
        _try_add(cand)

    if len(cases) < 15:
        raise RuntimeError(f"Expected >= 15 W69 L1->L0 proofs, got {len(cases)}")
    if len(regimes_seen) < 4:
        raise RuntimeError(f"Expected all 4 W69 regimes, only saw {sorted(regimes_seen)}")
    return cases
