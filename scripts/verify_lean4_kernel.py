"""Live real-kernel Lean 4 verifier across ALL Blind proof families (110 certificates).

Discovers `lean` on PATH, generates Lean 4
certificates spanning every flat, hierarchical, compositional ITS, MultiLocIts, FlattenedL1,
HierarchicalMultiLocIts, parametric, Comparator-split, Petri, NondetIts, BlindUniversal,
BlindCircuit, BlindQdq, BlindBB, PrimeFrontier 28b-30b, ConeRouterLock (Axiom 17),
BackwardBasinSaturation (Axiom 18), HierPast InfiniteRay/FiniteExact, and BB bridge family,
audits ZERO `axiom`/`sorry`/`admit`/Mathlib/`native_decide`, runs the real Lean 4 kernel in
a temporary directory, prints a summary table, and exits 0 iff 100% PASS (`>= 110/110`).
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = Path(__file__).resolve().parent
PYTHON_DIR = REPO_ROOT / "python"
for _p in (str(PYTHON_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_tipl as ba  # noqa: E402
from blind_tipl import Call, Limits, prove_never  # noqa: E402
from blind_tipl.bb_bridge import BB_MINI_SUITE, prove_tm_holdout_nonhalt  # noqa: E402
from lean4_corpus_v180 import build_v180_cases  # noqa: E402
from lean4_corpus_v190 import build_v190_cases  # noqa: E402
from lean4_corpus_v200 import build_v200_cases  # noqa: E402
from lean4_corpus_v210 import build_v210_cases  # noqa: E402
from lean4_v220_certs import build_v220_cases  # noqa: E402

L0 = Limits(max_depth=0)
FORBIDDEN_TOKENS = (
    "axiom ",
    "\naxiom",
    "sorry",
    "admit",
    "import Mathlib",
    "native_decide",
    "unsafe ",
    "implemented_by",
)
SPEC_FORBIDDEN_TACTICS = ("theorem ", ":= by", "omega", "decide", "induction ")


@dataclass(frozen=True)
class LeanCertCase:
    name: str
    family: str
    lean_src: str
    spec_src: str | None = None
    quick: bool = False


@dataclass(frozen=True)
class LeanVerifyResult:
    name: str
    family: str
    passed: bool
    elapsed_ms: float
    lines: int
    error: str = ""


def find_lean_executable() -> Path | None:
    """Locate the Lean executable on PATH or under `~/.elan/bin`."""
    on_path = shutil.which("lean")
    if on_path:
        return Path(on_path)
    cand = Path.home() / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return cand if cand.is_file() else None


def _remap_init(order: dict[int, int], orig: list[int]) -> list[int]:
    out = [0] * len(order)
    for orig_v, canon_v in order.items():
        out[canon_v] = orig[orig_v]
    return out


def _eq(coeffs: list[int], rhs: int) -> list[dict[str, Any]]:
    return [
        {"coeffs": list(coeffs), "rhs": rhs},
        {"coeffs": [-c for c in coeffs], "rhs": -rhs},
    ]


def _audit_lean_source(src: str, *, is_spec: bool = False) -> str | None:
    for lineno, raw in enumerate(src.splitlines(), start=1):
        code = raw.split("--", 1)[0]
        for tok in FORBIDDEN_TOKENS:
            if tok.strip() and tok in code:
                return f"forbidden token {tok!r} on line {lineno}"
        if is_spec:
            for tac in SPEC_FORBIDDEN_TACTICS:
                if tac in code:
                    return f"proof tactic {tac!r} in spec on line {lineno}"
    return None


def _prove_flat_case(
    name: str,
    family: str,
    pid: int,
    init: list[int],
    sv: int,
    *,
    limits: Limits | None = L0,
    parametric: bool = False,
    split_spec: bool = False,
    quick: bool = False,
) -> LeanCertCase:
    res = prove_never(
        pid,
        init,
        sv,
        limits=limits,
        lean4=True,
        parametric=parametric,
        split_spec=split_spec,
    )
    if res is None or not res.get("lean4"):
        raise RuntimeError(f"prove_never returned no Lean 4 proof for {name} (PID {pid})")
    if split_spec:
        spec_src = res.get("lean4_spec")
        proof_src = res.get("lean4_proof")
        if not spec_src or not proof_src:
            raise RuntimeError(f"missing split_spec bundle for {name}")
        return LeanCertCase(
            name=name,
            family=family,
            lean_src=spec_src + "\n\n" + proof_src,
            spec_src=spec_src,
            quick=quick,
        )
    return LeanCertCase(name=name, family=family, lean_src=res["lean4"], quick=quick)


def _encode_and_prove(
    name: str,
    family: str,
    tree: tuple[Any, ...],
    orig_init: list[int],
    orig_sv: int,
    *,
    limits: Limits | None = L0,
    parametric: bool = False,
    split_spec: bool = False,
    quick: bool = False,
) -> LeanCertCase:
    pid, order = ba.encode(tree, limits=limits)
    init = _remap_init(order, orig_init)
    sv = order[orig_sv]
    return _prove_flat_case(
        name,
        family,
        pid,
        init,
        sv,
        limits=limits,
        parametric=parametric,
        split_spec=split_spec,
        quick=quick,
    )


def _build_its_cases() -> list[LeanCertCase]:
    its_specs: list[tuple[str, str, dict[str, Any], bool]] = [
        (
            "its_gap1_nondet_branch_term",
            "NondetIts::RankingTermination",
            {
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
            True,
        ),
        (
            "its_gap2_neg_diff_term",
            "NondetIts::RankingTermination",
            {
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
            False,
        ),
        (
            "its_gap3_mod_parity_term",
            "NondetIts::FiniteStepTermination",
            {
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
            False,
        ),
        (
            "its_gap4_hyperplane_safe",
            "NondetIts::FarkasPolyhedron",
            {
                "vars": ["x", "y"],
                "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
                "rules": [
                    {
                        "name": "step1",
                        "guard": {"ineqs": [], "mods": []},
                        "update": [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 2}],
                    },
                    {
                        "name": "step2",
                        "guard": {"ineqs": [], "mods": []},
                        "update": [{"coeffs": [1, 0], "constant": 2}, {"coeffs": [0, 1], "constant": 4}],
                    },
                ],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [
                        {"ineqs": [{"coeffs": [2, -1], "rhs": -1}], "mods": []},
                        {"ineqs": [{"coeffs": [-2, 1], "rhs": -1}], "mods": []},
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
                "rules": [
                    {
                        "name": "shift36",
                        "guard": {"ineqs": [], "mods": []},
                        "update": [{"coeffs": [1, 0], "constant": 3}, {"coeffs": [0, 1], "constant": 6}],
                    }
                ],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [
                        {"ineqs": [], "mods": [{"coeffs": [1, 1], "modulus": 3, "residue": 0}]}
                    ],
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
                    {
                        "name": "inc_both",
                        "guard": {"ineqs": [{"coeffs": [1, 0], "rhs": 9}], "mods": []},
                        "update": [{"coeffs": [1, 0], "constant": 1}, {"coeffs": [0, 1], "constant": 1}],
                    },
                    {
                        "name": "dec_both",
                        "guard": {"ineqs": [{"coeffs": [0, -1], "rhs": -1}], "mods": []},
                        "update": [{"coeffs": [1, 0], "constant": -1}, {"coeffs": [0, 1], "constant": -1}],
                    },
                ],
                "query": {
                    "kind": "safety",
                    "unsafe_disjuncts": [
                        {"ineqs": [{"coeffs": [-1, 0], "rhs": -11}], "mods": []},
                        {"ineqs": [{"coeffs": [-1, 1], "rhs": -1}], "mods": []},
                    ],
                },
            },
            False,
        ),
    ]
    out: list[LeanCertCase] = []
    for name, family, spec, is_quick in its_specs:
        rep = ba.verify_its(spec, smt2=False, lean4=True)
        if not rep.get("lean4"):
            raise RuntimeError(f"verify_its returned no Lean 4 proof for {name}: {rep['status']}")
        out.append(LeanCertCase(name=name, family=family, lean_src=rep["lean4"], quick=is_quick))
    return out


def build_certificate_corpus(*, quick: bool = False) -> list[LeanCertCase]:
    """Generate 110 Lean 4 formal certificates (or 18 fast representative certs when `quick=True`)."""
    if quick:
        cases: list[LeanCertCase] = [
            _prove_flat_case("farkas_pid2", "FarkasDual", 2, [10, 4], 0, quick=True),
            _prove_flat_case("octagon_pid2761", "OctagonInvariant", 2761, [10, 2, 2], 0, quick=True),
            _prove_flat_case("periodic_orbit_pid7354737_p9", "PeriodicOrbit", 7_354_737, [5, 7, 11, 13], 0, quick=True),
            _prove_flat_case(
                "hier_pid7900273_mod",
                "Hierarchical(depth>=1)",
                7_900_273,
                [2, 1, 3, 7],
                2,
                limits=None,
                quick=True,
            ),
            _prove_flat_case(
                "split_bundle_farkas_pid2",
                "ComparatorSplit(Spec+Proof)",
                2,
                [10, 4],
                0,
                parametric=True,
                split_spec=True,
                quick=True,
            ),
        ]
        bb_cert = prove_tm_holdout_nonhalt(BB_MINI_SUITE["bb6_counter_bouncer_linear"], smt2=False, lean4=True)
        if not bb_cert["proven_nonhalt"] or not bb_cert.get("lean4"):
            raise RuntimeError(f"bb_bridge quick case failed: {bb_cert['status']}")
        cases.append(
            LeanCertCase(
                name="bb48_bb6_counter_bouncer_linear",
                family="BBBridge::LinearBouncer",
                lean_src=bb_cert["lean4"],
                quick=True,
            )
        )
        cases.extend(build_v180_cases(LeanCertCase, _prove_flat_case, _encode_and_prove, quick=True))
        cases.extend(build_v190_cases(LeanCertCase, _prove_flat_case, _encode_and_prove, quick=True))
        cases.extend(build_v200_cases(LeanCertCase, _prove_flat_case, quick=True))
        cases.extend(build_v210_cases(LeanCertCase, quick=True))
        cases.extend(build_v220_cases(LeanCertCase, quick=True))
        return cases

    cases = []

    # 1. Flat FarkasDual (2)
    cases.append(_prove_flat_case("farkas_pid2", "FarkasDual", 2, [10, 4], 0, quick=True))
    cases.append(
        _encode_and_prove(
            "farkas_3var_delta",
            "FarkasDual",
            (((0, 1), (), (2,)),),
            [10, 4, 0],
            0,
        )
    )

    # 2. Flat OctagonInvariant (3)
    cases.append(_prove_flat_case("octagon_pid2761", "OctagonInvariant", 2761, [10, 2, 2], 0, quick=True))
    cases.append(
        _encode_and_prove(
            "octagon_coupled_2delta",
            "OctagonInvariant",
            (((0, 1), (), (2,)), ((2, 3), (), (1,))),
            [10, 2, 0, 3],
            0,
        )
    )
    cases.append(_prove_flat_case("octagon_pid1502851", "OctagonInvariant", 1_502_851, [2, 3, 1], 0))

    # 3. Flat PassLinearInvariant (1)
    tree_pl = (
        ((0, 2), (1,), (3,)),
        ((3,), (), (2,)),
        ((1, 2), (), (3,)),
        ((3,), (), (2,)),
        ((1, 2), (), (3,)),
        ((3,), (), (2,)),
    )
    cases.append(
        _encode_and_prove(
            "pass_linear_2x0_minus_x1",
            "PassLinearInvariant",
            tree_pl,
            [100_000, 150_000, 1, 0],
            0,
            quick=True,
        )
    )

    # 4. Flat NoReachableConsumer (1)
    cases.append(
        _encode_and_prove(
            "no_reachable_consumer_flat",
            "NoReachableConsumer",
            (((0,), (2,), (1,)), ((1,), (), (0, 3)), ((3,), (), (1,))),
            [5, 3, 0, 0],
            0,
        )
    )

    # 5. Flat RecurrentGuardLock (1)
    cases.append(
        _encode_and_prove(
            "recurrent_guard_lock_flat",
            "RecurrentGuardLock",
            (((1,), (), ()), ((0, 2), (1, 3), (4,))),
            [2, 3, 10, 5, 0],
            0,
        )
    )

    # 6. EuclideanDivisibility::Periodic (2)
    cases.append(
        _prove_flat_case(
            "euclidean_periodic_pid1223239",
            "EuclideanDivisibility::Periodic",
            1_223_239,
            [1, 3, 2],
            2,
            quick=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "euclidean_periodic_pid2449291",
            "EuclideanDivisibility::Periodic",
            2_449_291,
            [1, 5, 2],
            2,
        )
    )

    # 7. EuclideanDivisibility::SawtoothCycle (1)
    cases.append(
        _prove_flat_case(
            "euclidean_sawtooth_pid1908943",
            "EuclideanDivisibility::SawtoothCycle",
            1_908_943,
            [1, 2, 100, 3],
            2,
        )
    )

    # 8. Flat PeriodicOrbit (2)
    cases.append(
        _prove_flat_case("periodic_orbit_pid7354737_p9", "PeriodicOrbit", 7_354_737, [5, 7, 11, 13], 0)
    )
    cases.append(
        _prove_flat_case("periodic_orbit_pid7354737_p6", "PeriodicOrbit", 7_354_737, [5, 1, 5, 1], 0)
    )

    # 9. Flat PositiveRegimeLock (2)
    cases.append(
        _prove_flat_case("positive_regime_pid3342217", "PositiveRegimeLock", 3_342_217, [1, 1, 1, 1], 2)
    )
    cases.append(
        _prove_flat_case("positive_regime_pid6686005", "PositiveRegimeLock", 6_686_005, [1, 1, 1, 1], 2)
    )

    # 10. Flat PeriodicAffineStride (3)
    cases.append(
        _prove_flat_case(
            "periodic_stride_pid10061672", "PeriodicAffineStride", 10_061_672, [2, 3, 5, 7], 0
        )
    )
    cases.append(
        _prove_flat_case(
            "periodic_stride_pid20598152", "PeriodicAffineStride", 20_598_152, [1, 6, 4, 1, 2], 0
        )
    )
    cases.append(
        _prove_flat_case(
            "periodic_stride_pid34904462", "PeriodicAffineStride", 34_904_462, [2, 3, 5, 7, 11], 0
        )
    )

    # 11. Flat ModularEpochReturn (4)
    cases.append(
        _prove_flat_case(
            "modular_epoch_pid7354741",
            "ModularEpochReturn",
            7_354_741,
            [1, 6, 4, 1],
            0,
            quick=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "modular_epoch_pid12160868", "ModularEpochReturn", 12_160_868, [2, 3, 5, 7], 0
        )
    )
    cases.append(
        _prove_flat_case(
            "modular_epoch_pid67504929", "ModularEpochReturn", 67_504_929, [2, 3, 5, 7, 11], 0
        )
    )
    cases.append(
        _prove_flat_case(
            "modular_epoch_pid68090162", "ModularEpochReturn", 68_090_162, [3, 2, 2, 2, 2], 0
        )
    )

    # 12. SinkProjected(ModularEpochReturn) (2)
    cases.append(
        _prove_flat_case(
            "sink_projected_pid12315829",
            "SinkProjected(ModularEpochReturn)",
            12_315_829,
            [1, 6, 4, 1, 2],
            0,
            quick=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "sink_projected_pid13015669",
            "SinkProjected(ModularEpochReturn)",
            13_015_669,
            [1, 6, 4, 1, 2],
            0,
        )
    )

    # 13. Lowered Petri Nets (3)
    pc = ba.lower_petri_net(
        [("ProdReady", 100), ("Buffer", 5), ("ConsReady", 100), ("Done", 1)],
        [
            ("Produce", [("ProdReady", 1)], [("Buffer", 1), ("ProdReady", 1)]),
            ("Consume", [("Buffer", 1), ("ConsReady", 1)], [("Done", 1), ("ConsReady", 1)]),
        ],
    )
    cases.append(
        _prove_flat_case(
            "petri_producer_consumer_done",
            "PetriNetLowered",
            int(pc["pid"]),
            [int(x) for x in pc["initial"]],
            pc["place_to_var"]["Done"],
        )
    )
    dm = ba.lower_petri_net(
        {"Monomer": 12, "Dimer": 4, "Active": 2},
        [
            {"name": "dimerize", "inputs": [("Monomer", 2)], "outputs": [("Dimer", 1)]},
            {"name": "dissociate", "inputs": [("Dimer", 1)], "outputs": [("Monomer", 2)]},
            {"name": "activate", "inputs": [("Dimer", 1)], "outputs": [("Dimer", 1), ("Active", 1)]},
        ],
    )
    for place in ("Active", "Dimer"):
        cases.append(
            _prove_flat_case(
                f"petri_enzymatic_dimer_{place.lower()}",
                "PetriNetLowered",
                int(dm["pid"]),
                [int(x) for x in dm["initial"]],
                dm["place_to_var"][place],
            )
        )

    # 14. Hierarchical depth >= 1 (4)
    cases.append(
        _prove_flat_case(
            "hier_pid7900273_mod",
            "Hierarchical(depth>=1)",
            7_900_273,
            [2, 1, 3, 7],
            2,
            limits=None,
            quick=True,
        )
    )
    cases.append(
        _encode_and_prove(
            "hier_depth1_no_reachable_consumer",
            "Hierarchical(depth>=1)",
            (
                Call(((0,), (), (1,)), (((3,), (), (4,)),)),
                Call(((5,), (6,), ()), (((4,), (), ()),)),
            ),
            [2, 0, 1, 3, 5, 0, 1],
            4,
            limits=None,
        )
    )
    cases.append(
        _encode_and_prove(
            "hier_depth1_recurrent_guard_lock",
            "Hierarchical(depth>=1)",
            (
                Call(((0,), (5,), ()), (((4, 6), (), (7,)),)),
                ((1,), (), (2, 3)),
                ((2,), (), (1,)),
                ((3,), (), (1,)),
            ),
            [1, 1, 0, 0, 10, 1, 2, 0],
            4,
            limits=None,
        )
    )
    cases.append(
        _encode_and_prove(
            "hier_depth1_periodic_oscillator",
            "Hierarchical(depth>=1)",
            (
                Call(((0,), (), (1,)), (((2,), (), (3,)), ((4,), (), (2,)), ((3,), (), (4,)))),
                ((1,), (), (0,)),
            ),
            [1, 0, 5, 0, 7],
            2,
            limits=None,
        )
    )

    # 15. Parametric Quantified Lean 4 Proofs (3)
    cases.append(
        _prove_flat_case(
            "parametric_farkas_pid2",
            "Parametric::FarkasDual",
            2,
            [10, 4],
            0,
            parametric=True,
            quick=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "parametric_octagon_pid2761",
            "Parametric::OctagonInvariant",
            2761,
            [10, 2, 2],
            0,
            parametric=True,
        )
    )
    cases.append(
        _encode_and_prove(
            "parametric_pass_linear",
            "Parametric::PassLinearInvariant",
            tree_pl,
            [100_000, 150_000, 1, 0],
            0,
            parametric=True,
        )
    )

    # 16. Comparator-Style Split Spec/Proof Bundles (3)
    cases.append(
        _prove_flat_case(
            "split_bundle_farkas_pid2",
            "ComparatorSplit(Spec+Proof)",
            2,
            [10, 4],
            0,
            parametric=True,
            split_spec=True,
            quick=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "split_bundle_octagon_pid2761",
            "ComparatorSplit(Spec+Proof)",
            2761,
            [10, 2, 2],
            0,
            parametric=True,
            split_spec=True,
        )
    )
    cases.append(
        _prove_flat_case(
            "split_bundle_hier_pid7900273",
            "ComparatorSplit(Spec+Proof)",
            7_900_273,
            [2, 1, 3, 7],
            2,
            limits=None,
            split_spec=True,
        )
    )

    # 17. Wave 46 NondetIts Safety & Termination (6)
    cases.extend(_build_its_cases())

    # 18. Wave 48 bb_bridge Non-Halting Holdout Proofs (2)
    for key, fam, is_q in (
        ("bb6_counter_bouncer_linear", "BBBridge::LinearBouncer", True),
        ("bb6_counter_bouncer_modular", "BBBridge::ModularBouncer", True),
    ):
        cert = prove_tm_holdout_nonhalt(BB_MINI_SUITE[key], smt2=False, lean4=True)
        if not cert["proven_nonhalt"] or not cert.get("lean4"):
            raise RuntimeError(f"bb_bridge failed to prove {key}: {cert['status']}")
        cases.append(LeanCertCase(name=f"bb48_{key}", family=fam, lean_src=cert["lean4"], quick=is_q))

    # 19-23. Wave 49-52 v1.8.0 Exporters (BlindUniversal, HierarchicalItsSummary, BlindCircuit, BlindQdq, bb_bridge v2)
    cases.extend(build_v180_cases(LeanCertCase, _prove_flat_case, _encode_and_prove))

    # 24-30. Wave 54A/54B v1.9.0 Exporters (MultiLocIts, FlattenedL1 Stuttering, HierarchicalMultiLocIts)
    cases.extend(build_v190_cases(LeanCertCase, _prove_flat_case, _encode_and_prove))

    # 31-34. Wave 58-60 v2.0.0 Exporters (External/v3 BlindCircuit, 10 real BlindBB, 28b-30b Prime Frontier)
    cases.extend(build_v200_cases(LeanCertCase, _prove_flat_case))

    # 35-36. Wave 61-64 v2.1.0 Exporters (Axiom 17 ConeRouterLock + Axiom 18 BackwardBasinSaturation)
    cases.extend(build_v210_cases(LeanCertCase))

    # 37. Wave 68 v2.2.0 Exporters (HierPast InfiniteRay/FiniteExact + RealPID BackwardBasinSaturation)
    cases.extend(build_v220_cases(LeanCertCase))

    if quick:
        return [c for c in cases if c.quick]
    return cases


def verify_case_in_lean4(lean_bin: Path, tmp_dir: Path, case: LeanCertCase) -> LeanVerifyResult:
    """Audit tokens and type-check a single certificate in the real Lean 4 kernel."""
    t0 = time.perf_counter()
    lines = case.lean_src.count("\n") + 1

    if case.spec_src is not None:
        audit_spec = _audit_lean_source(case.spec_src, is_spec=True)
        if audit_spec is not None:
            return LeanVerifyResult(
                case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, audit_spec
            )
    audit_err = _audit_lean_source(case.lean_src, is_spec=False)
    if audit_err is not None:
        return LeanVerifyResult(
            case.name, case.family, False, (time.perf_counter() - t0) * 1000.0, lines, audit_err
        )

    files_to_check: list[tuple[str, str]] = []
    if case.spec_src is not None:
        files_to_check.append((f"{case.name}_spec.lean", case.spec_src))
    files_to_check.append((f"{case.name}.lean", case.lean_src))

    for fname, content in files_to_check:
        fpath = tmp_dir / fname
        fpath.write_text(content, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_bin), str(fpath)],
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        if proc.returncode != 0:
            err_msg = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
            return LeanVerifyResult(
                case.name,
                case.family,
                False,
                (time.perf_counter() - t0) * 1000.0,
                lines,
                err_msg[:400],
            )

    return LeanVerifyResult(
        case.name, case.family, True, (time.perf_counter() - t0) * 1000.0, lines
    )


def _default_jobs() -> int:
    return min(12, max(4, os.cpu_count() or 8))


def run_verification(
    *,
    quick: bool = False,
    jobs: int | None = None,
    limit: int | None = None,
    verbose: bool = True,
) -> tuple[list[LeanVerifyResult], str]:
    """Run real-kernel Lean 4 verification across the Blind certificate corpus."""
    lean_bin = find_lean_executable()
    if lean_bin is None:
        raise FileNotFoundError("Lean 4.36.0 executable not found on PATH")
    ver_proc = subprocess.run([str(lean_bin), "--version"], capture_output=True, encoding="utf-8")
    if ver_proc.returncode or not ver_proc.stdout.strip():
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr.strip() or ver_proc.returncode}")
    lean_version = ver_proc.stdout.strip().splitlines()[0]

    cases = build_certificate_corpus(quick=quick)
    if limit is not None and limit > 0:
        cases = cases[:limit]
    eff_jobs = _default_jobs() if jobs is None else jobs
    wall_t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="blind_lean4_") as td:
        tmp_dir = Path(td)
        max_workers = max(1, min(eff_jobs, len(cases)))
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            results = list(pool.map(lambda c: verify_case_in_lean4(lean_bin, tmp_dir, c), cases))
    wall_s = time.perf_counter() - wall_t0

    if verbose:
        print(f"Lean 4 kernel: {lean_version} ({lean_bin}) | workers={max_workers}")
        print(f"{'Certificate':<36} {'Family':<34} {'Lines':>6} {'Time(ms)':>9}  Status")
        print("-" * 98)
        for r in results:
            status = "PASS" if r.passed else f"FAIL: {r.error}"
            print(f"{r.name:<36} {r.family:<34} {r.lines:>6} {r.elapsed_ms:>9.1f}  {status}")
        passed = sum(1 for r in results if r.passed)
        total_ms = sum(r.elapsed_ms for r in results)
        print("-" * 98)
        print(
            f"Summary: {passed}/{len(results)} PASS "
            f"(wall {wall_s:.2f}s, cumulative kernel time {total_ms:.1f} ms)"
        )
    return results, lean_version


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Blind Lean 4 certificates in real Lean 4 kernel.")
    parser.add_argument("--quick", action="store_true", help="Run representative fast subset (16 certs).")
    parser.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="Parallel Lean 4 worker count (default: min(12, cpu_count)).",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Optional cap on number of certificates to check (useful for CLI smoke tests).",
    )
    args = parser.parse_args(argv)

    try:
        results, _ = run_verification(quick=args.quick, jobs=args.jobs, limit=args.limit, verbose=True)
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    passed = sum(1 for r in results if r.passed)
    min_required = 1 if args.quick else 110
    if passed == len(results) and passed >= min_required:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
