"""Flat axioms, hierarchical/past/basin/CALL infinite-ray, phase atlas, and Universal L0/CTS corpus."""

from __future__ import annotations

import re
from collections.abc import Callable
from pathlib import Path
from typing import Any

import blind_tipl as ba
from blind_tipl import Call, Limits

L0 = Limits(max_depth=0)

_PUBLIC_THEOREM_RE = re.compile(r"^\s*theorem\s+([A-Za-z0-9_']+)", re.MULTILINE)
_STEP_OP_ZERO_RE = re.compile(r"^stepOp\d+_zero$")

_TREE_PASS_LINEAR = (
    ((0, 2), (1,), (3,)),
    ((3,), (), (2,)),
    ((1, 2), (), (3,)),
    ((3,), (), (2,)),
    ((1, 2), (), (3,)),
    ((3,), (), (2,)),
)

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

_PROG1_2LAYER_RELAY = [((0, 1), (), ()), ((2,), (), (1,))]
_PROG2_GUARDED_DELTA = [((0, 1), (3,), (2,)), ((3, 2), (), ())]

# Multi-item depth-1 region: (2 || 3); Call((0 || ), [(1 || )]); (3 || 4)
# Compiles to canonical PID 112411361 = (0 || 1); Call((2 || ), [(3 || )]); (1 || 4).
_PREFIX_CALL_SUFFIX_SRC = "(2) -> (3)\nCALL (0) { (1) -> () }\n(3) -> (4)"

# Static witness for Finite(1) backward uniqueness (no Rust Lean 4 FiniteExact exporter).
_LEAN_PID19_FINITE1 = """\
-- Blind v2.2.0 Zero-Axiom Lean 4.37.0 Certificate: PID 19 Finite(1) Backward Uniqueness at [0, 1]
-- Proves ∀ x0 x1 : Nat, evalCall [x0, x1] = [0, 1] → x0 = 0 ∧ x1 = 1
namespace BlindV220Pid19Finite1

set_option linter.unusedVariables false

def evalOp0 : List Nat → List Nat
  | [x0, x1] => [x0, 0]
  | st => st

def stepBody (st : List Nat) : List Nat :=
  evalOp0 st

def iterBody : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => iterBody n (stepBody st)

def evalCall : List Nat → List Nat
  | [x0, x1] =>
    if x0 > 0 then
      match iterBody x0 [x0, x1] with
      | [y0, y1] => [y0 - x0, y1]
      | st => st
    else
      [x0, x1]
  | st => st

private theorem iterBody_zero (n tv : Nat) :
    iterBody n [tv, 0] = [tv, 0] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [iterBody, stepBody, evalOp0]
    exact ih

theorem pid19_finite_unique (x0 x1 : Nat) (h : evalCall [x0, x1] = [0, 1]) :
    x0 = 0 ∧ x1 = 1 := by
  cases x0 with
  | zero =>
    simp only [evalCall] at h
    split at h
    case isTrue => omega
    simp only [List.cons.injEq, and_true] at h
    rcases h with ⟨_, h1⟩
    exact ⟨rfl, h1⟩
  | succ n =>
    simp only [evalCall] at h
    split at h
    case isFalse => omega
    have hiter : iterBody (n + 1) [n + 1, x1] = [n + 1, 0] := by
      simp only [iterBody, stepBody, evalOp0]
      exact iterBody_zero n (n + 1)
    rw [hiter] at h
    dsimp only at h
    simp only [List.cons.injEq, and_true] at h
    omega

end BlindV220Pid19Finite1
"""

_FLAT_PID_SPECS: tuple[tuple[str, str, int, list[int], int, bool], ...] = (
    ("farkas_pid2", "FarkasDual", 2, [10, 4], 0, True),
    ("octagon_pid2761", "OctagonInvariant", 2761, [10, 2, 2], 0, True),
    ("octagon_pid1502851", "OctagonInvariant", 1_502_851, [2, 3, 1], 0, False),
    ("euclidean_periodic_pid1223239", "EuclideanDivisibility::Periodic", 1_223_239, [1, 3, 2], 2, False),
    ("euclidean_periodic_pid2449291", "EuclideanDivisibility::Periodic", 2_449_291, [1, 5, 2], 2, False),
    ("euclidean_sawtooth_pid1908943", "EuclideanDivisibility::SawtoothCycle", 1_908_943, [1, 2, 100, 3], 2, False),
    ("periodic_orbit_pid7354737_p9", "PeriodicOrbit", 7_354_737, [5, 7, 11, 13], 0, True),
    ("periodic_orbit_pid7354737_p6", "PeriodicOrbit", 7_354_737, [5, 1, 5, 1], 0, False),
    ("positive_regime_pid3342217", "PositiveRegimeLock", 3_342_217, [1, 1, 1, 1], 2, False),
    ("positive_regime_pid6686005", "PositiveRegimeLock", 6_686_005, [1, 1, 1, 1], 2, False),
    ("periodic_stride_pid10061672", "PeriodicAffineStride", 10_061_672, [2, 3, 5, 7], 0, False),
    ("periodic_stride_pid20598152", "PeriodicAffineStride", 20_598_152, [1, 6, 4, 1, 2], 0, False),
    ("periodic_stride_pid34904462", "PeriodicAffineStride", 34_904_462, [2, 3, 5, 7, 11], 0, False),
    ("modular_epoch_pid7354741", "ModularEpochReturn", 7_354_741, [1, 6, 4, 1], 0, False),
    ("modular_epoch_pid12160868", "ModularEpochReturn", 12_160_868, [2, 3, 5, 7], 0, False),
    ("modular_epoch_pid67504929", "ModularEpochReturn", 67_504_929, [2, 3, 5, 7, 11], 0, False),
    ("modular_epoch_pid68090162", "ModularEpochReturn", 68_090_162, [3, 2, 2, 2, 2], 0, False),
    ("sink_projected_pid12315829", "SinkProjected(ModularEpochReturn)", 12_315_829, [1, 6, 4, 1, 2], 0, False),
    ("sink_projected_pid13015669", "SinkProjected(ModularEpochReturn)", 13_015_669, [1, 6, 4, 1, 2], 0, False),
    ("w58_prime_28b_pid268436342", "PrimeFrontier28b::Irreducible", 268_436_342, [3, 2, 2, 2, 2], 0, False),
    ("w58_prime_29b_pid536871006", "PrimeFrontier29b::Irreducible", 536_871_006, [3, 2, 2, 2, 2, 2, 2], 0, False),
    ("w58_prime_30b_pid1073742126", "PrimeFrontier30b::Irreducible", 1_073_742_126, [2, 2, 2, 2, 2, 2, 2], 0, False),
    ("v320_mod_cone_pid412536175_m3", "ModularConeRouter::Mod3", 412_536_175, [2, 2, 2, 2], 0, False),
    ("v320_mod_cone_pid412536175_m9", "ModularConeRouter::Mod9", 412_536_175, [3, 2, 2, 2], 0, False),
    ("v320_hom_scale_pid939881167", "HomogeneousScaling::4xP7", 939_881_167, [3, 2, 2, 2], 0, False),
    ("v320_chunked264_pid1427395282", "ChunkedPrefix264::GuardLock", 1_427_395_282, [2, 3, 5, 7, 11], 0, False),
)

_FLAT_ENCODED_SPECS: tuple[tuple[str, str, tuple[Any, ...], list[int], int], ...] = (
    ("farkas_3var_delta", "FarkasDual", (((0, 1), (), (2,)),), [10, 4, 0], 0),
    ("octagon_coupled_2delta", "OctagonInvariant", (((0, 1), (), (2,)), ((2, 3), (), (1,))), [10, 2, 0, 3], 0),
    ("pass_linear_2x0_minus_x1", "PassLinearInvariant", _TREE_PASS_LINEAR, [100_000, 150_000, 1, 0], 0),
    (
        "no_reachable_consumer_flat",
        "NoReachableConsumer",
        (((0,), (2,), (1,)), ((1,), (), (0, 3)), ((3,), (), (1,))),
        [5, 3, 0, 0],
        0,
    ),
    (
        "recurrent_guard_lock_flat",
        "RecurrentGuardLock",
        (((1,), (), ()), ((0, 2), (1, 3), (4,))),
        [2, 3, 10, 5, 0],
        0,
    ),
)

_HIER_ENCODED_SPECS: tuple[tuple[str, str, tuple[Any, ...], list[int], int], ...] = (
    (
        "hier_depth1_no_reachable_consumer",
        "Hierarchical(depth>=1)",
        (Call(((0,), (), (1,)), (((3,), (), (4,)),)), Call(((5,), (6,), ()), (((4,), (), ()),))),
        [2, 0, 1, 3, 5, 0, 1],
        4,
    ),
    (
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
    ),
    (
        "hier_depth1_periodic_oscillator",
        "Hierarchical(depth>=1)",
        (
            Call(((0,), (), (1,)), (((2,), (), (3,)), ((4,), (), (2,)), ((3,), (), (4,)))),
            ((1,), (), (0,)),
        ),
        [1, 0, 5, 0, 7],
        2,
    ),
)

_REAL_PID_BASINS: tuple[tuple[str, int, list[int]], ...] = (
    ("w64b_basin_pid4", 4, [13, 11, 9]),
    ("w64b_basin_pid6", 6, [13, 11, 9, 7]),
    ("w64b_basin_pid10", 10, [13, 11, 9, 7]),
    ("w64b_basin_pid12", 12, [13, 11, 9, 7, 5]),
    ("w64b_basin_pid16", 16, [13, 11, 9, 7, 5]),
    ("w64b_basin_pid22", 22, [13, 11, 9, 7]),
    ("w68_basin_pid28", 28, [13, 11, 9, 7, 5]),
    ("w68_basin_pid38", 38, [13, 11, 9, 7]),
)

_W71_ATLAS_PIDS: tuple[int, ...] = (2, 8, 6399, 7303, 7627, 2402, 1771, 28, 38, 1_223_239)


def count_named_theorems(lean_src: str, *, exclude_step_op_zero: bool = False) -> list[str]:
    """Extract all public named `theorem` identifiers from a standalone Lean 4 file."""
    names = _PUBLIC_THEOREM_RE.findall(lean_src)
    if exclude_step_op_zero:
        return [n for n in names if not _STEP_OP_ZERO_RE.match(n)]
    return names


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
    if not rep.get("proven") or rep.get("axiom") != "BackwardBasinSaturation" or not rep.get("lean4"):
        raise RuntimeError(f"backward_basin_prove failed for {name}: {rep}")
    return case_cls(name=name, family=family, lean_src=rep["lean4"], quick=quick)


def _call_infinite_ray_case(
    case_cls: Callable[..., Any],
    name: str,
    family: str,
    program: int | str,
    state: list[int],
    theorem_name: str,
    *,
    quick: bool = False,
) -> Any:
    rep = ba.export_lean4_call_infinite_ray(
        program, state, limits="canonical", theorem_name=theorem_name
    )
    if not rep.get("certified") or not rep.get("lean4"):
        raise RuntimeError(
            f"export_lean4_call_infinite_ray failed for {name} (program={program}): {rep}"
        )
    return case_cls(name=name, family=family, lean_src=str(rep["lean4"]), quick=quick)


def build_hier_past_and_basin_cases(
    case_cls: Callable[..., Any], *, quick: bool = False
) -> list[Any]:
    """Generate Axiom 17 ConeRouterLock, Axiom 18 BackwardBasinSaturation, and HierPast CALL cases."""
    cases: list[Any] = [
        _cone_router_case(
            case_cls, "w64b_cone_router_period3_rot", "ConeRouterLock::Period3",
            _PERIOD3_ROT_OPS, [1, 2, 3, 0, 0], 0, quick=True,
        ),
        _basin_case(
            case_cls, "w64b_basin_prog1_2layer_relay", "BackwardBasinSaturation::Relay2",
            _PROG1_2LAYER_RELAY, [9, 3, 4], 0, quick=True,
        ),
        _call_infinite_ray_case(
            case_cls, "w68_hier_past_pid19_ray", "HierPast::InfiniteRay",
            19, [0, 0], "pid19_infinite_predecessors", quick=True,
        ),
        _call_infinite_ray_case(
            case_cls, "w68_hier_past_pid21_ray", "HierPast::InfiniteRay",
            21, [0, 3, 0], "pid21_infinite_predecessors", quick=True,
        ),
    ]
    if quick:
        return cases

    cases.append(
        _cone_router_case(
            case_cls, "w64b_cone_router_branched_2cone", "ConeRouterLock::Branched2Cone",
            _BRANCHED_2CONE_OPS, [1, 10, 5, 0, 0, 0], 0,
        )
    )
    cases.append(
        _basin_case(
            case_cls, "w64b_basin_prog2_guarded_delta", "BackwardBasinSaturation::Guarded",
            _PROG2_GUARDED_DELTA, [7, 4, 2, 5], 0,
        )
    )
    for name, pid, init in _REAL_PID_BASINS:
        cases.append(_basin_case(case_cls, name, "BackwardBasinSaturation::RealPID", pid, init, 0))

    cases.append(
        _call_infinite_ray_case(
            case_cls, "w68_hier_past_pid20_ray", "HierPast::InfiniteRay",
            20, [0, 1, 0], "pid20_infinite_predecessors",
        )
    )
    cases.append(
        _call_infinite_ray_case(
            case_cls, "w68_hier_past_pid41_ray", "HierPast::InfiniteRay",
            41, [0, 0, 0], "pid41_infinite_predecessors",
        )
    )
    cases.append(
        case_cls(
            name="w68_hier_past_pid19_finite1",
            family="HierPast::FiniteExact",
            lean_src=_LEAN_PID19_FINITE1,
        )
    )
    compiled_multi = ba.compile_tipl_source(
        _PREFIX_CALL_SUFFIX_SRC, limits="canonical", reduce_l1=False
    )
    cases.append(
        _call_infinite_ray_case(
            case_cls, "w68_hier_past_prefix_call_suffix", "HierPast::MultiItemRay",
            int(compiled_multi["pid"]), [0, 0, 0, 0, 5], "prefix_call_suffix_infinite_ray",
        )
    )
    return cases


def _load_l1h1_d0_decidable_lean4() -> str:
    rs_path = (
        Path(__file__).resolve().parents[2]
        / "crates"
        / "blind-core"
        / "src"
        / "hierarchy"
        / "l1h1_d0_decidable_lean4.rs"
    )
    txt = rs_path.read_text(encoding="utf-8")
    m = re.search(r'r#"(.*?)"#', txt, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not extract Lean 4 module from {rs_path}")
    return m.group(1)


def build_flat_and_hier_cases(
    case_cls: Callable[..., Any],
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 60 flat, Petri, hierarchical, parametric, universal, cone, basin, and CALL-past cases."""
    cases: list[Any] = [
        prove_flat_fn(name, family, pid, init, sv, limits=L0, quick=is_q)
        for name, family, pid, init, sv, is_q in _FLAT_PID_SPECS
        if not quick or is_q
    ]
    cases.append(
        prove_flat_fn(
            "hier_pid7900273_mod", "Hierarchical(depth>=1)", 7_900_273, [2, 1, 3, 7], 2, limits=None, quick=True
        )
    )
    cases.append(
        prove_flat_fn(
            "split_bundle_farkas_pid2", "ComparatorSplit(Spec+Proof)", 2, [10, 4], 0,
            parametric=True, split_spec=True, quick=True,
        )
    )

    for preset, is_q in (("minsky_add", True), ("minsky_double", False)):
        if quick and not is_q:
            continue
        uni = ba.build_universal_l0(lean4=True, preset=preset)
        if not uni.get("lean4"):
            raise RuntimeError(f"build_universal_l0(preset={preset}) emitted no Lean 4 proof")
        cases.append(
            case_cls(name=f"w49_universal_{preset}", family="BlindUniversal", lean_src=uni["lean4"], quick=is_q)
        )

    cases.extend(build_hier_past_and_basin_cases(case_cls, quick=quick))
    cases.append(
        case_cls(
            name="v310_l1h1_d0_single_op_decidable",
            family="L1H1D0::DecidableDichotomy",
            lean_src=_load_l1h1_d0_decidable_lean4(),
            quick=True,
        )
    )
    if quick:
        return cases

    for name, family, tree, init, sv in _FLAT_ENCODED_SPECS:
        cases.append(encode_and_prove_fn(name, family, tree, init, sv))

    # Lowered Petri Nets (3)
    pc = ba.lower_petri_net(
        [("ProdReady", 100), ("Buffer", 5), ("ConsReady", 100), ("Done", 1)],
        [
            ("Produce", [("ProdReady", 1)], [("Buffer", 1), ("ProdReady", 1)]),
            ("Consume", [("Buffer", 1), ("ConsReady", 1)], [("Done", 1), ("ConsReady", 1)]),
        ],
    )
    cases.append(
        prove_flat_fn(
            "petri_producer_consumer_done", "PetriNetLowered",
            int(pc["pid"]), [int(x) for x in pc["initial"]], pc["place_to_var"]["Done"],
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
            prove_flat_fn(
                f"petri_enzymatic_dimer_{place.lower()}", "PetriNetLowered",
                int(dm["pid"]), [int(x) for x in dm["initial"]], dm["place_to_var"][place],
            )
        )

    for name, family, tree, init, sv in _HIER_ENCODED_SPECS:
        cases.append(encode_and_prove_fn(name, family, tree, init, sv, limits=None))

    # Parametric & additional ComparatorSplit bundles (5)
    cases.append(prove_flat_fn("parametric_farkas_pid2", "Parametric::FarkasDual", 2, [10, 4], 0, parametric=True))
    cases.append(
        prove_flat_fn("parametric_octagon_pid2761", "Parametric::OctagonInvariant", 2761, [10, 2, 2], 0, parametric=True)
    )
    cases.append(
        encode_and_prove_fn(
            "parametric_pass_linear", "Parametric::PassLinearInvariant",
            _TREE_PASS_LINEAR, [100_000, 150_000, 1, 0], 0, parametric=True,
        )
    )
    cases.append(
        prove_flat_fn(
            "split_bundle_octagon_pid2761", "ComparatorSplit(Spec+Proof)", 2761, [10, 2, 2], 0,
            parametric=True, split_spec=True,
        )
    )
    cases.append(
        prove_flat_fn(
            "split_bundle_hier_pid7900273", "ComparatorSplit(Spec+Proof)", 7_900_273, [2, 1, 3, 7], 2,
            limits=None, split_spec=True,
        )
    )
    return cases


def build_w70_hier_basin_cases(case_cls: Callable[..., Any], *, quick: bool = False) -> list[Any]:
    """Generate 3+ live Wave 70 Hierarchical Axiom 18 proofs (Stuttering + DirectCall)."""
    pid_direct_g, _ = ba.encode(
        (((0,), (), (1,)), Call(((2,), (3,), ()), (((4,), (), (1,)),)), ((0, 1), (), ())),
        index_to_name=True,
    )
    pid_direct_u, _ = ba.encode(
        (((0,), (), (1,)), Call(((2,), (), ()), (((3,), (), (1,)),)), ((0, 1), (), ())),
        index_to_name=True,
    )
    specs: list[tuple[str, int, list[int], int, bool]] = [
        ("w70_hier_basin_pid21_stutter", 21, [2, 1, 3], 1, True),
        ("w70_hier_basin_direct_guarded", int(pid_direct_g), [1, 5, 2, 1, 2], 1, True),
        ("w70_hier_basin_direct_unguarded", int(pid_direct_u), [1, 5, 2, 2], 1, False),
        ("w70_hier_basin_pid20_guard", 20, [2, 1, 3], 1, False),
    ]
    cases: list[Any] = []
    for name, pid, initial, sv, is_quick in specs:
        if quick and not is_quick:
            continue
        rep = ba.hier_backward_basin_prove(pid, initial, stop_variable=sv, lean4=True)
        if rep and rep.get("proven") and rep.get("lean4"):
            path = str(rep.get("path", "HierBasin"))
            cases.append(
                case_cls(name=name, family=f"W70::HierAxiom18::{path}", lean_src=str(rep["lean4"]), quick=is_quick)
            )
    min_needed = 2 if quick else 3
    if len(cases) < min_needed:
        raise RuntimeError(f"Expected >= {min_needed} W70 HierAxiom18 proofs, got {len(cases)}")
    return cases


def build_w71_phase_atlas_cases(case_cls: Callable[..., Any], *, quick: bool = False) -> list[Any]:
    """Generate 11+ live Wave 71 parametric global PhaseAtlas proofs."""
    cases: list[Any] = []
    pids = (2, 8, 6399) if quick else _W71_ATLAS_PIDS
    per_pid_cap = 1 if quick else 3

    for pid in pids:
        rep = ba.build_phase_atlas(pid, stop_variable=0, limits="l0", lean4=True, smt2=False)
        if not rep:
            continue
        for idx, src in enumerate((rep.get("lean4") or [])[:per_pid_cap]):
            cases.append(
                case_cls(
                    name=f"w71_phase_atlas_pid{pid}_r{idx}",
                    family="W71::PhaseAtlas::Parametric",
                    lean_src=str(src),
                    quick=pid in (2, 8, 6399) and idx == 0,
                )
            )

    if not quick and len(cases) < 11:
        rep = ba.build_phase_atlas([((0, 1), (), (2,))], stop_variable=0, limits="l0", lean4=True, smt2=False)
        if rep and rep.get("lean4"):
            cases.append(
                case_cls(
                    name="w71_phase_atlas_ops_delta_r0",
                    family="W71::PhaseAtlas::Parametric",
                    lean_src=str(rep["lean4"][0]),
                )
            )

    min_needed = 2 if quick else 11
    if len(cases) < min_needed:
        raise RuntimeError(f"Expected >= {min_needed} W71 PhaseAtlas proofs, got {len(cases)}")
    return cases


def build_w74_universal_cts_case(case_cls: Callable[..., Any]) -> tuple[Any, dict[str, Any]]:
    """Generate the Wave 74 785-bit guardless UniversalCTS L0 standalone Lean 4.37.0 proof."""
    if not hasattr(ba, "build_universal_cts_l0"):
        raise RuntimeError(
            "blind_tipl.build_universal_cts_l0 is unavailable; install/build v2.4.0 bindings first."
        )
    rep = ba.build_universal_cts_l0(lean4=True)
    lean_src = rep.get("lean4")
    if not lean_src:
        raise RuntimeError("build_universal_cts_l0(lean4=True) returned no Lean 4 source")
    pid_bits = int(rep.get("pid_bits", 0))
    if pid_bits != 785:
        raise RuntimeError(f"Expected 785-bit UniversalCTS L0 record, got {pid_bits} bits")

    major_theorems = count_named_theorems(lean_src, exclude_step_op_zero=True)
    all_theorems = count_named_theorems(lean_src, exclude_step_op_zero=False)
    if len(major_theorems) < 18:
        raise RuntimeError(
            f"Expected >= 18 named core/gadget theorems in BlindUniversalCTS, got {len(major_theorems)}"
        )
    case = case_cls(
        name="w74_universal_cts_l0_785b",
        family="W74::UniversalCTS::785b",
        lean_src=str(lean_src),
        quick=True,
    )
    meta = {
        "pid": str(rep.get("pid", "")),
        "pid_bits": pid_bits,
        "ops_count": int(rep.get("ops_count", 0)),
        "width": int(rep.get("width", 0)),
        "guard_count": int(rep.get("guard_count", 0)),
        "named_core_theorems": len(major_theorems),
        "named_all_theorems": len(all_theorems),
        "core_theorem_names": major_theorems,
    }
    return case, meta
