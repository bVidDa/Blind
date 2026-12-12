"""Wave 49-52 Lean 4.36.0 live-kernel certificate corpus additions (16 theorems -> 61 total)."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba
from blind_tipl import Call
from blind_tipl.bb_bridge import BB_MINI_SUITE, infer_inductive_tape_rules

_SKINNY_4X4 = [
    [1, 0, 1, 1],
    [1, 0, 0, 0],
    [0, 1, 1, 0],
    [1, 0, 1, 0],
]

_MIDORI_4X4 = [
    [0, 1, 1, 1],
    [1, 0, 1, 1],
    [1, 1, 0, 1],
    [1, 1, 1, 0],
]


def _aes_mixcolumns_32x32() -> list[list[int]]:
    m02 = [[0] * 8 for _ in range(8)]
    for r in range(1, 8):
        m02[r][r - 1] = 1
    for r in (0, 1, 3, 4):
        m02[r][7] = 1
    m01 = [[1 if r == c else 0 for c in range(8)] for r in range(8)]
    m03 = [[m02[r][c] ^ m01[r][c] for c in range(8)] for r in range(8)]
    blocks = [
        [m02, m03, m01, m01],
        [m01, m02, m03, m01],
        [m01, m01, m02, m03],
        [m03, m01, m01, m02],
    ]
    mat = [[0] * 32 for _ in range(32)]
    for br in range(4):
        for bc in range(4):
            blk = blocks[br][bc]
            for r in range(8):
                for c in range(8):
                    mat[br * 8 + r][bc * 8 + c] = blk[r][c]
    return mat


def _qdq_2layer_ibp_spec() -> dict[str, Any]:
    return {
        "input_bounds": [[-6, 8], [-4, 10], [-5, 7]],
        "layers": [
            {
                "weights": [
                    [3, -2, 1],
                    [-2, 4, -1],
                    [1, 2, -3],
                    [-1, -1, 3],
                ],
                "bias": [12, 10, 8, 14],
                "shift": 2,
                "round_half_up": False,
                "apply_relu": True,
                "clamp_min": -128,
                "clamp_max": 127,
            },
            {
                "weights": [[2, 1, -1, 2], [-1, 2, 1, -1]],
                "bias": [28, 4],
                "shift": 2,
                "round_half_up": False,
                "apply_relu": False,
                "clamp_min": -128,
                "clamp_max": 127,
            },
        ],
        "unsafe_property": {"clauses": [{"coeffs": [1, 0], "rhs": 0}]},
    }


def _qdq_bab_cancel_spec(coeff0: int) -> dict[str, Any]:
    return {
        "input_bounds": [[-10, 10], [-10, 10]],
        "layers": [
            {
                "weights": [[1, -1], [-1, 1], [1, -1], [0, 0]],
                "bias": [0, 0, 20, 20],
                "shift": 0,
                "round_half_up": False,
                "apply_relu": True,
                "clamp_min": -128,
                "clamp_max": 127,
            },
            {
                "weights": [[1, -1, -1, 1]],
                "bias": [0],
                "shift": 0,
                "round_half_up": False,
                "apply_relu": False,
                "clamp_min": -128,
                "clamp_max": 127,
            },
        ],
        "unsafe_property": {"clauses": [{"coeffs": [coeff0], "rhs": -1}]},
    }


def build_v180_cases(
    case_cls: Callable[..., Any],
    prove_flat_fn: Callable[..., Any],
    encode_and_prove_fn: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 16 Wave 49-52 Lean 4.36.0 certificates across all 4 new exporters + bb_bridge v2."""
    cases: list[Any] = []

    # 19. Wave 49 BlindUniversal (2)
    for preset, is_q in (("minsky_add", True), ("minsky_double", False)):
        if quick and not is_q:
            continue
        uni = ba.build_universal_l0(lean4=True, preset=preset)
        if not uni.get("lean4"):
            raise RuntimeError(f"build_universal_l0(preset={preset}) emitted no Lean 4 proof")
        cases.append(case_cls(name=f"w49_universal_{preset}", family="BlindUniversal", lean_src=uni["lean4"], quick=is_q))

    if quick:
        # Fast representative subset (skips 1.36s AES 32x32 synth & heavy BaB in --quick).
        gf2_rep = ba.synthesize_gf2_xor(_SKINNY_4X4, lean4=True)
        if not gf2_rep.get("lean4"):
            raise RuntimeError("synthesize_gf2_xor emitted no Lean 4 proof for w51_circuit_skinny_4x4")
        cases.append(case_cls(name="w51_circuit_skinny_4x4", family="BlindCircuit::Gf2Xor", lean_src=gf2_rep["lean4"], quick=True))
        mcm_rep = ba.synthesize_mcm_shl([713, 1245, 2039], lean4=True)
        if not mcm_rep.get("lean4"):
            raise RuntimeError("synthesize_mcm_shl emitted no Lean 4 proof")
        cases.append(case_cls(name="w51_circuit_mcm_713_1245_2039", family="BlindCircuit::McmShl", lean_src=mcm_rep["lean4"], quick=True))
        qrep = ba.verify_qdq_int8(_qdq_2layer_ibp_spec(), max_splits=64, smt2=False, lean4=True)
        if qrep["verdict"] != "Safe" or not qrep.get("lean4"):
            raise RuntimeError(f"verify_qdq_int8 emitted no Lean 4 proof: {qrep['verdict']}")
        cases.append(case_cls(name="w52_qdq_2layer_ibp_shift2", family="BlindQdq::IBP", lean_src=qrep["lean4"], quick=True))
        return cases

    # 20. Wave 50 HierarchicalItsSummary (6)
    primes9 = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000023_sv0",
            "HierarchicalItsSummary::SingleStep",
            1_000_000_000_023,
            primes9[:7],
            0,
            limits=None,
            quick=True,
        )
    )
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000067_sv0",
            "HierarchicalItsSummary::DeadCall",
            1_000_000_000_067,
            primes9,
            0,
            limits=None,
        )
    )
    cases.append(
        prove_flat_fn(
            "w50_hier_pid1000000000067_sv4",
            "HierarchicalItsSummary::DeadCall",
            1_000_000_000_067,
            primes9,
            4,
            limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_affine_drain_call",
            "HierarchicalItsSummary::AffineDrain",
            (
                Call(((1,), (), (4,)), (((2,), (), (3, 0)), ((3,), (), (2, 0)))),
                ((4,), (), (1,)),
                ((0, 5), (), (6,)),
                ((6,), (), (5,)),
            ),
            [2, 3, 1, 0, 0, 1, 0],
            0,
            limits=None,
            quick=True,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_divmod_conserve_call",
            "HierarchicalItsSummary::DivMod",
            (
                Call(((0,), (), (5,)), (((2,), (), (1, 4)), ((3,), (), (2,)), ((4,), (), (3,)))),
                ((1,), (), (0, 4)),
                ((4,), (), (0,)),
                ((2,), (), (0, 3)),
            ),
            [7, 0, 0, 1, 0, 0],
            0,
            limits=None,
        )
    )
    cases.append(
        encode_and_prove_fn(
            "w50_hier_divmod_halving_call",
            "HierarchicalItsSummary::DivMod",
            (
                Call(((0,), (), (5,)), (((2,), (), (1, 4)), ((3,), (), (2,)), ((4,), (), (3,)))),
                ((1,), (), (0,)),
                ((2,), (), (3,)),
                ((6,), (), (4, 0)),
                ((4,), (), (6,)),
            ),
            [9, 0, 0, 1, 0, 0, 1],
            0,
            limits=None,
        )
    )

    # 21. Wave 51 BlindCircuit (4)
    for cname, mat, is_q in (
        ("w51_circuit_skinny_4x4", _SKINNY_4X4, True),
        ("w51_circuit_midori_4x4", _MIDORI_4X4, False),
        ("w51_circuit_aes_32x32", _aes_mixcolumns_32x32(), True),
    ):
        gf2_rep = ba.synthesize_gf2_xor(mat, lean4=True)
        if not gf2_rep.get("lean4"):
            raise RuntimeError(f"synthesize_gf2_xor emitted no Lean 4 proof for {cname}")
        cases.append(case_cls(name=cname, family="BlindCircuit::Gf2Xor", lean_src=gf2_rep["lean4"], quick=is_q))

    mcm_rep = ba.synthesize_mcm_shl([713, 1245, 2039], lean4=True)
    if not mcm_rep.get("lean4"):
        raise RuntimeError("synthesize_mcm_shl emitted no Lean 4 proof")
    cases.append(
        case_cls(
            name="w51_circuit_mcm_713_1245_2039",
            family="BlindCircuit::McmShl",
            lean_src=mcm_rep["lean4"],
            quick=True,
        )
    )

    # 22. Wave 52 BlindQdq (3)
    for qname, fam, spec, splits, is_q in (
        ("w52_qdq_2layer_ibp_shift2", "BlindQdq::IBP", _qdq_2layer_ibp_spec(), 64, True),
        ("w52_qdq_bab_cancel_neg", "BlindQdq::BaB", _qdq_bab_cancel_spec(1), 512, True),
        ("w52_qdq_bab_cancel_pos", "BlindQdq::BaB", _qdq_bab_cancel_spec(-1), 512, False),
    ):
        qrep = ba.verify_qdq_int8(spec, max_splits=splits, smt2=False, lean4=True)
        if qrep["verdict"] != "Safe" or not qrep.get("lean4"):
            raise RuntimeError(f"verify_qdq_int8 emitted no Lean 4 proof for {qname}: {qrep['verdict']}")
        cases.append(case_cls(name=qname, family=fam, lean_src=qrep["lean4"], quick=is_q))

    # 23. Wave 52 bb_bridge v2 Inductive Tape-Rule Proof (1)
    bb_inf = infer_inductive_tape_rules(
        BB_MINI_SUITE["bb5_translated_cycler"]["tm"], max_steps=2_000, smt2=False, lean4=True
    )
    if not bb_inf["proven_nonhalt"] or not bb_inf.get("lean4"):
        raise RuntimeError(f"bb_bridge v2 infer_inductive_tape_rules failed: {bb_inf['status']}")
    cases.append(
        case_cls(
            name="w52_bb_v2_inductive_tape_rules",
            family="BBBridge::InductiveTapeV2",
            lean_src=bb_inf["lean4"],
            quick=True,
        )
    )

    return cases
