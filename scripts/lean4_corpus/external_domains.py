"""External-domain Lean 4 corpus: BlindCircuit (GF2/MCM), BlindQdq int8, BB bridge, and BlindBB."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import blind_tipl as ba
from blind_tipl.bb_bridge import BB_MINI_SUITE, infer_inductive_tape_rules, prove_tm_holdout_nonhalt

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

_AES_92_OPS: list[tuple[int, int]] = [
    (10, 26), (2, 26), (1, 17), (32, 34), (1, 25), (15, 31), (8, 16), (37, 38),
    (7, 31), (24, 40), (8, 24), (2, 36), (36, 37), (42, 44), (0, 9), (34, 46),
    (41, 47), (10, 18), (9, 17), (18, 50), (3, 27), (32, 37), (52, 53), (11, 19),
    (52, 55), (40, 56), (27, 33), (57, 58), (4, 28), (11, 27), (37, 60), (61, 62),
    (12, 55), (4, 20), (64, 65), (57, 66), (5, 21), (12, 20), (29, 68), (69, 70),
    (5, 13), (6, 72), (14, 30), (6, 74), (22, 75), (22, 30), (7, 77), (76, 78),
    (15, 23), (40, 80), (38, 80), (0, 82), (42, 83), (11, 49), (80, 85), (64, 80),
    (68, 77), (74, 80), (37, 78), (21, 60), (72, 91), (21, 29), (75, 93), (79, 89),
    (88, 94), (43, 49), (81, 83), (65, 93), (92, 99), (63, 87), (54, 86), (35, 43),
    (45, 46), (83, 104), (39, 84), (89, 90), (73, 88), (60, 69), (87, 109), (56, 86),
    (33, 51), (17, 36), (82, 113), (79, 81), (73, 76), (65, 72), (71, 117), (63, 67),
    (54, 59), (35, 51), (45, 48), (39, 41),
]

_AES_92_OUTPUTS: list[int] = [
    123, 122, 121, 120, 119, 118, 116, 115, 84, 114, 112, 111, 110, 71, 108, 107,
    106, 105, 103, 102, 101, 100, 94, 90, 98, 48, 97, 59, 67, 92, 96, 95,
]

_BB_SPECS: tuple[tuple[str, str, str, str], ...] = (
    (
        "w59b_bb_bb6_periodic_p14",
        "BlindBB::PeriodicCycler",
        "1RB0RC_1LA0LA_1RE1LB_1RZ0LC_1RE1RA_1RB1LE",
        "periodic_cycler",
    ),
    (
        "w59b_bb_bb3_trans_l",
        "BlindBB::TranslatedCycler",
        "1RB1LA_0RC0LB_1LA1RZ",
        "translated_cycler",
    ),
    (
        "w59b_bb_bb5_trans_r",
        "BlindBB::TranslatedCycler",
        "1RB1LB_1RE0RE_0RA1LE_1RD1RZ_0LA1LA",
        "translated_cycler",
    ),
    (
        "w59b_bb_tm3x3_trans",
        "BlindBB::TranslatedCycler(3x3)",
        "1RB2LB1RC_0RC2LC1RZ_2RB0LA1RA",
        "translated_cycler",
    ),
    (
        "w59b_bb_bb4_ctl_b2",
        "BlindBB::CTL(BB4)",
        "1RB1RD_1LC1RZ_1RD1LB_0LB0RA",
        "ctl",
    ),
    (
        "w59b_bb_bb4_ctl_b1",
        "BlindBB::CTL(BB4)",
        "1RB1RD_1LD1LC_1RZ1LC_0RA0LB",
        "ctl",
    ),
    (
        "w59b_bb_bb5_ctl_b2",
        "BlindBB::CTL(BB5)",
        "1RB0LD_1RE1RE_0LD1RA_0LA1LA_1RC1RZ",
        "ctl",
    ),
    (
        "w59b_bb_bb5_ctl_k2",
        "BlindBB::CTL(BB5)",
        "1RB1LC_0RC1RB_1RD0LE_1LA1LD_1RZ0LA",
        "ctl",
    ),
    (
        "w59b_bb_bb6_ctl_b1",
        "BlindBB::CTL(BB6)",
        "1RB1LB_1LF1RE_0LA1LC_0RC1RD_0LC1LF_1RZ1RB",
        "ctl",
    ),
)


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


def _camellia_p_64x64() -> list[list[int]]:
    p8 = [
        [1, 0, 1, 1, 0, 1, 1, 1],
        [1, 1, 0, 1, 1, 0, 1, 1],
        [1, 1, 1, 0, 1, 1, 0, 1],
        [0, 1, 1, 1, 1, 1, 1, 0],
        [1, 1, 0, 0, 0, 1, 1, 1],
        [0, 1, 1, 0, 1, 0, 1, 1],
        [0, 0, 1, 1, 1, 1, 0, 1],
        [1, 0, 0, 1, 1, 1, 1, 0],
    ]
    mat = [[0] * 64 for _ in range(64)]
    for br in range(8):
        for bc in range(8):
            if p8[br][bc] == 1:
                for b in range(8):
                    mat[br * 8 + b][bc * 8 + b] = 1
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


def _bb_case(
    case_cls: Callable[..., Any],
    name: str,
    family: str,
    tm_str: str,
    expected_category: str,
    *,
    quick: bool = False,
) -> Any:
    dec = ba.decide_bb_tm(tm_str, max_steps=10_000, emit_lean4=True)
    if (
        dec["status"] != "non_halting"
        or dec["category"] != expected_category
        or not dec.get("lean4")
    ):
        raise RuntimeError(
            f"decide_bb_tm failed for {name}: status={dec['status']!r}, category={dec['category']!r}"
        )
    return case_cls(name=name, family=family, lean_src=dec["lean4"], quick=quick)


def build_external_domain_cases(
    case_cls: Callable[..., Any],
    *,
    quick: bool = False,
) -> list[Any]:
    """Generate 23 external-domain Lean 4 certificates (or 6 fast representative certs in `--quick`)."""
    cases: list[Any] = []

    # Wave 48 bb_bridge linear holdout (quick representative)
    bb_lin = prove_tm_holdout_nonhalt(BB_MINI_SUITE["bb6_counter_bouncer_linear"], smt2=False, lean4=True)
    if not bb_lin["proven_nonhalt"] or not bb_lin.get("lean4"):
        raise RuntimeError(f"bb_bridge failed to prove bb6_counter_bouncer_linear: {bb_lin['status']}")
    cases.append(
        case_cls(
            name="bb48_bb6_counter_bouncer_linear",
            family="BBBridge::LinearBouncer",
            lean_src=bb_lin["lean4"],
            quick=True,
        )
    )

    # Wave 51 BlindCircuit fast representatives
    gf2_skinny = ba.synthesize_gf2_xor(_SKINNY_4X4, lean4=True)
    if not gf2_skinny.get("lean4"):
        raise RuntimeError("synthesize_gf2_xor emitted no Lean 4 proof for w51_circuit_skinny_4x4")
    cases.append(
        case_cls(
            name="w51_circuit_skinny_4x4",
            family="BlindCircuit::Gf2Xor",
            lean_src=gf2_skinny["lean4"],
            quick=True,
        )
    )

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

    # Wave 52 BlindQdq fast representative
    qrep_ibp = ba.verify_qdq_int8(_qdq_2layer_ibp_spec(), max_splits=64, smt2=False, lean4=True)
    if qrep_ibp["verdict"] != "Safe" or not qrep_ibp.get("lean4"):
        raise RuntimeError(f"verify_qdq_int8 emitted no Lean 4 proof: {qrep_ibp['verdict']}")
    cases.append(
        case_cls(
            name="w52_qdq_2layer_ibp_shift2",
            family="BlindQdq::IBP",
            lean_src=qrep_ibp["lean4"],
            quick=True,
        )
    )

    # Wave 59A External 92-XOR FIPS-197 AES MixColumns Certifier (quick representative)
    aes_mat = _aes_mixcolumns_32x32()
    ext_aes = ba.certify_gf2_circuit(aes_mat, 32, _AES_92_OPS, _AES_92_OUTPUTS, emit_lean4=True)
    if not ext_aes["verified"] or ext_aes["xor_count"] != 92 or not ext_aes.get("lean4_source"):
        raise RuntimeError(f"certify_gf2_circuit failed on 92-XOR AES: {ext_aes.get('error')}")
    cases.append(
        case_cls(
            name="w59a_ext_aes_mixcolumns_92",
            family="BlindCircuit::External92Aes",
            lean_src=ext_aes["lean4_source"],
            quick=True,
        )
    )

    # Wave 59B BlindBB quick representative
    cases.append(
        _bb_case(
            case_cls,
            "w59b_bb_bb4_periodic_p2",
            "BlindBB::PeriodicCycler",
            "1RB1LD_1RC1LB_1LC1LA_0RA1RZ",
            "periodic_cycler",
            quick=True,
        )
    )
    if quick:
        return cases

    # Wave 48 bb_bridge modular holdout
    bb_mod = prove_tm_holdout_nonhalt(BB_MINI_SUITE["bb6_counter_bouncer_modular"], smt2=False, lean4=True)
    if not bb_mod["proven_nonhalt"] or not bb_mod.get("lean4"):
        raise RuntimeError(f"bb_bridge failed to prove bb6_counter_bouncer_modular: {bb_mod['status']}")
    cases.append(
        case_cls(
            name="bb48_bb6_counter_bouncer_modular",
            family="BBBridge::ModularBouncer",
            lean_src=bb_mod["lean4"],
        )
    )

    # Wave 51 BlindCircuit remaining GF2 XOR cases (2)
    for cname, mat in (
        ("w51_circuit_midori_4x4", _MIDORI_4X4),
        ("w51_circuit_aes_32x32", aes_mat),
    ):
        gf2_rep = ba.synthesize_gf2_xor(mat, lean4=True)
        if not gf2_rep.get("lean4"):
            raise RuntimeError(f"synthesize_gf2_xor emitted no Lean 4 proof for {cname}")
        cases.append(case_cls(name=cname, family="BlindCircuit::Gf2Xor", lean_src=gf2_rep["lean4"]))

    # Wave 52 BlindQdq BaB cases (2)
    for qname, coeff0 in (
        ("w52_qdq_bab_cancel_neg", 1),
        ("w52_qdq_bab_cancel_pos", -1),
    ):
        qrep = ba.verify_qdq_int8(_qdq_bab_cancel_spec(coeff0), max_splits=512, smt2=False, lean4=True)
        if qrep["verdict"] != "Safe" or not qrep.get("lean4"):
            raise RuntimeError(f"verify_qdq_int8 emitted no Lean 4 proof for {qname}: {qrep['verdict']}")
        cases.append(case_cls(name=qname, family="BlindQdq::BaB", lean_src=qrep["lean4"]))

    # Wave 52 bb_bridge v2 Inductive Tape-Rule Proof (1)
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
        )
    )

    # Wave 59A v3 Synthesized 92-XOR AES & 128-XOR Camellia (2)
    syn_aes = ba.synthesize_gf2_v3(aes_mat, emit_lean4=True)
    if not syn_aes["verified"] or syn_aes["xor_count"] > 92 or not syn_aes.get("lean4"):
        raise RuntimeError(f"synthesize_gf2_v3 AES failed: xor_count={syn_aes.get('xor_count')}")
    cases.append(
        case_cls(
            name="w59a_v3_aes_mixcolumns_92",
            family="BlindCircuit::SynthV3Aes",
            lean_src=syn_aes["lean4"],
        )
    )

    syn_cam = ba.synthesize_gf2_v3(_camellia_p_64x64(), emit_lean4=True)
    if not syn_cam["verified"] or syn_cam["xor_count"] > 128 or not syn_cam.get("lean4"):
        raise RuntimeError(f"synthesize_gf2_v3 Camellia failed: xor_count={syn_cam.get('xor_count')}")
    cases.append(
        case_cls(
            name="w59a_v3_camellia_p_64x64",
            family="BlindCircuit::SynthV3Camellia",
            lean_src=syn_cam["lean4"],
        )
    )

    # Wave 59B 9 Additional Real `BlindBB` Theorems
    for name, fam, spec, cat in _BB_SPECS:
        cases.append(_bb_case(case_cls, name, fam, spec, cat))

    return cases
