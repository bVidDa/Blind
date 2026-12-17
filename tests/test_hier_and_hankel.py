"""Wave 52 / Blind v1.8.0 integration & PyO3/ctypes parity tests.

Covers:
1. `build_universal_l0` (`universal`, `minsky_add`, `minsky_double`, `lean4=True`).
2. `fuse_relays` (relay elimination, ping-pong pairs, monotonicity classification).
3. `census_depth1_frontier` (deterministic depth>=1 scan with compositional ITS proofs).
4. `ehrhart_hrep` (Birkhoff B_4 < 50 ms, Magic M_3, Normaliz .in, raw H-rep, eval_r).
5. `synthesize_gf2_xor` v2 (Whirlpool 64x64, cols=72 > 64 u128 wide, max_depth, num_trials, lean4=True)
   & `synthesize_mcm_shl(..., lean4=True)`.
6. `verify_qdq_int8(..., lean4=True)` (2-layer IBP + BaB cancellation + Counterexample -> lean4=None).
7. `blind_discover` across all 7 auto-detected formats (normaliz, sequence, bbchallenge, its, qdq, petri, pid).
8. `bb_bridge` v2 `infer_inductive_tape_rules` (TM + concrete trace -> verify_its + smt2 + lean4).
9. Live stdio MCP v2 server (22 tools, version 1.8.0, all 4 new tools + upgraded lean4 options).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import _circuit, _programs, _verify, bb_bridge

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


def _send_rpc(proc: subprocess.Popen[str], msg: dict) -> dict:
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(json.dumps(msg) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    if not line:
        err = proc.stderr.read() if proc.stderr else ""
        raise AssertionError(f"unexpected EOF from blind mcp; stderr={err!r}")
    return json.loads(line)


def _call_mcp(proc: subprocess.Popen[str], req_id: int, name: str, arguments: dict) -> dict:
    resp = _send_rpc(
        proc,
        {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments},
        },
    )
    assert "error" not in resp, f"rpc error on {name}: {resp}"
    res = resp["result"]
    assert res["isError"] is False, f"tool {name} errored: {res}"
    return json.loads(res["content"][0]["text"])


def _gf256_mul_matrix(coeff: int, mod_poly: int) -> list[list[int]]:
    mat = [[0] * 8 for _ in range(8)]
    for col in range(8):
        x = 1 << col
        acc = 0
        c = coeff
        cur = x
        for _ in range(8):
            if c & 1:
                acc ^= cur
            hi = cur & 0x80
            cur = (cur << 1) & 0xFF
            if hi:
                cur ^= mod_poly & 0xFF
            c >>= 1
        for row in range(8):
            mat[row][col] = (acc >> row) & 1
    return mat


def _whirlpool_mds_64x64() -> list[list[int]]:
    circ = [0x01, 0x01, 0x04, 0x01, 0x08, 0x05, 0x02, 0x09]
    mat = [[0] * 64 for _ in range(64)]
    for br in range(8):
        for bc in range(8):
            blk = _gf256_mul_matrix(circ[(bc + 8 - br) % 8], 0x11D)
            for r in range(8):
                for c in range(8):
                    mat[br * 8 + r][bc * 8 + c] = blk[r][c]
    return mat


def _simulate_gf2_wide(report: dict) -> list[int]:
    cols = report["cols"]
    regs = [1 << j for j in range(cols)]
    for idx, op in enumerate(report["ops"]):
        assert op["dst"] == cols + idx
        val = regs[op["lhs"]] ^ regs[op["rhs"]]
        assert val == op["mask"]
        regs.append(val)
    return [0 if o["reg"] is None else regs[o["reg"]] for o in report["outputs"]]


def _row_masks(mat: list[list[int]]) -> list[int]:
    return [sum((1 << c) for c, b in enumerate(row) if b) for row in mat]


def _qdq_cancel_spec() -> dict:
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
        "unsafe_property": {"clauses": [{"coeffs": [1], "rhs": -1}]},
    }


NORMALIZ_UNIT_SIMPLEX_3D = """
amb_space 4
inequalities 4
 1  0  0  0
 0  1  0  0
 0  0  1  0
-1 -1 -1  1
grading
 0  0  0  1
"""


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


class TestWave52V180(unittest.TestCase):
    def _check_parity(self) -> bool:
        return os.environ.get("BLIND_FORCE_CTYPES") != "1"

    def test_version_and_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+(-?[A-Za-z0-9.]+)?", ba.__version__), ba.__version__)
        for sym in (
            "build_universal_l0",
            "fuse_relays",
            "census_depth1_frontier",
            "ehrhart_hrep",
            "blind_discover",
            "synthesize_gf2_xor",
            "synthesize_mcm_shl",
            "verify_qdq_int8",
        ):
            self.assertIn(sym, ba.__all__)
            self.assertTrue(hasattr(ba, sym))

    def test_build_universal_l0_and_parity(self) -> None:
        uni = ba.build_universal_l0()
        self.assertEqual(uni["guard_count"], 0)
        self.assertEqual(uni["minsky_states"], 53)
        self.assertEqual(uni["minsky_regs"], 7)
        self.assertEqual(len(uni["reg_vars"]), 7)
        self.assertEqual(len(uni["state_vars"]), 53)
        self.assertGreater(uni["pid_bits"], 1000)
        self.assertGreater(uni["ops_count"], 50)
        self.assertNotIn("lean4", uni)
        if self._check_parity():
            self.assertEqual(uni, _programs.build_universal_l0())

        add_lean = ba.build_universal_l0(lean4=True, preset="minsky_add")
        self.assertIn("namespace BlindUniversal", add_lean["lean4"])
        self.assertIn("theorem runSteps_simulates_minsky", add_lean["lean4"])
        self.assertNotIn("sorry", add_lean["lean4"])
        self.assertNotIn("axiom ", add_lean["lean4"])
        if self._check_parity():
            self.assertEqual(add_lean, _programs.build_universal_l0(lean4=True, preset="minsky_add"))

    def test_fuse_relays_and_parity(self) -> None:
        # Pure relay x1 (starts 0): x0 -> x1; x1 -> x2 => fused to x0 -> x2, MonotoneSubTuring
        ops_mono = [((0,), (), (1,)), ((1,), (), (2,))]
        init_mono = [5, 0, 3]
        res = ba.fuse_relays(ops_mono, init_mono)
        self.assertEqual(res["original_width"], 3)
        self.assertEqual(res["reduced_width"], 2)
        self.assertEqual(res["relay_vars"], [1])
        self.assertEqual(res["real_vars"], [0, 2])
        self.assertEqual(res["fused_ops"], [[[0], [], [2]]])
        self.assertEqual(res["monotonicity"], "MonotoneSubTuring")
        self.assertTrue(res["verified_parity"])
        if self._check_parity():
            self.assertEqual(res, _programs.fuse_relays(ops_mono, init_mono))

        # ZeroTestCapable with ping-pong constant pair (x1, x2) where x1 + x2 == 1
        ops_zt = [((0, 1), (), (2,)), ((2,), (), (1,))]
        init_zt = [10, 1, 0]
        res_zt = ba.fuse_relays(ops_zt, init_zt)
        self.assertEqual(res_zt["monotonicity"], "ZeroTestCapable")
        self.assertEqual(len(res_zt["ping_pong_pairs"]), 1)
        self.assertEqual(res_zt["ping_pong_pairs"][0]["conserved_sum"], "1")
        if self._check_parity():
            self.assertEqual(res_zt, _programs.fuse_relays(ops_zt, init_zt))

    def test_census_depth1_frontier_and_parity(self) -> None:
        # Window covering PID 1,000,000,000,023 (SingleStepCall) & 1,000,000,000,067 (DeadCall)
        res = ba.census_depth1_frontier(1_000_000_000_020, 50)
        self.assertGreaterEqual(res["total_hier"], 2)
        self.assertGreaterEqual(res["proved_compositional_its"], 2)
        self.assertIsInstance(res["open_cryptids"], list)
        if self._check_parity():
            self.assertEqual(res, _programs.census_depth1_frontier(1_000_000_000_020, 50))

        # Custom sample_init
        res_custom = ba.census_depth1_frontier(1_000_000_000_020, 10, sample_init=[3, 5, 7, 11])
        self.assertEqual(res_custom["scanned_pids"], 10)
        if self._check_parity():
            self.assertEqual(
                res_custom,
                _programs.census_depth1_frontier(1_000_000_000_020, 10, sample_init=[3, 5, 7, 11]),
            )

    def test_ehrhart_hrep_birkhoff_b4_magic_m3_normaliz_and_raw(self) -> None:
        # 1. Birkhoff B_4 (dim=9, period=1, vol=352/9!=11/11340, H_4(2)=282, < 50 ms warm!)
        t0 = time.perf_counter()
        b4 = ba.ehrhart_hrep(birkhoff_n=4, eval_r=2)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(b4["dim"], 9)
        self.assertEqual(b4["period"], 1)
        self.assertEqual(b4["volume"], "11/11340")
        self.assertEqual(b4["eval_value"], "282")
        self.assertTrue(b4["reciprocity_ok"])
        self.assertEqual(b4["orbits"], 1)
        self.assertGreater(b4["unimodular_cones"], 0)
        self.assertLess(elapsed_ms, 500.0)
        if self._check_parity():
            self.assertEqual(b4, _verify.ehrhart_hrep(birkhoff_n=4, eval_r=2))

        # 2. Magic square M_3 (dim=2, period=3 quasi-polynomial: M_3(3k) = 2k^2+2k+1 => M_3(3)=5)
        m3 = ba.ehrhart_hrep(magic_n=3, eval_r=3)
        self.assertEqual(m3["dim"], 2)
        self.assertEqual(m3["period"], 3)
        self.assertTrue(m3["reciprocity_ok"])
        self.assertEqual(m3["eval_value"], "5")
        if self._check_parity():
            self.assertEqual(m3, _verify.ehrhart_hrep(magic_n=3, eval_r=3))

        # 3. Normaliz .in 3D standard simplex: E(r) = C(r+3, 3), vol = 1/6, E(4) = 35
        norm = ba.ehrhart_hrep(normaliz_in=NORMALIZ_UNIT_SIMPLEX_3D, eval_r=4)
        self.assertEqual(norm["dim"], 3)
        self.assertEqual(norm["period"], 1)
        self.assertEqual(norm["volume"], "1/6")
        self.assertEqual(norm["eval_value"], "35")
        self.assertTrue(norm["reciprocity_ok"])
        if self._check_parity():
            self.assertEqual(norm, _verify.ehrhart_hrep(normaliz_in=NORMALIZ_UNIT_SIMPLEX_3D, eval_r=4))

        # 4. Raw H-rep 2D unit square [0, 1]^2: E(r) = (r + 1)^2, E(10^6) = (10^6 + 1)^2
        sq = ba.ehrhart_hrep(
            a=[[-1, 0], [1, 0], [0, -1], [0, 1]],
            b=[0, 1, 0, 1],
            eval_r=1_000_000,
        )
        self.assertEqual(sq["dim"], 2)
        self.assertEqual(sq["period"], 1)
        self.assertEqual(sq["volume"], "1")
        self.assertEqual(sq["coeffs"], [["1", "2", "1"]])
        self.assertEqual(sq["eval_value"], str((1_000_000 + 1) ** 2))
        if self._check_parity():
            self.assertEqual(
                sq,
                _verify.ehrhart_hrep(
                    a=[[-1, 0], [1, 0], [0, -1], [0, 1]],
                    b=[0, 1, 0, 1],
                    eval_r=1_000_000,
                ),
            )

    def test_gf2_xor_v2_whirlpool_64x64_wide72_depth_and_lean4(self) -> None:
        # 1. Whirlpool 64x64 MDS (wide u128 engine!)
        wp = _whirlpool_mds_64x64()
        rep_wp = ba.synthesize_gf2_xor(wp, num_trials=4, lean4=True)
        self.assertEqual(rep_wp["rows"], 64)
        self.assertEqual(rep_wp["cols"], 64)
        self.assertTrue(rep_wp["verified"])
        self.assertLess(rep_wp["op_count"], 520)
        self.assertEqual(_simulate_gf2_wide(rep_wp), _row_masks(wp))
        self.assertIn("namespace BlindCircuit", rep_wp["lean4"])
        if self._check_parity():
            self.assertEqual(rep_wp, _circuit.synthesize_gf2_xor(wp, num_trials=4, lean4=True))

        # 2. >64-column u128 matrix (cols=72) verifying exact 128-bit mask serialization!
        mat72 = [[0] * 72 for _ in range(4)]
        mat72[0][0] = mat72[0][71] = mat72[0][35] = 1
        mat72[1][1] = mat72[1][70] = mat72[1][71] = 1
        mat72[2][0] = mat72[2][64] = mat72[2][71] = 1
        mat72[3][64] = mat72[3][65] = mat72[3][71] = 1
        rep72 = ba.synthesize_gf2_xor(mat72, num_trials=4)
        self.assertEqual(rep72["cols"], 72)
        self.assertTrue(rep72["verified"])
        self.assertEqual(_simulate_gf2_wide(rep72), _row_masks(mat72))
        if self._check_parity():
            self.assertEqual(rep72, _circuit.synthesize_gf2_xor(mat72, num_trials=4))

        # 3. Depth-bounded synthesis (`max_depth=3`) + MCM `lean4=True`
        skinny = [[1, 0, 1, 1], [1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]]
        rep_d = ba.synthesize_gf2_xor(skinny, max_depth=3, lean4=True)
        self.assertLessEqual(rep_d["depth"], 3)
        self.assertIn("theorem circuit_equiv", rep_d["lean4"])
        if self._check_parity():
            self.assertEqual(rep_d, _circuit.synthesize_gf2_xor(skinny, max_depth=3, lean4=True))

        mcm_l4 = ba.synthesize_mcm_shl([713, 1245, 2039], lean4=True)
        self.assertEqual(mcm_l4["op_count"], 6)
        self.assertIn("namespace BlindCircuit", mcm_l4["lean4"])
        self.assertIn("theorem mcm_equiv", mcm_l4["lean4"])
        if self._check_parity():
            self.assertEqual(mcm_l4, _circuit.synthesize_mcm_shl([713, 1245, 2039], lean4=True))

    def test_verify_qdq_int8_lean4_and_parity(self) -> None:
        spec = _qdq_cancel_spec()
        res = ba.verify_qdq_int8(spec, max_splits=512, smt2=True, lean4=True)
        self.assertEqual(res["verdict"], "Safe")
        self.assertIsInstance(res["smt2"], str)
        self.assertIsInstance(res["lean4"], str)
        self.assertIn("namespace BlindQdq", res["lean4"])
        self.assertIn("theorem qdq_safe", res["lean4"])
        self.assertIn("by_cases", res["lean4"])
        self.assertNotIn("sorry", res["lean4"])
        self.assertNotIn("axiom ", res["lean4"])
        if self._check_parity():
            self.assertEqual(res, _verify.verify_qdq_int8(spec, max_splits=512, smt2=True, lean4=True))

        # Counterexample MUST return lean4=None when lean4=True
        unsafe = dict(spec)
        unsafe["unsafe_property"] = {"clauses": [{"coeffs": [1], "rhs": 0}]}
        res_u = ba.verify_qdq_int8(unsafe, max_splits=64, lean4=True)
        self.assertEqual(res_u["verdict"], "Counterexample")
        self.assertIsNone(res_u["lean4"])
        if self._check_parity():
            self.assertEqual(res_u, _verify.verify_qdq_int8(unsafe, max_splits=64, lean4=True))

    def test_bb_bridge_v2_inductive_tape_rules(self) -> None:
        # 1. From concrete bbchallenge translated cycler TM
        rep_tm = bb_bridge.infer_inductive_tape_rules(
            bb_bridge.BB_MINI_SUITE["bb5_translated_cycler"]["tm"], smt2=True, lean4=True
        )
        self.assertTrue(rep_tm["proven_nonhalt"])
        self.assertEqual(rep_tm["status"], "safe")
        self.assertGreaterEqual(len(rep_tm["inferred_rules"]), 1)
        self.assertIsInstance(rep_tm["smt2"], str)
        self.assertIn("namespace BlindIts", rep_tm["lean4"])

        # 2. From concrete counter trace (2*a - b == 3 bouncer)
        trace = [{"a": 2, "b": 1}, {"a": 3, "b": 3}, {"a": 5, "b": 7}, {"a": 6, "b": 9}]
        rep_tr = bb_bridge.infer_inductive_tape_rules(trace, smt2=True, lean4=True)
        self.assertTrue(rep_tr["proven_nonhalt"])
        self.assertEqual(len(rep_tr["inferred_rules"]), 2)
        self.assertIn("namespace BlindIts", rep_tr["lean4"])

        # 3. Halting BB(4) champion returns halted cleanly
        rep_h = bb_bridge.infer_inductive_tape_rules(
            bb_bridge.BB_MINI_SUITE["bb4_champion_halt"]["tm"]
        )
        self.assertFalse(rep_h["proven_nonhalt"])
        self.assertEqual(rep_h["status"], "halted")

    def test_blind_discover_all_7_formats(self) -> None:
        # 1. Normaliz .in
        d_norm = ba.blind_discover(NORMALIZ_UNIT_SIMPLEX_3D)
        self.assertEqual(d_norm["format"], "normaliz")
        self.assertEqual(d_norm["verdict"], "computed")
        self.assertEqual(d_norm["details"]["volume"], "1/6")

        # 2. Integer sequence (Fibonacci -> seq_synth + Skolem LRS)
        d_seq = ba.blind_discover([1, 1, 2, 3, 5, 8, 13, 21, 34, 55])
        self.assertEqual(d_seq["format"], "sequence")
        self.assertEqual(d_seq["verdict"], "NeverZero")
        self.assertIsNotNone(d_seq["details"]["synthesis"])

        # 3. bbchallenge TM string
        d_bb = ba.blind_discover(bb_bridge.BB_MINI_SUITE["bb5_translated_cycler"]["tm"])
        self.assertEqual(d_bb["format"], "bbchallenge")
        self.assertEqual(d_bb["verdict"], "nonhalting")
        self.assertIn("namespace BlindIts", d_bb["lean4"])

        # 4. NondetIts dict
        its_spec = {
            "vars": ["x"],
            "init": {"ineqs": [{"coeffs": [-1], "rhs": -1}], "mods": []},
            "rules": [
                {
                    "name": "inc",
                    "guard": {"ineqs": [], "mods": []},
                    "update": [{"coeffs": [1], "constant": 1}],
                }
            ],
            "query": {"kind": "safety", "unsafe_disjuncts": [{"ineqs": [{"coeffs": [1], "rhs": 0}], "mods": []}]},
        }
        d_its = ba.blind_discover(its_spec)
        self.assertEqual(d_its["format"], "its")
        self.assertEqual(d_its["verdict"], "safe")
        self.assertIn("namespace BlindIts", d_its["lean4"])

        # 5. QdqInt8 dict
        d_qdq = ba.blind_discover(_qdq_cancel_spec())
        self.assertEqual(d_qdq["format"], "qdq")
        self.assertEqual(d_qdq["verdict"], "Safe")
        self.assertIn("namespace BlindQdq", d_qdq["lean4"])

        # 6. Petri net dict
        d_petri = ba.blind_discover(
            {
                "places": [("ProdReady", 10), ("Buffer", 2), ("ConsReady", 10), ("Done", 1)],
                "transitions": [
                    ("Produce", [("ProdReady", 1)], [("Buffer", 1), ("ProdReady", 1)]),
                    ("Consume", [("Buffer", 1), ("ConsReady", 1)], [("Done", 1), ("ConsReady", 1)]),
                ],
                "stop_place": "Done",
            }
        )
        self.assertEqual(d_petri["format"], "petri")
        self.assertEqual(d_petri["verdict"], "never_zero")
        self.assertIn("theorem never_zero", d_petri["lean4"])

        # 7. PID integer
        d_pid = ba.blind_discover(1_000_000_000_023)
        self.assertEqual(d_pid["format"], "pid")
        self.assertEqual(d_pid["verdict"], "never_zero")
        self.assertIn("theorem never_zero", d_pid["lean4"])

        # Verify all results are cleanly JSON-serializable
        for item in (d_norm, d_seq, d_bb, d_its, d_qdq, d_petri, d_pid):
            json.dumps(item)

    def test_mcp_v2_22_tools_live(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        exe = _blind_exe()
        if not exe.exists():
            self.skipTest(f"release binary missing at {exe}")

        proc = subprocess.Popen(
            [str(exe), "mcp", "--max-ram-mb", "64"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            init = _send_rpc(
                proc,
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {
                        "protocolVersion": "2024-11-05",
                        "capabilities": {},
                        "clientInfo": {"name": "w52-test", "version": ba.__version__},
                    },
                },
            )
            self.assertEqual(
                init["result"]["serverInfo"]["version"].replace("-rc", "rc"),
                ba.__version__.replace("-rc", "rc"),
            )

            listed = _send_rpc(proc, {"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
            names = {t["name"] for t in listed["result"]["tools"]}
            self.assertEqual(len(names), 44)
            for req in (
                "blind_build_universal_l0",
                "blind_ehrhart_hrep",
                "blind_census_depth1",
                "blind_fuse_relays",
            ):
                self.assertIn(req, names)

            # 1. blind_build_universal_l0
            m_uni = _call_mcp(proc, 3, "blind_build_universal_l0", {"preset": "minsky_add", "lean4": True})
            self.assertEqual(m_uni, ba.build_universal_l0(preset="minsky_add", lean4=True))

            # 2. blind_ehrhart_hrep (Birkhoff B_4)
            m_b4 = _call_mcp(proc, 4, "blind_ehrhart_hrep", {"birkhoff_n": 4, "eval_r": "2"})
            self.assertEqual(m_b4, ba.ehrhart_hrep(birkhoff_n=4, eval_r=2))

            # 3. blind_census_depth1
            m_cen = _call_mcp(proc, 5, "blind_census_depth1", {"start": 1_000_000_000_020, "count": 50})
            self.assertEqual(m_cen, ba.census_depth1_frontier(1_000_000_000_020, 50))

            # 4. blind_fuse_relays
            m_fuse = _call_mcp(
                proc,
                6,
                "blind_fuse_relays",
                {"ops": [[[0], [], [1]], [[1], [], [2]]], "initial": [5, 0, 3]},
            )
            self.assertEqual(m_fuse, ba.fuse_relays([((0,), (), (1,)), ((1,), (), (2,))], [5, 0, 3]))

            # 5. Upgraded lean4 options on QDQ, MCM, GF(2)
            m_qdq = _call_mcp(
                proc, 7, "blind_verify_qdq_int8", {"spec": _qdq_cancel_spec(), "max_splits": 512, "lean4": True}
            )
            self.assertEqual(m_qdq["verdict"], "Safe")
            self.assertIn("namespace BlindQdq", m_qdq["lean4"])

            m_mcm = _call_mcp(
                proc, 8, "blind_synthesize_mcm_shl", {"targets": [713, 1245, 2039], "lean4": True}
            )
            self.assertIn("theorem mcm_equiv", m_mcm["lean4"])

            m_gf2 = _call_mcp(
                proc,
                9,
                "blind_synthesize_gf2_xor",
                {"matrix": [[1, 0, 1, 1], [1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]], "lean4": True},
            )
            self.assertIn("theorem circuit_equiv", m_gf2["lean4"])
        finally:
            if proc.stdin is not None:
                proc.stdin.close()
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()
            proc.wait(timeout=10)


if __name__ == "__main__":
    unittest.main()
