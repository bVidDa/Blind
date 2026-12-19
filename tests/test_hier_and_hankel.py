"""Wave 52 / Blind v1.8.0 integration & PyO3/ctypes parity tests.

Covers:
1. `build_universal_l0` (`universal`, `minsky_add`, `minsky_double`, `lean4=True`).
2. `fuse_relays` (relay elimination, ping-pong pairs, monotonicity classification).
3. `census_depth1_frontier` (deterministic depth>=1 scan with compositional ITS proofs).
4. `blind_discover` across auto-detected TIPL/ITS/Petri/sequence formats.
5. Live stdio MCP v2 server (38 tools).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import unittest
from pathlib import Path

from tests._cli_util import find_cli_binary

import blind_tipl as ba
from blind_tipl import _programs

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe() -> Path:
    return find_cli_binary(REPO_ROOT)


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
            "blind_discover",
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

    def test_blind_discover_core_formats(self) -> None:
        # 1. Integer sequence (Fibonacci -> seq_synth + Skolem LRS)
        d_seq = ba.blind_discover([1, 1, 2, 3, 5, 8, 13, 21, 34, 55])
        self.assertEqual(d_seq["format"], "sequence")
        self.assertEqual(d_seq["verdict"], "NeverZero")
        self.assertIsNotNone(d_seq["details"]["synthesis"])

        # 2. NondetIts dict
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

        # 3. Petri net dict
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

        # 4. PID integer
        d_pid = ba.blind_discover(1_000_000_000_023)
        self.assertEqual(d_pid["format"], "pid")
        self.assertEqual(d_pid["verdict"], "never_zero")
        self.assertIn("theorem never_zero", d_pid["lean4"])

        # Verify all results are cleanly JSON-serializable
        for item in (d_seq, d_its, d_petri, d_pid):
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
            self.assertEqual(len(names), 38)
            for req in (
                "blind_build_universal_l0",
                "blind_census_depth1",
                "blind_fuse_relays",
            ):
                self.assertIn(req, names)

            # 1. blind_build_universal_l0
            m_uni = _call_mcp(proc, 3, "blind_build_universal_l0", {"preset": "minsky_add", "lean4": True})
            self.assertEqual(m_uni, ba.build_universal_l0(preset="minsky_add", lean4=True))

            # 2. blind_census_depth1
            m_cen = _call_mcp(proc, 5, "blind_census_depth1", {"start": 1_000_000_000_020, "count": 50})
            self.assertEqual(m_cen, ba.census_depth1_frontier(1_000_000_000_020, 50))

            # 3. blind_fuse_relays
            m_fuse = _call_mcp(
                proc,
                6,
                "blind_fuse_relays",
                {"ops": [[[0], [], [1]], [[1], [], [2]]], "initial": [5, 0, 3]},
            )
            self.assertEqual(m_fuse, ba.fuse_relays([((0,), (), (1,)), ((1,), (), (2,))], [5, 0, 3]))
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
