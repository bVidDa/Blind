"""Wave 3 5-layer CensusReport parity tests (PyO3 == ctypes, CLI JSON/Markdown, MCP)."""

from __future__ import annotations

import json
import os
import subprocess
import unittest
from pathlib import Path

from tests._cli_util import find_cli_binary

import blind_tipl as ba
from blind_tipl import _bridge

REPO_ROOT = Path(__file__).resolve().parents[1]


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _strip_timing(report: dict) -> dict:
    return {k: v for k, v in report.items() if k not in ("elapsed_ms", "pids_per_sec")}


def _send_mcp(proc: subprocess.Popen[str], req: dict) -> dict:
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(json.dumps(req) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    assert line, "MCP server closed stdout unexpectedly"
    return json.loads(line)


class V320CensusParityTests(unittest.TestCase):
    def test_pyo3_and_ctypes_census_five_field_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            rep = ba.census(
                start=282_099_280, count=40, limits=ba.Limits(max_depth=0), samples=3, threads=1
            )
            self.assertIn("l0_frontier", rep)
            return

        # 1. L0 window with non-empty l0_frontier (contains GeneralL0 PID 282,099,293)
        c_l0 = ba.census(
            start=282_099_280, count=40, limits=ba.Limits(max_depth=0), samples=3, threads=1
        )
        b_l0 = _bridge.census(
            start=282_099_280, count=40, limits=_bridge.Limits(max_depth=0), samples=3, threads=1
        )
        self.assertEqual(_strip_timing(c_l0), _strip_timing(b_l0))
        self.assertIn("l0_frontier", c_l0)
        self.assertGreater(len(c_l0["l0_frontier"]), 0)
        for row in c_l0["l0_frontier"]:
            self.assertEqual(
                set(row.keys()),
                {"class", "count", "percentage", "total_percentage", "samples"},
            )

        # 2. L1H1-D0 window with non-empty l1h1_d0_breakdown + hierarchy_breakdown
        lim_c = ba.Limits(max_depth=1, max_deltas=0, max_children=1)
        lim_b = _bridge.Limits(max_depth=1, max_deltas=0, max_children=1)
        c_h1 = ba.census(start=1, count=300, limits=lim_c, samples=3, threads=1)
        b_h1 = _bridge.census(start=1, count=300, limits=lim_b, samples=3, threads=1)
        self.assertEqual(_strip_timing(c_h1), _strip_timing(b_h1))
        self.assertIn("l1h1_d0_breakdown", c_h1)
        self.assertGreater(len(c_h1["l1h1_d0_breakdown"]), 0)
        for row in c_h1["l1h1_d0_breakdown"]:
            self.assertEqual(
                set(row.keys()),
                {"regime", "count", "percentage", "total_percentage", "samples"},
            )

        # 3. Canonical default window with hierarchy_breakdown + l1h1_d0_breakdown + quotient
        c_def = ba.census(start=1, count=200, samples=3, threads=1, quotient=True)
        b_def = _bridge.census(start=1, count=200, samples=3, threads=1, quotient=True)
        self.assertEqual(_strip_timing(c_def), _strip_timing(b_def))
        self.assertIn("hierarchy_breakdown", c_def)
        self.assertIn("l1h1_d0_breakdown", c_def)
        self.assertIn("quotient", c_def)

    def test_cli_and_mcp_census_l0_frontier_l1h1_and_quotient(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        exe = find_cli_binary(REPO_ROOT)
        if not exe.is_file():
            self.skipTest(f"CLI binary not built at {exe}")

        # CLI JSON with l1h1_d0_breakdown
        proc_json = subprocess.run(
            [str(exe), "census", "--d0", "--start", "1", "--count", "200", "--samples", "3", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        jdata = json.loads(proc_json.stdout)
        self.assertIn("l1h1_d0_breakdown", jdata)
        self.assertIsInstance(jdata["l1h1_d0_breakdown"], dict)
        self.assertGreater(len(jdata["l1h1_d0_breakdown"]), 0)

        # CLI Markdown with L1H1-D0 Regime table
        proc_md = subprocess.run(
            [str(exe), "census", "--d0", "--start", "1", "--count", "200", "--samples", "3"],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("| L1H1-D0 Regime |", proc_md.stdout)

        # MCP blind_census: l0_frontier + l1h1_d0_breakdown + quotient
        proc = subprocess.Popen(
            [str(exe), "mcp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            _send_mcp(
                proc,
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {
                        "protocolVersion": "2024-11-05",
                        "capabilities": {},
                        "clientInfo": {"name": "v320-test", "version": "1.0"},
                    },
                },
            )
            r_l0 = _send_mcp(
                proc,
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "tools/call",
                    "params": {
                        "name": "blind_census",
                        "arguments": {
                            "start": "282099280",
                            "count": 40,
                            "l0": True,
                            "samples": 3,
                            "quotient": True,
                        },
                    },
                },
            )
            p_l0 = json.loads(r_l0["result"]["content"][0]["text"])
            self.assertIn("l0_frontier", p_l0)
            self.assertGreater(len(p_l0["l0_frontier"]), 0)
            self.assertIn("quotient", p_l0)
            self.assertIn("d0_total", p_l0["quotient"])
            self.assertIn("guard_flow_total", p_l0["quotient"])

            r_d0 = _send_mcp(
                proc,
                {
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": {
                        "name": "blind_census",
                        "arguments": {
                            "start": "1",
                            "count": 200,
                            "d0": True,
                            "samples": 3,
                            "quotient": True,
                        },
                    },
                },
            )
            p_d0 = json.loads(r_d0["result"]["content"][0]["text"])
            self.assertIn("l1h1_d0_breakdown", p_d0)
            self.assertGreater(len(p_d0["l1h1_d0_breakdown"]), 0)
            self.assertIn("quotient", p_d0)
            self.assertGreater(p_d0["quotient"]["d0_total"], 0)
        finally:
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    stream.close()
            proc.wait(timeout=5)


if __name__ == "__main__":
    unittest.main()
