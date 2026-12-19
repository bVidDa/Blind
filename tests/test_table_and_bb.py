"""Wave 60B (Blind v2.0.0) End-to-End Integration, Parity, Studio v4, MCP (30 tools), and Corpus Tests."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as ba  # noqa: E402
from tests._cli_util import find_cli_binary  # noqa: E402


def _blind_exe() -> Path:
    return find_cli_binary(REPO_ROOT)


def _strip_timing(win: dict[str, Any]) -> dict[str, Any]:
    out = dict(win)
    st = dict(win["stats"])
    st.pop("elapsed_us", None)
    st.pop("cells_per_sec", None)
    out["stats"] = st
    return out


def _eval_under_ctypes(code: str) -> Any:
    env = dict(os.environ)
    env["BLIND_FORCE_CTYPES"] = "1"
    env["PYTHONPATH"] = str(PYTHON_DIR)
    proc = subprocess.run(
        [sys.executable, "-B", "-c", code],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    return json.loads(proc.stdout)


class Wave60V200Tests(unittest.TestCase):
    def test_version_and_v200_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+(-?[A-Za-z0-9.]+)?", ba.__version__), ba.__version__)
        for sym in (
            "render_table_window",
            "inspect_table_cell",
            "build_prime_atlas",
            "inverse_search_primes",
            "inverse_search_primes_batch",
        ):
            self.assertTrue(hasattr(ba, sym), f"missing export {sym}")
            self.assertIn(sym, ba.__all__)

    def test_inspector_zero_horizon_matches_window(self) -> None:
        # PID 775 changes on each of its first two steps, unlike an immediate fixed point.
        for coord, s, initial in (("godel", 6, ["1", "1"]), ("morton", 2, ["0", "1"])):
            with self.subTest(coord=coord):
                window = ba.render_table_window(775, s, 1, 1, coord=coord, mode="horizon", horizon=0)
                self.assertEqual(window["codes"], [0])
                cell = ba.inspect_table_cell(775, s, coord=coord, horizon=0)
                self.assertEqual(cell["state_in"], initial)
                self.assertEqual(cell["state_out"], initial)
                self.assertTrue(cell["is_identity"])
                self.assertEqual(cell["delta"], ["0", "0"])
                self.assertEqual(cell["next_s_preview"], str(s))
                self.assertEqual(ba.inspect_table_cell(775, s, coord=coord)["state_out"], ["1", "0"])
                self.assertEqual(ba.inspect_table_cell(775, s, coord=coord, horizon=4)["state_out"], ["0", "0"])

    def test_table_horizon_exceeding_u64_is_not_silently_reset(self) -> None:
        with self.assertRaises((ValueError, OverflowError)):
            ba.inspect_table_cell(775, 6, horizon=1 << 64)
        with self.assertRaises((ValueError, OverflowError)):
            ba.render_table_window(775, 6, 1, 1, mode="horizon", horizon=1 << 64)

    def test_v200_all_six_apis_and_pyo3_ctypes_parity(self) -> None:
        # 1. render_table_window (Godel + Morton + BigInt 2^48 x 10^30)
        w_godel = ba.render_table_window(p0="1", s0="1", rows=8, cols=8, coord="godel", mode="one_step")
        self.assertEqual((w_godel["rows"], w_godel["cols"], w_godel["coord"]), (8, 8, "godel"))
        self.assertEqual(len(w_godel["codes"]), 64)
        self.assertEqual(len(w_godel["magnitudes"]), 64)
        self.assertEqual(len(w_godel["pids"]), 8)

        w_deep = ba.render_table_window(
            p0="281474976710656",
            s0="1000000000000000000000000000000",
            rows=4,
            cols=8,
            coord="morton",
            mode="one_step",
            morton_width=4,
        )
        self.assertEqual((w_deep["rows"], w_deep["cols"], w_deep["coord"]), (4, 8, "morton"))
        self.assertEqual(len(w_deep["codes"]), 32)

        # 2. inspect_table_cell
        cell = ba.inspect_table_cell(pid="8", s="12", coord="godel", horizon=1, limits="l0")
        self.assertEqual((cell["pid"], cell["s"], cell["coord"]), ("8", "12", "godel"))
        self.assertIn("state_in", cell)
        self.assertIn("state_out", cell)
        self.assertIn("fate", cell)
        self.assertIsInstance(cell["prime_factors"], list)

        # 3. build_prime_atlas
        atlas = ba.build_prime_atlas(p0=1, count=1000, limits="l0")
        self.assertEqual(atlas["scanned_pids"], 1000)
        self.assertGreaterEqual(atlas["entry_count"], 10)
        self.assertEqual(len(atlas["entries"]), atlas["entry_count"])

        # 4. inverse_search_primes (direct prime recovery)
        # PID 2 in L0: (x0, x1) -> (x0 - min(x0,x1), x1 - min(x0,x1))
        inv = ba.inverse_search_primes(
            pairs=[([5, 2], [3, 0]), ([2, 5], [0, 3]), ([4, 4], [0, 0])],
            p0=1,
            count=2000,
            limits="l0",
            max_compose_depth=2,
        )
        self.assertTrue(inv["found"])
        self.assertEqual(inv["verified_pairs"], 3)
        self.assertIsNotNone(inv["pid"])

        # 100% PyO3 == BLIND_FORCE_CTYPES=1 parity check
        if os.environ.get("BLIND_FORCE_CTYPES") != "1":
            ct = _eval_under_ctypes(
                "import json, blind_tipl as ba; "
                "out = {"
                "'w': ba.render_table_window(p0='1', s0='1', rows=8, cols=8, coord='godel', mode='one_step'),"
                "'c': ba.inspect_table_cell(pid='8', s='12', coord='godel', horizon=1, limits='l0'),"
                "'a': ba.build_prime_atlas(p0=1, count=1000, limits='l0'),"
                "'i': ba.inverse_search_primes([([5,2],[3,0]),([2,5],[0,3]),([4,4],[0,0])], p0=1, count=2000),"
                "}; print(json.dumps(out))"
            )
            self.assertEqual(_strip_timing(w_godel), _strip_timing(ct["w"]))
            self.assertEqual(cell, ct["c"])
            self.assertEqual(atlas, ct["a"])
            self.assertEqual(inv, ct["i"])

    def test_direct_api_table(self) -> None:
        tw = ba.render_table_window("1", "1", 8, 8, coord="godel", mode="fate", horizon=4, limits="l0")
        self.assertEqual((tw["p0"], tw["s0"], tw["rows"], tw["cols"], tw["mode"]), ("1", "1", 8, 8, "fate"))
        self.assertEqual(len(tw["codes"]), 64)
        self.assertEqual(len(tw["stats"]["fate_counts"]), 6)

        tc = ba.inspect_table_cell("8", "12", coord="godel", horizon=1, limits="l0")
        self.assertEqual((tc["pid"], tc["s"], tc["coord"]), ("8", "12", "godel"))
        self.assertIsInstance(tc["prime_factors"], list)

        for kwargs, expected in (
            ({"horizon": 0}, ["1", "1"]),
            ({"mode": "one_step", "horizon": 4}, ["1", "0"]),
            ({"mode": "fate", "horizon": 4}, ["1", "0"]),
            ({"mode": "horizon", "horizon": 4}, ["0", "0"]),
        ):
            with self.subTest(kwargs=kwargs):
                res = ba.inspect_table_cell("775", "6", **kwargs)
                self.assertEqual(res["state_out"], expected)

    def test_live_mcp_table_and_atlas_calls(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            raise unittest.SkipTest(f"release binary missing at {exe}")
        reqs = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "w60b-test", "version": ba.__version__},
                },
            },
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_render_table_window",
                    "arguments": {"p0": "1", "s0": "1", "rows": 8, "cols": 8, "coord": "godel", "mode": "one_step"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_prime_atlas_search",
                    "arguments": {
                        "p0": "1",
                        "count": 2000,
                        "limits": "l0",
                        "pairs": [[[5, 2], [3, 0]], [[2, 5], [0, 3]]],
                    },
                },
            },
        ]
        proc = subprocess.run(
            [str(exe), "mcp"],
            input="\n".join(json.dumps(r) for r in reqs) + "\n",
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        resps = {r["id"]: r for r in (json.loads(line) for line in proc.stdout.splitlines() if line.strip())}
        self.assertEqual(
            resps[1]["result"]["serverInfo"]["version"].replace("-rc", "rc"),
            ba.__version__.replace("-rc", "rc"),
        )
        names = [t["name"] for t in resps[2]["result"]["tools"]]
        self.assertEqual(len(names), 38)
        for tool in (
            "blind_render_table_window",
            "blind_prime_atlas_search",
        ):
            self.assertIn(tool, names)

        for rid in (3, 4):
            self.assertFalse(resps[rid]["result"]["isError"], resps[rid])

        r3 = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertEqual((r3["rows"], r3["cols"], len(r3["codes"])), (8, 8, 64))
        r4 = json.loads(resps[4]["result"]["content"][0]["text"])
        self.assertTrue(r4["found"])


if __name__ == "__main__":
    unittest.main()
