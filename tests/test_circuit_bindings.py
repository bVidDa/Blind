"""Wave 48 bindings tests: MCM/SHL & GF(2) XOR circuit synthesizers, PyO3/ctypes parity, & MCP."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import _circuit, bb_bridge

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


def _call_mcp_tool(proc: subprocess.Popen[str], req_id: int, name: str, arguments: dict) -> dict:
    resp = _send_rpc(
        proc,
        {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments},
        },
    )
    assert resp.get("jsonrpc") == "2.0", f"bad jsonrpc: {resp}"
    assert "error" not in resp, f"unexpected rpc error: {resp}"
    res = resp["result"]
    assert res["isError"] is False, f"tool {name} errored: {res}"
    return json.loads(res["content"][0]["text"])


def _simulate_mcm_exact(report: dict, x: int = 1) -> list[int]:
    regs = [x]
    for idx, op in enumerate(report["ops"]):
        assert op["dst"] == idx + 1
        a = regs[op["lhs"]] << op["lhs_shift"]
        b = regs[op["rhs"]] << op["rhs_shift"]
        val = a + b if op["sign"] == 1 else a - b
        assert val == op["value"] * x
        regs.append(val)
    out: list[int] = []
    for entry in report["output_map"]:
        if entry["reg"] is None:
            assert entry["sign"] == 0 and entry["shift"] == 0
            out.append(0)
        else:
            out.append(entry["sign"] * (regs[entry["reg"]] << entry["shift"]))
    return out


def _simulate_gf2_exact(report: dict) -> list[int]:
    cols = report["cols"]
    regs = [1 << j for j in range(cols)]
    for idx, op in enumerate(report["ops"]):
        assert op["dst"] == cols + idx
        assert op["lhs"] < op["rhs"] < op["dst"]
        val = regs[op["lhs"]] ^ regs[op["rhs"]]
        assert val == op["mask"]
        regs.append(val)
    out: list[int] = []
    for entry in report["outputs"]:
        if entry["reg"] is None:
            out.append(0)
        else:
            out.append(regs[entry["reg"]])
    return out


def _matrix_row_masks(matrix: list[list[int]]) -> list[int]:
    masks: list[int] = []
    for row in matrix:
        m = 0
        for c, bit in enumerate(row):
            if bit:
                m |= 1 << c
        masks.append(m)
    return masks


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


def _challenge15_8x8_circulant() -> list[list[int]]:
    base = [1, 0, 0, 1, 1, 0, 1, 0]
    return [[base[(col + 8 - shift) % 8] for col in range(8)] for shift in range(8)]


SKINNY_4X4 = [
    [1, 0, 1, 1],
    [1, 0, 0, 0],
    [0, 1, 1, 0],
    [1, 0, 1, 0],
]

MIDORI_4X4 = [
    [0, 1, 1, 1],
    [1, 0, 1, 1],
    [1, 1, 0, 1],
    [1, 1, 1, 0],
]


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


class TestWave48CircuitBindings(unittest.TestCase):
    _aes_mat: list[list[int]]
    _aes_syn: dict

    @classmethod
    def setUpClass(cls) -> None:
        cls._aes_mat = _aes_mixcolumns_32x32()
        cls._aes_syn = ba.synthesize_gf2_xor(cls._aes_mat)
    def test_exports_and_bb_bridge(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+(-?[A-Za-z0-9.]+)?", ba.__version__), ba.__version__)
        self.assertIs(ba.bb_bridge, bb_bridge)
        self.assertIn("synthesize_mcm_shl", ba.__all__)
        self.assertIn("synthesize_gf2_xor", ba.__all__)
        self.assertIn("bb_bridge", ba.__all__)
        self.assertTrue(hasattr(bb_bridge, "parse_bb_tm"))

    def test_synthesize_mcm_shl_benchmarks_edge_cases_and_parity(self) -> None:
        check_parity = os.environ.get("BLIND_FORCE_CTYPES") != "1"
        expected_keys = {"targets", "ops", "output_map", "op_count", "proved_optimal", "verified"}

        cases = [
            ([713, 1245, 2039], 12, None, 6, True),
            ([713, 1435, 2039], 12, None, 5, True),
            ([15], 12, None, 1, True),
            ([77], 12, None, 3, True),
            ([-713, 1245, -2039], 12, None, 6, True),
            ([0], 12, None, 0, True),
            ([0, 1, -2, 4, -8, 16, -(1 << 63)], 12, None, 0, True),
            ([-15, 30, -60, 0], 12, None, 1, True),
            ([], 12, None, 0, True),
        ]

        for targets, max_shift, max_ops, want_ops, want_opt in cases:
            res = ba.synthesize_mcm_shl(targets, max_shift=max_shift, max_ops=max_ops)
            self.assertEqual(set(res.keys()), expected_keys)
            self.assertEqual(res["targets"], targets)
            self.assertEqual(res["op_count"], want_ops, f"targets={targets}")
            self.assertEqual(len(res["ops"]), want_ops)
            self.assertEqual(res["proved_optimal"], want_opt, f"targets={targets}")
            self.assertIs(res["verified"], True)
            self.assertEqual(_simulate_mcm_exact(res, x=1), targets)
            self.assertEqual(_simulate_mcm_exact(res, x=17), [17 * t for t in targets])
            if check_parity:
                ct = _circuit.synthesize_mcm_shl(targets, max_shift=max_shift, max_ops=max_ops)
                self.assertEqual(res, ct, f"PyO3 != ctypes for targets={targets}")

        # Negative / zero output sign invariants
        neg_zero = ba.synthesize_mcm_shl([-713, 0, 1245, -2039])
        self.assertEqual([o["sign"] for o in neg_zero["output_map"]], [-1, 0, 1, -1])
        self.assertIsNone(neg_zero["output_map"][1]["reg"])
        if check_parity:
            self.assertEqual(neg_zero, _circuit.synthesize_mcm_shl([-713, 0, 1245, -2039]))

        # Invalid arguments raise ValueError / TypeError cleanly
        with self.assertRaises(ValueError):
            ba.synthesize_mcm_shl([15], max_shift=62)
        with self.assertRaises(TypeError):
            ba.synthesize_mcm_shl([True])

    def test_synthesize_gf2_xor_benchmarks_and_parity(self) -> None:
        check_parity = os.environ.get("BLIND_FORCE_CTYPES") != "1"
        expected_keys = {"rows", "cols", "ops", "outputs", "op_count", "proved_optimal", "verified"}

        # 1. SKINNY 4x4 (exact optimal = 3)
        skinny = ba.synthesize_gf2_xor(SKINNY_4X4)
        self.assertEqual(set(skinny.keys()), expected_keys)
        self.assertEqual(skinny["rows"], 4)
        self.assertEqual(skinny["cols"], 4)
        self.assertEqual(skinny["op_count"], 3)
        self.assertEqual(len(skinny["ops"]), 3)
        self.assertIs(skinny["proved_optimal"], True)
        self.assertIs(skinny["verified"], True)
        self.assertEqual(_simulate_gf2_exact(skinny), _matrix_row_masks(SKINNY_4X4))
        if check_parity:
            self.assertEqual(skinny, _circuit.synthesize_gf2_xor(SKINNY_4X4))

        # 2. Midori 4x4 (exact optimal = 6)
        midori = ba.synthesize_gf2_xor(MIDORI_4X4)
        self.assertEqual(midori["op_count"], 6)
        self.assertIs(midori["proved_optimal"], True)
        self.assertIs(midori["verified"], True)
        self.assertEqual(_simulate_gf2_exact(midori), _matrix_row_masks(MIDORI_4X4))
        if check_parity:
            self.assertEqual(midori, _circuit.synthesize_gf2_xor(MIDORI_4X4))

        # 3. Challenge-15 8x8 circulant (<= 16 XORs)
        c15_mat = _challenge15_8x8_circulant()
        c15 = ba.synthesize_gf2_xor(c15_mat)
        self.assertEqual(c15["rows"], 8)
        self.assertEqual(c15["cols"], 8)
        self.assertLessEqual(c15["op_count"], 16)
        self.assertIs(c15["verified"], True)
        self.assertEqual(_simulate_gf2_exact(c15), _matrix_row_masks(c15_mat))
        if check_parity:
            self.assertEqual(c15, _circuit.synthesize_gf2_xor(c15_mat))

        # 4. Full 32x32 FIPS 197 AES MixColumns (<= 97 XORs vs 152 naive)
        aes_mat = self._aes_mat
        self.assertEqual(sum(sum(r) for r in aes_mat), 184)
        aes = self._aes_syn
        self.assertEqual(aes["rows"], 32)
        self.assertEqual(aes["cols"], 32)
        self.assertLessEqual(aes["op_count"], 97)
        self.assertEqual(len(aes["ops"]), aes["op_count"])
        self.assertIs(aes["verified"], True)
        self.assertEqual(_simulate_gf2_exact(aes), _matrix_row_masks(aes_mat))
        if check_parity:
            self.assertEqual(aes, _circuit.synthesize_gf2_xor(aes_mat))

        # 5. Edge cases: zero / unit rows and validation errors
        edge_mat = [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0]]
        edge = ba.synthesize_gf2_xor(edge_mat)
        self.assertEqual(edge["op_count"], 0)
        self.assertIs(edge["proved_optimal"], True)
        self.assertIsNone(edge["outputs"][0]["reg"])
        self.assertEqual(_simulate_gf2_exact(edge), _matrix_row_masks(edge_mat))
        if check_parity:
            self.assertEqual(edge, _circuit.synthesize_gf2_xor(edge_mat))

        with self.assertRaises(ValueError):
            ba.synthesize_gf2_xor([[2, 0], [0, 1]])
        with self.assertRaises(ValueError):
            ba.synthesize_gf2_xor([[1, 0], [1]])
        with self.assertRaises(TypeError):
            ba.synthesize_gf2_xor([[True, 0], [0, 1]])

    def test_mcp_synthesize_mcm_shl_and_gf2_xor(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        exe = _blind_exe()
        if not exe.exists():
            self.skipTest(f"release binary missing at {exe}; run cargo build --release --workspace")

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
                        "clientInfo": {"name": "w48-test", "version": ba.__version__},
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
            self.assertIn("blind_synthesize_mcm_shl", names)
            self.assertIn("blind_synthesize_gf2_xor", names)

            # Live MCP blind_synthesize_mcm_shl (exact parity with Python binding)
            mcp_mcm_6 = _call_mcp_tool(
                proc, 3, "blind_synthesize_mcm_shl", {"targets": [713, 1245, 2039]}
            )
            self.assertEqual(mcp_mcm_6["op_count"], 6)
            self.assertIs(mcp_mcm_6["proved_optimal"], True)
            self.assertIs(mcp_mcm_6["verified"], True)
            self.assertEqual(mcp_mcm_6, ba.synthesize_mcm_shl([713, 1245, 2039]))

            mcp_mcm_5 = _call_mcp_tool(
                proc, 4, "blind_synthesize_mcm_shl", {"targets": [713, 1435, 2039], "max_shift": 12}
            )
            self.assertEqual(mcp_mcm_5["op_count"], 5)
            self.assertIs(mcp_mcm_5["proved_optimal"], True)
            self.assertEqual(mcp_mcm_5, ba.synthesize_mcm_shl([713, 1435, 2039]))

            # Live MCP blind_synthesize_gf2_xor (SKINNY, Midori, & full 32x32 AES MixColumns)
            mcp_skinny = _call_mcp_tool(
                proc, 5, "blind_synthesize_gf2_xor", {"matrix": SKINNY_4X4}
            )
            self.assertEqual(mcp_skinny["op_count"], 3)
            self.assertIs(mcp_skinny["proved_optimal"], True)
            self.assertIs(mcp_skinny["verified"], True)
            self.assertEqual(mcp_skinny, ba.synthesize_gf2_xor(SKINNY_4X4))

            mcp_midori = _call_mcp_tool(
                proc, 6, "blind_synthesize_gf2_xor", {"matrix": MIDORI_4X4}
            )
            self.assertEqual(mcp_midori["op_count"], 6)
            self.assertIs(mcp_midori["proved_optimal"], True)
            self.assertEqual(mcp_midori, ba.synthesize_gf2_xor(MIDORI_4X4))

            aes_mat = self._aes_mat
            mcp_aes = _call_mcp_tool(proc, 7, "blind_synthesize_gf2_xor", {"matrix": aes_mat})
            self.assertLessEqual(mcp_aes["op_count"], 97)
            self.assertIs(mcp_aes["verified"], True)
            self.assertEqual(mcp_aes, self._aes_syn)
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
