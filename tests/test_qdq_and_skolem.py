"""Wave 47 bindings tests: EdgeDd v3 (rel<=256), signed Skolem LRS, & MCP."""

from __future__ import annotations

import json
import os
import subprocess
import unittest
from pathlib import Path

from tests._cli_util import find_cli_binary

import blind_tipl as ba
from blind_tipl import _bridge, _verify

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


def _build_relu_layer_ops(k: int) -> tuple[tuple, int, list[int]]:
    ops = tuple(((2 * i,), (2 * i + 1,), (2 * k,)) for i in range(k))
    return ops, 2 * k + 1, [2 * i + 1 for i in range(k)]


def _build_fanin_ops(k: int) -> tuple[tuple, int, list[int]]:
    sink, aux = 2 * k, 2 * k + 1
    ops = (((aux,), (), ()),) + tuple(((i,), (k + i,), (sink,)) for i in range(k))
    return ops, 2 * k + 2, list(range(k, 2 * k))


def _py_tipl_d0_run(ops: tuple, state: list[int], steps: int) -> list[int]:
    st = list(state)
    for _ in range(steps):
        for srcs, guards, tgts in ops:
            if all(st[g] > 0 for g in guards):
                s = srcs[0]
                amt, st[s] = st[s], 0
                if amt:
                    for t in tgts:
                        st[t] += amt
    return st


class TestWave47Bindings(unittest.TestCase):
    def test_edge_dd_v3_k64_k70_auto_k128_and_k8_sacred_invariant(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        b_d0 = _bridge.Limits(max_deltas=0)
        check_parity = os.environ.get("BLIND_FORCE_CTYPES") != "1"

        # 1. Sacred invariant: k = 8 in mode="auto" preserves exact LeafMatrix v1 keys & hash
        ops8, _, _ = _build_fanin_ops(8)
        pid8, _ = ba.encode(ops8, limits=d0)
        info8 = ba.leaf_matrix_info(pid8, limits=d0)
        self.assertEqual(
            set(info8.keys()),
            {"width", "hash_hex", "node_count", "root", "formatted"},
        )
        self.assertNotIn("mode", info8)
        with ba.Pool() as pool:
            cert8 = pool.inspect(pid8, limits=d0)
            self.assertEqual(info8["hash_hex"], cert8["quotient_hash"])
        if check_parity:
            self.assertEqual(info8, _bridge.leaf_matrix_info(pid8, limits=b_d0))

        # 2. Explicit mode="edge_dd_v3" for k = 64, 128 and auto-dispatch for k = 70, 128
        cases = [
            (64, "edge_dd_v3"),
            (70, "auto"),
            (128, "edge_dd_v3"),
            (128, "auto"),
        ]
        with ba.Pool() as pool:
            for k, mode in cases:
                ops, width, guard_vars = _build_relu_layer_ops(k)
                pid, order = ba.encode(ops, limits=d0, index_to_name=True)

                info = ba.leaf_matrix_info(pid, limits=d0, mode=mode)
                self.assertEqual(info["mode"], "edge_dd_v3")
                self.assertEqual(info["relevant_guards"], k)
                self.assertEqual(info["relevant_vars"], k)
                self.assertEqual(info["edge_dd_nodes"], k + 1)
                self.assertEqual(info["node_count"], k + 1)
                self.assertEqual(info["width"], width)
                self.assertEqual(len(info["quotient_hash"]), 64)
                self.assertEqual(info["hash_hex"], info["quotient_hash"])
                self.assertTrue(info["supports_256"])
                self.assertEqual(info["linear_regions_bound"], str(1 << k))
                if check_parity:
                    self.assertEqual(info, _bridge.leaf_matrix_info(pid, limits=b_d0, mode=mode))

                info_syn = ba.leaf_matrix(pid, limits=d0, synthesize=True, mode=mode)
                self.assertIn("synthesis", info_syn)
                syn = info_syn["synthesis"]
                self.assertIn("ops", syn)
                self.assertIn("pid", syn)
                self.assertIn("ops_count", syn)
                self.assertEqual(syn["ops_count"], len(syn["ops"]))
                self.assertIsInstance(syn["pid"], int)
                self.assertGreater(syn["pid"], 0)
                if check_parity:
                    self.assertEqual(
                        info_syn, _bridge.leaf_matrix(pid, limits=b_d0, synthesize=True, mode=mode)
                    )

                # Synthesized PID re-compiled under edge_dd_v3 must match quotient_hash!
                syn_info = ba.leaf_matrix_info(syn["pid"], limits=d0, mode="edge_dd_v3")
                self.assertEqual(syn_info["quotient_hash"], info["quotient_hash"])
                self.assertEqual(syn_info["relevant_guards"], k)

                # Exact I/O parity check on synthesized PID
                syn_prog = pool.analyze(syn["pid"], limits=d0)
                imap = syn["indexmap"]
                st_orig = [(i % 5) + 1 for i in range(width)]
                for idx, g in enumerate(guard_vars):
                    st_orig[g] = 1 if (idx % 2 == 0) else 0
                st_enc = [st_orig[o] for o in order]
                syn_x0 = [0] * syn["width"]
                for ci, val in enumerate(st_enc):
                    syn_x0[imap[ci]] = val
                got = syn_prog.apply(syn_x0, steps=2)
                got_enc = [got[imap[ci]] for ci in range(width)]
                got_orig = [got_enc[order.index(i)] for i in range(width)]
                want_orig = _py_tipl_d0_run(ops, st_orig, 2)
                self.assertEqual(got_orig, want_orig, f"I/O mismatch for k={k} mode={mode}")

    def test_decide_skolem_lrs_purser_gaps_real_dom_modular_late_zero_and_parity(self) -> None:
        check_parity = os.environ.get("BLIND_FORCE_CTYPES") != "1"

        t15 = (3**15) - 1
        t25 = 1 << 25
        cases = [
            # Purser gap 1: order-3 signed zero + periodic non-zero
            ([2, -2, 1], [1, 1, 0], None, True, "ZeroFound", None, 2),
            ([2, -2, 1], [1, 1, 1], None, True, "NeverZero", "CyclotomicPeriodic", None),
            # Purser gap 2: order-4 complex positivity zero + quasi-polynomial non-zero
            ([2, -3, 2, -1], [1, 2, 1, 0], None, False, "ZeroFound", None, 3),
            ([2, -3, 2, -1], [1, 2, 1, 1], None, False, "NeverZero", "CyclotomicQuasiPoly", None),
            # Purser gap 3: order-5 frontier periodic
            ([1, -1, 1, -1, 1], [2, 1, 1, 2, 1], None, True, "NeverZero", "CyclotomicPeriodic", None),
            # Signed real-dominant root (positive & negative dominant roots)
            ([4, -4, 4, -3], [2, 4, 10, 28], None, False, "NeverZero", "RealDominantRoot", None),
            ([-3, -1, -3], [1, -3, 9], None, False, "NeverZero", "RealDominantRoot", None),
            # ModularNonZero (order-3 complex-dominant)
            ([1, -3, 1], [1, 1, 1], None, True, "NeverZero", "ModularNonZero", None),
            # Late-zero soundness with short horizons
            ([3, 1, -3], [2 - t15, 2 - t15, 10 - t15], 8, False, "ZeroFound", None, 15),
            (
                [3, -3, 3, -2],
                [2 - t25, 2 - t25, 3 - t25, 8 - t25],
                10,
                False,
                "ZeroFound",
                None,
                25,
            ),
        ]

        for coeffs, init, horizon, req_smt2, want_verdict, want_kind, want_idx in cases:
            res = ba.decide_skolem_lrs(coeffs, init, horizon=horizon, smt2=req_smt2)
            self.assertEqual(res["verdict"], want_verdict, f"coeffs={coeffs} init={init}")
            self.assertEqual(res["proof_kind"], want_kind, f"coeffs={coeffs} init={init}")
            self.assertEqual(res["zero_index"], want_idx, f"coeffs={coeffs} init={init}")
            self.assertTrue(res["verified"], f"unverified verdict for {coeffs}/{init}: {res}")
            if want_verdict == "NeverZero":
                self.assertIsInstance(res["cutoff_n"], int)
            if req_smt2 and want_kind in ("CyclotomicPeriodic", "ModularNonZero"):
                self.assertIsInstance(res["smt2"], str)
                self.assertIn("(set-logic QF_LIA)", res["smt2"])
            if check_parity:
                ct = _verify.decide_skolem_lrs(coeffs, init, horizon=horizon, smt2=req_smt2)
                self.assertEqual(res, ct, f"PyO3 != ctypes for {coeffs}/{init}")

        # Verify smt2=False omits smt2 even when engine can emit one
        no_smt = ba.decide_skolem_lrs([1, -3, 1], [1, 1, 1], smt2=False)
        self.assertEqual(no_smt["proof_kind"], "ModularNonZero")
        self.assertIsNone(no_smt["smt2"])
        if check_parity:
            self.assertEqual(no_smt, _verify.decide_skolem_lrs([1, -3, 1], [1, 1, 1], smt2=False))

    def test_mcp_decide_skolem(self) -> None:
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
            _send_rpc(
                proc,
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {
                        "protocolVersion": "2024-11-05",
                        "capabilities": {},
                        "clientInfo": {"name": "w47-test", "version": "1.7.0"},
                    },
                },
            )

            listed = _send_rpc(proc, {"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
            names = {t["name"] for t in listed["result"]["tools"]}
            self.assertIn("blind_decide_skolem", names)
            self.assertIn("blind_verify_its", names)

            # MCP blind_decide_skolem: Purser gap 3 + ModularNonZero + late-zero
            mcp_p3 = _call_mcp_tool(
                proc,
                5,
                "blind_decide_skolem",
                {"coeffs": [1, -1, 1, -1, 1], "init": [2, 1, 1, 2, 1], "smt2": True},
            )
            self.assertEqual(mcp_p3["verdict"], "NeverZero")
            self.assertEqual(mcp_p3["proof_kind"], "CyclotomicPeriodic")
            self.assertTrue(mcp_p3["verified"])
            self.assertIn("(set-logic QF_LIA)", mcp_p3["smt2"])

            mcp_mod = _call_mcp_tool(
                proc,
                6,
                "blind_decide_skolem",
                {"coeffs": [1, -3, 1], "init": [1, 1, 1], "smt2": True},
            )
            self.assertEqual(mcp_mod["verdict"], "NeverZero")
            self.assertEqual(mcp_mod["proof_kind"], "ModularNonZero")
            self.assertTrue(mcp_mod["verified"])

            t15 = (3**15) - 1
            mcp_late = _call_mcp_tool(
                proc,
                7,
                "blind_decide_skolem",
                {"coeffs": [3, 1, -3], "init": [2 - t15, 2 - t15, 10 - t15], "horizon": 8},
            )
            self.assertEqual(mcp_late["verdict"], "ZeroFound")
            self.assertEqual(mcp_late["zero_index"], 15)
            self.assertTrue(mcp_late["verified"])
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
