"""Wave 64B (Blind v2.1.0) End-to-End Integration, PyO3==ctypes Parity, Studio v4.1, MCP (32 tools), and Adversarial Tests."""

from __future__ import annotations

import json
import os
import re
import socket
import subprocess
import sys
import time
import unittest
import urllib.request
from pathlib import Path
from typing import Any

import blind_tipl as ba

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"


def _blind_exe() -> Path:
    name = "blind.exe" if os.name == "nt" else "blind"
    return REPO_ROOT / "target" / "release" / name


def _free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def _http_req(url: str, body: dict[str, Any] | None = None) -> tuple[int, str, str]:
    data = None if body is None else json.dumps(body).encode("utf-8")
    headers = {"Content-Type": "application/json"} if data is not None else {}
    req = urllib.request.Request(url, data=data, headers=headers, method="POST" if data is not None else "GET")
    with urllib.request.urlopen(req, timeout=15) as resp:
        return resp.status, resp.headers.get("Content-Type", ""), resp.read().decode("utf-8")


def _wait_health(base: str, proc: subprocess.Popen[str]) -> None:
    deadline = time.monotonic() + 12.0
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            out, err = proc.communicate(timeout=2)
            raise RuntimeError(f"blind ui exited early ({proc.returncode}): {out}\n{err}")
        try:
            code, _, _ = _http_req(f"{base}/api/health")
            if code == 200:
                return
        except Exception:
            time.sleep(0.1)
    raise RuntimeError("timed out waiting for blind ui /api/health")


class _RunningStudio:
    def __init__(self) -> None:
        self.port = _free_port()
        self.base = f"http://127.0.0.1:{self.port}"
        self.proc: subprocess.Popen[str] | None = None

    def __enter__(self) -> str:
        exe = _blind_exe()
        if not exe.exists():
            raise unittest.SkipTest(f"release binary missing at {exe}")
        self.proc = subprocess.Popen(
            [str(exe), "ui", "--port", str(self.port)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            _wait_health(self.base, self.proc)
        except Exception:
            self.__exit__(None, None, None)
            raise
        return self.base

    def __exit__(self, *_exc: object) -> None:
        if self.proc is not None:
            if self.proc.poll() is None:
                self.proc.terminate()
                try:
                    self.proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self.proc.kill()
                    self.proc.wait(timeout=5)
            if self.proc.stdout is not None:
                self.proc.stdout.close()
            if self.proc.stderr is not None:
                self.proc.stderr.close()


_PARITY_PROBE_SCRIPT = r"""
import json, sys
import blind_tipl as bt

ops_prune = [
    ((1,), (), ()),
    ((2,), (), ()),
    ((0,), (), (1, 2)),
    ((3,), (), (1,)),
    ((1, 2), (), (4,)),
    ((2, 5), (), (6,)),
]
ops_relay = [((0, 1), (), ()), ((2,), (), (1,))]
ops_rot3 = [
    ((0, 1), (), (3, 4)),
    ((3,), (), (0, 1)),
    ((0,), (), (3,)),
    ((1,), (), (0,)),
    ((2,), (), (1,)),
    ((3,), (), (2,)),
    ((4,), (), (0, 3)),
    ((3,), (), (1, 2)),
]

cone = bt.PathCone.positive_orthant(4).intersect_path(
    (((1, -1, 0, 0), 3), ((0, 1, -1, 0), 3), ((0, 0, 1, -1), 3))
)
lt, eq, gt = cone.split_ternary((1, -2, 1, 0))
c2 = bt.PathCone.positive_orthant(2).intersect((1, -1), 3)
img2 = sorted(c2.linear_image(((1, 1), (0, 1))) or [])
wit4 = cone.interior_witness()
q_batch, _elapsed = bt.resolve_delta_sign_batch(
    [
        ((3, -5), (((1, -2), 3),)),
        ((3, -6), (((1, -2), 2),)),
        ((1, 0, -1), (((1, -1, 0), 3), ((0, 1, -1), 3))),
    ],
    False,
)

win_past = bt.render_table_window("1", "1", 8, 8, coord="godel", mode="past", limits="l0")
win_past_m = bt.render_table_window("1", "1", 4, 8, coord="morton", mode="past", limits="l0")
# Drop nondeterministic timing fields before comparing parity
for w in (win_past, win_past_m):
    w["stats"].pop("elapsed_us", None)
    w["stats"].pop("cells_per_sec", None)

cell = bt.inspect_table_cell("4", "6", coord="godel", limits="l0", mode="past")
atlas = bt.build_prime_atlas(1, 200, limits="l0")
inv3 = bt.inverse_search_primes([([5, 2], [3, 0]), ([2, 5], [0, 3])], 1, 500, "l0", 3)

out = {
    "version": bt.__version__,
    "cone_stateless": [
        bt.resolve_delta_sign((3, -5), (((1, -2), 3),)),
        bt.resolve_delta_sign((3, -6), (((1, -2), 2),)),
        bt.resolve_delta_sign((2, -1), (((1, -1), 3), ((1, -1), 1)), False),
        list(bt.query_sign_possibilities((1, 0, -1), (((1, -1, 0), 3), ((0, 1, -1), 3)), False)),
        bt.path_is_feasible(2, (((1, -1), 3), ((1, -1), 1))),
        q_batch,
    ],
    "cone_stateful": {
        "dim": cone.dim,
        "is_empty": cone.is_empty,
        "num_rays": cone.num_rays,
        "query": list(cone.query_sign((1, 0, 0, -1))),
        "splits_nonempty": [not lt.is_empty, not eq.is_empty, not gt.is_empty],
        "eq_rays_count": len(eq.rays() or []),
        "img2": [list(r) for r in img2],
        "wit4": list(wit4) if wit4 is not None else None,
        "empty_is_empty": bt.PathCone.empty_cone(3).is_empty,
    },
    "prune": bt.prune_cone_dead_ops(ops_prune, 7),
    "past_preds": bt.past_predecessors(ops_relay, [5, 3, 0], width=3, max_preds=16),
    "past_profile": bt.past_forest_profile(ops_relay, width=3, stop_variable=0),
    "past_profile_pid4": bt.past_forest_profile(4, stop_variable=0),
    "basin_prove": bt.backward_basin_prove(ops_relay, [9, 3, 4], 0, lean4=True, smt2=True),
    "basin_prove_pid4": bt.backward_basin_prove(4, [13, 11, 9], 0, lean4=False, smt2=False),
    "cone_router": bt.cone_router_prove(ops_rot3, [1, 2, 3, 0, 0], 0, lean4=True, smt2=True),
    "prime_l3": bt.prime_decompose_level3(ops_prune, width=7),
    "win_past": win_past,
    "win_past_m": win_past_m,
    "cell": cell,
    "atlas_taxonomy": {
        "conservative_count": atlas["conservative_count"],
        "dissipative_count": atlas["dissipative_count"],
        "mean_goe_permille": atlas["mean_goe_permille"],
        "saturated_basin_count": atlas["saturated_basin_count"],
        "first_entry_keys": sorted(atlas["entries"][0].keys()) if atlas["entries"] else [],
    },
    "inv3": inv3,
}
print(json.dumps(out, sort_keys=True))
"""


class TestWave64V210(unittest.TestCase):
    def test_version_and_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+", ba.__version__), ba.__version__)
        for sym in (
            "PathCone",
            "resolve_delta_sign",
            "resolve_delta_sign_batch",
            "query_sign_possibilities",
            "path_is_feasible",
            "prune_cone_dead_ops",
            "past_predecessors",
            "past_forest_profile",
            "backward_basin_prove",
            "cone_router_prove",
            "prime_decompose_level3",
        ):
            self.assertIn(sym, ba.__all__)
            self.assertTrue(hasattr(ba, sym), f"missing export {sym}")

    def test_pyo3_equals_ctypes_full_v210_and_cone_parity(self) -> None:
        env_base = dict(os.environ)
        env_base["PYTHONPATH"] = str(PYTHON_DIR)

        env_pyo3 = dict(env_base)
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_SCRIPT],
            env=env_pyo3,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )

        env_ct = dict(env_base)
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        p_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_SCRIPT],
            env=env_ct,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )

        d_pyo3 = json.loads(p_pyo3.stdout)
        d_ct = json.loads(p_ct.stdout)
        self.assertEqual(d_pyo3, d_ct, "PyO3 and BLIND_FORCE_CTYPES=1 outputs diverged!")

        # Spot-check key mathematical results
        self.assertTrue(d_pyo3["basin_prove"]["proven"])
        self.assertEqual(d_pyo3["basin_prove"]["axiom"], "BackwardBasinSaturation")
        self.assertIn("def inBasin", d_pyo3["basin_prove"]["lean4"])
        self.assertIn("(set-logic LIA)", d_pyo3["basin_prove"]["smt2"])
        self.assertTrue(d_pyo3["cone_router"]["proven"])
        self.assertEqual(d_pyo3["cone_router"]["axiom"], "ConeRouterLock")
        self.assertIn("theorem never_zero", d_pyo3["cone_router"]["lean4"])
        self.assertEqual(d_pyo3["prime_l3"]["cone_pruned_ops"], 1)
        self.assertFalse(d_pyo3["prime_l3"]["is_irreducible_prime"])
        self.assertIn("past_counts", d_pyo3["win_past"]["stats"])
        self.assertEqual(sum(d_pyo3["win_past"]["stats"]["past_counts"]), 64)
        self.assertIn("in_degree_kind", d_pyo3["cell"])
        self.assertIn("predecessors_sample", d_pyo3["cell"])
        self.assertIn("row_goe_permille", d_pyo3["cell"])
        self.assertIn("backward_basin_depth", d_pyo3["cell"])
        self.assertIn("is_conservative", d_pyo3["atlas_taxonomy"]["first_entry_keys"])
        self.assertIn("goe_permille", d_pyo3["atlas_taxonomy"]["first_entry_keys"])
        self.assertIn("finite_basin_depth", d_pyo3["atlas_taxonomy"]["first_entry_keys"])
        self.assertTrue(d_pyo3["inv3"]["found"])

    def test_adversarial_zero_false_positives_on_halting_pids(self) -> None:
        pool = ba.Pool()
        l0 = ba.Limits(max_depth=0)
        halters_checked = 0
        probes = ([1, 2, 3, 4], [3, 5, 2, 1], [5, 2, 4, 3], [2, 2, 1, 5])
        for pid in range(1, 2000):
            prog = pool.analyze(pid, limits=l0)
            w = prog.width
            if w == 0 or w > 4:
                continue
            for p in probes:
                init = p[:w]
                for sv in range(w):
                    if init[sv] == 0:
                        continue
                    sr = prog.first_zero_until(init, 24, sv)
                    if sr.kind == "found":
                        rep = ba.backward_basin_prove(pid, init, stop_variable=sv, lean4=False, smt2=False)
                        self.assertFalse(
                            rep["proven"],
                            f"FALSE POSITIVE Axiom 18 on halting PID {pid} init={init} sv={sv}!",
                        )
                        halters_checked += 1
                        break
                if halters_checked >= 30:
                    break
            if halters_checked >= 30:
                break
        self.assertGreaterEqual(halters_checked, 30)

        # Positive zero-axiom audit on real saturated PIDs & multi-layer relays
        for prog, init in (
            ([((0, 1), (), ()), ((2,), (), (1,))], [9, 3, 4]),
            ([((0, 1), (3,), (2,)), ((3, 2), (), ())], [7, 4, 2, 5]),
            (4, [13, 11, 9]),
            (6, [13, 11, 9, 7]),
            (12, [13, 11, 9, 7, 5]),
            (16, [13, 11, 9, 7, 5]),
        ):
            rep = ba.backward_basin_prove(prog, init, stop_variable=0, lean4=True, smt2=True)
            self.assertTrue(rep["proven"], f"expected Axiom 18 proof for {prog}")
            lean_src = rep["lean4"]
            self.assertIsNotNone(lean_src)
            for forbidden in ("axiom ", "\naxiom", "sorry", "admit", "import Mathlib", "native_decide"):
                self.assertNotIn(forbidden, lean_src)
            self.assertIn("(set-logic LIA)", rep["smt2"])

    def test_live_http_studio_v41_past_mode_and_inspector(self) -> None:
        with _RunningStudio() as base:
            code, _, raw = _http_req(f"{base}/api/health")
            self.assertEqual(code, 200)
            self.assertEqual(json.loads(raw)["version"], ba.__version__)

            # Static asset offline hygiene & Studio v4.1 Past bindings
            code, _, js = _http_req(f"{base}/ui_table.js")
            self.assertEqual(code, 200)
            self.assertNotIn("http://", js)
            self.assertNotIn("https://", js)
            for marker in (
                '"past"',
                "in_degree_kind",
                "in_degree_count",
                "predecessors_sample",
                "row_goe_permille",
                "backward_basin_depth",
            ):
                self.assertIn(marker, js)

            # POST /api/table-window mode="past" (Godel + Morton)
            for coord in ("godel", "morton"):
                code, _, raw = _http_req(
                    f"{base}/api/table-window",
                    {
                        "p0": "1",
                        "s0": "1",
                        "rows": 8,
                        "cols": 8,
                        "coord": coord,
                        "mode": "past",
                        "limits": "l0",
                    },
                )
                self.assertEqual(code, 200)
                win = json.loads(raw)
                self.assertTrue(win["ok"])
                self.assertEqual(win["mode"], "past")
                self.assertEqual(len(win["codes"]), 64)
                self.assertTrue(all(0 <= c <= 3 for c in win["codes"]))
                self.assertEqual(sum(win["stats"]["past_counts"]), 64)

            # POST /api/table-cell Past Inspector fields
            code, _, raw = _http_req(
                f"{base}/api/table-cell",
                {"pid": "4", "s": "6", "coord": "godel", "mode": "past", "limits": "l0"},
            )
            self.assertEqual(code, 200)
            cell = json.loads(raw)
            self.assertTrue(cell["ok"])
            self.assertIn(cell["in_degree_kind"], ("GardenOfEden", "Finite", "InfiniteRay"))
            self.assertIn("in_degree_count", cell)
            self.assertIsInstance(cell["predecessors_sample"], list)
            self.assertIsNotNone(cell["row_goe_permille"])
            self.assertIn("backward_basin_depth", cell)

            # Existing Studio v4 endpoints preserved
            code, _, raw = _http_req(
                f"{base}/api/circuit-certify",
                {"preset": "aes_mixcolumns_92", "emit_lean4": False},
            )
            self.assertEqual(code, 200)
            self.assertTrue(json.loads(raw)["verified"])

    def test_live_mcp_32_tools_and_v210_calls(self) -> None:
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
                    "clientInfo": {"name": "w64b-test", "version": ba.__version__},
                },
            },
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_past_forest",
                    "arguments": {
                        "ops": [[[0, 1], [], []], [[2], [], [1]]],
                        "width": 3,
                        "state": ["5", "3", "0"],
                        "initial": ["9", "3", "4"],
                        "stop_variable": 0,
                        "lean4": True,
                        "smt2": True,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_prune_cone",
                    "arguments": {
                        "ops": [
                            [[1], [], []],
                            [[2], [], []],
                            [[0], [], [1, 2]],
                            [[3], [], [1]],
                            [[1, 2], [], [4]],
                            [[2, 5], [], [6]],
                        ],
                        "width": 7,
                        "include_level3_sieve": True,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "blind_render_table_window",
                    "arguments": {"p0": "1", "s0": "1", "rows": 4, "cols": 8, "coord": "godel", "mode": "past"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 6,
                "method": "tools/call",
                "params": {
                    "name": "blind_prime_atlas_search",
                    "arguments": {"p0": "1", "count": 200, "limits": "l0"},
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
        resps = {
            r["id"]: r for r in (json.loads(line) for line in proc.stdout.splitlines() if line.strip())
        }
        self.assertEqual(resps[1]["result"]["serverInfo"]["version"], ba.__version__)
        names = [t["name"] for t in resps[2]["result"]["tools"]]
        self.assertEqual(len(names), 44)
        self.assertIn("blind_past_forest", names)
        self.assertIn("blind_prune_cone", names)

        for rid in (3, 4, 5, 6):
            self.assertFalse(resps[rid]["result"]["isError"], resps[rid])

        r3 = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertTrue(r3["profile"]["basin_saturated"])
        self.assertIn(r3["predecessors"]["in_degree_kind"], ("GardenOfEden", "Finite", "InfiniteRay"))
        self.assertTrue(r3["backward_basin_proof"]["proven"])
        self.assertEqual(r3["backward_basin_proof"]["axiom"], "BackwardBasinSaturation")
        self.assertIn("def inBasin", r3["backward_basin_proof"]["lean4"])
        self.assertIn("(set-logic LIA)", r3["backward_basin_proof"]["smt2"])

        r4 = json.loads(resps[4]["result"]["content"][0]["text"])
        self.assertTrue(r4["complete"])
        self.assertEqual(r4["dead_op_indices"], [5])
        self.assertEqual(r4["level3_sieve"]["cone_pruned_ops"], 1)

        r5 = json.loads(resps[5]["result"]["content"][0]["text"])
        self.assertEqual(r5["mode"], "past")
        self.assertEqual(sum(r5["stats"]["past_counts"]), 32)

        r6 = json.loads(resps[6]["result"]["content"][0]["text"])
        self.assertIn("conservative_count", r6)
        self.assertIn("mean_goe_permille", r6)
        self.assertIn("saturated_basin_count", r6)


if __name__ == "__main__":
    unittest.main()
