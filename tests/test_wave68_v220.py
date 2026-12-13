"""Wave 67-68 (Blind v2.2.0) Surface Integration, PyO3==ctypes Parity, Studio v4.2, and 34 MCP Tools."""

from __future__ import annotations

import json
import os
import socket
import subprocess
import sys
import time
import unittest
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as ba  # noqa: E402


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
    req = urllib.request.Request(
        url, data=data, headers=headers, method="POST" if data is not None else "GET"
    )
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


def _find_depth2_canonical_pid() -> int:
    with ba.Pool() as pool:
        for cand in range(1, 50_000):
            prog = pool.analyze(cand)
            if prog.depth >= 2:
                return cand
    raise AssertionError("failed to locate a canonical depth >= 2 PID")


_PARITY_PROBE_SCRIPT = r"""
import base64, json
import blind_tipl as bt

# Find canonical depth >= 2 PID deterministically
with bt.Pool() as pool:
    d2_pid = None
    d2_width = 0
    for cand in range(1, 50000):
        prog = pool.analyze(cand)
        if prog.depth >= 2:
            d2_pid = cand
            d2_width = prog.width
            break
    pool.shrink_to_fit()
    assert pool.analyze(19).has_calls
    closed_err = False
try:
    pool.shrink_to_fit()
except RuntimeError:
    closed_err = True

# 1. render_table_window as_bytes=True vs as_bytes=False (small + 512x512)
win_list = bt.render_table_window("1", "1", 16, 16, coord="godel", mode="past", limits="canonical", as_bytes=False)
win_bytes = bt.render_table_window("1", "1", 16, 16, coord="godel", mode="past", limits="canonical", as_bytes=True)
assert isinstance(win_list["codes"], list) and isinstance(win_list["magnitudes"], list)
assert isinstance(win_bytes["codes"], bytes) and isinstance(win_bytes["magnitudes"], bytes)
assert list(win_bytes["codes"]) == win_list["codes"]
assert list(win_bytes["magnitudes"]) == win_list["magnitudes"]

win512 = bt.render_table_window("1", "1", 512, 512, coord="godel", mode="one_step", limits="l0", as_bytes=True)
assert isinstance(win512["codes"], bytes) and len(win512["codes"]) == 512 * 512
assert isinstance(win512["magnitudes"], bytes) and len(win512["magnitudes"]) == 512 * 512

# 2. PID 19 at (0,0) -> InfiniteRay; depth=2 (PID 415) exact under Wave 70 (InfiniteRay at 0), depth>=5 -> Unknown (code=4)
win_p19 = bt.render_table_window(19, 1, 1, 1, coord="godel", mode="past", limits="canonical", as_bytes=True)
cell_p19 = bt.inspect_table_cell(19, 1, coord="godel", mode="past", limits="canonical")
preds_p19 = bt.past_predecessors(19, [0, 0], max_preds=8, limits=None)

win_d2 = bt.render_table_window(d2_pid, 1, 1, 8, coord="godel", mode="past", limits="canonical", as_bytes=True)
cell_d2 = bt.inspect_table_cell(d2_pid, 1, coord="godel", mode="past", limits="canonical")
preds_d2 = bt.past_predecessors(d2_pid, [0] * d2_width, max_preds=8, limits=None)

d5_body = (((5,), (), ()),)
for _d in range(4, -1, -1):
    d5_body = (bt.Call(((_d,), (), ()), d5_body),)
d5_pid, _ = bt.encode(d5_body, index_to_name=True)
preds_d5 = bt.past_predecessors(d5_pid, [0] * 6, max_preds=8, limits=None)
tree_d5 = bt.past_ancestor_tree(d5_pid, [0] * 6, max_depth=3, max_nodes=32, limits=None)

# 3. past_ancestor_tree (flat + CALL PID 19 + depth >= 2)
ops_relay = [((0, 1), (), ()), ((2,), (), (1,))]
tree_flat = bt.past_ancestor_tree(ops_relay, [0, 3, 2], max_depth=4, max_nodes=64, stop_variable=0)
tree_p19 = bt.past_ancestor_tree(19, [0, 0], max_depth=3, max_nodes=32, limits=None)
tree_d2 = bt.past_ancestor_tree(d2_pid, [0] * d2_width, max_depth=3, max_nodes=32, limits=None)

# 4. Wildcard None inverse synthesis at depths 1, 2, 3 & batch
q_d1_wc = [([5, 2], [3, None]), ([2, 5], [0, 3]), ([4, 4], [0, None])]
q_d2_wc = [([a, b], [max(0, b - a), None]) for a, b in [(2, 5), (7, 3), (4, 4), (0, 6), (9, 0)]]
l0 = bt.Limits(max_depth=0)
d3_inputs = [(1, 1, 10), (2, 1, 12), (1, 2, 15), (2, 2, 18), (3, 1, 14), (2, 3, 12), (2, 3, 7), (5, 4, 7), (0, 4, 15)]
with bt.Pool() as p3:
    prog1771 = p3.analyze(1771, limits=l0)
    q_d3_wc = []
    for idx, x in enumerate(d3_inputs):
        y = list(prog1771.apply(x, steps=3))
        if idx % 3 == 0:
            y[1] = None
        q_d3_wc.append((list(x), y))

inv_d1 = bt.inverse_search_primes(q_d1_wc, p0=1, count=2000, limits="l0", max_compose_depth=1)
inv_d2 = bt.inverse_search_primes(q_d2_wc, p0=1, count=2000, limits="l0", max_compose_depth=2)
inv_d3 = bt.inverse_search_primes(q_d3_wc, p0=1, count=10000, limits="l0", max_compose_depth=3)
inv_batch = bt.inverse_search_primes_batch(
    [q_d1_wc, [([5, 2], [3, 0]), ([2, 5], [0, 3])], q_d2_wc],
    p0=1, count=2000, limits="l0", max_compose_depth=2,
)

for w in (win_list, win_bytes, win512, win_p19, win_d2):
    w["stats"].pop("elapsed_us", None)
    w["stats"].pop("cells_per_sec", None)

out = {
    "closed_err": closed_err,
    "d2_pid": d2_pid,
    "win_bytes_codes_b64": base64.b64encode(win_bytes["codes"]).decode("ascii"),
    "win_bytes_mags_b64": base64.b64encode(win_bytes["magnitudes"]).decode("ascii"),
    "win_bytes_stats": win_bytes["stats"],
    "win512_head_codes": list(win512["codes"][:32]),
    "win512_head_mags": list(win512["magnitudes"][:32]),
    "win512_stats": win512["stats"],
    "win_p19": {"codes": list(win_p19["codes"]), "mags": list(win_p19["magnitudes"]), "stats": win_p19["stats"]},
    "cell_p19": cell_p19,
    "preds_p19": preds_p19,
    "win_d2": {"codes": list(win_d2["codes"]), "mags": list(win_d2["magnitudes"]), "stats": win_d2["stats"]},
    "cell_d2": cell_d2,
    "preds_d2": preds_d2,
    "preds_d5": preds_d5,
    "tree_flat": tree_flat,
    "tree_p19": tree_p19,
    "tree_d2": tree_d2,
    "tree_d5": tree_d5,
    "inv_d1": inv_d1,
    "inv_d2": inv_d2,
    "inv_d3": inv_d3,
    "inv_batch": inv_batch,
}
print(json.dumps(out, sort_keys=True))
"""


class TestWave68V220(unittest.TestCase):
    def test_exports_and_input_validation(self) -> None:
        self.assertIn("past_ancestor_tree", ba.__all__)
        self.assertTrue(hasattr(ba, "past_ancestor_tree"))
        with self.assertRaises((TypeError, ValueError)):
            ba.inverse_search_primes([([None, 1], [1, 1])], count=20)  # type: ignore[list-item]
        with self.assertRaises((ValueError, OverflowError)):
            ba.inverse_search_primes([([1, 1], [2**64, None])], count=20)
        with self.assertRaises((TypeError, ValueError)):
            ba.inverse_search_primes([([1, 1], [True, None])], count=20)

    def test_pyo3_equals_ctypes_full_v220_parity(self) -> None:
        env_base = dict(os.environ, PYTHONPATH=str(PYTHON_DIR))

        env_pyo3 = dict(env_base)
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_SCRIPT],
            env=env_pyo3,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        env_ct = dict(env_base)
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        p_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_SCRIPT],
            env=env_ct,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        d_pyo3 = json.loads(p_pyo3.stdout)
        d_ct = json.loads(p_ct.stdout)
        self.assertEqual(d_pyo3, d_ct, "PyO3 and BLIND_FORCE_CTYPES=1 diverged on v2.2.0 surface!")

        # Pool shrink_to_fit closed check
        self.assertTrue(d_pyo3["closed_err"])

        # PID 19 at (0,0) -> InfiniteRay across window, inspector, past_predecessors, and ancestor tree
        self.assertEqual(d_pyo3["win_p19"]["codes"], [3])
        self.assertEqual(d_pyo3["win_p19"]["stats"]["past_counts"], [0, 0, 0, 1, 0])
        self.assertEqual(d_pyo3["cell_p19"]["in_degree_kind"], "InfiniteRay")
        self.assertEqual(d_pyo3["preds_p19"]["in_degree_kind"], "InfiniteRay")
        self.assertTrue(len(d_pyo3["preds_p19"]["predecessors"]) > 0)
        self.assertEqual(d_pyo3["tree_p19"]["in_degree_kind"], "InfiniteRay")
        self.assertTrue(d_pyo3["tree_p19"]["hit_infinite_ray"])
        self.assertFalse(d_pyo3["tree_p19"]["saturated"])
        self.assertTrue(d_pyo3["tree_p19"]["has_calls"])

        # depth == 2 (PID 415) is exact under Wave 70 (InfiniteRay at zero), while depth >= 5 -> Unknown!
        self.assertEqual(d_pyo3["win_d2"]["codes"][0], 3)
        self.assertEqual(sum(d_pyo3["win_d2"]["stats"]["past_counts"]), 8)
        self.assertEqual(d_pyo3["cell_d2"]["in_degree_kind"], "InfiniteRay")
        self.assertEqual(d_pyo3["preds_d2"]["in_degree_kind"], "InfiniteRay")
        self.assertEqual(d_pyo3["tree_d2"]["in_degree_kind"], "InfiniteRay")
        self.assertTrue(d_pyo3["tree_d2"]["hit_infinite_ray"])
        self.assertEqual(d_pyo3["preds_d5"]["in_degree_kind"], "Unknown")
        self.assertEqual(d_pyo3["tree_d5"]["in_degree_kind"], "Unknown")
        self.assertFalse(d_pyo3["tree_d5"]["saturated"])
        self.assertEqual(d_pyo3["tree_d5"]["layer_counts"], [1])
        self.assertEqual(d_pyo3["tree_d5"]["total_nodes"], 1)

        # Flat ancestor tree
        self.assertIn(d_pyo3["tree_flat"]["in_degree_kind"], ("GardenOfEden", "Finite", "InfiniteRay"))
        self.assertGreaterEqual(d_pyo3["tree_flat"]["total_nodes"], 1)

        # Wildcard None inverse synthesis at depths 1, 2, 3 & batch
        self.assertTrue(d_pyo3["inv_d1"]["found"])
        self.assertTrue(d_pyo3["inv_d2"]["found"])
        self.assertTrue(d_pyo3["inv_d3"]["found"])
        self.assertEqual(len(d_pyo3["inv_batch"]), 3)
        self.assertTrue(all(r["found"] for r in d_pyo3["inv_batch"]))
        self.assertEqual(d_pyo3["inv_batch"][0], d_pyo3["inv_d1"])
        self.assertEqual(d_pyo3["inv_batch"][2], d_pyo3["inv_d2"])

    def test_render_table_window_512x512_as_bytes_speed_and_exactness(self) -> None:
        t0 = time.perf_counter()
        win = ba.render_table_window("1", "1", 512, 512, coord="godel", mode="one_step", limits="l0", as_bytes=True)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertIs(type(win["codes"]), bytes)
        self.assertIs(type(win["magnitudes"]), bytes)
        self.assertEqual(len(win["codes"]), 512 * 512)
        self.assertEqual(len(win["magnitudes"]), 512 * 512)
        self.assertLess(elapsed_ms, 5000.0)

    def test_live_studio_v42_past_tree_and_unknown_palette(self) -> None:
        d2_pid = _find_depth2_canonical_pid()
        with ba.Pool() as pool:
            d2_width = pool.analyze(d2_pid).width

        with _RunningStudio() as base:
            code, _, js = _http_req(f"{base}/ui_table.js")
            self.assertEqual(code, 200)
            self.assertNotIn("http://", js)
            self.assertNotIn("https://", js)
            self.assertNotIn("innerHTML", js)
            self.assertIn("Unknown (CALL)", js)
            self.assertIn("/api/past_tree", js)

            # Table window depth == 2 (PID 415) returns 5-element past_counts with exact InfiniteRay (code 3) at s=1
            code, _, raw = _http_req(
                f"{base}/api/table-window",
                {
                    "p0": str(d2_pid),
                    "s0": "1",
                    "rows": 1,
                    "cols": 8,
                    "coord": "godel",
                    "mode": "past",
                    "limits": "canonical",
                },
            )
            self.assertEqual(code, 200)
            win = json.loads(raw)
            self.assertTrue(win["ok"])
            self.assertEqual(win["codes"][0], 3)
            self.assertEqual(len(win["stats"]["past_counts"]), 5)
            self.assertEqual(sum(win["stats"]["past_counts"]), 8)

            # POST /api/past_tree on PID 19 (CALL InfiniteRay)
            code, _, raw = _http_req(
                f"{base}/api/past_tree",
                {"pid": "19", "root": ["0", "0"], "max_depth": 3, "max_nodes": 32, "limits": "canonical"},
            )
            self.assertEqual(code, 200)
            t19 = json.loads(raw)
            self.assertTrue(t19["ok"])
            self.assertEqual(t19["in_degree_kind"], "InfiniteRay")
            self.assertTrue(t19["hit_infinite_ray"])
            self.assertFalse(t19["saturated"])

            # POST /api/past_tree on depth == 2 PID 415 (exact Wave 70 InfiniteRay)
            code, _, raw = _http_req(
                f"{base}/api/past_tree",
                {"pid": str(d2_pid), "root": ["0"] * d2_width, "max_depth": 3, "max_nodes": 32},
            )
            self.assertEqual(code, 200)
            td2 = json.loads(raw)
            self.assertTrue(td2["ok"])
            self.assertEqual(td2["in_degree_kind"], "InfiniteRay")
            self.assertTrue(td2["hit_infinite_ray"])

    def test_live_mcp_34_tools_and_v220_calls(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            raise unittest.SkipTest(f"release binary missing at {exe}")
        d2_pid = _find_depth2_canonical_pid()
        with ba.Pool() as pool:
            d2_width = pool.analyze(d2_pid).width

        reqs = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "w68-test", "version": "2.2.1"},
                },
            },
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_past_ancestor_tree",
                    "arguments": {
                        "pid": "19",
                        "root": ["0", "0"],
                        "max_depth": 3,
                        "max_nodes": 32,
                        "limits": "canonical",
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_past_ancestor_tree",
                    "arguments": {
                        "pid": str(d2_pid),
                        "root": ["0"] * d2_width,
                        "max_depth": 3,
                        "max_nodes": 32,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "blind_inverse_search_batch",
                    "arguments": {
                        "p0": "1",
                        "count": 2000,
                        "limits": "l0",
                        "max_compose_depth": 2,
                        "queries": [
                            [[[5, 2], [3, None]], [[2, 5], [0, 3]], [[4, 4], [0, None]]],
                            [[[2, 5], [3, None]], [[7, 3], [0, None]], [[4, 4], [0, None]], [[0, 6], [6, None]], [[9, 0], [0, None]]],
                        ],
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 6,
                "method": "tools/call",
                "params": {
                    "name": "blind_prime_atlas_search",
                    "arguments": {
                        "p0": "1",
                        "count": 2000,
                        "limits": "l0",
                        "pairs": [[[5, 2], [3, None]], [[2, 5], [0, 3]]],
                        "max_compose_depth": 1,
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
        resps = {
            r["id"]: r for r in (json.loads(line) for line in proc.stdout.splitlines() if line.strip())
        }
        names = [t["name"] for t in resps[2]["result"]["tools"]]
        self.assertEqual(len(names), 39)
        self.assertIn("blind_past_ancestor_tree", names)
        self.assertIn("blind_inverse_search_batch", names)

        for rid in (3, 4, 5, 6):
            self.assertFalse(resps[rid]["result"]["isError"], resps[rid])

        r3 = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertEqual(r3["in_degree_kind"], "InfiniteRay")
        self.assertTrue(r3["hit_infinite_ray"])
        self.assertFalse(r3["saturated"])

        r4 = json.loads(resps[4]["result"]["content"][0]["text"])
        self.assertEqual(r4["in_degree_kind"], "InfiniteRay")
        self.assertTrue(r4["hit_infinite_ray"])
        self.assertFalse(r4["saturated"])

        r5 = json.loads(resps[5]["result"]["content"][0]["text"])
        self.assertEqual(r5["query_count"], 2)
        self.assertTrue(r5["results"][0]["found"])
        self.assertTrue(r5["results"][1]["found"])

        r6 = json.loads(resps[6]["result"]["content"][0]["text"])
        self.assertEqual(r6["mode"], "inverse_search")
        self.assertTrue(r6["found"])


if __name__ == "__main__":
    unittest.main()
