"""Wave 60B (Blind v2.0.0) End-to-End Integration, Parity, Studio v4, MCP (30 tools), and Corpus Tests."""

from __future__ import annotations

import contextlib
import json
import os
import re
import subprocess
import sys
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as ba  # noqa: E402
from blind_tipl import bb_decider  # noqa: E402

_SKINNY_4X4 = [
    [1, 0, 1, 1],
    [1, 0, 0, 0],
    [0, 1, 1, 0],
    [1, 0, 1, 0],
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


def _aes_mixcolumns_row_masks() -> list[int]:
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
    rows: list[int] = [0] * 32
    for br in range(4):
        for bc in range(4):
            blk = blocks[br][bc]
            for r in range(8):
                for c in range(8):
                    if blk[r][c]:
                        rows[br * 8 + r] |= 1 << (bc * 8 + c)
    return rows


def _blind_exe() -> Path:
    name = "blind.exe" if os.name == "nt" else "blind"
    return REPO_ROOT / "target" / "release" / name


def _http_req(url: str, payload: dict[str, Any] | None = None) -> tuple[int, str, str]:
    data = None if payload is None else json.dumps(payload).encode("utf-8")
    headers = {"Content-Type": "application/json"} if data is not None else {}
    req = urllib.request.Request(url, data=data, headers=headers, method="POST" if data is not None else "GET")
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.status, resp.headers.get("Content-Type", ""), resp.read().decode("utf-8")
    except urllib.error.HTTPError as err:
        return err.code, err.headers.get("Content-Type", ""), err.read().decode("utf-8")


@contextlib.contextmanager
def _run_ui_server():
    exe = _blind_exe()
    if not exe.exists():
        raise unittest.SkipTest(f"release binary missing at {exe}")
    proc = subprocess.Popen(
        [str(exe), "ui", "--port", "0"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    try:
        assert proc.stdout is not None
        line = proc.stdout.readline().strip()
        m = re.search(r"http://(127\.0\.0\.1:\d+)", line)
        if not m:
            err = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"blind ui did not print LISTENING address: {line!r} | stderr={err!r}")
        yield f"http://{m.group(1)}"
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
        if proc.stdout is not None:
            proc.stdout.close()
        if proc.stderr is not None:
            proc.stderr.close()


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
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+", ba.__version__), ba.__version__)
        for sym in (
            "render_table_window",
            "inspect_table_cell",
            "build_prime_atlas",
            "inverse_search_primes",
            "inverse_search_primes_batch",
            "certify_gf2_circuit",
            "synthesize_gf2_v3",
            "decide_bb_tm",
            "bb_decider",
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

        # 5. certify_gf2_circuit (92-XOR FIPS-197 AES MixColumns + corruption rejection)
        aes_rows = _aes_mixcolumns_row_masks()
        cert_ok = ba.certify_gf2_circuit(aes_rows, 32, _AES_92_OPS, _AES_92_OUTPUTS, emit_lean4=True)
        self.assertTrue(cert_ok["verified"])
        self.assertEqual((cert_ok["rows"], cert_ok["cols"], cert_ok["xor_count"], cert_ok["depth"]), (32, 32, 92, 5))
        self.assertIn("namespace BlindCircuit", cert_ok["lean4_source"])
        self.assertNotIn("sorry", cert_ok["lean4_source"])

        bad_rows = list(aes_rows)
        bad_rows[0] ^= 1
        cert_bad = ba.certify_gf2_circuit(bad_rows, 32, _AES_92_OPS, _AES_92_OUTPUTS, emit_lean4=False)
        self.assertFalse(cert_bad["verified"])
        self.assertIsNotNone(cert_bad["error"])

        # 5b. synthesize_gf2_v3
        syn = ba.synthesize_gf2_v3(_SKINNY_4X4, emit_lean4=True)
        self.assertTrue(syn["verified"])
        self.assertEqual(syn["xor_count"], 3)
        self.assertIn("namespace BlindCircuit", syn["lean4"])

        # 6. decide_bb_tm (Halter + Periodic + Translated + CTL)
        bb_halt = ba.decide_bb_tm("1RB1LB_1LA1RH", max_steps=100, emit_lean4=True)
        self.assertEqual((bb_halt["status"], bb_halt["category"]), ("halted", "halted"))
        self.assertEqual(bb_halt["verdict"]["steps"], 6)
        self.assertEqual(bb_halt["verdict"]["ones"], 4)

        bb_ctl = ba.decide_bb_tm("1RB1RD_1LC1RZ_1RD1LB_0LB0RA", max_steps=10_000, emit_lean4=True)
        self.assertEqual((bb_ctl["status"], bb_ctl["category"]), ("non_halting", "ctl"))
        self.assertIn("namespace BlindBB", bb_ctl["lean4"])
        self.assertNotIn("sorry", bb_ctl["lean4"])

        # 100% PyO3 == BLIND_FORCE_CTYPES=1 parity check
        if os.environ.get("BLIND_FORCE_CTYPES") != "1":
            ct = _eval_under_ctypes(
                "import json, blind_tipl as ba; "
                f"aes_rows = {aes_rows!r}; ops = {_AES_92_OPS!r}; outs = {_AES_92_OUTPUTS!r}; "
                "out = {"
                "'w': ba.render_table_window(p0='1', s0='1', rows=8, cols=8, coord='godel', mode='one_step'),"
                "'c': ba.inspect_table_cell(pid='8', s='12', coord='godel', horizon=1, limits='l0'),"
                "'a': ba.build_prime_atlas(p0=1, count=1000, limits='l0'),"
                "'i': ba.inverse_search_primes([([5,2],[3,0]),([2,5],[0,3]),([4,4],[0,0])], p0=1, count=2000),"
                "'g': ba.certify_gf2_circuit(aes_rows, 32, ops, outs, emit_lean4=True),"
                "'s': ba.synthesize_gf2_v3([[1,0,1,1],[1,0,0,0],[0,1,1,0],[1,0,1,0]], emit_lean4=True),"
                "'b': ba.decide_bb_tm('1RB1RD_1LC1RZ_1RD1LB_0LB0RA', max_steps=10000, emit_lean4=True),"
                "}; print(json.dumps(out))"
            )
            self.assertEqual(_strip_timing(w_godel), _strip_timing(ct["w"]))
            self.assertEqual(cell, ct["c"])
            self.assertEqual(atlas, ct["a"])
            self.assertEqual(inv, ct["i"])
            self.assertEqual(cert_ok, ct["g"])
            self.assertEqual(syn, ct["s"])
            self.assertEqual(bb_ctl, ct["b"])

    def test_live_studio_v4_http_endpoints(self) -> None:
        with _run_ui_server() as base:
            for path, ct_sub in (
                ("/", "text/html"),
                ("/ui_table.js", "text/javascript"),
                ("/ui_table.css", "text/css"),
            ):
                code, ct, body = _http_req(f"{base}{path}")
                self.assertEqual(code, 200, path)
                self.assertIn(ct_sub, ct.lower())
                self.assertGreater(len(body), 100)

            code, _, raw = _http_req(f"{base}/api/health")
            self.assertEqual(code, 200)
            self.assertEqual(json.loads(raw)["version"], ba.__version__)

            # POST /api/table-window
            code, _, raw = _http_req(
                f"{base}/api/table-window",
                {
                    "p0": "1",
                    "s0": "1",
                    "rows": 8,
                    "cols": 8,
                    "coord": "godel",
                    "mode": "fate",
                    "horizon": 4,
                    "limits": "l0",
                    "prime_only": False,
                    "morton_width": 4,
                },
            )
            self.assertEqual(code, 200)
            tw = json.loads(raw)
            self.assertTrue(tw["ok"])
            self.assertEqual((tw["p0"], tw["s0"], tw["rows"], tw["cols"], tw["mode"]), ("1", "1", 8, 8, "fate"))
            self.assertEqual(len(tw["codes"]), 64)
            self.assertEqual(len(tw["stats"]["fate_counts"]), 6)

            # POST /api/table-cell
            code, _, raw = _http_req(
                f"{base}/api/table-cell",
                {"pid": "8", "s": "12", "coord": "godel", "horizon": 1, "limits": "l0", "morton_width": 4},
            )
            self.assertEqual(code, 200)
            tc = json.loads(raw)
            self.assertTrue(tc["ok"])
            self.assertEqual((tc["pid"], tc["s"], tc["coord"]), ("8", "12", "godel"))
            self.assertIsInstance(tc["prime_factors"], list)

            for params, expected in (
                ({"horizon": 0}, ["1", "1"]),
                ({"mode": "one_step", "horizon": 4}, ["1", "0"]),
                ({"mode": "fate", "horizon": 4}, ["1", "0"]),
                ({"mode": "horizon", "horizon": 4}, ["0", "0"]),
            ):
                with self.subTest(params=params):
                    code, _, raw = _http_req(f"{base}/api/table-cell", {"pid": "775", "s": "6", **params})
                    self.assertEqual(code, 200)
                    self.assertEqual(json.loads(raw)["state_out"], expected)

            for path in ("table-window", "table-cell"):
                for invalid in (-1, 1.5, 1 << 64):
                    with self.subTest(path=path, invalid=invalid):
                        code, _, raw = _http_req(f"{base}/api/{path}", {"mode": "horizon", "horizon": invalid})
                        self.assertEqual(code, 400)
                        self.assertIn("horizon", json.loads(raw)["error"])

            # POST /api/bb-decide
            code, _, raw = _http_req(
                f"{base}/api/bb-decide",
                {"tm_str": "1RB1LD_1RC1LB_1LC1LA_0RA1RZ", "max_steps": 5000, "emit_lean4": True},
            )
            self.assertEqual(code, 200)
            bb = json.loads(raw)
            self.assertTrue(bb["ok"])
            self.assertEqual((bb["status"], bb["category"]), ("non_halting", "periodic_cycler"))
            self.assertIn("namespace BlindBB", bb["lean4"])

            # POST /api/circuit-certify (preset + explicit)
            code, _, raw = _http_req(
                f"{base}/api/circuit-certify",
                {"preset": "aes_mixcolumns_92", "emit_lean4": True},
            )
            self.assertEqual(code, 200)
            cc = json.loads(raw)
            self.assertTrue(cc["ok"] and cc["verified"])
            self.assertEqual((cc["xor_count"], cc["depth"]), (92, 5))
            self.assertIn("namespace BlindCircuit", cc["lean4_source"])

    def test_live_mcp_30_tools_and_v200_calls(self) -> None:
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
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "blind_certify_gf2_circuit",
                    "arguments": {"preset": "aes_mixcolumns_92", "emit_lean4": True},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 6,
                "method": "tools/call",
                "params": {
                    "name": "blind_decide_bb_tm",
                    "arguments": {"tm_str": "1RB1LA_0RC0LB_1LA1RZ", "max_steps": 5000, "emit_lean4": True},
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
        self.assertEqual(resps[1]["result"]["serverInfo"]["version"], ba.__version__)
        names = [t["name"] for t in resps[2]["result"]["tools"]]
        self.assertEqual(len(names), 44)
        for tool in (
            "blind_render_table_window",
            "blind_prime_atlas_search",
            "blind_certify_gf2_circuit",
            "blind_decide_bb_tm",
        ):
            self.assertIn(tool, names)

        for rid in (3, 4, 5, 6):
            self.assertFalse(resps[rid]["result"]["isError"], resps[rid])

        r3 = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertEqual((r3["rows"], r3["cols"], len(r3["codes"])), (8, 8, 64))
        r4 = json.loads(resps[4]["result"]["content"][0]["text"])
        self.assertTrue(r4["found"])
        r5 = json.loads(resps[5]["result"]["content"][0]["text"])
        self.assertTrue(r5["verified"] and r5["xor_count"] == 92)
        self.assertIn("namespace BlindCircuit", r5["lean4_source"])
        r6 = json.loads(resps[6]["result"]["content"][0]["text"])
        self.assertEqual((r6["status"], r6["category"]), ("non_halting", "translated_cycler"))
        self.assertIn("namespace BlindBB", r6["lean4"])

    def test_bb_decider_corpus_and_zero_false_positives_on_real_halters(self) -> None:
        self.assertEqual(len(bb_decider.BBCHALLENGE_REAL_CORPUS), 30)
        for entry in bb_decider.BBCHALLENGE_REAL_CORPUS:
            if entry.expected_category == "halted":
                # Bound step budget so 47M-step BB5 champ finishes fast; MUST NEVER claim non_halting!
                budget = 2000 if (entry.known_steps or 0) > 2000 else 5000
                dec = bb_decider.decide_bb_tm(entry.spec, max_steps=budget, emit_lean4=False)
                self.assertNotEqual(
                    dec["status"],
                    "non_halting",
                    f"FALSE POSITIVE non_halting on real halter {entry.name}!",
                )
                if entry.known_steps is not None and entry.known_steps <= budget:
                    self.assertEqual(dec["status"], "halted", entry.name)
                    self.assertEqual(dec["verdict"]["steps"], entry.known_steps, entry.name)
                    self.assertEqual(dec["verdict"]["ones"], entry.known_ones, entry.name)
            elif entry.expected_category in ("periodic_cycler", "translated_cycler", "ctl"):
                dec = bb_decider.decide_bb_tm(entry.spec, max_steps=10_000, emit_lean4=False)
                self.assertEqual(dec["status"], "non_halting", entry.name)
                self.assertEqual(dec["category"], entry.expected_category, entry.name)
            else:
                dec = bb_decider.decide_bb_tm(entry.spec, max_steps=2_000, emit_lean4=False)
                self.assertEqual(dec["status"], "unknown", entry.name)

    def test_expedition_28b_30b_quick_smoke(self) -> None:
        script = REPO_ROOT / "scripts" / "expedition_28b_30b.py"
        self.assertTrue(script.is_file())
        env = dict(os.environ)
        env["PYTHONPATH"] = str(PYTHON_DIR)
        proc = subprocess.run(
            [sys.executable, "-B", str(script), "--quick"],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )
        self.assertIn("28", proc.stdout)


if __name__ == "__main__":
    unittest.main()
