"""End-to-end tests for Blind TIPL Observatory v1 + v2 across PyO3 and ctypes."""

from __future__ import annotations

import json
import socket
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import blind_tipl as ba
from blind_tipl import observatory
from blind_tipl.chemistry import compute_behavioral_hash
from blind_tipl.observatory import create_server, load_frontier_data


class ObservatoryServerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.server, cls.state = create_server(port=0, host="127.0.0.1")
        cls.port = cls.server.server_address[1]
        cls.base = f"http://127.0.0.1:{cls.port}"
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.server.shutdown()
        cls.server.server_close()
        cls.state.close()
        cls.thread.join(timeout=3)

    def _get(self, path: str) -> tuple[int, dict[str, str], bytes]:
        try:
            with urlopen(self.base + path, timeout=15) as resp:
                return resp.status, dict(resp.headers.items()), resp.read()
        except HTTPError as err:
            return err.code, dict(err.headers.items()), err.read()

    def _raw_get_status(self, raw_path: str) -> int:
        with socket.create_connection(("127.0.0.1", self.port), timeout=5) as sock:
            sock.sendall(f"GET {raw_path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n".encode("ascii"))
            head = sock.recv(256).decode("ascii", errors="replace").splitlines()[0]
            return int(head.split()[1])

    def _post_json(self, path: str, body: dict) -> tuple[int, dict]:
        req = Request(
            self.base + path,
            data=json.dumps(body).encode("utf-8"),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urlopen(req, timeout=30) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except HTTPError as err:
            return err.code, json.loads(err.read().decode("utf-8"))

    def test_loopback_enforcement(self) -> None:
        with self.assertRaises(ValueError):
            create_server(port=0, host="0.0.0.0")
        with self.assertRaises(ValueError):
            create_server(port=0, host="192.168.1.5")

    def test_html_static_allowlist_and_traversal_defense(self) -> None:
        status, headers, raw = self._get("/")
        self.assertEqual(status, 200)
        self.assertIn("text/html", headers.get("Content-Type", ""))
        self.assertEqual(headers.get("Cache-Control"), "no-store")
        html = raw.decode("utf-8")
        self.assertIn("Blind TIPL Observatory", html)
        self.assertIn("expSmt2Btn", html)
        self.assertIn("Export SMT-LIB2 (z3)", html)
        self.assertNotIn("innerHTML", html)
        self.assertNotIn("outerHTML", html)
        self.assertNotIn("cdn.", html.lower())

        st_js, _, raw_js = self._get("/static/observatory_v2.js")
        self.assertEqual(st_js, 200)
        js_txt = raw_js.decode("utf-8")
        self.assertIn('exportArtifact("smt2")', js_txt)
        self.assertIn("9451340", js_txt)
        self.assertIn("10061672", js_txt)
        for ax_name in ("PeriodicOrbit", "PositiveRegimeLock", "PassModularInvariant"):
            self.assertIn(ax_name, js_txt)
        self.assertNotIn("innerHTML", js_txt)
        self.assertNotIn("outerHTML", js_txt)

        # Path traversal & non-allowlisted static requests MUST return 404
        for bad in (
            "/static/../observatory.py",
            "/static/..%2fobservatory.py",
            "/static/evil.js",
            "/static/sub/observatory.css",
            "/static/",
        ):
            self.assertEqual(self._raw_get_status(bad), 404, f"expected 404 for {bad}")

        # Verify allowlisted static serving with strict MIME & Cache-Control: no-store
        with tempfile.TemporaryDirectory() as tmp:
            sdir = Path(tmp)
            (sdir / "observatory.css").write_text("body{color:#fff}", encoding="utf-8")
            (sdir / "observatory_core.js").write_text("const ok = 1;", encoding="utf-8")
            (sdir / "observatory_v2.js").write_text("const v2 = 2;", encoding="utf-8")
            (sdir / "secret.txt").write_text("nope", encoding="utf-8")
            with mock.patch.object(observatory, "_STATIC_DIR", sdir):
                for fname, mime in (
                    ("observatory.css", "text/css"),
                    ("observatory_core.js", "application/javascript"),
                    ("observatory_v2.js", "application/javascript"),
                ):
                    st, hdrs, body = self._get(f"/static/{fname}")
                    self.assertEqual(st, 200)
                    self.assertIn(mime, hdrs.get("Content-Type", ""))
                    self.assertEqual(hdrs.get("Cache-Control"), "no-store")
                    self.assertTrue(body)
                self.assertEqual(self._raw_get_status("/static/secret.txt"), 404)

    def test_health_and_not_found(self) -> None:
        status, _, raw = self._get("/api/health")
        self.assertEqual(status, 200)
        data = json.loads(raw.decode("utf-8"))
        self.assertTrue(data["ok"])
        self.assertEqual(data["backend"], "pyo3" if ba.Pool.__module__ == "blind_tipl._core" else "ctypes")
        st404, _, _ = self._get("/api/does-not-exist")
        self.assertEqual(st404, 404)

    def test_health_reports_automatic_ctypes_fallback(self) -> None:
        # Importing _core can fail without an explicit request to force ctypes.
        with mock.patch.object(ba, "_USE_CTYPES", False), mock.patch.object(ba, "_core_mod", None):
            status, _, raw = self._get("/api/health")
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(raw)["backend"], "ctypes")

    def test_microscope_l0_d0_full_and_errors(self) -> None:
        st, d = self._post_json(
            "/api/microscope",
            {"pid": 8, "mode": "l0", "steps": 1000, "initial": [10, 4, 0], "stop_variable": 0},
        )
        self.assertEqual(st, 200)
        self.assertEqual(d["cone_densities"]["never_stop_density"], {"num": "1", "den": "2"})
        self.assertEqual(d["evaluation"]["first_zero"]["kind"], "never")
        self.assertGreaterEqual(len(d["graph"]["nodes"]), 3)

        st2, d2 = self._post_json(
            "/api/microscope",
            {"pid": 299189, "mode": "d0", "steps": 10, "initial": [1, 1, 0], "stop_variable": 1},
        )
        self.assertEqual(st2, 200)
        self.assertEqual(d2["evaluation"]["values"][1]["text"], "89")

        st3, d3 = self._post_json("/api/microscope", {"pid": 4293983619, "mode": "full", "steps": 10})
        self.assertEqual(st3, 200)
        self.assertGreaterEqual(d3["depth"], 1)
        st4, d4 = self._post_json("/api/microscope", {"pid": 4293983619, "mode": "full", "steps": 10**9})
        self.assertEqual(st4, 200)
        self.assertTrue(d4["evaluation"]["budget_exceeded"])

        st_p, d_p = self._post_json("/api/microscope", {"pid": 18969, "mode": "l0", "steps": 5})
        self.assertEqual(st_p, 200)
        self.assertEqual(d_p["dominant_growth"], "Polynomial(2)")
        self.assertEqual(d_p["graph"]["sccs"][0]["growth_law"], "Polynomial(2)")

        st_bad, d_bad = self._post_json("/api/microscope", {"pid": 0, "mode": "l0"})
        self.assertEqual(st_bad, 400)
        self.assertFalse(d_bad["ok"])

    def test_prove_never_lean4_and_negative_control(self) -> None:
        st, d = self._post_json(
            "/api/prove",
            {"pid": 8, "mode": "l0", "initial": [10, 4, 0], "stop_variable": 0, "lean4": True},
        )
        self.assertEqual(st, 200)
        self.assertTrue(d["proven"])
        self.assertIn("namespace BlindCert", d["lean4"])
        self.assertIn("FarkasDual", d["certificate"]["axiom"])

        st_neg, d_neg = self._post_json(
            "/api/prove",
            {"pid": 8, "mode": "l0", "initial": [2, 10, 0], "stop_variable": 0, "lean4": True},
        )
        self.assertEqual(st_neg, 200)
        self.assertFalse(d_neg["proven"])

        st_h, d_h = self._post_json(
            "/api/prove",
            {"pid": 4293983619, "mode": "full", "initial": [1] * 11, "stop_variable": 0, "lean4": True},
        )
        self.assertEqual(st_h, 200)
        self.assertFalse(d_h["proven"])

    def test_lab_synthesize_aliases_and_active_probe(self) -> None:
        for route in ("/api/lab/synthesize", "/api/active/synth"):
            st, d = self._post_json(route, {"sequence": [1, 1, 2, 3, 5, 8, 13], "predict_count": 4})
            self.assertEqual(st, 200)
            self.assertTrue(d["synthesized"])
            self.assertEqual(d["predicted_next"], ["21", "34", "55", "89"])
            self.assertEqual(d["program"]["pid"], "299189")
            self.assertEqual(d["mode"], "d0")

        st3, d3 = self._post_json(
            "/api/lab/probe",
            {"observations": [{"input": [2, 1], "output": [0, 3]}], "steps": 1, "atlas_count": 200},
        )
        self.assertEqual(st3, 200)
        self.assertIn(d3["engine"], ("ActiveScientist", "SequenceAtlas"))
        self.assertGreaterEqual(len(d3["hypotheses"]), 1)

    def test_synthesis_microscope_round_trip(self) -> None:
        large = 2**53 + 1
        for seq, expected, mode in (
            ([1, 1, 2, 5, 14, 42, 132, 429], [1430, 4862, 16796], "full"),
            ([1, 1, 2, 1, 3, 2, 3, 1, 4, 3], [5, 2, 5], "full"),
            ([large + k for k in range(8)], [large + 8, large + 9, large + 10], "d0"),
        ):
            with self.subTest(prefix=seq):
                st, d = self._post_json("/api/active/synth", {"sequence": list(map(str, seq)), "predict_count": 3})
                self.assertEqual(st, 200, d)
                self.assertEqual(d["mode"], mode)
                self.assertEqual(d["observed"], list(map(str, seq)))
                self.assertEqual(d["predicted_next"], list(map(str, expected)))
                p = d["program"]
                st, view = self._post_json("/api/microscope", {
                    "pid": p["pid"], "mode": d["mode"], "initial": p["initial_state"],
                    "stop_variable": p["output_var"], "steps": 0,
                })
                self.assertEqual(st, 200, view)
                self.assertEqual(view["width"], p["width"])
                self.assertEqual(view["initial"], p["initial_state"])

    def test_simd_sweep_aliases_and_frontier_v1_v2(self) -> None:
        for route in ("/api/simd-sweep", "/api/sweep"):
            st, d = self._post_json(route, {"start": 1, "count": 5000, "collect_frontier": True})
            self.assertEqual(st, 200)
            self.assertEqual(d["summary"]["count"], 5000)
            self.assertIn("4693", d["summary"]["frontier_pids"])

        st_f, _, raw_f = self._get("/api/frontier")
        self.assertEqual(st_f, 200)
        fdata = json.loads(raw_f.decode("utf-8"))
        self.assertTrue(fdata["ok"])
        self.assertIn("v2", fdata)
        self.assertTrue(fdata["v2_available"])
        self.assertIsInstance(fdata["v2"], dict)

        with tempfile.TemporaryDirectory() as tmp:
            fp = Path(tmp) / "frontier.json"
            fp.write_text(json.dumps({"atoms": [{"pid": 7, "width": 2}]}), encoding="utf-8")
            loaded = load_frontier_data(fp)
            self.assertTrue(loaded["available"])
            self.assertEqual(loaded["data"]["atoms"][0]["pid"], 7)

    def test_v2_phase_portrait_divisibility_and_full_mode(self) -> None:
        # PID 1223239: exact divisibility comb (a+c)|(b-c) for a=1, b=x, c=y, stop_var=2
        st, d = self._post_json(
            "/api/phase_portrait",
            {
                "pid": 1223239, "mode": "l0", "x_var": 1, "y_var": 2, "stop_var": 2,
                "base_state": [1, 0, 0], "grid_size": 12, "max_steps": 200, "prove_never": True,
            },
        )
        self.assertEqual(st, 200)
        self.assertTrue(d["ok"])
        self.assertEqual(len(d["cells"]), 144)
        self.assertEqual(d["summary"]["halts"] + d["summary"]["never"] + d["summary"]["undecided"], 144)
        by_xy = {(c["x"], c["y"]): c for c in d["cells"]}
        for b in range(1, 12):
            for c_val in range(1, b + 1):
                cell = by_xy[(b, c_val)]
                if (b - c_val) % (1 + c_val) == 0:
                    self.assertEqual(cell["status"], "halts")
                    self.assertIsInstance(cell["step"], int)
                else:
                    self.assertEqual(cell["status"], "never")
        self.assertEqual(by_xy[(10, 3)]["axiom"], "EuclideanDivisibility")

        # Full hierarchical PID 7900273
        st_f, d_f = self._post_json(
            "/api/phase_portrait",
            {
                "pid": 7900273, "mode": "full", "x_var": 2, "y_var": 3, "stop_var": 0,
                "base_state": [5, 5, 0, 0], "grid_size": 5, "max_steps": 50,
            },
        )
        self.assertEqual(st_f, 200)
        self.assertEqual(len(d_f["cells"]), 25)

        # x_var == y_var MUST return 400
        st_bad, d_bad = self._post_json(
            "/api/phase_portrait", {"pid": 1223239, "mode": "l0", "x_var": 1, "y_var": 1, "stop_var": 0}
        )
        self.assertEqual(st_bad, 400)
        self.assertFalse(d_bad["ok"])

    def test_v2_molecule_compose_combinators_and_presets(self) -> None:
        # All 5 structural combinators
        cases = [
            {"combinator": "sequential", "pid_a": 2, "pid_b": 3, "mode_a": "l0", "mode_b": "l0", "steps": 2},
            {"combinator": "parallel", "pid_a": 2, "pid_b": 3, "mode_a": "l0", "mode_b": "l0", "steps": 1},
            {"combinator": "guarded", "pid_a": 2, "mode_a": "l0", "guard_vars": [2], "steps": 1},
            {"combinator": "feedback", "pid_a": 4, "mode_a": "l0", "loopback_map": {"1": 0}, "steps": 1},
            {"combinator": "call_loop", "pid_a": 2, "mode_a": "l0", "timer_var": 0, "steps": 1},
        ]
        for body in cases:
            st, d = self._post_json("/api/molecule/compose", body)
            self.assertEqual(st, 200, f"failed for {body}: {d}")
            self.assertTrue(d["ok"])
            self.assertEqual(d["mode"], "full")
            self.assertEqual(len(d["behavioral_hash"]), 32)
            self.assertEqual(d["behavioral_hash"], compute_behavioral_hash(int(d["pid"]), ba.Limits()))
            self.assertGreaterEqual(len(d["trajectory"]), 2)
            self.assertTrue(d["tree_text"])

        # Nonlinear presets: divmod, gcd, max
        st_dm, dm = self._post_json(
            "/api/molecule/compose", {"combinator": "preset", "preset_name": "divmod", "probe_input": [17, 5], "steps": 1}
        )
        self.assertEqual(st_dm, 200)
        self.assertEqual(dm["behavioral_hash"], compute_behavioral_hash(int(dm["pid"]), ba.Limits()))
        final_dm = dm["trajectory"][-1]["state"]
        self.assertEqual((final_dm[dm["output_vars"][0]], final_dm[dm["output_vars"][1]]), (3, 2))

        st_g, gd = self._post_json(
            "/api/molecule/compose", {"combinator": "preset", "preset_name": "gcd", "probe_input": [18, 12], "steps": 1}
        )
        self.assertEqual(st_g, 200)
        self.assertEqual(gd["trajectory"][-1]["state"][gd["output_vars"][0]], 6)

        st_m, mx = self._post_json(
            "/api/molecule/compose", {"combinator": "preset", "preset_name": "max", "probe_input": [4, 9], "steps": 1}
        )
        self.assertEqual(st_m, 200)
        self.assertEqual(mx["trajectory"][-1]["state"][mx["output_vars"][0]], 9)

        st_bad, _ = self._post_json("/api/molecule/compose", {"combinator": "bogus"})
        self.assertEqual(st_bad, 400)

    def test_v2_challenge_step_and_session_cap(self) -> None:
        st0, s0 = self._post_json("/api/challenge/step", {"action": "start", "difficulty": "easy"})
        self.assertEqual(st0, 200)
        self.assertTrue(s0["ok"])
        sid = s0["session_id"]
        c0 = s0["candidates_remaining"]
        self.assertGreater(c0, 1)
        probe_vec = s0["suggested_probe"] or [1] * s0["width"]

        st1, s1 = self._post_json("/api/challenge/step", {"action": "probe", "session_id": sid, "probe_input": probe_vec})
        self.assertEqual(st1, 200)
        self.assertLessEqual(s1["candidates_remaining"], c0)
        self.assertEqual(len(s1["history"]), 1)
        self.assertIn("posterior", s1["top_candidates"][0])
        self.assertIn("num", s1["top_candidates"][0]["posterior"])

        st_r, sr = self._post_json("/api/challenge/step", {"action": "reveal", "session_id": sid})
        self.assertEqual(st_r, 200)
        mpid = int(sr["mystery_pid"])
        with ba.Pool() as pool:
            ap = pool.analyze(mpid, limits=ba.Limits(max_depth=0))
            expected_out = [int(v) for v in ap.apply(probe_vec, steps=1)]
        self.assertEqual(s1["output"], expected_out)

        st_g, sg = self._post_json("/api/challenge/step", {"action": "probe", "session_id": sid, "guess_pid": mpid})
        self.assertEqual(st_g, 200)
        self.assertTrue(sg["guess_correct"])
        self.assertTrue(sg["solved"])

        # Unknown session returns 400 and bounded 64-session LRU cap holds
        st_unk, _ = self._post_json("/api/challenge/step", {"action": "reveal", "session_id": "nonexistent"})
        self.assertEqual(st_unk, 400)
        for _ in range(66):
            self.state.v2.challenge_step({"action": "start", "difficulty": "easy"})
        self.assertLessEqual(len(self.state.v2._sessions), 64)

    def test_v2_export_xd_lean4_and_json(self) -> None:
        # .xd export
        st_x, dx = self._post_json("/api/export", {"pid": 1223239, "mode": "l0", "format": "xd"})
        self.assertEqual(st_x, 200)
        self.assertTrue(dx["verified"])
        self.assertTrue(dx["filename"].endswith(".xd"))
        self.assertIn("PID: 1223239", dx["content"])

        # Zero-axiom, zero-sorry Lean 4 export on PID 1223239 [1,10,3] sv=2
        st_l, dl = self._post_json(
            "/api/export", {"pid": 1223239, "mode": "l0", "format": "lean4", "initial": [1, 10, 3], "stop_variable": 2}
        )
        self.assertEqual(st_l, 200)
        self.assertTrue(dl["verified"])
        self.assertEqual(dl["axiom"], "EuclideanDivisibility")
        self.assertTrue(dl["filename"].endswith(".lean"))
        self.assertNotIn("axiom ", dl["content"])
        self.assertNotIn("sorry", dl["content"])
        self.assertNotIn("import Mathlib", dl["content"])

        # Negative control: halting state never fakes a Lean 4 proof
        st_n, dn = self._post_json(
            "/api/export", {"pid": 1223239, "mode": "l0", "format": "lean4", "initial": [1, 11, 3], "stop_variable": 2}
        )
        self.assertEqual(st_n, 200)
        self.assertFalse(dn["verified"])
        self.assertIsNone(dn["axiom"])

        # SMT-LIB2 (LIA) export on PID 1223239 [1,10,3] sv=2 + halting negative control
        st_s, ds = self._post_json(
            "/api/export", {"pid": 1223239, "mode": "l0", "format": "smt2", "initial": [1, 10, 3], "stop_variable": 2}
        )
        self.assertEqual(st_s, 200)
        self.assertTrue(ds["verified"])
        self.assertEqual(ds["axiom"], "EuclideanDivisibility")
        self.assertEqual(ds["filename"], "blind_pid_1223239.smt2")
        self.assertIn("(set-logic LIA)", ds["content"])
        self.assertIn("(check-sat)", ds["content"])

        st_sn, dsn = self._post_json(
            "/api/export", {"pid": 1223239, "mode": "l0", "format": "smt2", "initial": [1, 11, 3], "stop_variable": 2}
        )
        self.assertEqual(st_sn, 200)
        self.assertFalse(dsn["verified"])
        self.assertIsNone(dsn["axiom"])
        self.assertEqual(dsn["filename"], "blind_pid_1223239.smt2")

        # JSON certificate export
        st_j, dj = self._post_json(
            "/api/export", {"pid": 1223239, "mode": "l0", "format": "json", "initial": [1, 10, 3], "stop_variable": 2}
        )
        self.assertEqual(st_j, 200)
        self.assertTrue(dj["verified"])
        parsed = json.loads(dj["content"])
        self.assertEqual(parsed["pid"], "1223239")
        self.assertIsNotNone(parsed["prove_never"])


if __name__ == "__main__":
    unittest.main()
