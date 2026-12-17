"""Pure API & dispatch tests migrated from former UI/Observatory/Studio test suites,
plus offline security hygiene checks on `web/blind-wasm-demo/`."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl.active_lab import ActiveScientist
from blind_tipl.discover import blind_discover

REPO_ROOT = Path(__file__).resolve().parents[1]
WASM_DEMO_DIR = REPO_ROOT / "web" / "blind-wasm-demo"
NORM_3D = (
    "amb_space 4\n"
    "inequalities 4\n"
    " 1 0 0 0\n"
    " 0 1 0 0\n"
    " 0 0 1 0\n"
    "-1 -1 -1 1\n"
    "grading\n"
    " 0 0 0 1\n"
)


class ApiDispatchAndHygieneTests(unittest.TestCase):
    def _eval_pid(
        self, pid_dec: str, indexmap: list[int], vec: list[int], l0: bool = False
    ) -> list[int]:
        lim = ba.Limits(max_depth=0) if l0 else ba.Limits(max_deltas=0)
        pid = int(pid_dec)
        nodes = ba.decode(pid, limits=lim)
        self.assertGreater(len(nodes), 0)
        with ba.Pool() as pool:
            prog = pool.analyze(pid, limits=lim)
            state = [0] * prog.width
            for k, val in enumerate(vec):
                state[indexmap[k]] = val
            out = prog.evaluate(state, steps=1)
            return [out.values[indexmap[k]] for k in range(len(vec))]

    def test_matrix_signed_leaf_synthesis_and_db_reverse_lookup(self) -> None:
        # Natural matrix synthesis (standard, canonical, shortest)
        for canonical in (False, True):
            d = ba.synthesize_matrix([[0, 1], [1, 1]], canonical=canonical)
            self.assertEqual(len(d["matrix_hash"]), 32)
            self.assertEqual(self._eval_pid(str(d["pid"]), d["indexmap"], [2, 3]), [3, 5])

        ds = ba.synthesize_matrix([[0, 1, 0], [1, 1, 1], [0, 0, 0]], shortest=True)
        self.assertEqual(ds["auxiliaries"], 0)
        self.assertEqual(len(ds["ops"]), 3)
        self.assertEqual(self._eval_pid(str(ds["pid"]), ds["indexmap"], [4, 7, 9]), [7, 20, 0])

        # Signed matrix synthesis (max(0, A*x))
        for canonical in (False, True):
            sd = ba.synthesize_signed_matrix([[1, -1], [-1, 1]], canonical=canonical)
            self.assertEqual(self._eval_pid(str(sd["pid"]), sd["indexmap"], [5, 2], l0=True), [3, 0])
            self.assertEqual(self._eval_pid(str(sd["pid"]), sd["indexmap"], [1, 4], l0=True), [0, 3])

        # LeafMatrix + DB save/load roundtrip
        mat_pid, _ = ba.encode((((0,), (), (1,)), ((0,), (), (1,)), ((1,), (), (0,))))
        leaf_pid, _ = ba.encode((((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ())))
        lhash = ba.leaf_matrix(leaf_pid)["hash_hex"]
        self.assertEqual(len(lhash), 32)
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "lookup_roundtrip.sqlite"
            with ba.Pool() as pool:
                pool.analyze(mat_pid)
                pool.analyze(leaf_pid)
                saved = pool.save(db_path)
                self.assertGreater(saved["disk_payload_bytes"], 0)
            with ba.Pool() as pool2:
                loaded = pool2.load(db_path)
                self.assertGreaterEqual(loaded["loaded"], 2)

    def test_inspect_cone_densities_prove_never_and_controls(self) -> None:
        l0 = ba.Limits(max_depth=0)
        d0 = ba.Limits(max_deltas=0)
        dens = ba.cone_densities(8, limits=l0, stop_variable=0)
        self.assertEqual(dens["never_stop_density"], {"num": "1", "den": "2"})
        with ba.Pool() as pool:
            p8 = pool.analyze(8, limits=l0)
            ev8 = p8.evaluate((10, 4, 0), steps=1000, stop_variable=0)
            self.assertEqual(ev8.first_zero.kind, "never")

            p_fib = pool.analyze(299189, limits=d0)
            ev_fib = p_fib.evaluate((1, 1, 0), steps=10, stop_variable=1)
            self.assertEqual(ev_fib.values[1], 89)

            insp = pool.inspect(18969, limits=l0)
            self.assertEqual(insp["components"][0]["growth_law"], {"Polynomial": 2})

        pv = ba.prove_never(8, (10, 4, 0), stop_variable=0, limits=l0, lean4=True)
        self.assertIsNotNone(pv)
        assert pv is not None
        self.assertIn("namespace BlindCert", pv["lean4"])
        self.assertIn("FarkasDual", str(pv["certificate"]["axiom"]))

        pv_neg = ba.prove_never(8, (2, 10, 0), stop_variable=0, limits=l0, lean4=True)
        self.assertIsNone(pv_neg)

    def test_discover_sequence_normaliz_pid_and_its(self) -> None:
        d = blind_discover([1, 1, 2, 3, 5, 8, 13, 21, 34, 55])
        self.assertEqual((d["format"], d["verdict"]), ("sequence", "NeverZero"))

        dn = blind_discover(NORM_3D)
        self.assertEqual(
            (dn["format"], dn["verdict"], dn["details"]["volume"]),
            ("normaliz", "computed", "1/6"),
        )

        dp = blind_discover({"pid": 8, "initial": [10, 4, 0], "stop_var": 0})
        self.assertEqual((dp["format"], dp["verdict"]), ("pid", "never_zero"))
        self.assertIn("namespace BlindCert", dp["lean4"])
        self.assertIn("(check-sat)", dp["smt2"])

        ds = blind_discover("8", smt2=False, lean4=False)
        self.assertEqual((ds["format"], ds["smt2"], ds["lean4"]), ("pid", None, None))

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
            "query": {
                "kind": "safety",
                "unsafe_disjuncts": [{"ineqs": [{"coeffs": [1], "rhs": 0}], "mods": []}],
            },
        }
        di = blind_discover(its_spec)
        self.assertEqual((di["format"], di["verdict"]), ("its", "safe"))

    def test_sequence_synthesis_active_scientist_and_simd_sweep(self) -> None:
        fib = ba.synthesize_sequence([1, 1, 2, 3, 5, 8, 13])
        self.assertIsNotNone(fib)
        assert fib is not None
        self.assertEqual(fib["pid"], "299189")
        self.assertEqual(fib["limits_mode"], "d0")

        with ba.Pool() as pool:
            sci = ActiveScientist(pool=pool, limits=ba.Limits(max_depth=0), atlas_count=200)
            sci.observe_io((2, 1), (0, 3), steps=1)
            hyps = sci.top_hypotheses()
            self.assertGreaterEqual(len(hyps), 1)

        large = 2**53 + 1
        lin = ba.synthesize_sequence([large + k for k in range(8)])
        self.assertIsNotNone(lin)
        assert lin is not None
        self.assertEqual(lin["limits_mode"], "d0")

        sw = ba.simd_census_l0(1, 5000, collect_frontier=True)
        self.assertEqual(sw["count"], 5000)
        self.assertIn(4693, [int(p) for p in sw["frontier_pids"]])

    def test_wasm_demo_offline_security_hygiene(self) -> None:
        wasm_bin = WASM_DEMO_DIR / "blind_wasm.wasm"
        if wasm_bin.is_file():
            head = wasm_bin.read_bytes()[:8]
            self.assertEqual(head, b"\x00asm\x01\x00\x00\x00")
            self.assertGreater(wasm_bin.stat().st_size, 1024)
        for name in ("index.html", "blind_wasm.js", "style.css"):
            path = WASM_DEMO_DIR / name
            self.assertTrue(path.is_file(), f"Missing tracked WASM demo asset: {name}")
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn("http://", txt.lower(), name)
            self.assertNotIn("https://", txt.lower(), name)
            if name == "blind_wasm.js":
                self.assertIn("./blind_wasm.wasm", txt)
            if name != "style.css":
                for bad in ("innerHTML", "outerHTML", "document.write"):
                    self.assertNotIn(bad, txt, f"{name} must not contain {bad}")


if __name__ == "__main__":
    unittest.main()
