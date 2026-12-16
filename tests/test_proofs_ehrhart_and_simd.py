"""End-to-end tests for Blind v1.3.0 (Waves 28-31) across PyO3, ctypes, CLI, and MCP."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Limits, Pool, cone_densities, prove_never, simd_census_l0, synthesize_sequence

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


class Wave28To31Tests(unittest.TestCase):
    def test_prove_never_and_lean4_export(self) -> None:
        # Coupled delta program `((0, 1) || 2)` encoded in L0: x0=10 > x1=4 => FarkasDual Never!
        pid, order = ba.encode((((0, 1), (), (2,)),), limits=Limits(max_depth=0))
        inv = {orig: idx for idx, orig in enumerate(order)}
        init = [0, 0, 0]
        init[inv[0]] = 10
        init[inv[1]] = 4
        res = prove_never(pid, init, inv[0], limits=Limits(max_depth=0), lean4=True)
        self.assertIsNotNone(res)
        assert res is not None
        self.assertEqual(res["certificate"]["stop_var"], inv[0])
        self.assertIn("namespace BlindCert", res["lean4"])
        self.assertIn("theorem dot_pos_all", res["lean4"])

        # Negative control: x0=2 < x1=10 hits zero at step 1 -> must NOT return a Never proof!
        init_hit = [0, 0, 0]
        init_hit[inv[0]] = 2
        init_hit[inv[1]] = 10
        self.assertIsNone(prove_never(pid, init_hit, inv[0], limits=Limits(max_depth=0)))

    def test_synthesize_sequence_fibonacci_and_squares(self) -> None:
        fib = synthesize_sequence([1, 1, 2, 3, 5, 8, 13])
        self.assertIsNotNone(fib)
        assert fib is not None
        self.assertEqual(fib["verified_prefix_len"], 7)
        with Pool() as pool:
            prog = pool.analyze(int(fib["pid"]), limits=Limits(max_deltas=0))
            init = tuple(int(x) for x in fib["initial_state"])
            r7 = prog.evaluate(init, steps=7)
            self.assertEqual(r7.values[fib["output_var"]], 21)

        sq = synthesize_sequence([0, 1, 4, 9, 16, 25, 36])
        self.assertIsNotNone(sq)
        assert sq is not None
        with Pool() as pool:
            prog = pool.analyze(int(sq["pid"]), limits=Limits(max_deltas=0))
            init = tuple(int(x) for x in sq["initial_state"])
            r7 = prog.evaluate(init, steps=7)
            self.assertEqual(r7.values[sq["output_var"]], 49)

    def test_cone_densities_exact_ratio(self) -> None:
        pid, order = ba.encode((((0, 1), (), (2,)),), limits=Limits(max_depth=0))
        inv = {orig: idx for idx, orig in enumerate(order)}
        rep = cone_densities(pid, stop_variable=inv[0], limits=Limits(max_depth=0))
        self.assertIsNotNone(rep)
        assert rep is not None
        self.assertEqual(rep["total_density"], {"num": "1", "den": "1"})
        self.assertEqual(rep["never_stop_density"], {"num": "1", "den": "2"})

    def test_simd_census_l0_matches_standard_census(self) -> None:
        ref = ba.census(1, 5000, limits=Limits(max_depth=0))
        fast = simd_census_l0(1, 5000, threads=2, collect_frontier=True)
        self.assertEqual(fast["count"], 5000)
        ref_map = {c["class"]: c["count"] for c in ref["classes"]}
        fast_map = dict(fast["class_counts"])
        self.assertEqual(fast_map, ref_map)

    def test_cli_prove_synthesize_simd_and_sweep_succinct(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            self.skipTest(f"missing release CLI at {exe}")

        # 1. `blind search-seq --synthesize`
        cp = subprocess.run(
            [str(exe), "search-seq", "--synthesize", "1,1,2,3,5,8,13", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        data = json.loads(cp.stdout)
        self.assertEqual(data["verified_prefix_len"], 7)

        for seq, mode in (("1,1,2,3,5,8,13", "D0"), ("1,1,2,5,14,42,132,429", "canonical")):
            text = subprocess.check_output(
                [str(exe), "search-seq", "--synthesize", seq], text=True,
            )
            self.assertTrue(text.startswith(f"Synthesized {mode} PID="), text)

        # 2. `blind census --l0 --simd --json`
        cp2 = subprocess.run(
            [str(exe), "census", "--start", "1", "--count", "2000", "--l0", "--simd", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        sdata = json.loads(cp2.stdout)
        self.assertEqual(sdata["count"], 2000)

        # 3. `blind sweep-succinct`
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "atlas.succ"
            subprocess.run(
                [
                    str(exe),
                    "sweep-succinct",
                    "--start",
                    "1",
                    "--count",
                    "500",
                    "--l0",
                    "--out",
                    str(out_path),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertTrue(out_path.exists())
            self.assertGreater(out_path.stat().st_size, 56)


if __name__ == "__main__":
    unittest.main()
