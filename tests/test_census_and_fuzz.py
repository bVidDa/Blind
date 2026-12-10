"""CLI coverage census and seeded differential fuzz suite tests."""

from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode, oracle_evaluate, tree_width

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe_path() -> Path:
    name = "blind.exe" if sys.platform == "win32" else "blind"
    return REPO_ROOT / "target" / "release" / name


class CensusAndFuzzTests(unittest.TestCase):
    def test_cli_census_l0_500_json(self) -> None:
        exe = _blind_exe_path()
        self.assertTrue(exe.is_file(), f"Missing release binary at {exe}")
        proc = subprocess.run(
            [str(exe), "census", "--l0", "--start", "1", "--count", "500", "--samples", "4", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["start"], "1")
        self.assertEqual(data["count"], 500)
        self.assertEqual(data["total_decoded"], 500)
        self.assertEqual(data["decode_errors"], 0)
        total = sum(entry["count"] for entry in data["classes"])
        self.assertEqual(total, 500)
        for entry in data["classes"]:
            self.assertGreater(entry["count"], 0)
            self.assertGreaterEqual(len(entry["samples"]), 1)
            self.assertLessEqual(len(entry["samples"]), 4)

    def test_cli_census_markdown(self) -> None:
        exe = _blind_exe_path()
        proc = subprocess.run(
            [str(exe), "census", "--start", "1", "--count", "100"],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("| Engine Class |", proc.stdout)
        self.assertIn("decoded=100", proc.stdout)

    def test_python_census_api(self) -> None:
        report = ba.census(start=1, count=400, limits=ba.Limits(max_depth=0), samples=4)
        self.assertEqual(report["start"], "1")
        self.assertEqual(report["count"], 400)
        self.assertEqual(report["total_decoded"], 400)
        self.assertEqual(report["decode_errors"], 0)
        self.assertEqual(sum(c["count"] for c in report["classes"]), 400)
        for entry in report["classes"]:
            self.assertGreater(entry["count"], 0)
            self.assertGreaterEqual(len(entry["samples"]), 1)
            self.assertLessEqual(len(entry["samples"]), 4)

        default_rep = ba.census(start=1, count=50, samples=2)
        self.assertEqual(default_rep["total_decoded"], 50)
        self.assertEqual(sum(c["count"] for c in default_rep["classes"]), 50)

    def test_pool_prune_disk_governance(self) -> None:
        l0 = ba.Limits(max_depth=0)
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "prune_gov.sqlite"
            with ba.Pool() as p1:
                for pid in (7, 1771, 1879, 2402, 2420):
                    prog = p1.analyze(pid, limits=l0)
                    prog.evaluate([2] * prog.width, steps=15, stop_variable=0)
                saved = p1.save(db_path)
                self.assertGreater(saved["disk_payload_bytes"], 0)

                target = saved["disk_payload_bytes"] // 2
                deleted = p1.prune_disk(db_path, target)
                self.assertGreater(deleted, 0)

            with ba.Pool() as p2:
                loaded = p2.load(db_path)
                self.assertGreaterEqual(loaded["loaded"], 0)
                prog7 = p2.analyze(7, limits=l0)
                self.assertEqual(prog7.evaluate((3, 4), steps=2, stop_variable=0).steps, 1)
                deleted_all = p2.prune_disk(db_path, 0)
                self.assertGreaterEqual(deleted_all, 0)
                self.assertEqual(p2.prune_disk(db_path, 0), 0)

    def _assert_matches_oracle(
        self,
        pool: ba.Pool,
        pid: int,
        limits: ba.Limits,
        x0: tuple[int, ...],
        steps: int,
        sv: int | None,
    ) -> None:
        tree = oracle_decode(pid, limits)
        prog = pool.analyze(pid, limits=limits)
        self.assertEqual(prog.width, tree_width(tree))

        res = prog.evaluate(x0, steps=steps, stop_variable=sv)
        o_vals, o_steps, o_fz, o_term = oracle_evaluate(tree, x0, steps=steps, stop_variable=sv)

        self.assertEqual(
            res.values,
            o_vals,
            f"values mismatch pid={pid} lim={limits} x0={x0} T={steps} sv={sv}",
        )
        self.assertEqual(
            res.steps,
            o_steps,
            f"steps mismatch pid={pid} lim={limits} x0={x0} T={steps} sv={sv}",
        )
        self.assertEqual(res.terminated, o_term, f"terminated mismatch pid={pid}")
        if o_term:
            self.assertEqual(res.first_zero.kind, "found")
            self.assertEqual(res.first_zero.step, o_fz)
        else:
            self.assertIn(res.first_zero.kind, ("up_to", "never", "found"))
            if res.first_zero.kind == "found":
                self.assertGreater(res.first_zero.step, steps)

    def test_seeded_differential_fuzz_suite(self) -> None:
        rng = random.Random(20261205)
        l0 = ba.Limits(max_depth=0)
        l1 = ba.Limits(max_depth=1)
        l2 = ba.Limits(max_depth=2)
        horizons = (1, 7, 40, 150)

        l0_small = rng.sample(range(1, 1001), 110)
        l0_mid = [rng.randint(10_000, 10**7) for _ in range(110)]
        l0_high = [rng.randint(10**6, 10**8) for _ in range(110)]
        l1_pids = [rng.randint(1, 5000) for _ in range(40)] + [
            rng.randint(5001, 10**7) for _ in range(45)
        ]
        l2_pids = [rng.randint(1, 5000) for _ in range(35)] + [
            rng.randint(5001, 10**7) for _ in range(40)
        ]

        total_evals = 0
        with ba.Pool() as pool:
            for idx, pid in enumerate(l0_small):
                w = tree_width(oracle_decode(pid, l0))
                if idx < 25:
                    for sv in [None, *range(w)]:
                        x0 = (0,) * w if sv is None else tuple(rng.randint(0, 6) for _ in range(w))
                        steps = horizons[(idx + (sv or 0)) % len(horizons)]
                        self._assert_matches_oracle(pool, pid, l0, x0, steps, sv)
                        total_evals += 1
                else:
                    cases = [
                        ((0,) * w, 40, 0),
                        (tuple(rng.randint(10**5, 10**9) for _ in range(w)), 150, rng.randrange(w)),
                        (tuple(rng.randint(0, 10) for _ in range(w)), horizons[idx % len(horizons)], None),
                    ]
                    for x0, steps, sv in cases:
                        self._assert_matches_oracle(pool, pid, l0, x0, steps, sv)
                        total_evals += 1

            for group in (l0_mid, l0_high):
                for idx, pid in enumerate(group):
                    w = tree_width(oracle_decode(pid, l0))
                    if idx < 20:
                        for sv in [None, *range(w)]:
                            x0 = tuple(rng.randint(0, 5) for _ in range(w))
                            steps = horizons[(idx + (sv or 0)) % len(horizons)]
                            self._assert_matches_oracle(pool, pid, l0, x0, steps, sv)
                            total_evals += 1
                    else:
                        cases = [
                            ((0,) * w, 7, 0),
                            (tuple(rng.randint(10**4, 10**8) for _ in range(w)), 150, rng.randrange(w)),
                            (tuple(rng.randint(0, 4) for _ in range(w)), horizons[idx % len(horizons)], None),
                        ]
                        for x0, steps, sv in cases:
                            self._assert_matches_oracle(pool, pid, l0, x0, steps, sv)
                            total_evals += 1

            for idx, pid in enumerate(l1_pids):
                w = tree_width(oracle_decode(pid, l1))
                if idx < 25:
                    for sv in [None, *range(w)]:
                        x0 = (0,) * w if idx % 5 == 0 and sv is None else tuple(rng.randint(0, 2) for _ in range(w))
                        steps = horizons[(idx + (sv or 0)) % len(horizons)]
                        self._assert_matches_oracle(pool, pid, l1, x0, steps, sv)
                        total_evals += 1
                else:
                    for steps, sv in ((1, None), (7, 0), (40, rng.randrange(w)), (150, None)):
                        x0 = (0,) * w if steps == 1 else tuple(rng.randint(0, 2) for _ in range(w))
                        self._assert_matches_oracle(pool, pid, l1, x0, steps, sv)
                        total_evals += 1

            for idx, pid in enumerate(l2_pids):
                w = tree_width(oracle_decode(pid, l2))
                if idx < 20:
                    for sv in [None, *range(w)]:
                        x0 = (0,) * w if idx % 5 == 0 and sv is None else tuple(rng.randint(0, 1) for _ in range(w))
                        steps = horizons[(idx + (sv or 0)) % len(horizons)]
                        self._assert_matches_oracle(pool, pid, l2, x0, steps, sv)
                        total_evals += 1
                else:
                    for steps, sv in ((1, None), (7, 0), (40, rng.randrange(w)), (150, None)):
                        x0 = (0,) * w if steps == 1 else tuple(rng.randint(0, 1) for _ in range(w))
                        self._assert_matches_oracle(pool, pid, l2, x0, steps, sv)
                        total_evals += 1

        self.assertGreaterEqual(total_evals, 1500)


if __name__ == "__main__":
    unittest.main()
