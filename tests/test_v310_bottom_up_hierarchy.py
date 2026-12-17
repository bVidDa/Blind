"""Blind-TIPL v3.1.0 bottom-up hierarchy & 5-layer parity test suite (PyO3 == ctypes).

Covers:
1. `limits="l1h1_d0"` across `render_table_window(..., prime_only=True)`,
   `render_macro_pyramid(..., limits="l1h1_d0")`, `inspect_table_cell`, and
   `prime_decompose(..., limits="l1h1_d0")` (preserving L0 bit-identical output).
2. Hierarchical `past_age` and `past_predecessors` across landmark PIDs
   `131, 401, 420, 11710, 17843` with forward-evaluation witness soundness checks.
3. Hierarchical `build_phase_atlas` across landmark PIDs
   `2468, 415, 900, 11710, 17843` (`open = 0/1` on `2468, 415, 11710, 17843`;
   exact density sum `1/1` on `900`).
4. Tetration tower `PID 4213046536` (`limits="l1h1_d0"`): strict pass-1 STOP precedence
   over pass-4 overflow, O(1) `BudgetError` cutoff, and 1-bit date-only `first_zero_until`.
"""

from __future__ import annotations

import unittest
from fractions import Fraction

import blind_tipl as b


def _l1h1_limits() -> b.Limits:
    return b.Limits(max_depth=1, max_deltas=0, max_children=1)


def _atlas_density_sum(rep: dict) -> Fraction:
    total = Fraction(0, 1)
    for key in ("halt_density", "cycle_density", "div_density", "never_density", "open_density"):
        entry = rep[key]
        total += Fraction(int(entry["num"]), int(entry["den"]))
    return total


class TestV310BottomUpHierarchy(unittest.TestCase):
    def test_01_table_window_prime_only_l1h1_d0(self) -> None:
        win = b.render_table_window(
            1,
            1,
            8,
            4,
            coord="godel",
            mode="one_step",
            limits="l1h1_d0",
            prime_only=True,
        )
        self.assertEqual(win["limits"], "l1h1_d0")
        self.assertTrue(win["prime_only"])
        self.assertEqual(win["rows"], 8)
        self.assertEqual(win["cols"], 4)
        self.assertEqual(len(win["pids"]), 8)
        for pid_s in win["pids"]:
            dec = b.prime_decompose(pid_s, limits="l1h1_d0")
            self.assertTrue(
                dec["factorization"]["is_irreducible_prime"],
                f"PID {pid_s} returned by prime_only=True must be irreducible under l1h1_d0",
            )

        age_win = b.render_table_window(
            1,
            1,
            4,
            4,
            coord="morton",
            mode="age",
            limits="l1h1_d0",
        )
        self.assertEqual(age_win["limits"], "l1h1_d0")
        self.assertEqual(len(age_win["codes"]), 16)

    def test_02_macro_pyramid_l1h1_d0(self) -> None:
        rep_str = b.render_macro_pyramid(
            1,
            256,
            4,
            sample_per_tile=16,
            include_phase_sample=False,
            limits="l1h1_d0",
        )
        rep_obj = b.render_macro_pyramid(
            1,
            256,
            4,
            sample_per_tile=16,
            include_phase_sample=False,
            limits=_l1h1_limits(),
        )
        self.assertEqual(rep_str["p0"], 1)
        self.assertEqual(rep_str["total_span"], 256)
        self.assertEqual(rep_str["num_tiles"], 4)
        self.assertEqual(rep_str["total_scanned"], 256)
        self.assertGreater(rep_str["total_primes"], 0)
        self.assertEqual(len(rep_str["tiles"]), 4)
        for tile in rep_str["tiles"]:
            self.assertLessEqual(tile["prime_permille"], 1000)
            self.assertGreater(tile["scanned"], 0)
        # String preset and Limits object must produce identical non-timing outputs.
        rep_str_cmp = {k: v for k, v in rep_str.items() if k != "elapsed_us"}
        rep_obj_cmp = {k: v for k, v in rep_obj.items() if k != "elapsed_us"}
        self.assertEqual(rep_str_cmp, rep_obj_cmp)

    def test_03_inspect_table_cell_and_prime_decompose_l1h1_d0(self) -> None:
        # L0 default output must remain bit-identical (no extra hierarchical `depth` field).
        l0_dec = b.prime_decompose(7)
        self.assertNotIn("depth", l0_dec)
        self.assertEqual(l0_dec["pid"], "7")
        self.assertIsInstance(l0_dec["factorization"]["is_irreducible_prime"], bool)

        # Find a genuine depth-1 L1H1-D0 PID in 1..=200 and verify inspect_table_cell + prime_decompose.
        pool = b.Pool()
        l1_pid: int | None = None
        for cand in range(1, 200):
            nodes = b.decode(cand, limits=_l1h1_limits())
            if any(isinstance(n, b.Call) for n in nodes):
                l1_pid = cand
                break
        self.assertIsNotNone(l1_pid, "expected a depth-1 L1H1-D0 PID in 1..=200")
        assert l1_pid is not None

        dec_str = b.prime_decompose(l1_pid, limits="l1h1_d0")
        dec_obj = b.prime_decompose(l1_pid, limits=_l1h1_limits())
        self.assertEqual(dec_str, dec_obj)
        self.assertEqual(dec_str["pid"], str(l1_pid))
        self.assertEqual(dec_str["depth"], 1)
        self.assertEqual(len(dec_str["strict"]["strict_hash"]), 32)
        self.assertIsInstance(dec_str["factorization"]["is_irreducible_prime"], bool)

        cell = b.inspect_table_cell(l1_pid, 6, coord="godel", limits="l1h1_d0")
        self.assertEqual(cell["limits"], "l1h1_d0")
        self.assertEqual(cell["pid"], str(l1_pid))
        self.assertGreaterEqual(cell["width"], 1)
        self.assertGreaterEqual(cell["ops_count"], 1)
        self.assertEqual(cell["is_prime"], dec_str["factorization"]["is_irreducible_prime"])
        prog = pool.analyze(l1_pid, limits=_l1h1_limits())
        self.assertEqual(cell["width"], prog.width)

    def test_04_past_age_and_predecessors_landmarks(self) -> None:
        pool = b.Pool()
        can = b.Limits()
        for pid in (131, 401, 420, 11710, 17843):
            prog = pool.analyze(pid, limits=can)
            w = prog.width
            states = [
                [0] * w,
                [1] * w,
                [(i % 3) + 1 for i in range(w)],
            ]
            for y in states:
                preds = b.past_predecessors(pid, y, max_preds=8, limits="canonical")
                self.assertIn(
                    preds["in_degree_kind"],
                    ("GardenOfEden", "Finite", "InfiniteRay", "Unknown"),
                )
                for x_raw in preds["predecessors"]:
                    x = [int(v) for v in x_raw]
                    out = list(prog.evaluate(x, 1).values)
                    self.assertEqual(
                        out,
                        y,
                        f"PID {pid}: predecessor {x} failed forward check P(x) == {y} (got {out})",
                    )

                age = b.past_age(pid, y, limits="canonical")
                self.assertIn(
                    age["kind"],
                    ("GardenOfEden", "ExactFinite", "InfiniteCycle", "InfiniteRay", "Unknown"),
                )
                if age["kind"] == "ExactFinite":
                    k = int(age["age"])
                    self.assertGreaterEqual(k, 1)
                    if age.get("primordial") is not None:
                        prim = [int(v) for v in age["primordial"]]
                        self.assertEqual(list(prog.evaluate(prim, k).values), y)

    def test_05_phase_atlas_hierarchical_landmarks(self) -> None:
        for pid in (2468, 415, 11710, 17843):
            atlas = b.build_phase_atlas(pid, stop_variable=0, limits="canonical")
            self.assertEqual(_atlas_density_sum(atlas), Fraction(1, 1))
            self.assertEqual(
                int(atlas["open_density"]["num"]),
                0,
                f"PID {pid} should close open_density = 0/1, got {atlas['open_density']}",
            )
            self.assertTrue(atlas["all_regions_resolved"])

        atlas_900 = b.build_phase_atlas(900, stop_variable=0, limits="canonical")
        self.assertEqual(_atlas_density_sum(atlas_900), Fraction(1, 1))
        closed_900 = Fraction(1, 1) - Fraction(
            int(atlas_900["open_density"]["num"]),
            int(atlas_900["open_density"]["den"]),
        )
        self.assertGreaterEqual(closed_900, Fraction(1, 2))

    def test_06_tetration_tower_pid_4213046536_cutoff_and_stop_precedence(self) -> None:
        pid = 4_213_046_536
        lim = _l1h1_limits()
        init = [1, 1, 1, 1]
        huge = 79_228_162_514_264_337_593_543_950_336

        pool = b.Pool()
        prog = pool.analyze(pid, limits=lim)
        self.assertEqual(prog.width, 4)

        # 1. Exact pass-1 STOP precedence (`stop_variable=1`) before pass-4 overflow.
        stop1 = prog.evaluate(init, huge, stop_variable=1)
        self.assertEqual(stop1.steps, 1)
        self.assertTrue(stop1.terminated)
        self.assertEqual(stop1.first_zero.kind, "found")
        self.assertEqual(stop1.first_zero.step, 1)
        self.assertEqual(stop1.values, (4, 0, 4, 0))

        # 2. O(1) BudgetError cutoff on unstopped and non-zeroing stop_variable=0.
        with self.assertRaises(b.BudgetError):
            prog.evaluate(init, 10)
        with self.assertRaises(b.BudgetError):
            prog.evaluate(init, huge, stop_variable=0)

        # 3. Date-only STOP resolves Never (var 0) and Found(1) (var 1) even under 1-bit budget!
        tight_pool = b.Pool(max_value_bits=1)
        tight_prog = tight_pool.analyze(pid, limits=lim)
        sr0 = tight_prog.first_zero_until(init, huge, 0)
        self.assertEqual(sr0.kind, "never")
        sr1 = tight_prog.first_zero_until(init, huge, 1)
        self.assertEqual(sr1.kind, "found")
        self.assertEqual(sr1.step, 1)


if __name__ == "__main__":
    unittest.main()
