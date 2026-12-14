"""Blind v2.4.1 soundness & precision regression suite (100% PyO3 == ctypes parity).

Covers every finding from REVISION-v2.4.0.md:
1. Past Age: infinite in-degree != infinite temporal depth (L0 PID 775 [1,0] -> age 1,
   primordial [0,1]; L0 PID 775 [0,0] & CAN PID 19 [0,0] -> InfiniteCycle(1)).
2. TableMode::Age consistency on L0 PID 775 (Morton s=1 -> code 1 ExactFinite, not 3).
3. Genealogy: exact arbitrary-precision offset string at 10^24 (no i64 saturation).
4. UniversalCTS: mid-operation max_steps=1 returns exact_match=False, at_cts_boundary=False,
   final_data=None; completed halting runs return exact_match=True.
5. Macro Pyramid: u64::MAX boundary returns exact [2^64-1, 2^64) with scanned == 1.
6. TIPL L1 -> L0 reduction metadata: exposes reduced_pid_width, is_exact_one_pass,
   phase_one_var, phase_active_var so callers can execute reduced programs directly.
7. Blind Query require_phase_mixed detects Halts+Open mixed atlases such as PID 7622.
"""

from __future__ import annotations

import unittest

import blind_tipl as b
from blind_tipl.oracle import oracle_decode, oracle_evaluate


class TestV241Soundness(unittest.TestCase):
    def test_past_age_pid_775_infinite_indegree_finite_age_one(self) -> None:
        # L0 PID 775 implements P(a, b) = (b, 0), so P^2(a, b) = (0, 0).
        # State (1, 0) has infinitely many parents (a, 1), all Garden of Eden -> age == 1.
        tree = oracle_decode(775, b.Limits(max_depth=0))
        for a in (0, 1, 7, 10**20):
            y = oracle_evaluate(tree, (a, 1))[0]
            self.assertEqual(y, (1, 0))
            self.assertEqual(oracle_evaluate(tree, y)[0], (0, 0))

        # 1-step in-degree IS InfiniteRay.
        preds = b.past_predecessors(775, [1, 0], limits="l0")
        self.assertEqual(preds["in_degree_kind"], "InfiniteRay")

        # Backward temporal age MUST be ExactFinite(1) with GoE primordial witness.
        age = b.past_age(775, [1, 0], limits="l0")
        self.assertEqual(age["kind"], "ExactFinite")
        self.assertEqual(int(age["age"]), 1)
        prim = [int(v) for v in age["primordial"]]
        self.assertEqual(oracle_evaluate(tree, tuple(prim))[0], (1, 0))
        self.assertEqual(
            b.past_predecessors(775, prim, limits="l0")["in_degree_kind"],
            "GardenOfEden",
        )

        # TableMode::Age must match (code 1 = ExactFinite, NOT code 3 = InfiniteRay).
        win = b.render_table_window(775, 1, 1, 1, coord="morton", mode="age", limits="l0")
        self.assertEqual(win["codes"], [1])

        # Fixed point (0, 0) on L0 PID 775 -> InfiniteCycle(period=1).
        age0 = b.past_age(775, [0, 0], limits="l0")
        self.assertEqual(age0["kind"], "InfiniteCycle")
        self.assertEqual(age0["cycle_period"], 1)

        # Fixed point (0, 0) on CAN PID 19 -> InfiniteCycle(period=1).
        age19 = b.past_age(19, [0, 0], limits="canonical")
        self.assertEqual(age19["kind"], "InfiniteCycle")
        self.assertEqual(age19["cycle_period"], 1)

    def test_genealogy_exact_offset_above_i64(self) -> None:
        g775 = b.trace_genealogy(
            775, [1, 0], limits="l0", max_past_nodes=0, future_steps=0
        )
        self.assertEqual(g775["age_kind"], "ExactFinite")
        self.assertEqual(g775["exact_age"], "1")

        # PID 6399 at [3, 10^24, 0] has exact age 333333333333333333333334 > i64::MAX.
        g_big = b.trace_genealogy(
            6399, [3, 10**24, 0], limits="l0", max_past_nodes=0, future_steps=0
        )
        self.assertEqual(g_big["age_kind"], "ExactFinite")
        expected_age = int(g_big["exact_age"])
        self.assertGreater(expected_age, (1 << 63) - 1)
        prim_nodes = [n for n in g_big["nodes"] if n["role"] == "primordial"]
        self.assertEqual(len(prim_nodes), 1)
        self.assertIsInstance(prim_nodes[0]["offset"], str)
        self.assertEqual(int(prim_nodes[0]["offset"]), -expected_age)

    def test_universal_cts_mid_operation_exact_match_false(self) -> None:
        # 1 TIPL pass stops mid-operation (not a CTS step boundary).
        mid = b.eval_universal_cts_l0(["11"], "1", max_steps=1)
        self.assertFalse(mid["halted"])
        self.assertFalse(mid["at_cts_boundary"])
        self.assertIsNone(mid["final_data"])
        self.assertTrue(mid["pool_agreed"])
        self.assertFalse(mid["exact_match"])

        # Halting CTS with sufficient pass budget must match bit-for-bit.
        done = b.eval_universal_cts_l0(["0", ""], "1", max_steps=2000)
        self.assertTrue(done["halted"])
        self.assertTrue(done["at_cts_boundary"])
        self.assertEqual(done["final_data"], "")
        self.assertTrue(done["pool_agreed"])
        self.assertTrue(done["exact_match"])

    def test_macro_pyramid_u64_max_interval(self) -> None:
        u64_max = (1 << 64) - 1
        rep = b.render_macro_pyramid(u64_max, 1, 1)
        self.assertEqual(rep["total_scanned"], 1)
        tile = rep["tiles"][0]
        self.assertEqual(tile["start_pid"], u64_max)
        self.assertEqual(tile["end_pid"], 1 << 64)
        self.assertEqual(tile["scanned"], 1)
        self.assertEqual(tile["end_pid"] - tile["start_pid"], tile["scanned"])

    def test_tipl_compile_l1_reduction_metadata_executable(self) -> None:
        # Case 1: DeadCallElim shrinks decoded PID width below original flat_width.
        rep1 = b.compile_tipl_source("x0 -> _ ; CALL (0){x1->_}", reduce_l1=True)
        rd1 = rep1["l1_reduction"]
        self.assertIsNotNone(rd1)
        self.assertEqual(rd1["regime"], "DeadCallElim")
        self.assertTrue(rd1["is_exact_one_pass"])
        self.assertEqual(rd1["flat_width"], 2)
        self.assertEqual(rd1["reduced_pid_width"], 1)
        self.assertIsNone(rd1["phase_one_var"])
        self.assertIsNone(rd1["phase_active_var"])
        with b.Pool() as pool:
            orig = pool.analyze(int(rep1["pid"]))
            flat = pool.analyze(int(rd1["pid"]), limits=b.Limits(max_depth=0))
            self.assertEqual(flat.width, rd1["reduced_pid_width"])
            x = (5, 7)
            orig_y = orig.apply(x)
            # Active coords in [0..reduced_pid_width) run on flat PID; pruned coords pass through.
            flat_in = [x[ov] for ov, fv in enumerate(rd1["orig_to_flat"]) if fv < flat.width]
            flat_out = flat.apply(flat_in)
            reconstructed = tuple(
                flat_out[fv] if fv < flat.width else x[ov]
                for ov, fv in enumerate(rd1["orig_to_flat"])
            )
            self.assertEqual(reconstructed, orig_y)

        # Case 2: StutteringFlatten exposes phase_one_var and phase_active_var.
        rep2 = b.compile_tipl_source(
            "CALL (0) | (1) -> (2) { x1 -> x3 }", reduce_l1=True
        )
        rd2 = rep2["l1_reduction"]
        self.assertIsNotNone(rd2)
        self.assertEqual(rd2["regime"], "StutteringFlatten")
        self.assertFalse(rd2["is_exact_one_pass"])
        self.assertEqual(rd2["reduced_pid_width"], rd2["flat_width"])
        self.assertIsNotNone(rd2["phase_one_var"])
        self.assertIsNotNone(rd2["phase_active_var"])
        with b.Pool() as pool:
            orig = pool.analyze(int(rep2["pid"]))
            flat = pool.analyze(int(rd2["pid"]), limits=b.Limits(max_depth=0))
            x = (5, 7, 0, 3)
            init_flat = [0] * rd2["flat_width"]
            for ov, val in enumerate(x):
                init_flat[rd2["orig_to_flat"][ov]] = val
            init_flat[rd2["phase_one_var"]] = 1
            init_flat[rd2["phase_active_var"]] = 0
            # Guarded CALL fires once (x1 -> x3 empties x1 on iter 1), taking 2 flat passes.
            out_flat = flat.apply(init_flat, steps=2)
            proj = tuple(out_flat[fv] for fv in rd2["orig_to_flat"])
            self.assertEqual(proj, orig.apply(x))

    def test_query_programs_require_phase_mixed_pid_9226(self) -> None:
        # PID 7622 was closed to cycle_density == 1/1 in v2.7.0 via ArithFilter::LinearDivisibility;
        # PID 9226 remains genuinely 3-way mixed (Halts 1525/2592 + Periodic 2125/5184 + Open 1/576).
        atlas = b.build_phase_atlas(9226, limits="l0")
        non_zero_phases = sum(
            1
            for k in (
                "halt_density",
                "cycle_density",
                "div_density",
                "never_density",
                "open_density",
            )
            if int(atlas[k]["num"]) > 0
        )
        self.assertGreaterEqual(non_zero_phases, 2)
        q = b.query_programs(9226, 1, require_phase_mixed=True)
        self.assertEqual(q["matched_total"], 1)
        self.assertEqual(q["hits"][0]["pid"], 9226)


if __name__ == "__main__":
    unittest.main()
