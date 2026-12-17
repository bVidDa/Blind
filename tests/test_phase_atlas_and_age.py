"""Blind v2.3.0 (Waves 69-72) comprehensive test suite & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as ba  # noqa: E402

FORBIDDEN_LEAN4_TOKENS = (
    "axiom ",
    "\naxiom",
    "sorry",
    "admit",
    "import Mathlib",
    "native_decide",
    "unsafe ",
    "implemented_by",
)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _audit_zero_axiom_lean4(src: str) -> None:
    assert isinstance(src, str) and src.strip()
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"


def _eval_with_order(pool: Any, pid_str: str, order: list[int], inp: list[int]) -> list[int]:
    prog = pool.analyze(int(pid_str))
    init = [inp[v] for v in order]
    vals = list(prog.apply(init, steps=1))
    out = list(inp)
    for ci, raw_v in enumerate(order):
        out[raw_v] = int(vals[ci])
    return out


_PARITY_PROBE_V230 = r"""
import base64, json, os, tempfile
import blind_tipl as bt

with tempfile.TemporaryDirectory() as td:
    db_path = os.path.join(td, "v230_parity.sqlite")

    # Wave 69: inverse_search_hier (2^k*x without k=1, wildcards)
    exp2 = bt.inverse_search_hier(
        [([2, 3, 0, 0], [0, 12, None, None]), ([3, 5, 0, 0], [0, 40, None, None]), ([5, 2, 0, 0], [0, 64, None, None])],
        p0=1, count=500, max_timer=16, allow_guarded=False,
    )
    red19 = bt.reduce_l1_to_l0(19, lean4=True)
    red20 = bt.reduce_l1_to_l0(20, lean4=False)
    red903 = bt.reduce_l1_to_l0(903, lean4=True)
    red_flat = bt.reduce_l1_to_l0(7, lean4=False, limits="l0")

    # Wave 70: past_age + hier_backward_basin_prove + TableMode::Age
    age_6399 = bt.past_age(6399, [3, 10**18, 0], limits="l0", max_steps=64)
    age_cyc = bt.past_age(6399, [3, 0, 0], limits="l0", max_steps=64)
    age_415 = bt.past_age(415, [0, 0, 0], limits="canonical", max_steps=16)
    hier_bb = bt.hier_backward_basin_prove(21, [2, 1, 3], stop_variable=1, lean4=True)
    hier_bb_none = bt.hier_backward_basin_prove(21, [2, 0, 3], stop_variable=1, lean4=False)

    win_age = bt.render_table_window("1", "1", 8, 8, coord="godel", mode="age", limits="l0", as_bytes=True)
    win_age["stats"].pop("elapsed_us", None)
    win_age["stats"].pop("cells_per_sec", None)
    cell_age = bt.inspect_table_cell(6399, 1, coord="godel", mode="age", limits="l0")

    # Wave 71: PhaseAtlas + classify
    ops_delta = [((0, 1), (), (2,))]
    pa = bt.build_phase_atlas(ops_delta, stop_variable=0, limits="l0", lean4=True, smt2=True)
    cls_never = bt.phase_atlas_classify(ops_delta, [7, 3, 1], stop_variable=0, limits="l0")
    cls_halt = bt.phase_atlas_classify(ops_delta, [3, 7, 1], stop_variable=0, limits="l0")

    # Wave 72: DiskStore v5 persistence
    s_pr = bt.save_prime_atlas_disk(db_path, p0=1, count=200, limits="l0")
    l_pr = bt.load_prime_atlas_disk(db_path, p0=1, count=200, limits="l0")
    s_pa = bt.save_phase_atlas_disk(db_path, 1771, stop_variable=0, limits="l0")
    l_pa = bt.load_phase_atlas_disk(db_path, 1771, stop_variable=0, limits="l0")
    s_q = bt.save_quotient_disk(db_path, 7, limits="canonical")
    l_q = bt.lookup_quotient_disk(db_path, s_q["behavioral_hash"])

    out = {
        "version": bt.__version__,
        "exp2": exp2,
        "red19": red19,
        "red20": red20,
        "red903": red903,
        "red_flat": red_flat,
        "age_6399": age_6399,
        "age_cyc": age_cyc,
        "age_415": age_415,
        "hier_bb": hier_bb,
        "hier_bb_none": hier_bb_none,
        "win_age": {
            "mode": win_age["mode"],
            "codes_b64": base64.b64encode(win_age["codes"]).decode("ascii"),
            "mags_b64": base64.b64encode(win_age["magnitudes"]).decode("ascii"),
            "stats": win_age["stats"],
        },
        "cell_age": cell_age,
        "pa": pa,
        "cls_never": cls_never,
        "cls_halt": cls_halt,
        "s_pr": s_pr,
        "l_pr": l_pr,
        "s_pa": s_pa,
        "l_pa": l_pa,
        "s_q": s_q,
        "l_q": l_q,
    }
    print(json.dumps(out, sort_keys=True))
"""


class TestBlindV230(unittest.TestCase):
    # ------------------------------------------------------------------
    # Surface exports & version
    # ------------------------------------------------------------------

    def test_01_version_and_v230_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+(-?[A-Za-z0-9.]+)?", ba.__version__), ba.__version__)
        expected = (
            "inverse_search_hier",
            "reduce_l1_to_l0",
            "past_age",
            "hier_backward_basin_prove",
            "build_phase_atlas",
            "phase_atlas_classify",
            "save_prime_atlas_disk",
            "load_prime_atlas_disk",
            "save_phase_atlas_disk",
            "load_phase_atlas_disk",
            "save_quotient_disk",
            "lookup_quotient_disk",
        )
        for name in expected:
            self.assertIn(name, ba.__all__)
            self.assertTrue(hasattr(ba, name), f"missing export {name}")

    def test_02_input_validation_errors(self) -> None:
        with self.assertRaises((TypeError, ValueError)):
            ba.inverse_search_hier([([None, 1], [1, 1])], count=20)  # type: ignore[list-item]
        with self.assertRaises((TypeError, ValueError)):
            ba.reduce_l1_to_l0(0)
        with self.assertRaises((TypeError, ValueError)):
            ba.past_age(6399, [1, 2, 3, 4], limits="l0")
        with self.assertRaises((TypeError, ValueError)):
            ba.build_phase_atlas(7, stop_variable=99, limits="l0")
        with self.assertRaises((TypeError, ValueError)):
            ba.lookup_quotient_disk("nonexistent.sqlite", "not-hex")

    # ------------------------------------------------------------------
    # Wave 69: Hierarchical CALL-Lift inverse synthesis
    # ------------------------------------------------------------------

    def test_03_inverse_search_hier_mul_pid260675_no_k1_and_wildcard(self) -> None:
        with ba.Pool() as pool:
            prog = pool.analyze(260675)
            self.assertTrue(prog.has_calls)
            inputs = [[2, 3, 0, 0], [3, 5, 1, 0], [4, 2, 0, 0], [5, 4, 2, 0]]
            pairs = []
            for inp in inputs:
                out = list(prog.apply(inp, steps=1))
                out_opt = [int(v) for v in out]
                if len(out_opt) >= 4:
                    out_opt[3] = None  # wildcard coord
                pairs.append((inp[: prog.width], out_opt))
            res = ba.inverse_search_hier(pairs, p0=1, count=10000, max_timer=16, allow_guarded=False)
            self.assertTrue(res["found"])
            self.assertEqual(res["kind"], "PrimeBodyLift")
            self.assertEqual(res["verified_pairs"], len(pairs))
            self.assertIsNotNone(res["pid"])
            # Held-out k=7 generalization check
            held = [7, 6, 3, 0][: prog.width]
            exp = [int(v) for v in prog.apply(held, steps=1)]
            got = _eval_with_order(pool, res["pid"], res["order"], held)
            self.assertEqual(got[: min(3, prog.width)], exp[: min(3, prog.width)])

    def test_04_inverse_search_hier_clamped_sub_pid126013_no_k1(self) -> None:
        with ba.Pool() as pool:
            prog = pool.analyze(126013)
            inputs = [[2, 10, 3, 0], [3, 14, 4, 0], [4, 9, 3, 0], [2, 5, 4, 0]]
            pairs = [(inp[: prog.width], [int(v) for v in prog.apply(inp[: prog.width], steps=1)]) for inp in inputs]
            res = ba.inverse_search_hier(pairs, p0=1, count=10000, max_timer=16, allow_guarded=False)
            self.assertTrue(res["found"])
            self.assertEqual(res["kind"], "PrimeBodyLift")
            self.assertEqual(res["verified_pairs"], len(pairs))

    def test_05_inverse_search_hier_guarded_call_divmod_wildcard(self) -> None:
        div_node = ba.Call(((0,), (1,), (2,)), (((1, 3), (), (4,)), ((4,), (), (3,))))
        div_pid, order = ba.encode((div_node,), index_to_name=True)
        with ba.Pool() as pool:
            inputs = [[10, 9, 0, 3, 0], [10, 10, 0, 3, 0], [10, 0, 0, 3, 0], [2, 10, 0, 3, 0]]
            pairs = []
            for inp in inputs:
                out = _eval_with_order(pool, str(div_pid), list(order), inp)
                pairs.append((inp, [out[0], out[1], out[2], out[3], None]))
            res = ba.inverse_search_hier(pairs, p0=1, count=10000, max_timer=16, allow_guarded=True)
            self.assertTrue(res["found"])
            self.assertEqual(res["kind"], "PrimeBodyLift")
            self.assertEqual(res["timer"], 0)
            self.assertEqual(res["guard"], 1)
            self.assertEqual(res["counter"], 2)

    def test_06_inverse_search_hier_exp2_no_k1_matrix_power_lift(self) -> None:
        pairs = [
            ([2, 3, 0, 0], [0, 12, None, None]),
            ([3, 5, 0, 0], [0, 40, None, None]),
            ([5, 2, 0, 0], [0, 64, None, None]),
        ]
        res = ba.inverse_search_hier(pairs, p0=1, count=500, max_timer=16, allow_guarded=False)
        self.assertTrue(res["found"])
        self.assertEqual(res["kind"], "MatrixPowerLift")
        with ba.Pool() as pool:
            got = _eval_with_order(pool, res["pid"], res["order"], [6, 7, 0, 0])
            self.assertEqual((got[0], got[1]), (0, 448))

    def test_07_inverse_search_hier_fibonacci_no_k1_wildcard(self) -> None:
        pairs = [
            ([2, 1, 0, 0], [0, 2, 1, None]),
            ([4, 1, 0, 0], [0, 5, 3, None]),
            ([6, 1, 0, 0], [0, 13, 8, None]),
        ]
        res = ba.inverse_search_hier(pairs, p0=1, count=500, max_timer=16, allow_guarded=False)
        self.assertTrue(res["found"])
        self.assertEqual(res["kind"], "MatrixPowerLift")
        with ba.Pool() as pool:
            got = _eval_with_order(pool, res["pid"], res["order"], [7, 1, 0, 0])
            self.assertEqual((got[0], got[1], got[2]), (0, 21, 13))

    def test_08_inverse_search_hier_empty_or_unsolvable_returns_not_found(self) -> None:
        res = ba.inverse_search_hier([], p0=1, count=200, max_timer=8)
        self.assertFalse(res["found"])
        self.assertIsNone(res["pid"])
        self.assertEqual(res["verified_pairs"], 0)

    # ------------------------------------------------------------------
    # Wave 69: Exact symbolic L1 -> L0 reduction + zero-axiom Lean 4
    # ------------------------------------------------------------------

    def test_09_reduce_l1_to_l0_dead_call_elim_and_lean4(self) -> None:
        for pid in (903, 909, 915):
            res = ba.reduce_l1_to_l0(pid, lean4=True)
            self.assertIsNotNone(res)
            self.assertEqual(res["regime"], "DeadCallElim")
            self.assertEqual(res["extra_vars"], 0)
            self.assertIsNotNone(res["lean4"])
            _audit_zero_axiom_lean4(res["lean4"])
            self.assertIn("theorem l1_reduce_equiv", res["lean4"])

    def test_10_reduce_l1_to_l0_idempotent_pre_guard_and_lean4(self) -> None:
        res = ba.reduce_l1_to_l0(19, lean4=True)
        self.assertIsNotNone(res)
        self.assertEqual(res["regime"], "IdempotentPreGuard")
        self.assertEqual(res["extra_vars"], 0)
        self.assertEqual(res["orig_to_flat"], [1, 0])
        self.assertIsNotNone(res["pid"])
        self.assertIsNotNone(res["lean4"])
        _audit_zero_axiom_lean4(res["lean4"])
        self.assertIn("theorem l1_reduce_equiv", res["lean4"])

    def test_11_reduce_l1_to_l0_stuttering_flatten_and_lean4(self) -> None:
        # Non-idempotent body: Call(0) { (1||2); (2||1) }? Use incrementer Call(0) { (1||2,3); (3||1) }
        node = ba.Call(((0,), (), ()), (((1,), (), (2, 3)), ((3,), (), (1,))))
        pid, _ = ba.encode((node,), index_to_name=True)
        res = ba.reduce_l1_to_l0(pid, lean4=True)
        self.assertIsNotNone(res)
        self.assertEqual(res["regime"], "StutteringFlatten")
        self.assertEqual(res["extra_vars"], 2)
        self.assertIsNotNone(res["lean4"])
        _audit_zero_axiom_lean4(res["lean4"])
        self.assertIn("theorem l1_reduce_stuttering_equiv", res["lean4"])

    def test_12_reduce_l1_to_l0_rejects_spurious_call20_l0_25_and_call41_l0_45(self) -> None:
        r20 = ba.reduce_l1_to_l0(20, lean4=True)
        self.assertIsNotNone(r20)
        self.assertNotEqual(r20["pid"], "25")
        _audit_zero_axiom_lean4(r20["lean4"])

        r41 = ba.reduce_l1_to_l0(41, lean4=True)
        self.assertIsNotNone(r41)
        self.assertNotEqual(r41["pid"], "45")
        _audit_zero_axiom_lean4(r41["lean4"])

        # Flat L0 program is not L1 -> returns None
        self.assertIsNone(ba.reduce_l1_to_l0(7, limits="l0"))

    # ------------------------------------------------------------------
    # Wave 70: Exact past_age (10^18), depth 2..4 hier_past, Axiom 18, Age Table
    # ------------------------------------------------------------------

    def test_13_past_age_pid_6399_at_1e18_exact_finite(self) -> None:
        res = ba.past_age(6399, [3, 10**18, 0], limits="l0", max_steps=64)
        self.assertEqual(res["kind"], "ExactFinite")
        self.assertEqual(res["age"], "333333333333333334")
        self.assertEqual(res["primordial"], ["2", "0", "1"])
        self.assertIsNone(res["cycle_period"])
        self.assertGreaterEqual(int(res["accelerated_steps"]), 333_333_333_333_333_330)

    def test_14_past_age_pid_6399_fixed_point_and_goe(self) -> None:
        cyc = ba.past_age(6399, [3, 0, 0], limits="l0", max_steps=64)
        self.assertEqual(cyc["kind"], "InfiniteCycle")
        self.assertEqual(cyc["cycle_period"], 1)
        self.assertIsNone(cyc["age"])
        self.assertIsNone(cyc["primordial"])

        goe = ba.past_age(6399, [3, 10, 1], limits="l0", max_steps=64)
        self.assertEqual(goe["kind"], "GardenOfEden")
        self.assertEqual(goe["age"], "0")
        self.assertEqual(goe["primordial"], ["3", "10", "1"])

    def test_15_past_age_pids_7303_and_7627_at_1e18(self) -> None:
        r7303 = ba.past_age(7303, [3, 0, 10**18], limits="l0", max_steps=64)
        self.assertEqual(r7303["kind"], "ExactFinite")
        self.assertGreaterEqual(int(r7303["accelerated_steps"]), 333_333_333_333_333_330)

        r7627 = ba.past_age(7627, [4, 10**18, 0], limits="l0", max_steps=64)
        self.assertEqual(r7627["kind"], "ExactFinite")
        self.assertGreaterEqual(int(r7627["accelerated_steps"]), 249_999_999_999_999_990)

    def test_16_past_age_and_predecessors_depth2_pids_415_to_418_and_depth5_unknown(self) -> None:
        # CAN PID 415 (depth=2) at [0,0,0] has InfiniteRay in-degree and is a fixed point (InfiniteCycle age).
        p415 = ba.past_predecessors(415, [0, 0, 0], max_preds=8, limits="canonical")
        self.assertEqual(p415["in_degree_kind"], "InfiniteRay")
        a415 = ba.past_age(415, [0, 0, 0], limits="canonical", max_steps=16)
        self.assertEqual(a415["kind"], "InfiniteCycle")

        with ba.Pool() as pool:
            for pid in (416, 417, 418):
                w = pool.analyze(pid).width
                preds = ba.past_predecessors(pid, [0] * w, max_preds=8, limits="canonical")
                self.assertNotEqual(preds["in_degree_kind"], "Unknown", f"CAN PID {pid} should be exact")

        # Depth == 5 nested CALL must return Unknown cleanly!
        body: tuple[Any, ...] = (((5,), (), ()),)
        for d in range(4, -1, -1):
            body = (ba.Call(((d,), (), ()), body),)
        pid_d5, _ = ba.encode(body, index_to_name=True)
        p_d5 = ba.past_predecessors(pid_d5, [0, 0, 0, 0, 0, 0], max_preds=8, limits="canonical")
        self.assertEqual(p_d5["in_degree_kind"], "Unknown")
        a_d5 = ba.past_age(pid_d5, [0, 0, 0, 0, 0, 0], limits="canonical", max_steps=16)
        self.assertEqual(a_d5["kind"], "Unknown")

    def test_17_hier_backward_basin_prove_path1_stuttering_and_lean4(self) -> None:
        res = ba.hier_backward_basin_prove(21, [2, 1, 3], stop_variable=1, lean4=True)
        self.assertIsNotNone(res)
        self.assertTrue(res["proven"])
        self.assertEqual(res["path"], "StutteringFlatBasin")
        self.assertEqual(res["stop_variable"], 1)
        self.assertEqual(res["width"], 3)
        self.assertGreaterEqual(res["cone_count"], 1)
        self.assertIsNotNone(res["lean4"])
        _audit_zero_axiom_lean4(res["lean4"])
        self.assertIn("theorem hier_basin_never_halts", res["lean4"])

    def test_18_hier_backward_basin_prove_path2_direct_and_unproved_none(self) -> None:
        prog = (
            ((0,), (), (1,)),
            ba.Call(((2,), (3,), ()), (((4,), (), (1,)),)),
            ((0, 1), (), ()),
        )
        pid, _ = ba.encode(prog, index_to_name=True)
        res = ba.hier_backward_basin_prove(pid, [1, 5, 2, 1, 2], stop_variable=1, lean4=True)
        self.assertIsNotNone(res)
        self.assertTrue(res["proven"])
        self.assertEqual(res["path"], "DirectCallPreservingBasin")
        self.assertGreaterEqual(res["cone_count"], 1)
        self.assertIsNotNone(res["lean4"])
        _audit_zero_axiom_lean4(res["lean4"])
        self.assertIn("theorem hier_basin_never_halts", res["lean4"])

        # Already zero stop_variable -> returns None
        self.assertIsNone(ba.hier_backward_basin_prove(pid, [1, 0, 2, 1, 2], stop_variable=1))

    def test_19_render_table_window_mode_age_and_inspect_cell(self) -> None:
        for coord in ("godel", "morton"):
            win = ba.render_table_window("1", "1", 8, 8, coord=coord, mode="age", limits="l0", as_bytes=True)
            self.assertEqual(win["mode"], "age")
            self.assertIs(type(win["codes"]), bytes)
            self.assertIs(type(win["magnitudes"]), bytes)
            self.assertEqual(len(win["codes"]), 64)
            self.assertEqual(len(win["magnitudes"]), 64)
            self.assertEqual(len(win["stats"]["age_counts"]), 5)
            self.assertEqual(sum(win["stats"]["age_counts"]), 64)

        cell = ba.inspect_table_cell(6399, 1, coord="godel", mode="age", limits="l0")
        self.assertEqual(cell["pid"], "6399")
        self.assertEqual(cell["width"], 3)

    # ------------------------------------------------------------------
    # Wave 71: PhaseAtlas + classification + Lean 4 & SMT2 exports
    # ------------------------------------------------------------------

    def test_20_build_phase_atlas_delta_densities_lean4_smt2(self) -> None:
        ops_delta = [((0, 1), (), (2,))]
        atlas = ba.build_phase_atlas(ops_delta, stop_variable=0, limits="l0", lean4=True, smt2=True)
        self.assertIsNotNone(atlas)
        self.assertEqual(atlas["width"], 3)
        self.assertEqual(atlas["stop_variable"], 0)
        self.assertGreaterEqual(atlas["region_count"], 2)
        self.assertEqual(atlas["halt_density"], {"num": "1", "den": "2"})
        self.assertEqual(atlas["cycle_density"], {"num": "1", "den": "2"})
        self.assertEqual(atlas["open_density"], {"num": "0", "den": "1"})
        self.assertTrue(atlas["has_backward_basin"])
        self.assertIsInstance(atlas["lean4"], list)
        self.assertGreaterEqual(len(atlas["lean4"]), 1)
        for src in atlas["lean4"]:
            _audit_zero_axiom_lean4(src)
            self.assertIn("theorem phase_region_never_halts", src)
        self.assertIsInstance(atlas["smt2"], list)
        self.assertGreaterEqual(len(atlas["smt2"]), 1)
        for smt in atlas["smt2"]:
            self.assertIn("(set-logic QF_LIA)", smt)
            self.assertEqual(smt.count("(check-sat)"), 3)

    def test_21_phase_atlas_classify_never_vs_halts_and_growth_modes(self) -> None:
        ops_delta = [((0, 1), (), (2,))]
        c_never = ba.phase_atlas_classify(ops_delta, [7, 3, 1], stop_variable=0, limits="l0")
        self.assertEqual(c_never["phase"], "Periodic")
        self.assertTrue(c_never["proven_never"])

        c_halt = ba.phase_atlas_classify(ops_delta, [3, 7, 1], stop_variable=0, limits="l0")
        self.assertEqual(c_halt["phase"], "Halts")
        self.assertFalse(c_halt["proven_never"])

        ops_lin = [((0,), (), (0, 1))]
        c_div = ba.phase_atlas_classify(ops_lin, [4, 1], stop_variable=0, limits="l0")
        self.assertEqual(c_div["phase"], "Diverges")
        self.assertTrue(c_div["proven_never"])

    def test_22_phase_atlas_unsupported_call_returns_none_and_open(self) -> None:
        # Depth-1 L1 PIDs (e.g. PID 19) gained native PhaseAtlas support in v2.6.0,
        # and depth >= 2 sliceable PIDs (e.g. PID 415) gained HierSinkSlice support in v3.1.0.
        atlas415 = ba.build_phase_atlas(415, stop_variable=0, limits="canonical")
        self.assertIsNotNone(atlas415)
        assert atlas415 is not None
        self.assertTrue(atlas415["all_regions_resolved"])
        cls415 = ba.phase_atlas_classify(415, [1, 1, 1], stop_variable=0, limits="canonical")
        self.assertEqual(cls415["phase"], "Halts")

        # Programs exceeding MAX_PAST_VARS (width > 12) remain unsupported -> None / Open.
        wide_ops = [([0], [], [13])]
        self.assertIsNone(ba.build_phase_atlas(wide_ops, stop_variable=0, limits="l0"))
        cls = ba.phase_atlas_classify(wide_ops, [1] * 14, stop_variable=0, limits="l0")
        self.assertEqual(cls["phase"], "Open")
        self.assertIsNone(cls["region_index"])
        self.assertFalse(cls["proven_never"])

    # ------------------------------------------------------------------
    # Wave 72: DiskStore v5 round-trips (PrimeAtlas, PhaseAtlas, Quotient)
    # ------------------------------------------------------------------

    def test_23_disk_prime_atlas_roundtrip_and_missing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "v230_prime.sqlite"
            self.assertIsNone(ba.load_prime_atlas_disk(db, p0=1, count=200, limits="l0"))
            saved = ba.save_prime_atlas_disk(db, p0=1, count=200, limits="l0")
            self.assertTrue(saved["saved"])
            self.assertGreater(saved["bytes_written"], 0)
            loaded = ba.load_prime_atlas_disk(db, p0=1, count=200, limits="l0")
            self.assertIsNotNone(loaded)
            built = ba.build_prime_atlas(p0=1, count=200, limits="l0")
            self.assertEqual(loaded["entry_count"], built["entry_count"])
            self.assertEqual(loaded["entries"], built["entries"])
            self.assertIsNone(ba.load_prime_atlas_disk(db, p0=1, count=250, limits="l0"))

    def test_24_disk_phase_atlas_roundtrip_and_missing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "v230_phase.sqlite"
            self.assertIsNone(ba.load_phase_atlas_disk(db, 1771, stop_variable=0, limits="l0"))
            built = ba.build_phase_atlas(1771, stop_variable=0, limits="l0")
            self.assertIsNotNone(built)
            saved = ba.save_phase_atlas_disk(db, 1771, stop_variable=0, limits="l0")
            self.assertTrue(saved["saved"])
            self.assertEqual(saved["region_count"], built["region_count"])
            loaded = ba.load_phase_atlas_disk(db, 1771, stop_variable=0, limits="l0")
            self.assertEqual(loaded, built)

    def test_25_disk_quotient_save_and_lookup_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "v230_quot.sqlite"
            self.assertEqual(ba.lookup_quotient_disk(db, "00" * 16), [])
            s7 = ba.save_quotient_disk(db, 7, limits="canonical")
            self.assertTrue(s7["saved"])
            self.assertEqual(len(s7["behavioral_hash"]), 32)
            hits = ba.lookup_quotient_disk(db, s7["behavioral_hash"])
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["pid"], "7")
            self.assertEqual(hits[0]["behavioral_hash"], s7["behavioral_hash"])
            # Second distinct PID stored cleanly in the same DB
            s19 = ba.save_quotient_disk(db, 19, limits="canonical")
            hits19 = ba.lookup_quotient_disk(db, s19["behavioral_hash"])
            self.assertTrue(any(h["pid"] == "19" for h in hits19))

    # ------------------------------------------------------------------
    # Full PyO3 == BLIND_FORCE_CTYPES=1 Parity
    # ------------------------------------------------------------------

    def test_26_pyo3_equals_ctypes_full_v230_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        env_base = dict(os.environ, PYTHONPATH=str(PYTHON_DIR))

        env_pyo3 = dict(env_base)
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V230],
            env=env_pyo3,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        env_ct = dict(env_base)
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        p_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V230],
            env=env_ct,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        d_pyo3 = json.loads(p_pyo3.stdout)
        d_ct = json.loads(p_ct.stdout)
        self.assertEqual(d_pyo3, d_ct, "PyO3 and BLIND_FORCE_CTYPES=1 diverged on v2.3.0 surface!")
        self.assertEqual(d_pyo3["version"], ba.__version__)
        self.assertTrue(d_pyo3["exp2"]["found"])
        self.assertEqual(d_pyo3["age_6399"]["age"], "333333333333333334")
        self.assertTrue(d_pyo3["hier_bb"]["proven"])
        self.assertEqual(d_pyo3["win_age"]["mode"], "age")
        self.assertEqual(len(d_pyo3["win_age"]["stats"]["age_counts"]), 5)


if __name__ == "__main__":
    unittest.main()
