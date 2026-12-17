"""Parity, buffer-protocol, BigInt, and exception tests for PyO3 (`_core`) vs `ctypes` (`_native`)."""

from __future__ import annotations

import ctypes
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from weakref import WeakKeyDictionary

import numpy as np

import blind_tipl as ba
from blind_tipl import _bridge

REPO_ROOT = Path(__file__).resolve().parents[1]


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


class PyBridgeParityTests(unittest.TestCase):
    def test_default_selects_core_and_force_ctypes_falls_back(self) -> None:
        if os.environ.get("BLIND_FORCE_CTYPES") != "1":
            self.assertEqual(ba.Pool.__module__, "blind_tipl._core")
            self.assertEqual(ba.AnalyzedProgram.__module__, "blind_tipl._core")
            self.assertEqual(ba.Limits.__module__, "blind_tipl._core")
        elif _skip_dup_ctypes_parity():
            self.assertEqual(ba.Pool.__module__, "blind_tipl._bridge")
            r = ba.Pool().analyze(7).evaluate((3, 4), 2, 0)
            self.assertEqual(list(r.values), [0, 7])
            self.assertEqual(r.steps, 1)
            self.assertEqual((r.first_zero.kind, r.first_zero.step, r.terminated), ("found", 1, True))
            return

        env = os.environ.copy()
        env["BLIND_FORCE_CTYPES"] = "1"
        env["PYTHONPATH"] = str(REPO_ROOT / "python")
        out = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-c",
                "import json, blind_tipl as ba; p = ba.Pool(); "
                "r = p.analyze(7).evaluate((3, 4), 2, 0); "
                "print(json.dumps([ba.Pool.__module__, list(r.values), r.steps, r.first_zero.kind, r.first_zero.step, r.terminated]))",
            ],
            env=env,
            text=True,
        )
        mod, vals, steps, kind, step, term = json.loads(out)
        self.assertEqual(mod, "blind_tipl._bridge")
        self.assertEqual(vals, [0, 7])
        self.assertEqual(steps, 1)
        self.assertEqual((kind, step, term), ("found", 1, True))

    def test_exception_hierarchy_budget_and_decode_errors(self) -> None:
        self.assertTrue(issubclass(ba.BlindError, ValueError))
        self.assertTrue(issubclass(ba.BudgetError, ba.BlindError))
        self.assertTrue(issubclass(ba.DecodeError, ba.BlindError))

        with self.assertRaises(ba.DecodeError):
            ba.decode(10**9, limits=ba.Limits(max_variables=1), max_instructions=100)

        double_tree = (((0,), (), (1, 2)), ((1,), (), (0,)), ((2,), (), (0,)))
        pid, order = ba.encode(double_tree)
        with ba.Pool(max_value_bits=32) as pool:
            prog = pool.analyze(pid)
            x0 = [0] * prog.width
            x0[order[0]] = 1
            with self.assertRaises(ba.BudgetError):
                prog.evaluate(x0, steps=64)
            with self.assertRaises(ValueError):
                prog.apply(x0, steps=64)

    def test_codec_census_and_synthesis_parity_with_ctypes(self) -> None:
        # Compare active module against explicit _bridge (ctypes) module.
        l0 = ba.Limits(max_depth=0)
        b_l0 = _bridge.Limits(max_depth=0)

        for pid in (1, 7, 19, 415, 11151, 245319, 5633207, (1 << 70) + 17):
            self.assertEqual(ba.decode(pid), _bridge.decode(pid))
            tree = ba.decode(pid)
            self.assertEqual(ba.encode(tree), _bridge.encode(tree))
            self.assertEqual(ba.encode(tree, index_to_name=True), _bridge.encode(tree, index_to_name=True))

        self.assertEqual(ba.translate(343, source=l0), _bridge.translate(343, source=b_l0))
        self.assertEqual(ba.translate(507, target=l0), _bridge.translate(507, target=b_l0))

        c_core = ba.census(start=1, count=120, limits=l0, samples=3, threads=2, quotient=True)
        c_ct = _bridge.census(start=1, count=120, limits=b_l0, samples=3, threads=2, quotient=True)
        for k in ("start", "count", "total_decoded", "decode_errors", "classes", "quotient"):
            self.assertEqual(c_core[k], c_ct[k])

        mat = [[1, 1], [1, 0]]
        self.assertEqual(ba.synthesize_matrix(mat, canonical=True)["pid"], _bridge.synthesize_matrix(mat, canonical=True)["pid"])
        self.assertEqual(
            ba.synthesize_signed_matrix([[1, -1], [-1, 1]], canonical=True)["pid"],
            _bridge.synthesize_signed_matrix([[1, -1], [-1, 1]], canonical=True)["pid"],
        )
        self.assertEqual(ba.leaf_matrix_info(7, resynth=True), _bridge.leaf_matrix(7, resynth=True))
        expr = "lm(width=2) { if v0 ? [[0,1],[1,1]] : [[0,0],[0,0]] }"
        self.assertEqual(ba.synthesize_leaf_matrix(expr), _bridge.synthesize_leaf_matrix(expr))

    def test_batch_apply_sequences_memoryview_numpy_and_bigint(self) -> None:
        with ba.Pool(max_value_bits=1 << 20) as pool:
            # WeakKeyDictionary compatibility (used by blind_tipl.compiler.programs)
            wk: WeakKeyDictionary = WeakKeyDictionary()
            wk[pool] = "ok"
            self.assertEqual(wk[pool], "ok")

            p7 = pool.analyze(7)
            states_list = [(3, 4), (0, 5), (10, 1), (7, 2)]
            expected = [(0, 7), (0, 5), (0, 11), (0, 9)]
            self.assertEqual(p7.batch_apply(states_list, steps=1), expected)
            self.assertEqual(ba.batch_apply(p7, states_list, steps=1), expected)
            self.assertEqual(p7.apply_batch(states_list, steps=[1, 0, 2, 1]), expected)

            # 2D NumPy uint64 buffer and 2D memoryview('Q')
            arr = np.array(states_list, dtype=np.uint64)
            self.assertEqual(p7.batch_apply(arr, steps=1), expected)
            mv = memoryview(arr)
            self.assertEqual(p7.batch_apply(mv, steps=1), expected)
            self.assertEqual(ba.batch_apply(p7, mv, steps=[1, 1, 1, 1]), expected)

            # Non-contiguous slice memoryview
            arr2 = np.array([(3, 4), (99, 99), (10, 1)], dtype=np.uint64)
            self.assertEqual(p7.batch_apply(memoryview(arr2)[::2], steps=1), [(0, 7), (0, 11)])

            # Empty 2D buffer
            empty_arr = np.zeros((0, 2), dtype=np.uint64)
            self.assertEqual(p7.batch_apply(empty_arr, steps=1), [])

            # ctypes 2D u64 buffer
            c_arr = (ctypes.c_uint64 * 2 * 2)((3, 4), (10, 1))
            self.assertEqual(p7.batch_apply(memoryview(c_arr), steps=1), [(0, 7), (0, 11)])

            # Reject wrong dtype / wrong shape
            with self.assertRaises(TypeError):
                p7.batch_apply(np.array(states_list, dtype=np.int64), steps=1)
            with self.assertRaises(ValueError):
                p7.batch_apply(np.zeros((2, 3), dtype=np.uint64), steps=1)
            with self.assertRaises(ValueError):
                p7.batch_apply(np.zeros((4,), dtype=np.uint64), steps=1)

            # BigInt inputs & >2^64 horizons in apply/evaluate/batch_apply
            big_x = (1 << 90) + 5
            res_big = p7.evaluate((big_x, 3), steps=(1 << 80) + 1, stop_variable=0)
            self.assertEqual(res_big.values, (0, big_x + 3))
            self.assertEqual(res_big.steps, 1)
            self.assertEqual(res_big.first_zero, ba.StopResult("found", 1))
            self.assertTrue(res_big.terminated)
            self.assertEqual(
                p7.batch_apply([(big_x, 3), (4, 5)], steps=(1 << 80) + 1),
                [(0, big_x + 3), (0, 9)],
            )

    def test_pool_disk_lifecycle_and_closed_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "parity.sqlite"
            with ba.Pool() as p1:
                ap = p1.analyze(7)
                self.assertEqual(ap.first_zero_until((3, 4), 2, 0), ba.StopResult("found", 1))
                saved = p1.save_disk(db, full_sync=True)
                self.assertEqual(saved["sync_mode"], "full")
                self.assertGreater(saved["written"], 0)
            self.assertIsNone(p1._ptr)
            with self.assertRaises(RuntimeError):
                p1.stats()
            with self.assertRaises(RuntimeError):
                ap.apply((3, 4))

            with ba.Pool() as p2:
                sel = p2.load_selected_disk(db, [7])
                self.assertEqual(sel["matched_pids"], 1)
                self.assertEqual(p2.analyze(7).apply((3, 4), 2), (0, 7))
                self.assertEqual(p2.stats()["ir_misses"], 0)


if __name__ == "__main__":
    unittest.main()
