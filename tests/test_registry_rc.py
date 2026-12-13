"""C program ID lifetimes under eviction and ctypes ownership regressions."""

import copy
import ctypes
import gc
import sqlite3
import sys
import tempfile
import unittest
import weakref
from pathlib import Path
from unittest.mock import patch

from blind_tipl import Limits, Pool, _bridge
from blind_tipl._native import BlindProgramMetaC, get_native


class RegistryTests(unittest.TestCase):
    def test_many_aliases_respect_budget_on_insert_and_sqlite_reload(self):
        budget = 65536
        with tempfile.TemporaryDirectory() as tmp:
            for capacity in (budget, 6500000):
                db = str(Path(tmp) / f"{capacity}.sqlite")
                with Pool(max_ram_bytes=capacity) as pool:
                    for depth in range(1, 10001):
                        pool.analyze(1, limits=Limits(max_depth=depth))
                    pool.shrink_to_fit()
                    tracked = pool.stats()["tracked_bytes"]
                    self.assertLessEqual(tracked, capacity)
                    pool.save_disk(db)
                conn = sqlite3.connect(db)
                try:
                    count, hashes = conn.execute("SELECT count(*), sum(length(ir_hash)) FROM pid_index").fetchone()
                finally:
                    conn.close()
                self.assertGreater(count, 0)
                self.assertLessEqual(hashes, tracked)
                if capacity > budget:
                    self.assertEqual(count, 10000)
                with Pool(max_ram_bytes=budget) as restored:
                    loaded = restored.load(db)["loaded"]
                    self.assertGreater(loaded, 0)
                    self.assertLessEqual(restored.stats()["tracked_bytes"], budget)
                    if capacity > budget:
                        self.assertLess(loaded, count)
                    self.assertEqual(restored.analyze(1, limits=Limits(max_depth=10001)).apply((9,)), (0,))
                    self.assertLessEqual(restored.stats()["tracked_bytes"], budget)

    def test_legacy_c_ids_survive_eviction_and_compaction(self):
        native = get_native()
        lib = native.lib
        pool = lib.blind_pool_new(1, 0)
        self.assertTrue(pool)
        self.addCleanup(lib.blind_pool_free, pool)
        meta = BlindProgramMetaC()
        self.assertEqual(lib.blind_pool_analyze_u64(pool, 1, 0, -1, -1, -1, -1, ctypes.byref(meta)), 0)
        first = meta.program_id
        second = native.take_json(lib.blind_pool_analyze(pool, b"2", None, -1))["program_id"]
        for pid in range(3, 1030):
            self.assertEqual(lib.blind_pool_analyze_u64(pool, pid, 0, -1, -1, -1, -1, ctypes.byref(meta)), 0)
        for compact in (False, True):
            if compact:
                self.assertEqual(lib.blind_pool_shrink_to_fit(pool), 0)
            for handle, inputs, expected in ((first, b'["1"]', ["0"]), (second, b'["5","2"]', ["3", "0"])):
                response = lib.blind_pool_evaluate_json(pool, handle, inputs, b"1", -1)
                self.assertEqual(native.take_json(response)["values"], expected)

    def test_ctypes_copy_keeps_its_own_reference(self):
        for pid in (1, 2**65 + 7):
            for drop_copy in (True, False):
                with self.subTest(pid=pid, drop_copy=drop_copy), _bridge.Pool(max_ram_bytes=1) as pool:
                    original = pool.analyze(pid)
                    inputs = (1,) * original.width
                    expected = original.apply(inputs)
                    clone = copy.copy(original)
                    self.assertIsNot(original, clone)
                    if drop_copy:
                        del clone
                    else:
                        del original
                    gc.collect()
                    pool.analyze(2)
                    pool.shrink_to_fit()
                    self.assertEqual((original if drop_copy else clone).apply(inputs), expected)

    def test_cached_handle_can_outlive_its_pool(self):
        with patch.object(sys, "unraisablehook") as hook:
            pool = _bridge.Pool()
            ref = weakref.ref(pool)
            handle = pool._analyze_for_cache(1, max_instructions=None)
            del pool
            gc.collect()
            self.assertIsNone(ref())
            del handle
            gc.collect()
            hook.assert_not_called()
