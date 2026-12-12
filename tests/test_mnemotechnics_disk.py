"""Tests for RAM LRU accounting, structural sharing across sublanguages, and SQLite WAL persistence."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

import blind_tipl as ba


class MnemotechnicsAndDiskTests(unittest.TestCase):
    def test_ir_sharing_across_sublanguages(self) -> None:
        with ba.Pool() as pool:
            p_l0 = pool.analyze(343, limits=ba.Limits(max_depth=0))
            p_can = pool.analyze(507)
            self.assertEqual(p_l0.ir_hash, p_can.ir_hash)
            self.assertEqual(p_l0.program_id, p_can.program_id)
            self.assertEqual(pool.analyze(507).program_id, p_can.program_id)
            with self.assertRaisesRegex(ValueError, "instruction limit exceeded"):
                pool.analyze(507, max_instructions=0)

            res1 = p_l0.evaluate((5,), steps=3, stop_variable=0)
            res2 = p_can.evaluate((5,), steps=3, stop_variable=0)
            self.assertEqual(res1, res2)

            stats = pool.stats()
            # Same underlying IR and matrix reused
            self.assertEqual(stats["ir_entries"], 1)
            self.assertGreaterEqual(stats["matrix_hits"], 1)

    def test_program_id_outlives_eviction_after_disk_hit(self) -> None:
        limits = ba.Limits(max_depth=0)
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "handles.sqlite"
            with ba.Pool() as source:
                source.analyze(343, limits=limits)
                source.save(db)
            with ba.Pool(max_ram_bytes=4096) as pool:
                pool.load(db)
                old = pool.analyze(343, limits=limits)
                self.assertEqual(pool.stats()["ir_hits"], 1)
                handle = old.program_id
                expected = old.apply([5], steps=3)
                del old  # Only the integer ID survives.
                self.assertNotEqual(pool.analyze(343).program_id, handle)
                for pid in range(1, 200):
                    pool.analyze(pid)
                before = pool.stats()
                self.assertGreater(before["evictions"], 0)
                nat = pool._nat
                ptr = nat.lib.blind_pool_evaluate_json(
                    pool._ptr, handle, json.dumps(["5"]).encode(), b"3", -1
                )
                values = nat.take_json(ptr)["values"]
                self.assertEqual(tuple(map(int, values)), expected)
                self.assertEqual(pool.stats()["ir_misses"], before["ir_misses"])
                self.assertEqual(pool.analyze(507).program_id, handle)

    def test_program_id_stability_with_immediate_evictions(self) -> None:
        with ba.Pool(max_ram_bytes=1) as pool:
            pids = (7, 415, 1771, 2**65 + 7)
            originals = [pool.analyze(pid) for pid in pids]
            ids = [ap.program_id for ap in originals]
            self.assertEqual(len(set(ids)), len(ids))
            self.assertEqual(pool.stats()["ir_entries"], 0)
            for _ in range(3):
                for pid, original in zip(pids, originals):
                    xs = [1] * original.width
                    expected = original.apply(xs, steps=1)
                    again = pool.analyze(pid)
                    self.assertEqual(again.program_id, original.program_id)
                    self.assertEqual(again.apply(xs, steps=1), expected)

    def test_ram_lru_budget_enforced(self) -> None:
        with ba.Pool(max_ram_bytes=4096) as pool:
            for pid in range(1, 120):
                pool.analyze(pid, limits=ba.Limits(max_depth=0))
            st = pool.stats()
            self.assertGreater(st["evictions"], 0)
            self.assertLessEqual(st["tracked_bytes"], 4096 + 1024)

    def test_sqlite_wal_save_and_cold_reload(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "mnemo.sqlite"
            with ba.Pool() as p1:
                a = p1.analyze(7)
                r1 = a.evaluate((3, 4), steps=2, stop_variable=0)
                b = p1.analyze(1771, limits=ba.Limits(max_depth=0))
                r2 = b.evaluate((17, 5, 2, 1)[: b.width], steps=30, stop_variable=0)
                saved = p1.save(db_path)
                self.assertGreaterEqual(saved["written"], 2)

            # Cold second pool loads disk cache and gets identical results
            with ba.Pool() as p2:
                loaded = p2.load(db_path)
                self.assertGreaterEqual(loaded["loaded"], 2)
                st = p2.stats()
                self.assertGreaterEqual(st["disk_loads"], 1)

                a2 = p2.analyze(7)
                self.assertEqual(a2.evaluate((3, 4), steps=2, stop_variable=0), r1)
                b2 = p2.analyze(1771, limits=ba.Limits(max_depth=0))
                self.assertEqual(b2.evaluate((17, 5, 2, 1)[: b2.width], steps=30, stop_variable=0), r2)

    def test_one_shot_incremental_saves_report_total_payload(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, ba.Pool() as pool:
            db = Path(tmp) / "delta.sqlite"
            pool.analyze(7).apply((1, 1), 2)
            first = pool.save_disk(db)
            pool.analyze(19).apply((1, 1), 2)
            second = pool.save_disk(db)
            unchanged = pool.save_disk(db)
            self.assertGreater(first["disk_payload_bytes"], 0)
            self.assertGreater(second["written"], 0)
            self.assertGreater(second["disk_payload_bytes"], first["disk_payload_bytes"])
            self.assertEqual(unchanged["written"], 0)
            self.assertEqual(second["disk_payload_bytes"], unchanged["disk_payload_bytes"])

    def test_load_selected_disk_and_full_sync_roundtrip(self) -> None:
        l0 = ba.Limits(max_depth=0)
        can = ba.Limits()
        hier_pid, _ = ba.encode(
            (ba.Call(((3,), (), (4,)), (((1,), (), (2,)), ((2,), (), (1,)))), ((1,), (), (3,))),
            limits=can,
        )
        targets = [
            (7, can, (3, 4), 10, 0),
            (1771, l0, (1, 3, 100), 50, 2),
            (hier_pid, can, (2, 1, 1, 1), 15, 0),
        ]
        unrelated = [
            (415, can),
            (2402, l0),
            (2420, l0),
        ]
        expected = []

        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "selective_full.sqlite"
            with ba.Pool() as p1:
                for pid, lim, init, steps, sv in targets:
                    res = p1.analyze(pid, limits=lim).evaluate(init, steps=steps, stop_variable=sv)
                    expected.append((pid, lim, init, steps, sv, res))
                for pid, lim in unrelated:
                    ir = p1.analyze(pid, limits=lim)
                    ir.evaluate((1,) * ir.width, steps=5, stop_variable=0)

                saved = p1.save_disk(db_path, full_sync=True)
                self.assertEqual(saved["sync_mode"], "full")
                self.assertGreaterEqual(saved["written"], 6)
                # Immediate repeat incremental full_sync writes 0 rows.
                self.assertEqual(p1.save(db_path, full_sync=True)["written"], 0)

            with ba.Pool() as p2:
                sel = p2.load_selected_disk(db_path, [(pid, lim) for pid, lim, *_ in targets])
                self.assertEqual(sel["requested_pids"], len(targets))
                self.assertEqual(sel["matched_pids"], len(targets))
                self.assertGreaterEqual(sel["entries_loaded"], 1)

                for pid, lim, init, steps, sv, exp in expected:
                    got = p2.analyze(pid, limits=lim).evaluate(init, steps=steps, stop_variable=sv)
                    self.assertEqual(got, exp)

                st = p2.stats()
                self.assertEqual(st["ir_misses"], 0)
                self.assertEqual(st["matrix_misses"], 0)
                self.assertEqual(st["support_misses"], 0)
                self.assertEqual(st["summary_misses"], 0)

                # Unrelated PIDs were NOT hydrated by load_selected_disk.
                p2.analyze(415, limits=can)
                self.assertEqual(p2.stats()["ir_misses"], 1)

            # Verify attach_disk + flush_disk(full_sync=True) roundtrip as well.
            db_attach = Path(tmp) / "attach_full.sqlite"
            with ba.Pool() as p3:
                self.assertEqual(p3.attach_disk(db_attach), 0)
                r_att = p3.analyze(7).evaluate((3, 4), steps=2, stop_variable=0)
                self.assertGreater(p3.flush_disk(full_sync=True), 0)
                self.assertEqual(p3.flush_disk(full_sync=True), 0)
            with ba.Pool() as p4:
                self.assertGreater(p4.load_selected_disk(db_attach, [7])["matched_pids"], 0)
                self.assertEqual(p4.analyze(7).evaluate((3, 4), steps=2, stop_variable=0), r_att)
                self.assertEqual(p4.stats()["ir_misses"], 0)


if __name__ == "__main__":
    unittest.main()
