"""Differential tests for immutable `pid-tree-v1`: Rust FFI vs pure-Python oracle."""

from __future__ import annotations

import random
import unittest

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode


class CodecDifferentialTests(unittest.TestCase):
    def test_format_spec_vectors(self) -> None:
        def r(i):
            return ((i,), (), ())

        def c(i, body):
            return ba.Call(r(i), body)

        vectors = {
            1: (r(0),),
            19: (c(0, (r(1),)),),
            415: (c(0, (c(1, (r(2),)),)),),
            11151: (c(0, (r(1),)), r(2)),
            245319: (c(0, (c(1, (r(2),)), r(3))),),
            5633207: (c(0, (c(1, (r(2),)),)), r(3)),
        }
        for pid, expected in vectors.items():
            decoded = ba.decode(pid)
            self.assertEqual(decoded, expected)
            self.assertEqual(oracle_decode(pid), expected)
            reencoded, _ = ba.encode(decoded)
            self.assertEqual(reencoded, pid)

        self.assertEqual(ba.translate(343, source=ba.Limits(max_depth=0)), 507)
        self.assertEqual(ba.translate(507, target=ba.Limits(max_depth=0)), 343)

    def test_differential_random_and_small_pids(self) -> None:
        rng = random.Random(20261205)
        spaces = [
            ba.Limits(),
            ba.Limits(max_depth=0),
            ba.Limits(max_deltas=0),
            ba.Limits(max_depth=1, max_children=1, max_deltas=0, max_variables=4),
            ba.Limits(max_depth=2, max_deltas=2, max_variables=5, max_children=2),
        ]
        checked = 0
        for lim in spaces:
            pids = list(range(1, 80)) + [rng.randint(100, 10**18) for _ in range(40)]
            for pid in pids:
                rust_tree = ba.decode(pid, limits=lim)
                py_tree = oracle_decode(pid, limits=lim)
                self.assertEqual(rust_tree, py_tree, f"mismatch pid={pid} limits={lim}")
                re_pid, _ = ba.encode(rust_tree, limits=lim)
                self.assertEqual(re_pid, pid)
                if lim != ba.Limits():
                    can = ba.translate(pid, source=lim)
                    self.assertEqual(ba.decode(can), rust_tree)
                    back = ba.translate(can, target=lim)
                    self.assertEqual(back, pid)
                checked += 1
        self.assertGreaterEqual(checked, 500)

    def test_instruction_budget_on_cold_and_cached_analysis(self) -> None:
        # Count each CALL header and body, excluding explicit and implicit returns.
        for pid, size in [(7, 1), (293, 2), (415, 3), (11151, 3), (5633207, 4)]:
            with self.subTest(pid=pid), ba.Pool() as pool:
                for _ in range(2):
                    with self.assertRaisesRegex(ValueError, "instruction limit exceeded"):
                        pool.analyze(pid, max_instructions=size - 1)
                    pool.analyze(pid, max_instructions=size)

    def test_v1_materialization_guard(self) -> None:
        v1 = ba.Limits(max_variables=1)
        self.assertEqual(len(ba.decode(12, limits=v1)), 12)
        with self.assertRaises(ValueError):
            ba.decode(10**9, limits=v1, max_instructions=100)


if __name__ == "__main__":
    unittest.main()
