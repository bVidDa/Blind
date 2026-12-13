"""Inverse synthesis must preserve every report field across both backends (depths 1, 2, and 3)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

import blind_tipl as ba  # noqa: E402


class PrimeBatchTests(unittest.TestCase):
    def test_hiding_a_suffix_preserves_the_single_prime(self) -> None:
        queries = [
            [([5, 2, 9], [3, 0, 9])],
            [([5, 2, 9], [3, None, 9])],
            [([5, 2, 9], [3, None, None])],
            [([5, 2, 9], [3, None, 8])],
        ]
        opts = dict(p0=2, count=1, max_compose_depth=1)
        batch = ba.inverse_search_primes_batch(queries, **opts)
        self.assertEqual(batch, [ba.inverse_search_primes(q, **opts) for q in queries])
        self.assertEqual([r["pid"] for r in batch], ["2", "2", "2", None])
        self.assertEqual([r["verified_pairs"] for r in batch], [1, 1, 1, 0])

    def test_batch_is_independent_and_ordered(self) -> None:
        direct = [([5, 2], [3, 0]), ([2, 5], [0, 3]), ([4, 4], [0, 0])]
        compose = [([a, b], [max(0, b - a), 0]) for a, b in [(2, 5), (7, 3), (4, 4), (0, 6), (9, 0)]]
        queries = [direct, [], [([0], [1])], [([1], [1])], compose, [([2], [1, 0])], direct]
        for depth in (1, 2):
            expected = [ba.inverse_search_primes(q, count=2000, max_compose_depth=depth) for q in queries]
            results = ba.inverse_search_primes_batch(
                (iter(q) for q in queries), p0="1", count=2000, max_compose_depth=depth,
            )
            self.assertEqual(results, expected)
            self.assertEqual(results[0]["pid"], "2")
            self.assertEqual(results[3]["kind"], "Identity")
            self.assertEqual(results[4]["kind"], "Composition2" if depth == 2 else "None")
            if depth == 2:
                self.assertTrue(results[4]["found"])
                self.assertGreater(results[4]["candidates_checked"], 0)

    def test_batch_supports_v210_mitm_depth3(self) -> None:
        l0 = ba.Limits(max_depth=0)
        inputs = [
            (1, 1, 10),
            (2, 1, 12),
            (1, 2, 15),
            (2, 2, 18),
            (3, 1, 14),
            (2, 3, 12),
            (2, 3, 7),
            (5, 4, 7),
            (0, 4, 15),
        ]
        with ba.Pool() as pool:
            p = pool.analyze(1771, limits=l0)
            comp3 = [(list(x), list(p.apply(x, steps=3))) for x in inputs]
        direct = [([5, 2], [3, 0]), ([2, 5], [0, 3])]
        batch = ba.inverse_search_primes_batch([direct, comp3], p0=1, count=10_000, max_compose_depth=3)
        single = [ba.inverse_search_primes(q, p0=1, count=10_000, max_compose_depth=3) for q in (direct, comp3)]
        self.assertEqual(batch, single)
        self.assertTrue(batch[1]["found"])
        self.assertEqual(batch[1]["kind"], "Composition3")
        self.assertEqual(len(batch[1]["factor_pids"]), 3)

    def test_range_and_language_are_per_call(self) -> None:
        queries = [[([4, 2], [2, 0])], [([3, 0], [0, 0])]]
        for start, count, limits in [(1, 0, "l0"), (1, 100, "d0"), (11, 100, "full"), (1, 100, "l0")]:
            result = ba.inverse_search_primes_batch(queries, start, count, limits)
            self.assertEqual(result, [ba.inverse_search_primes(q, start, count, limits) for q in queries])

    def test_empty_batch_and_invalid_queries(self) -> None:
        self.assertEqual(ba.inverse_search_primes_batch([]), [])
        with self.assertRaisesRegex(ValueError, "exceeds u128"):
            ba.inverse_search_primes_batch([], p0=2**128 - 1, count=2)
        with self.assertRaisesRegex(ValueError, "unknown limits"):
            ba.inverse_search_primes_batch([], limits="typo")
        with self.assertRaises(ValueError):
            ba.inverse_search_primes_batch([[], [([1],)]])
        for bad in (-1, 2**64):
            with self.assertRaises((ValueError, OverflowError)):
                ba.inverse_search_primes_batch([[], [([bad], [1])]])


if __name__ == "__main__":
    unittest.main()
