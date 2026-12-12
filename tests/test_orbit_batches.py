"""An orbit batch preserves the existing Python quotient and exact Fraction results."""

from fractions import Fraction
import unittest
from unittest.mock import patch

from blind_tipl import Limits, Pool, SequenceAtlas


class OrbitBatchTests(unittest.TestCase):
    def assert_same(self, atlas, seed, prefixes, k=5, var=0, *, require_batch=False):
        expected = [atlas.query_orbit(seed, var_index=var, prefix=p, max_results=k)
                    for p in prefixes]
        with patch.object(atlas, "query_orbit", wraps=atlas.query_orbit) as query:
            got = atlas.query_orbit_batch(seed, prefixes, var_index=var, max_results=k)
            if require_batch:
                query.assert_not_called()
        self.assertEqual(got, expected)

    def test_native_order_totals_duplicates_and_predictions(self):
        for limits in (Limits(), Limits(max_depth=0), Limits(max_deltas=0)):
            with self.subTest(limits=limits), Pool(max_ram_bytes=32768) as pool:
                atlas = SequenceAtlas(limits)
                atlas.index_range(pool, count=200)
                atlas.index_range(pool, count=50)
                prefixes = [(), (0,), (1,), (1, 1), (2,), (1, 2), (99,), (), (0, 0, 0)]
                for seed, var in [((1, 1), 0), ((), 0), ((2**64 - 1, 2), 1), ((3,), 10)]:
                    self.assert_same(atlas, seed, prefixes, var=var, require_batch=True)
                self.assert_same(atlas, (), prefixes * 4, k=1, require_batch=True)
                self.assert_same(atlas, (1,), [()] * 33, k=2)

    def test_exact_fallback_and_empty_requests(self):
        atlas = SequenceAtlas()
        self.assert_same(atlas, (1,), [])
        self.assert_same(atlas, (1,), [(), (1,)])
        with Pool() as pool:
            atlas.index_range(pool, count=100)
            for k in [0, -1, 33, 1000]:
                self.assert_same(atlas, (1,), [(), (2,)], k=k)
            self.assert_same(atlas, (), [()])
            self.assert_same(atlas, (1 << 140,), [(), (1 << 140,)])
            self.assert_same(atlas, (), [(-1,), ()])
            atlas.index_pid(pool, 2**135 + 1)
            self.assert_same(atlas, (), [(), (0,), (1,)])
        self.assert_same(atlas, (1,), [(), (0,)])

    def test_external_fractions_and_partial_transfer(self):
        with Pool() as pool:
            atlas = SequenceAtlas()
            atlas.index_range(pool, count=200)
            self.assertGreater(atlas.cluster_count, 64)
            last = atlas.clusters[-1]
            original = last.weight
            last.weight = Fraction(1, 3)
            self.assert_same(atlas, (), [(), (0,)])
            last.weight = original
            self.assert_same(atlas, (), [(), (0,)], k=True, var=False, require_batch=True)

    def test_pool_local_ids_and_step_failures(self):
        with Pool(max_value_bits=8) as a, Pool(max_value_bits=64) as b:
            atlas = SequenceAtlas()
            atlas.index_range(a, count=100)
            atlas.index_range(b, start=101, count=100)
            self.assert_same(atlas, (255, 255), [(), (255,), (0,), (510,), (0, 0)])
