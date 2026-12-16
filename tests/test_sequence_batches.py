"""The batch contract is ordered, independent scalar synthesis for every prefix."""

from concurrent.futures import ThreadPoolExecutor
import unittest

from blind_tipl import synthesize_sequence, synthesize_sequences

FIB = (1, 1, 2, 3, 5, 8, 13, 21)
LUCAS = (2, 1, 3, 4, 7, 11, 18, 29)
CLASSICAL_PREFIXES = (
    (0, 1, 1, 2, 3, 5, 8, 13, 21, 34),
    (0, 1, 2, 5, 12, 29, 70, 169, 408, 985),
    (0, 1, 1, 3, 5, 11, 21, 43, 85, 171),
    (0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81),
    (1, 2, 4, 8, 16, 32, 64, 128),
    (0, 1, 3, 6, 10, 15, 21, 28, 36, 45),
    (0, 1, 4, 9, 16, 25, 36, 49, 64, 81),
    (1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16),
)


class SequenceBatchTests(unittest.TestCase):
    def test_complete_descriptors_across_budgets_and_evictions(self):
        big = tuple(x * (2**137 + 1) for x in LUCAS)
        rows = [FIB, LUCAS, big, (), (1, 2), *CLASSICAL_PREFIXES, FIB, big]
        expected = [synthesize_sequence(row) for row in rows]
        self.assertEqual(expected[0]["pid"], expected[1]["pid"])
        self.assertNotEqual(expected[0]["initial_state"], expected[1]["initial_state"])
        self.assertIsNotNone(expected[2])
        self.assertIsNone(expected[3])
        self.assertEqual(synthesize_sequences([]), [])
        self.assertEqual(synthesize_sequences([FIB]), expected[:1])
        for cap in (0, 1, 1024, 8192):
            with self.subTest(cap=cap):
                got = synthesize_sequences((iter(row) for row in rows), max_cache_bytes=cap)
                self.assertEqual(got, expected)
                got[0]["initial_state"].clear()
                self.assertEqual(got[-2], expected[0])

    def test_limits_are_independent_across_calls_and_threads(self):
        rows = [FIB, LUCAS, FIB + (34,), LUCAS + (47,)]
        options = [{}, {"max_order": 1}, {"max_ops": 1}, {"max_order": 2, "max_ops": 12}]
        expected = [[synthesize_sequence(r, **kw) for r in rows] for kw in options]
        self.assertNotEqual(expected[0], expected[1])
        self.assertNotEqual(expected[0], expected[2])
        with ThreadPoolExecutor(max_workers=4) as pool:
            jobs = [pool.submit(synthesize_sequences, rows, **kw) for kw in options * 3]
            self.assertEqual([job.result() for job in jobs], expected * 3)

    def test_invalid_inputs_and_recovery(self):
        for bad, error in ((True, TypeError), (1.5, TypeError), (-1, ValueError)):
            with self.subTest(term=bad), self.assertRaises(error):
                synthesize_sequences([FIB, (1, 2, bad), LUCAS])
        for key in ("max_order", "max_ops", "max_cache_bytes"):
            for bad, error in ((True, TypeError), (-1, ValueError)):
                with self.subTest(key=key, bad=bad), self.assertRaises(error):
                    synthesize_sequences([FIB], **{key: bad})
        for key in ("max_order", "max_ops"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                synthesize_sequences([FIB], **{key: 0})
        for key, limit in (("max_order", 2**32), ("max_ops", 2**63)):
            with self.subTest(key=key), self.assertRaises(OverflowError):
                synthesize_sequences([FIB], **{key: limit})
        self.assertEqual(synthesize_sequences([FIB, LUCAS]), [synthesize_sequence(r) for r in (FIB, LUCAS)])
