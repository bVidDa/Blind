"""Cross-check inverse classification against forward execution in both bindings."""

import unittest

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode, oracle_evaluate


class PastBoundsTests(unittest.TestCase):
    def test_sink_amount_above_probe_range(self):
        for pid, limits, space, x, y, morton in (
            (4137499, ba.Limits(max_depth=0), "l0", (7, 5, 65), (0, 65, 0), 524290),
            (227649905, None, "canonical", (1, 0, 9, 10, 65), (0, 1, 0, 65, 0), 8589934602),
        ):
            with self.subTest(pid=pid):
                tree = oracle_decode(pid, limits)
                self.assertEqual(oracle_evaluate(tree, x)[0], y)
                r = ba.past_predecessors(pid, y, max_preds=4, limits=limits)
                self.assertEqual(r["in_degree_kind"], "InfiniteRay")
                self.assertIsNone(r["exact_count"])
                self.assertGreaterEqual(len(r["predecessors"]), 2)
                for pred in r["predecessors"]:
                    self.assertEqual(oracle_evaluate(tree, tuple(map(int, pred)))[0], y)
                cell = ba.inspect_table_cell(pid, morton, coord="morton", limits=space)
                self.assertEqual(tuple(map(int, cell["state_in"])), y)
                self.assertEqual(cell["in_degree_kind"], "InfiniteRay")
                window = ba.render_table_window(pid, morton, 1, 1, mode="past", coord="morton", limits=space)
                self.assertEqual(window["codes"], [3])
                self.assertEqual(window["stats"]["past_counts"], [0, 0, 0, 1, 0])

    def test_finite_without_representable_count(self):
        # The program computes (0,0,a+b+c). There are (n+1)(n+2)/2 predecessors.
        l0 = ba.Limits(max_depth=0)
        tree = oracle_decode(38797, l0)
        for n in (10, 2**51, 2**99):
            y = (0, 0, n)
            self.assertEqual(oracle_evaluate(tree, (1, 2, n - 3))[0], y)
            r = ba.past_predecessors(38797, y, max_preds=4, limits=l0)
            self.assertEqual(r["in_degree_kind"], "Finite")
            self.assertEqual(r["exact_count"], 66 if n == 10 else None)
            self.assertTrue(r["truncated"])
