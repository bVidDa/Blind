"""Unit tests for `blind-cone` exact homogeneous cone & delta-path sign resolver."""

from __future__ import annotations

import os
import unittest

import blind_tipl as bt


@unittest.skipIf(
    os.environ.get("BLIND_FORCE_CTYPES") == "1" or not hasattr(bt, "resolve_delta_sign"),
    "blind-cone bindings require PyO3 _core",
)
class TestBlindCone(unittest.TestCase):
    def test_stateless_forced_and_unforced(self) -> None:
        # 2D slope interval: x0 > 2*x1 => 3*x0 - 5*x1 > 0
        self.assertEqual(bt.resolve_delta_sign((3, -5), (((1, -2), 3),)), 3)
        self.assertEqual(bt.resolve_delta_sign((3, -6), (((1, -2), 2),)), 2)
        self.assertIsNone(bt.resolve_delta_sign((4, -1), (((1, -1), 1), ((2, -1), 1), ((3, -1), 1))))
        # 3D transitivity: x0 > x1 and x1 > x2 => x0 > x2
        p3 = (((1, -1, 0), 3), ((0, 1, -1), 3))
        self.assertEqual(bt.resolve_delta_sign((1, 0, -1), p3), 3)
        self.assertEqual(bt.query_sign_possibilities((1, 0, -1), p3, False), (False, False, True))
        # EQ reduction 3D -> 2D: x0 = x1 + x2 and x1 > 2*x2 => x0 > 3*x2
        peq = (((1, -1, -1), 2), ((0, 1, -2), 3))
        self.assertEqual(bt.resolve_delta_sign((1, 0, -3), peq, False), 3)

    def test_infeasible_boundary_and_disconnected(self) -> None:
        bad = (((1, -1), 3), ((1, -1), 1))
        self.assertFalse(bt.path_is_feasible(2, bad))
        self.assertEqual(bt.resolve_delta_sign((2, -1), bad, False), 0)
        self.assertEqual(bt.query_sign_possibilities((2, -1), bad, False), (False, False, False))

        # Disconnected infeasible component caught when assume_path_feasible=False
        disc = (((1, -1, 0, 0), 3), ((1, -1, 0, 0), 1))
        self.assertEqual(bt.resolve_delta_sign((0, 0, 1, -1), disc, False), 0)
        self.assertIsNone(bt.resolve_delta_sign((0, 0, 1, -1), disc, True))

    def test_stateful_path_cone_split_ternary(self) -> None:
        base = bt.PathCone.positive_orthant(4).intersect_path(
            (((1, -1, 0, 0), 3), ((0, 1, -1, 0), 3), ((0, 0, 1, -1), 3))
        )
        self.assertFalse(base.is_empty)
        self.assertEqual(base.query_sign((1, 0, 0, -1)), (False, False, True))
        cut = (1, -2, 1, 0)
        lt, eq, gt = base.split_ternary(cut)
        self.assertFalse(lt.is_empty)
        self.assertFalse(eq.is_empty)
        self.assertFalse(gt.is_empty)
        self.assertEqual(lt.query_sign(cut), (True, False, False))
        self.assertEqual(eq.query_sign(cut), (False, True, False))
        self.assertEqual(gt.query_sign(cut), (False, False, True))
        self.assertIsNotNone(eq.rays())

    def test_batch_api(self) -> None:
        queries = [
            ((3, -5), (((1, -2), 3),)),
            ((3, -6), (((1, -2), 2),)),
            ((1, 0, -1), (((1, -1, 0), 3), ((0, 1, -1), 3))),
            ((1, -2, 1), (((1, -1, 0), 3), ((0, 1, -1), 3), ((-1, 0, 1), 3))),
        ]
        res, elapsed_ns = bt.resolve_delta_sign_batch(queries, False)
        self.assertEqual(res, [3, 2, 3, 0])
        self.assertGreaterEqual(elapsed_ns, 0)


if __name__ == "__main__":
    unittest.main()
