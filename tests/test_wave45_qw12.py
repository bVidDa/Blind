"""Wave 45 QW1 (Ehrhart 2.0 d=9..12) + QW2 (k=5..8 fast synthesis & mode='edge_dd_v2') tests."""

from __future__ import annotations

from fractions import Fraction
import unittest

import blind_tipl as ba
from blind_tipl import Limits


def _order_chain_ops(dim: int) -> tuple:
    return tuple(((i, i + 1), (), (dim,)) for i in range(dim - 1))


def _build_relu_tipl(variant: str, k: int) -> tuple[tuple, int]:
    if variant == "fanin":
        sink, aux = 2 * k, 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(((i,), (k + i,), (sink,)) for i in range(k))
        return ops, 2 * k + 2
    if variant == "cascade":
        aux = 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(
            ((i,), (k + 1 + i,), (i + 1,)) for i in range(k - 1, -1, -1)
        )
        return ops, 2 * k + 2
    ops = tuple(((2 * i,), (2 * i + 1,), (2 * k,)) for i in range(k))
    return ops, 2 * k + 1


class Wave45Qw12Tests(unittest.TestCase):
    def test_qw1_ehrhart_order_chain_d9_to_d12(self) -> None:
        l0 = Limits(max_depth=0)
        for dim, exp_leaves in ((9, 55), (10, 89), (12, 233)):
            with self.subTest(dim=dim):
                pid, _ = ba.encode(_order_chain_ops(dim), limits=l0)
                res = ba.cone_densities(pid, stop_variable=0, limits=l0)
                self.assertIsNotNone(res)
                self.assertEqual(res["dim"], dim)
                self.assertEqual(len(res["leaf_densities"]), exp_leaves)
                tot = Fraction(int(res["total_density"]["num"]), int(res["total_density"]["den"]))
                self.assertEqual(tot, 1)
                leaf_sum = sum(
                    (
                        Fraction(int(ratio["num"]), int(ratio["den"]))
                        for _, ratio in res["leaf_densities"]
                    ),
                    Fraction(0),
                )
                self.assertEqual(leaf_sum, 1)
                ns = Fraction(
                    int(res["never_stop_density"]["num"]), int(res["never_stop_density"]["den"])
                )
                self.assertEqual(ns, Fraction(1, 2))

                res_none = ba.cone_densities(pid, stop_variable=None, limits=l0)
                self.assertIsNotNone(res_none)
                self.assertIsNone(res_none["never_stop_density"])
                self.assertEqual(
                    Fraction(
                        int(res_none["total_density"]["num"]), int(res_none["total_density"]["den"])
                    ),
                    1,
                )

    def test_qw1_ehrhart_separable_12d(self) -> None:
        l0 = Limits(max_depth=0)
        ops = tuple(((2 * p, 2 * p + 1), (), (12,)) for p in range(6))
        pid, _ = ba.encode(ops, limits=l0)
        res = ba.cone_densities(pid, stop_variable=0, limits=l0)
        self.assertIsNotNone(res)
        self.assertEqual(res["dim"], 12)
        self.assertEqual(len(res["leaf_densities"]), 64)
        for _, ratio in res["leaf_densities"]:
            self.assertEqual(
                Fraction(int(ratio["num"]), int(ratio["den"])),
                Fraction(1, 64),
            )
        self.assertEqual(
            Fraction(int(res["total_density"]["num"]), int(res["total_density"]["den"])), 1
        )
        self.assertEqual(
            Fraction(int(res["never_stop_density"]["num"]), int(res["never_stop_density"]["den"])),
            Fraction(1, 2),
        )

    def test_qw2_vnncomp_k5_to_k8_auto_hash_parity_and_compact_resynth(self) -> None:
        d0 = Limits(max_deltas=0)
        expected_v1_hashes = {
            5: "573a1302661cd3e8e571e8bfedfd3624",
            6: "ce8e0b8434ace7cbb607529aad785276",
            7: "1f2a1b39afda58785224c2b5179273d5",
            8: "0bf3f947d450809a62ce79e31edb97af",
        }
        with ba.Pool() as pool:
            for k, exp_hash in expected_v1_hashes.items():
                with self.subTest(k=k):
                    ops, width = _build_relu_tipl("relu_layer", k)
                    pid, _ = ba.encode(ops, limits=d0)
                    cert = pool.inspect(pid, limits=d0)
                    info = ba.leaf_matrix_info(pid, limits=d0, synthesize=True)
                    self.assertIsNone(info.get("mode"))
                    self.assertEqual(info["hash_hex"], exp_hash)
                    self.assertEqual(info["hash_hex"], cert["quotient_hash"])
                    self.assertEqual(info["node_count"], (1 << (k + 1)) - 1)
                    syn = info["synthesis"]
                    self.assertEqual(syn["auxiliaries"], 0)
                    self.assertEqual(len(syn["ops"]), k)
                    syn_info = ba.leaf_matrix_info(syn["pid"], limits=d0)
                    self.assertEqual(syn_info["hash_hex"], exp_hash)

                    p_orig = pool.analyze(pid, limits=d0)
                    p_syn = pool.analyze(syn["pid"], limits=d0)
                    for mask in (0, 1, (1 << k) - 1, 0b10101010 & ((1 << k) - 1)):
                        st = [0] * width
                        for i in range(k):
                            st[2 * i] = i + 2
                            st[2 * i + 1] = 1 if (mask >> i) & 1 else 0
                        st[2 * k] = 5
                        self.assertEqual(p_syn.apply(st, 1), p_orig.apply(st, 1))

    def test_qw2_explicit_edge_dd_v2_mode_for_small_and_k8(self) -> None:
        d0 = Limits(max_deltas=0)
        for variant in ("relu_layer", "fanin", "cascade"):
            for k in (1, 4, 8):
                with self.subTest(variant=variant, k=k):
                    ops, width = _build_relu_tipl(variant, k)
                    pid, _ = ba.encode(ops, limits=d0)

                    info_v2 = ba.leaf_matrix_info(pid, limits=d0, synthesize=True, mode="edge_dd_v2")
                    self.assertEqual(info_v2["mode"], "edge_dd_v2")
                    self.assertEqual(info_v2["width"], width)
                    self.assertEqual(info_v2["relevant_vars"], k)
                    self.assertEqual(info_v2["linear_regions_bound"], str(1 << k))
                    self.assertLessEqual(info_v2["edge_dd_nodes"], 2 * k + 2)
                    self.assertEqual(info_v2["quotient_hash"], info_v2["hash_hex"])
                    self.assertTrue(info_v2["formatted"].startswith("edgedd("))

                    syn = info_v2["synthesis"]
                    self.assertGreaterEqual(syn["pid"], 1)
                    syn_v2 = ba.leaf_matrix(syn["pid"], limits=d0, mode="edge_dd_v2")
                    self.assertEqual(syn_v2["quotient_hash"], info_v2["quotient_hash"])

                    info_auto = ba.leaf_matrix(pid, limits=d0, mode="auto")
                    info_v1 = ba.leaf_matrix(pid, limits=d0, mode="leaf_matrix_v1")
                    self.assertEqual(info_v1["hash_hex"], info_auto["hash_hex"])
                    self.assertEqual(info_v1["node_count"], info_auto["node_count"])

    def test_qw2_invalid_mode_raises_value_error(self) -> None:
        d0 = Limits(max_deltas=0)
        pid, _ = ba.encode((((0,), (1,), (2,)),), limits=d0)
        with self.assertRaisesRegex(ValueError, "mode"):
            ba.leaf_matrix_info(pid, limits=d0, mode="invalid_mode")
        with self.assertRaisesRegex(ValueError, "mode"):
            ba.leaf_matrix(pid, limits=d0, mode="invalid_mode")


if __name__ == "__main__":
    unittest.main()
