"""Wave 43 tests: EdgeDd v2 public API (`rel = 9..=64`), LeafMatrix v1 invariance, and inspect Polynomial(d)."""

from __future__ import annotations

import os
import unittest

import blind_a4 as ba
from blind_a4 import _bridge


def _build_edge_dd_system(variant: str, k: int) -> tuple[tuple, int, list[int]]:
    if variant == "fanin":
        sink, aux = 2 * k, 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(((i,), (k + i,), (sink,)) for i in range(k))
        return ops, 2 * k + 2, list(range(k, 2 * k))
    if variant == "cascade":
        aux = 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(((i,), (k + 1 + i,), (i + 1,)) for i in range(k - 1, -1, -1))
        return ops, 2 * k + 2, list(range(k + 1, 2 * k + 1))
    if variant == "relu_layer":
        ops = tuple(((2 * i,), (2 * i + 1,), (2 * k,)) for i in range(k))
        return ops, 2 * k + 1, [2 * i + 1 for i in range(k)]
    aux = k + 2
    ops = (((aux,), (), ()),) + tuple(((0,), (2 + i,), (1,)) for i in range(k))
    return ops, k + 3, list(range(2, k + 2))


def _py_tipl_d0_run(ops: tuple, state: list[int], steps: int) -> list[int]:
    st = list(state)
    for _ in range(steps):
        for srcs, guards, tgts in ops:
            if all(st[g] > 0 for g in guards):
                s = srcs[0]
                amt, st[s] = st[s], 0
                if amt:
                    for t in tgts:
                        st[t] += amt
    return st


class TestWave43EdgeDdV2AndInspect(unittest.TestCase):
    def test_leaf_matrix_v1_sacred_invariant_rel_le_8(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        for k in (4, 8):
            ops, _, _ = _build_edge_dd_system("fanin", k)
            pid, _ = ba.encode(ops, limits=d0)
            info = ba.leaf_matrix_info(pid, limits=d0)
            self.assertEqual(
                set(info.keys()),
                {"width", "hash_hex", "node_count", "root", "formatted"},
            )
            self.assertNotIn("mode", info)
            with ba.Pool() as pool:
                cert = pool.inspect(pid, limits=d0)
                self.assertEqual(info["hash_hex"], cert["quotient_hash"])
            if os.environ.get("BLIND_A4_FORCE_CTYPES") != "1":
                b_d0 = _bridge.Limits(max_deltas=0)
                self.assertEqual(info, _bridge.leaf_matrix_info(pid, limits=b_d0))

    def test_edge_dd_v2_leaf_matrix_info_and_resynthesis_k12_16_24_32(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        b_d0 = _bridge.Limits(max_deltas=0)
        check_parity = os.environ.get("BLIND_A4_FORCE_CTYPES") != "1"

        with ba.Pool() as pool:
            for variant in ("fanin", "cascade", "orgate", "relu_layer"):
                for k in (12, 16, 24, 32):
                    ops, width, guard_vars = _build_edge_dd_system(variant, k)
                    pid, order = ba.encode(ops, limits=d0, index_to_name=True)

                    info = ba.leaf_matrix_info(pid, limits=d0)
                    cert = pool.inspect(pid, limits=d0)
                    self.assertEqual(info["mode"], "edge_dd_v2")
                    self.assertEqual(info["relevant_vars"], k)
                    self.assertEqual(info["width"], width)
                    self.assertEqual(info["op_count"], len(ops))
                    self.assertEqual(info["edge_dd_nodes"], k + 1)
                    self.assertEqual(info["edge_dd_edges"], 2 * k + 1)
                    self.assertEqual(info["edge_dd_terminals"], 1)
                    self.assertEqual(info["quotient_hash"], cert["quotient_hash"])
                    self.assertEqual(info["hash_hex"], cert["quotient_hash"])
                    self.assertEqual(info["linear_regions_bound"], str(1 << k))
                    self.assertTrue(info["formatted"].startswith("edgedd("))

                    if check_parity:
                        self.assertEqual(info, _bridge.leaf_matrix_info(pid, limits=b_d0))

                    # Resynthesis via both `synthesize=True` and `synthesize_leaf_matrix(formatted)`.
                    info_syn = ba.leaf_matrix(pid, limits=d0, synthesize=True)
                    self.assertIn("synthesis", info_syn)
                    syn = info_syn["synthesis"]
                    syn_from_text = ba.synthesize_leaf_matrix(info["formatted"])
                    self.assertEqual(syn_from_text["mode"], "edge_dd_v2")
                    self.assertEqual(syn_from_text["pid"], syn["pid"])
                    self.assertEqual(syn_from_text["quotient_hash"], info["quotient_hash"])
                    self.assertEqual(syn_from_text["formatted"], info["formatted"])
                    self.assertLessEqual(len(syn["ops"]), len(ops) + 4)

                    if check_parity:
                        self.assertEqual(
                            info_syn, _bridge.leaf_matrix(pid, limits=b_d0, synthesize=True)
                        )
                        self.assertEqual(
                            syn_from_text, _bridge.synthesize_leaf_matrix(info["formatted"])
                        )

                    # Exact I/O parity across guard masks and multi-step execution.
                    syn_prog = pool.analyze(syn["pid"], limits=d0)
                    syn_info = ba.leaf_matrix_info(syn["pid"], limits=d0)
                    self.assertEqual(syn_info["quotient_hash"], info["quotient_hash"])
                    imap = syn["indexmap"]
                    for mask_kind in ("none", "even", "all"):
                        st_orig = [(i % 5) + 1 for i in range(width)]
                        for idx, g in enumerate(guard_vars):
                            st_orig[g] = int(
                                mask_kind == "all" or (mask_kind == "even" and idx % 2 == 0)
                            )
                        st_enc = [st_orig[o] for o in order]
                        syn_x0 = [0] * syn["width"]
                        for ci, val in enumerate(st_enc):
                            syn_x0[imap[ci]] = val
                        got = syn_prog.apply(syn_x0, steps=3)
                        got_enc = [got[imap[ci]] for ci in range(width)]
                        got_orig = [got_enc[order.index(i)] for i in range(width)]
                        want_orig = _py_tipl_d0_run(ops, st_orig, 3)
                        self.assertEqual(
                            got_orig, want_orig, f"mismatch {variant} k={k} mask={mask_kind}"
                        )

    def test_inspect_pure_d0_jordan_chains_polynomial_degree(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        expected = {
            2: "Affine",
            3: {"Polynomial": 2},
            4: {"Polynomial": 3},
            5: {"Polynomial": 4},
            6: {"Polynomial": 5},
        }
        with ba.Pool() as pool:
            for w, exp_law in expected.items():
                mat = [[1 if r == c or c == r + 1 else 0 for c in range(w)] for r in range(w)]
                syn = ba.synthesize_matrix(mat)
                ins = pool.inspect(int(syn["pid"]), limits=d0)
                laws = [c["growth_law"] for c in ins["components"]]
                self.assertIn(exp_law, laws, f"J_{w}(1) laws={laws}")


if __name__ == "__main__":
    unittest.main()
