"""Wave 39 Track B tests: hunt_frontier_batch parity & determinism, OPT-09 scalar chains, OPT-10 leaf compaction."""

from __future__ import annotations

import unittest

import blind_tipl as ba
from blind_tipl import _bridge, _programs

_NON_TIMING_KEYS = (
    "start",
    "count",
    "max_steps",
    "used_avx2",
    "class_counts",
    "frontier_count",
    "frontier_pids",
    "general_l0_count",
    "general_l0_pids",
    "parametric_closed_count",
    "best_steps",
    "best_pid",
    "best_probe",
    "unproven_cryptids",
)


class Wave39CompactSimdTests(unittest.TestCase):
    def test_hunt_frontier_batch_thread_determinism_and_ctypes_parity(self) -> None:
        r1 = ba.hunt_frontier_batch(518_000, 2_000, max_steps=500, threads=1)
        r8 = ba.hunt_frontier_batch(518_000, 2_000, max_steps=500, threads=8)
        rc = _programs.hunt_frontier_batch(518_000, 2_000, max_steps=500, threads=4)

        for k in _NON_TIMING_KEYS:
            self.assertEqual(r1[k], r8[k], f"threads=1 vs 8 mismatch on {k}")
            self.assertEqual(r1[k], rc[k], f"PyO3 vs ctypes mismatch on {k}")

        self.assertEqual(r1["count"], 2_000)
        self.assertGreater(r1["frontier_count"], 0)
        self.assertIsNotNone(r1["best_pid"])
        self.assertGreaterEqual(r1["best_steps"], 1)
        self.assertEqual(r1["frontier_pids"], sorted(r1["frontier_pids"]))
        self.assertEqual(r1["general_l0_pids"], sorted(r1["general_l0_pids"]))

    def test_hunt_frontier_batch_custom_probes_and_validation(self) -> None:
        probes = [[1, 1003, 3], [5, 1, 5, 1, 2, 2]]
        r_a = ba.hunt_frontier_batch(518_850, 50, probe_inputs=probes, max_steps=400, threads=1)
        r_b = _programs.hunt_frontier_batch(518_850, 50, probe_inputs=probes, max_steps=400, threads=2)
        for k in _NON_TIMING_KEYS:
            self.assertEqual(r_a[k], r_b[k], f"custom probe parity mismatch on {k}")
        # PID 518858 halts at step 254 on [1, 1003, 3]!
        self.assertGreaterEqual(r_a["best_steps"], 254)

        with self.assertRaises(ValueError):
            ba.hunt_frontier_batch(0, 10)
        with self.assertRaises(ValueError):
            ba.hunt_frontier_batch(1, 10, max_steps=-1)
        with self.assertRaises(TypeError):
            ba.hunt_frontier_batch(1, 10, threads=True)

    def test_opt10_leaf_ring_5_and_tri_guard_4(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        cases = (
            ("leaf_ring_5", (((0,), (1,), (2,)), ((1,), (2,), (3,)), ((2,), (3,), (4,)), ((3,), (4,), (0,))), 32),
            ("leaf_tri_guard_4", (((0,), (1,), (2,)), ((1,), (2,), (0,)), ((2,), (0, 1), (3,))), 15),
        )
        with ba.Pool() as pool:
            for name, tree, max_ops in cases:
                orig_pid, _ = ba.encode(tree, limits=d0)
                lm = ba.leaf_matrix_info(orig_pid, limits=d0, resynth=False)
                syn = ba.synthesize_leaf_matrix(lm["formatted"])
                self.assertEqual(syn["hash_hex"], lm["hash_hex"], name)
                self.assertLessEqual(len(syn["ops"]), max_ops, f"{name}: {len(syn['ops'])} > {max_ops}")

                orig_prog = pool.analyze(orig_pid, limits=d0)
                syn_prog = pool.analyze(syn["pid"], limits=d0)
                w, sw, imap = int(lm["width"]), int(syn["width"]), list(syn["indexmap"])
                for mask in range(1 << w):
                    x = [((mask >> i) & 1) * (i + 2) for i in range(w)]
                    st = [0] * sw
                    for k, val in enumerate(x):
                        st[imap[k]] = val
                    out_o = orig_prog.apply(x, steps=1)
                    out_s = syn_prog.apply(st, steps=1)
                    self.assertEqual(tuple(out_s[imap[k]] for k in range(w)), out_o, f"{name} mask={mask}")

    def test_opt09_scalar_1x1_chains(self) -> None:
        d0 = ba.Limits(max_deltas=0)
        with ba.Pool() as pool:
            for k, lim_ops in ((65535, 28), (12509, 24), (4095, 24)):
                syn = ba.synthesize_matrix([[k]])
                syn_ct = _bridge.synthesize_matrix([[k]])
                self.assertEqual(syn["pid"], syn_ct["pid"], f"PyO3 vs ctypes PID mismatch for [[{k}]]")
                self.assertEqual(syn["ops"], syn_ct["ops"], f"PyO3 vs ctypes ops mismatch for [[{k}]]")
                self.assertLessEqual(len(syn["ops"]), lim_ops, f"[[{k}]]: {len(syn['ops'])} > {lim_ops}")
                prog = pool.analyze(syn["pid"], limits=d0)
                st = [0] * syn["width"]
                st[syn["indexmap"][0]] = 11
                out = prog.apply(st, steps=1)
                self.assertEqual(out[syn["indexmap"][0]], 11 * k)
                for idx, val in enumerate(out):
                    if idx != syn["indexmap"][0]:
                        self.assertEqual(val, 0)


if __name__ == "__main__":
    unittest.main()
