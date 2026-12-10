"""Differential engine tests: Rust `Pool` vs literal `oracle_evaluate` across >= 500 queries."""

from __future__ import annotations

import ctypes
import json
import random
import unittest
from unittest.mock import patch

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode, oracle_evaluate, tree_width


class EngineDifferentialTests(unittest.TestCase):
    def _assert_matches_oracle(self, pool: ba.Pool, pid: int, limits: ba.Limits, x0, steps: int, sv):
        tree = oracle_decode(pid, limits)
        prog = pool.analyze(pid, limits=limits)
        self.assertEqual(prog.width, tree_width(tree))

        res = prog.evaluate(x0, steps=steps, stop_variable=sv)
        o_vals, o_steps, o_fz, o_term = oracle_evaluate(tree, x0, steps=steps, stop_variable=sv)

        self.assertEqual(res.values, o_vals, f"values mismatch pid={pid} lim={limits} x0={x0} T={steps} sv={sv}")
        self.assertEqual(res.steps, o_steps, f"steps mismatch pid={pid} lim={limits} x0={x0} T={steps} sv={sv}")
        self.assertEqual(res.terminated, o_term, f"term mismatch pid={pid}")
        if o_term:
            self.assertEqual(res.first_zero.kind, "found")
            self.assertEqual(res.first_zero.step, o_fz)
        else:
            self.assertIn(res.first_zero.kind, ("up_to", "never", "found"))
            if res.first_zero.kind == "found":
                self.assertGreater(res.first_zero.step, steps)

    def test_l0_and_d0_differential_corpus(self) -> None:
        rng = random.Random(42)
        queries = 0
        with ba.Pool() as pool:
            # 1. Canonical L0 D0, guarded D0, finite supply, and resource loops (incl. 1771, 1879, 2402, 2420)
            l0_pids = list(range(1, 90)) + [1771, 1879, 2402, 2420] + [rng.randint(100, 10**6) for _ in range(40)]
            l0 = ba.Limits(max_depth=0)
            for pid in l0_pids:
                tree = oracle_decode(pid, l0)
                w = tree_width(tree)
                for _ in range(3):
                    x0 = tuple(rng.randint(0, 7) for _ in range(w))
                    sv = None if rng.random() < 0.4 else rng.randrange(w)
                    T = rng.choice([0, 1, 5, 25])
                    self._assert_matches_oracle(pool, pid, l0, x0, T, sv)
                    queries += 1

            # 2. Multi-level hierarchies (CALLs with timers, guards, counters, nested levels)
            can_pids = list(range(1, 50)) + [415, 11151, 245319, 5633207] + [
                rng.randint(100, 500_000) for _ in range(30)
            ]
            for pid in can_pids:
                tree = oracle_decode(pid)
                w = tree_width(tree)
                for _ in range(2):
                    x0 = tuple(rng.randint(0, 4) for _ in range(w))
                    sv = None if rng.random() < 0.5 else rng.randrange(w)
                    T = rng.choice([1, 4, 15])
                    self._assert_matches_oracle(pool, pid, ba.Limits(), x0, T, sv)
                    queries += 1

        self.assertGreaterEqual(queries, 500)

    def test_bigint_u64_overflow_fallback_and_large_horizons(self) -> None:
        # Doubling loop: (0 -> 1, 2), (1 -> 0), (2 -> 0) -> x0' = 2*x0
        def r(s, g=(), t=()):
            return (s, g, t)
        double_tree = (r((0,), (), (1, 2)), r((1,), (), (0,)), r((2,), (), (0,)))
        pid, order = ba.encode(double_tree)
        with ba.Pool(max_value_bits=4096) as pool:
            prog = pool.analyze(pid)
            init = [0] * prog.width
            init[order[0]] = 1
            res = prog.evaluate(init, steps=100, stop_variable=order[0])
            self.assertEqual(res.values[order[0]], 1 << 100)
            self.assertEqual(res.first_zero.kind, "never")

    def test_t1_and_large_t_inductive_and_resource_scales(self) -> None:
        # PID 1771 in L0: ((0 -> 1), (1, 2 -> 0))
        # With x0=1, x1=3, x2=10**12: each pass drains 4 from x2 until t = 250_000_000_000!
        with ba.Pool() as pool:
            l0 = ba.Limits(max_depth=0)
            prog = pool.analyze(1771, limits=l0)
            init = (1, 3, 10**12)
            self._assert_matches_oracle(pool, 1771, l0, init, 200, 2)
            res_big = prog.evaluate(init, steps=10**12, stop_variable=2)
            self.assertTrue(res_big.terminated)
            self.assertEqual(res_big.steps, 250_000_000_000)
            self.assertEqual(res_big.first_zero, ba.StopResult("found", 250_000_000_000))
            self.assertEqual(res_big.values[2], 0)

    def _assert_matches_json_ffi(self, pool: ba.Pool, prog: ba.AnalyzedProgram, vals, steps: int, sv: int | None) -> ba.EvalResult:
        res = prog.evaluate(vals, steps=steps, stop_variable=sv)
        nat = pool._nat
        ptr = nat.lib.blind_pool_evaluate_json(
            pool._ptr,
            prog.program_id,
            json.dumps([str(v) for v in vals]).encode("utf-8"),
            str(steps).encode("ascii"),
            -1 if sv is None else sv,
        )
        jresp = nat.take_json(ptr)
        self.assertEqual(res.values, tuple(int(v) for v in jresp["values"]))
        self.assertEqual(res.steps, int(jresp["steps"]))
        self.assertEqual(res.terminated, bool(jresp["terminated"]))
        j_fz = None if jresp["first_zero"] is None else int(jresp["first_zero"])
        self.assertEqual(res.first_zero, ba.StopResult(jresp["first_zero_kind"], j_fz))
        return res

    def test_fib_2x2_bigint_overflow_and_repeated_hint(self) -> None:
        fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
        pid_fib, order = ba.encode(fib, index_to_name=True)
        idx0, idx1 = order.index(0), order.index(1)

        def fib_pair(n: int) -> tuple[int, int]:
            a, b = 1, 1
            for _ in range(n):
                a, b = b, a + b
            return a, b

        with ba.Pool(max_value_bits=4096) as pool:
            prog = pool.analyze(pid_fib)
            init = [0] * prog.width
            init[idx0] = 1
            init[idx1] = 1
            self.assertIsNone(prog._prefer_bin_steps)
            self.assertFalse(prog._needs_bigint)

            # Small horizon uses u64 fast path cleanly
            self.assertEqual(prog.apply(init, steps=10)[idx0], fib_pair(10)[0])
            self.assertIsNone(prog._prefer_bin_steps)

            # T=200 overflows u64, routes through blind_pool_evaluate_bin, and caches hint
            res200 = prog.apply(init, steps=200)
            self.assertEqual(res200[idx0], fib_pair(200)[0])
            self.assertEqual(res200[idx1], fib_pair(200)[1])
            self.assertTrue(prog._needs_bigint)
            self.assertEqual(prog._prefer_bin_steps, 200)

            # Repeated T>=200 must evaluate in Rust once via binary path without retrying u64
            with patch.object(pool, "_eval_u64_fn", side_effect=AssertionError("unexpected u64 retry")):
                res200_warm = prog.evaluate(init, steps=200, stop_variable=idx0)
                self.assertEqual(res200_warm.values[idx0], fib_pair(200)[0])
                self.assertEqual(res200_warm.first_zero, ba.StopResult("never", None))
                res250 = prog.apply(init, steps=250)
                self.assertEqual(res250[idx0], fib_pair(250)[0])

            # Smaller horizon < 200 still takes u64 fast path
            self.assertEqual(prog.apply(init, steps=15)[idx0], fib_pair(15)[0])

    def test_bin_ffi_t_2p96_bigint_inputs_stop_parity_and_errors(self) -> None:
        huge = (1 << 96) + 19
        l0 = ba.Limits(max_depth=0)
        with ba.Pool(max_value_bits=1 << 20) as pool:
            # 1. PID 1771 with BigInt fuel and T = 2^96 + 19 -> Found / UpTo / Never parity
            p1771 = pool.analyze(1771, limits=l0)
            fuel = (1 << 96) + 400
            init = (1, 3, fuel)
            # UpTo: stops before fuel hits 0
            r_upto = self._assert_matches_json_ffi(pool, p1771, init, huge // 8, 2)
            self.assertEqual(r_upto.first_zero, ba.StopResult("up_to", huge // 8))
            self.assertFalse(r_upto.terminated)
            # Found: drains fuel by 4 per pass -> ceil(fuel / 4) passes
            need = (fuel + 3) // 4
            r_found = self._assert_matches_json_ffi(pool, p1771, init, fuel, 2)
            self.assertEqual(r_found.first_zero, ba.StopResult("found", need))
            self.assertTrue(r_found.terminated)
            # Never: fib_2x2 with BigInt initial values stays strictly positive at T = 2^96 + 19? (Use cycle ((0->1),(1->0)) for Never at T=2^96+19)
            cyc = (((0,), (), (1,)), ((1,), (), (0,)))
            pid_cyc, ord_c = ba.encode(cyc, index_to_name=True)
            p_cyc = pool.analyze(pid_cyc)
            r_never = self._assert_matches_json_ffi(pool, p_cyc, (1 << 96, (1 << 96) + 5), huge, ord_c.index(0))
            self.assertEqual(r_never.first_zero, ba.StopResult("never", None))

            # 2. Hierarchical ring payment at T = 2^96 + 19 matches blind_pool_evaluate_json
            ring = pool.analyze(404869981285672165)
            self._assert_matches_json_ffi(pool, ring, (16385, 0, 2, 0, 1, 1, 0), huge, None)

            # 3. Wide (>64) program exercises cached wide u64 scratch buffers
            rot70 = tuple([((i,), (), (i + 1,)) for i in range(68, -1, -1)] + [((69,), (), (0,))])
            pid70, ord70 = ba.encode(rot70, index_to_name=True)
            p70 = pool.analyze(pid70)
            x70 = [0] * p70.width
            x70[ord70.index(0)] = 99
            got70 = p70.apply(x70, steps=10**9 + 7)
            self.assertEqual(got70[ord70.index((10**9 + 7) % 69)], 99)
            self._assert_matches_json_ffi(pool, p70, x70, 10**9 + 7, None)
            self.assertIn(p70.width, pool._wide_bufs)

            # 4. Batch u64 + mixed overflow fallback parity
            fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
            pid_fib, ord_f = ba.encode(fib, index_to_name=True)
            pf = pool.analyze(pid_fib)
            f0 = [0] * pf.width
            f0[ord_f.index(0)] = 1
            f0[ord_f.index(1)] = 1
            batch_res = pf.evaluate_batch([(f0, 5, ord_f.index(0)), (f0, 150, None), (f0, 10, None)])
            self.assertEqual(batch_res[0], pf.evaluate(f0, steps=5, stop_variable=ord_f.index(0)))
            self.assertEqual(batch_res[1].values, pf.apply(f0, steps=150))
            self.assertEqual(batch_res[2].values, pf.apply(f0, steps=10))

        # 5. BitBudget and binary error frame propagation
        with ba.Pool(max_value_bits=128) as small_pool:
            double_tree = (((0,), (), (1, 2)), ((1,), (), (0,)), ((2,), (), (0,)))
            pid_d, ord_d = ba.encode(double_tree, index_to_name=True)
            pd = small_pool.analyze(pid_d)
            init_d = [0] * pd.width
            init_d[ord_d.index(0)] = 1
            with self.assertRaisesRegex(ValueError, "bit limit"):
                pd.apply(init_d, steps=200)

            out_len = ctypes.c_size_t(0)
            raw_ptr = small_pool._nat.lib.blind_pool_evaluate_bin(
                small_pool._ptr, 999999, b"\x00" * 8, 8, -1, ctypes.byref(out_len)
            )
            raw = small_pool._nat.take_bytes(raw_ptr, out_len.value)
            self.assertEqual(raw[0], 0)
            self.assertEqual(raw[1], 4)


if __name__ == "__main__":
    unittest.main()
