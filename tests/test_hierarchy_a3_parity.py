"""Self-contained differential parity tests for D0/L0/hierarchy BigInt, WAL v4, and binary FFI."""

from __future__ import annotations

import json
import math
import sqlite3
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode, oracle_evaluate, tree_width

PID_L0_18446744073689374622 = 18446744073689374622
PID_TANDA4_ALT = 3444076349770118074715967255015836845401740578851


def _falling_comb(n: int, k: int) -> int:
    num = 1
    for i in range(k):
        num *= n - i
    return num // math.factorial(k)


def _unipotent_12var_program() -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    ops = []
    for i in range(9, -1, -1):
        ops.append(((i,), (), (i + 1, 11)))
        ops.append(((11,), (), (i,)))
    lim = ba.Limits(max_depth=0)
    pid, names = ba.encode(tuple(ops), limits=lim, index_to_name=True)
    orig = [1] * 11 + [0]
    return pid, names, tuple(orig[v] for v in names)


def _fib_2x2_program() -> tuple[int, tuple[int, ...]]:
    fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
    return ba.encode(fib, index_to_name=True)


def _d0_scc_12var_program() -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    raw = (
        ((0,), (), (1,)),
        ((1,), (), (2,)),
        ((2,), (), (3,)),
        ((3,), (), (0, 4)),
        ((4,), (), (5,)),
        ((5,), (), (6,)),
        ((6,), (), (7,)),
        ((7,), (), (4, 8)),
        ((8,), (), (9,)),
        ((9,), (), (10,)),
        ((10,), (), (11,)),
        ((11,), (), (8,)),
    )
    pid, names = ba.encode(raw, index_to_name=True)
    orig = [0] * 12
    orig[0], orig[4], orig[8] = 2, 1, 3
    return pid, names, tuple(orig[v] for v in names)


class HierarchyAndA3ParityTests(unittest.TestCase):
    def _assert_oracle_parity(
        self,
        pool: ba.Pool,
        pid: int,
        limits: ba.Limits,
        x0: tuple[int, ...],
        steps: int,
        sv: int | None,
    ) -> ba.EvalResult:
        tree = oracle_decode(pid, limits)
        prog = pool.analyze(pid, limits=limits)
        self.assertEqual(prog.width, tree_width(tree))
        res = prog.evaluate(x0, steps=steps, stop_variable=sv)
        o_vals, o_steps, o_fz, o_term = oracle_evaluate(tree, x0, steps=steps, stop_variable=sv)
        self.assertEqual(res.values, o_vals)
        self.assertEqual(res.steps, o_steps)
        self.assertEqual(res.terminated, o_term)
        if o_term:
            self.assertEqual(res.first_zero, ba.StopResult("found", o_fz))
        else:
            self.assertNotEqual(res.first_zero.kind, "found")
        return res

    def _assert_json_ffi_parity(
        self,
        pool: ba.Pool,
        prog: ba.AnalyzedProgram,
        vals: tuple[int, ...],
        steps: int,
        sv: int | None,
    ) -> ba.EvalResult:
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

    def test_unipotent_12var_binomial_closed_form_at_t_2p96_and_2p512(self) -> None:
        pid, names, init = _unipotent_12var_program()
        l0 = ba.Limits(max_depth=0)
        with ba.Pool(max_value_bits=1 << 20) as pool:
            for t_small in (1, 5, 13, 20):
                self._assert_oracle_parity(pool, pid, l0, init, t_small, names.index(10))

            prog = pool.analyze(pid, limits=l0)
            for horizon in ((1 << 96) + 31337, (1 << 512) + 7):
                with self.subTest(horizon_bits=horizon.bit_length()):
                    res = prog.evaluate(init, steps=horizon, stop_variable=names.index(10))
                    self.assertEqual(res.steps, horizon)
                    self.assertFalse(res.terminated)
                    self.assertEqual(res.first_zero, ba.StopResult("never", None))

                    # Exact closed form for Jordan block (I + N)^T * [1..1, 0]:
                    # x_k(T) = sum_{j=0..k} C(T, j) for 0 <= k <= 10, and x_11(T) = 0.
                    expected_orig = [
                        sum(_falling_comb(horizon, j) for j in range(k + 1)) for k in range(11)
                    ] + [0]
                    expected = tuple(expected_orig[v] for v in names)
                    self.assertEqual(res.values, expected)
                    self.assertEqual(prog.apply(init, steps=horizon), expected)

                    # Already zero coordinate stops immediately at step 0.
                    res0 = prog.evaluate(init, steps=horizon, stop_variable=names.index(11))
                    self.assertEqual(res0.first_zero, ba.StopResult("found", 0))
                    self.assertTrue(res0.terminated)

    def test_fib_2x2_t200_and_d0_scc_12var_t1e9(self) -> None:
        pid_fib, ord_fib = _fib_2x2_program()
        i0, i1, i2 = ord_fib.index(0), ord_fib.index(1), ord_fib.index(2)
        fib_init = [0] * 3
        fib_init[i0] = 1
        fib_init[i1] = 1
        fib_init_t = tuple(fib_init)

        pid_scc, names_scc, init_scc = _d0_scc_12var_program()

        with ba.Pool(max_value_bits=4096) as pool:
            for t in (1, 7, 19):
                self._assert_oracle_parity(pool, pid_fib, ba.Limits(), fib_init_t, t, i0)
                self._assert_oracle_parity(pool, pid_scc, ba.Limits(), init_scc, t, names_scc.index(8))

            a, b = 1, 1
            for _ in range(200):
                a, b = b, a + b
            p_fib = pool.analyze(pid_fib)
            r_fib = p_fib.evaluate(fib_init_t, steps=200, stop_variable=i0)
            self.assertEqual(r_fib.values[i0], a)
            self.assertEqual(r_fib.values[i1], b)
            self.assertEqual(r_fib.values[i2], 0)
            self.assertEqual(r_fib.first_zero, ba.StopResult("never", None))
            self.assertFalse(r_fib.terminated)

            p_scc = pool.analyze(pid_scc)
            horizon = 10**9
            r_scc = p_scc.evaluate(init_scc, steps=horizon, stop_variable=names_scc.index(8))
            expected_orig = [0] * 12
            expected_orig[0] = 2
            expected_orig[4] = 1 + 2 * horizon
            expected_orig[8] = 3 + horizon * (horizon + 2)
            expected_scc = tuple(expected_orig[v] for v in names_scc)
            self.assertEqual(r_scc.values, expected_scc)
            self.assertEqual(r_scc.steps, horizon)
            self.assertEqual(r_scc.first_zero, ba.StopResult("never", None))
            self.assertFalse(r_scc.terminated)

    def test_never_vs_up_to_negative_controls(self) -> None:
        l0 = ba.Limits(max_depth=0)
        with ba.Pool(max_value_bits=1 << 20) as pool:
            # Proven Never: write-only positive sink (0 -> 1)
            sink_pid, sink_ord = ba.encode((((0,), (), (1,)),), index_to_name=True)
            p_sink = pool.analyze(sink_pid)
            x_sink = [0, 0]
            x_sink[sink_ord.index(1)] = 5
            r_sink = p_sink.evaluate(x_sink, steps=10**9, stop_variable=sink_ord.index(1))
            self.assertEqual(r_sink.first_zero, ba.StopResult("never", None))
            self.assertFalse(r_sink.terminated)

            # Proven Never: coexist_1039958 never hits 0 on coordinate 0
            p_1039958 = pool.analyze(1039958, limits=l0)
            r_c1 = p_1039958.evaluate((3, 2, 1), steps=10**6, stop_variable=0)
            self.assertEqual(r_c1.first_zero, ba.StopResult("never", None))

            # Negative controls: must return UpTo(horizon), NEVER false Never!
            p_1771 = pool.analyze(1771, limits=l0)
            r_1771_upto = p_1771.evaluate((1, 3, 1000), steps=100, stop_variable=2)
            self.assertEqual(r_1771_upto.first_zero, ba.StopResult("up_to", 100))
            self.assertFalse(r_1771_upto.terminated)
            r_1771_found = p_1771.evaluate((1, 3, 1000), steps=300, stop_variable=2)
            self.assertEqual(r_1771_found.first_zero, ba.StopResult("found", 250))
            self.assertTrue(r_1771_found.terminated)

            p_l0 = pool.analyze(PID_L0_18446744073689374622, limits=l0)
            r_l0_upto = p_l0.evaluate((4, 0, 3, 6, 2, 10**6, 1), steps=1000, stop_variable=0)
            self.assertEqual(r_l0_upto.first_zero, ba.StopResult("up_to", 1000))
            self.assertFalse(r_l0_upto.terminated)

            p_5535814 = pool.analyze(5535814, limits=l0)
            r_c2_upto = p_5535814.evaluate((4, 3, 2, 1), steps=2, stop_variable=0)
            self.assertEqual(r_c2_upto.first_zero, ba.StopResult("up_to", 2))
            self.assertFalse(r_c2_upto.terminated)

    def test_coexist_1039958_and_5535814_parity(self) -> None:
        l0 = ba.Limits(max_depth=0)
        with ba.Pool() as pool:
            for pid, init in ((1039958, (3, 2, 1)), (5535814, (4, 3, 2, 1))):
                for steps in (1, 2, 3, 10, 40):
                    for sv in (None, 0, len(init) - 1):
                        self._assert_oracle_parity(pool, pid, l0, init, steps, sv)

            r1 = pool.analyze(1039958, limits=l0).evaluate((3, 2, 1), steps=10**6, stop_variable=0)
            self.assertEqual(r1.values, (4, 3, 0))
            self.assertEqual(r1.steps, 10**6)
            self.assertEqual(r1.first_zero, ba.StopResult("never", None))
            self.assertFalse(r1.terminated)

            r2 = pool.analyze(5535814, limits=l0).evaluate((4, 3, 2, 1), steps=10**6, stop_variable=0)
            self.assertEqual(r2.values, (0, 0, 2, 0))
            self.assertEqual(r2.steps, 3)
            self.assertEqual(r2.first_zero, ba.StopResult("found", 3))
            self.assertTrue(r2.terminated)

    def test_l0_18446744073689374622_at_t1e6_and_t1e18(self) -> None:
        l0 = ba.Limits(max_depth=0)
        with ba.Pool() as pool:
            for steps in (1, 5, 19, 60):
                for sv in (None, 0, 5):
                    self._assert_oracle_parity(
                        pool,
                        PID_L0_18446744073689374622,
                        l0,
                        (4, 0, 3, 6, 2, 40, 1),
                        steps,
                        sv,
                    )

            prog = pool.analyze(PID_L0_18446744073689374622, limits=l0)
            expected_by_t = {
                10**6: (133335, (0, 0, 4, 5, 333336, 0, 1)),
                10**18: (133333333333333335, (0, 0, 4, 5, 333333333333333336, 0, 1)),
            }
            for horizon, (exp_step, exp_vals) in expected_by_t.items():
                res = prog.evaluate((4, 0, 3, 6, 2, horizon, 1), steps=horizon, stop_variable=0)
                self.assertEqual(res.steps, exp_step)
                self.assertEqual(res.values, exp_vals)
                self.assertEqual(res.first_zero, ba.StopResult("found", exp_step))
                self.assertTrue(res.terminated)

    def test_tanda4_alt_2p96_parity_and_closed_form(self) -> None:
        can = ba.Limits()
        with ba.Pool(max_value_bits=1 << 20) as pool:
            for n in (1, 2, 3, 8, 17, 24):
                self._assert_oracle_parity(pool, PID_TANDA4_ALT, can, (0, 3, 0, 2, 0, n), 1, 5)
                self._assert_oracle_parity(pool, PID_TANDA4_ALT, can, (0, 3, 0, 2, 0, n), 3, None)

            n_big = (1 << 96) + 1
            prog = pool.analyze(PID_TANDA4_ALT)
            res = prog.evaluate((0, 3, 0, 2, 0, n_big), steps=1, stop_variable=5)
            expected = (0, 2, 0, 3, 2 + 3 * ((n_big - 1) // 2), 0)
            self.assertEqual(res.values, expected)
            self.assertEqual(res.steps, 1)
            self.assertEqual(res.first_zero, ba.StopResult("found", 1))
            self.assertTrue(res.terminated)

    def test_sqlite_v4_incremental_wal_reload_and_d0_entries(self) -> None:
        l0 = ba.Limits(max_depth=0)
        can = ba.Limits()
        pid_uni, names_uni, init_uni = _unipotent_12var_program()
        pid_fib, ord_fib = _fib_2x2_program()
        fib_init = [0] * 3
        fib_init[ord_fib.index(0)] = 1
        fib_init[ord_fib.index(1)] = 1

        queries: list[tuple[int, ba.Limits, tuple[int, ...], int, int | None]] = [
            (7, can, (3, 4), 2, 0),
            (pid_fib, can, tuple(fib_init), 200, ord_fib.index(0)),
            (pid_uni, l0, init_uni, (1 << 96) + 31337, names_uni.index(10)),
            (1771, l0, (1, 3, 10**12), 10**12, 2),
            (PID_L0_18446744073689374622, l0, (4, 0, 3, 6, 2, 10**6, 1), 10**6, 0),
            (415, can, (5, 7, 11), 10, 0),
            (PID_TANDA4_ALT, can, (0, 3, 0, 2, 0, (1 << 96) + 1), 1, 5),
        ]
        expected = []

        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "mnemo_v4.sqlite"
            with ba.Pool(max_value_bits=1 << 20) as p1:
                self.assertEqual(p1.attach_disk(db_path), 0)
                for pid, lim, x0, steps, sv in queries:
                    res = p1.analyze(pid, limits=lim).evaluate(x0, steps=steps, stop_variable=sv)
                    expected.append((pid, lim, x0, steps, sv, res))

                written1 = p1.flush_disk()
                self.assertGreater(written1, 0)
                self.assertEqual(p1.flush_disk(), 0)

                # Analyze one additional program and flush incremental delta only.
                res_extra = p1.analyze(1039958, limits=l0).evaluate((3, 2, 1), steps=10**6, stop_variable=0)
                expected.append((1039958, l0, (3, 2, 1), 10**6, 0, res_extra))
                self.assertGreater(p1.flush_disk(), 0)
                self.assertEqual(p1.flush_disk(), 0)

            with closing(sqlite3.connect(db_path)) as conn:
                ver = conn.execute("PRAGMA user_version").fetchone()[0]
                self.assertEqual(ver, 5)
                tables = {
                    row[0]
                    for row in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()
                }
                self.assertIn("d0_entries", tables)
                self.assertIn("hier_entries", tables)
                self.assertIn("pid_index", tables)

            with ba.Pool(max_value_bits=1 << 20) as p2:
                loaded = p2.attach_disk(db_path)
                self.assertGreater(loaded, 0)
                for pid, lim, x0, steps, sv, exp in expected:
                    got = p2.analyze(pid, limits=lim).evaluate(x0, steps=steps, stop_variable=sv)
                    self.assertEqual(got, exp, f"WAL reload mismatch pid={pid} lim={lim}")
                st2 = p2.stats()
                self.assertGreater(st2["ir_hits"], 0)
                self.assertEqual(st2["ir_misses"], 0)
                self.assertEqual(p2.flush_disk(), 0)

    def test_single_pass_binary_ffi_bigint_roundtrips(self) -> None:
        l0 = ba.Limits(max_depth=0)
        pid_uni, names_uni, init_uni = _unipotent_12var_program()
        pid_fib, ord_fib = _fib_2x2_program()
        fib_init = [0] * 3
        fib_init[ord_fib.index(0)] = 1
        fib_init[ord_fib.index(1)] = 1

        with ba.Pool(max_value_bits=1 << 20) as pool:
            p_uni = pool.analyze(pid_uni, limits=l0)
            p_fib = pool.analyze(pid_fib)
            p_tan = pool.analyze(PID_TANDA4_ALT)

            # BigInt horizons & outputs match JSON FFI bit-for-bit
            self._assert_json_ffi_parity(pool, p_uni, init_uni, (1 << 96) + 31337, names_uni.index(10))
            self._assert_json_ffi_parity(pool, p_uni, init_uni, (1 << 512) + 7, None)
            self._assert_json_ffi_parity(pool, p_fib, tuple(fib_init), 200, ord_fib.index(0))
            self._assert_json_ffi_parity(pool, p_tan, (0, 3, 0, 2, 0, (1 << 96) + 1), 1, 5)

            # BigInt initial state (> 2^64) + evaluate_batch / apply_batch mixed u64/BigInt roundtrip
            big_init = tuple(v + (1 << 80) for v in init_uni[:-1]) + (0,)
            r_big = self._assert_json_ffi_parity(pool, p_uni, big_init, (1 << 96) + 19, names_uni.index(10))
            batch = p_fib.evaluate_batch(
                [
                    (tuple(fib_init), 5, ord_fib.index(0)),
                    (tuple(fib_init), 200, ord_fib.index(0)),
                    ((1 << 70, 1 << 71, 0), 10, None),
                ]
            )
            self.assertEqual(batch[0], p_fib.evaluate(fib_init, steps=5, stop_variable=ord_fib.index(0)))
            self.assertEqual(batch[1], p_fib.evaluate(fib_init, steps=200, stop_variable=ord_fib.index(0)))
            self.assertEqual(batch[2].values, p_fib.apply((1 << 70, 1 << 71, 0), steps=10))
            self.assertEqual(p_uni.apply_batch([big_init], steps=(1 << 96) + 19)[0], r_big.values)

        # BitBudget rejection cleanly propagates through binary FFI
        with ba.Pool(max_value_bits=256) as small_pool:
            p_uni_small = small_pool.analyze(pid_uni, limits=l0)
            with self.assertRaisesRegex(ValueError, "bit limit"):
                p_uni_small.apply(init_uni, steps=(1 << 96) + 31337)


if __name__ == "__main__":
    unittest.main()
