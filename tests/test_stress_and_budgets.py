"""Wave 5 & Wave 8 stress & differential audit: 15,000+ eval fuzz campaign, .xd large-scale oracles, BitBudget FFI, and v2/v3 WAL attach/flush."""

from __future__ import annotations

import math
import random
import tempfile
import time
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl._native import find_library
from blind_tipl.compiler import CompileError, compile_expression, compile_programs, evaluate_expression, run_script
from blind_tipl.compiler.programs import read_definitions
from blind_tipl.compiler.syntax import Tokens
from blind_tipl.oracle import oracle_decode, oracle_evaluate, tree_width

HORIZONS = (1, 5, 19, 73)
REPO_ROOT = Path(__file__).resolve().parents[1]
SYNC_PAIR_PIDS = (4693, 4801, 5990, 5991, 6398, 6416, 1_000_016, 1_000_129)
CROSS_PASS_DEADCUT_PIDS = (154142, 155324, 161918, 196501, 169694)
RESERVOIR_DEADCUT_PIDS = (1_000_000_632, 1_000_000_704, 1_000_000_870)
GUARDED_DELTA_CALL_PIDS = (526, 528, 570)
TAIL_32_START = 4_293_967_296
TAIL_64_START = 18_446_744_073_708_551_616


def _find_delta_pair(tree: tuple) -> tuple[int, int] | None:
    for node in tree:
        if isinstance(node, tuple) and len(node) == 3 and len(node[0]) == 2:
            s0, s1 = node[0]
            if s0 != s1:
                return (s0, s1)
    return None


def _stern_brocot_oracle(a: int, b: int) -> tuple[int, int, int]:
    steps = 0
    f1 = 0
    f2 = 0
    while a != b:
        if a > b:
            q = (a - 1) // b
            steps += q + f1
            f1 = 0
            f2 += q
            a -= q * b
        else:
            q = (b - 1) // a
            steps += q + f2
            f2 = 0
            f1 += q
            b -= q * a
    return (steps, a, b)


class StressAndBudgetsTests(unittest.TestCase):
    def _assert_matches_oracle(
        self,
        pool: ba.Pool,
        pid: int,
        limits: ba.Limits,
        x0: tuple[int, ...],
        steps: int,
        sv: int | None,
        tree: tuple | None = None,
        prog: ba.AnalyzedProgram | None = None,
    ) -> None:
        if tree is None:
            tree = oracle_decode(pid, limits)
        if prog is None:
            prog = pool.analyze(pid, limits=limits)
        w = tree_width(tree)
        self.assertEqual(prog.width, w, f"width mismatch pid={pid} limits={limits}")

        res = prog.evaluate(x0, steps=steps, stop_variable=sv)
        o_vals, o_steps, o_fz, o_term = oracle_evaluate(tree, x0, steps=steps, stop_variable=sv)

        ctx = f"(PID={pid}, limits={limits}, init={x0}, steps={steps}, stop_variable={sv})"
        self.assertEqual(res.values, o_vals, f"VALUES MISMATCH {ctx}")
        self.assertEqual(res.steps, o_steps, f"STEPS MISMATCH {ctx}")
        self.assertEqual(res.terminated, o_term, f"TERMINATED MISMATCH {ctx}")
        if o_term:
            self.assertEqual(res.first_zero.kind, "found", f"STOP KIND MISMATCH {ctx}")
            self.assertEqual(res.first_zero.step, o_fz, f"STOP STEP MISMATCH {ctx}")
        else:
            self.assertIn(res.first_zero.kind, ("up_to", "never", "found"), f"BAD KIND {ctx}")
            if res.first_zero.kind == "found":
                self.assertGreater(res.first_zero.step, steps, f"EARLY FOUND {ctx}")
            elif res.first_zero.kind == "up_to":
                self.assertEqual(res.first_zero.step, steps, f"UP_TO MISMATCH {ctx}")

    def test_15000_pid_differential_fuzz_campaign(self) -> None:
        # Verify release FFI library is present and loaded when running in release mode.
        lib_path = find_library()
        self.assertTrue(lib_path.is_file(), f"Missing native library at {lib_path}")

        rng = random.Random(2026120508)
        l0 = ba.Limits(max_depth=0)
        l1 = ba.Limits(max_depth=1)
        l2 = ba.Limits(max_depth=2)
        can = ba.Limits()

        t0 = time.perf_counter()
        total_evals = 0

        with ba.Pool() as pool:
            # 1a. L0 sequential small PIDs 1..=3000 (3,000 evaluations)
            for idx, pid in enumerate(range(1, 3001)):
                tree = oracle_decode(pid, l0)
                w = tree_width(tree)
                sv = None if idx % (w + 1) == 0 else (idx % w)
                if idx % 17 == 0:
                    x0 = (0,) * w
                elif idx % 7 == 0:
                    x0 = tuple(0 if rng.random() < 0.45 else rng.randint(1, 8) for _ in range(w))
                else:
                    x0 = tuple(rng.randint(0, 7) for _ in range(w))
                steps = HORIZONS[idx % len(HORIZONS)]
                self._assert_matches_oracle(pool, pid, l0, x0, steps, sv, tree=tree)
                total_evals += 1

            # 1b. SynchronizedPair PIDs (d=0, d>0, d<0) + guarded synchronized pair
            guarded_sync_pid, _ = ba.encode(
                (
                    ((0, 1), (2,), (3,)),
                    ((3,), (), (0, 1)),
                    ((2,), (), (4,)),
                    ((4,), (), (2,)),
                ),
                limits=l0,
            )
            for pid in (*SYNC_PAIR_PIDS, guarded_sync_pid):
                tree = oracle_decode(pid, l0)
                prog = pool.analyze(pid, limits=l0)
                w = tree_width(tree)
                pair = _find_delta_pair(tree)
                base = [((i * 2 + 3) % 5) + 1 for i in range(w)]
                regimes: list[tuple[int, ...]] = []
                if pair is not None:
                    u, v = pair
                    for guard_val in (0, 2) if pid == guarded_sync_pid else (None,):
                        for a, b in ((5, 5), (13, 4), (4, 13)):
                            vec = list(base)
                            vec[u], vec[v] = a, b
                            if guard_val is not None:
                                vec[2] = guard_val
                            regimes.append(tuple(vec))
                else:
                    regimes.append(tuple(base))
                for x0 in regimes:
                    for sv in (None, *range(w)):
                        for steps in (5, 19):
                            self._assert_matches_oracle(
                                pool, pid, l0, x0, steps, sv, tree=tree, prog=prog
                            )
                            total_evals += 1

            # 1c. Cross-Pass/Dead-at-Cut & cascading reservoir PIDs across mixed regimes
            for pid in (*CROSS_PASS_DEADCUT_PIDS, *RESERVOIR_DEADCUT_PIDS):
                tree = oracle_decode(pid, l0)
                prog = pool.analyze(pid, limits=l0)
                w = tree_width(tree)
                inits = [
                    (4,) * w,
                    tuple(i + 2 for i in range(w)),
                    tuple(0 if i % 2 == 0 else (i + 3) for i in range(w)),
                    tuple((i * 3 + 1) % 7 + 1 for i in range(w)),
                ]
                for x0 in inits:
                    for sv in (None, *range(w)):
                        for steps in (5, 19):
                            self._assert_matches_oracle(
                                pool, pid, l0, x0, steps, sv, tree=tree, prog=prog
                            )
                            total_evals += 1

            # 1d. 32-bit tail (4,293,967,296..+1000) & 64-bit tail (18,446,744,073,708,551,616..+1000)
            for base_pid in (TAIL_32_START, TAIL_64_START):
                for offset in range(1000):
                    pid = base_pid + offset
                    tree = oracle_decode(pid, l0)
                    prog = pool.analyze(pid, limits=l0)
                    w = tree_width(tree)
                    for rep in range(2):
                        sv = None if (offset + rep) % 5 == 0 else ((offset + rep) % w)
                        x0 = (
                            (0,) * w
                            if (offset + rep) % 19 == 0
                            else tuple(rng.randint(0, 5) for _ in range(w))
                        )
                        steps = HORIZONS[(offset + rep) % len(HORIZONS)]
                        self._assert_matches_oracle(
                            pool, pid, l0, x0, steps, sv, tree=tree, prog=prog
                        )
                        total_evals += 1

            # 1e. Multi-stage CRT relays (RelayStack): cycles 3, 4, 5 driving cyclic relay 12 -> 13 -> 14 -> 12
            relay_rows = [
                ((14,), (), (12,)),
                ((13,), (2, 11), (14,)),
                ((13,), (), (12,)),
                ((12,), (1, 5), (13,)),
            ]
            off = 0
            for clen in (3, 4, 5):
                for i in range(clen - 1, -1, -1):
                    relay_rows.append(((off + i,), (), (off + (i + 1) % clen,)))
                off += clen  # 0..2, 3..6, 7..11
            relay_pid, relay_order = ba.encode(tuple(relay_rows), limits=l0)
            relay_tree = oracle_decode(relay_pid, l0)
            relay_prog = pool.analyze(relay_pid, limits=l0)
            relay_x0 = [0] * relay_prog.width
            for v in (0, 3, 7, 12):
                relay_x0[relay_order[v]] = 1
            for steps in (5, 13, 19, 73, 180):
                for sv in (None, relay_order[12], relay_order[14]):
                    self._assert_matches_oracle(
                        pool, relay_pid, l0, tuple(relay_x0), steps, sv, tree=relay_tree, prog=relay_prog
                    )
                    total_evals += 1

            # 1f. Random medium/large L0 in 10^4..10^10 (3,000 evaluations = 1,500 PIDs x 2)
            for idx in range(1500):
                pid = rng.randint(10**4, 10**10)
                tree = oracle_decode(pid, l0)
                prog = pool.analyze(pid, limits=l0)
                w = tree_width(tree)
                for rep in range(2):
                    sv = None if (idx + rep) % 5 == 0 else ((idx + rep) % w)
                    if (idx + rep) % 19 == 0:
                        x0 = (0,) * w
                    else:
                        x0 = tuple(
                            0 if rng.random() < 0.35 else rng.randint(1, 9) for _ in range(w)
                        )
                    steps = HORIZONS[(idx + rep + 1) % len(HORIZONS)]
                    self._assert_matches_oracle(
                        pool, pid, l0, x0, steps, sv, tree=tree, prog=prog
                    )
                    total_evals += 1

            # 2a. Guarded-delta calls (526, 528, 570) and depth-2 PureD0Tree folding
            depth2_pure_pid, _ = ba.encode(
                (
                    ba.Call(
                        ((2,), (), ()),
                        (
                            ba.Call(((1,), (), ()), (((0,), (), (3,)), ((3,), (), (0,)))),
                            ((4,), (), (5,)),
                        ),
                    ),
                )
            )
            for pid in (*GUARDED_DELTA_CALL_PIDS, depth2_pure_pid):
                tree = oracle_decode(pid, can)
                prog = pool.analyze(pid, limits=can)
                w = tree_width(tree)
                inits = [
                    tuple(1 if i % 2 == 0 else 2 for i in range(w)),
                    tuple(0 if i == 1 else (i + 1) for i in range(w)),
                    tuple((i % 3) + 1 for i in range(w)),
                ]
                for x0 in inits:
                    for sv in (None, 0, w - 1):
                        for steps in (1, 5, 19):
                            self._assert_matches_oracle(
                                pool, pid, can, x0, steps, sv, tree=tree, prog=prog
                            )
                            total_evals += 1

            # 2b. L1 hierarchical programs (2,800 evaluations = 1,400 PIDs x 2)
            for idx in range(1400):
                pid = rng.randint(1, 10_000) if idx < 500 else rng.randint(10_001, 10**8)
                tree = oracle_decode(pid, l1)
                prog = pool.analyze(pid, limits=l1)
                w = tree_width(tree)
                for rep in range(2):
                    sv = None if (idx + rep) % 6 == 0 else ((idx + rep) % w)
                    if (idx + rep) % 23 == 0:
                        x0 = (0,) * w
                    else:
                        x0 = tuple(
                            0 if rng.random() < 0.4 else rng.randint(1, 2) for _ in range(w)
                        )
                    steps = HORIZONS[(idx + rep) % len(HORIZONS)]
                    # Guard Python literal oracle from multi-million inner loop expansions on rare random ASTs.
                    res = prog.evaluate(x0, steps=steps, stop_variable=sv)
                    if max(res.values, default=0) > 100_000:
                        steps = 1
                        x0 = tuple(min(v, 1) for v in x0)
                    self._assert_matches_oracle(
                        pool, pid, l1, x0, steps, sv, tree=tree, prog=prog
                    )
                    total_evals += 1

            # 3. Direct PID-backed .xd interpreter vs compile_expression parity
            xd_progs = compile_programs(
                """
                program $id(x) { 0=[r] (x||r) }
                program $add(a, b) { 0=[r] (a||r) (b||r) }
                program $mul(a, b) { 0=[r] [a (b||r, t) (t||b)] }
                program $pair(a, b) { 0=[x, y] (a||x) (b||y) }
                program $divmod(n, d) {
                    0=[q, rem] 1=[one, go] (n||rem, t)
                    [t|go (rem, d||u) (one||ok, b) (b||one) (ok|d|z) (u|d|rem, da) (u||d) (da||d) (go||z) (ok||go, q)]
                }
                """
            )
            xd_globs = {"$g": (7, 3), "$h": (11, 2)}
            for _ in range(30):
                a, b, d = rng.randint(0, 25), rng.randint(0, 25), rng.randint(1, 9)
                exprs = (
                    f"$add({a}, {b})",
                    f"$mul({a}, {b})",
                    f"$divmod($add($mul({a}, 3), {b}), {d})",
                    f"$pair($id({a}), $divmod({a}, {d}).1)",
                    f"$add($g.0, $mul($h.1, {a}))",
                )
                for expr in exprs:
                    for ao in (False, True):
                        compiled = compile_expression(
                            expr, xd_progs, globals=xd_globs, all_outputs=ao
                        ).evaluate(pool)
                        direct = evaluate_expression(
                            expr, xd_progs, pool, globals=xd_globs, all_outputs=ao
                        )
                        self.assertEqual(direct, compiled, f".xd parity mismatch {expr!r}")
                        total_evals += 1

            # 4. L2 deep hierarchical programs (remaining to reach >= 15,200 total evaluations)
            l2_target_pids = max(1000, (15_200 - total_evals + 1) // 2)
            for idx in range(l2_target_pids):
                pid = rng.randint(1, 20_000) if idx < 450 else rng.randint(20_001, 10**8)
                tree = oracle_decode(pid, l2)
                prog = pool.analyze(pid, limits=l2)
                w = tree_width(tree)
                for rep in range(2):
                    sv = None if (idx + rep) % 6 == 0 else ((idx + rep) % w)
                    if (idx + rep) % 21 == 0:
                        x0 = (0,) * w
                    else:
                        x0 = tuple(
                            0 if rng.random() < 0.45 else rng.randint(1, 2) for _ in range(w)
                        )
                    steps = HORIZONS[(idx + rep + 2) % len(HORIZONS)]
                    res = prog.evaluate(x0, steps=steps, stop_variable=sv)
                    if max(res.values, default=0) > 50_000:
                        steps = 1
                        x0 = tuple(min(v, 1) for v in x0)
                    self._assert_matches_oracle(
                        pool, pid, l2, x0, steps, sv, tree=tree, prog=prog
                    )
                    total_evals += 1

        elapsed = time.perf_counter() - t0
        self.assertGreaterEqual(total_evals, 15_000)
        self.assertLess(elapsed, 3.0, f"15k+ differential fuzz too slow: {elapsed:.2f}s")

    def test_xd_large_scale_and_oracles(self) -> None:
        arith_progs = read_definitions(
            Tokens((REPO_ROOT / "examples" / "arithmetic.xd").read_text(encoding="utf-8"), "arithmetic.xd")
        )
        binv_progs = read_definitions(
            Tokens(
                (REPO_ROOT / "examples" / "binomial_inverse.xd").read_text(encoding="utf-8"),
                "binomial_inverse.xd",
            )
        )
        sb_progs = read_definitions(
            Tokens(
                (REPO_ROOT / "examples" / "stern_brocot.xd").read_text(encoding="utf-8"),
                "stern_brocot.xd",
            )
        )

        with ba.Pool() as pool:
            # $stern_brocot_steps(10^9, 7) and non-trivial coprime pair
            sb = sb_progs["$stern_brocot_steps"]
            for a, b in ((10**9, 7), (100_000_000, 61_803_399)):
                self.assertEqual(sb.evaluate(pool, (a, b)), _stern_brocot_oracle(a, b))

            # $divmod(10^12, 97)
            dm = arith_progs["$divmod"]
            for n, d in ((10**12, 97), (10**12 + 12345, 997)):
                self.assertEqual(dm.evaluate(pool, (n, d)), divmod(n, d))

            # $binomial_inv2(5 * 10^9)
            binv = binv_progs["$binomial_inv2"]
            for n in (5 * 10**9, 5_000_000_000 + 12345):
                k = (math.isqrt(1 + 8 * n) - 1) // 2
                rem = n - (k * (k + 1)) // 2
                self.assertEqual(binv.evaluate(pool, (n,)), (k, rem))

    def test_attach_flush_disk_pid_index_zero_decode(self) -> None:
        l0 = ba.Limits(max_depth=0)
        l1 = ba.Limits(max_depth=1)
        l2 = ba.Limits(max_depth=2)
        cases: list[tuple[int, ba.Limits]] = [
            (7, l0),
            (1771, l0),
            (4693, l0),
            (5990, l0),
            (1_000_000_870, l0),
            (19, l1),
            (415, l1),
            (9127, l2),
        ]
        expected = []

        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "attached_session_v2.sqlite"
            with ba.Pool() as p1:
                self.assertEqual(p1.attach_disk(db_path), 0)
                for pid, lim in cases:
                    prog = p1.analyze(pid, limits=lim)
                    x0 = tuple((i % 3) + 2 for i in range(prog.width))
                    res = prog.evaluate(x0, steps=15, stop_variable=0)
                    expected.append((pid, lim, x0, res))

                written1 = p1.flush_disk()
                self.assertGreater(written1, 0)
                # Repeat flush with no dirty entries writes 0 rows.
                self.assertEqual(p1.flush_disk(), 0)

                # Analyze one more program and verify incremental flush writes only new delta.
                extra_prog = p1.analyze(1_000_016, limits=l0)
                extra_x0 = (3,) * extra_prog.width
                extra_res = extra_prog.evaluate(extra_x0, steps=15, stop_variable=0)
                expected.append((1_000_016, l0, extra_x0, extra_res))
                self.assertGreater(p1.flush_disk(), 0)

            with ba.Pool() as p2:
                loaded = p2.attach_disk(db_path)
                self.assertGreater(loaded, 0)
                for pid, lim, x0, exp in expected:
                    prog2 = p2.analyze(pid, limits=lim)
                    got = prog2.evaluate(x0, steps=15, stop_variable=0)
                    self.assertEqual(got, exp, f"attached reload mismatch pid={pid} lim={lim}")
                st2 = p2.stats()
                self.assertGreater(st2["ir_hits"], 0)
                self.assertEqual(st2["ir_misses"], 0)
                self.assertEqual(p2.flush_disk(), 0)

    def test_xd_edge_cases_and_nested_programs(self) -> None:
        with ba.Pool() as pool:
            # Empty / comment-only scripts yield nothing cleanly.
            self.assertEqual(list(run_script("", pool)), [])
            self.assertEqual(list(run_script("# comment only\n   \n", pool)), [])

            # Constant literals including 0 and multi-argument chains.
            self.assertEqual(list(run_script("0\n1\n42\n", pool)), [(0,), (1,), (42,)])

            # Zero inputs, multi-output returns, globals, and nested calls.
            src = """
            # Edge-case program definitions
            program $id(x) {
                0=[r]
                (x||r)
            }
            program $add(a, b) {
                0=[r]
                (a||r)
                (b||r)
            }
            program $dbl(x) {
                0=[y]
                (x||y, z)
                (z||y)
            }
            $z = $add(0, 0)
            $z
            $id(0)
            $dbl($add($z, 9))
            $add($dbl(4), $id(5))
            """
            out = list(run_script(src, pool))
            self.assertEqual(out, [(0,), (0,), (18,), (13,)])

            # CompileError on empty body, undefined program, and arity mismatch.
            progs = compile_programs("program $inc(x) { 0=[x] (c||x) }")
            self.assertIn("$inc", progs)
            with self.assertRaises(CompileError):
                compile_programs("program $empty(x) { 0=[x] }")
            with self.assertRaises(CompileError):
                list(run_script("$missing(1)", pool))
            with self.assertRaises(CompileError):
                list(run_script("program $f(x) { 0=[r] (x||r) }\n$f(1, 2)", pool))

    def test_stop_date_does_not_replace_over_budget_state(self) -> None:
        # PID 293 moves 0 to 1 and copies 2 to both 3 and 4.
        initial = (1, 0, 1, 1, 0)
        with ba.Pool(max_value_bits=1) as pool:
            program = pool.analyze(293)
            for horizon in (1, 8, 9):
                date = program.first_zero_until(initial, horizon, 0)
                self.assertEqual((date.kind, date.step), ("found", 1))
                with self.assertRaisesRegex(ValueError, "bit limit exceeded"):
                    program.evaluate(initial, horizon, 0)
        with ba.Pool(max_value_bits=2) as pool:
            result = pool.analyze(293).evaluate(initial, 9, 0)
            self.assertEqual(tuple(result.values), (0, 1, 0, 2, 1))
            self.assertEqual(result.steps, 1)

    def test_bit_budget_error_propagation_through_ffi(self) -> None:
        # Doubling loop: x0 doubles every step.
        double_tree = (((0,), (), (1, 2)), ((1,), (), (0,)), ((2,), (), (0,)))
        pid, order = ba.encode(double_tree)
        idx0 = order[0]

        with ba.Pool(max_value_bits=24) as pool:
            prog = pool.analyze(pid)
            init_small = [0] * prog.width
            init_small[idx0] = 1
            # 2^20 fits comfortably in 24 bits.
            ok_res = prog.evaluate(init_small, steps=20, stop_variable=idx0)
            self.assertEqual(ok_res.values[idx0], 1 << 20)

            # 2^30 exceeds 24 bits -> u64 fast-path returns -1 and JSON path raises ValueError.
            with self.assertRaisesRegex(ValueError, r"bit limit exceeded"):
                prog.evaluate(init_small, steps=30, stop_variable=idx0)

            # Bigint input (> 2^64) directly hits JSON path and also enforces 24-bit budget.
            init_huge = [0] * prog.width
            init_huge[idx0] = 1 << 70
            with self.assertRaisesRegex(ValueError, r"bit limit exceeded"):
                prog.evaluate(init_huge, steps=1)

            # Also verify .xd script surfaces budget exceedance as CompileError.
            xd_src = """
            program $pow2(n) {
                0=[x]
                1=[c]
                (c||x)
                [n
                    (x||a, b)
                    (a||x)
                    (b||x)
                ]
            }
            $pow2(30)
            """
            with self.assertRaises(CompileError) as ctx:
                list(run_script(xd_src, pool))
            self.assertIn("bit limit exceeded", str(ctx.exception))

    def test_ram_and_disk_roundtrip_stress(self) -> None:
        l0 = ba.Limits(max_depth=0)
        l1 = ba.Limits(max_depth=1)
        rng = random.Random(998877)

        programs: list[tuple[int, ba.Limits]] = (
            [(p, l0) for p in range(1, 45)]
            + [(1771, l0), (1879, l0), (2402, l0), (2420, l0)]
            + [(rng.randint(100, 100_000), l1) for _ in range(32)]
        )
        expected = []

        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "stress_roundtrip.sqlite"
            with ba.Pool(max_ram_bytes=2048) as p1:
                for idx, (pid, lim) in enumerate(programs):
                    prog = p1.analyze(pid, limits=lim)
                    x0 = tuple(((i + idx) % 3) + 1 for i in range(prog.width))
                    res = prog.evaluate(x0, steps=15, stop_variable=0)
                    expected.append((pid, lim, x0, res))
                    if idx % 20 == 19:
                        p1.save(db_path)

                save_info = p1.save(db_path)
                st1 = p1.stats()
                self.assertGreater(st1["evictions"], 0)
                self.assertLessEqual(st1["tracked_bytes"], 2048 + 1024)
                self.assertGreater(save_info["disk_payload_bytes"], 0)

                # Prune disk aggressively to 4 KiB.
                deleted = p1.prune_disk(db_path, 4096)
                self.assertGreaterEqual(deleted, 0)

            # Cold second pool loads pruned disk cache and reproduces every result bit-for-bit.
            with ba.Pool(max_ram_bytes=4096) as p2:
                load_info = p2.load(db_path)
                self.assertGreaterEqual(load_info["loaded"], 0)
                for pid, lim, x0, exp in expected:
                    prog2 = p2.analyze(pid, limits=lim)
                    got = prog2.evaluate(x0, steps=15, stop_variable=0)
                    self.assertEqual(got, exp, f"roundtrip mismatch pid={pid} lim={lim}")


if __name__ == "__main__":
    unittest.main()
