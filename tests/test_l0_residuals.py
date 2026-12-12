"""Literal parity when a single L0 plan sees different reachable operations."""

import unittest

import blind_tipl as ba
from blind_tipl.oracle import oracle_decode, oracle_evaluate

L0 = ba.Limits(max_depth=0)

# Two drains. If the bridge is unreachable, each drain can advance independently.
DRAIN = (((0, 1), (), (2, 3)), ((3,), (), (1,)))
COUPLED = DRAIN + (
    ((4, 5), (), (6, 7)),
    ((7,), (), (5,)),
    ((1, 5), (8,), (9,)),
    ((10,), (11,), (8,)),
    ((12,), (13,), (11,)),
)


class L0ResidualTests(unittest.TestCase):
    def check_queries(self, ops, queries, *, bits=128):
        pid, order = ba.encode(ops, limits=L0, index_to_name=True)
        tree = oracle_decode(pid, L0)
        for ram in (1 << 20, 1):
            with ba.Pool(max_ram_bytes=ram, max_value_bits=bits) as pool:
                program = pool.analyze(pid, limits=L0)
                for initial, horizon, stop in queries:
                    with self.subTest(ram=ram, initial=initial, horizon=horizon, stop=stop, bits=bits):
                        values = tuple(initial[i] for i in order)
                        sv = None if stop is None else order.index(stop)
                        expected, steps, date, ended = oracle_evaluate(tree, values, horizon, sv)
                        if max(expected).bit_length() > bits:
                            with self.assertRaisesRegex(ValueError, "bit limit exceeded"):
                                program.evaluate(values, horizon, sv)
                            continue
                        result = program.evaluate(values, horizon, sv)
                        self.assertEqual(result.values, expected)
                        self.assertEqual((result.steps, result.terminated), (steps, ended))
                        if ended:
                            self.assertEqual(result.first_zero, ba.StopResult("found", date))
                        elif sv is not None:
                            event = result.first_zero
                            # The short query ends one pass before STOP. A
                            # proof of Never would contradict the literal run.
                            _, _, next_date, _ = oracle_evaluate(tree, values, horizon + 1, sv)
                            self.assertEqual(next_date, horizon + 1)
                            self.assertIn(event, (ba.StopResult("up_to", horizon), ba.StopResult("found", next_date)))

    def test_support_values_and_stop_owner(self):
        # Guard 13 is read-only. When positive, it enables 11 and then 8
        # on successive passes, even though both start at zero.
        a = (37, 2, 0, 0, 35, 3, 0, 0, 0, 0, 1, 0, 1, 0)
        b = a[:-1] + (1,)
        c = (61, 4) + a[2:]
        self.check_queries(COUPLED, (
            (a, 40, 0),
            (a, 40, 4),
            (c, 15, 0),
            (c, 16, 0),
            (b, 40, 1),
            (b, 40, None),
            (a, 40, None),
            (a, 40, 0),
        ))

    def test_replacing_support_releases_previous_residual(self):
        pid, order = ba.encode(COUPLED, limits=L0, index_to_name=True)
        with ba.Pool(max_ram_bytes=32 * 1024) as pool:
            program = pool.analyze(pid, limits=L0)
            usage = []
            for mask in range(4):
                # Toggle only the initial contents of two sinks. This changes
                # the support key while keeping the same reduced program.
                init = (37, 2, mask & 1, 0, 35, 3, mask >> 1, 0, 0, 0, 1, 0, 1, 0)
                values = tuple(init[i] for i in order)
                result = program.evaluate(values, 40, order.index(0))
                self.assertEqual(result.values[order.index(2)], 37 + init[2])
                self.assertEqual(result.values[order.index(6)], 35 + init[6])
                usage.append(pool.stats()["tracked_bytes"])
            self.assertEqual(pool.stats()["evictions"], 0)
            self.assertEqual(len(set(usage)), 1, usage)

    def test_wide_support_above_bit_63(self):
        # The last guard controls a chain feeding the drain. Only that high
        # coordinate changes, so truncating the support would alias the plans.
        ops = DRAIN + (((4,), (), (1,)),) + tuple(
            ((i,), (66,) if i == 65 else (), (i - 1,)) for i in range(5, 66)
        )
        a = (100, 1, 0, 0) + (0,) * 61 + (3, 0)
        b = a[:-1] + (1,)
        self.check_queries(ops, ((a, 110, 0), (b, 110, 0), (a, 110, 0)))

    def test_bit_limit_on_same_support(self):
        # The sink reaches 15 or 16 at STOP. Retry after a failed evaluation.
        a = (13, 1, 2, 0, 11, 1, 0, 0, 0, 0, 1, 0, 1, 0)
        b = a[:2] + (3,) + a[3:]
        for bits in (4, 5):
            self.check_queries(COUPLED, ((a, 20, 0), (b, 20, 0), (a, 20, 0)), bits=bits)
