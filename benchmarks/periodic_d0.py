"""Median microseconds per D0 evaluation. Run against each release build.

Use Wave 48 cones and functional / branching controls at three widths.
Cold timings include Pool creation, analysis and teardown, excluding synthesis.
"""
from __future__ import annotations

import argparse
from math import comb
from statistics import median
from time import perf_counter_ns

import blind_tipl as ba


def cone(p, t):
    k, r = divmod(t, p)
    if p == 4:
        return comb(k + 3, 3) + r * k**2 + (r + 1) * k + 1
    if p == 5:
        return (r + 1) * k**2 + r * k + 1
    return k**4 + (r + 1) * k**2 + r + 1


def measure(run, rounds, block):
    times = []
    for i in range(rounds + 4):
        start = perf_counter_ns()
        for j in range(block):
            run(10**9 + i * block + j)
        if i >= 4:
            times.append((perf_counter_ns() - start) / block / 1000)
    return median(times)


def periodic(p, rounds):
    desc = ba.synthesize_sequence([cone(p, i) for i in range(36 if p == 6 else 20)])
    assert desc and desc["limits_mode"] == "d0"
    pid, seed = int(desc["pid"]), tuple(map(int, desc["initial_state"]))
    limits = ba.Limits(max_deltas=0)

    def cold(t):
        with ba.Pool() as fresh:
            return fresh.analyze(pid, limits=limits).apply(seed, steps=t)

    with ba.Pool() as pool:
        prog = pool.analyze(pid, limits=limits)
        for t in range(10**9, 10**9 + p):
            values = prog.apply(seed, steps=t)
            assert values[desc["output_var"]] == cone(p, t) and values == cold(t)
        hot = measure(lambda t: prog.apply(seed, steps=t), rounds, 8)
        print(f"cone_{p}_hot {hot:.4f}")
        print(f"cone_{p}_cold {measure(cold, rounds, 1):.4f}")


def control(n, fork, rounds):
    if fork:
        ops = []
        for i in range(1, n - 1):
            ops.extend([((i,), (), (i - 1, n - 1)), ((n - 1,), (), (i,))])
    else:
        ops = [((i,), (), (i + 1,)) for i in reversed(range(n - 1))] + [((n - 1,), (), (0,))]
    limits = ba.Limits(max_deltas=0)
    pid, order = ba.encode(tuple(ops), limits=limits)
    seed = (1,) * n
    with ba.Pool() as pool:
        prog = pool.analyze(pid, limits=limits)
        values = prog.apply(seed, steps=10**9)
        assert prog.width == n
        if fork:
            # One extra initial unit enters coordinate 1 from the scratch register.
            assert values[order[0]] == sum(comb(10**9, i) for i in range(n - 1)) + (10**9 - 1)
        else:
            assert sum(values) == n
        us = measure(lambda t: prog.apply(seed, steps=t), rounds, 16 if fork else 128)
        print(f"{'chain' if fork else 'functional'}_{n} {us:.4f}")


def shifted_fibonacci(rounds):
    pid, order = ba.encode((((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,))))
    seed = [0] * 3
    seed[order[0]] = seed[order[1]] = 1

    def cold(_):
        with ba.Pool() as pool:
            return pool.analyze(pid).apply(seed, steps=20_000)

    a, b = 1, 1
    for _ in range(20_000):
        a, b = b, a + b
    got = cold(0)
    assert tuple(got[order[i]] for i in range(3)) == (a, b, 0)
    print(f"shifted_fibonacci_cold {measure(cold, rounds, 4):.4f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=31)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    for p in (4, 5, 6):
        periodic(p, args.rounds)
    shifted_fibonacci(args.rounds)
    for n in (12, 19, 48):
        for fork in (False, True):
            control(n, fork, args.rounds)


if __name__ == "__main__":
    main()
