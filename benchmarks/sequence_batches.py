"""Run `python benchmarks/sequence_batches.py` with either Blind backend.

Report median microseconds per sequence, prediction window or atlas query.
Each timed call processes the entire group. Atlas times include constructing
and releasing both the pool and index except for the indexed row.
Prediction times exclude synthesis.
"""

import argparse
import random
from statistics import median
from time import perf_counter_ns

from challenges.common import backend_name, limits_for_mode
from challenges.oeis_synthesis import OEIS_CATALOG

import blind_tipl as ba
from blind_tipl.active_lab import _sample_output


def compare(name, size, rounds, **variants):
    order = list(variants)
    expected = variants[order[0]]()
    samples = {key: [] for key in order}
    rng = random.Random(277)
    for i in range(rounds + 1):
        rng.shuffle(order)
        for key in order:
            run = variants[key]
            start = perf_counter_ns()
            got = run()
            elapsed = perf_counter_ns() - start
            if got != expected:
                raise AssertionError(f"{name} returned a different result with {key}")
            del got
            if i:  # Skip the warmup round.
                samples[key].append(elapsed)
    timings = {k: median(v) / (size * 1000) for k, v in samples.items()}
    baseline = next(iter(timings.values()))
    print(f"{name:16} {size:3}  " + "  ".join(
        f"{k}={us:.2f} ({baseline / us:.2f}x)" for k, us in timings.items()
    ))


def recurrence(a, b, x=1, y=1):
    values = [x, y]
    for _ in range(8):
        values.append(a * values[-1] + b * values[-2])
    return tuple(values)


def synthesis(rounds):
    by_id = {e.oeis_id: e.prefix for e in OEIS_CATALOG}
    pair = [by_id["A000045"], by_id["A000032"]]
    groups = {
        "single": pair[:1],
        "Fibonacci/Lucas": pair,
        "same": [recurrence(1, 1, i + 1, 2 * i + 1) for i in range(32)],
        "mixed_4": [recurrence(1 + i % 4, 1, i + 1, 3 * i + 2) for i in range(32)],
        "cycle_5": [recurrence(1 + i % 5, 1, i + 1, 3 * i + 2) for i in range(32)],
        "distinct": [recurrence(a, b) for a in range(1, 5) for b in range(1, 5)],
        "large": [recurrence(1, 1, 2**i, 2**(i + 1) + 7) for i in range(130, 140)],
        "OEIS": [e.prefix for e in OEIS_CATALOG],
    }
    for name, seqs in groups.items():
        compare(
            name, len(seqs), rounds,
            scalar=lambda: [ba.synthesize_sequence(s) for s in seqs],
            uncached=lambda: ba.synthesize_sequences(seqs, max_cache_bytes=0),
            batch=lambda: ba.synthesize_sequences(seqs),
        )


def predictions(rounds):
    with ba.Pool() as pool:
        cases = []
        for entry in OEIS_CATALOG:
            desc = ba.synthesize_sequence(entry.prefix)
            if desc is None:
                continue
            ap = pool.analyze(int(desc["pid"]), limits=limits_for_mode(desc["limits_mode"]))
            init = tuple(map(int, desc["initial_state"]))
            args = ap, init, desc["output_var"], len(entry.prefix), len(entry.hidden)
            if _sample_output(*args) != entry.hidden:
                raise AssertionError(f"Unseen terms differ for {entry.oeis_id}")
            cases.append(args)

        def independent():
            return [
                tuple(int(ap.apply(init, steps=start + k)[out]) for k in range(count))
                for ap, init, out, start, count in cases
            ]

        compare("OEIS predictions", len(cases), rounds, independent=independent,
                trajectory=lambda: [_sample_output(*args) for args in cases])


PREFIXES = ((), (0,), (1,), (2,), (0, 0), (1, 2), (2, 3), (3, 4), (1, 2, 3), (99,))


def queries(reuse, batch=False):
    limits = ba.Limits(max_depth=0)
    prefixes = PREFIXES
    with ba.Pool() as pool:
        if reuse:
            atlas = ba.SequenceAtlas(limits=limits)
            if atlas.index_range(pool, start=1, count=400) != 400:
                raise AssertionError("Incomplete atlas")
            if batch:
                return atlas.query_orbit_batch((1, 1), prefixes, max_results=5)
            return [atlas.query_orbit((1, 1), prefix=p, max_results=5) for p in prefixes]
        return [
            ba.search_sequence(pool=pool, limits=limits, count=400, seed=(1, 1), prefix=p, max_results=5)
            for p in prefixes
        ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=21)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    print(f"{backend_name()}, {args.rounds} rounds, median us/item, speedup vs first column")
    synthesis(args.rounds)
    predictions(args.rounds)
    compare("L0 atlas", 10, args.rounds, rebuild=lambda: queries(False), reuse=lambda: queries(True),
            batch=lambda: queries(True, batch=True))
    with ba.Pool() as pool:
        atlas = ba.SequenceAtlas(limits=ba.Limits(max_depth=0))
        assert atlas.index_range(pool, count=4000) == 4000
        compare("L0 indexed", len(PREFIXES), args.rounds,
                scalar=lambda: [atlas.query_orbit((1, 1), prefix=p, max_results=5) for p in PREFIXES],
                batch=lambda: atlas.query_orbit_batch((1, 1), PREFIXES, max_results=5))


if __name__ == "__main__":
    main()
