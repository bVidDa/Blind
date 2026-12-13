"""Compare single and batched PrimeAtlas searches, including all range scans."""

import argparse

from challenges.common import backend_name, limits_for_mode
from sequence_batches import compare

import blind_tipl as ba


def workloads():
    inputs = [(2, 3, 5), (7, 2, 4), (1, 6, 3), (0, 4, 2), (5, 0, 8)]
    with ba.Pool() as pool:
        prime = pool.analyze(1771, limits=limits_for_mode("l0"))
        composition = [(x, prime.apply(x, steps=2)) for x in inputs]

    direct = [([5, 2], [3, 0]), ([2, 5], [0, 3]), ([4, 4], [0, 0])]
    tensor = [
        ((a, b, c, d), (a if b == 0 else 0, 0, max(0, c - d), max(0, d - c)))
        for a, b, c, d in [(4, 0, 5, 2), (4, 3, 2, 7), (7, 0, 9, 9), (6, 1, 0, 5), (3, 2, 8, 3)]
    ]
    miss = [([1, 2, 3, 4], [12, 32, 31, 34]), ([5, 7, 2, 9], [11, 13, 16, 14]), ([7, 1, 4, 1], [12, 13, 16, 17])]
    return {"direct": [direct], "1771 squared": [composition], "mixed": [direct, tensor, composition, miss]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=21)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    print(f"{backend_name()}, L0 PID 1..10000, {args.rounds} rounds, median us/query")
    groups = workloads()
    reports = ba.inverse_search_primes_batch(groups["mixed"])
    if [r["kind"] for r in reports] != ["SinglePrime", "TensorProduct", "Composition2", "None"]:
        raise AssertionError(reports)
    for name, queries in groups.items():
        for group in (queries, queries * 4):
            compare(
                name, len(group), args.rounds,
                scalar=lambda q=group: [ba.inverse_search_primes(pairs) for pairs in q],
                batch=lambda q=group: ba.inverse_search_primes_batch(q),
            )


if __name__ == "__main__":
    main()
