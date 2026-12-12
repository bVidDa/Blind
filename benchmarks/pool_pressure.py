"""Run one workload per process against the installed blind_tipl backend.

    python benchmarks/pool_pressure.py handles
    python benchmarks/pool_pressure.py stream --kib 512
    python benchmarks/pool_pressure.py seed_db --db fresh.sqlite
    python benchmarks/pool_pressure.py load --db fresh.sqlite --kib 512

elapsed_ms and private_delta_bytes exclude warmup, save and replay. Pool counters
are snapshots before save or replay. Set BLIND_FORCE_CTYPES=1 to test ctypes.
"""

import argparse
import json
import os
from pathlib import Path
from time import perf_counter

import blind_tipl as blind

try:
    import psutil
except ImportError:
    psutil = None


def memory():
    if psutil is None:
        return None, None
    try:
        process = psutil.Process()
        info = process.memory_info()
        private = getattr(info, "private", None)
        if private is None:
            private = process.memory_full_info().uss
        return private, getattr(info, "peak_pagefile", None)
    except (AttributeError, NotImplementedError, OSError, psutil.Error):
        return None, None


def handles(pool, passes):
    for _ in range(passes):
        for pid in range(1, 201):
            program = pool.analyze(pid)
            program.apply([1] * program.width, steps=5)
    return program.program_id


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("case", choices=("handles", "stream", "seed_db", "load"))
    parser.add_argument("--db", type=Path)
    parser.add_argument("--kib", type=int, help="Pool RAM budget in KiB (default: backend default)")
    args = parser.parse_args()
    if args.kib is not None and args.kib <= 0:
        parser.error("--kib must be positive")
    if args.case in ("seed_db", "load") and args.db is None:
        parser.error("--db is required for seed_db and load")
    if args.case == "load" and not args.db.is_file():
        parser.error("load requires an existing database")
    if args.case == "seed_db" and os.path.lexists(args.db):
        parser.error("seed_db requires a new path")

    limits = blind.Limits(max_depth=0)
    result = {"case": args.case, "backend": blind.Pool.__module__, "version": blind.__version__}
    with blind.Pool(max_ram_bytes=args.kib * 1024 if args.kib else None) as pool:
        if args.case == "handles":
            handles(pool, 10)
        before, peak_before = memory()
        start = perf_counter()
        if args.case == "handles":
            result["last_id"] = handles(pool, 500)
        elif args.case == "load":
            result.update(pool.load(args.db))
        else:
            for pid in range(1, 10_001):
                program = pool.analyze(pid, limits=limits)
                program.apply([2] * program.width, steps=20)
        result["elapsed_ms"] = (perf_counter() - start) * 1000
        after, peak_after = memory()
        result["private_bytes"] = after
        result["private_delta_bytes"] = after - before if None not in (before, after) else None
        # Windows exposes the high-water mark of private commit for this process.
        if peak_before is not None and peak_after is not None:
            result["peak_growth_bytes"] = peak_after - peak_before
        result.update(pool.stats())

        if args.case == "seed_db":
            if os.path.lexists(args.db):
                parser.error("refusing to overwrite an existing database")
            start = perf_counter()
            result.update(pool.save(args.db))
            result["save_ms"] = (perf_counter() - start) * 1000
        elif args.case == "load":
            start = perf_counter()
            for pid in range(9901, 10_001):
                pool.analyze(pid, limits=limits)
            result["replay_ms"] = (perf_counter() - start) * 1000
            stats = pool.stats()
            result["replay_hits"] = stats["ir_hits"] - result["ir_hits"]
            result["replay_misses"] = stats["ir_misses"] - result["ir_misses"]
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
