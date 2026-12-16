"""Differential audit & head-to-head benchmark: `blind-cone` (Rust) vs `pycddlib` (`cdd.gmp`).

Reads `legacy_pid_system` strictly in read-only mode (in-memory only) to extract real
`(delta, path)` workloads, checks 100% exact parity against `cdd.gmp`, and measures:
  1. Real `_delta_sign` misses: `cdd.gmp` vs `blind-cone` (per-call PyO3 & pure Rust batch).
  2. End-to-end `legacy_pid_system.analyze.iterate` with monkey-patched `_delta_sign` + exact
     tree/cycle equality verification.
  3. Adversarial / forced / infeasible / multi-EQ stress suite (dims 2..8).
  4. `legacy_pid_system.domains.RationalCone.intersect_path` vs stateful `PathCone`.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import os
import random
import sys
import time
from typing import Any

import blind_tipl as bt


def _load_legacy(legacy_parent: str):
    if legacy_parent not in sys.path:
        sys.path.insert(0, legacy_parent)
    import legacy_pid_system.analyze as legacy_analyze  # type: ignore
    from legacy_pid_system.domains import RationalCone  # type: ignore

    return legacy_analyze, RationalCone


def _cdd_possibilities(legacy_analyze: Any, delta: tuple[int, ...], path: tuple[tuple[tuple[int, ...], int], ...]) -> tuple[bool, bool, bool]:
    """Exact 3-LP reference oracle using legacy `cdd.gmp` (`_lp_feasible`)."""
    n = len(delta)
    rows = legacy_analyze._path_constraints(path, n)
    neg = (-1, *(-v for v in delta))
    pos = (-1, *delta)
    z_pos = (0, *delta)
    z_neg = (0, *(-v for v in delta))
    can_lt = bool(legacy_analyze._lp_feasible(rows + (neg,), n))
    can_gt = bool(legacy_analyze._lp_feasible(rows + (pos,), n))
    if can_lt and can_gt:
        return (True, True, True)
    can_eq = bool(legacy_analyze._lp_feasible(rows + (z_pos, z_neg), n))
    return (can_lt, can_eq, can_gt)


def collect_real_queries(legacy_analyze: Any, pids: list[int], max_steps: int) -> list[tuple[tuple[int, ...], tuple[tuple[tuple[int, ...], int], ...], int | None]]:
    orig = legacy_analyze._delta_sign.__wrapped__
    collected: list[tuple[tuple[int, ...], tuple[tuple[tuple[int, ...], int], ...], int | None]] = []

    def recorder(delta_key, path):
        if not path:
            return None
        res = orig(delta_key, path)
        collected.append((delta_key, path, res))
        return res

    saved = legacy_analyze._delta_sign
    legacy_analyze._delta_sign = lru_cache(maxsize=200_000)(recorder)
    legacy_analyze.clear_caches()
    try:
        for pid in pids:
            try:
                legacy_analyze.iterate(pid, max_steps=max_steps, detect_cycles=True)
            except OverflowError:
                pass
    finally:
        legacy_analyze._delta_sign = saved
        legacy_analyze.clear_caches()
    return collected


def build_adversarial_suite(seed: int = 20261212) -> list[tuple[tuple[int, ...], tuple[tuple[tuple[int, ...], int], ...]]]:
    rng = random.Random(seed)
    cases: list[tuple[tuple[int, ...], tuple[tuple[tuple[int, ...], int], ...]]] = []

    # Handcrafted tricky / degenerate / forced / multi-EQ / big-int cases
    cases.extend([
        ((3, -5), (((1, -2), 3),)),
        ((3, -6), (((1, -2), 2),)),
        ((2, -1), (((1, -1), 3), ((1, -1), 1))),  # infeasible boundary
        ((1, 0, -1), (((1, -1, 0), 3), ((0, 1, -1), 3))),  # forced GT 3D
        ((1, -2, 1), (((1, -1, 0), 3), ((0, 1, -1), 3), ((-1, 0, 1), 3))),  # infeasible 3D cycle
        ((1, 0, -3), (((1, -1, -1), 2), ((0, 1, -2), 3))),  # EQ reduces 3D->2D, forced GT
        ((1, -1, 0), (((1, 1, 1), 2),)),  # contradictory EQ on x > 0
        ((0, 0, 1, -1), (((1, -1, 0, 0), 3), ((1, -1, 0, 0), 1))),  # disconnected infeasible
        ((1, 0, 0, -1), (((1, -1, 0, 0), 3), ((0, 1, -1, 0), 3), ((0, 0, 1, -1), 3))),  # 4D transitivity
        ((1, 0, 0, 0, -4), (((1, -1, -1, 0, 0), 2), ((0, 0, 1, -1, -1), 2), ((0, 1, 0, -2, 0), 3), ((0, 0, 0, 1, -1), 3))),
        ((10**12, 0, -10**12), (((10**12, -(10**12 + 1), 0), 3), ((0, 10**12 + 3, -(10**12)), 3))),
    ])

    # Randomized cases across dimensions 2..7 (mix of GT/LT/EQ + forced + infeasible)
    for dim, count in ((2, 120), (3, 150), (4, 150), (5, 100), (6, 60), (7, 30)):
        for _ in range(count):
            plen = rng.randint(1, min(7, dim + 2))
            path = []
            for _ in range(plen):
                v = tuple(rng.randint(-4, 4) for _ in range(dim))
                b = rng.choices((1, 2, 3), weights=(4, 1, 4))[0]
                path.append((v, b))
            delta = tuple(rng.randint(-4, 4) for _ in range(dim))
            cases.append((delta, tuple(path)))
    return cases


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--legacy-parent",
        default=os.environ.get("BLIND_LEGACY_PARENT", "../legacy_pid_system"),
        help="Parent directory containing `legacy_pid_system`.",
    )
    parser.add_argument("--max-steps", type=int, default=14)
    args = parser.parse_args()

    legacy_analyze, RationalCone = _load_legacy(args.legacy_parent)
    pids = (
        list(range(1, 2001))
        + list(range(10_000, 10_250))
        + list(range(100_000, 100_250))
        + list(range(999_985, 1_000_001))
    )

    print("=== 1. Collecting real (delta, path) misses from legacy_pid_system ===")
    real_queries = collect_real_queries(legacy_analyze, pids, args.max_steps)
    print(f"Collected {len(real_queries)} real non-empty `_delta_sign` misses from {len(pids)} PIDs.")

    # Verify 100% parity on real queries (stateless fast, stateless strict, PathCone)
    mismatches = 0
    for idx, (delta, path, expected) in enumerate(real_queries):
        got_fast = bt.resolve_delta_sign(delta, path, True)
        got_strict = bt.resolve_delta_sign(delta, path, False)
        cone_poss = bt.PathCone.positive_orthant(len(delta)).intersect_path(path).query_sign(delta)
        cone_forced = 1 if cone_poss == (True, False, False) else 2 if cone_poss == (False, True, False) else 3 if cone_poss == (False, False, True) else (0 if cone_poss == (False, False, False) else None)
        if got_fast != expected or got_strict != expected or cone_forced != expected:
            print(f"MISMATCH real #{idx}: expected={expected} fast={got_fast} strict={got_strict} cone={cone_forced}")
            mismatches += 1
            if mismatches >= 5:
                break
    assert mismatches == 0, f"Found {mismatches} mismatches on real queries!"
    print(f"Real query parity (cdd.gmp == blind-cone fast == strict == PathCone): {len(real_queries)}/{len(real_queries)} EXACT MATCH")

    # Head-to-head timing on real misses (uncached!)
    orig_cdd = legacy_analyze._delta_sign.__wrapped__
    raw_pairs = [(d, p) for d, p, _ in real_queries]

    t0 = time.perf_counter_ns()
    for d, p in raw_pairs:
        orig_cdd(d, p)
    cdd_ns = time.perf_counter_ns() - t0

    t0 = time.perf_counter_ns()
    for d, p in raw_pairs:
        bt.resolve_delta_sign(d, p, True)
    py_call_ns = time.perf_counter_ns() - t0

    # Pure Rust batch timing (best of 5 runs to minimize jitter)
    best_rust_ns = None
    for _ in range(5):
        res_batch, rust_ns = bt.resolve_delta_sign_batch(raw_pairs, True)
        assert res_batch == [exp for _, _, exp in real_queries]
        if best_rust_ns is None or rust_ns < best_rust_ns:
            best_rust_ns = rust_ns

    n_q = max(1, len(raw_pairs))
    print("\n=== 2. Head-to-Head Latency on Real `_delta_sign` Misses (uncached) ===")
    print(f"  cdd.gmp (Python -> GMP):       {cdd_ns/1e6:8.2f} ms  ({cdd_ns/n_q/1e3:7.2f} us/query)")
    print(f"  blind-cone (PyO3 per-call):    {py_call_ns/1e6:8.2f} ms  ({py_call_ns/n_q/1e3:7.3f} us/query) -> {cdd_ns/max(1,py_call_ns):6.1f}x faster")
    print(f"  blind-cone (pure Rust kernel): {best_rust_ns/1e6:8.2f} ms  ({best_rust_ns/n_q:7.1f} ns/query) -> {cdd_ns/max(1,best_rust_ns):6.1f}x faster")

    print("\n=== 3. Adversarial / Forced / Degenerate / Multi-EQ Audit (dims 2..7) ===")
    adv = build_adversarial_suite()
    adv_counts = Counter()
    t_cdd_adv = 0
    t_cone_adv = 0
    for idx, (delta, path) in enumerate(adv):
        t0 = time.perf_counter_ns()
        ref = _cdd_possibilities(legacy_analyze, delta, path)
        t_cdd_adv += time.perf_counter_ns() - t0

        t0 = time.perf_counter_ns()
        got = bt.query_sign_possibilities(delta, path, False)
        t_cone_adv += time.perf_counter_ns() - t0

        cone_got = bt.PathCone.positive_orthant(len(delta)).intersect_path(path).query_sign(delta)
        if got != ref or cone_got != ref:
            raise AssertionError(
                f"ADVERSARIAL MISMATCH #{idx}: dim={len(delta)} delta={delta} path={path} "
                f"cdd={ref} stateless={got} cone={cone_got}"
            )
        adv_counts[ref] += 1

    _, adv_rust_ns = bt.resolve_delta_sign_batch(adv, False)
    print(f"Adversarial parity: {len(adv)}/{len(adv)} EXACT MATCH")
    print(f"  Outcome distribution: {dict(adv_counts)}")
    print(f"  cdd.gmp total:         {t_cdd_adv/1e6:8.2f} ms ({t_cdd_adv/len(adv)/1e3:7.2f} us/query)")
    print(f"  blind-cone PyO3 call:  {t_cone_adv/1e6:8.2f} ms ({t_cone_adv/len(adv)/1e3:7.3f} us/query) -> {t_cdd_adv/max(1,t_cone_adv):6.1f}x faster")
    print(f"  blind-cone pure Rust:  {adv_rust_ns/1e6:8.2f} ms ({adv_rust_ns/len(adv):7.1f} ns/query) -> {t_cdd_adv/max(1,adv_rust_ns):6.1f}x faster")

    print("\n=== 4. Stateful Cone Benchmark: `RationalCone.intersect_path` (cdd.gmp) vs `PathCone` ===")
    cone_cases = [c for c in adv if 2 <= len(c[0]) <= 5][:150]
    t0 = time.perf_counter_ns()
    ref_cones = []
    for delta, path in cone_cases:
        rc = RationalCone.positive_orthant(len(delta)).intersect_path(path)
        ref_cones.append((rc.empty, rc.sign_possibilities(delta)))
    rc_ns = time.perf_counter_ns() - t0

    t0 = time.perf_counter_ns()
    got_cones = []
    for delta, path in cone_cases:
        pc = bt.PathCone.positive_orthant(len(delta)).intersect_path(path)
        got_cones.append((pc.is_empty, pc.query_sign(delta)))
    pc_ns = time.perf_counter_ns() - t0

    assert got_cones == ref_cones, "RationalCone vs PathCone mismatch!"
    print(f"RationalCone == PathCone parity: {len(cone_cases)}/{len(cone_cases)} EXACT MATCH")
    print(f"  RationalCone (cdd.gmp): {rc_ns/1e6:8.2f} ms ({rc_ns/len(cone_cases)/1e3:7.2f} us/path)")
    print(f"  PathCone (blind-cone):  {pc_ns/1e6:8.2f} ms ({pc_ns/len(cone_cases)/1e3:7.3f} us/path) -> {rc_ns/max(1,pc_ns):6.1f}x faster")

    print("\n=== 5. End-to-End `legacy_pid_system.analyze.iterate` Drop-In Comparison ===")
    e2e_pids = list(range(1, 1501)) + list(range(100_000, 100_150)) + list(range(999_985, 1_000_001))
    saved_fn = legacy_analyze._delta_sign

    legacy_analyze.clear_caches()
    t0 = time.perf_counter()
    ref_out = []
    for pid in e2e_pids:
        try:
            r = legacy_analyze.iterate(pid, max_steps=12, detect_cycles=True)
            ref_out.append((pid, r["global_cycle"], legacy_analyze._row_fingerprint(r["last_row"])))
        except OverflowError:
            ref_out.append((pid, "overflow", 0))
    t_cdd_e2e = time.perf_counter() - t0

    @lru_cache(maxsize=200_000)
    def fast_delta_sign(delta_key, path):
        if not path:
            return None
        res = bt.resolve_delta_sign(delta_key, path, True)
        return None if res == 0 else res

    legacy_analyze._delta_sign = fast_delta_sign
    legacy_analyze.clear_caches()
    t0 = time.perf_counter()
    got_out = []
    try:
        for pid in e2e_pids:
            try:
                r = legacy_analyze.iterate(pid, max_steps=12, detect_cycles=True)
                got_out.append((pid, r["global_cycle"], legacy_analyze._row_fingerprint(r["last_row"])))
            except OverflowError:
                got_out.append((pid, "overflow", 0))
    finally:
        legacy_analyze._delta_sign = saved_fn
        legacy_analyze.clear_caches()
    t_cone_e2e = time.perf_counter() - t0

    assert got_out == ref_out, "End-to-end iterate output differed!"
    print(f"End-to-end `iterate(12)` on {len(e2e_pids)} PIDs: 100% BIT-IDENTICAL TREES & CYCLES")
    print(f"  cdd.gmp backend:    {t_cdd_e2e:.3f} s")
    print(f"  blind-cone backend: {t_cone_e2e:.3f} s -> {t_cdd_e2e/max(1e-9,t_cone_e2e):.2f}x end-to-end")


if __name__ == "__main__":
    main()
