"""Wave 74: 32-Bit Frontier Expedition (2^25 through 2^32 - 1, >= 8,000,000 PIDs).

Reproducible native CLI expedition over 8 L0 octave windows spanning 2^25 through the exact
32-bit ceiling 2^32 - 1 (9,000,000 PIDs total in full mode):
1. Scans every window with `blind_tipl.hunt_prime_frontier(start, size, prove_primes=True)`
   to isolate irreducible L0 primes and measure exact harmonic-band prime density.
2. Runs `blind_tipl.simd_census_l0(start, size)` across every window to record exact
   `ZeroTestCapable` vs `MonotoneSubTuring` and per-engine-class distributions.
3. Builds exact zero-float global `PhaseAtlas` (`blind_tipl.build_phase_atlas`) on discovered
   irreducible primes in every octave to measure Halts / Cycles / Never / Diverges / Open
   phase-space densities and certificate families.
4. Probes `blind_tipl.past_age` on forward-reachable states of discovered primes across every
   octave, isolating genuine finite age-tube exemplars and verifying 100% of them via literal
   forward evaluation (`ap.evaluate(primordial, age).values == target_state`).

Examples:
    python scripts/expedition_32b_v240.py --quick
    python scripts/expedition_32b_v240.py --out out/expedition_32b_v240.json
"""

from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

import blind_tipl as b
from blind_tipl.oracle import oracle_decode, oracle_evaluate

L0 = b.Limits(max_depth=0)

# 8 octave windows spanning 2^25 .. 2^32 - 1 (9,000,000 PIDs total in full mode).
OCTAVE_WINDOWS: tuple[tuple[str, int, int], ...] = (
    ("2^25", 1 << 25, 1_000_000),
    ("2^26", 1 << 26, 1_000_000),
    ("2^27", 1 << 27, 1_000_000),
    ("2^28", 1 << 28, 1_000_000),
    ("2^29", 1 << 29, 1_000_000),
    ("2^30", 1 << 30, 1_000_000),
    ("2^31", 1 << 31, 1_000_000),
    ("2^32-2M", (1 << 32) - 2_000_000, 2_000_000),
)


def fmt_frac_dec(val: Fraction, places: int = 4) -> str:
    """Format an exact Fraction to fixed decimal places using integer arithmetic only."""
    neg = val < 0
    num = -val.numerator if neg else val.numerator
    den = val.denominator
    scale = 10**places
    whole, frac = divmod((num * scale * 2 + den) // (2 * den), scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def frac_from_dict(d: dict[str, Any]) -> Fraction:
    """Parse an exact `{num, den}` ratio dictionary returned by Blind into `Fraction`."""
    return Fraction(int(d["num"]), int(d["den"]))


def fmt_tree(tree: tuple[Any, ...]) -> str:
    """Format a decoded TIPL AST compactly for reproducible exemplar tables."""
    parts: list[str] = []
    for op in tree:
        if isinstance(op, b.Call):
            parts.append(f"CALL ({fmt_tree((op.header,))}) {{ {fmt_tree(op.body)} }}")
        else:
            srcs, guards, dsts = op
            s_s = ",".join(f"x{i}" for i in srcs)
            s_s = f"({s_s})" if len(srcs) > 1 else s_s
            g_s = f" [if {','.join(f'x{g}>0' for g in guards)}]" if guards else ""
            d_s = ",".join(f"x{d}" for d in dsts) if dsts else "0"
            parts.append(f"{s_s}{g_s} -> {d_s}")
    return "; ".join(parts)


def audit_octave(
    pool: b.Pool,
    label: str,
    start: int,
    size: int,
    atlas_sample: int,
    age_sample: int,
) -> dict[str, Any]:
    """Run prime sieve, AVX2 census, PhaseAtlas breakdown, and past_age audit on one window."""
    t0 = time.perf_counter()
    frontier = b.hunt_prime_frontier(start, size, prove_primes=True)
    frontier_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    t1 = time.perf_counter()
    census = b.simd_census_l0(start, size, threads=None, collect_frontier=False)
    census_ms = round((time.perf_counter() - t1) * 1000.0, 3)

    scanned = int(frontier["scanned"])
    primes_count = int(frontier["irreducible_primes"])
    filtered = scanned - primes_count
    density_frac = Fraction(primes_count, scanned) if scanned > 0 else Fraction(0, 1)
    filter_frac = Fraction(filtered, scanned) if scanned > 0 else Fraction(0, 1)
    ztc_count = int(census["zero_test_count"])
    mono_count = int(census["monotone_count"])
    ztc_frac = Fraction(ztc_count, scanned) if scanned > 0 else Fraction(0, 1)

    recorded_primes = [int(p) for p in frontier.get("prime_pids", [])]
    open_primes = [int(p) for p in frontier.get("open_prime_pids", [])]

    # PhaseAtlas survey on discovered irreducible primes.
    atlas_pids = recorded_primes[:atlas_sample]
    t2 = time.perf_counter()
    atlas_built = 0
    atlas_none = 0
    atlas_full_closed = 0
    atlas_has_basin = 0
    total_regions = 0
    sum_halt = Fraction(0, 1)
    sum_cycle = Fraction(0, 1)
    sum_never = Fraction(0, 1)
    sum_div = Fraction(0, 1)
    sum_open = Fraction(0, 1)
    region_phase_counts: Counter[str] = Counter()
    region_cert_counts: Counter[str] = Counter()

    for pid_val in atlas_pids:
        pa = b.build_phase_atlas(pid_val)
        if pa is None:
            atlas_none += 1
            continue
        atlas_built += 1
        total_regions += int(pa["region_count"])
        if pa.get("has_backward_basin"):
            atlas_has_basin += 1
        h_d = frac_from_dict(pa["halt_density"])
        c_d = frac_from_dict(pa["cycle_density"])
        n_d = frac_from_dict(pa["never_density"])
        d_d = frac_from_dict(pa["div_density"])
        o_d = frac_from_dict(pa["open_density"])
        sum_halt += h_d
        sum_cycle += c_d
        sum_never += n_d
        sum_div += d_d
        sum_open += o_d
        if o_d == 0:
            atlas_full_closed += 1
        for reg in pa.get("regions", []):
            region_phase_counts[str(reg["phase"])] += 1
            region_cert_counts[str(reg["cert_kind"])] += 1
    atlas_ms = round((time.perf_counter() - t2) * 1000.0, 3)

    denom = atlas_built if atlas_built > 0 else 1
    mean_halt = sum_halt / denom
    mean_cycle = sum_cycle / denom
    mean_never = sum_never / denom
    mean_div = sum_div / denom
    mean_open = sum_open / denom

    # past_age survey + literal forward evaluation verification on age-tube exemplars.
    t3 = time.perf_counter()
    age_kind_counts: Counter[str] = Counter()
    age_exemplars: list[dict[str, Any]] = []
    verified_exemplars = 0
    failed_verifications = 0
    max_verified_age = 0

    for pid_val in recorded_primes[:age_sample]:
        inf = pool.inspect(pid_val, limits=L0)
        w = int(inf["width"])
        ap = pool.analyze(pid_val, limits=L0)
        # Forward-evolve deterministic asymmetric seeds to land on genuine interior age tubes.
        for shift, stride, steps in ((2, 3, 6), (7, 5, 10), (13, 5, 25)):
            seed = [shift + stride * i for i in range(w)]
            target = [int(v) for v in ap.evaluate(seed, steps).values]
            age_res = b.past_age(pid_val, target)
            kind = str(age_res["kind"])
            age_kind_counts[kind] += 1
            age_raw = age_res.get("age")
            prim_raw = age_res.get("primordial")
            if age_raw is not None and prim_raw is not None:
                age_int = int(age_raw)
                if age_int > 0:
                    prim = [int(x) for x in prim_raw]
                    fwd = [int(v) for v in ap.evaluate(prim, age_int).values]
                    # Independent literal oracle verification + Garden-of-Eden check on primordial.
                    oracle_ok = True
                    if age_int <= 256:
                        cur_oracle = tuple(prim)
                        tree = oracle_decode(pid_val, L0)
                        for _ in range(age_int):
                            cur_oracle = oracle_evaluate(tree, cur_oracle)[0]
                        oracle_ok = list(cur_oracle) == target
                    goe_ok = (
                        b.past_predecessors(pid_val, prim, limits="l0")["in_degree_kind"]
                        == "GardenOfEden"
                    )
                    ok = fwd == target and oracle_ok and goe_ok
                    if ok:
                        verified_exemplars += 1
                        if age_int > max_verified_age:
                            max_verified_age = age_int
                        if len(age_exemplars) < 6 or age_int > age_exemplars[-1]["age"]:
                            age_exemplars.append(
                                {
                                    "window": label,
                                    "pid": pid_val,
                                    "width": w,
                                    "op_count": int(inf["op_count"]),
                                    "kind": kind,
                                    "age": age_int,
                                    "spine_steps": int(age_res.get("spine_steps", 0)),
                                    "accelerated_steps": int(age_res.get("accelerated_steps", 0)),
                                    "primordial": prim,
                                    "target_state": target,
                                    "forward_verified": True,
                                    "tree_str": fmt_tree(b.decode(pid_val, limits=L0)),
                                }
                            )
                            age_exemplars.sort(key=lambda e: (-e["age"], e["pid"]))
                            age_exemplars = age_exemplars[:6]
                    else:
                        failed_verifications += 1
    age_ms = round((time.perf_counter() - t3) * 1000.0, 3)

    return {
        "label": label,
        "start": start,
        "end_exclusive": start + size,
        "size": size,
        "scanned": scanned,
        "prime_sieve": {
            "irreducible_primes": primes_count,
            "prime_density_pct": fmt_frac_dec(density_frac * 100, 4),
            "filter_rate_pct": fmt_frac_dec(filter_frac * 100, 4),
            "strict_reducible": int(frontier["strict_reducible"]),
            "composite": int(frontier["composite"]),
            "passive_sink": int(frontier["passive_sink"]),
            "const_guard": int(frontier["const_guard"]),
            "distinct_strict_classes": int(frontier["distinct_strict_classes"]),
            "proved_primes": int(frontier["proved_primes"]),
            "open_prime_count": len(open_primes),
            "elapsed_ms": frontier_ms,
            "pids_per_sec": int(round(float(frontier["pids_per_sec"]))),
        },
        "simd_census": {
            "used_avx2": bool(census["used_avx2"]),
            "zero_test_capable": ztc_count,
            "zero_test_pct": fmt_frac_dec(ztc_frac * 100, 4),
            "monotone_sub_turing": mono_count,
            "class_counts": dict(census["class_counts"]),
            "elapsed_ms": census_ms,
        },
        "phase_atlas": {
            "primes_sampled": len(atlas_pids),
            "atlases_built": atlas_built,
            "atlases_none": atlas_none,
            "fully_closed_count": atlas_full_closed,
            "has_backward_basin_count": atlas_has_basin,
            "total_regions": total_regions,
            "mean_halt_pct": fmt_frac_dec(mean_halt * 100, 2),
            "mean_cycle_pct": fmt_frac_dec(mean_cycle * 100, 2),
            "mean_never_pct": fmt_frac_dec(mean_never * 100, 2),
            "mean_div_pct": fmt_frac_dec(mean_div * 100, 2),
            "mean_open_pct": fmt_frac_dec(mean_open * 100, 2),
            "region_phase_counts": dict(sorted(region_phase_counts.items())),
            "region_cert_counts": dict(sorted(region_cert_counts.items())),
            "elapsed_ms": atlas_ms,
        },
        "past_age": {
            "primes_probed": min(len(recorded_primes), age_sample),
            "kind_counts": dict(sorted(age_kind_counts.items())),
            "verified_positive_age_probes": verified_exemplars,
            "failed_verifications": failed_verifications,
            "max_verified_age": max_verified_age,
            "exemplars": age_exemplars,
            "elapsed_ms": age_ms,
        },
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Wave 74: 32-Bit L0 Frontier Expedition (2^25 through 2^32 - 1)."
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Fast smoke mode (20,000 PIDs per octave, small atlas/age samples).",
    )
    parser.add_argument(
        "--atlas-sample",
        type=int,
        default=None,
        help="Primes per octave to build global PhaseAtlas on (default: 128, or 12 in --quick).",
    )
    parser.add_argument(
        "--age-sample",
        type=int,
        default=None,
        help="Primes per octave to probe with past_age (default: 512, or 16 in --quick).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output path for structured JSON telemetry.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    atlas_sample = (
        args.atlas_sample if args.atlas_sample is not None else (12 if args.quick else 128)
    )
    age_sample = args.age_sample if args.age_sample is not None else (16 if args.quick else 512)
    windows = [
        (lbl, start, 20_000 if args.quick else size) for (lbl, start, size) in OCTAVE_WINDOWS
    ]

    t_all = time.perf_counter()
    pool = b.Pool()
    reports = [
        audit_octave(pool, lbl, start, size, atlas_sample, age_sample)
        for (lbl, start, size) in windows
    ]
    total_sec = round(time.perf_counter() - t_all, 4)

    tot_scanned = sum(r["scanned"] for r in reports)
    tot_primes = sum(r["prime_sieve"]["irreducible_primes"] for r in reports)
    tot_open = sum(r["prime_sieve"]["open_prime_count"] for r in reports)
    tot_ztc = sum(r["simd_census"]["zero_test_capable"] for r in reports)
    tot_mono = sum(r["simd_census"]["monotone_sub_turing"] for r in reports)
    tot_sieve_ms = round(sum(r["prime_sieve"]["elapsed_ms"] for r in reports), 3)
    tot_census_ms = round(sum(r["simd_census"]["elapsed_ms"] for r in reports), 3)
    tot_atlas_sampled = sum(r["phase_atlas"]["primes_sampled"] for r in reports)
    tot_atlas_built = sum(r["phase_atlas"]["atlases_built"] for r in reports)
    tot_atlas_closed = sum(r["phase_atlas"]["fully_closed_count"] for r in reports)
    tot_age_verified = sum(r["past_age"]["verified_positive_age_probes"] for r in reports)
    tot_age_failed = sum(r["past_age"]["failed_verifications"] for r in reports)

    agg_density = Fraction(tot_primes, tot_scanned) if tot_scanned > 0 else Fraction(0, 1)
    agg_filter = (
        Fraction(tot_scanned - tot_primes, tot_scanned) if tot_scanned > 0 else Fraction(0, 1)
    )
    agg_ztc = Fraction(tot_ztc, tot_scanned) if tot_scanned > 0 else Fraction(0, 1)

    payload: dict[str, Any] = {
        "meta": {
            "engine_version": b.__version__,
            "quick_mode": bool(args.quick),
            "octave_count": len(reports),
            "atlas_sample_per_octave": atlas_sample,
            "age_sample_per_octave": age_sample,
            "total_elapsed_sec": total_sec,
        },
        "totals": {
            "scanned": tot_scanned,
            "irreducible_primes": tot_primes,
            "prime_density_pct": fmt_frac_dec(agg_density * 100, 4),
            "filter_rate_pct": fmt_frac_dec(agg_filter * 100, 4),
            "open_prime_count": tot_open,
            "zero_test_capable": tot_ztc,
            "zero_test_pct": fmt_frac_dec(agg_ztc * 100, 4),
            "monotone_sub_turing": tot_mono,
            "sieve_elapsed_ms": tot_sieve_ms,
            "census_elapsed_ms": tot_census_ms,
            "atlas_primes_sampled": tot_atlas_sampled,
            "atlas_built": tot_atlas_built,
            "atlas_fully_closed": tot_atlas_closed,
            "age_verified_probes": tot_age_verified,
            "age_failed_verifications": tot_age_failed,
        },
        "windows": reports,
    }

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    for r in reports:
        ps = r["prime_sieve"]
        sc = r["simd_census"]
        pa = r["phase_atlas"]
        ag = r["past_age"]
        print(
            f"[{r['label']:>7}] scanned={r['scanned']:>9,} primes={ps['irreducible_primes']:>6,} "
            f"({ps['prime_density_pct']}%) open={ps['open_prime_count']} "
            f"ZTC={sc['zero_test_pct']}% | "
            f"atlas={pa['fully_closed_count']}/{pa['atlases_built']}(of {pa['primes_sampled']}) "
            f"(H={pa['mean_halt_pct']}% C={pa['mean_cycle_pct']}% N={pa['mean_never_pct']}% "
            f"O={pa['mean_open_pct']}%) | "
            f"age_ok={ag['verified_positive_age_probes']} max_age={ag['max_verified_age']} "
            f"fail={ag['failed_verifications']}"
        )
    print(
        f"[TOTAL] scanned={tot_scanned:,} primes={tot_primes:,} "
        f"({payload['totals']['prime_density_pct']}%) open={tot_open} "
        f"ZTC={payload['totals']['zero_test_pct']}% "
        f"sieve={tot_sieve_ms:.1f}ms census={tot_census_ms:.1f}ms "
        f"atlas_closed={tot_atlas_closed}/{tot_atlas_built}(of {tot_atlas_sampled}) "
        f"age_verified={tot_age_verified} (fail={tot_age_failed}) total={total_sec:.2f}s"
    )
    if tot_age_failed != 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
