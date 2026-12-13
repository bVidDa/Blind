"""Wave 58: 28-30 Bit Prime Frontier Expedition (`Prime Sieve` + `ZeroTestCapable` + Lean 4 / Z3).

Reproducible CLI benchmark & audit over exact L0 PID windows `[2^b, 2^b + N)` for `b in {28, 29, 30}`:
1. Scans each window with `blind_tipl.hunt_prime_frontier(start, size, prove_primes=True)` to filter
   reducible/composite/passive-sink/const-guard PIDs (>99% exact reduction) and isolate irreducible primes.
2. Runs `blind_tipl.simd_census_l0(start, size, threads=0)` to record exact `ZeroTestCapable` vs
   `MonotoneSubTuring` counts across each window.
3. Audits irreducible primes (including 100% of any `open_prime_pids` from `hunt_prime_frontier`)
   against deterministic probe seeds via `prime_decompose`, `first_zero_until`, and
   `prove_never(..., lean4=True, smt2=True)` with Lean 4 zero-axiom/zero-sorry and live Z3 verification.
4. Reports any genuinely open prime cryptids objectively with zero hype.

Examples:
    python scripts/expedition_28b_30b.py --quick
    python scripts/expedition_28b_30b.py --windows 28,29,30 --size 500000 --out out/exp_28b_30b.json
"""

from __future__ import annotations

import argparse
import json
import re
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

import blind_tipl as b

try:
    import z3
except ImportError:  # pragma: no cover
    z3 = None  # type: ignore[assignment]

L0 = b.Limits(max_depth=0)

SMALL_PRIMES: tuple[int, ...] = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
)

PROBE_SEED_NAMES: tuple[str, ...] = (
    "sym2",
    "asym32",
    "primes",
    "mixed_1641",
)


def build_probe_vectors(width: int) -> list[tuple[str, list[int]]]:
    """Deterministic probe seeds for exact stopping-time & prove_never audit at width `w`."""
    if width <= 0:
        return []
    sym2 = [2] * width
    asym32 = [3] + [2] * (width - 1)
    primes = [
        SMALL_PRIMES[i] if i < len(SMALL_PRIMES) else 73 + 2 * (i - len(SMALL_PRIMES))
        for i in range(width)
    ]
    base_mixed = (1, 6, 4, 1, 2, 3, 5, 7)
    mixed = [base_mixed[i % len(base_mixed)] for i in range(width)]
    return [
        ("sym2", sym2),
        ("asym32", asym32),
        ("primes", primes),
        ("mixed_1641", mixed),
    ]


def fmt_tree(tree: tuple[Any, ...]) -> str:
    """Format a decoded TIPL AST compactly for reproducible audit records."""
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


def fmt_frac_dec(val: Fraction, places: int = 4) -> str:
    """Format an exact Fraction to fixed decimal places using integer arithmetic only."""
    neg = val < 0
    num = -val.numerator if neg else val.numerator
    den = val.denominator
    scale = 10**places
    whole, frac = divmod((num * scale * 2 + den) // (2 * den), scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def check_lean4_clean(lean_src: str) -> tuple[bool, bool, int]:
    """Verify emitted Lean 4 proof has zero `axiom` and zero `sorry` on code lines."""
    lines = lean_src.splitlines()
    code_text = "\n".join(ln.split("--", 1)[0] for ln in lines)
    zero_axiom = re.search(r"\baxiom\b", code_text) is None
    zero_sorry = re.search(r"\bsorry\b", code_text) is None
    return zero_axiom, zero_sorry, len(lines)


def verify_smt2_z3(smt2_src: str) -> list[str]:
    """Verify every `(push 1)...(check-sat)...(pop 1)` VC block via live `z3.Solver()`."""
    if z3 is None or not smt2_src.strip():
        return []
    header: list[str] = []
    blocks: list[str] = []
    cur: list[str] | None = None
    for ln in smt2_src.splitlines():
        s = ln.strip()
        if s == "(push 1)":
            cur = []
        elif s == "(pop 1)" and cur is not None:
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            header.append(ln)
    hdr = "\n".join(header)
    out: list[str] = []
    for blk in blocks:
        solver = z3.Solver()
        solver.from_string(hdr + "\n" + blk)
        out.append(str(solver.check()))
    return out


def audit_window(
    pool: b.Pool,
    bits: int,
    size: int,
    max_steps: int,
    max_primes_to_audit: int,
) -> dict[str, Any]:
    """Scan and audit exact window `[2^bits, 2^bits + size)`."""
    start = 1 << bits
    end_exclusive = start + size

    t0 = time.perf_counter()
    frontier = b.hunt_prime_frontier(start, size, prove_primes=True)
    frontier_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    t1 = time.perf_counter()
    census = b.simd_census_l0(start, size, threads=None, collect_frontier=False)
    census_ms = round((time.perf_counter() - t1) * 1000.0, 3)

    scanned = int(frontier["scanned"])
    primes_count = int(frontier["irreducible_primes"])
    filtered = scanned - primes_count
    filter_frac = Fraction(filtered, scanned) if scanned > 0 else Fraction(0, 1)

    # Always audit 100% of frontier open_prime_pids, plus up to `max_primes_to_audit` recorded primes.
    open_from_frontier = [int(p) for p in frontier.get("open_prime_pids", [])]
    recorded_primes = [int(p) for p in frontier.get("prime_pids", [])]
    audit_pids: list[int] = list(dict.fromkeys(open_from_frontier + recorded_primes))
    if max_primes_to_audit > 0 and len(audit_pids) > max_primes_to_audit:
        # Keep all open_from_frontier first, then earliest recorded primes.
        keep = list(open_from_frontier)
        seen = set(keep)
        for p in recorded_primes:
            if len(keep) >= max_primes_to_audit:
                break
            if p not in seen:
                keep.append(p)
                seen.add(p)
        audit_pids = keep

    halted_pairs = 0
    proven_pairs = 0
    lean4_clean_count = 0
    z3_unsat_certs = 0
    z3_total_vcs = 0
    axiom_counts: Counter[str] = Counter()
    prime_engine_counts: Counter[str] = Counter()
    open_prime_cryptids: list[dict[str, Any]] = []
    verified_prime_closures: list[dict[str, Any]] = []

    for pid_val in audit_pids:
        decomp = b.prime_decompose(pid_val)
        if not decomp["factorization"]["is_irreducible_prime"]:
            continue
        inf = pool.inspect(pid_val, limits=L0)
        ap = pool.analyze(pid_val, limits=L0)
        w = int(inf["width"])
        eng_classes = [str(c["engine_class"]) for c in inf["components"]]
        for ec in eng_classes:
            prime_engine_counts[ec] += 1
        tree_str = fmt_tree(b.decode(pid_val, limits=L0))

        for seed_name, probe in build_probe_vectors(w):
            fz = ap.first_zero_until(probe, max_steps, 0)
            if fz.kind == "found":
                halted_pairs += 1
                continue
            pr = b.prove_never(pid_val, probe, 0, limits=L0, lean4=True, smt2=True)
            if pr is not None:
                proven_pairs += 1
                ax = next(iter(pr["certificate"]["axiom"].keys()))
                axiom_counts[ax] += 1
                lean_src = pr.get("lean4") or ""
                smt2_src = pr.get("smt2") or ""
                z_ax, z_sorry, lean_lines = check_lean4_clean(lean_src)
                lean_ok = z_ax and z_sorry and lean_lines > 0
                if lean_ok:
                    lean4_clean_count += 1
                z3_res = verify_smt2_z3(smt2_src)
                z3_ok = bool(z3_res) and all(r == "unsat" for r in z3_res)
                if z3_ok:
                    z3_unsat_certs += 1
                    z3_total_vcs += len(z3_res)
                if len(verified_prime_closures) < 16:
                    verified_prime_closures.append(
                        {
                            "pid": pid_val,
                            "width": w,
                            "op_count": int(inf["op_count"]),
                            "strict_hash": decomp["strict"]["strict_hash"],
                            "seed": seed_name,
                            "probe": probe,
                            "first_zero_kind": fz.kind,
                            "axiom": ax,
                            "lean4_clean": lean_ok,
                            "lean4_lines": lean_lines,
                            "z3_results": z3_res,
                            "z3_all_unsat": z3_ok if z3 is not None else None,
                        }
                    )
            else:
                open_prime_cryptids.append(
                    {
                        "pid": pid_val,
                        "bits": pid_val.bit_length(),
                        "width": w,
                        "op_count": int(inf["op_count"]),
                        "strict_hash": decomp["strict"]["strict_hash"],
                        "quotient_hash": inf["quotient_hash"],
                        "engine_classes": eng_classes,
                        "tree_str": tree_str,
                        "seed": seed_name,
                        "probe": probe,
                        "first_zero_kind": fz.kind,
                        "max_steps": max_steps,
                    }
                )

    nonhalting = proven_pairs + len(open_prime_cryptids)
    closure_frac = Fraction(proven_pairs, nonhalting) if nonhalting > 0 else Fraction(1, 1)

    return {
        "bits": bits,
        "window_range": f"[{start}, {end_exclusive})",
        "start": start,
        "end_exclusive": end_exclusive,
        "size": size,
        "scanned": scanned,
        "prime_sieve": {
            "strict_reducible": int(frontier["strict_reducible"]),
            "composite": int(frontier["composite"]),
            "passive_sink": int(frontier["passive_sink"]),
            "const_guard": int(frontier["const_guard"]),
            "irreducible_primes": primes_count,
            "distinct_strict_classes": int(frontier["distinct_strict_classes"]),
            "proved_on_default_probe": int(frontier["proved_primes"]),
            "open_on_default_probe_count": len(open_from_frontier),
            "filter_rate_exact": f"{filter_frac.numerator}/{filter_frac.denominator}",
            "filter_rate_pct": fmt_frac_dec(filter_frac * 100, 4),
            "elapsed_ms": frontier_ms,
        },
        "monotonicity_census": {
            "used_avx2": bool(census["used_avx2"]),
            "monotone_count": int(census["monotone_count"]),
            "zero_test_capable_count": int(census["zero_test_count"]),
            "class_counts": dict(census["class_counts"]),
            "elapsed_ms": census_ms,
        },
        "prime_audit": {
            "primes_audited": len(audit_pids),
            "probe_seeds": list(PROBE_SEED_NAMES),
            "max_steps": max_steps,
            "halted_pairs": halted_pairs,
            "proven_nonhalting_pairs": proven_pairs,
            "open_prime_cryptid_pairs": len(open_prime_cryptids),
            "closure_rate_exact": f"{closure_frac.numerator}/{closure_frac.denominator}",
            "closure_rate_pct": fmt_frac_dec(closure_frac * 100, 2),
            "lean4_clean_certs": lean4_clean_count,
            "z3_available": z3 is not None,
            "z3_unsat_certs": z3_unsat_certs,
            "z3_total_vcs_unsat": z3_total_vcs,
            "axiom_counts": dict(sorted(axiom_counts.items())),
            "prime_engine_classes": dict(sorted(prime_engine_counts.items())),
            "sample_verified_closures": verified_prime_closures,
            "open_prime_cryptids": open_prime_cryptids,
        },
    }


def parse_windows(spec: str) -> list[int]:
    out: list[int] = []
    for tok in spec.split(","):
        s = tok.strip()
        if not s:
            continue
        val = int(s)
        if val < 1 or val > 62:
            raise argparse.ArgumentTypeError(f"window bit exponent must be in 1..62, got {val}")
        out.append(val)
    if not out:
        raise argparse.ArgumentTypeError("at least one window bit exponent is required")
    return out


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Wave 58: 28-30 Bit Prime Frontier Expedition (Prime Sieve + Lean 4 / Z3)."
    )
    parser.add_argument(
        "--windows",
        type=parse_windows,
        default=parse_windows("28,29,30"),
        help="Comma-separated bit exponents b for windows [2^b, 2^b + size) (default: 28,29,30).",
    )
    parser.add_argument(
        "--size",
        type=int,
        default=None,
        help="PIDs to scan per window (default: 500000, or 10000 when --quick is set).",
    )
    parser.add_argument(
        "--max-steps",
        type=int,
        default=None,
        help="Step horizon for first_zero_until audit (default: 2000, or 500 when --quick is set).",
    )
    parser.add_argument(
        "--max-primes-audit",
        type=int,
        default=None,
        help="Max recorded primes per window to deep-audit (0 = all; default: 256, or 24 in --quick).",
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Fast CI verification mode (size=10000, max_steps=500, max_primes_audit=24).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output path for structured JSON report.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    size = args.size if args.size is not None else (10_000 if args.quick else 500_000)
    max_steps = args.max_steps if args.max_steps is not None else (500 if args.quick else 2_000)
    max_audit = (
        args.max_primes_audit if args.max_primes_audit is not None else (24 if args.quick else 256)
    )

    t_all = time.perf_counter()
    pool = b.Pool()
    window_reports = [
        audit_window(pool, bits, size, max_steps, max_audit) for bits in args.windows
    ]
    total_sec = round(time.perf_counter() - t_all, 4)

    tot_scanned = sum(w["scanned"] for w in window_reports)
    tot_primes = sum(w["prime_sieve"]["irreducible_primes"] for w in window_reports)
    tot_filtered = tot_scanned - tot_primes
    tot_filter_frac = Fraction(tot_filtered, tot_scanned) if tot_scanned > 0 else Fraction(0, 1)
    tot_ztc = sum(w["monotonicity_census"]["zero_test_capable_count"] for w in window_reports)
    tot_mono = sum(w["monotonicity_census"]["monotone_count"] for w in window_reports)
    tot_proven = sum(w["prime_audit"]["proven_nonhalting_pairs"] for w in window_reports)
    tot_halted = sum(w["prime_audit"]["halted_pairs"] for w in window_reports)
    tot_lean4 = sum(w["prime_audit"]["lean4_clean_certs"] for w in window_reports)
    tot_z3_certs = sum(w["prime_audit"]["z3_unsat_certs"] for w in window_reports)
    tot_z3_vcs = sum(w["prime_audit"]["z3_total_vcs_unsat"] for w in window_reports)
    tot_open = sum(w["prime_audit"]["open_prime_cryptid_pairs"] for w in window_reports)

    payload: dict[str, Any] = {
        "meta": {
            "engine_version": b.__version__,
            "z3_version": z3.get_version_string() if z3 is not None else None,
            "quick_mode": bool(args.quick),
            "windows": args.windows,
            "size_per_window": size,
            "max_steps": max_steps,
            "max_primes_audit": max_audit,
            "probe_seeds": list(PROBE_SEED_NAMES),
            "total_elapsed_sec": total_sec,
        },
        "totals": {
            "scanned": tot_scanned,
            "irreducible_primes": tot_primes,
            "filter_rate_exact": f"{tot_filter_frac.numerator}/{tot_filter_frac.denominator}",
            "filter_rate_pct": fmt_frac_dec(tot_filter_frac * 100, 4),
            "zero_test_capable_count": tot_ztc,
            "monotone_count": tot_mono,
            "audited_halted_pairs": tot_halted,
            "audited_proven_pairs": tot_proven,
            "lean4_clean_certs": tot_lean4,
            "z3_unsat_certs": tot_z3_certs,
            "z3_total_vcs_unsat": tot_z3_vcs,
            "open_prime_cryptid_pairs": tot_open,
        },
        "windows": window_reports,
    }

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    for w in window_reports:
        ps = w["prime_sieve"]
        mc = w["monotonicity_census"]
        pa = w["prime_audit"]
        print(
            f"[2^{w['bits']} {w['window_range']}] primes={ps['irreducible_primes']}/{w['scanned']} "
            f"(filter={ps['filter_rate_pct']}%) | ZTC={mc['zero_test_capable_count']:,} | "
            f"audit={pa['primes_audited']}p halted={pa['halted_pairs']} "
            f"proven={pa['proven_nonhalting_pairs']} lean4={pa['lean4_clean_certs']} "
            f"z3={pa['z3_unsat_certs']}({pa['z3_total_vcs_unsat']}VCs) "
            f"open={pa['open_prime_cryptid_pairs']}"
        )
    print(
        f"[TOTAL] scanned={tot_scanned:,} primes={tot_primes:,} "
        f"filter={payload['totals']['filter_rate_pct']}% ZTC={tot_ztc:,} "
        f"proven={tot_proven} lean4_clean={tot_lean4} z3_unsat={tot_z3_certs} "
        f"open_cryptids={tot_open} ({total_sec:.2f}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
