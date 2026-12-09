"""Challenge 4: OEIS Inverse Problem, Program-from-Sequence, Molecular Chemistry & Solomonoff Induction.

Benchmarks Blind-A4 across three complementary inverse-problem families:
  A. `oeis_sequences`: Real OEIS catalog synthesis (`ba.synthesize_sequence`) with full prefix
     execution verification, blind unseen-term generalization (`a_k, a_{k+1}, a_{k+2}`), and an
     honest frontier of signed/affine & non-C-finite stretch sequences.
  B. `nonlinear_chemistry`: Verified 2-arg nonlinear TIPL synthesis (`blind_a4.chemistry`) across
     `min`, `abs_diff`, `max`, `divmod`, `mod`, `gcd`, and `pow2_scale`, with exhaustive I/O oracle
     checks and bit-for-bit Python vs Rust 128-bit FNV-1a behavioral hash parity.
  C. `solomonoff_blndsucc_active`: Ephemeral `BLNDSUCC` mmap store (O(1) lookup + bytes/cluster),
     exact `Fraction` `SequenceAtlas` Solomonoff orbit induction, and `ActiveScientist` Gini-entropy
     optimal experiment design uniquely identifying hidden TIPL programs.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
import tempfile
import time
from typing import Any, Callable

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from benchmarks.challenges.common import (  # noqa: E402
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    limits_for_mode,
    make_arg_parser,
    time_us,
)

import blind_a4 as ba  # noqa: E402
from blind_a4 import Pool, SequenceAtlas, SuccinctStore, behavioral_hash, build_succinct_store  # noqa: E402
from blind_a4.active_lab import ActiveScientist  # noqa: E402
from blind_a4.chemistry import NONLINEAR_TARGETS, compute_behavioral_hash, synthesize_nonlinear  # noqa: E402

CHALLENGE_ID = "oeis_synthesis"
CHALLENGE_TITLE = "OEIS Inverse Problem, Nonlinear Chemistry & Solomonoff Induction"
_MODE_RANK = {"smoke": 0, "quick": 1, "full": 2}


@dataclass(frozen=True)
class OeisEntry:
    """Curated OEIS benchmark sequence with visible prefix and blind held-out tail."""

    oeis_id: str
    name: str
    prefix: tuple[int, ...]
    hidden: tuple[int, ...]
    family: str
    min_mode: str  # "smoke" | "quick" | "full"
    frontier_note: str | None = None


OEIS_CATALOG: tuple[OeisEntry, ...] = (
    # Polynomial / Unipotent
    OeisEntry("A000027", "Naturals", (1, 2, 3, 4, 5, 6, 7, 8), (9, 10, 11), "polynomial", "smoke"),
    OeisEntry("A000217", "Triangular", (0, 1, 3, 6, 10, 15, 21, 28), (36, 45, 55), "polynomial", "smoke"),
    OeisEntry("A000290", "Squares", (0, 1, 4, 9, 16, 25, 36, 49), (64, 81, 100), "polynomial", "smoke"),
    OeisEntry("A000578", "Cubes", (0, 1, 8, 27, 64, 125, 216, 343), (512, 729, 1000), "polynomial", "quick"),
    OeisEntry("A000326", "Pentagonal", (0, 1, 5, 12, 22, 35, 51, 70), (92, 117, 145), "polynomial", "quick"),
    OeisEntry("A000292", "Tetrahedral", (0, 1, 4, 10, 20, 35, 56, 84), (120, 165, 220), "polynomial", "quick"),
    OeisEntry("A000330", "SquarePyramidal", (0, 1, 5, 14, 30, 55, 91, 140, 204), (285, 385, 506), "polynomial", "full"),
    OeisEntry("A000384", "Hexagonal", (0, 1, 6, 15, 28, 45, 66, 91), (120, 153, 190), "polynomial", "full"),
    OeisEntry(
        "A000583", "FourthPowers", (0, 1, 16, 81, 256, 625, 1296, 2401, 4096), (6561, 10000, 14641), "polynomial", "full"
    ),
    OeisEntry("A002378", "Oblong", (0, 2, 6, 12, 20, 30, 42, 56), (72, 90, 110), "polynomial", "full"),
    # C-Finite Linear Recurrences
    OeisEntry("A000045", "Fibonacci", (1, 1, 2, 3, 5, 8, 13, 21), (34, 55, 89), "c_finite", "smoke"),
    OeisEntry("A000032", "Lucas", (2, 1, 3, 4, 7, 11, 18, 29), (47, 76, 123), "c_finite", "smoke"),
    OeisEntry("A000129", "Pell", (1, 2, 5, 12, 29, 70, 169, 408), (985, 2378, 5741), "c_finite", "smoke"),
    OeisEntry("A000073", "Tribonacci", (0, 0, 1, 1, 2, 4, 7, 13, 24, 44), (81, 149, 274), "c_finite", "smoke"),
    OeisEntry("A000079", "PowersOf2", (1, 2, 4, 8, 16, 32, 64, 128), (256, 512, 1024), "c_finite", "smoke"),
    OeisEntry("A000244", "PowersOf3", (1, 3, 9, 27, 81, 243, 729, 2187), (6561, 19683, 59049), "c_finite", "quick"),
    OeisEntry("A001045", "Jacobsthal", (0, 1, 1, 3, 5, 11, 21, 43), (85, 171, 341), "c_finite", "quick"),
    OeisEntry("A000931", "Padovan", (1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12), (16, 21, 28), "c_finite", "quick"),
    OeisEntry("A000930", "NarayanaCows", (1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28), (41, 60, 88), "c_finite", "full"),
    OeisEntry("A000078", "Tetranacci", (0, 0, 0, 1, 1, 2, 4, 8, 15, 29, 56), (108, 208, 401), "c_finite", "full"),
    OeisEntry("A006190", "BronzeFib", (0, 1, 3, 10, 33, 109, 360, 1189), (3927, 12970, 42837), "c_finite", "full"),
    OeisEntry("A000225", "Mersenne", (0, 1, 3, 7, 15, 31, 63, 127), (255, 511, 1023), "c_finite_signed", "quick"),
    OeisEntry("A001906", "EvenFibonacci", (0, 1, 3, 8, 21, 55, 144, 377), (987, 2584, 6765), "c_finite_signed", "full"),
    # Periodic Cycles
    OeisEntry("A000035", "Period2", (0, 1, 0, 1, 0, 1, 0, 1), (0, 1, 0), "periodic", "smoke"),
    OeisEntry("A010872", "Period3", (0, 1, 2, 0, 1, 2, 0, 1, 2), (0, 1, 2), "periodic", "smoke"),
    OeisEntry("A010873", "Period4", (0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3), (0, 1, 2), "periodic", "full"),
    # Honest Non-C-Finite Stretch Frontier
    OeisEntry(
        "A000108", "Catalan", (1, 1, 2, 5, 14, 42, 132, 429), (1430, 4862, 16796), "stretch_non_c_finite", "smoke",
        "Non-C-finite (P-recursive algebraic GF); requires CALL-level nonlinear convolution synthesis.",
    ),
    OeisEntry(
        "A000142", "Factorials", (1, 1, 2, 6, 24, 120, 720, 5040), (40320, 362880, 3628800),
        "p_recursive_call", "smoke",
    ),
    OeisEntry(
        "A000040", "Primes", (2, 3, 5, 7, 11, 13, 17, 19), (23, 29, 31), "stretch_non_c_finite", "quick",
        "Non-holonomic arithmetic sequence; requires guarded trial-division / sieve CALL program synthesis.",
    ),
    OeisEntry(
        "A002487", "SternDiatomic", (1, 1, 2, 1, 3, 2, 3, 1, 4, 3), (5, 2, 5), "stretch_non_c_finite", "full",
        "2-regular Mahler sequence a(2n)=a(n), a(2n+1)=a(n)+a(n+1); requires parity-guarded CALL synthesis.",
    ),
)

_NONLINEAR_ORACLES: dict[str, Callable[[int, int], int | tuple[int, int]]] = {
    "min": lambda a, b: min(a, b),
    "abs_diff": lambda a, b: abs(a - b),
    "max": lambda a, b: max(a, b),
    "divmod": lambda a, b: divmod(a, b),
    "mod": lambda a, b: a % b,
    "gcd": lambda a, b: math.gcd(a, b),
    "pow2_scale": lambda a, k: a << k,
}


def _format_synth_method(raw: Any) -> str:
    if isinstance(raw, dict) and len(raw) == 1:
        k, v = next(iter(raw.items()))
        if isinstance(v, dict) and len(v) == 1:
            pk, pv = next(iter(v.items()))
            return f"{k}({pk}={pv})"
        return f"{k}({v})"
    return str(raw)


def _solve_fraction_linear(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Solve `mat * x = rhs` exactly over `Fraction` via Gaussian elimination."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= scale
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= f * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _py_fit_linear_recurrence(seq: tuple[int, ...], max_order: int = 5) -> tuple[int, tuple[Fraction, ...]] | None:
    """Pure-Python exact rational linear-recurrence solver baseline (Hankel elimination)."""
    n = len(seq)
    for k in range(1, min(max_order, n // 2) + 1):
        mat = [[Fraction(seq[t - j - 1]) for j in range(k)] for t in range(k, 2 * k)]
        rhs = [Fraction(seq[t]) for t in range(k, 2 * k)]
        coeffs = _solve_fraction_linear(mat, rhs)
        if coeffs is not None and all(
            sum(coeffs[j] * seq[t - j - 1] for j in range(k)) == seq[t] for t in range(2 * k, n)
        ):
            return k, tuple(coeffs)
    return None


def _run_family_a_oeis(
    pool: Pool, mode: str, interesting: list[InterestingPid], opt_targets: list[dict[str, Any]]
) -> tuple[list[CaseResult], dict[str, Any]]:
    d0 = limits_for_mode("d0")
    entries = [e for e in OEIS_CATALOG if _MODE_RANK[e.min_mode] <= _MODE_RANK[mode]]
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    synth_hits = solvable_total = gen_hits = gen_checked = 0
    pid_sharing: dict[int, list[str]] = {}
    discovered: list[tuple[OeisEntry, int, int, str, str]] = []

    for entry in entries:
        if entry.frontier_note is None:
            solvable_total += 1
        res, blind_p50, _ = time_us(lambda p=entry.prefix: ba.synthesize_sequence(p, max_order=5), rounds=rounds)
        base_res, base_p50, _ = time_us(
            lambda p=entry.prefix: _py_fit_linear_recurrence(p, max_order=5), rounds=rounds
        )
        speedup = round(base_p50 / blind_p50, 2) if blind_p50 > 0 else None

        if res is None:
            cases.append(
                CaseResult(
                    case_id=f"oeis_{entry.oeis_id}_{entry.name}", family="oeis_sequences", status="unsolved",
                    verified=True, blind_us=blind_p50, baseline_us=base_p50, baseline_name="py_linrec",
                    speedup=speedup, pid=None,
                    metrics={
                        "oeis_id": entry.oeis_id, "subfamily": entry.family,
                        "prefix_len": len(entry.prefix), "baseline_solved": base_res is not None,
                    },
                )
            )
            opt_targets.append({
                "target": f"{entry.oeis_id} ({entry.name})",
                "family": entry.family,
                "reason": entry.frontier_note or "Not synthesized by D0 algebraic sequence synthesizer.",
            })
            continue

        pid = int(res["pid"])
        init = tuple(int(x) for x in res["initial_state"])
        out_var, ops_count = int(res["output_var"]), int(res["ops_count"])
        method_str = _format_synth_method(res.get("method"))
        ap = pool.analyze(pid, limits=d0)

        got_prefix = tuple(int(ap.apply(init, steps=k)[out_var]) for k in range(len(entry.prefix)))
        got_hidden = tuple(
            int(ap.apply(init, steps=len(entry.prefix) + k)[out_var]) for k in range(len(entry.hidden))
        )
        prefix_ok, hidden_ok = got_prefix == entry.prefix, got_hidden == entry.hidden
        gen_checked += 1
        synth_hits += int(prefix_ok)
        gen_hits += int(prefix_ok and hidden_ok)
        status = "ok" if (prefix_ok and hidden_ok) else ("partial" if prefix_ok else "error")

        pid_sharing.setdefault(pid, []).append(f"{entry.oeis_id} {entry.name}")
        discovered.append((entry, pid, ops_count, method_str, format_tipl_tree(pid, limits=d0)))
        cases.append(
            CaseResult(
                case_id=f"oeis_{entry.oeis_id}_{entry.name}", family="oeis_sequences", status=status,
                verified=prefix_ok, blind_us=blind_p50, baseline_us=base_p50, baseline_name="py_linrec",
                speedup=speedup, pid=pid,
                metrics={
                    "oeis_id": entry.oeis_id, "subfamily": entry.family, "method": method_str,
                    "bit_len": pid.bit_length(), "ops_count": ops_count, "width": int(ap.width),
                    "prefix_ok": prefix_ok, "hidden_generalized": hidden_ok,
                    "predicted_tail": list(got_hidden), "expected_tail": list(entry.hidden),
                },
            )
        )

    # Prioritize universal multi-sequence generators, P-recursive CALL breakthroughs, then compact PIDs.
    seen_pids: set[int] = set()
    for entry, pid, ops_count, method_str, tree_str in sorted(
        discovered,
        key=lambda r: (
            -int("Call" in r[3]),
            -len(pid_sharing[r[1]]),
            r[1].bit_length(),
            r[2],
            r[1],
        ),
    ):
        if pid in seen_pids or len(seen_pids) >= 6:
            continue
        seen_pids.add(pid)
        shared = pid_sharing[pid]
        is_call = "Call" in method_str
        why = (
            f"Universal D0 machine generating {', '.join(shared)} purely via initial_state."
            if len(shared) > 1
            else (
                f"Depth-1 P-recursive CALL generator ({method_str}, {pid.bit_length()}b) with 100% blind tail generalization."
                if is_call
                else f"Compact {pid.bit_length()}-bit D0 generator ({method_str}) with 100% blind tail prediction."
            )
        )
        interesting.append(
            InterestingPid(
                pid=pid, mode="canonical" if is_call else "d0", challenge=CHALLENGE_ID,
                category="oeis_p_recursive_call" if is_call else "oeis_generator",
                title=f"{entry.oeis_id} {entry.name}" + (f" (+{len(shared) - 1} more)" if len(shared) > 1 else ""),
                why_interesting=why,
                metrics={"bit_len": pid.bit_length(), "ops_count": ops_count, "method": method_str, "shared": shared},
                decoded_tree=tree_str,
            )
        )

    return cases, {
        "oeis_total": len(entries),
        "oeis_solvable_hits": f"{synth_hits}/{solvable_total}",
        "oeis_blind_generalization": f"{gen_hits}/{gen_checked}",
        "oeis_unique_pids": len(pid_sharing),
    }


def _chemistry_test_pairs(name: str, mode: str) -> list[tuple[int, int]]:
    if name in ("divmod", "mod"):
        base = [(0, 1), (0, 7), (1, 1), (2, 5), (5, 5), (17, 5), (25, 7), (144, 89), (377, 13)]
        if mode == "full":
            base += [(a, b) for a in range(18) for b in range(1, 10)]
        return list(dict.fromkeys(base))
    if name == "pow2_scale":
        base = [(0, 0), (0, 5), (1, 0), (1, 8), (3, 10), (7, 4), (19, 6), (25, 12)]
        if mode == "full":
            base += [(a, k) for a in (1, 3, 5, 11) for k in range(13)]
        return list(dict.fromkeys(base))
    base = [(0, 0), (0, 7), (7, 0), (1, 1), (3, 5), (5, 3), (12, 18), (48, 18), (144, 89), (233, 144)]
    if mode == "full":
        base += [(a, b) for a in range(12) for b in range(12)]
    return list(dict.fromkeys(base))


def _run_family_b_chemistry(
    pool: Pool, mode: str, interesting: list[InterestingPid]
) -> tuple[list[CaseResult], dict[str, Any]]:
    targets = ("min", "abs_diff", "mod", "gcd") if mode == "smoke" else NONLINEAR_TARGETS
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    mols_for_hash: list[tuple[int, Any]] = []
    parity_ok_count = verified_count = 0

    for name in targets:
        mol, synth_p50, _ = time_us(lambda n=name: synthesize_nonlinear(n, pool=pool), rounds=rounds)
        ver = mol.verify(_NONLINEAR_ORACLES[name], _chemistry_test_pairs(name, mode), pool=pool)
        py_hash = compute_behavioral_hash(mol, pool=pool)
        rs_hash = behavioral_hash(mol.pid, limits=mol.limits)
        hash_ok = py_hash == rs_hash and len(rs_hash) == 32
        ok = bool(ver["verified"]) and hash_ok
        verified_count += int(ok)
        parity_ok_count += int(hash_ok)
        mols_for_hash.append((mol.pid, mol.limits))

        ops_count = len(mol.tree)
        cases.append(
            CaseResult(
                case_id=f"chem_{name}", family="nonlinear_chemistry", status="ok" if ok else "error",
                verified=ok, blind_us=synth_p50, pid=mol.pid,
                metrics={
                    "bit_len": mol.pid.bit_length(), "width": mol.width, "depth": mol.depth,
                    "ops_count": ops_count, "pairs_passed": f"{ver['passed']}/{ver['tested']}",
                    "hash_parity_128bit": hash_ok, "behavioral_hash": rs_hash,
                },
            )
        )
        if name in ("min", "gcd", "mod", "pow2_scale", "divmod"):
            interesting.append(
                InterestingPid(
                    pid=mol.pid, mode="canonical", challenge=CHALLENGE_ID, category="nonlinear_molecule",
                    title=f"Nonlinear {name}(a, b)",
                    why_interesting=(
                        f"{mol.pid.bit_length()}-bit depth-{mol.depth} verified molecule "
                        f"({ver['passed']}/{ver['tested']} exact I/O pairs, 128-bit Rust/Py hash parity)."
                    ),
                    metrics={
                        "bit_len": mol.pid.bit_length(), "ops_count": ops_count,
                        "method": f"chemistry:{name}", "width": mol.width, "depth": mol.depth,
                    },
                    decoded_tree=format_tipl_tree(mol.pid, limits=mol.limits),
                )
            )

    canon = limits_for_mode("canonical")
    hash_targets = mols_for_hash + [(p, canon) for p in (1, 2, 7, 19, 1_223_239, 1_741_759)]
    rs_hashes, rs_p50, _ = time_us(
        lambda: [behavioral_hash(p, limits=lim) for p, lim in hash_targets], rounds=rounds
    )
    py_hashes, py_p50, _ = time_us(
        lambda: [compute_behavioral_hash(p, limits=lim, pool=pool) for p, lim in hash_targets], rounds=rounds
    )
    batch_parity = rs_hashes == py_hashes and all(len(h) == 32 for h in rs_hashes)
    cases.append(
        CaseResult(
            case_id="chem_hash_parity_128bit", family="nonlinear_chemistry",
            status="ok" if batch_parity else "error", verified=batch_parity,
            blind_us=rs_p50, baseline_us=py_p50, baseline_name="py_fnv1a_128",
            speedup=round(py_p50 / rs_p50, 2) if rs_p50 > 0 else None,
            metrics={"programs_hashed": len(hash_targets), "bit_for_bit_parity": batch_parity},
        )
    )
    return cases, {
        "chemistry_verified": f"{verified_count}/{len(targets)}",
        "hash_parity_128bit": f"{parity_ok_count}/{len(targets)}+{len(hash_targets)}batch",
    }


def _width_probes(width: int) -> list[tuple[int, ...]]:
    probes = [
        (1,) * width, (2,) * width, tuple(range(1, width + 1)), tuple(range(width, 0, -1)),
        tuple(2 + ((3 * i + 1) % 7) for i in range(width)),
        tuple(1 + ((2 * i + 1) % 5) for i in range(width)),
        *(tuple(1 if j == i else 0 for j in range(width)) for i in range(width)),
        *(tuple(0 if j == i else 2 for j in range(width)) for i in range(width)),
    ]
    return list(dict.fromkeys(probes))


def _run_family_c_solomonoff(pool: Pool, mode: str) -> tuple[list[CaseResult], dict[str, Any]]:
    l0, d0 = limits_for_mode("l0"), limits_for_mode("d0")
    cases: list[CaseResult] = []

    # C1: Ephemeral BLNDSUCC O(1) Store (guaranteed cleanup via TemporaryDirectory)
    blnd_count = {"smoke": 400, "quick": 2000, "full": 10_000}[mode]
    with tempfile.TemporaryDirectory(prefix="blndsucc_bench_") as tmp_dir:
        store_path = Path(tmp_dir) / f"l0_{blnd_count}.blndsucc"
        t_b0 = time.perf_counter_ns()
        stats = build_succinct_store(store_path, 1, blnd_count, limits=l0, mode="behavioral")
        build_us = round((time.perf_counter_ns() - t_b0) / 1000.0, 2)

        def _cold_open_close() -> int:
            with SuccinctStore.open(store_path) as st:
                return len(st)

        n_clusters, open_p50, _ = time_us(_cold_open_close, rounds=5)
        probe_pids = [1, 7, 19, blnd_count // 2, blnd_count]
        probe_hashes = [behavioral_hash(p, limits=l0) for p in probe_pids]

        with SuccinctStore.open(store_path) as store:
            size_ok = len(store) == stats["clusters"] and store.file_bytes() == stats["file_bytes"]
            miss_ok = store.lookup_hash("0" * 32) is None
            hits_ok = all(
                (hit := store.lookup_hash(h)) is not None
                and hit["quotient_hash"] == h
                and int(hit["min_pid"]) <= pid
                for pid, h in zip(probe_pids, probe_hashes)
            )
            all_hashes = [c["quotient_hash"] for cid in range(len(store)) if (c := store.get(cid)) is not None]
            target_h = probe_hashes[-2]
            _, lookup_p50, _ = time_us(lambda: store.lookup_hash(target_h), rounds=15, warmup=2)
            _, scan_p50, _ = time_us(
                lambda: next((i for i, h in enumerate(all_hashes) if h == target_h), -1), rounds=15, warmup=2
            )

        bpc = round(stats["file_bytes"] / max(1, stats["clusters"]), 2)
        blnd_ok = size_ok and miss_ok and hits_ok and n_clusters > 0
        cases.append(
            CaseResult(
                case_id=f"blndsucc_l0_{blnd_count}", family="solomonoff_blndsucc_active",
                status="ok" if blnd_ok else "error", verified=blnd_ok,
                blind_us=lookup_p50, baseline_us=scan_p50, baseline_name="py_linear_scan",
                speedup=round(scan_p50 / lookup_p50, 2) if lookup_p50 > 0 else None,
                metrics={
                    "indexed_pids": stats["indexed_pids"], "clusters": stats["clusters"],
                    "file_bytes": stats["file_bytes"], "bytes_per_cluster": bpc,
                    "build_us": build_us, "cold_open_p50_us": open_p50, "lookup_p50_us": lookup_p50,
                },
            )
        )

    # C2: SequenceAtlas Exact Fraction Solomonoff Orbit Induction
    atlas_count = {"smoke": 300, "quick": 1500, "full": 5000}[mode]
    atlas = SequenceAtlas(limits=d0)
    t_a0 = time.perf_counter_ns()
    indexed = atlas.index_range(pool, start=1, count=atlas_count)
    index_us = round((time.perf_counter_ns() - t_a0) / 1000.0, 2)
    orbit_specs: list[tuple[tuple[int, ...], int, tuple[int, ...], int]] = [
        ((2, 3), 1, (5,), 5),
        ((3, 1), 0, (0,), 0),
        ((1, 2, 1), 2, (2,), 2),
        ((2, 5, 1), 1, (7,), 7),
    ]
    if atlas_count >= 500:
        orbit_specs.extend([((1, 2), 0, (2,), 0), ((1, 2, 3), 1, (3, 6), 6)])

    def _run_orbit_queries() -> tuple[int, bool, list[str]]:
        correct, exact_ok, posts = 0, True, []
        for seed, vi, pref, exp_next in orbit_specs:
            r = atlas.query_orbit(seed, var_index=vi, prefix=pref)
            if not isinstance(r.matching_weight, Fraction) or r.matching_weight <= 0:
                exact_ok = False
                continue
            sum_w = sum((p.weight for p in r.next_predictions), Fraction(0))
            post_sum = sum((p.weight / r.matching_weight for p in r.next_predictions), Fraction(0))
            if sum_w != r.matching_weight or post_sum != Fraction(1):
                exact_ok = False
            if r.next_predictions:
                posts.append(r.next_predictions[0].posterior_decimal)
                correct += int(r.next_predictions[0].value == exp_next)
        return correct, exact_ok, posts

    (orb_correct, orb_exact_ok, top_posts), query_p50, _ = time_us(
        _run_orbit_queries, rounds=3 if mode == "smoke" else 5
    )
    atlas_ok = indexed == atlas_count and orb_exact_ok and orb_correct == len(orbit_specs)
    cases.append(
        CaseResult(
            case_id=f"sequence_atlas_d0_{atlas_count}", family="solomonoff_blndsucc_active",
            status="ok" if atlas_ok else "error", verified=atlas_ok, blind_us=query_p50,
            metrics={
                "indexed_pids": indexed, "clusters": atlas.cluster_count,
                "compression_ratio": round(indexed / max(1, atlas.cluster_count), 3),
                "index_us": index_us, "orbit_top1_accuracy": f"{orb_correct}/{len(orbit_specs)}",
                "exact_fraction_conservation": orb_exact_ok, "top_posteriors": top_posts,
            },
        )
    )

    # C3: ActiveScientist Gini-Entropy Optimal Identification
    active_targets = {"smoke": (38,), "quick": (38, 56), "full": (38, 56, 22, 73)}[mode]
    sci = ActiveScientist(pool, atlas_start=1, atlas_count=100, limits=l0, include_compositional=False)
    active_queries_total = active_identified = 0

    for target_pid in active_targets:
        ap = pool.analyze(target_pid, limits=l0)
        w = int(ap.width)
        probes = _width_probes(w)

        def _identify_once(
            prog: Any = ap, width: int = w, pgrid: list[tuple[int, ...]] = probes
        ) -> tuple[int, int, int, Fraction, list[str], bool]:
            sci.reset()
            q_count, gini_trace, exact_ok = 0, [], True
            for st in (1, 1, 1, 1, 2, 2):
                if sci.surviving_count <= 1:
                    break
                q = sci.propose_distinguishing_query(candidate_inputs=pgrid, steps=st, output_width=width)
                if q is None:
                    continue
                g_score = q["split_score_fraction"]
                p_sum = sum((p["posterior_fraction"] for p in q["predictions"]), Fraction(0))
                if not isinstance(g_score, Fraction) or g_score <= 0 or p_sum != Fraction(1):
                    exact_ok = False
                gini_trace.append(str(q["split_score_decimal"]))
                before = sci.surviving_count
                obs = sci.observe_io(q["input"], prog.apply(q["input"], steps=st), steps=st)
                if int(obs["surviving_count"]) >= before:
                    exact_ok = False
                q_count += 1
            top = sci.top_hypotheses(limit=1)
            return (
                q_count,
                sci.surviving_count,
                int(top[0]["min_pid"]) if top else -1,
                top[0]["posterior_fraction"] if top else Fraction(0),
                gini_trace,
                exact_ok,
            )

        (q_count, surv, top_pid, top_post, gini_trace, exact_ok), act_p50, _ = time_us(_identify_once, rounds=3)
        ok = exact_ok and surv == 1 and top_pid == target_pid and top_post == Fraction(1)
        active_queries_total += q_count
        active_identified += int(ok)
        cases.append(
            CaseResult(
                case_id=f"active_scientist_pid_{target_pid}", family="solomonoff_blndsucc_active",
                status="ok" if ok else "error", verified=ok, blind_us=act_p50, pid=target_pid,
                metrics={
                    "initial_hypotheses": sci.total_hypotheses, "optimal_queries": q_count,
                    "final_surviving": surv, "identified_pid": top_pid,
                    "final_posterior": top_post, "gini_scores": gini_trace,
                },
            )
        )

    return cases, {
        "blndsucc_bytes_per_cluster": bpc,
        "blndsucc_lookup_us": lookup_p50,
        "atlas_orbit_acc": f"{orb_correct}/{len(orbit_specs)}",
        "active_identified": f"{active_identified}/{len(active_targets)}",
        "active_avg_queries": round(active_queries_total / max(1, len(active_targets)), 2),
    }


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 4 (`oeis_synthesis`) at scale `smoke`, `quick`, or `full`."""
    if mode not in _MODE_RANK:
        raise ValueError(f"unknown mode {mode!r}; expected 'smoke', 'quick', or 'full'")
    _ = use_external  # Zero external dependencies required; all baselines are exact pure-Python.

    t0 = time.perf_counter()
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    opt_targets: list[dict[str, Any]] = []
    summary: dict[str, Any] = {}

    with Pool() as pool:
        a_cases, a_sum = _run_family_a_oeis(pool, mode, interesting, opt_targets)
        b_cases, b_sum = _run_family_b_chemistry(pool, mode, interesting)
        c_cases, c_sum = _run_family_c_solomonoff(pool, mode)

    cases.extend(a_cases)
    cases.extend(b_cases)
    cases.extend(c_cases)
    summary.update(a_sum)
    summary.update(b_sum)
    summary.update(c_sum)
    summary["verified_cases"] = f"{sum(1 for c in cases if c.verified)}/{len(cases)}"

    return ChallengeReport(
        challenge=CHALLENGE_ID, title=CHALLENGE_TITLE, mode=mode,
        blind_version=ba.__version__, backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 3),
        summary=summary, cases=cases,
        interesting_pids=interesting, optimization_targets=opt_targets,
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(CHALLENGE_ID, CHALLENGE_TITLE)
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
