"""Experimental Frontier Science v2 on TIPL / Blind (Wave 33 Release Engine).

Three reproducible experiments against `blind_tipl._core` and `target/release/blind.exe`:
1. Post-Axiom-Leap Frontier Map (L0 1..10M ST==MT, all 85 GeneralL0, Canonical 1..20M, PID 7900273 MOD proof).
2. Exact Fraction Omega_TIPL(x0) Phase Surface Atlas (L0 1..2,000, 0 undecided, ZERO floats in Omega math).
3. TIPL Busy Beaver Frontier BB_TIPL(b) for b = 1..23 bits (L0 1..15 exact + 16..23 frontier + Canonical 1..14 & 23).

Writes structured results to `docs/research/tipl_frontier_v2_data.json`.
"""

from __future__ import annotations

import json
import math
import subprocess
import time
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any

import blind_tipl as b

REPO_ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = REPO_ROOT / "docs" / "research" / "tipl_frontier_v2_data.json"
BLIND_EXE = REPO_ROOT / "target" / "release" / "blind.exe"
L0 = b.Limits(max_depth=0)
FRONTIER_N, CANON_N, OMEGA_N, OMEGA_H, BB_H = 10_000_000, 20_000_000, 2_000, 10_000, 10_000
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
CANON_TOP5 = (7900273, 8283601, 10776685, 10840573, 10842025)


def fmt_tree(tree: tuple[Any, ...]) -> str:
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


def pred_7900273_step(a: int, bv: int, c: int, d: int) -> list[int]:
    """Exact closed-form 1-step map T(a, b, c, d) for Canonical PID 7,900,273."""
    n = a + bv
    if n == 0 or c == 0:
        return [0, 0, c, d]
    q, r = divmod(d, c)
    if n <= q:
        return [c, 0, 0, d - n * c]
    return [r, 0, c - r, 0] if n == q + 1 else [0, 0, c, 0]


def verify_7900273_theorem(pool: b.Pool) -> dict[str, Any]:
    ap = pool.analyze(7900273)
    checked = m1 = m2 = mfp = 0
    for a, bv, c, d in product(range(6), range(6), range(10), range(26)):
        a1, a2, a3 = list(ap.apply([a, bv, c, d], 1)), list(ap.apply([a, bv, c, d], 2)), list(ap.apply([a, bv, c, d], 3))
        e1 = pred_7900273_step(a, bv, c, d)
        checked, m1, m2, mfp = checked + 1, m1 + int(a1 == e1), m2 + int(a2 == pred_7900273_step(*e1)), mfp + int(a2 == a3)
    s2d_chk, s2d_ok = 16 * 32, sum(
        int(list(ap.apply([2, 1, c, d], 1)) == pred_7900273_step(2, 1, c, d)) for c, d in product(range(16), range(32))
    )
    edge_cases = (
        ("n=0,c=0,d=0", [0, 0, 0, 0]), ("n=0,c>0,d>0", [0, 0, 3, 7]), ("n>0,c=0,d>0", [5, 0, 0, 7]),
        ("n>0,d=0", [5, 0, 3, 0]), ("d<c,n=1(q=0,n=q+1)", [1, 0, 5, 3]), ("d<c,n>=2(q=0,n>=q+2)", [2, 0, 5, 3]),
        ("n<q(d>nc)", [1, 0, 3, 7]), ("n==q,r>0(x3=d%c)", [2, 0, 3, 7]), ("n==q,r==0(d==nc)", [2, 0, 3, 6]),
        ("n==q+1,r>0(x0=d%c)", [3, 0, 3, 7]), ("n==q+1,r==0(c|d)", [3, 0, 3, 6]), ("n>=q+2(exhausted)", [5, 0, 3, 7]),
    )
    edge_rows = [
        {"case": lbl, "input": v, "actual_t1": (t1 := list(ap.apply(v, 1))), "predicted_t1": (p1 := pred_7900273_step(*v)),
         "actual_t2": list(ap.apply(v, 2)), "exact_match": t1 == p1}
        for lbl, v in edge_cases
    ]
    return {
        "pid": 7900273, "tree_str": fmt_tree(b.decode(7900273)),
        "grid_4d_domain": "a in 0..5, b in 0..5, c in 0..9, d in 0..25",
        "grid_4d_checked": checked, "t1_matches": m1, "t2_matches": m2, "fixed_at_t2_matches": mfp,
        "slice_2d_n3_checked": s2d_chk, "slice_2d_n3_matches": s2d_ok,
        "counterexamples": (checked - m1) + (checked - m2) + (s2d_chk - s2d_ok), "boundary_witnesses": edge_rows,
    }


def classify_general_l0_pid(pool: b.Pool, pid_i: int, info: dict[str, Any]) -> dict[str, Any]:
    ap, w = pool.analyze(pid_i, limits=L0), info["width"]
    probes = [
        [2] * w, ([3, 2] + [2] * max(0, w - 2))[:w], list(PRIMES[:w]),
        list(reversed(PRIMES[:w])), ([5] + [2] * max(0, w - 1))[:w],
    ]
    tags: set[str] = set()
    max_per, exp_rate = 0, None
    for init in probes:
        cur, seen, norms, per, exp_flag = list(init), {tuple(init): 0}, [sum(init)], None, False
        for t in range(1, 351):
            cur = list(ap.apply(cur, 1))
            tup = tuple(cur)
            if tup in seen:
                per = t - seen[tup]
                break
            seen[tup] = t
            s = sum(cur)
            norms.append(s)
            if s > 10**45:
                r = (math.log2(norms[-1]) - math.log2(max(norms[-21], 1))) / 20.0
                exp_rate = r if exp_rate is None else max(exp_rate, r)
                exp_flag = True
                break
        if per is not None:
            tags.add("fixed" if per == 1 else "periodic")
            max_per = max(max_per, per)
        elif exp_flag or (norms[-1] > 10**12 and norms[-21] > 0 and (math.log2(norms[-1]) - math.log2(norms[-21])) / 20.0 > 0.05):
            if not exp_flag:
                r = (math.log2(norms[-1]) - math.log2(norms[-21])) / 20.0
                exp_rate = r if exp_rate is None else max(exp_rate, r)
            tags.add("exponential")
        else:
            d1 = [norms[i] - norms[i - 1] for i in range(1, len(norms))]
            tail = d1[150:]
            fk = next((k for k in range(1, 35) if all(tail[i] == tail[i - k] for i in range(k, len(tail)))), None)
            tags.add("affine" if fk == 1 else ("quasi_affine" if fk is not None else "epoch_doubling"))
    tree = b.decode(pid_i, limits=L0)
    graded = any(c["lyapunov_grading"] is not None for c in info["components"] if c["engine_class"] == "GeneralL0")
    return {
        "pid": pid_i, "width": w, "op_count": info["op_count"], "quotient_hash": info["quotient_hash"],
        "n_deltas": sum(1 for srcs, _, _ in tree if len(srcs) > 1),
        "n_guards": sum(1 for _, guards, _ in tree if guards),
        "graded": graded, "regimes": sorted(tags), "max_period": max_per,
        "exp_log2_rate": round(exp_rate, 6) if exp_rate is not None else None, "tree_str": fmt_tree(tree),
    }


def _find_cycle(ap: Any, init: list[int], limit: int = 500) -> tuple[int, int]:
    cur, seen = list(init), {tuple(init): 0}
    for t in range(1, limit + 1):
        cur = list(ap.apply(cur, 1))
        tup = tuple(cur)
        if tup in seen:
            return seen[tup], t - seen[tup]
        seen[tup] = t
    return -1, -1


def dissect_key_l0_specimens(pool: b.Pool) -> dict[str, Any]:
    exp_specimens: dict[str, Any] = {}
    for sp, label, exact_r in (
        (3342217, "Fibonacci golden-ratio phi^t", math.log2((1.0 + math.sqrt(5.0)) / 2.0)),
        (3343513, "Binary 2^t", 1.0),
        (6686005, "Pell silver-ratio (1+sqrt(2))^t", math.log2(1.0 + math.sqrt(2.0))),
    ):
        ap, probes_out = pool.analyze(sp, limits=L0), []
        for init in ([1, 1, 1, 1], [2, 2, 2, 2], [2, 3, 5, 7]):
            cur, first_states, v100, v200 = list(init), [list(init)], 0, 0
            for t in range(1, 201):
                cur = list(ap.apply(cur, 1))
                if t <= 8:
                    first_states.append(list(cur))
                if t == 100:
                    v100 = sum(cur)
                elif t == 200:
                    v200 = sum(cur)
            emp = (math.log2(v200) - math.log2(v100)) / 100.0
            probes_out.append({
                "init": init, "first_8_states": first_states, "empirical_log2_rate_100_200": round(emp, 10),
                "theoretical_log2_rate": round(exact_r, 10), "abs_error": round(abs(emp - exact_r), 12),
            })
        exp_specimens[str(sp)] = {"label": label, "tree_str": fmt_tree(b.decode(sp, limits=L0)), "probes": probes_out}

    ap737 = pool.analyze(7354737, limits=L0)
    p737_ok = sum(
        int(_find_cycle(ap737, [a, bv, c, d], 200)[1] == (a + bv + c + d) // math.gcd(a + c, bv + d))
        for a, bv, c, d in product(range(1, 6), repeat=4)
    )
    p737_samples = [
        {"init": v, "C_x0_x2": v[0] + v[2], "D_x1_x3": v[1] + v[3], "transient": tr, "period": per,
         "formula_period": sum(v) // math.gcd(v[0] + v[2], v[1] + v[3])}
        for v in ([2, 2, 2, 2], [1, 2, 3, 4], [2, 3, 5, 7], [1, 1, 20, 1], [5, 7, 11, 13], [1, 2, 100, 3])
        for tr, per in (_find_cycle(ap737, v, 500),)
    ]

    ap741 = pool.analyze(7354741, limits=L0)
    pisano_sweep = [
        {"init": [x0, 2, 2, 2], "C": x0 + 2, "kind": (fz := ap741.first_zero_until([x0, 2, 2, 2], 25_000, 0)).kind,
         "step": int(fz.step) if fz.step is not None else None}
        for x0 in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 21)
    ]
    cur, lucas_resets = [1, 6, 4, 1], []
    for t in range(1, 800):
        cur = list(ap741.apply(cur, 1))
        if cur[1] == 0:
            lucas_resets.append({"t": t, "r_k": cur[0], "M_k": cur[3], "M_k_mod_5": cur[3] % 5})
    milestones = {}
    for sp, note in (
        (2548519, "Minimal 2-delta alternating double-Euclidean (closed by Wave 33 ParametricClosedL0)"),
        (8847079, "Only 3-delta program in L0 1..10M (closed by Wave 33 ParametricClosedL0)"),
        (3320287, "Smallest post-Wave-33 GeneralL0 (guarded exp-to-linear with grading [0,0,1,1])"),
    ):
        inf, ap_s = pool.inspect(sp, limits=L0), pool.analyze(sp, limits=L0)
        cur = list(PRIMES[:inf["width"]])
        traj = [list(cur)] + [cur := list(ap_s.apply(cur, 1)) for _ in range(6)]
        milestones[str(sp)] = {
            "note": note, "width": inf["width"], "op_count": inf["op_count"],
            "engine_classes": [c["engine_class"] for c in inf["components"]],
            "gradings": [c["lyapunov_grading"] for c in inf["components"]],
            "tree_str": fmt_tree(b.decode(sp, limits=L0)), "sample_traj_primes": traj,
        }
    return {
        "ungraded_exponentials": exp_specimens,
        "oscillator_7354737": {
            "tree_str": fmt_tree(b.decode(7354737, limits=L0)),
            "period_formula": "(a + b + c + d) / gcd(a + c, b + d) for all positive (a,b,c,d)",
            "grid_4d_checked": 625, "grid_4d_matches": p737_ok, "samples": p737_samples,
        },
        "pisano_epoch_doubler_7354741": {
            "tree_str": fmt_tree(b.decode(7354741, limits=L0)), "x0_sweep_on_2_2_2": pisano_sweep,
            "lucas_mod5_nonhalting_probe": {
                "init": [1, 6, 4, 1], "C": 5,
                "first_zero_20000": ap741.first_zero_until([1, 6, 4, 1], 20_000, 0).kind,
                "prove_never": b.prove_never(7354741, [1, 6, 4, 1], 0, limits=L0) is not None,
                "resets_up_to_800": lucas_resets,
            },
        },
        "milestones": milestones,
    }


def run_experiment_1(pool: b.Pool) -> tuple[dict[str, Any], list[int]]:
    st = b.simd_census_l0(1, FRONTIER_N, threads=1, collect_frontier=True)
    mt4 = b.simd_census_l0(1, FRONTIER_N, threads=4, collect_frontier=True)
    st_c, mt_c, frontier_pids = dict(st["class_counts"]), dict(mt4["class_counts"]), list(st["frontier_pids"])
    gen_rows: list[dict[str, Any]] = []
    for p in frontier_pids:
        inf = pool.inspect(p, limits=L0)
        if any(c["engine_class"] == "GeneralL0" for c in inf["components"]):
            gen_rows.append(classify_general_l0_pid(pool, p, inf))
    proc = subprocess.run(
        [str(BLIND_EXE), "census", "--start", "1", "--count", str(CANON_N), "--threads", "8", "--json"],
        cwd=str(REPO_ROOT), capture_output=True, text=True, check=True,
    )
    canon_specimens = []
    for sp in CANON_TOP5:
        inf, ap = pool.inspect(sp), pool.analyze(sp)
        p_init = list(PRIMES[:inf["width"]])
        canon_specimens.append({
            "pid": sp, "bit_length": sp.bit_length(), "width": inf["width"], "op_count": inf["op_count"],
            "engine_classes": [c["engine_class"] for c in inf["components"]],
            "sub_classes": [c["sub_class"] for c in inf["components"]], "tree_str": fmt_tree(b.decode(sp)),
            "probe_primes": {"in": p_init, "t1": list(ap.apply(p_init, 1)), "t2": list(ap.apply(p_init, 2))},
        })
    return {
        "l0_10m_census": {
            "scan_range": [1, FRONTIER_N], "used_avx2": mt4["used_avx2"],
            "st_elapsed_ms": round(st["elapsed_ms"], 2), "mt4_elapsed_ms": round(mt4["elapsed_ms"], 2),
            "mt4_pids_per_sec": round(mt4["pids_per_sec"], 1),
            "st_eq_mt_counts": st_c == mt_c, "st_eq_mt_frontier": st["frontier_pids"] == mt4["frontier_pids"],
            "class_counts": st_c, "total_frontier_pids": len(frontier_pids),
            "wave32_mt_general_l0": 360, "wave33_general_l0": st_c.get("GeneralL0", 0),
            "general_l0_drop_pct_vs_360": round(100.0 * (360 - st_c.get("GeneralL0", 0)) / 360.0, 2),
        },
        "general_l0_85_taxonomy": {
            "count": len(gen_rows), "unique_quotient_hashes": len({r["quotient_hash"] for r in gen_rows}),
            "graded_count": sum(1 for r in gen_rows if r["graded"]),
            "ungraded_count": sum(1 for r in gen_rows if not r["graded"]),
            "regime_distribution": dict(Counter("+".join(r["regimes"]) for r in gen_rows).most_common()),
            "delta_guard_distribution": dict(Counter(f"d={r['n_deltas']},g={r['n_guards']}" for r in gen_rows).most_common()),
            "all_85_pids": gen_rows,
        },
        "l0_specimens": dissect_key_l0_specimens(pool),
        "canonical_20m_census": json.loads(proc.stdout),
        "canonical_top5_general_hierarchical": canon_specimens,
        "pid_7900273_mod_theorem": verify_7900273_theorem(pool),
    }, frontier_pids


# --- EXPERIMENT 2: PURE EXACT FRACTION / INT OMEGA MATH (ZERO FLOATS!) ---

def eg_frac(pid_i: int) -> Fraction:
    return Fraction(1, 1 << (2 * (pid_i.bit_length() - 1) + 1))


def frac_to_dec(f: Fraction, digits: int = 8) -> str:
    scale = 10**digits
    q, rem = divmod(f.numerator * scale, f.denominator)
    ip, fp = divmod(q + int(2 * rem >= f.denominator), scale)
    return f"{ip}.{fp:0{digits}d}"


def eval_omega_point(
    progs: list[tuple[int, int, Any, Fraction]], total_w: Fraction, tail_w: Fraction, init_fn: Any,
) -> dict[str, Any]:
    w_h, w_u, halted, never, undec = Fraction(0), Fraction(0), 0, 0, 0
    for _, w, ap, wf in progs:
        fz = ap.first_zero_until(init_fn(w), OMEGA_H, 0)
        if fz.kind == "found":
            halted, w_h = halted + 1, w_h + wf
        elif fz.kind == "never":
            never += 1
        else:
            undec, w_u = undec + 1, w_u + wf
    hi, norm = w_h + w_u + tail_w, w_h / total_w
    return {
        "halted": halted, "never": never, "undecided": undec,
        "lower_frac": f"{w_h.numerator}/{w_h.denominator}", "upper_frac": f"{hi.numerator}/{hi.denominator}",
        "norm_frac": f"{norm.numerator}/{norm.denominator}", "lower_dec": frac_to_dec(w_h, 8),
        "upper_dec": frac_to_dec(hi, 8), "norm_dec": frac_to_dec(norm, 8), "norm_dec6": frac_to_dec(norm, 6),
    }


def run_experiment_2(pool: b.Pool) -> dict[str, Any]:
    progs: list[tuple[int, int, Any, Fraction]] = []
    total_w = Fraction(0)
    for pid_i in range(1, OMEGA_N + 1):
        wf = eg_frac(pid_i)
        total_w += wf
        progs.append((pid_i, pool.inspect(pid_i, limits=L0)["width"], pool.analyze(pid_i, limits=L0), wf))
    tail_w = Fraction(1) - total_w

    strata_defs = (
        ("all-0", lambda w: [0] * w), ("all-1", lambda w: [1] * w), ("all-2", lambda w: [2] * w),
        ("all-5", lambda w: [5] * w), ("ramp-up", lambda w: list(range(1, w + 1))),
        ("ramp-dn", lambda w: list(range(w, 0, -1))),
        ("asym-2-3", lambda w: ([2, 3] + [2] * max(0, w - 2))[:w]),
        ("asym-3-2", lambda w: ([3, 2] + [2] * max(0, w - 2))[:w]),
        ("primes", lambda w: list(PRIMES[:w])), ("rev-primes", lambda w: list(reversed(PRIMES[:w]))),
        ("e0-unit", lambda w: ([5] + [0] * max(0, w - 1))[:w]),
    )
    strata_out = {name: eval_omega_point(progs, total_w, tail_w, fn) for name, fn in strata_defs}
    scale_inv = strata_out["all-1"]["lower_frac"] == strata_out["all-2"]["lower_frac"] == strata_out["all-5"]["lower_frac"]

    grid_2d, grid_matrix_6, total_grid_undec = [], [], 0
    for x0 in range(9):
        row_6: list[str] = []
        for x1 in range(9):
            res = eval_omega_point(progs, total_w, tail_w, lambda w, a=x0, b0=x1: ([a, b0] + [2] * max(0, w - 2))[:w])
            total_grid_undec += res["undecided"]
            row_6.append(res["norm_dec6"])
            grid_2d.append({"x0": x0, "x1": x1, **res})
        grid_matrix_6.append(row_6)

    f_diag = Fraction(strata_out["all-2"]["norm_frac"])
    f_asym = Fraction(strata_out["asym-3-2"]["norm_frac"])
    f_e0 = Fraction(strata_out["e0-unit"]["norm_frac"])
    flips = []
    for pid_i, w, ap, wf in progs[:31]:
        k_sym = ap.first_zero_until([2] * w, OMEGA_H, 0).kind
        k_32 = ap.first_zero_until(([3, 2] + [2] * max(0, w - 2))[:w], OMEGA_H, 0).kind
        k_e0 = ap.first_zero_until(([5] + [0] * max(0, w - 1))[:w], OMEGA_H, 0).kind
        if not (k_sym == k_32 == k_e0 == "found"):
            flips.append({
                "pid": pid_i, "weight_frac": f"{wf.numerator}/{wf.denominator}", "weight_dec": frac_to_dec(wf, 6),
                "sym": k_sym, "asym_3_2": k_32, "e0_unit": k_e0, "tree_str": fmt_tree(b.decode(pid_i, limits=L0)),
            })
    return {
        "scan_range": [1, OMEGA_N], "horizon": OMEGA_H,
        "total_weight_frac": f"{total_w.numerator}/{total_w.denominator}",
        "tail_weight_frac": f"{tail_w.numerator}/{tail_w.denominator}", "tail_weight_dec": frac_to_dec(tail_w, 10),
        "exact_scale_invariance_all1_all2_all5": scale_inv,
        "total_strata_undecided": sum(v["undecided"] for v in strata_out.values()),
        "total_grid_81_undecided": total_grid_undec,
        "phase_boundaries": {
            "diagonal_all2_norm": frac_to_dec(f_diag, 6), "asymmetric_3_2_norm": frac_to_dec(f_asym, 6),
            "axis_e0_unit_norm": frac_to_dec(f_e0, 6), "cliff_1_diag_to_asym_dec": frac_to_dec(f_diag - f_asym, 6),
            "cliff_2_asym_to_e0_dec": frac_to_dec(f_asym - f_e0, 6),
        },
        "strata": strata_out, "grid_2d_norm6_matrix": grid_matrix_6,
        "grid_2d_81_points": grid_2d, "top_boundary_flippers_1_31": flips,
    }


# --- EXPERIMENT 3: TIPL BUSY BEAVER FRONTIER BB_TIPL(b) ---

def _bb_row(bit: int, exact: bool, best: dict[str, tuple[int, int | None]]) -> dict[str, Any]:
    return {
        "bits": bit, "pid_range": [1 << (bit - 1), (1 << bit) - 1], "exact_exhaustive": exact,
        "sym2": {"steps": best["sym2"][0], "pid": best["sym2"][1]},
        "asym32": {"steps": best["asym32"][0], "pid": best["asym32"][1]},
        "primes": {"steps": best["primes"][0], "pid": best["primes"][1]},
    }


def _update_bb(best: dict[str, tuple[int, int | None]], pid_i: int, ap: Any, w: int) -> None:
    for tag, init in (("sym2", [2] * w), ("asym32", ([3, 2] + [2] * max(0, w - 2))[:w]), ("primes", list(PRIMES[:w]))):
        fz = ap.first_zero_until(init, BB_H, 0)
        if fz.kind == "found" and int(fz.step) > best[tag][0]:
            best[tag] = (int(fz.step), pid_i)


def scan_exact_bb(pool: b.Pool, limits: b.Limits | None, max_bits: int) -> list[dict[str, Any]]:
    rows = []
    for bit in range(1, max_bits + 1):
        best: dict[str, tuple[int, int | None]] = {"sym2": (0, None), "asym32": (0, None), "primes": (0, None)}
        for pid_i in range(1 << (bit - 1), 1 << bit):
            inf = pool.inspect(pid_i, limits=limits) if limits else pool.inspect(pid_i)
            ap = pool.analyze(pid_i, limits=limits) if limits else pool.analyze(pid_i)
            _update_bb(best, pid_i, ap, inf["width"])
        rows.append(_bb_row(bit, True, best))
    return rows


def run_experiment_3(pool: b.Pool, frontier_pids: list[int]) -> dict[str, Any]:
    l0_exact_1_15, canon_exact_1_14 = scan_exact_bb(pool, L0, 15), scan_exact_bb(pool, None, 14)
    bb_f = {bit: {"sym2": (0, None), "asym32": (0, None), "primes": (0, None)} for bit in range(16, 24)}
    f_16_23 = [p for p in frontier_pids if (1 << 15) <= p < (1 << 23)]
    for pid_i in f_16_23:
        _update_bb(bb_f[pid_i.bit_length()], pid_i, pool.analyze(pid_i, limits=L0), pool.inspect(pid_i, limits=L0)["width"])

    ap518, ap1223 = pool.analyze(518858, limits=L0), pool.analyze(1223239, limits=L0)
    ap735, ap790 = pool.analyze(7354741, limits=L0), pool.analyze(7900273)
    return {
        "horizon": BB_H, "l0_exact_1_15": l0_exact_1_15,
        "l0_frontier_16_23_count": len(f_16_23),
        "l0_frontier_16_23": [_bb_row(bit, False, bb_f[bit]) for bit in range(16, 24)],
        "canonical_exact_1_14": canon_exact_1_14,
        "milestones": {
            "pid_518858_19bit_gcd": {
                "bits": 19, "tree_str": fmt_tree(b.decode(518858, limits=L0)),
                "scaling": [{"init": v, "sv": 0, "steps": int(ap518.first_zero_until(v, BB_H, 0).step)}
                            for v in ([2, 2, 2], [3, 2, 2], [2, 3, 5], [10, 9, 10], [1, 1003, 3])],
            },
            "pid_1223239_21bit_divisibility": {
                "bits": 21, "tree_str": fmt_tree(b.decode(1223239, limits=L0)),
                "scaling_sv2": [{"init": v, "sv": 2, "steps": int(ap1223.first_zero_until(v, BB_H, 2).step)}
                                for v in ([1, 5, 1], [1, 21, 1], [1, 101, 1], [1, 1003, 3])],
            },
            "pid_7354741_23bit_pisano_exp": {
                "bits": 23, "tree_str": fmt_tree(b.decode(7354741, limits=L0)),
                "scaling_sv0": [{"init": [x0, 2, 2, 2], "C": x0 + 2,
                                 "steps": int(ap735.first_zero_until([x0, 2, 2, 2], 25_000, 0).step)}
                                for x0 in (2, 3, 5, 7, 10, 18)],
            },
            "pid_7900273_23bit_canonical_mod": {
                "bits": 23, "tree_str": fmt_tree(b.decode(7900273)),
                "probes": [{"init": v, "sv0_step": int(ap790.first_zero_until(v, BB_H, 0).step),
                            "t1": list(ap790.apply(v, 1))}
                           for v in ([2, 2, 2, 2], [3, 2, 2, 2], [1, 1, 3, 7], [2, 1, 3, 7])],
            },
        },
    }


def main() -> None:
    t0, pool = time.perf_counter(), b.Pool()
    exp1, frontier_pids = run_experiment_1(pool)
    e1_sec = round(time.perf_counter() - t0, 3)
    t2 = time.perf_counter()
    exp2 = run_experiment_2(pool)
    e2_sec = round(time.perf_counter() - t2, 3)
    t3 = time.perf_counter()
    exp3 = run_experiment_3(pool, frontier_pids)
    e3_sec = round(time.perf_counter() - t3, 3)
    payload = {
        "meta": {"engine": f"Blind v{b.__version__}", "format_id": b.FORMAT_ID,
                 "exp1_elapsed_sec": e1_sec, "exp2_elapsed_sec": e2_sec, "exp3_elapsed_sec": e3_sec,
                 "total_elapsed_sec": round(time.perf_counter() - t0, 3)},
        "experiment_1_frontier_map": exp1, "experiment_2_omega_phase_atlas": exp2,
        "experiment_3_busy_beaver_frontier": exp3,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {payload['meta']['total_elapsed_sec']}s (exp1={e1_sec}s, exp2={e2_sec}s, exp3={e3_sec}s)")


if __name__ == "__main__":
    main()
