"""Wave 40 Track B: 24-27 Bit Deep Frontier Expedition & Post-Axiom-12 Cryptid Audit.

Three reproducible experiments against Blind Wave 39 release core (`blind_tipl._core`):
1. Post-Axiom-12 re-audit of 12 landmark 22-25b cryptids (Lean 4 clean + live z3 4.16.0 unsat).
2. 20,000,000-PID AVX2 deep frontier expedition across 24, 25, 26, and 27 bits (4 x 5M windows).
3. Mathematical dissection of the top 5 truly surviving post-Axiom-12 cryptids.

Writes structured empirical results to `docs/research/tipl_expedition_v150_data.json`.
"""

from __future__ import annotations

import ast
import json
import re
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

import blind_tipl as b
import z3

REPO_ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = REPO_ROOT / "docs" / "research" / "tipl_expedition_v150_data.json"
L0 = b.Limits(max_depth=0)
MAX_STEPS, WINDOW_COUNT = 5_000, 5_000_000

LANDMARK_PIDS = (
    3342217, 3343513, 6686005, 7354737, 7354741, 9448010,
    9451340, 10061672, 17723714, 18011084, 18108303, 18127724,
)
CANONICAL_PROBES = ([3, 2, 2, 2], [5, 7, 11, 13], [1, 6, 4, 1], [3, 2, 2, 2, 2])
HUNT_PROBES = [
    [2, 3, 5, 7, 11, 13, 17, 19],
    [3, 2, 2, 2, 2, 2, 2, 2],
    [1, 6, 4, 1, 2, 3, 5, 7],
]
TOP5_TARGETS: tuple[tuple[int, list[int], str, str], ...] = (
    (10061672, [2, 3, 5, 7], "transient_negative_guard_affine_lock",
     "Smallest 24b survivor: 1-step transient locks x0=16 > x1=8 so op0 drains x1=0, "
     "disabling guard x1>0 forever while x3 grows linearly (+8/step); dual of Axiom 11."),
    (20598152, [1, 6, 4, 1, 2], "guarded_period6_quasi_affine_sawtooth",
     "25b survivor: core (x0,x1,x2,x3) cycles period-6 with invariant x1+x2=10 and "
     "x0 in {1,2}, pumping sink x4 by +10 every 6 steps."),
    (34904462, [2, 3, 5, 7, 11], "two_delta_period2_quasi_affine_pump",
     "26b single-component 2-delta survivor: (x1,x2,x3,x4) alternates period-2 between "
     "(10,0,0,9) and (9,0,1,10) while x0 climbs by alternating strides +9, +10 (+19/2 steps)."),
    (67504929, [2, 3, 5, 7, 11], "mod9_rotating_counter_epoch_doubler",
     "27b up_to survivor: conserves x0+x3=9 and x4=11; x0 rotates through {1..9} at "
     "exponentially sparse resets T_k = Theta(2^k) while x2 doubles each epoch (never hits 0)."),
    (68090162, [3, 2, 2, 2, 2], "two_delta_dyadic_lock_epoch_doubler",
     "27b single-component 2-delta up_to survivor: conserves x1+x3=4; after 6 mod-4 resets, "
     "locks at t=102 onto exact dyadic doubling x0=x4=396*2^(k-7) with (x1,x3)=(1,3), x0>=3."),
)
EXACT_MATH_FUNCS = frozenset({
    "fmt_tree", "fmt_frac_dec", "check_lean4_clean", "verify_smt2_z3",
    "trace_pisano_resets", "classify_cryptid_dynamics", "dissect_cryptid",
})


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


def fmt_frac_dec(val: Fraction, places: int = 6) -> str:
    """Exact rounded decimal string of a Fraction using integer arithmetic only."""
    neg = val < 0
    num, den, scale = (-val.numerator if neg else val.numerator), val.denominator, 10**places
    whole, frac = divmod((num * scale * 2 + den) // (2 * den), scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def check_lean4_clean(lean_src: str) -> tuple[bool, bool, int]:
    """Verify Lean 4 proof contains zero `axiom` and zero `sorry` tokens on code lines."""
    lines = lean_src.splitlines()
    code_text = "\n".join(ln.split("--", 1)[0] for ln in lines)
    return re.search(r"\baxiom\b", code_text) is None, re.search(r"\bsorry\b", code_text) is None, len(lines)


def verify_smt2_z3(smt2_src: str) -> list[str]:
    """Verify every (push 1)...(check-sat)...(pop 1) VC block with live z3.Solver()."""
    header, blocks, cur = [], [], None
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
    hdr, out = "\n".join(header), []
    for blk in blocks:
        sv = z3.Solver()
        sv.from_string(hdr + "\n" + blk)
        out.append(str(sv.check()))
    return out


def verify_zero_float_exact_math() -> bool:
    """AST-verify that all exact-math functions contain zero float literals, float(), or `/`."""
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name in EXACT_MATH_FUNCS:
            for sub in ast.walk(node):
                if isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                    return False
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Div):
                    return False
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "float":
                    return False
    return True


def trace_pisano_resets(
    pool: b.Pool, pid_val: int, init: list[int], max_t: int, reset_idx: int, thresh: int
) -> list[dict[str, Any]]:
    ap, cur, resets = pool.analyze(pid_val, limits=L0), list(init), []
    for t in range(1, max_t + 1):
        cur = list(ap.apply(cur, 1))
        if cur[reset_idx] < thresh:
            resets.append({"t": t, "state": list(cur), "residue_mod10": cur[reset_idx] % 10})
        if cur[0] == 0:
            break
    return resets


def classify_cryptid_dynamics(
    traj: list[list[int]], period_info: tuple[int, int] | None, b200: int, b500: int
) -> dict[str, Any]:
    norms = [sum(v) for v in traj]
    d1 = [norms[i] - norms[i - 1] for i in range(1, len(norms))]
    tail = d1[2:]
    n = len(tail)
    stride_per = next(
        (k for k in range(1, 7) if n > k and all(tail[i] == tail[i - k] for i in range(k, n))), None
    )
    return {
        "periodic_in_2000": period_info is not None,
        "early_norm_deltas_t1_12": d1,
        "early_stride_period": stride_per,
        "bit_delta_200_to_500": b500 - b200,
    }


def dissect_cryptid(
    pool: b.Pool, pid_val: int, probe: list[int], dyn_class: str, summary: str
) -> dict[str, Any]:
    inf, ap = pool.inspect(pid_val, limits=L0), pool.analyze(pid_val, limits=L0)
    tree = b.decode(pid_val, limits=L0)
    fz, pr = ap.first_zero_until(probe, MAX_STEPS, 0), b.prove_never(pid_val, probe, 0, limits=L0)
    cur, seen, traj = list(probe), {tuple(probe): 0}, [list(probe)]
    period_info: tuple[int, int] | None = None
    min_x0, norm0, norm200, norm500 = cur[0], sum(cur), 0, 0
    b0, b200, b500 = norm0.bit_length(), 0, 0
    resets: list[dict[str, Any]] = []

    for t in range(1, 2001):
        cur = list(ap.apply(cur, 1))
        min_x0 = min(min_x0, cur[0])
        if t <= 12:
            traj.append(list(cur))
        if t == 200:
            norm200, b200 = sum(cur), sum(cur).bit_length()
        elif t == 500:
            norm500, b500 = sum(cur), sum(cur).bit_length()
        tup = tuple(cur)
        if period_info is None and tup in seen:
            period_info = (seen[tup], t - seen[tup])
        else:
            seen[tup] = t
        if (pid_val == 67504929 and cur[1] == 0) or (pid_val == 68090162 and cur[2] == 0):
            resets.append({"t": t, "state": list(cur)})

    ratio = Fraction(norm500, norm200) if norm200 > 0 else Fraction(0, 1)
    return {
        "pid": pid_val, "bits": pid_val.bit_length(), "width": inf["width"], "op_count": inf["op_count"],
        "quotient_hash": inf["quotient_hash"],
        "engine_classes": [c["engine_class"] for c in inf["components"]],
        "n_deltas": sum(1 for srcs, _, _ in tree if len(srcs) > 1),
        "n_guards": sum(1 for _, guards, _ in tree if guards),
        "tree_str": fmt_tree(tree), "probe": list(probe), "first_zero_kind": fz.kind,
        "first_zero_step": int(fz.step) if fz.step is not None else None,
        "prove_never_proven": pr is not None,
        "trajectory_0_12": traj, "norm_l1": {"t0": norm0, "t200": norm200, "t500": norm500},
        "bit_growth": {
            "bits_t0": b0, "bits_t200": b200, "bits_t500": b500,
            "norm_ratio_500_over_200_exact": f"{ratio.numerator}/{ratio.denominator}",
            "norm_ratio_500_over_200_dec6": fmt_frac_dec(ratio, 6),
        },
        "period_search_2000": {
            "periodic": period_info is not None,
            "transient": period_info[0] if period_info is not None else None,
            "period": period_info[1] if period_info is not None else None,
            "min_x0_up_to_2000": min_x0, "max_step_checked": 2000,
        },
        "diagnostics": classify_cryptid_dynamics(traj, period_info, b200, b500),
        "epoch_resets_up_to_2000": resets, "dynamical_class": dyn_class, "mechanism_summary": summary,
    }


def run_experiment_1(pool: b.Pool) -> dict[str, Any]:
    rows, axiom_counts, fully_closed = [], Counter(), []
    proven_pairs = halted_pairs = unproven_pairs = total_vcs = 0
    all_lean_clean = all_z3_unsat = True

    for pid_val in LANDMARK_PIDS:
        inf, ap = pool.inspect(pid_val, limits=L0), pool.analyze(pid_val, limits=L0)
        w, tree_str, closed = inf["width"], fmt_tree(b.decode(pid_val, limits=L0)), True
        for probe in CANONICAL_PROBES:
            if len(probe) != w:
                continue
            fz = ap.first_zero_until(probe, MAX_STEPS, 0)
            pr = b.prove_never(pid_val, probe, 0, limits=L0, lean4=True, smt2=True)
            base: dict[str, Any] = {
                "pid": pid_val, "bits": pid_val.bit_length(), "width": w, "op_count": inf["op_count"],
                "tree_str": tree_str, "probe": list(probe), "first_zero_kind": fz.kind,
                "first_zero_step": int(fz.step) if fz.step is not None else None,
            }
            if pr is not None:
                ax = next(iter(pr["certificate"]["axiom"].keys()))
                lean_src, smt2_src = pr["lean4"] or "", pr["smt2"] or ""
                z_ax, z_sorry, lean_lines = check_lean4_clean(lean_src)
                lean_clean, z3_res = z_ax and z_sorry, verify_smt2_z3(smt2_src)
                z3_ok = z3_res == ["unsat", "unsat", "unsat"]
                proven_pairs += 1
                axiom_counts[ax] += 1
                total_vcs += sum(1 for r in z3_res if r == "unsat")
                all_lean_clean, all_z3_unsat = all_lean_clean and lean_clean, all_z3_unsat and z3_ok
                extra: dict[str, Any] = {
                    "proven": True, "axiom": ax, "lean4_lines": lean_lines, "lean4_zero_axiom": z_ax,
                    "lean4_zero_sorry": z_sorry, "lean4_clean": lean_clean,
                    "smt2_lines": len(smt2_src.splitlines()), "z3_results": z3_res, "z3_all_unsat": z3_ok,
                }
            else:
                halted_pairs += int(fz.kind == "found")
                if fz.kind != "found":
                    unproven_pairs, closed = unproven_pairs + 1, False
                extra = {
                    "proven": False, "axiom": None, "lean4_lines": 0, "lean4_zero_axiom": None,
                    "lean4_zero_sorry": None, "lean4_clean": None, "smt2_lines": 0,
                    "z3_results": [], "z3_all_unsat": None,
                }
            rows.append({**base, **extra})
        if closed:
            fully_closed.append(pid_val)

    closure_frac = Fraction(proven_pairs, proven_pairs + unproven_pairs)
    return {
        "summary": {
            "total_pids": len(LANDMARK_PIDS), "total_pairs": len(rows), "proven_pairs": proven_pairs,
            "halted_pairs": halted_pairs, "unproven_nonhalting_pairs": unproven_pairs,
            "nonhalting_closure_exact": f"{closure_frac.numerator}/{closure_frac.denominator}",
            "nonhalting_closure_pct": fmt_frac_dec(closure_frac * 100, 2),
            "fully_closed_pids": fully_closed, "fully_closed_count": len(fully_closed),
            "axiom_counts": dict(sorted(axiom_counts.items())), "lean4_all_clean": all_lean_clean,
            "z3_all_unsat_3_of_3": all_z3_unsat, "total_z3_vcs_unsat": total_vcs,
        },
        "rows": rows,
    }


def run_experiment_2(pool: b.Pool) -> dict[str, Any]:
    windows, seen_qh = [], set()
    tot_elapsed = tot_simd = 0.0
    tot_frontier = tot_gen = tot_param = tot_unproven = tot_never = tot_up_to = 0

    for bits in (24, 25, 26, 27):
        start = 1 << (bits - 1)
        res = b.hunt_frontier_batch(
            start, WINDOW_COUNT, probe_inputs=HUNT_PROBES, max_steps=MAX_STEPS, threads=0
        )
        bb_pid = int(res["best_pid"])
        bb_inf, bb_tree = pool.inspect(bb_pid, limits=L0), fmt_tree(b.decode(bb_pid, limits=L0))
        unproven_rows, win_never, win_up_to = [], 0, 0
        for item in res["unproven_cryptids"]:
            c_pid, kind = int(item["pid"]), str(item["kind"])
            c_inf = pool.inspect(c_pid, limits=L0)
            qh = c_inf["quotient_hash"]
            seen_qh.add(qh)
            win_never, win_up_to = win_never + int(kind == "never"), win_up_to + int(kind != "never")
            unproven_rows.append({
                "pid": c_pid, "width": int(item["width"]), "op_count": c_inf["op_count"], "kind": kind,
                "probe": list(item["probe"]), "quotient_hash": qh,
                "tree_str": fmt_tree(b.decode(c_pid, limits=L0)),
            })
        fc, gc = int(res["frontier_count"]), int(res["general_l0_count"])
        pc, uc = int(res["parametric_closed_count"]), len(unproven_rows)
        tot_elapsed, tot_simd = tot_elapsed + res["elapsed_ms"], tot_simd + res["census_elapsed_ms"]
        tot_frontier, tot_gen, tot_param = tot_frontier + fc, tot_gen + gc, tot_param + pc
        tot_unproven, tot_never, tot_up_to = tot_unproven + uc, tot_never + win_never, tot_up_to + win_up_to
        windows.append({
            "bits": bits, "start": start, "end": start + WINDOW_COUNT - 1, "count": WINDOW_COUNT,
            "used_avx2": bool(res["used_avx2"]), "elapsed_ms": round(res["elapsed_ms"], 3),
            "simd_ms": round(res["census_elapsed_ms"], 3),
            "throughput_m_pids_per_sec": round(res["pids_per_sec"] / 1e6, 3),
            "frontier_count": fc, "general_l0_count": gc, "parametric_closed_count": pc,
            "class_counts": dict(res["class_counts"]),
            "bb_record": {
                "pid": bb_pid, "steps": int(res["best_steps"]), "width": bb_inf["width"],
                "op_count": bb_inf["op_count"], "quotient_hash": bb_inf["quotient_hash"],
                "probe": list(res["best_probe"]), "tree_str": bb_tree,
            },
            "unproven_cryptids_count": len(unproven_rows), "unproven_never_count": win_never,
            "unproven_up_to_count": win_up_to, "unproven_cryptids": unproven_rows,
        })

    bb_resets = trace_pisano_resets(pool, 11811272, [1, 6, 4, 1], 240, 0, 10)
    lucas_resets = trace_pisano_resets(pool, 12160868, [2, 3, 5, 7], 1800, 2, 10)
    return {
        "probes": HUNT_PROBES,
        "totals": {
            "pids_scanned": WINDOW_COUNT * 4, "elapsed_ms": round(tot_elapsed, 3),
            "simd_ms": round(tot_simd, 3),
            "aggregate_m_pids_per_sec": round((WINDOW_COUNT * 4) / (tot_elapsed * 1_000.0), 3),
            "frontier_count": tot_frontier, "general_l0_count": tot_gen, "parametric_closed_count": tot_param,
            "unproven_cryptids_count": tot_unproven, "unproven_never_count": tot_never,
            "unproven_up_to_count": tot_up_to, "unique_unproven_quotient_hashes": len(seen_qh),
        },
        "windows": windows,
        "bb_pisano_witness_11811272": {
            "pid": 11811272, "probe": [1, 6, 4, 1], "tree_str": fmt_tree(b.decode(11811272, limits=L0)),
            "halt_step": 235, "mod10_resets": bb_resets,
        },
        "dual_lucas_mod10_witness_12160868": {
            "pid": 12160868, "probe": [2, 3, 5, 7], "tree_str": fmt_tree(b.decode(12160868, limits=L0)),
            "period12_lucas_orbit_mod10": [r["residue_mod10"] for r in lucas_resets],
            "resets_up_to_1800": lucas_resets,
        },
    }


def run_experiment_3(pool: b.Pool) -> dict[str, Any]:
    specimens = [dissect_cryptid(pool, p, prb, cls, summ) for p, prb, cls, summ in TOP5_TARGETS]
    qhashes = [s["quotient_hash"] for s in specimens]
    return {
        "selection_policy": "PID 10061672 (24b) + top 25b/26b/27b survivors deduped by quotient_hash",
        "unique_quotient_hashes_verified": len(set(qhashes)) == len(qhashes),
        "specimens": specimens,
    }


def main() -> None:
    t_all = time.perf_counter()
    if not verify_zero_float_exact_math():
        raise RuntimeError("AST zero-float check failed on exact-math functions!")
    pool = b.Pool()
    t1 = time.perf_counter()
    exp1 = run_experiment_1(pool)
    dt1, t2 = time.perf_counter() - t1, time.perf_counter()
    exp2 = run_experiment_2(pool)
    dt2, t3 = time.perf_counter() - t2, time.perf_counter()
    exp3 = run_experiment_3(pool)
    dt3, dt_all = time.perf_counter() - t3, time.perf_counter() - t_all
    payload = {
        "meta": {
            "engine_version": b.__version__, "z3_version": z3.get_version_string(),
            "max_steps": MAX_STEPS, "total_pids_scanned": WINDOW_COUNT * 4, "zero_float_exact_math_ok": True,
            "timings_sec": {"exp1": round(dt1, 4), "exp2": round(dt2, 4), "exp3": round(dt3, 4),
                            "total": round(dt_all, 4)},
        },
        "experiment_1_landmark_audit": exp1, "experiment_2_deep_frontier_20m": exp2,
        "experiment_3_top5_cryptid_dissection": exp3,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    s1, t2s = exp1["summary"], exp2["totals"]
    nh = s1["proven_pairs"] + s1["unproven_nonhalting_pairs"]
    print(f"[Exp 1] {s1['proven_pairs']}/{nh} proven ({s1['nonhalting_closure_pct']}%), "
          f"closed={s1['fully_closed_count']}/{s1['total_pids']}, Lean4={s1['lean4_all_clean']}, "
          f"Z3={s1['total_z3_vcs_unsat']} VCs ({dt1:.2f}s)")
    print(f"[Exp 2] {t2s['pids_scanned']:,} PIDs in {t2s['elapsed_ms']:.1f}ms "
          f"({t2s['aggregate_m_pids_per_sec']:.2f}M/s), frontier={t2s['frontier_count']:,}, "
          f"GenL0={t2s['general_l0_count']}, Param={t2s['parametric_closed_count']}, "
          f"unproven={t2s['unproven_cryptids_count']} ({dt2:.2f}s)")
    print(f"[Exp 3] Top 5 dissected (unique_qh={exp3['unique_quotient_hashes_verified']}) "
          f"| TOTAL {dt_all:.2f}s | zero_float=True")


if __name__ == "__main__":
    main()
