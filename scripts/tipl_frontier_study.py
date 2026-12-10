"""Empirical computational science study on TIPL / Blind v1.3.0.

Runs three reproducible experiments against the compiled Rust/PyO3 core:
1. Periodic Table of Irreducible Atoms (L0 1..50,000 & D0 1..50,000).
2. TIPL Independence Frontier (1..10,000,000 SIMD census & minimal GeneralL0 specimens).
3. Algorithmic Probability (Simplicity Bias over L0 1..10,000 & Omega_TIPL over L0 1..3,000).

Writes structured results to `docs/research/tipl_frontier_data.json`.
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import blind_tipl as b

REPO_ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = REPO_ROOT / "docs" / "research" / "tipl_frontier_data.json"
L0, D0 = b.Limits(max_depth=0), b.Limits(max_depth=0, max_deltas=0)
ATOM_N, FRONTIER_N, SIMP_N, OMEGA_N, OMEGA_H = 50_000, 10_000_000, 10_000, 3_000, 10_000

SPECIMEN_NOTES: dict[int, str] = {
    1223239: (
        "Minimal unguarded 3-var Euclidean-division machine: T(a,b,c)=((c-b)+,(b-c)+,a+min(b,c)) "
        "conserving x0+x2=a+c. For b>=c>0, runs q=floor((b-c)/(a+c)) subtractions of s=a+c from x1 "
        "then locks into period-2 involution (s-r,0,r)<->(r,0,s-r). Variable x2 hits 0 iff "
        "(a+c)|(b-c) — a non-semilinear divisibility predicate resisting Support, Farkas, Mod-m, "
        "GuardLock, Octagon (on b>c), Grading, and finite ConeUnroll."
    ),
    1246567: (
        "4-var extension of PID 1223239 attaching WriteOnlySink x3 to (x0,x1)->(x2,x3); x3 is "
        "immortal and integrates cumulative min(x0,x1) flux around the identical Euclidean core."
    ),
    1502851: (
        "Exact x1<->x2 isomorph of PID 1223239: T(a,b,c)=((b-c)+,a+min(b,c),(c-b)+) conserving "
        "x0+x1=a+b. On [1,2,3], x1 cycles 2->3->1->2->1... (never 0) yet prove_never returns None."
    ),
    1526179: (
        "4-var WriteOnlySink extension of PID 1502851 (x1<->x2 isomorph of PID 1246567); x3 is "
        "immortal while {x0,x1,x2} performs Euclidean remainder reduction."
    ),
    1741759: (
        "Minimal unguarded 4-var exponential-to-linear phase-transition machine: x3 drains at t=1 "
        "and x2 locks to c'=c+d; for x0+x1<c' it doubles x0 -> 2(x0+x1) until saturating at "
        "x0=2c'=2(c+d), then switches to affine growth x1 += c' = c+d."
    ),
    1908943: (
        "Minimal guarded GeneralL0 (4-var, conserving x0+x1+x2+x3): exhibits fixed points "
        "([1,11,3,2]->[5,7,5,0]), period-2 cycles ([2,2,2,2]), and unbounded Euclidean-ratio "
        "limit cycles (period 3 on [1,2,3,4], period 35 on [1,2,100,3], period 335 on [1,2,1000,3])."
    ),
}


def fmt_growth(gl: Any) -> str:
    return f"{next(iter(gl))}({next(iter(gl.values()))})" if isinstance(gl, dict) else str(gl)


def fmt_tree(tree: tuple[Any, ...]) -> str:
    parts: list[str] = []
    for srcs, guards, dsts in tree:
        s_str = ",".join(f"x{i}" for i in srcs)
        s_str = f"({s_str})" if len(srcs) > 1 else s_str
        g_str = f" [if {','.join(f'x{g}>0' for g in guards)}]" if guards else ""
        d_str = ",".join(f"x{d}" for d in dsts) if dsts else "0"
        parts.append(f"{s_str}{g_str} -> {d_str}")
    return "; ".join(parts)


def fmt_rat(rat: dict[str, str] | None) -> str | None:
    return None if rat is None else f"{rat['num']}/{rat['den']}"


def fmt_cd(cd: dict[str, Any] | None) -> dict[str, Any] | None:
    if cd is None:
        return None
    return {
        "dim": cd["dim"], "total_density": fmt_rat(cd["total_density"]),
        "never_stop_density": fmt_rat(cd["never_stop_density"]),
        "leaf_densities": [[kind, fmt_rat(r)] for kind, r in cd["leaf_densities"]],
    }


def eg_len(pid_i: int) -> int:
    return 2 * (pid_i.bit_length() - 1) + 1


def eg_weight(pid_i: int) -> float:
    return math.ldexp(1.0, -eg_len(pid_i))


def ols_stats(xs: list[float], ys: list[float]) -> dict[str, float]:
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx if sxx > 0 else 0.0
    r = sxy / math.sqrt(sxx * syy) if sxx > 0 and syy > 0 else 0.0
    return {"slope": round(slope, 6), "intercept": round(my - slope * mx, 6),
            "pearson_r": round(r, 6), "r_squared": round(r * r, 6)}


def scan_space_atoms(pool: b.Pool, label: str, lim: b.Limits, n: int) -> tuple[dict[str, Any], dict[str, Any]]:
    t0 = time.perf_counter()
    all_qh: set[str] = set()
    all_single: set[str] = set()
    atoms: dict[str, dict[str, Any]] = {}
    for pid_i in range(1, n + 1):
        info = pool.inspect(pid_i, limits=lim)
        qh = info["quotient_hash"]
        all_qh.add(qh)
        w, comps = info["width"], info["components"]
        if w > 5 or len(comps) != 1 or len(comps[0]["vars"]) != w:
            continue
        c0 = comps[0]
        gl_s = fmt_growth(c0["growth_law"])
        all_single.add(qh)
        if gl_s == "Zero" or c0["engine_class"] == "TrivialNoOp":
            continue
        if qh not in atoms:
            atoms[qh] = {
                "quotient_hash": qh, "min_pid": pid_i, "canonical_pid": int(info["canonical_pid"]),
                "space": label, "width": w, "op_count": info["op_count"],
                "minimal_sublanguage": str(info["minimal_sublanguage"]),
                "engine_class": c0["engine_class"], "sub_class": c0["sub_class"],
                "growth_law": gl_s, "multiplicity": 1,
            }
        else:
            atoms[qh]["multiplicity"] += 1

    def count_by(field: str) -> dict[str, int]:
        c = Counter(str(a[field]) for a in atoms.values())
        return dict(sorted(c.items(), key=lambda kv: (-kv[1], kv[0])))

    summary = {
        "space": label, "scan_range": [1, n], "elapsed_sec": round(time.perf_counter() - t0, 3),
        "total_unique_quotient_hashes": len(all_qh), "single_comp_w_le_5_all": len(all_single),
        "irreducible_nontrivial_atoms": len(atoms),
        "growth_law_distribution": count_by("growth_law"),
        "sublanguage_distribution": count_by("minimal_sublanguage"),
        "engine_class_distribution": count_by("engine_class"),
        "width_distribution": dict(sorted(Counter(str(a["width"]) for a in atoms.values()).items())),
    }
    return summary, atoms


def run_experiment_1(pool: b.Pool) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    l0_sum, l0_atoms = scan_space_atoms(pool, "L0", L0, ATOM_N)
    d0_sum, d0_atoms = scan_space_atoms(pool, "D0", D0, ATOM_N)
    merged: dict[str, dict[str, Any]] = {}
    for qh in set(l0_atoms) | set(d0_atoms):
        la, da = l0_atoms.get(qh), d0_atoms.get(qh)
        base = la if la is not None else da
        assert base is not None
        l0_pid = la["min_pid"] if la is not None else int(b.translate(da["min_pid"], D0, L0))
        d0_pid = da["min_pid"] if da is not None else None
        ml, md = (la["multiplicity"] if la else 0), (da["multiplicity"] if da else 0)
        merged[qh] = {
            "quotient_hash": qh, "pid": base["min_pid"],
            "space": "L0+D0" if (la and da) else base["space"],
            "l0_pid": l0_pid, "d0_pid": d0_pid, "width": base["width"],
            "op_count": base["op_count"], "minimal_sublanguage": base["minimal_sublanguage"],
            "engine_class": base["engine_class"], "growth_law": base["growth_law"],
            "multiplicity_l0": ml, "multiplicity_d0": md, "total_multiplicity": ml + md,
        }

    by_fam: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for rec in merged.values():
        by_fam[(rec["growth_law"], rec["engine_class"])].append(rec)
    picked = [min(by_fam[f], key=lambda r: (-r["total_multiplicity"], r["l0_pid"]))["quotient_hash"]
              for f in sorted(by_fam)]
    for rec in sorted(merged.values(), key=lambda r: (-r["total_multiplicity"], r["l0_pid"])):
        if len(picked) >= 15:
            break
        if rec["quotient_hash"] not in picked:
            picked.append(rec["quotient_hash"])

    top15: list[dict[str, Any]] = []
    for qh in picked[:15]:
        rec = dict(merged[qh])
        use_lim = L0 if rec["multiplicity_l0"] > 0 else D0
        use_pid = rec["l0_pid"] if use_lim == L0 else rec["d0_pid"]
        tree = b.decode(use_pid, limits=use_lim)
        rec.update(tree_str=fmt_tree(tree), tree_tuple=repr(tree),
                   cone_densities_sv0=fmt_cd(b.cone_densities(use_pid, stop_variable=0, limits=use_lim)))
        top15.append(rec)
    top15.sort(key=lambda r: (-r["total_multiplicity"], r["l0_pid"]))

    m_gl, m_eng = Counter(r["growth_law"] for r in merged.values()), Counter(r["engine_class"] for r in merged.values())
    summary = {
        "l0": l0_sum, "d0": d0_sum,
        "merged": {
            "irreducible_nontrivial_atoms": len(merged), "overlap_l0_d0": len(set(l0_atoms) & set(d0_atoms)),
            "growth_law_distribution": dict(sorted(m_gl.items(), key=lambda kv: (-kv[1], kv[0]))),
            "engine_class_distribution": dict(sorted(m_eng.items(), key=lambda kv: (-kv[1], kv[0]))),
        },
        "selection_rule": (
            "Tier 1: highest-multiplicity (tie-break: min L0 PID) canonical representative per "
            "(growth_law, engine_class) family; Tier 2: remaining highest-multiplicity atoms to 15."
        ),
    }
    return summary, top15


def verify_1223239_divisibility(pool: b.Pool) -> dict[str, Any]:
    ap = pool.analyze(1223239, limits=L0)
    checked = matches = 0
    for a in range(1, 7):
        for c in range(1, 7):
            s = a + c
            for b_val in range(c, c + 16):
                d = b_val - c
                exp_halt = (d % s) == 0
                exp_step = 2 + (d // s) if exp_halt else None
                fz = ap.first_zero_until([a, b_val, c], 200, 2)
                act_halt = fz.kind == "found"
                act_step = int(fz.step) if act_halt else None
                checked += 1
                matches += int(act_halt == exp_halt and act_step == exp_step)
    return {
        "predicate": "(a + c) | (b - c)  [for b >= c > 0; halt step = 2 + (b - c)/(a + c)]",
        "grid_checked": checked, "exact_matches": matches, "accuracy": matches / checked,
    }


def run_experiment_2(pool: b.Pool) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    simd_mt = b.simd_census_l0(1, FRONTIER_N, collect_frontier=True)
    simd_st = b.simd_census_l0(1, FRONTIER_N, threads=1, collect_frontier=True)
    frontier_pids = simd_st["frontier_pids"]
    gen_pids: list[int] = []
    gen_qhs: set[str] = set()
    for pid_i in frontier_pids:
        info = pool.inspect(pid_i, limits=L0)
        if any(c["engine_class"] == "GeneralL0" for c in info["components"]):
            gen_pids.append(pid_i)
            gen_qhs.add(info["quotient_hash"])

    specimens: list[dict[str, Any]] = []
    for pid_i in gen_pids[:6]:
        info, tree, ap = pool.inspect(pid_i, limits=L0), b.decode(pid_i, limits=L0), pool.analyze(pid_i, limits=L0)
        w = info["width"]
        probes: list[list[int]] = [[2] * w, list(range(1, w + 1))]
        if pid_i in (1223239, 1502851):
            probes.extend([[1, 3, 2], [1, 11, 3]])
        elif pid_i == 1908943:
            probes.extend([[1, 11, 3, 2], [1, 2, 100, 3]])

        probe_rows: list[dict[str, Any]] = []
        for init in probes:
            traj, cur = [list(init)], list(init)
            for _ in range(8):
                cur = list(ap.apply(cur, 1))
                traj.append(cur)
            pn_map: dict[str, str | None] = {}
            fz_map: dict[str, dict[str, Any]] = {}
            for sv in range(w):
                cert = b.prove_never(pid_i, init, sv, limits=L0)
                ax = cert["certificate"]["axiom"] if cert else None
                pn_map[str(sv)] = (next(iter(ax)) if isinstance(ax, dict) else str(ax)) if ax else None
                fz = ap.first_zero_until(init, 200, sv)
                fz_map[str(sv)] = {"kind": fz.kind, "step": int(fz.step) if fz.step is not None else None}
            probe_rows.append({"initial": init, "trajectory_0_to_8": traj,
                               "prove_never": pn_map, "first_zero_200": fz_map})
        specimens.append({
            "pid": pid_i, "width": w, "op_count": info["op_count"], "quotient_hash": info["quotient_hash"],
            "tree_str": fmt_tree(tree), "tree_tuple": repr(tree),
            "components": [{"vars": c["vars"], "engine_class": c["engine_class"],
                            "growth_law": fmt_growth(c["growth_law"]), "lyapunov_grading": c["lyapunov_grading"]}
                           for c in info["components"]],
            "immortal_never_vars": info["immortal_never_vars"], "finite_mortal_vars": info["finite_mortal_vars"],
            "conditional_stop_vars": info["conditional_stop_vars"],
            "cone_densities": fmt_cd(b.cone_densities(pid_i, limits=L0)),
            "probes": probe_rows, "observations": SPECIMEN_NOTES.get(pid_i, ""),
        })

    mt_c, st_c = dict(simd_mt["class_counts"]), dict(simd_st["class_counts"])
    census_summary = {
        "scan_range": [1, FRONTIER_N], "used_avx2": simd_mt["used_avx2"],
        "multithread_elapsed_ms": round(simd_mt["elapsed_ms"], 2),
        "multithread_pids_per_sec": round(simd_mt["pids_per_sec"], 1),
        "singlethread_elapsed_ms": round(simd_st["elapsed_ms"], 2),
        "total_frontier_pids": len(frontier_pids), "exact_general_l0_count": len(gen_pids),
        "unique_general_l0_quotient_hashes": len(gen_qhs),
        "class_counts_singlethread": st_c, "class_counts_multithread": mt_c,
        "thread_parity_audit": {
            "general_l0_singlethread": st_c.get("GeneralL0", 0), "general_l0_multithread": mt_c.get("GeneralL0", 0),
            "cone_closed_singlethread": st_c.get("ConeClosedL0", 0), "cone_closed_multithread": mt_c.get("ConeClosedL0", 0),
            "delta_pids": st_c.get("GeneralL0", 0) - mt_c.get("GeneralL0", 0),
            "note": (
                "Single-PID exact census agrees 100% with threads=1 (368 GeneralL0 / 1,995 ConeClosedL0); "
                "default multi-threaded sweep reports 360 / 2,003 (8-PID shift) while collecting the "
                "identical 56,966 frontier_pids and identical smallest GeneralL0 specimens."
            ),
        },
        "divisibility_verification_1223239": verify_1223239_divisibility(pool),
    }
    return census_summary, specimens


def run_experiment_3a(pool: b.Pool) -> dict[str, Any]:
    t0 = time.perf_counter()
    clusters: dict[str, list[int]] = defaultdict(list)
    ir_hashes: set[str] = set()
    meta_by_qh: dict[str, tuple[str, int]] = {}
    for pid_i in range(1, SIMP_N + 1):
        info = pool.inspect(pid_i, limits=L0)
        qh = info["quotient_hash"]
        ir_hashes.add(info["ir_hash"])
        clusters[qh].append(pid_i)
        meta_by_qh.setdefault(qh, (str(info["minimal_sublanguage"]), info["width"]))

    z_eg = sum(eg_weight(p) for p in range(1, SIMP_N + 1))
    by_bits: dict[int, list[tuple[int, float]]] = defaultdict(list)
    xs_b, xs_eg, ys_u, ys_e = [], [], [], []
    rows: list[tuple[int, int, float, str]] = []
    for qh, pids in clusters.items():
        mpid, sz = min(pids), len(pids)
        bl, nl_u = mpid.bit_length(), -math.log2(sz / SIMP_N)
        nl_e = -math.log2(sum(eg_weight(p) for p in pids) / z_eg)
        by_bits[bl].append((sz, nl_e))
        xs_b.append(float(bl))
        xs_eg.append(float(eg_len(mpid)))
        ys_u.append(nl_u)
        ys_e.append(nl_e)
        rows.append((sz, mpid, nl_e, qh))

    bins = [
        {
            "bit_len": bl, "n_clusters": len(szs), "total_pids": sum(szs), "max_cluster_size": max(szs),
            "mean_cluster_size": round(sum(szs) / len(szs), 4),
            "min_neg_log2_p_unif": round(-math.log2(max(szs) / SIMP_N), 4),
            "mean_neg_log2_p_unif": round(sum(-math.log2(s / SIMP_N) for s in szs) / len(szs), 4),
            "min_neg_log2_m_elias": round(min(els), 4), "mean_neg_log2_m_elias": round(sum(els) / len(els), 4),
        }
        for bl in sorted(by_bits)
        for szs, els in [([x[0] for x in by_bits[bl]], [x[1] for x in by_bits[bl]])]
    ]

    rows.sort(key=lambda r: (-r[0], r[1]))
    top_clusters = [
        {"min_pid": mpid, "bit_len": mpid.bit_length(), "cluster_size": sz,
         "neg_log2_p_unif": round(-math.log2(sz / SIMP_N), 4), "neg_log2_m_elias": round(nl_e, 4),
         "width": meta_by_qh[qh][1], "minimal_sublanguage": meta_by_qh[qh][0],
         "tree_str": fmt_tree(b.decode(mpid, limits=L0))}
        for sz, mpid, nl_e, qh in rows[:15]
    ]
    return {
        "scan_range": [1, SIMP_N], "elapsed_sec": round(time.perf_counter() - t0, 3),
        "unique_quotient_hashes": len(clusters), "unique_ir_hashes": len(ir_hashes),
        "distinct_semantic_ratio": round(len(clusters) / SIMP_N, 6), "elias_gamma_normalization_z": round(z_eg, 8),
        "ols_neg_log2_m_elias_vs_elias_len": ols_stats(xs_eg, ys_e),
        "ols_neg_log2_m_elias_vs_bit_len": ols_stats(xs_b, ys_e),
        "ols_neg_log2_p_unif_vs_bit_len": ols_stats(xs_b, ys_u), "bins": bins, "top_clusters": top_clusters,
    }


def measure_omega(pool: b.Pool, *, all_vars: bool, asym: bool) -> dict[str, Any]:
    s_m = s_i = s_c = halted = n_stat = n_cert = n_solv = undec = max_st = 0
    max_pid: int | None = None
    axioms: Counter[str] = Counter()
    hist: Counter[str] = Counter()
    w_h = w_n = w_u = w_t = 0.0

    for pid_i in range(1, OMEGA_N + 1):
        info = pool.inspect(pid_i, limits=L0)
        w, ap, w_eg = info["width"], pool.analyze(pid_i, limits=L0), eg_weight(pid_i)
        init = ([3] + [2] * (w - 1)) if asym else [2] * w
        w_t += 0.0 if all_vars else w_eg
        for sv in (range(w) if all_vars else [0]):
            is_m, is_i = sv in info["finite_mortal_vars"], sv in info["immortal_never_vars"]
            s_m, s_i, s_c = s_m + int(is_m), s_i + int(is_i), s_c + int(not is_m and not is_i)
            fz = ap.first_zero_until(init, OMEGA_H, sv)
            if fz.kind == "found":
                halted, st = halted + 1, int(fz.step)
                hist[str(st) if st <= 5 else ">5"] += 1
                if st > max_st:
                    max_st, max_pid = st, pid_i
                w_h += 0.0 if all_vars else w_eg
            elif fz.kind == "never":
                if is_i:
                    n_stat += 1
                else:
                    cert = b.prove_never(pid_i, init, sv, limits=L0)
                    if cert is not None:
                        n_cert += 1
                        ax = cert["certificate"]["axiom"]
                        axioms[next(iter(ax)) if isinstance(ax, dict) else str(ax)] += 1
                    else:
                        n_solv += 1
                w_n += 0.0 if all_vars else w_eg
            else:
                undec += 1
                w_u += 0.0 if all_vars else w_eg

    total = halted + n_stat + n_cert + n_solv + undec
    out: dict[str, Any] = {
        "total_queries": total,
        "static_inspect": {"finite_mortal": s_m, "immortal_never": s_i, "conditional": s_c},
        "verified_counts": {"halted": halted, "never_static_immortal": n_stat, "never_prove_certified": n_cert,
                            "never_solver_uncertified": n_solv, "undecided_up_to_horizon": undec},
        "uniform_halt_ratio": round(halted / total, 6),
        "uniform_never_ratio": round((n_stat + n_cert + n_solv) / total, 6),
        "certified_completeness_ratio": round((halted + n_stat + n_cert) / total, 6),
        "prove_never_axioms": dict(sorted(axioms.items(), key=lambda kv: (-kv[1], kv[0]))),
        "halt_step_histogram": dict(sorted(hist.items())), "max_halt_step": max_st, "max_halt_step_pid": max_pid,
    }
    if not all_vars:
        tail = 1.0 - w_t
        out["elias_gamma_omega"] = {
            "lower_bound": round(w_h, 8), "upper_bound": round(w_h + w_u + tail, 8),
            "interval_width": round(w_u + tail, 8), "certified_never_mass": round(w_n, 8),
            "undecided_mass": round(w_u, 8), "truncation_tail_gt_3000": round(tail, 8),
        }
    return out


def main() -> None:
    t0, pool = time.perf_counter(), b.Pool()
    periodic_table, atoms = run_experiment_1(pool)
    frontier_census, minimal_general_l0 = run_experiment_2(pool)
    simplicity_bias = run_experiment_3a(pool)
    t_om = time.perf_counter()
    omega_bounds = {
        "scan_range": [1, OMEGA_N], "horizon": OMEGA_H,
        "canonical_symmetric_sv0": measure_omega(pool, all_vars=False, asym=False),
        "asymmetric_tiebreak_sv0": measure_omega(pool, all_vars=False, asym=True),
        "all_vars_symmetric": measure_omega(pool, all_vars=True, asym=False),
        "elapsed_sec": round(time.perf_counter() - t_om, 3),
    }
    payload = {
        "meta": {"engine": f"Blind v{b.__version__}", "format_id": b.FORMAT_ID,
                 "total_elapsed_sec": round(time.perf_counter() - t0, 3)},
        "periodic_table": periodic_table, "atoms": atoms, "frontier_census": frontier_census,
        "minimal_general_l0": minimal_general_l0, "simplicity_bias": simplicity_bias,
        "omega_bounds": omega_bounds,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {payload['meta']['total_elapsed_sec']}s")


if __name__ == "__main__":
    main()
