"""Head-to-head benchmark and differential parity harness: Blind v0.4.0 vs Blind-V3."""

from __future__ import annotations

import argparse
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile
import time
import tracemalloc
from pathlib import Path
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_V3_ROOT = Path(
    r"C:\Users\bvidd\.gemini\antigravity\worktrees\3_PID_system\l0_d0_system_refactoring"
)
sys.path.insert(0, str(REPO_ROOT / "python"))

import blind_tipl as ba  # noqa: E402
from blind_tipl.compiler.programs import read_definitions as a4_read_definitions  # noqa: E402
from blind_tipl.compiler.syntax import Tokens as A4Tokens  # noqa: E402


def _bench_fn(fn: Callable[[], Any], rounds: int, warmup: int = 2) -> dict[str, float | int]:
    for _ in range(warmup):
        fn()
    samples_us: list[float] = []
    for _ in range(rounds):
        t0 = time.perf_counter_ns()
        fn()
        samples_us.append((time.perf_counter_ns() - t0) / 1000.0)
    samples_us.sort()
    p50 = statistics.median(samples_us)
    p95 = samples_us[min(len(samples_us) - 1, int(0.95 * len(samples_us)))]
    return {"p50_us": p50, "p95_us": p95, "samples": len(samples_us)}


def _detect_v3_backends(v3_root: Path) -> dict[str, Any]:
    bins: list[str] = []
    for sub in (v3_root / "build", v3_root / "pid_system" / "_native"):
        if sub.is_dir():
            for pat in ("*.exe", "*.dll", "*.pyd", "*.so"):
                bins.extend(str(p.relative_to(v3_root)) for p in sorted(sub.glob(pat)) if p.is_file())
    desc = (
        f"Python engine + native ({', '.join(bins)})"
        if bins
        else "Python engine (no prebuilt C++ binaries in build/ or pid_system/_native/)"
    )
    return {"python_engine": True, "native_binaries": bins, "description": desc}


def _import_v3(v3_root: Path) -> dict[str, Any]:
    # Strictly avoid writing __pycache__ into the read-only Blind-V3 tree.
    sys.dont_write_bytecode = True
    root_str = str(v3_root)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)
    import d0 as v3_d0  # type: ignore[import-not-found]
    import pid as v3_pid  # type: ignore[import-not-found]
    from census_l0 import current_family as v3_family  # type: ignore[import-not-found]
    from compiler.programs import read_definitions as v3_read_defs  # type: ignore[import-not-found]
    from compiler.syntax import Tokens as V3Tokens  # type: ignore[import-not-found]

    return {
        "d0": v3_d0,
        "pid": v3_pid,
        "current_family": v3_family,
        "read_definitions": v3_read_defs,
        "Tokens": V3Tokens,
    }


def _assert_eval_parity(case: str, a4_res: ba.EvalResult, v3_res: Any) -> None:
    if tuple(a4_res.values) != tuple(v3_res.values):
        raise AssertionError(f"{case}: state mismatch A4={a4_res.values} vs V3={v3_res.values}")
    if int(a4_res.steps) != int(v3_res.steps):
        raise AssertionError(f"{case}: steps mismatch A4={a4_res.steps} vs V3={v3_res.steps}")
    if bool(a4_res.terminated) != bool(v3_res.terminated):
        raise AssertionError(f"{case}: terminated mismatch {a4_res.terminated} vs {v3_res.terminated}")
    if a4_res.terminated and v3_res.first_zero is not None:
        if int(a4_res.first_zero.step) != int(v3_res.first_zero):
            raise AssertionError(f"{case}: first_zero mismatch {a4_res.first_zero.step} vs {v3_res.first_zero}")


def _assert_apply_parity(case: str, a4_vals: tuple[Any, ...], v3_vals: tuple[Any, ...]) -> None:
    if tuple(a4_vals) != tuple(v3_vals):
        raise AssertionError(f"{case}: apply mismatch A4={a4_vals} vs V3={v3_vals}")


def _cycle_ops(start_idx: int, length: int, guard: int | None = None) -> list[tuple]:
    g = (guard,) if guard is not None else ()
    return [((start_idx + i,), g, (start_idx + (i + 1) % length,)) for i in range(length - 1, -1, -1)]


def _build_dormant_d0_wake() -> tuple[int, list[int], int]:
    l0 = ba.Limits(max_depth=0)
    wake_src, mid, b_var, a_var, out_var, b_bak = 56, 57, 58, 59, 60, 61
    tree = (
        ((a_var, b_var), (), (out_var, b_bak)),
        ((b_bak,), (), (b_var,)),
        ((wake_src,), (1, 15), (mid,)),
        ((mid,), (33,), (b_var,)),
        ((mid,), (), (wake_src,)),
        *_cycle_ops(0, 14),
        *_cycle_ops(14, 18),
        *_cycle_ops(32, 24),
    )
    pid, order = ba.encode(tree, limits=l0, index_to_name=True)
    orig = [0] * 62
    orig[2] = orig[16] = orig[34] = orig[wake_src] = 1
    orig[a_var] = 100
    return pid, [orig[o] for o in order], order.index(a_var)


def _build_crt_1m() -> tuple[int, list[int], int]:
    l0 = ba.Limits(max_depth=0)
    crt_lens = (8, 10, 6, 8, 6, 8, 4, 6)
    offs: list[int] = []
    cur = 0
    for clen in crt_lens:
        offs.append(cur)
        cur += clen
    w_c, t1, t2, t3, b_c, a_c, out_c, bbak = range(56, 64)
    tree = (
        ((a_c, b_c), (), (out_c, bbak)),
        ((bbak,), (), (b_c,)),
        ((w_c,), (offs[0] + 1, offs[1] + 1), (t1,)),
        *_cycle_ops(offs[2], crt_lens[2], t1),
        *_cycle_ops(offs[3], crt_lens[3], t1),
        ((t1,), (offs[2] + 1, offs[3] + 1), (t2,)),
        *_cycle_ops(offs[4], crt_lens[4], t2),
        *_cycle_ops(offs[5], crt_lens[5], t2),
        ((t2,), (offs[4] + 1, offs[5] + 1), (t3,)),
        *_cycle_ops(offs[6], crt_lens[6], t3),
        *_cycle_ops(offs[7], crt_lens[7], t3),
        ((t3,), (offs[6] + 1, offs[7] + 1), (b_c,)),
        ((t3,), (), (w_c,)),
        ((t2,), (), (w_c,)),
        ((t1,), (), (w_c,)),
        *_cycle_ops(offs[0], crt_lens[0]),
        *_cycle_ops(offs[1], crt_lens[1]),
    )
    pid, order = ba.encode(tree, limits=l0, index_to_name=True)
    orig = [0] * 64
    for off in offs:
        orig[off + 2] = 1
    orig[w_c] = 1
    orig[a_c] = 25
    return pid, [orig[o] for o in order], order.index(a_c)


def _probe_v3_crt(v3_root: Path, timeout_s: float) -> dict[str, Any]:
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "--v3-root", str(v3_root), "--_v3-probe-crt"]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, check=False)
    except subprocess.TimeoutExpired:
        return {"timed_out": True}
    if proc.returncode != 0:
        return {"error": proc.stderr.strip() or f"exit {proc.returncode}"}
    return json.loads(proc.stdout.strip().splitlines()[-1])


def _run_crt_probe(v3_root: Path) -> int:
    v3 = _import_v3(v3_root)
    pool = v3["d0"].Pool()
    l0 = v3["pid"].Limits(max_depth=0)
    pid, init, sv = _build_crt_1m()
    t0 = time.perf_counter_ns()
    res = pool.analyze(pid, limits=l0).evaluate(init, steps=1_200_000, stop_variable=sv)
    dt_us = (time.perf_counter_ns() - t0) / 1000.0
    print(json.dumps({"values": list(res.values), "steps": int(res.steps), "us": dt_us}))
    return 0


def _record(suite: str, case: str, a4_m: dict[str, Any], v3_m: dict[str, Any] | None, notes: str = "") -> dict[str, Any]:
    a4_p50 = float(a4_m["p50_us"])
    v3_p50 = None if v3_m is None or "p50_us" not in v3_m else float(v3_m["p50_us"])
    return {
        "suite": suite, "case": case,
        "a4_p50_us": a4_p50, "a4_p95_us": float(a4_m["p95_us"]),
        "v3_p50_us": v3_p50, "v3_p95_us": None if v3_m is None or "p95_us" not in v3_m else float(v3_m["p95_us"]),
        "speedup_a4_over_v3": None if v3_p50 is None or a4_p50 <= 0 else v3_p50 / a4_p50,
        "notes": notes,
    }


def _bench_pair(
    suite: str, case: str, a4_fn: Callable[[], Any], v3_fn: Callable[[], Any],
    rounds: int, notes: str = "", *, mode: str = "apply",
) -> dict[str, Any]:
    a4_out, v3_out = a4_fn(), v3_fn()
    _assert_eval_parity(case, a4_out, v3_out) if mode == "eval" else _assert_apply_parity(case, a4_out, v3_out)
    return _record(suite, case, _bench_fn(a4_fn, rounds), _bench_fn(v3_fn, rounds), notes)


def _run_d0_uniform(a4_pool: ba.Pool, v3_pool: Any, rounds: int) -> list[dict[str, Any]]:
    rows = []
    a4_p7, v3_p7 = a4_pool.analyze(7), v3_pool.analyze(7)
    rows.append(_bench_pair(
        "d0_uniform", "pid7_T2_stop0",
        lambda: a4_p7.evaluate((3, 4), steps=2, stop_variable=0),
        lambda: v3_p7.evaluate((3, 4), steps=2, stop_variable=0),
        rounds, "parity OK", mode="eval",
    ))

    fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
    pid_f, ord_f = ba.encode(fib)
    a4_pf, v3_pf = a4_pool.analyze(pid_f), v3_pool.analyze(pid_f)
    init_f = [0] * a4_pf.width
    init_f[ord_f[0]] = init_f[ord_f[1]] = 1
    rows.append(_bench_pair(
        "d0_uniform", "fib_2x2_T200",
        lambda: a4_pf.apply(init_f, steps=200), lambda: v3_pf.apply(init_f, steps=200),
        rounds, "BigInt parity OK",
    ))

    rot = tuple([((i,), (), (i + 1,)) for i in range(11, -1, -1)] + [((12,), (), (0,))])
    pid_r, ord_r = ba.encode(rot)
    a4_pr, v3_pr = a4_pool.analyze(pid_r), v3_pool.analyze(pid_r)
    init_r = [0] * a4_pr.width
    init_r[ord_r[0]] = 42
    rows.append(_bench_pair(
        "d0_uniform", "perm_12_cycle_T1e9_5",
        lambda: a4_pr.apply(init_r, steps=10**9 + 5), lambda: v3_pr.apply(init_r, steps=10**9 + 5),
        rounds, "parity OK",
    ))

    scc = (
        ((0,), (), (1,)), ((1,), (), (2,)), ((2,), (), (3,)), ((3,), (), (0, 4)),
        ((4,), (), (5,)), ((5,), (), (6,)), ((6,), (), (7,)), ((7,), (), (4, 8)),
        ((8,), (), (9,)), ((9,), (), (10,)), ((10,), (), (11,)), ((11,), (), (8,)),
    )
    pid_s, ord_s = ba.encode(scc)
    a4_ps, v3_ps = a4_pool.analyze(pid_s), v3_pool.analyze(pid_s)
    init_s = [0] * a4_ps.width
    init_s[ord_s[0]], init_s[ord_s[4]], init_s[ord_s[8]] = 2, 1, 3
    rows.append(_bench_pair(
        "d0_uniform", "d0_scc_12var_T1e9",
        lambda: a4_ps.apply(init_s, steps=10**9), lambda: v3_ps.apply(init_s, steps=10**9),
        rounds, "BigInt parity OK",
    ))
    return rows


def _run_guarded_dormant(
    a4_pool: ba.Pool, v3_pool: Any, v3: dict[str, Any], v3_root: Path, v3_timeout: float, rounds: int
) -> list[dict[str, Any]]:
    rows = []
    l0_a4, l0_v3 = ba.Limits(max_depth=0), v3["pid"].Limits(max_depth=0)

    guarded = (((0,), (1,), (2,)), ((2,), (), (0,)), ((1,), (), (3,)), ((3,), (), (1,)))
    pid_g, ord_g = ba.encode(guarded)
    a4_pg, v3_pg = a4_pool.analyze(pid_g), v3_pool.analyze(pid_g)
    init_g = [0] * a4_pg.width
    init_g[ord_g[0]], init_g[ord_g[1]] = 5, 1
    sv_g = ord_g[0]
    rows.append(_bench_pair(
        "guarded_dormant", "guard_flow_cycle_T1e9",
        lambda: a4_pg.evaluate(init_g, steps=10**9, stop_variable=sv_g),
        lambda: v3_pg.evaluate(init_g, steps=10**9, stop_variable=sv_g),
        rounds, "parity OK", mode="eval",
    ))

    pid_d, init_d, sv_d = _build_dormant_d0_wake()
    a4_pd = a4_pool.analyze(pid_d, limits=l0_a4)
    a4_res_d = a4_pd.evaluate(init_d, steps=6000, stop_variable=sv_d)
    assert a4_res_d.terminated and a4_res_d.steps == 5183
    a4_m_d = _bench_fn(lambda: a4_pd.evaluate(init_d, steps=6000, stop_variable=sv_d), rounds)
    v3_pd = v3_pool.analyze(pid_d, limits=l0_v3)
    v3_res_d = v3_pd.evaluate(init_d, steps=6000, stop_variable=sv_d)
    _assert_eval_parity("dormant_delta_d0_wake_T5183", a4_res_d, v3_res_d)
    t_w0 = time.perf_counter()
    v3_pd.evaluate(init_d, steps=6000, stop_variable=sv_d)
    if time.perf_counter() - t_w0 <= v3_timeout:
        v3_m_d = _bench_fn(lambda: v3_pd.evaluate(init_d, steps=6000, stop_variable=sv_d), max(3, rounds // 3), warmup=1)
        rows.append(_record("guarded_dormant", "dormant_delta_d0_wake_T5183", a4_m_d, v3_m_d, "parity OK"))
    else:
        rows.append(_record("guarded_dormant", "dormant_delta_d0_wake_T5183", a4_m_d, None, f"V3 timeout >{v3_timeout:.1f}s"))

    pid_c, init_c, sv_c = _build_crt_1m()
    a4_pc = a4_pool.analyze(pid_c, limits=l0_a4)
    a4_res_c = a4_pc.evaluate(init_c, steps=1_200_000, stop_variable=sv_c)
    assert a4_res_c.terminated and a4_res_c.steps == 1_078_207
    a4_m_c = _bench_fn(lambda: a4_pc.evaluate(init_c, steps=1_200_000, stop_variable=sv_c), max(3, rounds // 2), warmup=1)
    probe = _probe_v3_crt(v3_root, v3_timeout)
    if not probe.get("timed_out") and "error" not in probe:
        assert tuple(probe["values"]) == a4_res_c.values and probe["steps"] == a4_res_c.steps
        v3_m_c = {"p50_us": probe["us"], "p95_us": probe["us"], "samples": 1}
        rows.append(_record("guarded_dormant", "dormant_delta_crt_1M_steps", a4_m_c, v3_m_c, "parity OK"))
    else:
        rows.append(_record("guarded_dormant", "dormant_delta_crt_1M_steps", a4_m_c, None, f"V3 capped/timeout (>{v3_timeout:.1f}s)"))
    return rows


def _run_l0_deltas(a4_pool: ba.Pool, v3_pool: Any, v3: dict[str, Any], rounds: int) -> list[dict[str, Any]]:
    rows = []
    l0_a4, l0_v3 = ba.Limits(max_depth=0), v3["pid"].Limits(max_depth=0)

    a4_1771, v3_1771 = a4_pool.analyze(1771, limits=l0_a4), v3_pool.analyze(1771, limits=l0_v3)
    rows.append(_bench_pair(
        "l0_deltas", "pid1771_T1e12_stop2",
        lambda: a4_1771.evaluate((1, 3, 10**12), steps=10**12, stop_variable=2),
        lambda: v3_1771.evaluate((1, 3, 10**12), steps=10**12, stop_variable=2),
        rounds, "parity OK", mode="eval",
    ))

    b4 = [a4_pool.analyze(pid, limits=l0_a4) for pid in (1879, 2402, 2420)]
    b3 = [v3_pool.analyze(pid, limits=l0_v3) for pid in (1879, 2402, 2420)]
    inits = [(1000, 3, 2, 1)[: p.width] for p in b4]
    rows.append(_bench_pair(
        "l0_deltas", "loops_1879_2402_2420_T500",
        lambda: tuple(p.apply(x0, steps=500) for p, x0 in zip(b4, inits)),
        lambda: tuple(p.apply(x0, steps=500) for p, x0 in zip(b3, inits)),
        rounds, "parity OK",
    ))

    tri = (
        ba.Call(((3,), (), ()), (((0, 1), (), (7,)), ((7,), (), (1,)))),
        ((2,), (), (1, 4)), ((4,), (), (2,)), ((5,), (), (3, 6)), ((6,), (), (5,)),
    )
    pid_tri, ord_t = ba.encode(tri, index_to_name=True)
    a4_pt, v3_pt = a4_pool.analyze(pid_tri), v3_pool.analyze(pid_tri)
    orig = [500_000_500_000, 1, 1, 1, 0, 1, 0, 0]
    init_t = [orig[o] for o in ord_t]
    sv0 = ord_t.index(0)
    rows.append(_bench_pair(
        "l0_deltas", "quadratic_induction_T2e6_stop",
        lambda: a4_pt.evaluate(init_t, steps=2_000_000, stop_variable=sv0),
        lambda: v3_pt.evaluate(init_t, steps=2_000_000, stop_variable=sv0),
        max(3, rounds // 2), "parity OK", mode="eval",
    ))

    for label, pid in (
        ("pair_4693_T1e9", 4693), ("pair_5990_T1e9", 5990), ("pair_6398_T1e9", 6398),
        ("cross_pass_154142_T1e9", 154142), ("cross_pass_155324_T1e9", 155324), ("cross_pass_196501_T1e9", 196501),
    ):
        ap4, ap3 = a4_pool.analyze(pid, limits=l0_a4), v3_pool.analyze(pid, limits=l0_v3)
        init = tuple(10 + 7 * i for i in range(ap4.width))
        _assert_eval_parity(
            f"{label}_stop0", ap4.evaluate(init, steps=10**9, stop_variable=0), ap3.evaluate(init, steps=10**9, stop_variable=0)
        )
        rows.append(_bench_pair(
            "l0_deltas", label, lambda p4=ap4, x=init: p4.apply(x, steps=10**9),
            lambda p3=ap3, x=init: p3.apply(x, steps=10**9), rounds, "apply+stop parity OK",
        ))
    return rows


def _run_hierarchy_l1(a4_pool: ba.Pool, v3_pool: Any, v3: dict[str, Any], rounds: int) -> list[dict[str, Any]]:
    rows = []
    cases = (
        ("binomial_inverse.xd", "$triangular", (100_000,), "xd_triangular_100k"),
        ("arithmetic.xd", "$divmod", (10**9, 7), "xd_divmod_1e9_7"),
        ("stern_brocot.xd", "$stern_brocot_steps", (10**9, 7), "xd_stern_brocot_1e9_7"),
    )
    for fname, pname, args, label in cases:
        src = (REPO_ROOT / "examples" / fname).read_text(encoding="utf-8")
        a4_prog = a4_read_definitions(A4Tokens(src, fname))[pname]
        v3_prog = v3["read_definitions"](v3["Tokens"](src, fname))[pname]
        assert a4_prog.pid == v3_prog.pid, f"{pname}: PID mismatch"
        v3_an, v3_init, v3_outs = v3_pool.analyze(v3_prog.pid), v3_prog.initial_values(args), v3_prog.outputs
        rows.append(_bench_pair(
            "hierarchy_l1", label, lambda p=a4_prog, a=args: p.evaluate(a4_pool, a),
            lambda an=v3_an, x=v3_init, o=v3_outs: tuple(an.apply(x, steps=1)[i] for i in o),
            rounds, "PID+out parity OK",
        ))
    return rows


def _run_throughput_mnemo(v3: dict[str, Any], mode: str, rounds: int) -> list[dict[str, Any]]:
    rows = []
    pids_200 = list(range(1, 201))
    with ba.Pool() as a4_p:
        v3_p = v3["d0"].Pool()
        tracemalloc.start()
        for pid in pids_200:
            ap4, ap3 = a4_p.analyze(pid), v3_p.analyze(pid)
            x0 = [1] * ap4.width
            _assert_apply_parity(f"mixed_{pid}", ap4.apply(x0, steps=5), ap3.apply(x0, steps=5))
        v3_cur, _ = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        a4_kib, v3_kib = a4_p.stats()["tracked_bytes"] / 1024.0, v3_cur / 1024.0
        m4 = _bench_fn(lambda: [a4_p.analyze(i).apply([1] * a4_p.analyze(i).width, steps=5) for i in pids_200], max(3, rounds // 2))
        m3 = _bench_fn(lambda: [v3_p.analyze(i).apply([1] * v3_p.analyze(i).width, steps=5) for i in pids_200], max(3, rounds // 2))
        r4, r3 = len(pids_200) / (m4["p50_us"] / 1e6), len(pids_200) / (m3["p50_us"] / 1e6)
        rows.append(
            _record(
                "throughput_mnemo",
                "200_mixed_pids_analyze_eval_T5",
                m4,
                m3,
                f"A4={r4:,.0f} PIDs/s ({a4_kib:.1f} KiB) vs V3={r3:,.0f} PIDs/s ({v3_kib:.1f} KiB)",
            )
        )

    pids_50 = list(range(1, 51))
    l0_a4, l0_v3 = ba.Limits(max_depth=0), v3["pid"].Limits(max_depth=0)
    with tempfile.TemporaryDirectory() as tmp:
        db4, db3 = Path(tmp) / "a4.sqlite", Path(tmp) / "v3.sqlite"
        t0 = time.perf_counter_ns()
        with ba.Pool() as p4:
            v4_cold = [p4.analyze(i, limits=l0_a4).apply([2] * p4.analyze(i, limits=l0_a4).width, steps=20) for i in pids_50]
            st4, saved4 = p4.stats(), p4.save(db4)
        a4_cold_us = (time.perf_counter_ns() - t0) / 1000.0

        tracemalloc.start()
        t0 = time.perf_counter_ns()
        p3 = v3["d0"].Pool()
        v3_cold = [p3.analyze(i, limits=l0_v3).apply([2] * p3.analyze(i, limits=l0_v3).width, steps=20) for i in pids_50]
        p3.save(str(db3))
        v3_cold_us = (time.perf_counter_ns() - t0) / 1000.0
        v3_cur50, _ = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        _assert_apply_parity("50_pids_cold", tuple(v4_cold), tuple(v3_cold))
        rows.append(
            _record(
                "throughput_mnemo",
                "50_pids_cold_cook_save_sqlite",
                {"p50_us": a4_cold_us, "p95_us": a4_cold_us},
                {"p50_us": v3_cold_us, "p95_us": v3_cold_us},
                f"RAM {st4['tracked_bytes']/1024:.1f} vs {v3_cur50/1024:.1f} KiB; Disk {saved4['disk_payload_bytes']/1024:.1f} vs {db3.stat().st_size/1024:.1f} KiB",
            )
        )

        with ba.Pool() as p4_w:
            pr4 = [p4_w.analyze(i, limits=l0_a4) for i in pids_50]
            pr3 = [p3.analyze(i, limits=l0_v3) for i in pids_50]
            rows.append(
                _record(
                    "throughput_mnemo",
                    "50_pids_warm_ram_eval",
                    _bench_fn(lambda: [ap.apply([2] * ap.width, steps=20) for ap in pr4], rounds),
                    _bench_fn(lambda: [ap.apply([2] * ap.width, steps=20) for ap in pr3], rounds),
                    "parity OK",
                )
            )

        def reload_a4() -> list[tuple[int, ...]]:
            with ba.Pool() as p:
                p.load(db4)
                return [p.analyze(i, limits=l0_a4).apply([2] * p.analyze(i, limits=l0_a4).width, steps=20) for i in pids_50]

        def reload_v3() -> list[tuple[int, ...]]:
            p = v3["d0"].Pool()
            p.load(str(db3))
            return [p.analyze(i, limits=l0_v3).apply([2] * p.analyze(i, limits=l0_v3).width, steps=20) for i in pids_50]

        _assert_apply_parity("50_pids_reload", tuple(reload_a4()), tuple(reload_v3()))
        rows.append(
            _record(
                "throughput_mnemo",
                "50_pids_sqlite_reload_eval",
                _bench_fn(reload_a4, max(3, rounds // 2), warmup=1),
                _bench_fn(reload_v3, max(3, rounds // 2), warmup=1),
                "parity OK",
            )
        )

    c_count = 20_000 if mode == "quick" else 100_000
    c_rounds = max(3, rounds // 3)
    v3_decode, v3_family = v3["pid"].decode, v3["current_family"]
    for pid in range(1, 1001):
        assert ba.decode(pid, limits=l0_a4) == v3_decode(pid, limits=l0_v3), f"decode parity pid={pid}"
    m4_c = _bench_fn(lambda: ba.census(1, c_count, limits=l0_a4, quotient=True), c_rounds, warmup=1)
    m3_c = _bench_fn(
        lambda: sum(1 for pid in range(1, c_count + 1) if v3_family(v3_decode(pid, limits=l0_v3)) == "D0"),
        c_rounds,
        warmup=1,
    )
    r4_c, r3_c = c_count / (m4_c["p50_us"] / 1e6), c_count / (m3_c["p50_us"] / 1e6)
    rows.append(
        _record(
            "throughput_mnemo",
            f"census_{c_count // 1000}k_decode_classify",
            m4_c,
            m3_c,
            f"A4={r4_c:,.0f} vs V3={r3_c:,.0f} PIDs/s (1k decode parity OK)",
        )
    )
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description="Benchmark Blind v0.4.0 vs Blind-V3")
    parser.add_argument("--mode", choices=("quick", "full"), default="quick")
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--v3-root", type=Path, default=Path(os.environ.get("BLIND_V3_ROOT", str(DEFAULT_V3_ROOT))))
    parser.add_argument("--v3-timeout", type=float, default=3.0)
    parser.add_argument("--_v3-probe-crt", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args._v3_probe_crt:
        return _run_crt_probe(args.v3_root)
    if not args.v3_root.is_dir() or not (args.v3_root / "d0.py").is_file():
        print(f"[SKIP] Blind-V3 not found at '{args.v3_root}'. Pass --v3-root <path> or set BLIND_V3_ROOT.")
        return 0

    backend_info = _detect_v3_backends(args.v3_root)
    v3 = _import_v3(args.v3_root)
    rounds = 9 if args.mode == "quick" else 25
    print(f"Blind: v0.4.0 (Rust native via {ba._native.find_library().name})")
    print(f"Blind-V3: {backend_info['description']} @ {args.v3_root}")
    print(f"Mode: {args.mode} (rounds={rounds}, v3_timeout={args.v3_timeout:.1f}s)\n")

    rows: list[dict[str, Any]] = []
    with ba.Pool() as a4_pool:
        v3_pool = v3["d0"].Pool()
        rows.extend(_run_d0_uniform(a4_pool, v3_pool, rounds))
        rows.extend(_run_guarded_dormant(a4_pool, v3_pool, v3, args.v3_root, args.v3_timeout, rounds))
        rows.extend(_run_l0_deltas(a4_pool, v3_pool, v3, rounds))
        rows.extend(_run_hierarchy_l1(a4_pool, v3_pool, v3, rounds))
    rows.extend(_run_throughput_mnemo(v3, args.mode, rounds))

    print("| Case | Blind p50 (us) | Blind-V3 p50 (us) | Speedup A4/V3 | RAM/Notes |")
    print("|---|---:|---:|---:|---|")
    speedups: list[float] = []
    for r in rows:
        v3_str = f"{r['v3_p50_us']:.2f}" if r["v3_p50_us"] is not None else "TIMEOUT"
        if r["speedup_a4_over_v3"] is not None:
            speedups.append(r["speedup_a4_over_v3"])
            sp_str = f"{r['speedup_a4_over_v3']:.2f}x"
        else:
            sp_str = "N/A"
        print(f"| {r['case']} | {r['a4_p50_us']:.2f} | {v3_str} | {sp_str} | {r['notes']} |")

    geomean = math.exp(sum(math.log(s) for s in speedups) / len(speedups)) if speedups else 0.0
    print(f"\nMatched cases: {len(speedups)}/{len(rows)}, Geometric mean speedup (A4/V3): {geomean:.2f}x")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps({"mode": args.mode, "a4_backend": "rust_native", "v3_backend": backend_info, "geomean_speedup": geomean, "rows": rows}, indent=2),
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
