"""Definitions of the 5 North Star benchmark suites for Blind."""

from __future__ import annotations

import shutil
import statistics
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

import blind_tipl as ba
from blind_tipl.compiler import run_script
from blind_tipl.compiler.programs import read_definitions
from blind_tipl.compiler.syntax import Tokens
from blind_tipl.oracle import oracle_decode, oracle_evaluate

REPO_ROOT = Path(__file__).resolve().parents[1]


def _bench_fn(fn, rounds: int, warmup: int = 2) -> dict:
    for _ in range(warmup):
        fn()
    samples_us: list[float] = []
    for _ in range(rounds):
        t0 = time.perf_counter_ns()
        fn()
        t1 = time.perf_counter_ns()
        samples_us.append((t1 - t0) / 1000.0)
    samples_us.sort()
    p50 = statistics.median(samples_us)
    p95 = samples_us[min(len(samples_us) - 1, int(0.95 * len(samples_us)))]
    return {"p50_us": p50, "p95_us": p95, "samples": len(samples_us)}


def run_d0_core(rounds: int) -> list[dict]:
    results = []
    with ba.Pool() as pool:
        # 1. PID 7 hot
        p7 = pool.analyze(7)
        assert p7.apply((3, 4), steps=2) == (0, 7)
        m = _bench_fn(lambda: p7.evaluate((3, 4), steps=2, stop_variable=0), rounds)
        results.append({"suite": "d0_core", "case": "pid7_hot_stop", **m})

        # 2. Fibonacci 2x2 at T = 10_000 (Cayley-Hamilton + BigInt)
        fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
        pid_fib, order = ba.encode(fib)
        pf = pool.analyze(pid_fib)
        init_f = [0] * pf.width
        init_f[order[0]] = 1
        init_f[order[1]] = 1
        assert pf.apply(init_f, steps=10)[order[0]] == 89
        m = _bench_fn(lambda: pf.apply(init_f, steps=200), rounds)
        results.append({"suite": "d0_core", "case": "fib_2x2_T200_bigint", **m})

        # 3. Guarded D0 cycle at T = 10^9
        guarded = (
            ((0,), (1,), (2,)),
            ((2,), (), (0,)),
            ((1,), (), (3,)),
            ((3,), (), (1,)),
        )
        pid_g, ord_g = ba.encode(guarded)
        pg = pool.analyze(pid_g)
        init_g = [0] * pg.width
        init_g[ord_g[0]] = 5
        init_g[ord_g[1]] = 1
        o_vals, *_ = oracle_evaluate(ba.decode(pid_g), init_g, steps=20)
        assert pg.apply(init_g, steps=20) == o_vals
        m = _bench_fn(lambda: pg.evaluate(init_g, steps=10**9, stop_variable=ord_g[0]), rounds)
        results.append({"suite": "d0_core", "case": "guard_flow_cycle_T1e9", **m})

        # 4. Wide 13-variable cyclic permutation at T = 10^9
        rot = tuple([((i,), (), (i + 1,)) for i in range(11, -1, -1)] + [((12,), (), (0,))])
        pid_r, ord_r = ba.encode(rot)
        pr = pool.analyze(pid_r)
        init_r = [0] * pr.width
        init_r[ord_r[0]] = 42
        assert pr.apply(init_r, steps=12)[ord_r[0]] == 42
        m = _bench_fn(lambda: pr.apply(init_r, steps=10**9 + 5), rounds)
        results.append({"suite": "d0_core", "case": "perm_12_cycle_T1e9", **m})

        # 5. 12-variable non-functional SCC D0 system (three 4-var cyclic/linear blocks) at T = 10^9
        scc_tree = (
            ((0,), (), (1,)),
            ((1,), (), (2,)),
            ((2,), (), (3,)),
            ((3,), (), (0, 4)),
            ((4,), (), (5,)),
            ((5,), (), (6,)),
            ((6,), (), (7,)),
            ((7,), (), (4, 8)),
            ((8,), (), (9,)),
            ((9,), (), (10,)),
            ((10,), (), (11,)),
            ((11,), (), (8,)),
        )
        pid_s, ord_s = ba.encode(scc_tree)
        ps = pool.analyze(pid_s)
        init_s = [0] * ps.width
        init_s[ord_s[0]] = 2
        init_s[ord_s[4]] = 1
        init_s[ord_s[8]] = 3
        o_scc, *_ = oracle_evaluate(ba.decode(pid_s), init_s, steps=20)
        assert ps.apply(init_s, steps=20) == o_scc
        m = _bench_fn(lambda: ps.apply(init_s, steps=10**9), rounds)
        results.append({"suite": "d0_core", "case": "d0_scc_12var_T1e9", **m})

    return results


def run_l0_deltas(rounds: int) -> list[dict]:
    results = []
    l0 = ba.Limits(max_depth=0)
    with ba.Pool() as pool:
        # 1. PID 1771 at T = 10^12
        p1771 = pool.analyze(1771, limits=l0)
        res = p1771.evaluate((1, 3, 10**12), steps=10**12, stop_variable=2)
        assert res.steps == 250_000_000_000 and res.terminated
        m = _bench_fn(lambda: p1771.evaluate((1, 3, 10**12), steps=10**12, stop_variable=2), rounds)
        results.append({"suite": "l0_deltas", "case": "pid1771_T1e12_stop", **m})

        # 2. Resource loops 1879, 2402, 2420 batch
        batch = [pool.analyze(pid, limits=l0) for pid in (1879, 2402, 2420)]
        inits = [(1000, 3, 2, 1)[: p.width] for p in batch]
        for pid, p, x0 in zip((1879, 2402, 2420), batch, inits):
            ov, *_ = oracle_evaluate(oracle_decode(pid, l0), x0, steps=20)
            assert p.apply(x0, steps=20) == ov
        m = _bench_fn(lambda: [p.apply(x0, steps=500) for p, x0 in zip(batch, inits)], rounds)
        results.append({"suite": "l0_deltas", "case": "loops_1879_2402_2420_T500", **m})

        # 3. Pure L0 dynamic induction: countdown (0, 1 -> 2), (2 -> 1), wait -> quadratic CALL
        tri = (
            ba.Call(((3,), (), ()), (((0, 1), (), (7,)), ((7,), (), (1,)))),
            ((2,), (), (1, 4)),
            ((4,), (), (2,)),
            ((5,), (), (3, 6)),
            ((6,), (), (5,)),
        )
        pid_tri, ord_t = ba.encode(tri, index_to_name=True)
        pt = pool.analyze(pid_tri)
        orig = [500_000_500_000, 1, 1, 1, 0, 1, 0, 0]
        init_t = [orig[o] for o in ord_t]
        sv0 = ord_t.index(0)
        assert pt.evaluate(init_t, steps=2_000_000, stop_variable=sv0).steps == 1_000_000
        m = _bench_fn(lambda: pt.evaluate(init_t, steps=2_000_000, stop_variable=sv0), rounds)
        results.append({"suite": "l0_deltas", "case": "quadratic_induction_T1e6", **m})

        # 4. Dormant-delta-then-D0-wake multi-phase L0 PID:
        # Three coprime D0 cycles (periods 13, 17, 23 => 5,083 steps) advance before
        # simultaneously unlocking the guard on a dormant delta loop that drains 100 units.
        def _cycle_ops(start_idx: int, length: int) -> list:
            return [
                ((start_idx + i,), (), (start_idx + (i + 1) % length,))
                for i in range(length - 1, -1, -1)
            ]

        wake_src, mid, b_var, a_var, out_var, b_bak = 56, 57, 58, 59, 60, 61
        dormant_tree = (
            ((a_var, b_var), (), (out_var, b_bak)),
            ((b_bak,), (), (b_var,)),
            ((wake_src,), (1, 15), (mid,)),
            ((mid,), (33,), (b_var,)),
            ((mid,), (), (wake_src,)),
            *_cycle_ops(0, 14),
            *_cycle_ops(14, 18),
            *_cycle_ops(32, 24),
        )
        pid_dormant, ord_d = ba.encode(dormant_tree, limits=l0, index_to_name=True)
        pd = pool.analyze(pid_dormant, limits=l0)
        orig_d = [0] * 62
        orig_d[2] = 1
        orig_d[16] = 1
        orig_d[34] = 1
        orig_d[wake_src] = 1
        orig_d[a_var] = 100
        init_d = [orig_d[o] for o in ord_d]
        sv_a = ord_d.index(a_var)
        idx_out = ord_d.index(out_var)
        res_d = pd.evaluate(init_d, steps=6000, stop_variable=sv_a)
        assert res_d.terminated and res_d.steps == 5183 and res_d.values[idx_out] == 100
        m_d = _bench_fn(lambda: pd.evaluate(init_d, steps=6000, stop_variable=sv_a), rounds)
        results.append({"suite": "l0_deltas", "case": "dormant_delta_d0_wake_T5183", **m_d})

        # 5. Multi-stage coprime CRT dormancy (>1,000,000 D0 steps) within width <= 64:
        # Four cascaded coprime cycle stages (periods 7*9=63, 5*7=35, 5*7=35, 3*5=15)
        # advance 1,078,182 D0 steps before unlocking the delta loop that drains 25 units.
        def _guarded_cycle_ops(start_idx: int, length: int, guard: int | None = None) -> list:
            g = (guard,) if guard is not None else ()
            return [
                ((start_idx + i,), g, (start_idx + (i + 1) % length,))
                for i in range(length - 1, -1, -1)
            ]

        crt_lens = (8, 10, 6, 8, 6, 8, 4, 6)
        crt_offs = []
        cur_off = 0
        for clen in crt_lens:
            crt_offs.append(cur_off)
            cur_off += clen
        w_crt, t1_crt, t2_crt, t3_crt, b_crt, a_crt, out_crt, bbak_crt = range(56, 64)
        crt_tree = (
            ((a_crt, b_crt), (), (out_crt, bbak_crt)),
            ((bbak_crt,), (), (b_crt,)),
            ((w_crt,), (crt_offs[0] + 1, crt_offs[1] + 1), (t1_crt,)),
            *_guarded_cycle_ops(crt_offs[2], crt_lens[2], t1_crt),
            *_guarded_cycle_ops(crt_offs[3], crt_lens[3], t1_crt),
            ((t1_crt,), (crt_offs[2] + 1, crt_offs[3] + 1), (t2_crt,)),
            *_guarded_cycle_ops(crt_offs[4], crt_lens[4], t2_crt),
            *_guarded_cycle_ops(crt_offs[5], crt_lens[5], t2_crt),
            ((t2_crt,), (crt_offs[4] + 1, crt_offs[5] + 1), (t3_crt,)),
            *_guarded_cycle_ops(crt_offs[6], crt_lens[6], t3_crt),
            *_guarded_cycle_ops(crt_offs[7], crt_lens[7], t3_crt),
            ((t3_crt,), (crt_offs[6] + 1, crt_offs[7] + 1), (b_crt,)),
            ((t3_crt,), (), (w_crt,)),
            ((t2_crt,), (), (w_crt,)),
            ((t1_crt,), (), (w_crt,)),
            *_guarded_cycle_ops(crt_offs[0], crt_lens[0]),
            *_guarded_cycle_ops(crt_offs[1], crt_lens[1]),
        )
        pid_crt, ord_crt = ba.encode(crt_tree, limits=l0, index_to_name=True)
        pcrt = pool.analyze(pid_crt, limits=l0)
        orig_crt = [0] * 64
        for off in crt_offs:
            orig_crt[off + 2] = 1
        orig_crt[w_crt] = 1
        orig_crt[a_crt] = 25
        init_crt = [orig_crt[o] for o in ord_crt]
        sv_crt_a = ord_crt.index(a_crt)
        idx_crt_out = ord_crt.index(out_crt)
        o_crt_prefix, *_ = oracle_evaluate(ba.decode(pid_crt, limits=l0), init_crt, steps=200)
        assert pcrt.apply(init_crt, steps=200) == o_crt_prefix
        res_crt = pcrt.evaluate(init_crt, steps=1_200_000, stop_variable=sv_crt_a)
        assert res_crt.terminated and res_crt.steps == 1_078_207 and res_crt.values[idx_crt_out] == 25
        m_crt = _bench_fn(
            lambda: pcrt.evaluate(init_crt, steps=1_200_000, stop_variable=sv_crt_a),
            max(3, rounds // 2),
            warmup=1,
        )
        results.append({"suite": "l0_deltas", "case": "dormant_delta_crt_1M_steps", **m_crt})

    return results


def run_hierarchy_xd(rounds: int) -> list[dict]:
    results = []
    with ba.Pool() as pool:
        for fname in ("arithmetic.xd", "binomial_inverse.xd", "stern_brocot.xd", "counter_machine.xd"):
            p = REPO_ROOT / "examples" / fname
            src = p.read_text(encoding="utf-8")
            # Warm compile once to measure execution, and full script parse+eval separately
            if fname == "arithmetic.xd":
                progs = read_definitions(Tokens(src, fname))
                divmod_prog = progs["$divmod"]
                assert divmod_prog.evaluate(pool, (1_000_000_000, 7)) == (142_857_142, 6)
                m_div = _bench_fn(lambda dm=divmod_prog: dm.evaluate(pool, (1_000_000_000, 7)), rounds)
                results.append({"suite": "hierarchy_xd", "case": "xd_divmod_1e9_7", **m_div})
            if fname == "binomial_inverse.xd":
                progs = read_definitions(Tokens(src, fname))
                tri = progs["$triangular"]
                assert tri.evaluate(pool, (1000,)) == (500500,)
                m = _bench_fn(lambda tr=tri: tr.evaluate(pool, (100_000,)), rounds)
                results.append({"suite": "hierarchy_xd", "case": "xd_triangular_100k", **m})
                binv = progs["$binomial_inv2"]
                assert binv.evaluate(pool, (5_000_000_000,)) == (99_999, 50_000)
                m_binv = _bench_fn(lambda bv=binv: bv.evaluate(pool, (5_000_000_000,)), rounds)
                results.append({"suite": "hierarchy_xd", "case": "xd_binomial_inv2_5e9", **m_binv})
            if fname == "stern_brocot.xd":
                progs = read_definitions(Tokens(src, fname))
                sb = progs["$stern_brocot_steps"]
                assert sb.evaluate(pool, (1_000_000_000, 7)) == (285_714_291, 1, 1)
                m_sb = _bench_fn(lambda sbp=sb: sbp.evaluate(pool, (1_000_000_000, 7)), rounds)
                results.append({"suite": "hierarchy_xd", "case": "xd_stern_brocot_1e9_7", **m_sb})
            m_script = _bench_fn(lambda s=src, pt=p: list(run_script(s, pool, path=pt)), rounds)
            results.append({"suite": "hierarchy_xd", "case": f"script_{fname}", **m_script})
    return results


def run_mnemotechnics(rounds: int) -> list[dict]:
    l0 = ba.Limits(max_depth=0)
    pids = list(range(1, 51))
    with tempfile.TemporaryDirectory() as tmp:
        db = Path(tmp) / "bench_mnemo.sqlite"

        # Cold cook + eval
        def cold_run():
            with ba.Pool() as p:
                for pid in pids:
                    ap = p.analyze(pid, limits=l0)
                    ap.apply([2] * ap.width, steps=20)
                return p.stats(), p.save(db)

        t0 = time.perf_counter_ns()
        st_cold, saved = cold_run()
        cold_us = (time.perf_counter_ns() - t0) / 1000.0

        # Warm RAM reuse across same pool
        with ba.Pool() as p_warm:
            progs = [p_warm.analyze(pid, limits=l0) for pid in pids]
            for ap in progs:
                ap.apply([2] * ap.width, steps=20)
            m_warm = _bench_fn(
                lambda: [ap.apply([2] * ap.width, steps=20) for ap in progs],
                rounds,
            )

        # Disk load + eval in fresh pool
        def disk_reload():
            with ba.Pool() as p2:
                p2.load(db)
                for pid in pids:
                    ap = p2.analyze(pid, limits=l0)
                    ap.apply([2] * ap.width, steps=20)

        m_disk = _bench_fn(disk_reload, max(3, rounds // 2), warmup=1)

        # Incremental 50 + 10 delta save into isolated copies of the 50-PID DB
        inc_rounds = max(3, rounds // 2)
        extra_pids = list(range(51, 61))
        inc_dbs = []
        for idx in range(inc_rounds + 1):
            db_copy = Path(tmp) / f"bench_mnemo_inc_{idx}.sqlite"
            shutil.copy2(db, db_copy)
            inc_dbs.append(db_copy)
        inc_iter = iter(inc_dbs)

        def incremental_50_plus_10():
            target_db = next(inc_iter)
            with ba.Pool() as p3:
                p3.load(target_db)
                for pid in extra_pids:
                    ap = p3.analyze(pid, limits=l0)
                    ap.apply([2] * ap.width, steps=20)
                p3.save(target_db)

        m_inc = _bench_fn(incremental_50_plus_10, inc_rounds, warmup=1)

        # Attached persistent WAL session: attach_disk + 10 new PIDs (51..60) + flush_disk
        att_dbs = []
        for idx in range(inc_rounds + 1):
            db_att = Path(tmp) / f"bench_mnemo_att_{idx}.sqlite"
            shutil.copy2(db, db_att)
            att_dbs.append(db_att)
        att_iter = iter(att_dbs)

        def attached_flush_10():
            target_db = next(att_iter)
            with ba.Pool() as p4:
                loaded = p4.attach_disk(target_db)
                assert loaded >= len(pids)
                for pid in extra_pids:
                    ap = p4.analyze(pid, limits=l0)
                    ap.apply([2] * ap.width, steps=20)
                p4.flush_disk()

        m_att = _bench_fn(attached_flush_10, inc_rounds, warmup=1)
        return [
            {
                "suite": "mnemotechnics",
                "case": "50_pids_cold_cook_and_save",
                "p50_us": cold_us,
                "p95_us": cold_us,
                "samples": 1,
                "ram_bytes": st_cold["tracked_bytes"],
                "disk_bytes": saved["disk_payload_bytes"],
            },
            {
                "suite": "mnemotechnics",
                "case": "50_pids_warm_ram_eval",
                **m_warm,
                "ram_bytes": st_cold["tracked_bytes"],
                "disk_bytes": saved["disk_payload_bytes"],
            },
            {
                "suite": "mnemotechnics",
                "case": "50_pids_sqlite_wal_reload_eval",
                **m_disk,
                "ram_bytes": st_cold["tracked_bytes"],
                "disk_bytes": saved["disk_payload_bytes"],
            },
            {
                "suite": "mnemotechnics",
                "case": "50_plus_10_incremental_delta_save",
                **m_inc,
                "ram_bytes": st_cold["tracked_bytes"],
                "disk_bytes": saved["disk_payload_bytes"],
            },
            {
                "suite": "mnemotechnics",
                "case": "attached_wal_incremental_flush_10",
                **m_att,
                "ram_bytes": st_cold["tracked_bytes"],
                "disk_bytes": saved["disk_payload_bytes"],
            },
        ]


def run_throughput_corpus(rounds: int) -> list[dict]:
    pids = list(range(1, 201))
    with ba.Pool() as pool:
        def batch():
            for pid in pids:
                ap = pool.analyze(pid)
                ap.apply([1] * ap.width, steps=5)

        m = _bench_fn(batch, max(3, rounds // 2))
        pids_per_sec = len(pids) / (m["p50_us"] / 1_000_000.0)
        return [
            {
                "suite": "throughput_corpus",
                "case": "200_mixed_pids_analyze_eval_T5",
                **m,
                "pids_per_sec": pids_per_sec,
                "ram_bytes": pool.stats()["tracked_bytes"],
            }
        ]
