"""Blind v2.8.0 end-to-end test suite covering all 4 waves & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as bt  # noqa: E402

FORBIDDEN_LEAN4_TOKENS = (
    "axiom ",
    "\naxiom",
    "sorry",
    "admit",
    "import Mathlib",
    "native_decide",
    "unsafe ",
    "implemented_by",
)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _audit_zero_axiom_lean4(src: str, *, stop_var: int = 0) -> None:
    assert isinstance(src, str) and src.strip()
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"
    sig = f"theorem never_zero (t : Nat) : (runSteps t initState).x{stop_var} > 0"
    assert sig in src, f"missing expected Lean 4 theorem signature: {sig}"


def _axiom_name(cert: dict) -> str:
    ax = cert["axiom"]
    if isinstance(ax, str):
        return ax
    if isinstance(ax, dict) and ax:
        return next(iter(ax.keys()))
    raise AssertionError(f"unexpected axiom shape: {ax!r}")


def _collect_v280_parity_probe() -> dict:
    l0 = bt.Limits(max_depth=0)
    pool = bt.Pool()

    # Wave 1: analyze compaction check (200 PIDs for quick parity)
    for pid in range(10_000_000, 10_000_200):
        pool.analyze(pid, limits=l0)
    st = pool.stats()

    # Wave 2: GradedKerFaceL0, BCT, Pisano
    p_gk = pool.analyze(10_022_894, limits=l0)
    gk_init = [100_000 + i for i in range(p_gk.width)]
    r_gk = p_gk.evaluate(gk_init, steps=1_000_000)

    bct = bt.eval_universal_bct_l0("11010", "1011", max_steps=50_000)

    p78 = pool.analyze(78_762_399, limits=l0)
    r78_a = p78.evaluate([7, 11, 3, 5, 13], steps=20_000, stop_variable=0)
    r78_b = p78.evaluate([11, 13, 17, 19, 23], steps=50_000, stop_variable=0)

    p70 = pool.analyze(70_641_663, limits=l0)
    r70 = p70.evaluate([7, 11, 3, 5, 13], steps=10**15)
    p97 = pool.analyze(97_457_252, limits=l0)
    r97 = p97.evaluate([11, 13, 17, 19, 23], steps=10**15)

    # Wave 3: CountdownTimerClosedL0 inspect, census & eval
    insp_79 = pool.inspect(7_900_273)
    cen_79 = bt.census(7_900_270, 10)
    p79 = pool.analyze(7_900_273)
    r79 = p79.evaluate([100_000 + i for i in range(p79.width)], steps=100_000)

    # Wave 4: prove_never + hunt_frontier_batch(primes_only=...)
    proofs = {}
    for pid, init in [
        (70_641_659, [3, 5, 7, 11, 13]),
        (70_641_663, [5, 2, 7, 3, 11]),
        (97_457_252, [2, 3, 5, 7, 11]),
        (97_509_092, [2, 3, 5, 7, 11, 13]),
        (4_251_325_982, [1, 2, 3, 4]),
    ]:
        res = bt.prove_never(pid, init, 0, limits=l0, lean4=True)
        assert res is not None, f"failed to prove PID {pid}"
        proofs[str(pid)] = {
            "axiom": res["certificate"]["axiom"],
            "lean4_len": len(res["lean4"]),
            "lean4": res["lean4"],
        }

    fp = bt.prove_never(78_762_399, [7, 11, 3, 5, 13], 0, limits=l0)

    h_all = bt.hunt_frontier_batch(1, 2_000, max_steps=500, threads=1, primes_only=False)
    h_pri = bt.hunt_frontier_batch(1, 2_000, max_steps=500, threads=1, primes_only=True)
    for rep in (h_all, h_pri):
        rep.pop("elapsed_ms", None)
        rep.pop("census_elapsed_ms", None)
        rep.pop("pids_per_sec", None)

    return {
        "version": bt.__version__,
        "stats_entries": st["ir_entries"],
        "gk_values": list(r_gk.values),
        "bct_exact": bct["exact_match"],
        "bct_pool_agreed": bct["pool_agreed"],
        "bct_steps": bct["bct_steps_completed"],
        "r78_a_fz": [r78_a.first_zero.kind, r78_a.first_zero.step],
        "r78_b_fz": [r78_b.first_zero.kind, r78_b.first_zero.step],
        "r70_values": [str(v) for v in r70.values],
        "r97_values": [str(v) for v in r97.values],
        "insp_79_recipe": insp_79["solver_recipe"],
        "cen_79_hier": cen_79["hierarchy_breakdown"],
        "r79_values": list(r79.values),
        "proofs": proofs,
        "fp_none": fp is None,
        "h_all": h_all,
        "h_pri": h_pri,
    }


class TestBlindV280(unittest.TestCase):
    # ------------------------------------------------------------------
    # Wave 1: Pool memory compaction & DiskStore v5 round-trip
    # ------------------------------------------------------------------

    def test_01_wave1_pool_compaction_and_diskstore_v5(self) -> None:
        l0 = bt.Limits(max_depth=0)
        pool = bt.Pool(max_ram_bytes=256 * 1024 * 1024)
        n_pids = 2_000
        start_pid = 10_000_000
        for pid in range(start_pid, start_pid + n_pids):
            pool.analyze(pid, limits=l0)
        stats = pool.stats()
        bytes_per_pid = stats["tracked_bytes"] / n_pids
        self.assertLess(
            bytes_per_pid,
            1_200.0,
            f"expected < 1,200 B/PID on 2,000 L0 analyze, got {bytes_per_pid:.1f} B/PID",
        )

        # Wave 1 eval compaction: 2,000 L0 + eval(1000) <= 2.2 KB/PID & 2,000 Canonical <= 2.6 KB/PID
        for label, lim, cap_b in [
            ("L0", l0, 2_200.0),
            ("Canonical", bt.Limits(), 2_600.0),
        ]:
            p_eval = bt.Pool(max_ram_bytes=256 * 1024 * 1024)
            for pid in range(10_000_001, 10_002_001):
                prog = p_eval.analyze(pid, limits=lim)
                prog.evaluate([3 + i for i in range(prog.width)], steps=1_000)
            b_per_pid = p_eval.stats()["tracked_bytes"] / 2_000.0
            self.assertLessEqual(
                b_per_pid,
                cap_b,
                f"2,000 {label} + eval(1000) used {b_per_pid:.1f} B/PID (> {cap_b:.0f})",
            )

        # Evaluate a few D0/L0 PIDs and verify DiskStore v5 save -> load round-trip
        sample_pids = [10_000_001, 10_000_017, 10_022_894]
        expected: dict[int, list[int]] = {}
        for pid in sample_pids:
            prog = pool.analyze(pid, limits=l0)
            init = [3 + i for i in range(prog.width)]
            expected[pid] = prog.evaluate(init, steps=200).values

        with tempfile.TemporaryDirectory() as tmp:
            store_path = Path(tmp) / "v280_roundtrip.db"
            save_info = pool.save(store_path)
            self.assertGreater(save_info["disk_payload_bytes"], 0)

            pool2 = bt.Pool(max_ram_bytes=256 * 1024 * 1024)
            load_info = pool2.load(store_path)
            self.assertGreater(load_info["loaded"], 0)
            for pid, exp_vals in expected.items():
                prog2 = pool2.analyze(pid, limits=l0)
                init = [3 + i for i in range(prog2.width)]
                got = prog2.evaluate(init, steps=200).values
                self.assertEqual(got, exp_vals, f"DiskStore v5 parity mismatch on PID {pid}")

    # ------------------------------------------------------------------
    # Wave 2: Warm GradedKerFaceL0, UniversalBctL0 u64 loop, Pisano macro
    # ------------------------------------------------------------------

    def test_02_wave2_l0_hotpath_and_pisano_accel(self) -> None:
        l0 = bt.Limits(max_depth=0)
        pool = bt.Pool()

        # GradedKerFaceL0 PID 10,022,894 warm < 2 ms at T=10^6
        p_gk = pool.analyze(10_022_894, limits=l0)
        gk_init = [100_000 + i for i in range(p_gk.width)]
        r_cold = p_gk.evaluate(gk_init, steps=1_000_000)
        # Warm call after initial compilation
        t0 = time.perf_counter()
        r_warm = p_gk.evaluate(gk_init, steps=1_000_000)
        warm_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(r_warm.values, r_cold.values)
        self.assertEqual(r_warm.steps, 1_000_000)
        self.assertLess(warm_ms, 2.0, f"PID 10,022,894 warm eval took {warm_ms:.3f} ms (>= 2 ms)")

        # UniversalBctL0 340-bit exact & fast
        t_bct = time.perf_counter()
        bct = bt.eval_universal_bct_l0("11010", "1011", max_steps=50_000)
        bct_ms = (time.perf_counter() - t_bct) * 1000.0
        self.assertTrue(bct["exact_match"])
        self.assertTrue(bct["pool_agreed"])
        self.assertGreater(bct["bct_steps_completed"], 0)
        self.assertLess(bct_ms, 5_000.0, f"eval_universal_bct_l0 took {bct_ms:.1f} ms")

        # Halting Pisano PID 78,762,399
        p78 = pool.analyze(78_762_399, limits=l0)
        r78_a = p78.evaluate([7, 11, 3, 5, 13], steps=20_000, stop_variable=0)
        self.assertEqual(r78_a.first_zero.kind, "found")
        self.assertEqual(r78_a.first_zero.step, 6_943)

        r78_b = p78.evaluate([11, 13, 17, 19, 23], steps=50_000, stop_variable=0)
        self.assertEqual(r78_b.first_zero.kind, "found")
        self.assertEqual(r78_b.first_zero.step, 31_532)

        # Non-halting Pisano PIDs 70,641,663 & 97,457,252 at T=10^15 (bit-exact & semigroup split)
        for pid, init in [
            (70_641_663, [7, 11, 3, 5, 13]),
            (70_641_663, [5, 2, 7, 3, 11]),
            (97_457_252, [11, 13, 17, 19, 23]),
            (97_457_252, [2, 3, 5, 7, 11]),
        ]:
            prog = pool.analyze(pid, limits=l0)
            r_small_a = prog.evaluate(init, steps=100)
            # Step 100 times one-by-one to cross-check exactness
            cur = list(init)
            for _ in range(100):
                cur = list(prog.evaluate(cur, steps=1).values)
            self.assertEqual(list(r_small_a.values), cur, f"PID {pid} T=100 bit-exactness mismatch")

            t_hi = time.perf_counter()
            r_1e15 = prog.evaluate(init, steps=10**15)
            hi_ms = (time.perf_counter() - t_hi) * 1000.0
            self.assertEqual(r_1e15.steps, 10**15)
            self.assertFalse(r_1e15.terminated)
            self.assertEqual(len(r_1e15.values), len(init))
            r_pre = prog.evaluate(init, steps=10**15 - 17)
            r_split = prog.evaluate(list(r_pre.values), steps=17)
            self.assertEqual(r_1e15.values, r_split.values, f"PID {pid} T=10^15 split mismatch")
            self.assertLess(hi_ms, 50.0, f"PID {pid} T=10^15 took {hi_ms:.2f} ms")

    # ------------------------------------------------------------------
    # Wave 3: CountdownTimerClosedL0 inspect, census & eval
    # ------------------------------------------------------------------

    def test_03_wave3_countdown_timer_closed_l0(self) -> None:
        pool = bt.Pool()
        cert = pool.inspect(7_900_273)
        self.assertIn("CountdownTimerClosedL0", cert["solver_recipe"])

        cen = bt.census(7_900_270, 10)
        hier_map = {h["class"]: h for h in cen["hierarchy_breakdown"]}
        self.assertIn("CountdownTimerClosedL0", hier_map)
        self.assertGreaterEqual(hier_map["CountdownTimerClosedL0"]["count"], 1)
        self.assertEqual(hier_map.get("GeneralHierarchical", {"count": 0})["count"], 0)

        prog = pool.analyze(7_900_273)
        init = [100_000 + i for i in range(prog.width)]
        t0 = time.perf_counter()
        res = prog.evaluate(init, steps=100_000)
        ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(res.steps, 100_000)
        self.assertEqual(list(res.values), [0, 0, 100_002, 0])
        # Verify exactness against direct 20-step simulation (converges to fixed point)
        r20 = prog.evaluate(init, steps=20)
        self.assertEqual(res.values, r20.values)
        self.assertLess(ms, 20.0, f"PID 7,900,273 eval took {ms:.2f} ms")

    # ------------------------------------------------------------------
    # Wave 4: 4/4 100M cryptids + sole 200M open_prime + primes_only
    # ------------------------------------------------------------------

    def test_04_wave4_cryptid_closure_and_primes_only(self) -> None:
        l0 = bt.Limits(max_depth=0)

        # 4/4 100M cryptids closed with zero-axiom Lean 4 proofs
        cryptid_cases = [
            (70_641_659, [3, 5, 7, 11, 13], "PeriodicAffineStride"),
            (70_641_663, [5, 2, 7, 3, 11], "PisanoDoubling"),
            (97_457_252, [2, 3, 5, 7, 11], "PisanoDoubling"),
            (97_509_092, [2, 3, 5, 7, 11, 13], "PisanoDoubling"),
        ]
        for pid, init, expected_ax in cryptid_cases:
            res = bt.prove_never(pid, init, 0, limits=l0, lean4=True)
            self.assertIsNotNone(res, f"prove_never returned None on 100M cryptid PID {pid}")
            assert res is not None
            self.assertEqual(_axiom_name(res["certificate"]), expected_ax)
            _audit_zero_axiom_lean4(res["lean4"], stop_var=0)

        # Sole 200M open_prime PID 4,251,325,982 closed on all 4 standard probes
        for probe in ([1, 2, 3, 4], [2, 3, 5, 7], [3, 5, 7, 11], [5, 2, 7, 3]):
            res = bt.prove_never(4_251_325_982, probe, 0, limits=l0, lean4=True)
            self.assertIsNotNone(res, f"prove_never failed on PID 4251325982 probe {probe}")
            assert res is not None
            self.assertEqual(_axiom_name(res["certificate"]), "PassLinearInvariant")
            _audit_zero_axiom_lean4(res["lean4"], stop_var=0)

        # Zero false positives on halting Pisano controls
        for pid, init in [
            (78_762_399, [7, 11, 3, 5, 13]),
            (78_762_399, [11, 13, 17, 19, 23]),
            (70_641_663, [3, 5, 7, 11, 13]),
        ]:
            self.assertIsNone(
                bt.prove_never(pid, init, 0, limits=l0),
                f"false positive Never proof on halting PID {pid} {init}",
            )

        # PID 70,641,659 Stride-17 warm eval(T=50,000) < 0.5 ms
        pool = bt.Pool()
        p70s = pool.analyze(70_641_659, limits=l0)
        _ = p70s.evaluate([3, 5, 7, 11, 13], steps=50_000)
        t_s0 = time.perf_counter()
        r70s = p70s.evaluate([3, 5, 7, 11, 13], steps=50_000)
        s_ms = (time.perf_counter() - t_s0) * 1000.0
        self.assertEqual(r70s.steps, 50_000)
        self.assertLess(s_ms, 0.5, f"PID 70,641,659 warm T=50k took {s_ms:.3f} ms (>= 0.5 ms)")

        # hunt_frontier_batch(..., primes_only=True) backward compat & filtering
        r_default = bt.hunt_frontier_batch(1, 5_000, max_steps=500, threads=1)
        r_false = bt.hunt_frontier_batch(1, 5_000, max_steps=500, threads=1, primes_only=False)
        r_primes = bt.hunt_frontier_batch(1, 5_000, max_steps=500, threads=1, primes_only=True)
        self.assertEqual(r_default["general_l0_pids"], r_false["general_l0_pids"])
        self.assertEqual(r_default["count"], 5_000)
        self.assertEqual(r_primes["count"], 5_000)
        self.assertLessEqual(r_primes["general_l0_count"], r_false["general_l0_count"])
        self.assertTrue(set(r_primes["general_l0_pids"]).issubset(set(r_false["general_l0_pids"])))
        self.assertEqual(r_primes["unproven_cryptids"], [])

    # ------------------------------------------------------------------
    # Full-stack PyO3 == BLIND_FORCE_CTYPES=1 parity
    # ------------------------------------------------------------------

    def test_05_pyo3_equals_ctypes_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        d_local = json.loads(json.dumps(_collect_v280_parity_probe(), sort_keys=True))

        env_other = os.environ.copy()
        env_other["PYTHONPATH"] = str(PYTHON_DIR)
        if os.environ.get("BLIND_FORCE_CTYPES") == "1":
            env_other.pop("BLIND_FORCE_CTYPES", None)
        else:
            env_other["BLIND_FORCE_CTYPES"] = "1"

        runner = (
            "import json, sys; sys.path.insert(0, sys.argv[1]); "
            "import test_pool_compact_and_pisano as m; "
            "print(json.dumps(m._collect_v280_parity_probe(), sort_keys=True))"
        )
        r_other = subprocess.run(
            [sys.executable, "-B", "-c", runner, str(Path(__file__).resolve().parent)],
            env=env_other,
            capture_output=True,
            text=True,
            check=True,
        )

        d_other = json.loads(r_other.stdout)
        self.assertEqual(d_local, d_other)
        self.assertEqual(d_local["version"], bt.__version__)


if __name__ == "__main__":
    unittest.main()
