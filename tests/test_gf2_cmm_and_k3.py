"""Blind v2.9.0 end-to-end test suite covering all 4 waves & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as bt  # noqa: E402

U64_MAX = (1 << 64) - 1
CRYPTIDS_64B = (
    18_446_744_073_709_306_239,
    18_446_744_073_709_309_407,
    18_446_744_073_709_312_647,
    18_446_744_073_709_319_199,
)
K3_FORMERLY_OPEN_PIDS = (3_302_774, 3_303_590, 3_303_980, 3_304_671)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _step_state_l0(pool: bt.Pool, pid: int) -> tuple[int, list[int]]:
    prog = pool.analyze(pid, limits=bt.Limits(max_depth=0))
    w = prog.width
    st = [2 + (i % 4) for i in range(w)]
    st2 = list(prog.evaluate(st, steps=1).values)
    return w, st2


_PARITY_PROBE_V290 = r"""
import json
import blind_tipl as bt

def _strip_timing(d):
    return {k: v for k, v in d.items() if k not in ("elapsed_ms", "census_elapsed_ms", "pids_per_sec")}

u64_max = (1 << 64) - 1
r_simd = _strip_timing(bt.simd_census_l0(u64_max - 2000, 2001, threads=1, collect_frontier=True))
cryptids = [
    18446744073709306239,
]
r_cryptids = {
    str(pid): _strip_timing(bt.hunt_frontier_batch(pid, 1, max_steps=2000, threads=1))
    for pid in cryptids
}

r_atlas = {
    str(pid): bt.build_phase_atlas(pid, 0, limits="l0")
    for pid in (3302774, 3303590, 3303980, 3304671)
}

pool = bt.Pool()
l0 = bt.Limits(max_depth=0)
r_age = {}
for pid in (3300779, 3301102, 3301376):
    prog = pool.analyze(pid, limits=l0)
    st = [2 + (i % 4) for i in range(prog.width)]
    st2 = list(prog.evaluate(st, steps=1).values)
    r_age[str(pid)] = bt.past_age(pid, st2, limits="l0", max_steps=64)
r_age["775"] = bt.past_age(775, [1, 0], limits="l0", max_steps=64)

out = {
    "version": bt.__version__,
    "simd": r_simd,
    "cryptids": r_cryptids,
    "atlas": r_atlas,
    "age": r_age,
}
print(json.dumps(out, sort_keys=True))
"""


class TestBlindV290(unittest.TestCase):
    """End-to-end Blind v2.9.0 verification across core TIPL waves."""

    def test_03_wave3_simd_census64_and_4_cryptids_closed(self) -> None:
        s1 = bt.simd_census_l0(U64_MAX - 5_000, 5_001, threads=1, collect_frontier=True)
        s2 = bt.simd_census_l0(U64_MAX - 5_000, 5_001, threads=None, collect_frontier=True)
        self.assertEqual(s1["count"], 5_001)
        self.assertEqual(s1["frontier_pids"], s2["frontier_pids"])
        self.assertEqual(s1["class_counts"], s2["class_counts"])

        clipped = bt.simd_census_l0(U64_MAX, 1000, threads=1)
        self.assertEqual(clipped["count"], 1)
        self.assertEqual(sum(n for _, n in clipped["class_counts"]), 1)
        self.assertEqual(clipped["monotone_count"] + clipped["zero_test_count"], 1)
        self.assertEqual(bt.hunt_frontier_batch(U64_MAX, 1000, max_steps=8, threads=1)["count"], 1)

        with ThreadPoolExecutor(max_workers=4) as pool:
            cryptid_reports = list(
                pool.map(
                    lambda pid: bt.hunt_frontier_batch(pid, 1, max_steps=2000, threads=1),
                    CRYPTIDS_64B,
                )
            )
        for pid, rep in zip(CRYPTIDS_64B, cryptid_reports):
            self.assertEqual(
                rep["unproven_cryptids"],
                [],
                f"64b cryptid {pid} should be closed (unproven_cryptids={rep['unproven_cryptids']})",
            )

    def test_04_wave4_k3_phase_atlas_and_past_age(self) -> None:
        for pid in K3_FORMERLY_OPEN_PIDS:
            atlas = bt.build_phase_atlas(pid, 0, limits="l0")
            self.assertIsNotNone(atlas, f"PID {pid} atlas must build")
            self.assertTrue(atlas["all_regions_resolved"], f"PID {pid} must resolve every recorded region")
            self.assertEqual(atlas["open_density"], {"num": "0", "den": "1"})

        # Strict inequalities omit equality faces even when the open density is zero.
        boundary = bt.build_phase_atlas(3_302_774, 0, limits="l0")
        self.assertFalse(boundary["is_pointwise_closed"])
        for st in ([2, 2, 2, 2], [1, 2, 3, 4], [1, 0, 0, 0]):
            result = bt.phase_atlas_classify(3_302_774, st, 0, limits="l0")
            self.assertEqual(result["phase"], "Halts")
            self.assertIsNone(result["region_index"])
            self.assertEqual(result["cert_kind"], "LiteralReplay")
        cycle = bt.phase_atlas_classify(3_303_590, [1, 1, 1, 1], 0, limits="l0")
        self.assertEqual(cycle["phase"], "Periodic")
        self.assertEqual(cycle["cert_kind"], "LiteralReplay")
        self.assertTrue(cycle["proven_never"])
        overflow = bt.phase_atlas_classify(3_302_774, [1, 1, U64_MAX, 1], 0, limits="l0")
        self.assertEqual(overflow["phase"], "Open")
        self.assertFalse(overflow["proven_never"])

        pool = bt.Pool()
        _, st_779 = _step_state_l0(pool, 3_300_779)
        r_779 = bt.past_age(3_300_779, st_779, limits="l0", max_steps=64)
        self.assertEqual(r_779["kind"], "ExactFinite")
        self.assertEqual(r_779["age"], "1")

        for pid in (3_301_102, 3_301_376):
            _, st_ray = _step_state_l0(pool, pid)
            r_ray = bt.past_age(pid, st_ray, limits="l0", max_steps=64)
            self.assertEqual(r_ray["kind"], "InfiniteRay", f"PID {pid} expected InfiniteRay")

        # Soundness guard: PID 3302389 has a 2-step preimage, must never claim ExactFinite(1)
        _, st_389 = _step_state_l0(pool, 3_302_389)
        r_389 = bt.past_age(3_302_389, st_389, limits="l0", max_steps=64)
        self.assertFalse(r_389["kind"] == "ExactFinite" and r_389["age"] == "1")

        # PID 775 regression
        r_775 = bt.past_age(775, [1, 0], limits="l0", max_steps=64)
        self.assertEqual(r_775["kind"], "ExactFinite")
        self.assertEqual(r_775["age"], "1")

    def test_05_pyo3_equals_ctypes_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        env_base = os.environ.copy()
        env_base["PYTHONPATH"] = str(PYTHON_DIR)

        env_pyo3 = env_base.copy()
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        r_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V290],
            env=env_pyo3,
            capture_output=True,
            text=True,
            check=True,
        )

        env_ct = env_base.copy()
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        r_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V290],
            env=env_ct,
            capture_output=True,
            text=True,
            check=True,
        )

        d_pyo3 = json.loads(r_pyo3.stdout)
        d_ct = json.loads(r_ct.stdout)
        self.assertEqual(d_pyo3, d_ct)
        self.assertEqual(d_pyo3["version"], bt.__version__)


if __name__ == "__main__":
    unittest.main()
