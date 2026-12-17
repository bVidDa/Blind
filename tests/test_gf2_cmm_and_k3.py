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

U64_MAX = (1 << 64) - 1
CRYPTIDS_64B = (
    18_446_744_073_709_306_239,
    18_446_744_073_709_309_407,
    18_446_744_073_709_312_647,
    18_446_744_073_709_319_199,
)
K3_FORMERLY_OPEN_PIDS = (3_302_774, 3_303_590, 3_303_980, 3_304_671)

VVC_DCT2_8X8 = [
    [64, 64, 64, 64, 64, 64, 64, 64],
    [89, 75, 50, 18, -18, -50, -75, -89],
    [83, 36, -36, -83, -83, -36, 36, 83],
    [75, -18, -89, -50, 50, 89, 18, -75],
    [64, -64, -64, 64, 64, -64, -64, 64],
    [50, -89, 18, 75, -75, -18, 89, -50],
    [36, -83, 83, -36, -36, 83, -83, 36],
    [18, -50, 75, -89, 89, -75, 50, -18],
]


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _vvc_dst7_8x8() -> list[list[int]]:
    a = [17, 32, 46, 60, 71, 78, 85, 86]

    def f(m: int) -> int:
        if 1 <= m <= 8:
            return a[m - 1]
        if 9 <= m <= 16:
            return a[16 - m]
        if 18 <= m <= 25:
            return -a[m - 18]
        if 26 <= m <= 33:
            return -a[33 - m]
        return 0

    return [[f(((2 * i + 1) * (j + 1)) % 34) for j in range(8)] for i in range(8)]


def _gf256_mul(a: int, b: int, poly: int) -> int:
    acc = 0
    red = poly & 0xFF
    for _ in range(8):
        if b & 1:
            acc ^= a
        hi = bool(a & 0x80)
        a = (a << 1) & 0xFF
        if hi:
            a ^= red
        b >>= 1
    return acc


def _block_matrix_gf256(byte_mat: list[list[int]], poly: int) -> list[list[int]]:
    br_n = len(byte_mat)
    bc_n = len(byte_mat[0])
    mat = [[0] * (bc_n * 8) for _ in range(br_n * 8)]
    for br in range(br_n):
        for bc in range(bc_n):
            coeff = byte_mat[br][bc]
            for c in range(8):
                prod = _gf256_mul(coeff, 1 << c, poly)
                for r in range(8):
                    mat[br * 8 + r][bc * 8 + c] = (prod >> r) & 1
    return mat


def _aes_mixcolumns_32x32() -> list[list[int]]:
    return _block_matrix_gf256(
        [
            [0x02, 0x03, 0x01, 0x01],
            [0x01, 0x02, 0x03, 0x01],
            [0x01, 0x01, 0x02, 0x03],
            [0x03, 0x01, 0x01, 0x02],
        ],
        0x11B,
    )


def _whirlpool_mds_64x64() -> list[list[int]]:
    c = [0x01, 0x01, 0x04, 0x01, 0x08, 0x05, 0x02, 0x09]
    rows = [[c[(j + 8 - i) % 8] for j in range(8)] for i in range(8)]
    return _block_matrix_gf256(rows, 0x11D)


def _aria_diffusion_128x128() -> list[list[int]]:
    rows_idx = [
        [3, 4, 6, 8, 9, 13, 14],
        [2, 5, 7, 8, 9, 12, 15],
        [1, 4, 6, 10, 11, 12, 15],
        [0, 5, 7, 10, 11, 13, 14],
        [0, 2, 5, 8, 11, 14, 15],
        [1, 3, 4, 9, 10, 14, 15],
        [0, 2, 7, 9, 10, 12, 13],
        [1, 3, 6, 8, 11, 12, 13],
        [0, 1, 4, 7, 10, 13, 15],
        [0, 1, 5, 6, 11, 12, 14],
        [2, 3, 5, 6, 8, 13, 15],
        [2, 3, 4, 7, 9, 12, 14],
        [1, 2, 6, 7, 9, 11, 12],
        [0, 3, 6, 7, 8, 10, 13],
        [0, 3, 4, 5, 9, 11, 14],
        [1, 2, 4, 5, 8, 10, 15],
    ]
    mat = [[0] * 128 for _ in range(128)]
    for br, idxs in enumerate(rows_idx):
        for bc in idxs:
            for bit in range(8):
                mat[br * 8 + bit][bc * 8 + bit] = 1
    return mat


def _audit_clean_cmm_lean4(src: str) -> None:
    assert isinstance(src, str) and src.strip()
    assert "namespace BlindCircuit" in src
    assert "evalCmm" in src and "specCmm" in src
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"


def _step_state_l0(pool: bt.Pool, pid: int) -> tuple[int, list[int]]:
    prog = pool.analyze(pid, limits=bt.Limits(max_depth=0))
    w = prog.width
    st = [2 + (i % 4) for i in range(w)]
    st2 = list(prog.evaluate(st, steps=1).values)
    return w, st2


_PARITY_PROBE_V290 = r"""
import json
import blind_tipl as bt

def gf256_mul(a, b, poly):
    acc, red = 0, poly & 0xFF
    for _ in range(8):
        if b & 1:
            acc ^= a
        hi = bool(a & 0x80)
        a = (a << 1) & 0xFF
        if hi:
            a ^= red
        b >>= 1
    return acc

def block_mat(byte_mat, poly):
    br_n, bc_n = len(byte_mat), len(byte_mat[0])
    mat = [[0] * (bc_n * 8) for _ in range(br_n * 8)]
    for br in range(br_n):
        for bc in range(bc_n):
            coeff = byte_mat[br][bc]
            for c in range(8):
                prod = gf256_mul(coeff, 1 << c, poly)
                for r in range(8):
                    mat[br * 8 + r][bc * 8 + c] = (prod >> r) & 1
    return mat

aes = block_mat(
    [[0x02, 0x03, 0x01, 0x01],
     [0x01, 0x02, 0x03, 0x01],
     [0x01, 0x01, 0x02, 0x03],
     [0x03, 0x01, 0x01, 0x02]],
    0x11B,
)
r_gf2_aes = bt.synthesize_gf2_v3(aes, num_trials=2, seed=42, parallel=True)

dct8 = [
    [64, 64, 64, 64, 64, 64, 64, 64],
    [89, 75, 50, 18, -18, -50, -75, -89],
    [83, 36, -36, -83, -83, -36, 36, 83],
    [75, -18, -89, -50, 50, 89, 18, -75],
    [64, -64, -64, 64, 64, -64, -64, 64],
    [50, -89, 18, 75, -75, -18, 89, -50],
    [36, -83, 83, -36, -36, 83, -83, 36],
    [18, -50, 75, -89, 89, -75, 50, -18],
]
a = [17, 32, 46, 60, 71, 78, 85, 86]
def f_dst(m):
    if 1 <= m <= 8: return a[m - 1]
    if 9 <= m <= 16: return a[16 - m]
    if 18 <= m <= 25: return -a[m - 18]
    if 26 <= m <= 33: return -a[33 - m]
    return 0
dst8 = [[f_dst(((2 * i + 1) * (j + 1)) % 34) for j in range(8)] for i in range(8)]

r_mcm_exact = bt.synthesize_mcm_shl([699051], max_shift=24)
r_mcm_cap = bt.synthesize_mcm_shl([699829], max_shift=24, max_nodes=5)
r_cmm_dct = bt.synthesize_cmm_shl(dct8, max_shift=12, lean4=True)
r_cmm_dst = bt.synthesize_cmm_shl(dst8, max_shift=12, lean4=True)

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
    "gf2_aes": r_gf2_aes,
    "mcm_exact": r_mcm_exact,
    "mcm_cap": r_mcm_cap,
    "cmm_dct": r_cmm_dct,
    "cmm_dst": r_cmm_dst,
    "simd": r_simd,
    "cryptids": r_cryptids,
    "atlas": r_atlas,
    "age": r_age,
}
print(json.dumps(out, sort_keys=True))
"""


class TestBlindV290(unittest.TestCase):
    """End-to-end Blind v2.9.0 verification across all 4 waves."""

    def test_01_wave1_gf2_v3_metrics_and_records(self) -> None:
        aes = _aes_mixcolumns_32x32()
        r_aes = bt.synthesize_gf2_v3(aes, num_trials=1, seed=7, parallel=True)
        self.assertTrue(r_aes["verified"])
        self.assertIn("sxor_count", r_aes)
        self.assertIn("xor3_count", r_aes)
        self.assertIsInstance(r_aes["sxor_count"], int)
        self.assertIsInstance(r_aes["xor3_count"], int)
        self.assertGreaterEqual(r_aes["sxor_count"], r_aes["xor_count"])
        self.assertGreaterEqual(r_aes["xor3_count"], 0)
        self.assertLessEqual(r_aes["xor_count"], 95)

        aria = _aria_diffusion_128x128()
        r_aria = bt.synthesize_gf2_v3(aria, num_trials=4, seed=11, parallel=True)
        self.assertTrue(r_aria["verified"])
        self.assertLessEqual(r_aria["xor_count"], 384)
        self.assertGreaterEqual(r_aria["sxor_count"], r_aria["xor_count"])

        whirl = _whirlpool_mds_64x64()
        r_whirl = bt.synthesize_gf2_v3(whirl, num_trials=8, parallel=True)
        self.assertTrue(r_whirl["verified"])
        self.assertLessEqual(r_whirl["xor_count"], 415)
        self.assertGreaterEqual(r_whirl["sxor_count"], r_whirl["xor_count"])
        self.assertGreater(r_whirl["xor3_count"], 0)

    def test_02_wave2_mcm_exact_max_nodes_and_cmm_vvc(self) -> None:
        r_exact = bt.synthesize_mcm_shl([699_829], max_shift=24)
        self.assertTrue(r_exact["verified"])
        self.assertEqual(r_exact["op_count"], 6)
        self.assertTrue(r_exact["proved_optimal"])

        r_cap = bt.synthesize_mcm_shl([699_829], max_shift=24, max_nodes=5)
        self.assertTrue(r_cap["verified"])
        self.assertFalse(r_cap["proved_optimal"])

        r_dct = bt.synthesize_cmm_shl(VVC_DCT2_8X8, max_shift=12, lean4=True)
        self.assertTrue(r_dct["verified"])
        self.assertEqual(r_dct["rows"], 8)
        self.assertEqual(r_dct["cols"], 8)
        self.assertLessEqual(r_dct["op_count"], 50)
        _audit_clean_cmm_lean4(r_dct["lean4"])

        r_dct_d6 = bt.synthesize_cmm_shl(VVC_DCT2_8X8, max_shift=12, max_depth=6)
        self.assertTrue(r_dct_d6["verified"])
        self.assertLessEqual(r_dct_d6["depth"], 6)
        self.assertNotIn("lean4", r_dct_d6)

        dst8 = _vvc_dst7_8x8()
        r_dst = bt.synthesize_cmm_shl(dst8, max_shift=12, lean4=True)
        self.assertTrue(r_dst["verified"])
        self.assertEqual(r_dst["rows"], 8)
        self.assertEqual(r_dst["cols"], 8)
        self.assertLessEqual(r_dst["op_count"], 107)
        _audit_clean_cmm_lean4(r_dst["lean4"])

    def test_cmm_signed_limits_and_depth_reporting(self) -> None:
        for cap in (0, 1, 2):
            c = bt.synthesize_cmm_shl([[1, 1, 1, 1]], max_depth=cap)
            self.assertTrue(c["verified"])
            self.assertEqual(c["max_depth"], cap)
            self.assertEqual(c["depth_limit_met"], cap >= 2)
        for shift in (0, 12, 61):
            c = bt.synthesize_cmm_shl([[-1, -(1 << 63)], [(1 << 63) - 1, 1]], max_shift=shift)
            self.assertTrue(c["verified"])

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
