"""Blind v2.7.0 end-to-end test suite covering all 4 waves & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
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


def _audit_zero_axiom_lean4(src: str, *, forbid_omega: bool = False) -> None:
    assert isinstance(src, str) and src.strip()
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"
        if forbid_omega:
            assert "omega" not in code, f"forbidden tactic 'omega' in term-mode Lean 4 line: {line!r}"


_PARITY_PROBE_V270 = r"""
import json
import blind_tipl as bt

atlas_4688 = bt.build_phase_atlas(4688, stop_variable=0, limits="l0")
atlas_7622 = bt.build_phase_atlas(7622, stop_variable=0, limits="l0")
atlas_9226 = bt.build_phase_atlas(9226, stop_variable=0, limits="l0")
atlas_1771 = bt.build_phase_atlas(1771, stop_variable=0, limits="l0")
cls_4688_h = bt.phase_atlas_classify(4688, [1, 13, 1], stop_variable=0, limits="l0")
cls_4688_p = bt.phase_atlas_classify(4688, [1, 14, 1], stop_variable=0, limits="l0")

k2_lean = bt.export_two_op_decidable_lean4()

rc_canon = bt.build_universal_rc2cm("canon")
rc_tight = bt.build_universal_rc2cm("tight")
rc_d0 = bt.build_universal_rc2cm("d0")
rc_eval_add = bt.eval_universal_rc2cm(
    [("jzdec", 1, 2, 1), ("inc", 0, 0), "halt"],
    4,
    6,
    variant="d0",
    max_steps=100,
)
rc_eval_dbl = bt.eval_universal_rc2cm(
    [
        {"op": "jzdec", "reg": 0, "zero_target": 3, "nz_target": 1},
        {"op": "inc", "reg": 1, "next": 2},
        {"op": "inc", "reg": 1, "next": 0},
        {"op": "halt"},
    ],
    5,
    0,
    variant="canon",
    max_steps=100,
)
rc_lean_canon = bt.export_universal_rc2cm_lean4("canon")
rc_lean_d0 = bt.export_universal_rc2cm_lean4("d0")

bct = bt.build_universal_bct_l0(lean4=True, one_op_bound_lean4=True)
catalog = bt.champion_catalog()

out = {
    "version": bt.__version__,
    "atlas_4688": atlas_4688,
    "atlas_7622": atlas_7622,
    "atlas_9226": atlas_9226,
    "atlas_1771": atlas_1771,
    "cls_4688_h": cls_4688_h,
    "cls_4688_p": cls_4688_p,
    "k2_lean_len": len(k2_lean),
    "rc_canon": rc_canon,
    "rc_tight": rc_tight,
    "rc_d0": rc_d0,
    "rc_eval_add": rc_eval_add,
    "rc_eval_dbl": rc_eval_dbl,
    "rc_lean_canon_len": len(rc_lean_canon),
    "rc_lean_d0_len": len(rc_lean_d0),
    "bct_meta": {
        k: bct[k]
        for k in ("pid", "pid_bits", "pid_digits", "width", "ops_count", "guard_count", "var_of")
    },
    "catalog": catalog,
}
print(json.dumps(out, sort_keys=True))
"""


class TestV270(unittest.TestCase):
    # ------------------------------------------------------------------
    # Wave 3: PhaseAtlas 771/771 k=2 Closure + DiskStore V2 + k >= 3 Lean 4
    # ------------------------------------------------------------------

    def test_03_phase_atlas_arith_closure_disk_and_k2_lean4(self) -> None:
        # Newly closed variable-modulus LinearDivisibility k=2 primes
        for pid in (4688, 7622, 7640):
            atlas = bt.build_phase_atlas(pid, stop_variable=0, limits="l0")
            self.assertIsNotNone(atlas)
            self.assertTrue(atlas["all_regions_resolved"], f"PID {pid} must resolve every recorded region")
            self.assertEqual(atlas["open_density"]["num"], "0", f"PID {pid} open_density != 0")
            arith_regions = [r for r in atlas["regions"] if r["cert_kind"] == "ArithModSubCone"]
            self.assertGreaterEqual(len(arith_regions), 1)
            for reg in arith_regions:
                self.assertIn("arith_filter", reg)

        # Concrete classify parity on PID 4688 deep ArithModSubCone tail
        c4688_h = bt.phase_atlas_classify(4688, [1, 13, 1], stop_variable=0, limits="l0")
        c4688_p = bt.phase_atlas_classify(4688, [1, 14, 1], stop_variable=0, limits="l0")
        self.assertEqual(c4688_h["phase"], "Halts")
        self.assertIn(c4688_p["phase"], ("Periodic", "NeverHalt"))
        self.assertTrue(c4688_p["proven_never"])
        self.assertEqual(c4688_h["cert_kind"], "ArithModSubCone")
        self.assertEqual(c4688_p["cert_kind"], "ArithModSubCone")

        # Type-4 Apery-zeta(3) modular-band prime PID 9226: regions resolved, tightened 3/2560 measure
        a9226 = bt.build_phase_atlas(9226, stop_variable=0, limits="l0")
        self.assertIsNotNone(a9226)
        self.assertTrue(a9226["all_regions_resolved"])
        self.assertEqual(a9226["open_density"], {"num": "3", "den": "2560"})
        self.assertTrue(
            any(r["cert_kind"] == "ArithModSubCone" and "arith_filter" in r for r in a9226["regions"])
        )

        # Backward compatibility: non-arith polyhedral atlas omits `arith_filter`
        a1771 = bt.build_phase_atlas(1771, stop_variable=0, limits="l0")
        self.assertIsNotNone(a1771)
        self.assertTrue(a1771["all_regions_resolved"])
        self.assertTrue(all("arith_filter" not in r for r in a1771["regions"]))

        # DiskStore v5 V2 persistence roundtrip for ArithModSubCone + arith_filter
        with tempfile.TemporaryDirectory() as tmp:
            db = str(Path(tmp) / "v270_phase.sqlite")
            for pid, expected in ((4688, bt.build_phase_atlas(4688, 0, limits="l0")), (9226, a9226)):
                saved = bt.save_phase_atlas_disk(db, pid, 0, limits="l0")
                self.assertTrue(saved["saved"])
                loaded = bt.load_phase_atlas_disk(db, pid, 0, limits="l0")
                self.assertEqual(loaded, expected)

        # Formal Lean 4.37.0 k >= 3 theorem discharging all 771/771 k=2 primes
        k2_lean = bt.export_two_op_decidable_lean4()
        _audit_zero_axiom_lean4(k2_lean)
        self.assertIn("namespace BlindTwoOpDecidable", k2_lean)
        self.assertIn("theorem all_771_count", k2_lean)
        self.assertIn("theorem all_771_k2_primes_decidable", k2_lean)

    # ------------------------------------------------------------------
    # Wave 4: U-RC2CM (Canon/Tight/D0), D0 batch==step, 340b BCT & Catalog
    # ------------------------------------------------------------------

    def test_04_universal_rc2cm_bct_340b_and_champion_catalog(self) -> None:
        canon = bt.build_universal_rc2cm("canon")
        self.assertEqual(canon["pid_bits"], 222)
        self.assertEqual(canon["l1_pid_bits"], 221)
        self.assertEqual(canon["ops_count"], 19)
        self.assertEqual(canon["width"], 12)
        self.assertEqual(canon["call_count"], 1)
        self.assertEqual(canon["delta_count"], 2)
        self.assertEqual(canon["guard_count"], 9)
        self.assertIsNone(canon["lean4"])

        tight = bt.build_universal_rc2cm("tight")
        self.assertEqual(tight["pid_bits"], 209)
        self.assertEqual(tight["canonical_pid_bits"], 224)
        self.assertEqual(tight["ops_count"], 19)
        self.assertEqual(tight["width"], 12)

        d0 = bt.build_universal_rc2cm("d0")
        self.assertEqual(d0["pid_bits"], 254)
        self.assertEqual(d0["canonical_pid_bits"], 281)
        self.assertEqual(d0["ops_count"], 24)
        self.assertEqual(d0["width"], 12)
        self.assertEqual(d0["call_count"], 3)
        self.assertEqual(d0["delta_count"], 0)
        self.assertEqual(d0["guard_count"], 11)

        # Evaluate Addition and Doubling across all 3 U-RC2CM variants
        add_prog = [("jzdec", 1, 2, 1), ("inc", 0, 0), "halt"]
        dbl_prog = [("jzdec", 0, 3, 1), ("inc", 1, 2), ("inc", 1, 0), "halt"]
        for var in ("canon", "tight", "d0"):
            r_add = bt.eval_universal_rc2cm(add_prog, 4, 6, variant=var, max_steps=100)
            self.assertTrue(r_add["halted"])
            self.assertTrue(r_add["batch_agreed"])
            self.assertTrue(r_add["exact_match"])
            self.assertEqual(r_add["final_c1"], "10")
            self.assertEqual(r_add["final_c2"], "0")

            r_dbl = bt.eval_universal_rc2cm(dbl_prog, 5, 0, variant=var, max_steps=100)
            self.assertTrue(r_dbl["halted"])
            self.assertTrue(r_dbl["batch_agreed"])
            self.assertTrue(r_dbl["exact_match"])
            self.assertEqual(r_dbl["final_c1"], "0")
            self.assertEqual(r_dbl["final_c2"], "10")

        # Direct Pool.evaluate U-RC2CM-D0 batch(T) == step-by-step(T) regression
        cat = bt.champion_catalog()
        self.assertEqual(len(cat), 22)
        by_name = {entry["name"]: entry for entry in cat}
        self.assertEqual(by_name["U-RC2CM-Canon"]["bit_length"], 222)
        self.assertEqual(by_name["U-RC2CM-Tight"]["bit_length"], 209)
        self.assertEqual(by_name["U-RC2CM-D0"]["bit_length"], 254)
        self.assertEqual(by_name["U-RC2CM-D0"]["canonical_bit_length"], 281)
        self.assertEqual(by_name["UniversalBctL0"]["bit_length"], 340)
        self.assertEqual(by_name["UniversalCtsL0"]["bit_length"], 785)
        self.assertEqual(by_name["CollatzL0-31b"]["bit_length"], 31)
        self.assertEqual(by_name["AntihydraL0"]["bit_length"], 74)
        self.assertEqual(by_name["GrahamL4-64b-g1"]["bit_length"], 64)
        self.assertEqual(by_name["GrahamL0-206b"]["bit_length"], 206)
        self.assertEqual(by_name["GrahamL2-279b"]["bit_length"], 279)
        self.assertEqual(by_name["GrahamL2-Kless-325b"]["bit_length"], 325)
        self.assertEqual(by_name["LaverQ5-L0-273b"]["bit_length"], 273)
        self.assertEqual(by_name["LaverQ5-L0-293b-Canon"]["bit_length"], 293)
        self.assertEqual(by_name["LaverQ5-L1-287b"]["bit_length"], 287)
        self.assertEqual(by_name["LaverQ5-L2-269b"]["bit_length"], 269)

        d0_entry = by_name["U-RC2CM-D0"]
        d0_lim = bt.Limits(**d0_entry["limits"])
        d0_pid = int(d0_entry["pid"])
        d0_init = tuple(int(v) for v in d0_entry["sample_initial"])
        with bt.Pool() as pool:
            ap = pool.analyze(d0_pid, limits=d0_lim)
            step_state = d0_init
            for t in range(1, 21):
                step_state = ap.apply(step_state, steps=1)
                batch_state = ap.apply(d0_init, steps=t)
                self.assertEqual(batch_state, step_state, f"U-RC2CM-D0 batch != step at T={t}")

        # Standalone Lean 4.37.0 U-RC2CM proofs
        lean_canon = bt.export_universal_rc2cm_lean4("canon")
        _audit_zero_axiom_lean4(lean_canon)
        self.assertIn("theorem rc2cm_canon_step_simulates", lean_canon)
        lean_d0 = bt.export_universal_rc2cm_lean4("d0")
        _audit_zero_axiom_lean4(lean_d0)
        self.assertIn("theorem rc2cm_d0_step_simulates", lean_d0)
        with self.assertRaises(ValueError):
            bt.export_universal_rc2cm_lean4("tight")

        # Upgraded 340-bit UniversalBctL0 metrics & soundness
        bct = bt.build_universal_bct_l0(lean4=True, one_op_bound_lean4=True)
        self.assertEqual(bct["pid_bits"], 340)
        self.assertEqual(bct["ops_count"], 24)
        self.assertEqual(bct["width"], 12)
        self.assertEqual(bct["guard_count"], 29)
        _audit_zero_axiom_lean4(bct["lean4"])
        _audit_zero_axiom_lean4(bct["one_op_bound_lean4"])

    # ------------------------------------------------------------------
    # Full-stack PyO3 == BLIND_FORCE_CTYPES=1 parity
    # ------------------------------------------------------------------

    def test_05_pyo3_equals_ctypes_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        env_base = os.environ.copy()
        env_base["PYTHONPATH"] = str(PYTHON_DIR)

        env_pyo3 = env_base.copy()
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        r_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V270],
            env=env_pyo3,
            capture_output=True,
            text=True,
            check=True,
        )

        env_ct = env_base.copy()
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        r_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V270],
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
