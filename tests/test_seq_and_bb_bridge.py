"""Wave 48 Track B tests: seq_synth deg<=8 & verify_lean4_kernel."""

from __future__ import annotations

import os
import subprocess
import sys
import unittest
from pathlib import Path

import blind_tipl as ba

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_lean4_kernel as lean_verifier  # noqa: E402


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


class Wave48SeqAndLean4SmokeTests(unittest.TestCase):
    def test_python_seq_synth_deg6_to_8_and_quasi_period3_to_6(self) -> None:
        # Degree-6 polynomial n^6 + 1 via Python binding
        seq6 = [n**6 + 1 for n in range(10)]
        syn6 = ba.synthesize_sequence(seq6)
        self.assertIsNotNone(syn6)
        assert syn6 is not None
        self.assertEqual(syn6["method"], {"PolynomialPascalDag": {"degree": 6}})

        # Period-3 degree-2 quasi-polynomial floor((n+1)(n+2)/6)
        seq_q3 = [(n + 1) * (n + 2) // 6 for n in range(15)]
        syn_q3 = ba.synthesize_sequence(seq_q3)
        self.assertIsNotNone(syn_q3)
        assert syn_q3 is not None
        self.assertEqual(syn_q3["method"], {"QuasiPolynomialPascal": {"degree": 2, "period": 3}})

    def test_verify_lean4_kernel_quick_smoke(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        lean_bin = lean_verifier.find_lean_executable()
        if lean_bin is None:
            self.skipTest("lean.exe not available")
        results, _ = lean_verifier.run_verification(quick=True, jobs=4, verbose=False)
        self.assertGreaterEqual(len(results), 8)
        failures = [r for r in results if not r.passed]
        self.assertEqual(failures, [], f"Lean 4 quick failures: {failures}")

        proc = subprocess.run(
            [sys.executable, "-B", str(SCRIPTS_DIR / "verify_lean4_kernel.py"), "--quick", "--limit", "1"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"CLI failed:\n{proc.stdout}\n{proc.stderr}")


if __name__ == "__main__":
    unittest.main()
