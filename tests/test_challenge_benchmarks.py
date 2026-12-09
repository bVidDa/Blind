"""Integration and parity tests for the 12-challenge Blind-A4 benchmark suite."""

from __future__ import annotations

import contextlib
import importlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_SRC = REPO_ROOT / "python"
for _p in (str(REPO_ROOT), str(PYTHON_SRC)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from benchmarks.challenges import CHALLENGE_ORDER, ChallengeReport  # noqa: E402
from benchmarks.challenges import run_all  # noqa: E402


class TestChallengeBenchmarks(unittest.TestCase):
    """Verify every challenge smoke run, JSON roundtrip, and unified runner."""

    def _assert_challenge_smoke(self, name: str) -> ChallengeReport:
        mod = importlib.import_module(f"benchmarks.challenges.{name}")
        report = mod.run_challenge(mode="smoke", use_external=False)
        self.assertIsInstance(report, ChallengeReport)
        self.assertEqual(report.challenge, name)
        self.assertEqual(report.mode, "smoke")
        self.assertGreater(len(report.cases), 0, f"{name}: expected at least one case")

        unverified = [c.case_id for c in report.cases if not c.verified]
        self.assertEqual(unverified, [], f"{name}: unverified cases: {unverified}")

        errors = [c.case_id for c in report.cases if c.status == "error"]
        self.assertEqual(errors, [], f"{name}: errored cases: {errors}")

        self.assertGreater(
            len(report.interesting_pids),
            0,
            f"{name}: expected at least one interesting PID",
        )

        # Exact JSON roundtrip check
        payload = report.to_dict()
        encoded = json.dumps(payload)
        decoded = json.loads(encoded)
        self.assertEqual(decoded["challenge"], name)
        self.assertEqual(len(decoded["cases"]), len(report.cases))
        self.assertEqual(len(decoded["interesting_pids"]), len(report.interesting_pids))
        return report

    def test_slp_chains_smoke(self) -> None:
        self._assert_challenge_smoke("slp_chains")

    def test_tpdb_loops_smoke(self) -> None:
        self._assert_challenge_smoke("tpdb_loops")

    def test_skolem_lrs_smoke(self) -> None:
        self._assert_challenge_smoke("skolem_lrs")

    def test_oeis_synthesis_smoke(self) -> None:
        self._assert_challenge_smoke("oeis_synthesis")

    def test_cryptid_beaver_smoke(self) -> None:
        self._assert_challenge_smoke("cryptid_beaver")

    def test_petri_pop_protocols_smoke(self) -> None:
        self._assert_challenge_smoke("petri_pop_protocols")

    def test_matrix_mortality_jsr_smoke(self) -> None:
        self._assert_challenge_smoke("matrix_mortality_jsr")

    def test_sandpile_chipfiring_smoke(self) -> None:
        self._assert_challenge_smoke("sandpile_chipfiring")

    def test_ehrhart_polytopes_smoke(self) -> None:
        self._assert_challenge_smoke("ehrhart_polytopes")

    def test_quantized_relu_vnn_smoke(self) -> None:
        self._assert_challenge_smoke("quantized_relu_vnn")

    def test_chc_svcomp_invariants_smoke(self) -> None:
        self._assert_challenge_smoke("chc_svcomp_invariants")

    def test_antihydra_tag_cryptids_smoke(self) -> None:
        self._assert_challenge_smoke("antihydra_tag_cryptids")

    def test_run_all_smoke_consolidated_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_json = Path(tmpdir) / "consolidated.json"
            rc = run_all.main(
                [
                    "--mode",
                    "smoke",
                    "--no-external",
                    "--quiet",
                    "--json",
                    str(out_json),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(out_json.is_file())

            data = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(data["mode"], "smoke")
            self.assertEqual(data["challenges_run"], list(CHALLENGE_ORDER))
            self.assertTrue(data["overall"]["all_passed"])
            self.assertEqual(data["overall"]["error_cases"], 0)
            self.assertEqual(data["overall"]["challenges"], len(CHALLENGE_ORDER))
            self.assertGreater(data["overall"]["total_cases"], 0)
            self.assertEqual(data["overall"]["verified_cases"], data["overall"]["total_cases"])
            self.assertGreater(len(data["interesting_pids"]), 0)

            for name in CHALLENGE_ORDER:
                self.assertIn(name, data["reports"])
                self.assertIn(name, data["per_challenge_summary"])
                self.assertTrue(data["per_challenge_summary"][name]["passed"])

    def test_run_all_invalid_only_returns_nonzero(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stderr(buf):
            rc = run_all.main(["--only", "nonexistent_challenge", "--quiet"])
        self.assertNotEqual(rc, 0)
        self.assertIn("unknown challenge", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
