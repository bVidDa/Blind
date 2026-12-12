"""Integration and parity tests for the 20-challenge Blind benchmark suite & tools."""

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

    def test_termcomp_ari_real_smoke(self) -> None:
        self._assert_challenge_smoke("termcomp_ari_real")

    def test_chccomp_lia_lin_smoke(self) -> None:
        self._assert_challenge_smoke("chccomp_lia_lin")

    def test_spiral_mcm_mds_slp_smoke(self) -> None:
        self._assert_challenge_smoke("spiral_mcm_mds_slp")

    def test_mcc_pnml_biomodels_sbml_smoke(self) -> None:
        self._assert_challenge_smoke("mcc_pnml_biomodels_sbml")

    def test_normaliz_latte_ehrhart_smoke(self) -> None:
        self._assert_challenge_smoke("normaliz_latte_ehrhart")

    def test_skolem_positivity_purser_smoke(self) -> None:
        self._assert_challenge_smoke("skolem_positivity_purser")

    def test_vnncomp_onnx_int8_relu_smoke(self) -> None:
        self._assert_challenge_smoke("vnncomp_onnx_int8_relu")

    def test_bb6_cryptids_lean4_kernel_smoke(self) -> None:
        self._assert_challenge_smoke("bb6_cryptids_lean4_kernel")

    def test_analyze_results_cli_and_scaffold(self) -> None:
        from benchmarks.challenges import analyze_results

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            rep_json = tmp / "w3.json"
            rc = run_all.main(
                ["--mode", "smoke", "--wave", "3", "--no-external", "--quiet", "--json", str(rep_json)]
            )
            self.assertEqual(rc, 0)

            summary_json = tmp / "diag.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_s = analyze_results.main(["summarize", str(rep_json), "--json", str(summary_json)])
            self.assertEqual(rc_s, 0)
            diag = json.loads(summary_json.read_text(encoding="utf-8"))
            self.assertEqual(diag["verified_cases"], diag["total_cases"])
            self.assertGreater(len(diag["ranked_gaps"]), 0)

            plan_md = tmp / "plan.md"
            with contextlib.redirect_stdout(io.StringIO()):
                rc_p = analyze_results.main(["propose", str(rep_json), "--out", str(plan_md)])
            self.assertEqual(rc_p, 0)
            self.assertTrue(plan_md.is_file())

            scaf = tmp / "custom_bench.py"
            with contextlib.redirect_stdout(io.StringIO()):
                rc_sc = analyze_results.main(["scaffold", "--name", "custom_ari", "--format", "ari", "--out", str(scaf)])
            self.assertEqual(rc_sc, 0)
            self.assertTrue(scaf.is_file())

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

    def test_external_dir_sweepers_solve_real_smt2_and_ari_files(self) -> None:
        from benchmarks.challenges import chccomp_lia_lin, termcomp_ari_real

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            (tmp / "real_safe.smt2").write_text(
                """(set-logic HORN)
(declare-fun inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 10) (= y 11)) (inv x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (inv x y) (> x 0) (= xp (- x 1)) (= yp (- y 1))) (inv xp yp))))
(assert (forall ((x Int) (y Int)) (=> (and (inv x y) (<= y 0)) false)))
(check-sat)
""",
                encoding="utf-8",
            )
            (tmp / "real_term.ari").write_text(
                """(format LCTRS)
(theory Ints)
(fun loop (-> Int Int Int))
(rule (loop x y) (loop (- x 1) (+ y 1)) :guard (and (> x 0) (>= y 0)))
(rule (loop x y) (loop (+ x 1) (- y 2)) :guard (and (>= x 0) (> y 0)))
""",
                encoding="utf-8",
            )
            chc_res = chccomp_lia_lin._sweep_external_chc_dir(tmp, use_external=False)
            self.assertEqual(len(chc_res), 1)
            self.assertEqual(chc_res[0].status, "ok")
            self.assertEqual(chc_res[0].metrics["solver"], "verify_multiloc_its")

            ari_res = termcomp_ari_real._run_external_ari_sweep(tmp, use_external=False)
            self.assertEqual(len(ari_res), 1)
            self.assertEqual(ari_res[0].status, "ok")
            self.assertEqual(ari_res[0].metrics["solver"], "verify_multiloc_its")

    def test_termcomp_ari_no_terminating_loop_mislabeled_non_terminating(self) -> None:
        from benchmarks.challenges import termcomp_ari_real

        by_id = {c.case_id: c for c in termcomp_ari_real.CURATED_ARI_CORPUS}
        self.assertEqual(by_id["ari_synth_safety_coupled_guard"].expected, "safety_invariant")
        self.assertEqual(by_id["ari_synth_safety_4var_invariant"].expected, "safety_invariant")
        for c in termcomp_ari_real.CURATED_ARI_CORPUS:
            if c.expected == "non_terminating":
                # Guarded draining variables (- y 1) must not be labeled non-terminating.
                self.assertNotIn("(- y 1)", c.ari_text)


if __name__ == "__main__":
    unittest.main()
