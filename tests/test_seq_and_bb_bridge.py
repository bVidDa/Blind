"""Wave 48 Track B tests: bb_bridge (TM parser/sim/cycler/ITS+Z3+Lean4), seq_synth deg<=8, & verify_lean4_kernel."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import z3

import blind_tipl as ba
from blind_tipl.bb_bridge import (
    BB_MINI_SUITE,
    Halted,
    PeriodicCycle,
    Running,
    TranslatedCycler,
    compile_accelerated_rules_to_its,
    detect_tm_cycle,
    parse_bb_tm,
    prove_tm_holdout_nonhalt,
    simulate_tm,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_lean4_kernel as lean_verifier  # noqa: E402


def _check_smt2_all_unsat(smt2_src: str) -> int:
    assert "(set-logic LIA)" in smt2_src
    preamble: list[str] = []
    blocks: list[str] = []
    cur: list[str] | None = None
    for ln in smt2_src.splitlines():
        st = ln.strip()
        if st == "(push 1)":
            cur = []
        elif st == "(pop 1)":
            assert cur is not None
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not st.startswith("(check-sat)"):
                cur.append(ln)
        elif not st.startswith("(set-logic"):
            preamble.append(ln)
    assert len(blocks) >= 1
    pre_str = "\n".join(preamble)
    for idx, blk in enumerate(blocks):
        solver = z3.Solver()
        solver.from_string(pre_str + "\n" + blk + "\n")
        res = solver.check()
        assert res == z3.unsat, f"VC {idx} returned {res}"
    return len(blocks)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _audit_lean4_static(lean_src: str) -> None:
    assert "sorry" not in lean_src
    assert "axiom " not in lean_src
    assert "admit" not in lean_src


def _check_lean4_live(lean_src: str) -> None:
    _audit_lean4_static(lean_src)
    lean_bin = lean_verifier.find_lean_executable()
    if lean_bin is None:
        return
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as fh:
        fh.write(lean_src)
        tmp_path = Path(fh.name)
    try:
        proc = subprocess.run(
            [str(lean_bin), str(tmp_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, (
            f"lean.exe exited {proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    finally:
        tmp_path.unlink(missing_ok=True)


class Wave48SeqAndBBBridgeTests(unittest.TestCase):
    def test_parse_bb_tm_5state_6state_3x3_and_errors(self) -> None:
        # Standard BB(5) champion
        tm5 = parse_bb_tm("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA")
        self.assertEqual(tm5.num_states, 5)
        self.assertEqual(tm5.num_symbols, 2)
        self.assertIsNone(tm5.table[4][0].next_state)  # 1RZ -> HALT
        self.assertEqual(tm5.table[0][0].write, 1)
        self.assertEqual(tm5.table[0][0].move, 1)
        self.assertEqual(tm5.table[0][0].next_state, 1)

        # 6-state BB(6) with undefined `---` halt slot
        tm6 = parse_bb_tm("1RB0LC_1RC1RB_1RD0LE_1LA1LD_1RF0LA_---1RA")
        self.assertEqual(tm6.num_states, 6)
        self.assertEqual(tm6.num_symbols, 2)
        self.assertIsNone(tm6.table[5][0].next_state)

        # 3-state, 3-symbol (3x3) TM format
        tm3x3 = parse_bb_tm("1RB2LB1LC_1LA2RB1RC_1RZ0LA2LB")
        self.assertEqual(tm3x3.num_states, 3)
        self.assertEqual(tm3x3.num_symbols, 3)
        self.assertEqual(tm3x3.table[0][1].write, 2)
        self.assertEqual(tm3x3.table[0][1].move, -1)
        self.assertIsNone(tm3x3.table[2][0].next_state)

        # Validation errors
        for bad in ("", "1RB", "1RB0LA_1RB", "2RB0LA", "1XB0LA", "1RG0LA"):
            with self.assertRaises(ValueError):
                parse_bb_tm(bad)
        with self.assertRaises(TypeError):
            parse_bb_tm(123)  # type: ignore[arg-type]

    def test_simulate_bb4_champion_and_bounded_bb5(self) -> None:
        spec = BB_MINI_SUITE["bb4_champion_halt"]
        res = simulate_tm(spec["tm"], 200)
        self.assertIsInstance(res, Halted)
        assert isinstance(res, Halted)
        self.assertEqual(res.steps, 107)
        self.assertEqual(res.ones, 13)

        # Bounded mid-run returns Running
        mid = simulate_tm(spec["tm"], 50)
        self.assertIsInstance(mid, Running)
        assert isinstance(mid, Running)
        self.assertEqual(mid.steps, 50)

        # BB(5) champion still running at 200 steps
        bb5_run = simulate_tm("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA", 200)
        self.assertIsInstance(bb5_run, Running)

    def test_periodic_and_translated_cycler_detection(self) -> None:
        # 1. Pure periodic cycle (head bounces 0 <-> 1 forever on blank tape)
        cyc = detect_tm_cycle("0RB1LA_0LA1RB", max_steps=100)
        self.assertIsInstance(cyc, PeriodicCycle)
        assert isinstance(cyc, PeriodicCycle)
        self.assertEqual(cyc.period, 2)

        # 2. Built-in 5-state translated cycler
        tc_cert = prove_tm_holdout_nonhalt(BB_MINI_SUITE["bb5_translated_cycler"])
        self.assertTrue(tc_cert["proven_nonhalt"])
        self.assertEqual(tc_cert["status"], "translated_cycler")

        # 3. Non-trivial leftward & rightward backstepping translated cyclers
        tc_left = detect_tm_cycle("1RB0LA_1LC0LA_0LA1RA", max_steps=200)
        self.assertIsInstance(tc_left, TranslatedCycler)
        assert isinstance(tc_left, TranslatedCycler)
        self.assertLess(tc_left.shift, 0)

        tc_right = detect_tm_cycle("1LB0LA_1RC1RC_0RA1RC", max_steps=200)
        self.assertIsInstance(tc_right, TranslatedCycler)
        assert isinstance(tc_right, TranslatedCycler)
        self.assertGreater(tc_right.shift, 0)
        self.assertGreaterEqual(tc_right.window_width, 1)

        # 4. Negative control: halting BB(4) champion MUST NOT be proved non-halting
        halt_cert = prove_tm_holdout_nonhalt(BB_MINI_SUITE["bb4_champion_halt"])
        self.assertFalse(halt_cert["proven_nonhalt"])
        self.assertEqual(halt_cert["status"], "halted")

    def test_bb6_accelerated_holdouts_live_z3_and_lean4(self) -> None:
        lean_sources: list[str] = []
        for key, expected_engine in (
            ("bb6_counter_bouncer_linear", "farkas_polyhedron"),
            ("bb6_counter_bouncer_modular", "modular_invariant"),
        ):
            with self.subTest(holdout=key):
                cert = prove_tm_holdout_nonhalt(BB_MINI_SUITE[key], smt2=True, lean4=True)
                self.assertTrue(cert["proven_nonhalt"])
                self.assertEqual(cert["status"], "safe")
                self.assertEqual(cert["certificate"]["engine"], expected_engine)
                self.assertIsNotNone(cert["smt2"])
                self.assertIsNotNone(cert["lean4"])
                vc_count = _check_smt2_all_unsat(cert["smt2"])
                self.assertGreaterEqual(vc_count, 2)
                _audit_lean4_static(cert["lean4"])
                lean_sources.append(cert["lean4"])

        # Custom accelerated rule `(a, b) -> (a + 3, b - 2)` termination lowering check
        its_term = compile_accelerated_rules_to_its(
            rules=[{"name": "step_3_m2", "guard_ge": {"b": 2}, "delta": {"a": 3, "b": -2}}],
            init={"ge": {"a": 0, "b": 0}},
            unsafe_query={"kind": "termination"},
            vars=["a", "b"],
        )
        rep_term = ba.verify_its(its_term, smt2=True, lean4=True)
        self.assertEqual(rep_term["status"], "terminating")
        _check_smt2_all_unsat(rep_term["smt2"])
        _audit_lean4_static(rep_term["lean4"])
        lean_sources.append(rep_term["lean4"])

        if not _skip_dup_ctypes_parity():
            with ThreadPoolExecutor(max_workers=3) as pool:
                list(pool.map(_check_lean4_live, lean_sources))

        # Adversarial negative control: unsafe counter reaching HALT must yield counterexample!
        buggy = {
            "name": "buggy_bouncer",
            "vars": ["a", "b"],
            "init": {"a": 1, "b": 0},
            "rules": [{"name": "step", "delta": {"a": 1, "b": 3}}],
            "unsafe_query": [{"ineqs": [({"a": 2, "b": -1}, -1)]}],
        }
        bad_cert = prove_tm_holdout_nonhalt(buggy, smt2=True, lean4=True)
        self.assertFalse(bad_cert["proven_nonhalt"])
        self.assertEqual(bad_cert["status"], "counterexample")

        # TIPL PID holdout with Comparator-style split_spec=True
        tipl_cert = prove_tm_holdout_nonhalt(
            {"name": "tipl_pid2", "pid": 2, "init": [10, 4], "stop_var": 0},
            smt2=True,
            lean4=True,
            split_spec=True,
        )
        self.assertTrue(tipl_cert["proven_nonhalt"])
        self.assertIn("namespace BlindSpec", tipl_cert["lean4_spec"])
        self.assertIn("namespace BlindProof", tipl_cert["lean4_proof"])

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
