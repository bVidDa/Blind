"""Blind v2.6.0 end-to-end test suite covering all 4 waves & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as bt  # noqa: E402
from blind_tipl.compiler import run_script  # noqa: E402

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


def _audit_zero_axiom_lean4(src: str) -> None:
    assert isinstance(src, str) and src.strip()
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"


_PARITY_PROBE_V260 = r"""
import json
import blind_tipl as bt

bct_build = bt.build_universal_bct_l0(lean4=True, one_op_bound_lean4=True)
bct_halt = bt.eval_universal_bct_l0("101100", "10", max_steps=50)
bct_nonhalt = bt.eval_universal_bct_l0("10", "1", max_steps=15)
bct_reload = bt.eval_universal_bct_l0("11000", "101", max_steps=50)

ages = {
    "1100": bt.past_age(1100, [2, 1, 0], limits="l0"),
    "1118": bt.past_age(1118, [2, 1, 0, 0], limits="l0"),
    "1766": bt.past_age(1766, [2, 1, 0], limits="l0"),
    "2072": bt.past_age(2072, [1, 2, 0], limits="l0"),
    "4052": bt.past_age(4052, [1, 2, 0], limits="l0"),
    "775": bt.past_age(775, [1, 0], limits="l0"),
    "1771": bt.past_age(1771, [1, 0, 0], limits="l0"),
}

atlas_k2_1771 = bt.build_phase_atlas(1771, stop_variable=0, limits="l0")
atlas_k2_6956 = bt.build_phase_atlas(6956, stop_variable=0, limits="l0")
atlas_l1_19 = bt.build_phase_atlas(19, stop_variable=0, limits="canonical")
atlas_l1_107 = bt.build_phase_atlas(107, stop_variable=0, limits="l1")
cls_l1_107_a = bt.phase_atlas_classify(107, [3, 2, 1], stop_variable=0, limits="l1")
cls_l1_107_b = bt.phase_atlas_classify(107, [0, 2, 1], stop_variable=0, limits="canonical")

red_107 = bt.reduce_l1_to_l0(107, lean4=True)

out = {
    "version": bt.__version__,
    "bct_meta": {k: bct_build[k] for k in ("pid", "pid_bits", "pid_digits", "width", "ops_count", "guard_count", "var_of")},
    "bct_lean4_len": len(bct_build["lean4"]),
    "bct_one_op_len": len(bct_build["one_op_bound_lean4"]),
    "bct_halt": bct_halt,
    "bct_nonhalt": bct_nonhalt,
    "bct_reload": bct_reload,
    "ages": ages,
    "atlas_k2_1771": atlas_k2_1771,
    "atlas_k2_6956": atlas_k2_6956,
    "atlas_l1_19": atlas_l1_19,
    "atlas_l1_107": atlas_l1_107,
    "cls_l1_107_a": cls_l1_107_a,
    "cls_l1_107_b": cls_l1_107_b,
    "red_107": red_107,
}
print(json.dumps(out, sort_keys=True))
"""


class TestV260(unittest.TestCase):
    # ------------------------------------------------------------------
    # Wave 1: 340-bit Guarded Native BCT Universal L0 + Lean 4 proofs (upgraded from 544b in v2.7.0)
    # ------------------------------------------------------------------

    def test_01_universal_bct_build_metrics_and_lean4(self) -> None:
        rec = bt.build_universal_bct_l0(lean4=True, one_op_bound_lean4=True)
        self.assertEqual(rec["pid_bits"], 340)
        self.assertEqual(rec["ops_count"], 24)
        self.assertEqual(rec["width"], 12)
        self.assertEqual(rec["guard_count"], 29)
        self.assertEqual(len(rec["var_of"]), 12)
        self.assertEqual(rec["pid_digits"], len(rec["pid"]))

        lean_bct = rec["lean4"]
        _audit_zero_axiom_lean4(lean_bct)
        self.assertIn("theorem stepPass_eq_flat", lean_bct)
        self.assertIn("theorem control_token_conserved_bct", lean_bct)
        self.assertIn("theorem halt_fixed_point", lean_bct)
        self.assertIn("theorem bct_step_simulates", lean_bct)

        lean_bound = rec["one_op_bound_lean4"]
        _audit_zero_axiom_lean4(lean_bound)
        self.assertIn("theorem one_op_l0_idempotent", lean_bound)
        self.assertIn("theorem one_op_l0_stabilizes", lean_bound)
        self.assertIn("theorem one_op_cannot_step_twice", lean_bound)

        plain = bt.build_universal_bct_l0()
        self.assertIsNone(plain["lean4"])
        self.assertIsNone(plain["one_op_bound_lean4"])
        self.assertEqual(plain["pid"], rec["pid"])

    def test_02_universal_bct_eval_halting_nonhalting_and_reload(self) -> None:
        # Immediate halt & multi-step halting
        for prog, data in (("0", ""), ("0", "101"), ("101100", "10"), ("10101100", "1101")):
            res = bt.eval_universal_bct_l0(prog, data, max_steps=100)
            self.assertTrue(res["halted"], f"expected halt for ({prog}, {data})")
            self.assertTrue(res["ref_halted"])
            self.assertTrue(res["at_bct_boundary"])
            self.assertTrue(res["pool_agreed"])
            self.assertTrue(res["exact_match"])
            self.assertEqual(res["final_data"], "")
            self.assertEqual(res["control_token_sum"], "1")

        # Non-halting bounded execution (cyclic growth / periodic)
        for prog, data, steps in (("10", "1", 20), ("00111", "101", 25), ("01", "11", 20)):
            res = bt.eval_universal_bct_l0(prog, data, max_steps=steps)
            self.assertFalse(res["halted"], f"expected non-halt for ({prog}, {data})")
            self.assertFalse(res["ref_halted"])
            self.assertEqual(res["bct_steps_completed"], steps)
            self.assertTrue(res["at_bct_boundary"])
            self.assertTrue(res["pool_agreed"])
            self.assertTrue(res["exact_match"])
            self.assertEqual(res["final_data"], res["ref_data"])

        # Cyclic program reload case (wraps past program end before halting)
        reload_res = bt.eval_universal_bct_l0("11000", "101", max_steps=50)
        self.assertTrue(reload_res["halted"])
        self.assertTrue(reload_res["pool_agreed"])
        self.assertTrue(reload_res["exact_match"])
        self.assertGreater(reload_res["bct_steps_completed"], len("11000"))

        # Regression: long non-halting run must not stack-overflow in periodic_block <-> phase.rs
        for steps_arg in (5000, None):
            long_res = (
                bt.eval_universal_bct_l0("11010", "1011")
                if steps_arg is None
                else bt.eval_universal_bct_l0("11010", "1011", max_steps=steps_arg)
            )
            self.assertFalse(long_res["halted"])
            self.assertTrue(long_res["pool_agreed"])
            self.assertTrue(long_res["exact_match"])
            self.assertEqual(long_res["final_data"], long_res["ref_data"])

    # ------------------------------------------------------------------
    # Wave 2A: Past Age min(a,b)==0 mutual-exclusion propagation
    # ------------------------------------------------------------------

    def test_03_past_age_mutual_exclusion_and_regressions(self) -> None:
        exact_one_cases = [
            (1100, [2, 1, 0]),
            (1118, [2, 1, 0, 0]),
            (1766, [2, 1, 0]),
            (2072, [1, 2, 0]),
            (4052, [1, 2, 0]),
            (775, [1, 0]),
        ]
        for pid, st in exact_one_cases:
            res = bt.past_age(pid, st, limits="l0")
            self.assertEqual(res["kind"], "ExactFinite", f"PID {pid} on {st}: {res}")
            self.assertEqual(res["age"], "1", f"PID {pid} age mismatch: {res}")
            self.assertIsNotNone(res["primordial"])

        ray = bt.past_age(1771, [1, 0, 0], limits="l0")
        self.assertEqual(ray["kind"], "InfiniteRay")
        self.assertIsNone(ray["age"])

    # ------------------------------------------------------------------
    # Wave 2B & Wave 4: PhaseAtlas k=2 Euclidean drain & Native L1 Atlas
    # ------------------------------------------------------------------

    def test_04_phase_atlas_k2_euclidean_drain_closed(self) -> None:
        for pid in (1771, 2420, 3698, 6326, 6956):
            atlas = bt.build_phase_atlas(pid, stop_variable=0, limits="l0")
            self.assertIsNotNone(atlas, f"PID {pid} atlas is None")
            self.assertEqual(
                atlas["open_density"]["num"],
                "0",
                f"PID {pid} expected open_density == 0, got {atlas['open_density']}",
            )
            self.assertGreaterEqual(atlas["region_count"], 1)

    def test_05_phase_atlas_native_l1_and_classify_parity(self) -> None:
        for pid in (19, 107, 108, 129):
            a_l1 = bt.build_phase_atlas(pid, stop_variable=0, limits="l1")
            a_can = bt.build_phase_atlas(pid, stop_variable=0, limits="canonical")
            self.assertIsNotNone(a_l1, f"L1 PID {pid} atlas is None under limits='l1'")
            self.assertEqual(a_l1, a_can)
            self.assertEqual(
                a_l1["open_density"]["num"],
                "0",
                f"L1 PID {pid} expected open_density == 0, got {a_l1['open_density']}",
            )
            w = a_l1["width"]
            for st in ([0] * w, [3] + [2] * (w - 1), [1] + [4] * (w - 1)):
                c_l1 = bt.phase_atlas_classify(pid, st, stop_variable=0, limits="l1")
                c_can = bt.phase_atlas_classify(pid, st, stop_variable=0, limits="canonical")
                self.assertEqual(c_l1, c_can)
                self.assertNotEqual(c_l1["phase"], "Open", f"L1 PID {pid} st={st} classified Open")

    # ------------------------------------------------------------------
    # Wave 4: reduce_l1_to_l0 IdempotentGuardRelay + Lean 4 proof
    # ------------------------------------------------------------------

    def test_06_reduce_l1_to_l0_idempotent_guard_relay_and_lean4(self) -> None:
        res = bt.reduce_l1_to_l0(107, lean4=True)
        self.assertIsNotNone(res)
        self.assertEqual(res["regime"], "IdempotentGuardRelay")
        self.assertEqual(res["extra_vars"], 1)
        self.assertIsInstance(res["relay_var"], int)
        self.assertNotIn(res["relay_var"], res["orig_to_flat"])
        self.assertIsNotNone(res["pid"])
        self.assertIsNotNone(res["lean4"])
        _audit_zero_axiom_lean4(res["lean4"])
        self.assertIn("theorem l1_reduce_equiv", res["lean4"])

    # ------------------------------------------------------------------
    # Wave 3: General L2 Algebraic Loop Composition via .xd run_script
    # ------------------------------------------------------------------

    def test_07_l2_algebraic_loops_val_p_and_iterated_div_via_xd(self) -> None:
        big_n = 5 * (1 << 2000)
        # 10^1000 / 16^400 digit extraction via $l0_digito-style IteratedDiv
        big_x = 10**1000
        expected_digit = (big_x // (16**400)) % 16

        xd_src = f"""
program $val_p(n, p) {{
    0=[v]
    1=[uno, go]
    (n||cur, pasos)
    [pasos|go
        (cur||div, cota)
        [cota|div|coc
            (p||c, falta) (c||p) (div, falta)]
        (cota)
        (go|falta)
        (coc|go|cur) (coc) (falta)
        (uno|go|v, c2) (c2||uno)]
}}

program $l0_digito(estado, base, posicion) {{
    0=[digito]
    1=[uno]
    (base||copia, limite) (copia||base)
    (uno||copia, ajuste) (copia||uno) (limite, ajuste)
    (estado|limite|cociente)
    [posicion|cociente
        (cociente||pasosDivision, dividendo)
        [pasosDivision|dividendo|cociente
            (base||copia, falta) (copia||base)
            (dividendo, falta)]
        (pasosDivision)
        (uno|falta|copia, ajuste) (copia||uno) (cociente, ajuste) (falta)]
    (cociente||pasosModulo, dividendo)
    [pasosModulo|dividendo
        (base||copia, falta) (copia||base)
        (dividendo, falta||pagado)
        (pagado|falta|digito) (pagado)]
}}

$val_p({big_n}, 2)
$l0_digito({big_x}, 16, 400)
"""
        pool = bt.Pool()
        t0 = time.perf_counter()
        results = list(run_script(xd_src, pool))
        elapsed_s = time.perf_counter() - t0
        self.assertEqual(results[0], (2000,))
        self.assertEqual(results[1], (expected_digit,))
        self.assertLess(elapsed_s, 5.0, f"L2 algebraic loops took too long: {elapsed_s:.3f}s")

    # ------------------------------------------------------------------
    # Full-stack PyO3 == BLIND_FORCE_CTYPES=1 parity
    # ------------------------------------------------------------------

    def test_08_pyo3_equals_ctypes_parity(self) -> None:
        env_base = os.environ.copy()
        env_base["PYTHONPATH"] = str(PYTHON_DIR)

        env_pyo3 = env_base.copy()
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        r_pyo3 = subprocess.run(
            [sys.executable, "-c", _PARITY_PROBE_V260],
            env=env_pyo3,
            capture_output=True,
            text=True,
            check=True,
        )

        env_ct = env_base.copy()
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        r_ct = subprocess.run(
            [sys.executable, "-c", _PARITY_PROBE_V260],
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
