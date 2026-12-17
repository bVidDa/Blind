"""Regression checks for exact input boundaries in both v2.0.0 backends."""

import os
import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

import blind_tipl as ba  # noqa: E402


class V200InputBoundsTests(unittest.TestCase):
    def test_large_call_timers_finish_in_inspector_and_fate(self) -> None:
        # A literal loop over the timer cannot finish. Enforce a timeout in
        # a child process so a regression cannot block the test runner.
        code = """
import blind_tipl as ba
for exponent in (63, 64, 128):
    s = 1 << (2 * exponent)
    cell = ba.inspect_table_cell(19, s, coord='morton', limits='canonical')
    assert cell['state_in'] == [str(1 << exponent), '0'], cell
    assert cell['state_out'] == ['0', '0'], cell
    assert cell['fate'] == {'Halts': 1}, cell
    assert cell['prime_factor_count'] == len(cell['prime_factors']) == 1, cell
    assert cell['prime_factors'] == ['19'], cell
    win = ba.render_table_window(19, s, 1, 1, coord='morton', mode='fate', limits='canonical')
    assert (win['codes'], win['magnitudes']) == ([2], [1]), win
"""
        env = dict(os.environ, PYTHONPATH=str(Path(ba.__file__).resolve().parents[1]))
        child = subprocess.run(
            [sys.executable, "-B", "-c", code], env=env, capture_output=True, text=True, timeout=10,
        )
        self.assertEqual(child.returncode, 0, child.stderr)

    def test_atlas_uses_the_requested_program_space(self) -> None:
        self.assertEqual(ba.build_prime_atlas(1, 20, limits="full"), ba.build_prime_atlas(1, 20, limits="canonical"))
        with self.assertRaisesRegex(ValueError, "unknown limits"):
            ba.build_prime_atlas(1, 20, limits="typo")
        with self.assertRaisesRegex(ValueError, "unknown limits"):
            ba.inverse_search_primes([([1], [1])], count=20, limits="typo")

    def test_prime_range_must_include_every_requested_pid(self) -> None:
        last = 2**128 - 1
        self.assertEqual(ba.build_prime_atlas(last, 1)["scanned_pids"], 1)
        with self.assertRaisesRegex(ValueError, "exceeds u128"):
            ba.build_prime_atlas(last, 2)
        with self.assertRaisesRegex(ValueError, "exceeds u128"):
            ba.inverse_search_primes([([1], [1])], p0=last, count=2)

    def test_xor_depth_bounds(self) -> None:
        for width, depth in ((2, 0), (3, 1), (65, 6), (128, 6)):
            with self.subTest(width=width), self.assertRaisesRegex(ValueError, "max_depth"):
                ba.synthesize_gf2_v3([[1] * width], max_depth=depth)
        self.assertEqual(ba.synthesize_gf2_v3([[1, 1]], max_depth=1)["depth"], 1)

    def test_certifier_does_not_wrap_the_129th_bit(self) -> None:
        row = [0] * 127 + [1]
        self.assertTrue(ba.certify_gf2_circuit([row], 128, [], [127], emit_lean4=False)["verified"])
        report = ba.certify_gf2_circuit([row + [1]], 129, [], [127])
        self.assertFalse(report["verified"])
        self.assertIsNone(report["lean4_source"])

    def test_invalid_tm_must_not_certify_a_valid_prefix(self) -> None:
        with self.assertRaises(ValueError):
            ba.decide_bb_tm("1RA1LA\x001RZ1RZ", max_steps=5)


if __name__ == "__main__":
    unittest.main()
