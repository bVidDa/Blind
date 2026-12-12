"""Regression tests for the active scientist's native synthesis handoff."""

import unittest
from unittest.mock import Mock, patch

from blind_tipl import Limits, Pool, synthesize_sequence
from blind_tipl.active_lab import ActiveScientist

CATALAN = (1, 1, 2, 5, 14, 42, 132, 429)
STERN = (1, 1, 2, 1, 3, 2, 3, 1, 4, 3)
FACTORIAL = (1, 1, 2, 6, 24, 120, 720, 5040)


class ActiveSynthesisTests(unittest.TestCase):
    def test_decodes_and_registers_in_the_synthesized_language(self):
        for terms, expected, max_deltas in (
            (CATALAN, (1430, 4862, 16796), None),
            (STERN, (5, 2, 5), None),
            (FACTORIAL, (40320, 362880, 3628800), 0),
        ):
            with self.subTest(terms=terms), Pool() as pool:
                wrapped = Mock(wraps=pool)
                sci = ActiveScientist(wrapped, atlas_count=0, include_compositional=False)
                result = sci.synthesize_from_sequence(terms, predict_terms=3)
                wrapped.analyze.assert_called_once()
                self.assertEqual(result["limits"].max_deltas, max_deltas)
                self.assertIsNone(result["limits"].max_depth)
                self.assertEqual(result["predicted_next"], expected)
                self.assertEqual(result["width"], len(result["initial_state"]))
                self.assertEqual(sci.total_hypotheses, 1)
                self.assertEqual(sci.total_weight, result["weight"])
                # Registering the same PID and language again must leave its weight unchanged.
                h = sci.add_pid(result["pid"], limits=Limits(max_deltas=max_deltas))
                self.assertEqual(h.source, "algebraic_synthesis")
                self.assertEqual(h.depth, 1)
                self.assertEqual(h.pid_count, 1)
                self.assertEqual(sci.total_weight, result["weight"])

    def test_inconsistent_descriptors_do_not_register_even_without_predictions(self):
        raw = synthesize_sequence(CATALAN)
        with Pool() as pool:
            sci = ActiveScientist(pool, atlas_count=0, include_compositional=False)
            for change in (
                {"limits_mode": "unknown"}, {"limits_mode": "d0"},
                {"width": raw["width"] + 1}, {"depth": raw["depth"] + 1},
                {"initial_state": raw["initial_state"][:-1]},
                {"initial_state": ["-1", *raw["initial_state"][1:]]},
                {"output_var": -1}, {"output_var": raw["width"]},
                {"verified_prefix_len": len(CATALAN) - 1},
            ):
                with self.subTest(change=change), patch(
                    "blind_tipl.active_lab.synthesize_sequence", return_value={**raw, **change}
                ):
                    with self.assertRaises(ValueError):
                        sci.synthesize_from_sequence(CATALAN, predict_terms=0)
                    self.assertEqual((sci.total_hypotheses, sci.surviving_count), (0, 0))

    def test_prediction_budget_failure_leaves_registry_unchanged(self):
        terms = tuple(2**k for k in range(8))
        with Pool(max_value_bits=8) as pool:
            sci = ActiveScientist(pool, atlas_count=0, include_compositional=False)
            with self.assertRaisesRegex(ValueError, "bit"):
                sci.synthesize_from_sequence(terms, predict_terms=1)
            self.assertEqual((sci.total_hypotheses, sci.surviving_count), (0, 0))
            result = sci.synthesize_from_sequence(terms, predict_terms=0)
            self.assertEqual(result["predicted_next"], ())
            self.assertEqual((sci.total_hypotheses, sci.surviving_count), (1, 1))
