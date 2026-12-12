"""Regression tests for the active scientist's native synthesis handoff."""

import unittest
from unittest.mock import Mock, patch

from blind_tipl import Limits, Pool, encode, synthesize_sequence
from blind_tipl.active_lab import ActiveScientist, _sample_output

CATALAN = (1, 1, 2, 5, 14, 42, 132, 429)
STERN = (1, 1, 2, 1, 3, 2, 3, 1, 4, 3)
FACTORIAL = (1, 1, 2, 6, 24, 120, 720, 5040)


class ActiveSynthesisTests(unittest.TestCase):
    def test_consecutive_samples_keep_all_coordinates_after_first_jump(self):
        with Pool() as pool:
            ap = pool.analyze(299189, limits=Limits(max_deltas=0))
            init = (1, 1, 0)
            for start, count in ((0, 0), (0, 4), (200, 1), (200, 5)):
                with self.subTest(start=start, count=count):
                    wrapped = Mock(wraps=ap)
                    actual = _sample_output(wrapped, init, 1, start, count)
                    states = [ap.apply(init, steps=start + i) for i in range(count)]
                    self.assertEqual(actual, tuple(s[1] for s in states))
                    calls = wrapped.apply.call_args_list
                    self.assertEqual([c.kwargs["steps"] for c in calls], [start] + [1] * (count - 1) if count else [])
                    self.assertEqual([c.args[0] for c in calls[1:]], states[:-1])

    def test_wide_trajectory_preserves_large_values_across_buffer_boundaries(self):
        with Pool() as pool:
            for width in (16, 17, 65):
                rotation = tuple(((i,), (), (i + 1,)) for i in reversed(range(width - 1)))
                pid, order = encode(rotation + (((width - 1,), (), (0,)),))
                ap = pool.analyze(pid)
                state = [0] * width
                large = 2**137 + 17
                state[order[0]] = large
                for init in (state, tuple(state)):
                    with self.subTest(width=width, kind=type(init)):
                        self.assertEqual(_sample_output(ap, init, order[2], 1, 3), (0, large, 0))
                        self.assertEqual(ap.first_zero_until(init, 3, order[0]).step, 1)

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
        # Exercise failures on the initial jump and on a later pass of the same trajectory.
        for bits in (8, 9):
            with self.subTest(bits=bits), Pool(max_value_bits=bits) as pool:
                sci = ActiveScientist(pool, atlas_count=0, include_compositional=False)
                with self.assertRaisesRegex(ValueError, "bit"):
                    sci.synthesize_from_sequence(terms, predict_terms=2)
                self.assertEqual((sci.total_hypotheses, sci.surviving_count), (0, 0))
                result = sci.synthesize_from_sequence(terms, predict_terms=0)
                self.assertEqual(result["predicted_next"], ())
                self.assertEqual((sci.total_hypotheses, sci.surviving_count), (1, 1))
