"""Tests for Compositional Atom Synthesis & Exact Solomonoff Active Scientist."""

from __future__ import annotations

import ast
import json
import unittest
from fractions import Fraction
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Limits, Pool, SequenceAtlas
from blind_tipl.active_lab import (
    ActiveScientist,
    build_compositional_library,
    compose_call_nested,
    compose_sequential,
    extract_irreducible_atoms,
    to_json_safe,
)
from blind_tipl.oracle import oracle_evaluate

ACTIVE_LAB_PATH = Path(__file__).resolve().parents[1] / "python" / "blind_tipl" / "active_lab.py"


def _assert_no_floats(tc: unittest.TestCase, obj: object) -> None:
    tc.assertNotIsInstance(obj, float)
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(tc, k)
            _assert_no_floats(tc, v)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            _assert_no_floats(tc, item)


class ActiveLabTests(unittest.TestCase):
    def test_zero_float_source_and_loc_budget(self) -> None:
        src = ACTIVE_LAB_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 650)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"float literal found: {node.value!r}")
            elif isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", "float() reference found in active_lab.py")

    def test_extract_irreducible_atoms_exact_weights_and_filters(self) -> None:
        lim = Limits(max_depth=0)
        with Pool() as pool:
            atoms = extract_irreducible_atoms(pool, start=1, count=600, limits=lim, max_width=4)
            self.assertGreater(len(atoms), 20)
            qhashes = [a.quotient_hash for a in atoms]
            self.assertEqual(len(qhashes), len(set(qhashes)))
            # PID 1 (all-Zero) and PID 19 (disconnected 2-var zeroer) must be excluded.
            min_pids = {a.min_pid for a in atoms}
            self.assertNotIn(1, min_pids)
            self.assertNotIn(19, min_pids)
            self.assertIn(7, min_pids)
            # Exact dyadic Fraction verification + JSON-safe dict export.
            for atom in atoms[:15]:
                self.assertIsInstance(atom.weight, Fraction)
                self.assertEqual(Fraction(atom.weight_mantissa, 1 << atom.weight_exp_shift), atom.weight)
                self.assertLessEqual(atom.width, 4)
                d = atom.to_dict()
                _assert_no_floats(self, d)
                json.dumps(d)

            # Single-SCC mode must only return scc_count == 1 atoms (e.g., PID 2).
            single = extract_irreducible_atoms(pool, start=1, count=300, limits=lim, max_width=4, single_scc_only=True)
            self.assertTrue(single)
            self.assertTrue(all(a.is_single_scc and a.scc_count == 1 for a in single))
            self.assertIn(2, {a.min_pid for a in single})

    def test_compose_sequential_and_call_nested_exact_semantics(self) -> None:
        lim = Limits(max_depth=0)
        t7 = ba.decode(7, limits=lim)    # (((0,), (), (1,)),)  x0 -> x1
        t13 = ba.decode(13, limits=lim)  # (((0,), (), (1, 2)),) x0 -> x1, x2

        # Sequential auto-wiring pipes t7's output (var 1) into t13's input (var 0 -> remapped to 1).
        seq = compose_sequential(t7, t13)
        pid_seq, mp = ba.encode(seq)
        with Pool() as pool:
            ap = pool.analyze(pid_seq)
            state = [0] * ap.width
            state[mp[0]] = 5
            state[mp[1]] = 2
            got = ap.apply(state, steps=1)
            # x0=5 moves into x1 (=7), then x1=7 copies into fresh targets (mp[2], mp[3]).
            self.assertEqual(got[mp[0]], 0)
            self.assertEqual(got[mp[1]], 0)
            self.assertEqual(got[mp[2]], 7)
            self.assertEqual(got[mp[3]], 7)

            # Explicit wire_map + oracle parity check.
            seq_exp = compose_sequential(t7, t7, wire_map={0: 1})
            pid_exp, mp_exp = ba.encode(seq_exp)
            ap_exp = pool.analyze(pid_exp)
            in_vec = (4, 3, 1)
            self.assertEqual(ap_exp.apply(in_vec, steps=1), oracle_evaluate(ba.decode(pid_exp), in_vec, steps=1)[0])

            # Call nesting with colliding timer_var=0 and counter_var=1 auto-shifts body vars cleanly.
            called = compose_call_nested(0, t7, guard_var=2, counter_var=1)
            pid_c, mp_c = ba.encode(called)
            ap_c = pool.analyze(pid_c)
            in_c = [0] * ap_c.width
            in_c[mp_c[0]] = 3  # timer = 3 iterations
            in_c[mp_c[2]] = 1  # guard > 0
            # Find shifted body source var (originally 0, shifted to first free >= 3).
            body_src = called[0].body[0][0][0]
            body_dst = called[0].body[0][2][0]
            in_c[mp_c[body_src]] = 9
            out_c = ap_c.apply(in_c, steps=1)
            self.assertEqual(out_c[mp_c[0]], 0)
            self.assertEqual(out_c[mp_c[1]], 3)
            self.assertEqual(out_c[mp_c[body_dst]], 9)
            self.assertEqual(out_c, oracle_evaluate(ba.decode(pid_c), in_c, steps=1)[0])

        # Invalid composition arguments must raise clean errors.
        with self.assertRaises(ValueError):
            compose_call_nested(0, t7, guard_var=0)
        with self.assertRaises(ValueError):
            compose_call_nested(0, t7, guard_var=1, counter_var=1)
        with self.assertRaises(ValueError):
            compose_sequential(t7, t7, wire_map={0: 1, 1: 1})
        # Non-injective wire_map across two separate ops in tree_b must also be rejected.
        two_op_b = (((0,), (), (1,)), ((2,), (), (3,)))
        with self.assertRaises(ValueError):
            compose_sequential(t7, two_op_b, wire_map={0: 5, 2: 5})

    def test_build_compositional_library_reaches_deep_high_pid_molecules(self) -> None:
        with Pool() as pool:
            atoms = extract_irreducible_atoms(pool, start=1, count=1000, limits=Limits(max_depth=0), max_width=4)
            mols = build_compositional_library(pool, atoms, max_molecules=20, max_depth=2)
            self.assertGreaterEqual(len(mols), 10)
            self.assertTrue(any(m.pid > 10**8 for m in mols), f"expected PID > 10^8, got max {max(m.pid for m in mols)}")
            self.assertTrue(any(m.depth >= 1 for m in mols))
            self.assertTrue(any(m.depth >= 2 for m in mols))
            qhashes = [m.quotient_hash for m in mols]
            self.assertEqual(len(qhashes), len(set(qhashes)))
            for mol in mols[:5]:
                self.assertIsInstance(mol.weight, Fraction)
                self.assertEqual(mol.weight, Fraction(1, 1 << mol.bit_length))
                out = mol.analyzed.apply((1,) * mol.width, steps=1)
                self.assertEqual(len(out), mol.width)
                _assert_no_floats(self, mol.to_dict())

    def test_active_scientist_optimal_query_exact_gini_and_convergence(self) -> None:
        lim = Limits(max_depth=0)
        with Pool() as pool:
            # 1. Analytical 2-hypothesis exact Gini-score check (PID 2 vs PID 7, both width 2).
            empty_atlas = SequenceAtlas(limits=lim)
            sci2 = ActiveScientist(pool, atlas=empty_atlas, limits=lim, include_compositional=False)
            h2 = sci2.add_pid(2, limits=lim)
            h7 = sci2.add_pid(7, limits=lim)
            q2 = sci2.propose_distinguishing_query(candidate_inputs=[(0, 0), (3, 1)], steps=1)
            self.assertIsNotNone(q2)
            assert q2 is not None
            self.assertEqual(q2["input"], (3, 1))
            w_tot = h2.weight + h7.weight
            p2, p7 = h2.weight / w_tot, h7.weight / w_tot
            expected_gini = Fraction(1) - p2 * p2 - p7 * p7
            self.assertEqual(q2["split_score_fraction"], expected_gini)
            self.assertEqual(sum((p["posterior_fraction"] for p in q2["predictions"]), Fraction(0)), Fraction(1))
            _assert_no_floats(self, q2)
            json.dumps(to_json_safe(q2))

            # 2. Edge cases: steps=0, indistinguishable input, single hypothesis -> None.
            self.assertIsNone(sci2.propose_distinguishing_query(steps=0))
            self.assertIsNone(sci2.propose_distinguishing_query(candidate_inputs=[(0, 0)], steps=1))
            self.assertIsNone(sci2.propose_distinguishing_query(candidate_inputs=[], steps=1))
            sci2.observe_io((3, 1), (0, 4), steps=1)
            self.assertEqual(sci2.surviving_count, 1)
            self.assertEqual(sci2.top_hypotheses(limit=1)[0]["min_pid"], 7)
            self.assertIsNone(sci2.propose_distinguishing_query())

            # 3. Full active-learning loop over atlas + compositional pool targeting hidden PID 7.
            sci = ActiveScientist(pool, atlas_start=1, atlas_count=400, include_compositional=True, max_molecules=10)
            self.assertGreater(sci.total_hypotheses, 50)
            # Re-adding a non-min clone inside the auto-indexed range [1, 401) must not double-count weight.
            multi = next(h for h in sci.top_hypotheses(limit=sci.total_hypotheses) if h["pid_count"] > 1)
            clone_pid = next(p for p in range(multi["min_pid"] + 1, 401) if pool.inspect(p, limits=lim)["quotient_hash"] == multi["quotient_hash"])
            sci.add_pid(clone_pid, limits=lim)
            after = next(h for h in sci.top_hypotheses(limit=sci.total_hypotheses) if h["quotient_hash"] == multi["quotient_hash"])
            self.assertEqual((after["pid_count"], after["weight"]), (multi["pid_count"], multi["weight"]))
            target_ap = pool.analyze(7, limits=lim)
            orb = sci.observe_orbit((3, 4), var_index=1, prefix=(7,))
            self.assertLess(orb["surviving_count"], orb["before_count"])
            self.assertGreaterEqual(orb["surviving_count"], 1)

            for _ in range(6):
                q = sci.propose_distinguishing_query(steps=1)
                if q is None:
                    break
                inp = q["input"]
                if len(inp) > target_ap.width:
                    break
                out_len = len(q["predictions"][0]["output"])
                oracle_out = target_ap.apply(inp + (0,) * (target_ap.width - len(inp)), steps=1)[:out_len]
                before = sci.surviving_count
                res = sci.observe_io(inp, oracle_out, steps=1)
                self.assertLess(res["surviving_count"], before)
                self.assertGreaterEqual(res["surviving_count"], 1)

            top = sci.top_hypotheses(limit=5)
            self.assertTrue(any(h["min_pid"] == 7 for h in top))
            _assert_no_floats(self, top)

    def test_synthesize_from_sequence_algebraic_and_atlas_fallback(self) -> None:
        with Pool() as pool:
            sci = ActiveScientist(
                pool, atlas_start=1, atlas_count=250, include_compositional=False, initial_sequence=[1, 1, 2, 3, 5, 8, 13]
            )
            fib = sci.algebraic_synthesis
            self.assertIsNotNone(fib)
            assert fib is not None
            self.assertEqual(fib["method"], "algebraic")
            self.assertEqual(fib["predicted_next"][:3], (21, 34, 55))
            self.assertIsInstance(fib["weight"], Fraction)

            sq = sci.synthesize_from_sequence([0, 1, 4, 9, 16, 25, 36], predict_terms=3)
            self.assertIsNotNone(sq)
            assert sq is not None
            self.assertEqual(sq["method"], "algebraic")
            self.assertEqual(sq["predicted_next"], (49, 64, 81))

            # Short 2-term sequence bypasses algebraic recurrence and exercises active atlas fallback.
            short = sci.synthesize_from_sequence([3, 0], var_index=0, predict_terms=2)
            self.assertIsNotNone(short)
            assert short is not None
            self.assertEqual(short["method"], "active_atlas")
            self.assertIsInstance(short["posterior_fraction"], Fraction)
            ap = pool.analyze(short["pid"], limits=short["limits"])
            self.assertEqual(ap.apply(short["initial_state"], steps=1)[short["output_var"]], 0)


if __name__ == "__main__":
    unittest.main()
