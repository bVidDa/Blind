"""Tests for TIPL Molecular Chemistry Algebra & Bidirectional Nonlinear Synthesis."""

from __future__ import annotations

import ast
import json
import math
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Call, Limits, Pool, SequenceAtlas
from blind_tipl.active_lab import ActiveScientist
from blind_tipl.chemistry import (
    NONLINEAR_TARGETS,
    BidirectionalSynthesizer,
    Molecule,
    behavioral_signature_hash,
    canonical_behavioral_probes,
    compose_call_loop,
    compose_feedback,
    compose_guarded,
    compose_parallel,
    compose_sequential,
    compute_behavioral_hash,
    synthesize_nonlinear,
)
from blind_tipl.oracle import oracle_evaluate

ROOT = Path(__file__).resolve().parents[1]
CHEMISTRY_PATH = ROOT / "python" / "blind_tipl" / "chemistry.py"
ACTIVE_LAB_PATH = ROOT / "python" / "blind_tipl" / "active_lab.py"


class _MockSuccinctStore:
    def __init__(self, table: dict[str, object]) -> None:
        self._table = dict(table)
        self.calls: list[str] = []

    def lookup_hash(self, hex32: str) -> object:
        self.calls.append(hex32)
        return self._table.get(hex32)


def _assert_zero_floats_ast(tc: unittest.TestCase, path: Path, max_lines: int) -> None:
    src = path.read_text(encoding="utf-8")
    lines = src.splitlines()
    tc.assertLess(len(lines), max_lines, f"{path.name} has {len(lines)} lines (limit < {max_lines})")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tc.assertNotIsInstance(node.value, float, f"float literal in {path.name}: {node.value!r}")
        elif isinstance(node, ast.Name):
            tc.assertNotEqual(node.id, "float", f"float() reference in {path.name}")


class ChemistryTests(unittest.TestCase):
    def test_zero_float_ast_and_loc_budgets(self) -> None:
        _assert_zero_floats_ast(self, CHEMISTRY_PATH, 650)
        _assert_zero_floats_ast(self, ACTIVE_LAB_PATH, 650)

    def test_behavioral_hash_contract_and_determinism(self) -> None:
        expected = {
            1: "23bfe0c4bf090a7f55f3de0c6722d765",
            2: "6478933999f9988439a10fd46fcde7ba",
            7: "dde558e98994b270b430c119130ee982",
            19: "f6f67f362bc246a845d54c3b19439016",
            1223239: "912262316297a48bfbf3b169c2aa9567",
            1741759: "ed2150a948bd78d587afdc4fbbaa768b",
        }
        with Pool() as pool:
            for pid, exp_hex in expected.items():
                h_pid = compute_behavioral_hash(pid, pool=pool)
                ap = pool.analyze(pid)
                h_ap = compute_behavioral_hash(ap)
                h_tree = compute_behavioral_hash(ba.decode(pid), pool=pool)
                self.assertEqual(h_pid, exp_hex, f"mismatch for PID {pid}")
                self.assertEqual(h_ap, exp_hex)
                self.assertEqual(h_tree, exp_hex)
                self.assertEqual(len(h_pid), 32)

            # Verify shuffled (p, t) ordering invariance and cyclic p=5 extension for w=10.
            probes_10 = canonical_behavioral_probes(10)
            self.assertEqual(probes_10[5], (2, 5, 3, 7, 11, 13, 17, 19, 2, 5))
            ap7 = pool.analyze(7)
            rows = [
                (p, t, ap7.apply(vec, steps=t))
                for p, vec in enumerate(canonical_behavioral_probes(ap7.width))
                for t in (1, 2)
            ]
            self.assertEqual(behavioral_signature_hash(ap7.width, list(reversed(rows))), expected[7])
            with self.assertRaises(ValueError):
                behavioral_signature_hash(ap7.width, rows[:-1])
            with self.assertRaises(ValueError):
                behavioral_signature_hash(ap7.width, rows + [rows[0]])

    def test_combinators_roundtrip_semantics_and_errors(self) -> None:
        t_move = (((0,), (), (1,)),)
        t_dup = (((0,), (), (1, 2)),)

        with Pool() as pool:
            # 1. Sequential (positional wire_map, auto-wiring, and non-injective rejection).
            seq = compose_sequential(t_move, t_move, {0: 1})
            pid_s, _ = ba.encode(seq)
            self.assertEqual(ba.decode(pid_s), seq)
            self.assertEqual(pool.analyze(pid_s).apply((5, 2, 1), steps=1), (0, 0, 8))
            with self.assertRaises(ValueError):
                compose_sequential(t_move, t_dup, {0: 1, 1: 1})

            # 2. Parallel tensor product: shifts tree_b strictly above tree_a.
            par = compose_parallel(t_move, t_dup)
            pid_p, mp_p = ba.encode(par)
            self.assertEqual(ba.decode(pid_p), par)
            ap_p = pool.analyze(pid_p)
            st = (4, 1, 7, 0, 0)
            self.assertEqual(ap_p.apply(st, steps=1), (0, 5, 0, 7, 7))
            self.assertEqual(ap_p.apply(st, steps=1), oracle_evaluate(ba.decode(pid_p), st, steps=1)[0])
            self.assertEqual(mp_p, {0: 0, 1: 1, 2: 2, 3: 3, 4: 4})

            # 3. Guarded: canonical sorted guards, conditional gating, & collision checks.
            grd = compose_guarded(t_move, [4, 2])
            self.assertEqual(grd, (((0,), (2, 4), (1,)),))
            pid_g, mp_g = ba.encode(grd)
            ap_g = pool.analyze(pid_g)
            # Guard inactive (0) -> no-op; both guards > 0 -> transfer executes.
            st_off = [0] * ap_g.width
            st_off[mp_g[0]], st_off[mp_g[2]], st_off[mp_g[4]] = 9, 1, 0
            self.assertEqual(ap_g.apply(st_off, steps=1)[mp_g[1]], 0)
            st_on = list(st_off)
            st_on[mp_g[4]] = 3
            self.assertEqual(ap_g.apply(st_on, steps=1)[mp_g[1]], 9)
            # Guard on Call header works for 1 guard, rejects 2 guards or control collision.
            call_node = (Call(((0,), (), (1,)), (((2,), (), (3,)),)),)
            grd_call = compose_guarded(call_node, 4)
            self.assertEqual(grd_call[0].header, ((0,), (4,), (1,)))
            with self.assertRaises(ValueError):
                compose_guarded(call_node, (4, 5))
            with self.assertRaises(ValueError):
                compose_guarded(t_move, 0)
            with self.assertRaises(ValueError):
                compose_guarded(t_move, (2, 3, 4))

            # 4. Feedback: chain transfer + 2-cycle swap + strict injectivity/validity checks.
            fb_chain = compose_feedback((((0,), (), (1,)), ((1,), (), (2,))), {2: 1, 1: 0})
            pid_fc, _ = ba.encode(fb_chain)
            self.assertEqual(ba.decode(pid_fc), fb_chain)
            self.assertEqual(pool.analyze(pid_fc).apply((6, 0, 0), steps=1), (0, 6, 0))

            fb_swap = compose_feedback(t_move, {0: 1, 1: 0})
            pid_fs, mp_fs = ba.encode(fb_swap)
            ap_fs = pool.analyze(pid_fs)
            sw_in = [0] * ap_fs.width
            sw_in[mp_fs[0]], sw_in[mp_fs[1]] = 5, 2
            # t_move sends (5,2)->(0,7), then feedback swap {0:1,1:0} sends (0,7)->(7,0).
            sw_out = ap_fs.apply(sw_in, steps=1)
            self.assertEqual((sw_out[mp_fs[0]], sw_out[mp_fs[1]]), (7, 0))
            self.assertEqual(sw_out, oracle_evaluate(ba.decode(pid_fs), sw_in, steps=1)[0])
            with self.assertRaises(ValueError):
                compose_feedback(t_dup, {1: 0, 2: 0})
            with self.assertRaises(ValueError):
                compose_feedback(t_move, {9: 0})
            with self.assertRaises(ValueError):
                compose_feedback(t_move, {1: 1})

            # 5. Call loop: timer_targets, guards, body_wire_map, and collision rejection.
            cl = compose_call_loop(0, t_move, timer_targets=(1,), guards=(2,), body_wire_map={0: 3, 1: 4})
            pid_cl, mp_cl = ba.encode(cl)
            ap_cl = pool.analyze(pid_cl)
            in_cl = [0] * ap_cl.width
            in_cl[mp_cl[0]], in_cl[mp_cl[2]], in_cl[mp_cl[3]] = 4, 1, 11
            out_cl = ap_cl.apply(in_cl, steps=1)
            self.assertEqual((out_cl[mp_cl[0]], out_cl[mp_cl[1]], out_cl[mp_cl[4]]), (0, 4, 11))
            self.assertEqual(out_cl, oracle_evaluate(ba.decode(pid_cl), in_cl, steps=1)[0])
            with self.assertRaises(ValueError):
                compose_call_loop(0, t_move, timer_targets=(1,), body_wire_map={0: 1})
            with self.assertRaises(ValueError):
                compose_call_loop(0, t_move, body_wire_map={0: 3, 1: 3})

    def test_all_nonlinear_molecules_exhaustive_and_adversarial(self) -> None:
        with Pool() as pool:
            # 1. min(a, b)
            m_min = synthesize_nonlinear("min", pool=pool)
            min_grid = [(a, b) for a in range(16) for b in range(16)] + [(0, 10**6), (10**6, 0), (999, 999)]
            v_min = m_min.verify(lambda a, b: min(a, b), min_grid, pool=pool)
            self.assertTrue(v_min["verified"], v_min)

            # 2. abs_diff(a, b)
            m_abs = synthesize_nonlinear("abs_diff", pool=pool)
            v_abs = m_abs.verify(lambda a, b: abs(a - b), min_grid, pool=pool)
            self.assertTrue(v_abs["verified"], v_abs)

            # 3. max(a, b)
            m_max = synthesize_nonlinear("max", pool=pool)
            v_max = m_max.verify(lambda a, b: max(a, b), min_grid, pool=pool)
            self.assertTrue(v_max["verified"], v_max)

            # 4. divmod(a, b) & mod(a, b)
            dm_grid = [(a, b) for a in range(30) for b in range(1, 16)] + [
                (0, 1), (0, 99), (1, 1), (1, 7), (144, 89), (500, 1), (1000, 7), (997, 991),
            ]
            m_dm = synthesize_nonlinear("divmod", pool=pool)
            v_dm = m_dm.verify(lambda a, b: divmod(a, b), dm_grid, pool=pool)
            self.assertTrue(v_dm["verified"], v_dm)
            m_mod = synthesize_nonlinear("mod", pool=pool)
            v_mod = m_mod.verify(lambda a, b: a % b, dm_grid, pool=pool)
            self.assertTrue(v_mod["verified"], v_mod)

            # 5. gcd(a, b): full [0..25]^2 grid + large Fibonacci/prime coprime pairs.
            gcd_grid = [(a, b) for a in range(26) for b in range(26)] + [
                (144, 89), (233, 144), (377, 233), (1071, 462), (997, 991), (0, 144), (144, 0),
            ]
            m_gcd = synthesize_nonlinear("gcd", pool=pool)
            v_gcd = m_gcd.verify(lambda a, b: math.gcd(a, b), gcd_grid, pool=pool)
            self.assertTrue(v_gcd["verified"], v_gcd)

            # 6. pow2_scale(a, k) = a << k
            p2_grid = [(a, k) for a in (0, 1, 2, 3, 7, 19, 100) for k in range(17)]
            m_p2 = synthesize_nonlinear("pow2_scale", pool=pool)
            v_p2 = m_p2.verify(lambda a, k: a << k, p2_grid, pool=pool)
            self.assertTrue(v_p2["verified"], v_p2)

            # Independent pure-Python oracle parity & JSON-safe metadata across every target.
            for name in NONLINEAR_TARGETS:
                mol = synthesize_nonlinear(name, pool=pool)
                self.assertIsInstance(mol, Molecule)
                self.assertEqual(ba.decode(mol.pid, limits=mol.limits), mol.tree)
                sample = (7, 3) if name != "pow2_scale" else (5, 4)
                st = mol.build_state(sample)
                self.assertEqual(
                    pool.analyze(mol.pid, limits=mol.limits).apply(st, steps=mol.steps_spec),
                    oracle_evaluate(mol.tree, st, steps=mol.steps_spec)[0],
                )
                json.dumps(mol.to_dict())

    def test_bidirectional_synthesizer_and_active_scientist_succinct_integration(self) -> None:
        with Pool() as pool:
            h7 = compute_behavioral_hash(7, pool=pool)
            h19 = compute_behavioral_hash(19, pool=pool)
            mock_store = _MockSuccinctStore({
                h7: {
                    "quotient_hash": h7, "min_pid": 7, "pid_count": 1,
                    "weight_mantissa": 1, "weight_exp_shift": 3, "weight_ratio": "1/8",
                    "width": 2, "engine_tag": 0, "engine_class": "PureD0",
                },
                h19: {"min_pid": 19, "quotient_hash": h19, "pid_count": 1, "width": 2},
            })
            synth = BidirectionalSynthesizer(pool, succinct_store=mock_store)
            self.assertGreaterEqual(synth.frontier_size, len(NONLINEAR_TARGETS) + 5)

            # 1. O(1) SuccinctStore lookup by explicit hash and by full-state oracle.
            hit_hash = synth.lookup_behavioral_hash(h7)
            self.assertIsNotNone(hit_hash)
            assert hit_hash is not None
            self.assertEqual(hit_hash["method"], "succinct_store")
            self.assertEqual(hit_hash["pid"], 7)

            hit_oracle = synth.synthesize(lambda s: (0, s[0] + s[1]), width=2)
            self.assertIsNotNone(hit_oracle)
            assert hit_oracle is not None
            self.assertEqual(hit_oracle["method"], "succinct_store")
            self.assertEqual(hit_oracle["pid"], 7)

            # 2. Frontier fallback when SuccinctStore is absent.
            synth_local = BidirectionalSynthesizer(pool, succinct_store=None)
            hit_local = synth_local.lookup_behavioral_hash(h7)
            self.assertIsNotNone(hit_local)
            assert hit_local is not None
            self.assertEqual(hit_local["method"], "molecular_frontier")
            self.assertEqual(hit_local["pid"], 7)

            # 3. Meet-in-the-middle synthesis from black-box nonlinear callables.
            r_gcd = synth.synthesize(lambda a, b: math.gcd(a, b), test_inputs=[(12, 18), (144, 89), (0, 7)])
            self.assertIsNotNone(r_gcd)
            assert r_gcd is not None
            self.assertEqual(r_gcd["molecule"].name, "gcd")
            self.assertTrue(r_gcd["verification"]["verified"])

            r_dm = synth.synthesize(lambda a, b: divmod(a, b), test_inputs=[(17, 5), (0, 3), (144, 89)])
            self.assertIsNotNone(r_dm)
            assert r_dm is not None
            self.assertEqual(r_dm["molecule"].name, "divmod")

            r_p2 = synth.synthesize("pow2_scale")
            self.assertIsNotNone(r_p2)
            assert r_p2 is not None
            self.assertTrue(r_p2["verification"]["verified"])

            # 4. ActiveScientist succinct recall + nonlinear synthesis integration.
            lim = Limits(max_depth=0)
            sci = ActiveScientist(
                pool, atlas=SequenceAtlas(limits=lim), limits=lim,
                include_compositional=False, succinct_store=mock_store,
            )
            recalled = sci.lookup_succinct(h19, register=True)
            self.assertIsNotNone(recalled)
            assert recalled is not None
            self.assertEqual(recalled["pid"], 19)
            self.assertEqual(sci.total_hypotheses, 1)

            sci_gcd = sci.synthesize_nonlinear("gcd", register=True)
            self.assertIsNotNone(sci_gcd)
            assert sci_gcd is not None
            self.assertTrue(sci_gcd["verification"]["verified"])
            self.assertEqual(sci.total_hypotheses, 2)


if __name__ == "__main__":
    unittest.main()
