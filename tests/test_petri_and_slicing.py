"""Wave 45 tests: Backward Sink-Slicing, QW4 Sawtooth SMT2 (<150ms), & QW3 Petri Lowering."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Limits

try:
    import z3
except ImportError:  # pragma: no cover
    z3 = None

L0 = Limits(max_depth=0)
ROOT = Path(__file__).resolve().parents[1]


def _check_smt2_z3(smt2: str) -> tuple[list[str], float]:
    if z3 is None:
        return [], 0.0
    hdr: list[str] = []
    blocks: list[str] = []
    cur: list[str] | None = None
    for ln in smt2.splitlines():
        s = ln.strip()
        if s == "(push 1)":
            cur = []
        elif s == "(pop 1)" and cur is not None:
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            hdr.append(ln)
    h = "\n".join(hdr)
    t0 = time.perf_counter()
    results: list[str] = []
    for blk in blocks:
        solver = z3.Solver()
        solver.set("timeout", 4000)
        solver.from_string(h + "\n" + blk)
        results.append(str(solver.check()))
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    assert results and all(r == "unsat" for r in results), f"Z3 VC failure: {results}"
    return results, elapsed_ms


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _check_lean4(lean4: str, sv: int) -> None:
    assert "namespace BlindCert" in lean4 and "end BlindCert" in lean4
    assert f"theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0" in lean4
    for raw in lean4.splitlines():
        code = raw.split("--", 1)[0]
        assert "axiom " not in code and "sorry" not in code and "admit" not in code


class Wave45PetriSliceTests(unittest.TestCase):
    def test_sink_slice_seals_20m_survivors_live_z3(self) -> None:
        for pid, init, expected_kept in [
            (12_315_829, [1, 6, 4, 1, 2], [0, 1, 2, 3]),
            (13_015_669, [1, 6, 4, 1, 2], [0, 1, 2, 3, 4]),
        ]:
            res = ba.prove_never(pid, init, 0, limits=L0, lean4=True, smt2=True)
            self.assertIsNotNone(res)
            ax = res["certificate"]["axiom"]
            self.assertIn("SinkProjected", ax)
            self.assertEqual(ax["SinkProjected"]["kept_vars"], expected_kept)
            self.assertIn("ModularEpochReturn", ax["SinkProjected"]["inner"])
            _check_lean4(res["lean4"], 0)
            self.assertIn("namespace Sub", res["lean4"])
            self.assertIn("theorem proj_stepPass", res["lean4"])
            self.assertIn("VC_sink_commutation", res["smt2"])
            if z3 is not None:
                vcs, _ = _check_smt2_z3(res["smt2"])
                self.assertGreaterEqual(len(vcs), 2)

    def test_sink_slice_negative_controls(self) -> None:
        self.assertIsNone(ba.prove_never(12_315_829, [5, 4, 3, 2, 0], 0, limits=L0))
        self.assertIsNone(ba.prove_never(13_015_669, [5, 4, 3, 2, 0], 0, limits=L0))

    def test_qw4_sawtooth_1908943_smt2_under_150ms(self) -> None:
        res = ba.prove_never(1_908_943, [1, 2, 100, 3], 2, limits=L0, lean4=True, smt2=True)
        self.assertIsNotNone(res)
        self.assertIn("EuclideanDivisibility", res["certificate"]["axiom"])
        self.assertIn("(define-fun Phase_0 ", res["smt2"])
        self.assertIn("(define-fun Inv ", res["smt2"])
        _check_lean4(res["lean4"], 2)
        if z3 is not None:
            vcs, elapsed_ms = _check_smt2_z3(res["smt2"])
            self.assertEqual(vcs, ["unsat", "unsat", "unsat"])
            self.assertLess(elapsed_ms, 150.0, f"Z3 took {elapsed_ms:.1f}ms (budget < 150ms)")

    def test_qw3_lower_petri_producer_consumer_and_dimer(self) -> None:
        pc = ba.lower_petri_net(
            [("ProdReady", 100), ("Buffer", 5), ("ConsReady", 100), ("Done", 1)],
            [
                ("Produce", [("ProdReady", 1)], [("Buffer", 1), ("ProdReady", 1)]),
                ("Consume", [("Buffer", 1), ("ConsReady", 1)], [("Done", 1), ("ConsReady", 1)]),
            ],
        )
        pc_pid = int(pc["pid"])
        pc_init = [int(x) for x in pc["initial"]]
        self.assertEqual(len(ba.decode(pc_pid, limits=L0)), pc["ops_count"])
        with ba.Pool() as pool:
            ev = pool.analyze(pc_pid, limits=L0).evaluate(pc_init, 12)
            self.assertEqual(ev.values[pc["place_to_var"]["ProdReady"]], 100)
            self.assertEqual(ev.values[pc["place_to_var"]["Buffer"]], 5)
            self.assertEqual(ev.values[pc["place_to_var"]["Done"]], 13)
        sv_done = pc["place_to_var"]["Done"]
        res_pc = ba.prove_never(pc_pid, pc_init, sv_done, limits=L0, lean4=True, smt2=True)
        self.assertIsNotNone(res_pc)
        _check_lean4(res_pc["lean4"], sv_done)
        _check_smt2_z3(res_pc["smt2"])

        dm = ba.lower_petri_net(
            {"Monomer": 12, "Dimer": 4, "Active": 2},
            [
                {"name": "dimerize", "inputs": [("Monomer", 2)], "outputs": [("Dimer", 1)]},
                {"name": "dissociate", "inputs": [("Dimer", 1)], "outputs": [("Monomer", 2)]},
                {"name": "activate", "inputs": [("Dimer", 1)], "outputs": [("Dimer", 1), ("Active", 1)]},
            ],
        )
        dm_pid = int(dm["pid"])
        dm_init = [int(x) for x in dm["initial"]]
        with ba.Pool() as pool:
            ev = pool.analyze(dm_pid, limits=L0).evaluate(dm_init, 10)
            m = ev.values[dm["place_to_var"]["Monomer"]]
            d = ev.values[dm["place_to_var"]["Dimer"]]
            a = ev.values[dm["place_to_var"]["Active"]]
            self.assertEqual((m, d, a), (12, 4, 12))
            self.assertEqual(m + 2 * d, 20)
        for q in ("Active", "Dimer"):
            sv = dm["place_to_var"][q]
            res_dm = ba.prove_never(dm_pid, dm_init, sv, limits=L0, lean4=True, smt2=True)
            self.assertIsNotNone(res_dm)
            _check_lean4(res_dm["lean4"], sv)
            _check_smt2_z3(res_dm["smt2"])

    def test_qw3_lower_petri_inflow_stoich3_errors_and_backend_parity(self) -> None:
        inf = ba.lower_petri_net([("Out", 2)], [("inflow", [], [("Out", 1)])])
        with ba.Pool() as pool:
            ev = pool.analyze(int(inf["pid"]), limits=L0).evaluate([int(x) for x in inf["initial"]], 5)
            self.assertEqual(ev.values[inf["place_to_var"]["Out"]], 7)

        tri = ba.lower_petri_net([("X", 2), ("Y", 0)], [("trimer", [("X", 3)], [("Y", 1)])])
        with ba.Pool() as pool:
            ev = pool.analyze(int(tri["pid"]), limits=L0).evaluate([int(x) for x in tri["initial"]], 3)
            self.assertEqual(ev.values[tri["place_to_var"]["X"]], 2)
            self.assertEqual(ev.values[tri["place_to_var"]["Y"]], 0)

        with self.assertRaises(ValueError):
            ba.lower_petri_net([], [("T0", [], [])])
        with self.assertRaises(ValueError):
            ba.lower_petri_net([("A", 1)], [("T0", [("Unknown", 1)], [])])

        # Exact PyO3 == ctypes parity check on enzymatic dimer lowering.
        if not _skip_dup_ctypes_parity():
            script = (
                "import json, blind_tipl as ba; "
                "print(json.dumps(ba.lower_petri_net("
                "[('Monomer', 12), ('Dimer', 4), ('Active', 2)], "
                "[('dimerize', [('Monomer', 2)], [('Dimer', 1)]), "
                "('dissociate', [('Dimer', 1)], [('Monomer', 2)]), "
                "('activate', [('Dimer', 1)], [('Dimer', 1), ('Active', 1)])]"
                "), sort_keys=True))"
            )
            outs = []
            for force in ("0", "1"):
                env = dict(os.environ, PYTHONPATH=str(ROOT / "python"), BLIND_FORCE_CTYPES=force)
                p = subprocess.run(
                    [sys.executable, "-B", "-c", script], env=env, capture_output=True, text=True, check=True
                )
                outs.append(json.loads(p.stdout))
            self.assertEqual(outs[0], outs[1])


if __name__ == "__main__":
    unittest.main()
