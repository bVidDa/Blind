"""Wave 42 tests: Hierarchical depth>=1 SMT-LIB2 (live z3), parametric Lean 4,
Comparator-style Spec/Proof split, PyO3/ctypes parity, and MCP depth>=1 wiring."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Call, Limits, prove_never

REPO_ROOT = Path(__file__).resolve().parents[1]


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


def _remap_init(order: dict[int, int], orig: list[int]) -> list[int]:
    out = [0] * len(order)
    for orig_v, canon_v in order.items():
        out[canon_v] = orig[orig_v]
    return out


def _check_z3_all_unsat(smt2: str) -> tuple[str, list[str]]:
    import z3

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
    s_hdr = z3.Solver()
    s_hdr.set("timeout", 3000)
    s_hdr.from_string(h)
    hdr_status = str(s_hdr.check())
    vc_statuses: list[str] = []
    for blk in blocks:
        sv = z3.Solver()
        sv.set("timeout", 3000)
        sv.from_string(h + "\n" + blk)
        vc_statuses.append(str(sv.check()))
    return hdr_status, vc_statuses


class Wave42FormalV2Tests(unittest.TestCase):
    def test_backwards_compatible_default_dict_keys(self) -> None:
        res = prove_never(2, [10, 4], 0, limits=Limits(max_depth=0), lean4=True, smt2=True)
        self.assertIsNotNone(res)
        assert res is not None
        self.assertEqual(set(res.keys()), {"certificate", "lean4", "smt2"})
        self.assertIn("theorem never_zero", res["lean4"])
        self.assertIn("(set-logic LIA)", res["smt2"])

    def test_hierarchical_depth1_smt2_live_z3_all_axioms(self) -> None:
        # 1. PID 7,900,273 (canonical depth=1 MOD, PeriodicOrbit)
        res_mod = prove_never(7_900_273, [2, 1, 3, 7], 2, lean4=True, smt2=True)
        self.assertIsNotNone(res_mod)
        assert res_mod is not None
        self.assertIsInstance(res_mod["smt2"], str)
        hdr_st, vcs = _check_z3_all_unsat(res_mod["smt2"])
        self.assertEqual((hdr_st, vcs), ("sat", ["unsat", "unsat", "unsat"]))

        # 2. depth=1 NoReachableConsumer with dead CALL consuming stop_var
        nodes_nrc = (
            Call(((0,), (), (1,)), (((3,), (), (4,)),)),
            Call(((5,), (6,), ()), (((4,), (), ()),)),
        )
        pid_nrc, ord_nrc = ba.encode(nodes_nrc)
        init_nrc = _remap_init(ord_nrc, [2, 0, 1, 3, 5, 0, 1])
        sv_nrc = ord_nrc[4]
        res_nrc = prove_never(pid_nrc, init_nrc, sv_nrc, smt2=True)
        self.assertIsNotNone(res_nrc)
        assert res_nrc is not None
        self.assertEqual(res_nrc["certificate"]["axiom"], "NoReachableConsumer")
        hdr_st, vcs = _check_z3_all_unsat(res_nrc["smt2"])
        self.assertEqual((hdr_st, vcs), ("sat", ["unsat", "unsat", "unsat"]))

        # 3. depth=1 RecurrentGuardLock (prefix_steps=1, growing non-periodic)
        nodes_lock = (
            Call(((0,), (5,), ()), (((4, 6), (), (7,)),)),
            ((1,), (), (2, 3)),
            ((2,), (), (1,)),
            ((3,), (), (1,)),
        )
        pid_lock, ord_lock = ba.encode(nodes_lock)
        init_lock = _remap_init(ord_lock, [1, 1, 0, 0, 10, 1, 2, 0])
        sv_lock = ord_lock[4]
        res_lock = prove_never(pid_lock, init_lock, sv_lock, smt2=True)
        self.assertIsNotNone(res_lock)
        assert res_lock is not None
        self.assertIn("RecurrentGuardLock", res_lock["certificate"]["axiom"])
        hdr_st, vcs = _check_z3_all_unsat(res_lock["smt2"])
        self.assertEqual((hdr_st, vcs), ("sat", ["unsat", "unsat", "unsat"]))

        # 4. depth=1 period-2 CALL oscillator
        nodes_osc = (
            Call(((0,), (), (1,)), (((2,), (), (3,)), ((4,), (), (2,)), ((3,), (), (4,)))),
            ((1,), (), (0,)),
        )
        pid_osc, ord_osc = ba.encode(nodes_osc)
        init_osc = _remap_init(ord_osc, [1, 0, 5, 0, 7])
        sv_osc = ord_osc[2]
        res_osc = prove_never(pid_osc, init_osc, sv_osc, smt2=True)
        self.assertIsNotNone(res_osc)
        assert res_osc is not None
        self.assertIn("PeriodicOrbit", res_osc["certificate"]["axiom"])
        hdr_st, vcs = _check_z3_all_unsat(res_osc["smt2"])
        self.assertEqual((hdr_st, vcs), ("sat", ["unsat", "unsat", "unsat"]))

    def test_parametric_and_split_spec_lean4_export(self) -> None:
        # FarkasDual PID 2
        res_f = prove_never(
            2, [10, 4], 0, limits=Limits(max_depth=0), lean4=True, parametric=True, split_spec=True
        )
        self.assertIsNotNone(res_f)
        assert res_f is not None
        self.assertTrue(res_f["parametric"])
        self.assertIn("def Precondition (s : State) : Prop :=", res_f["lean4"])
        self.assertIn("theorem init_satisfies_precondition", res_f["lean4"])
        self.assertIn("theorem never_zero_parametric", res_f["lean4"])
        self.assertIn("namespace BlindSpec", res_f["lean4_spec"])
        self.assertIn("def TargetProp : Prop :=", res_f["lean4_spec"])
        self.assertNotIn("theorem ", res_f["lean4_spec"])
        self.assertNotIn(":= by", res_f["lean4_spec"])
        self.assertIn("namespace BlindProof", res_f["lean4_proof"])
        self.assertIn("theorem target_holds : TargetProp :=", res_f["lean4_proof"])

        # OctagonInvariant PID 2761
        res_o = prove_never(
            2761,
            [10, 2, 2],
            0,
            limits=Limits(max_depth=0),
            lean4=True,
            parametric=True,
            split_spec=True,
        )
        self.assertIsNotNone(res_o)
        assert res_o is not None
        self.assertTrue(res_o["parametric"])
        self.assertIn("theorem never_zero_parametric", res_o["lean4"])

        # PassLinearInvariant PID 397687403363392 (2*x0 - x1 >= 50000)
        tree_pl = (
            ((0, 2), (1,), (3,)),
            ((3,), (), (2,)),
            ((1, 2), (), (3,)),
            ((3,), (), (2,)),
            ((1, 2), (), (3,)),
            ((3,), (), (2,)),
        )
        pid_pl, ord_pl = ba.encode(tree_pl, limits=Limits(max_depth=0))
        init_pl = _remap_init(ord_pl, [100_000, 150_000, 1, 0])
        sv_pl = ord_pl[0]
        res_pl = prove_never(
            pid_pl,
            init_pl,
            sv_pl,
            limits=Limits(max_depth=0),
            lean4=True,
            parametric=True,
            split_spec=True,
        )
        self.assertIsNotNone(res_pl)
        assert res_pl is not None
        self.assertTrue(res_pl["parametric"])
        self.assertIn("theorem never_zero_parametric", res_pl["lean4"])
        self.assertIn("namespace BlindSpec", res_pl["lean4_spec"])

        # Hierarchical PID 7900273: parametric falls back cleanly (parametric=False), split_spec works!
        res_h = prove_never(7_900_273, [2, 1, 3, 7], 2, lean4=True, parametric=True, split_spec=True)
        self.assertIsNotNone(res_h)
        assert res_h is not None
        self.assertFalse(res_h["parametric"])
        self.assertIn("def runCall_0", res_h["lean4_spec"])
        self.assertNotIn("theorem ", res_h["lean4_spec"])
        self.assertIn("theorem target_holds : TargetProp :=", res_h["lean4_proof"])

    def test_pyo3_and_ctypes_exact_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        script = r"""
import json, blind_tipl as ba
out = {
    "default": ba.prove_never(2, [10, 4], 0, limits=ba.Limits(max_depth=0), lean4=True, smt2=True),
    "param_split": ba.prove_never(2, [10, 4], 0, limits=ba.Limits(max_depth=0), lean4=True, smt2=True, parametric=True, split_spec=True),
    "hier": ba.prove_never(7900273, [2, 1, 3, 7], 2, lean4=True, smt2=True, parametric=True, split_spec=True),
}
print(json.dumps(out, sort_keys=True))
"""
        env_base = dict(os.environ, PYTHONPATH=str(REPO_ROOT / "python"))
        env_base.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", script],
            env=env_base,
            text=True,
            capture_output=True,
            check=True,
        )
        env_ct = dict(env_base, BLIND_FORCE_CTYPES="1")
        p_ct = subprocess.run(
            [sys.executable, "-B", "-c", script],
            env=env_ct,
            text=True,
            capture_output=True,
            check=True,
        )
        self.assertEqual(p_pyo3.stdout, p_ct.stdout)

    def test_mcp_depth1_prove_never_and_export_formal(self) -> None:
        exe = _blind_exe()
        if not exe.is_file():
            self.skipTest(f"release binary not found at {exe}")
        reqs = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "blind_prove_never",
                    "arguments": {
                        "pid": "7900273",
                        "input": ["2", "1", "3", "7"],
                        "stop_variable": 2,
                        "lean4": True,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_export_formal",
                    "arguments": {
                        "pid": "7900273",
                        "input": ["2", "1", "3", "7"],
                        "stop": 2,
                        "format": "both",
                        "split_spec": True,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_export_formal",
                    "arguments": {
                        "pid": "2",
                        "l0": True,
                        "input": ["10", "4"],
                        "stop": 0,
                        "format": "both",
                        "parametric": True,
                        "split_spec": True,
                    },
                },
            },
        ]
        stdin_text = "\n".join(json.dumps(r) for r in reqs) + "\n"
        proc = subprocess.run(
            [str(exe), "mcp"],
            input=stdin_text,
            text=True,
            capture_output=True,
            check=True,
            timeout=30,
        )
        lines = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
        self.assertEqual(len(lines), 4)

        p2 = json.loads(lines[1]["result"]["content"][0]["text"])
        self.assertTrue(p2["proven"])
        self.assertIn("def runCall_0", p2["lean4"])

        p3 = json.loads(lines[2]["result"]["content"][0]["text"])
        self.assertTrue(p3["verified"])
        self.assertIsNone(p3["smt2_note"])
        hdr_st, vcs = _check_z3_all_unsat(p3["smt2"])
        self.assertEqual((hdr_st, vcs), ("sat", ["unsat", "unsat", "unsat"]))
        self.assertIn("namespace BlindSpec", p3["lean4_spec"])
        self.assertIn("namespace BlindProof", p3["lean4_proof"])

        p4 = json.loads(lines[3]["result"]["content"][0]["text"])
        self.assertTrue(p4["verified"])
        self.assertTrue(p4["parametric"])
        self.assertTrue(p4["has_non_vacuity_witness"])
        self.assertIn("theorem never_zero_parametric", p4["lean4"])
        self.assertIn("def TargetProp : Prop :=", p4["lean4_spec"])


if __name__ == "__main__":
    unittest.main()
