"""Wave 46 tests: NondetIts verification, PyO3 == ctypes parity, MCP, live Z3 & Lean 4."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import z3

import blind_tipl

REPO_ROOT = Path(__file__).resolve().parents[1]


def _eq(coeffs: list[int], rhs: int) -> list[dict]:
    return [
        {"coeffs": list(coeffs), "rhs": rhs},
        {"coeffs": [-c for c in coeffs], "rhs": -rhs},
    ]


def gap1_nondet_branch(point_init: bool = False) -> dict:
    if point_init:
        init_ineqs = _eq([1, 0], 10) + _eq([0, 1], 10)
    else:
        init_ineqs = [{"coeffs": [-1, 0], "rhs": 0}, {"coeffs": [0, -1], "rhs": 0}]
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": init_ineqs, "mods": []},
        "rules": [
            {
                "name": "r1_dec_x",
                "guard": {"ineqs": [{"coeffs": [-1, 0], "rhs": -1}], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": -1},
                    {"coeffs": [0, 1], "constant": 1},
                ],
            },
            {
                "name": "r2_dec_y",
                "guard": {"ineqs": [{"coeffs": [0, -1], "rhs": -1}], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 1},
                    {"coeffs": [0, 1], "constant": -2},
                ],
            },
        ],
        "query": {"kind": "termination"},
    }


def gap2_negative_diff_map() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": [], "mods": []},
        "rules": [
            {
                "name": "sub_y",
                "guard": {
                    "ineqs": [
                        {"coeffs": [-1, 0], "rhs": -1},
                        {"coeffs": [0, -1], "rhs": -1},
                    ],
                    "mods": [],
                },
                "update": [
                    {"coeffs": [1, -1], "constant": 0},
                    {"coeffs": [0, 1], "constant": 0},
                ],
            }
        ],
        "query": {"kind": "termination"},
    }


def gap3_mod_parity() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": [], "mods": []},
        "rules": [
            {
                "name": "collatz_odd",
                "guard": {
                    "ineqs": [{"coeffs": [-1, 0], "rhs": -2}],
                    "mods": [{"coeffs": [1, 0], "modulus": 2, "residue": 1}],
                },
                "update": [
                    {"coeffs": [3, 0], "constant": 1},
                    {"coeffs": [0, 1], "constant": 1},
                ],
            }
        ],
        "query": {"kind": "termination"},
    }


def gap4_multi_branch_hyperplane() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
        "rules": [
            {
                "name": "step1",
                "guard": {"ineqs": [], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 1},
                    {"coeffs": [0, 1], "constant": 2},
                ],
            },
            {
                "name": "step2",
                "guard": {"ineqs": [], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 2},
                    {"coeffs": [0, 1], "constant": 4},
                ],
            },
        ],
        "query": {
            "kind": "safety",
            "unsafe_disjuncts": [
                {"ineqs": [{"coeffs": [2, -1], "rhs": -1}], "mods": []},
                {"ineqs": [{"coeffs": [-2, 1], "rhs": -1}], "mods": []},
            ],
        },
    }


def gap5_divmod_query() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": _eq([1, 0], 1) + _eq([0, 1], 0), "mods": []},
        "rules": [
            {
                "name": "shift36",
                "guard": {"ineqs": [], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 3},
                    {"coeffs": [0, 1], "constant": 6},
                ],
            }
        ],
        "query": {
            "kind": "safety",
            "unsafe_disjuncts": [
                {
                    "ineqs": [],
                    "mods": [{"coeffs": [1, 1], "modulus": 3, "residue": 0}],
                }
            ],
        },
    }


def octagon_safe_spec() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
        "rules": [
            {
                "name": "inc_both",
                "guard": {"ineqs": [{"coeffs": [1, 0], "rhs": 9}], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 1},
                    {"coeffs": [0, 1], "constant": 1},
                ],
            },
            {
                "name": "dec_both",
                "guard": {"ineqs": [{"coeffs": [0, -1], "rhs": -1}], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": -1},
                    {"coeffs": [0, 1], "constant": -1},
                ],
            },
        ],
        "query": {
            "kind": "safety",
            "unsafe_disjuncts": [
                {"ineqs": [{"coeffs": [-1, 0], "rhs": -11}], "mods": []},
                {"ineqs": [{"coeffs": [-1, 1], "rhs": -1}], "mods": []},
            ],
        },
    }


def buggy_unsafe_spec() -> dict:
    return {
        "vars": ["x", "y"],
        "init": {"ineqs": _eq([1, 0], 0) + _eq([0, 1], 0), "mods": []},
        "rules": [
            {
                "name": "bad_drift",
                "guard": {"ineqs": [], "mods": []},
                "update": [
                    {"coeffs": [1, 0], "constant": 1},
                    {"coeffs": [0, 1], "constant": 3},
                ],
            }
        ],
        "query": {
            "kind": "safety",
            "unsafe_disjuncts": [{"ineqs": [{"coeffs": [2, -1], "rhs": -1}], "mods": []}],
        },
    }


def nonterm_inc_spec() -> dict:
    return {
        "vars": ["x"],
        "init": {"ineqs": [{"coeffs": [-1], "rhs": 0}], "mods": []},
        "rules": [
            {
                "name": "inc",
                "guard": {"ineqs": [{"coeffs": [-1], "rhs": 0}], "mods": []},
                "update": [{"coeffs": [1], "constant": 1}],
            }
        ],
        "query": {"kind": "termination"},
    }


def check_smt2_all_unsat(smt2_src: str) -> int:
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
        else:
            if not st.startswith("(set-logic"):
                preamble.append(ln)
    assert len(blocks) >= 1
    pre_str = "\n".join(preamble)
    for idx, blk in enumerate(blocks):
        slv = z3.Solver()
        slv.from_string(pre_str + "\n" + blk + "\n")
        res = slv.check()
        assert res == z3.unsat, f"VC {idx} returned {res}"
    return len(blocks)


def _find_lean_executable() -> str:
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    cand = Path.home() / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return str(cand) if cand.is_file() else "lean"


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _audit_lean4_static(lean_src: str) -> None:
    assert "sorry" not in lean_src
    assert "axiom " not in lean_src


def check_lean4_live(lean_src: str) -> None:
    _audit_lean4_static(lean_src)
    proc = subprocess.run(
        [_find_lean_executable(), "--stdin"],
        input=lean_src,
        capture_output=True,
        encoding="utf-8",
        check=False,
    )
    assert proc.returncode == 0, (
        f"lean exited {proc.returncode}\n"
        f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}\n{lean_src}"
    )


class Wave46ItsTests(unittest.TestCase):
    def test_five_mandatory_gaps_and_octagon_with_live_z3_and_lean4(self) -> None:
        cases = [
            ("gap1_ge0", gap1_nondet_branch(False), "terminating", "ranking_termination"),
            ("gap1_pt10", gap1_nondet_branch(True), "terminating", "ranking_termination"),
            ("gap2_neg_diff", gap2_negative_diff_map(), "terminating", "ranking_termination"),
            ("gap3_mod_parity", gap3_mod_parity(), "terminating", "finite_step_termination"),
            ("gap4_hyperplane", gap4_multi_branch_hyperplane(), "safe", "farkas_polyhedron"),
            ("gap5_divmod", gap5_divmod_query(), "safe", "modular_invariant"),
            ("octagon_safe", octagon_safe_spec(), "safe", None),
        ]
        lean_sources: list[str] = []
        for label, spec, expected_status, expected_engine in cases:
            with self.subTest(case=label):
                rep = blind_tipl.verify_its(spec, smt2=True, lean4=True)
                self.assertEqual(rep["status"], expected_status)
                self.assertIsNotNone(rep["certificate"])
                if expected_engine is not None:
                    self.assertEqual(rep["certificate"]["engine"], expected_engine)
                self.assertIsNotNone(rep["smt2"])
                self.assertIsNotNone(rep["lean4"])
                vc_count = check_smt2_all_unsat(rep["smt2"])
                self.assertGreaterEqual(vc_count, 2)
                _audit_lean4_static(rep["lean4"])
                lean_sources.append(rep["lean4"])

                # JSON string input must produce identical output to dict input.
                rep_str = blind_tipl.verify_its(json.dumps(spec), smt2=True, lean4=True)
                self.assertEqual(rep, rep_str)

        if not _skip_dup_ctypes_parity():
            with ThreadPoolExecutor(max_workers=4) as pool:
                list(pool.map(check_lean4_live, lean_sources))

    def test_adversarial_negative_controls_and_validation(self) -> None:
        rep_bug = blind_tipl.verify_its(buggy_unsafe_spec(), smt2=True, lean4=True)
        self.assertEqual(rep_bug["status"], "counterexample")
        self.assertIsNone(rep_bug["certificate"])
        self.assertIsNone(rep_bug["smt2"])
        self.assertIsNone(rep_bug["lean4"])
        self.assertEqual(rep_bug["counterexample"]["initial_state"], [0, 0])
        self.assertEqual(rep_bug["counterexample"]["steps"][0]["state"], [1, 3])

        rep_nt = blind_tipl.verify_its(nonterm_inc_spec(), smt2=True, lean4=True)
        self.assertNotEqual(rep_nt["status"], "terminating")
        self.assertIsNone(rep_nt["certificate"])

        with self.assertRaises(TypeError):
            blind_tipl.verify_its(123)  # type: ignore[arg-type]

        with self.assertRaises(ValueError):
            blind_tipl.verify_its({"vars": [], "rules": [], "query": {"kind": "termination"}})

    def test_pyo3_and_ctypes_exact_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        specs = [
            gap1_nondet_branch(False),
            gap1_nondet_branch(True),
            gap2_negative_diff_map(),
            gap3_mod_parity(),
            gap4_multi_branch_hyperplane(),
            gap5_divmod_query(),
            octagon_safe_spec(),
            buggy_unsafe_spec(),
            nonterm_inc_spec(),
        ]
        probe_code = (
            "import json, sys, blind_tipl\n"
            "specs = json.loads(sys.stdin.read())\n"
            "out = [blind_tipl.verify_its(s, smt2=True, lean4=True) for s in specs]\n"
            "print(json.dumps(out, sort_keys=True))\n"
        )
        env_base = os.environ.copy()
        env_base["PYTHONPATH"] = str(REPO_ROOT / "python")

        env_pyo3 = env_base.copy()
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", probe_code],
            input=json.dumps(specs),
            capture_output=True,
            text=True,
            env=env_pyo3,
            check=True,
        )

        env_ctypes = env_base.copy()
        env_ctypes["BLIND_FORCE_CTYPES"] = "1"
        p_ctypes = subprocess.run(
            [sys.executable, "-B", "-c", probe_code],
            input=json.dumps(specs),
            capture_output=True,
            text=True,
            env=env_ctypes,
            check=True,
        )
        self.assertEqual(p_pyo3.stdout, p_ctypes.stdout)

    def test_mcp_blind_verify_its_roundtrip(self) -> None:
        cli_bin = REPO_ROOT / "target" / "release" / "blind.exe"
        if not cli_bin.exists():
            cli_bin = REPO_ROOT / "target" / "release" / "blind"
        if not cli_bin.exists():
            self.skipTest("release blind CLI binary not built")

        reqs = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_verify_its",
                    "arguments": {
                        "spec": gap4_multi_branch_hyperplane(),
                        "smt2": True,
                        "lean4": True,
                    },
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_verify_its",
                    "arguments": {
                        "spec": gap1_nondet_branch(False),
                        "smt2": True,
                        "lean4": True,
                    },
                },
            },
        ]
        proc = subprocess.run(
            [str(cli_bin), "mcp"],
            input="\n".join(json.dumps(r) for r in reqs) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        resps = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
        self.assertEqual(len(resps), 4)
        tool_names = {t["name"] for t in resps[1]["result"]["tools"]}
        self.assertIn("blind_verify_its", tool_names)

        gap4_payload = json.loads(resps[2]["result"]["content"][0]["text"])
        self.assertEqual(gap4_payload["status"], "safe")
        self.assertEqual(gap4_payload["certificate"]["engine"], "farkas_polyhedron")
        check_smt2_all_unsat(gap4_payload["smt2"])
        _audit_lean4_static(gap4_payload["lean4"])

        gap1_payload = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertEqual(gap1_payload["status"], "terminating")
        self.assertEqual(gap1_payload["certificate"]["engine"], "ranking_termination")
        check_smt2_all_unsat(gap1_payload["smt2"])
        _audit_lean4_static(gap1_payload["lean4"])

        if not _skip_dup_ctypes_parity():
            with ThreadPoolExecutor(max_workers=2) as pool:
                list(pool.map(check_lean4_live, [gap4_payload["lean4"], gap1_payload["lean4"]]))


if __name__ == "__main__":
    unittest.main()
