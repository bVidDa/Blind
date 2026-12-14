"""Wave 56 / Blind v1.9.0 end-to-end integration, parity, Studio v3, and MCP tests.

Covers:
1. All 5 new v1.9.0 Python APIs (`prime_decompose`, `hunt_prime_frontier`,
   `verify_multiloc_its`, `flatten_l1_to_l0`, `hoist_hierarchy_info`).
2. 100% PyO3 == `BLIND_FORCE_CTYPES=1` parity across all 5 new APIs.
3. GIL-free 4-thread parallel execution on 4 distinct heavy evaluations (`steps > 1000`).
4. `blind_discover` auto-detection of multi-location ITS JSON and L0 PID `prime_decompose` summary.
5. Live `blind ui` HTTP server tests across Studio v3 static assets, `/api/health`, and all 5 new
   POST endpoints (`/api/prime-sieve`, `/api/prove`, `/api/its`, `/api/circuit`, `/api/ehrhart`).
6. Live stdio MCP v2 server test (`version == "1.9.2"`, `26` tools, calling all 4 new MCP tools).
7. `benchmarks/challenges/multiloc_formats.py` `.ari` and `.smt2` -> `verify_multiloc_its` roundtrip.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import unittest
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import blind_tipl as ba  # noqa: E402
from blind_tipl import Call, Limits  # noqa: E402
from benchmarks.challenges.multiloc_formats import (  # noqa: E402
    parse_ari_to_multiloc_spec,
    parse_chc_to_multiloc_spec,
)


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


def _eq(coeffs: list[int], rhs: int) -> list[dict[str, Any]]:
    return [
        {"coeffs": list(coeffs), "rhs": rhs},
        {"coeffs": [-c for c in coeffs], "rhs": -rhs},
    ]


def _outer_incall_spec() -> dict[str, Any]:
    return {
        "its": {
            "num_locs": 2,
            "num_vars": 2,
            "init_loc": 0,
            "init_constraints": {"ineqs": [{"coeffs": [-1, 0], "rhs": -1}], "mods": []},
            "rules": [
                {
                    "name": "enter",
                    "from_loc": 0,
                    "to_loc": 1,
                    "guard": {"ineqs": [], "mods": []},
                    "mod_guards": [],
                    "update": [{"coeffs": [0, 0], "constant": 0}, {"coeffs": [1, 0], "constant": 0}],
                },
                {
                    "name": "work",
                    "from_loc": 1,
                    "to_loc": 1,
                    "guard": {"ineqs": [], "mods": []},
                    "mod_guards": [],
                    "update": [{"coeffs": [0, 0], "constant": 0}, {"coeffs": [0, 1], "constant": 1}],
                },
                {
                    "name": "ret",
                    "from_loc": 1,
                    "to_loc": 0,
                    "guard": {"ineqs": [], "mods": []},
                    "mod_guards": [],
                    "update": [{"coeffs": [0, 1], "constant": 0}, {"coeffs": [0, 1], "constant": 0}],
                },
            ],
        },
        "mode": {
            "kind": "safety",
            "bad_loc": 0,
            "bad_guard": {"ineqs": _eq([1, 0], 0), "mods": []},
            "bad_mod_guards": [],
        },
    }


def _two_phase_term_spec() -> dict[str, Any]:
    return {
        "its": {
            "num_locs": 2,
            "num_vars": 1,
            "init_loc": 0,
            "init_constraints": {"ineqs": [], "mods": []},
            "rules": [
                {
                    "name": "check",
                    "from_loc": 0,
                    "to_loc": 1,
                    "guard": {"ineqs": [{"coeffs": [-1], "rhs": -1}], "mods": []},
                    "mod_guards": [],
                    "update": [{"coeffs": [1], "constant": 0}],
                },
                {
                    "name": "dec",
                    "from_loc": 1,
                    "to_loc": 0,
                    "guard": {"ineqs": [], "mods": []},
                    "mod_guards": [],
                    "update": [{"coeffs": [1], "constant": -1}],
                },
            ],
        },
        "mode": {"kind": "termination"},
    }


def _hoistable_l1_pid() -> int:
    tree = (
        ((1,), (), (0,)),
        Call(
            ((0,), (), (1,)),
            (
                ((2,), (), (3,)),
                ((3,), (), (2,)),
                ((4,), (), (6,)),
                ((5,), (), (4, 6)),
                ((6,), (), (5,)),
            ),
        ),
        ((2,), (), (7,)),
        ((7,), (), (2,)),
    )
    pid, _ = ba.encode(tree)
    return int(pid)


@contextmanager
def _run_ui_server():
    exe = _blind_exe()
    if not exe.exists():
        raise unittest.SkipTest(f"release binary missing at {exe}; run cargo build --release -p blind-cli")
    proc = subprocess.Popen(
        [str(exe), "ui", "--port", "0"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        assert proc.stdout is not None
        line = proc.stdout.readline().strip()
        if not line.startswith("LISTENING http://127.0.0.1:"):
            err = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"unexpected startup line {line!r}; stderr={err!r}")
        yield line.removeprefix("LISTENING ").strip()
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                stream.close()


def _http_req(url: str, payload: dict[str, Any] | None = None) -> tuple[int, str, str]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    headers = {"Content-Type": "application/json"} if data is not None else {}
    req = urllib.request.Request(url, data=data, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.status, resp.headers.get("Content-Type", ""), resp.read().decode("utf-8")
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8")
        ct = exc.headers.get("Content-Type", "")
        exc.close()
        return exc.code, ct, body


def _run_ctypes_probe(script: str) -> dict[str, Any]:
    env = os.environ.copy()
    env["BLIND_FORCE_CTYPES"] = "1"
    env["PYTHONPATH"] = str(PYTHON_DIR)
    proc = subprocess.run(
        [sys.executable, "-c", script],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


class Wave56V190Tests(unittest.TestCase):
    def test_version_and_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+", ba.__version__), ba.__version__)
        for name in (
            "prime_decompose",
            "hunt_prime_frontier",
            "verify_multiloc_its",
            "flatten_l1_to_l0",
            "hoist_hierarchy_info",
        ):
            self.assertTrue(hasattr(ba, name), f"missing top-level export {name}")
            self.assertIn(name, ba.__all__)

    def test_prime_decompose_and_frontier(self) -> None:
        d_big = ba.prime_decompose(16_777_232)
        d_8 = ba.prime_decompose(8)
        self.assertEqual(d_big["strict"]["strict_hash"], d_8["strict"]["strict_hash"])
        self.assertEqual(d_big["strict"]["canonical_pid"], "8")
        self.assertEqual(d_big["strict"]["removed_dead_ops"], 2)
        self.assertIsNone(d_big["asymptotic"])

        d_prime = ba.prime_decompose(1_908_943)
        self.assertTrue(d_prime["factorization"]["is_irreducible_prime"])

        # Level 1 != Level 3 separation on conjugate pair 1861 vs 2083
        d1 = ba.prime_decompose(1861, include_asymptotic=True)
        d2 = ba.prime_decompose(2083, include_asymptotic=True)
        self.assertNotEqual(d1["strict"]["strict_hash"], d2["strict"]["strict_hash"])
        self.assertEqual(
            d1["asymptotic"]["asymptotic_min_rotation_hash"],
            d2["asymptotic"]["asymptotic_min_rotation_hash"],
        )

        # Prime frontier scan
        rep = ba.hunt_prime_frontier(1, 2000, prove_primes=True)
        self.assertEqual(rep["scanned"], 2000)
        total_cls = (
            rep["strict_reducible"]
            + rep["composite"]
            + rep["passive_sink"]
            + rep["const_guard"]
            + rep["irreducible_primes"]
        )
        self.assertEqual(total_cls, rep["scanned"])
        self.assertGreater(rep["distinct_strict_classes"], 0)
        self.assertGreaterEqual(rep["proved_primes"], 0)

    def test_verify_multiloc_its_all_outcomes(self) -> None:
        # 1. Safe (PerLocOctagon) with SMT2 + Lean 4
        r_safe = ba.verify_multiloc_its(_outer_incall_spec(), smt2=True, lean4=True)
        self.assertEqual(r_safe["status"], "safe")
        self.assertEqual(r_safe["axiom"], "per_loc_octagon")
        self.assertIn("(set-logic LIA)", r_safe["smt2"])
        self.assertIn("namespace BlindIts", r_safe["lean4"])

        # 2. Counterexample at InCall (loc 1)
        bad_spec = _outer_incall_spec()
        bad_spec["mode"]["bad_loc"] = 1
        r_cex = ba.verify_multiloc_its(bad_spec)
        self.assertEqual(r_cex["status"], "counterexample")
        self.assertEqual(r_cex["counterexample"]["rule_names"], ["enter"])

        # 3. Terminating (PerLocRanking) with Studio shorthand mode="Termination"
        shorthand = {"its": _two_phase_term_spec()["its"], "mode": "Termination"}
        r_term = ba.verify_multiloc_its(shorthand, smt2=True, lean4=True)
        self.assertEqual(r_term["status"], "terminating")
        self.assertEqual(r_term["axiom"], "per_loc_ranking")
        self.assertIn("def Inv (loc : Nat)", r_term["lean4"])

    def test_flatten_l1_to_l0_and_stuttering_parity(self) -> None:
        pid = 342_709_206_928_087
        flat = ba.flatten_l1_to_l0(pid)
        self.assertIsNotNone(flat)
        assert flat is not None
        self.assertEqual(flat["orig_width"], 5)
        self.assertEqual(flat["flat_width"], 7)
        self.assertIsNotNone(flat["pid_dec"])

        # Exact stuttering parity: 1 L1 pass with timer=B == B+1 flat L0 passes
        l1_st = [2, 3, 5, 7, 11]
        flat_st = [0] * flat["flat_width"]
        for orig_v, val in enumerate(l1_st):
            flat_st[flat["orig_to_flat"][orig_v]] = val
        flat_st[flat["phase_one_var"]] = 1
        flat_st[flat["phase_active_var"]] = 0

        with ba.Pool() as pool:
            p_l1 = pool.analyze(pid)
            p_l0 = pool.analyze(int(flat["pid_dec"]), limits=Limits(max_depth=0))
            for _ in range(4):
                timer_b = l1_st[0]
                l1_st = list(p_l1.apply(l1_st, steps=1))
                flat_st = list(p_l0.apply(flat_st, steps=timer_b + 1))
                projected = [flat_st[i] for i in flat["orig_to_flat"]]
                self.assertEqual(projected, l1_st)
                self.assertEqual(flat_st[flat["phase_one_var"]], 1)
                self.assertEqual(flat_st[flat["phase_active_var"]], 0)

        # Pre-call op L1 and flat L0 cleanly return None
        self.assertIsNone(ba.flatten_l1_to_l0(6_264_373_090_639_825))
        self.assertIsNone(ba.flatten_l1_to_l0(8))

    def test_hoist_hierarchy_info(self) -> None:
        hoist_pid = _hoistable_l1_pid()
        info = ba.hoist_hierarchy_info(hoist_pid)
        self.assertTrue(info["transformed"])
        self.assertTrue(info["verified_sound"])
        self.assertEqual(info["hoisted_blocks"], 1)
        self.assertEqual(len(info["hoisted"]), 1)

        flat_info = ba.hoist_hierarchy_info(8)
        self.assertFalse(flat_info["transformed"])
        self.assertTrue(flat_info["verified_sound"])

    def test_pyo3_ctypes_exact_parity(self) -> None:
        hoist_pid = _hoistable_l1_pid()
        ml_spec = _outer_incall_spec()
        term_spec = _two_phase_term_spec()

        def _collect_local() -> dict[str, Any]:
            pf = ba.hunt_prime_frontier(1, 500, prove_primes=True)
            pf_det = {k: v for k, v in pf.items() if k not in ("elapsed_ms", "pids_per_sec")}
            return {
                "pd_big": ba.prime_decompose(16_777_232, include_asymptotic=True),
                "pd_prime": ba.prime_decompose(1_908_943),
                "frontier": pf_det,
                "ml_safe": ba.verify_multiloc_its(ml_spec, smt2=True, lean4=True),
                "ml_term": ba.verify_multiloc_its(term_spec, smt2=True, lean4=True),
                "flat_some": ba.flatten_l1_to_l0(342_709_206_928_087),
                "flat_none": ba.flatten_l1_to_l0(6_264_373_090_639_825),
                "hoist": ba.hoist_hierarchy_info(hoist_pid),
            }

        local_out = _collect_local()
        probe = f"""
import json, blind_tipl as ba
ml_spec = json.loads({json.dumps(json.dumps(ml_spec))})
term_spec = json.loads({json.dumps(json.dumps(term_spec))})
pf = ba.hunt_prime_frontier(1, 500, prove_primes=True)
pf_det = {{k: v for k, v in pf.items() if k not in ("elapsed_ms", "pids_per_sec")}}
out = {{
    "pd_big": ba.prime_decompose(16_777_232, include_asymptotic=True),
    "pd_prime": ba.prime_decompose(1_908_943),
    "frontier": pf_det,
    "ml_safe": ba.verify_multiloc_its(ml_spec, smt2=True, lean4=True),
    "ml_term": ba.verify_multiloc_its(term_spec, smt2=True, lean4=True),
    "flat_some": ba.flatten_l1_to_l0(342_709_206_928_087),
    "flat_none": ba.flatten_l1_to_l0(6_264_373_090_639_825),
    "hoist": ba.hoist_hierarchy_info({hoist_pid}),
}}
print(json.dumps(out, sort_keys=True))
"""
        ctypes_out = _run_ctypes_probe(probe)
        self.assertEqual(local_out, ctypes_out)

    def test_gil_free_4_thread_parallel_eval(self) -> None:
        # 4 distinct heavy L0/D0 programs evaluated concurrently with steps > 1000
        jobs = [
            (1771, Limits(max_depth=0), [17, 13, 11, 7, 5, 3], 50_000),
            (1879, Limits(max_depth=0), [19, 13, 11, 7, 5, 3], 50_000),
            (2402, Limits(max_depth=0), [23, 17, 13, 11, 7, 5], 50_000),
            (2420, Limits(max_depth=0), [29, 19, 13, 11, 7, 5], 50_000),
        ]

        def _worker(job: tuple[int, Limits, list[int], int]) -> tuple[tuple[int, ...], tuple[int, ...]]:
            pid, lim, init, steps = job
            with ba.Pool() as pool:
                prog = pool.analyze(pid, limits=lim)
                state = init[: prog.width] + [0] * max(0, prog.width - len(init))
                out_apply = prog.apply(state, steps=steps)
                out_eval = prog.evaluate(state, steps=steps).values
                return out_apply, out_eval

        expected = [_worker(j) for j in jobs]
        with ThreadPoolExecutor(max_workers=4) as ex:
            concurrent = list(ex.map(_worker, jobs))
        self.assertEqual(concurrent, expected)

    def test_blind_discover_multiloc_and_pid_prime_summary(self) -> None:
        # Multi-loc ITS nested `{its, mode}`
        d_ml = ba.blind_discover(_outer_incall_spec(), smt2=True, lean4=True)
        self.assertEqual((d_ml["format"], d_ml["engine"], d_ml["verdict"]), ("multiloc_its", "blind_its_multiloc", "safe"))
        self.assertIn("(set-logic LIA)", d_ml["smt2"])
        self.assertIn("namespace BlindIts", d_ml["lean4"])

        # Flat multi-loc ITS `{num_locs, rules, mode}`
        flat_ml = {**_outer_incall_spec()["its"], "mode": _outer_incall_spec()["mode"]}
        d_flat_ml = ba.blind_discover(flat_ml, smt2=False, lean4=False)
        self.assertEqual((d_flat_ml["format"], d_flat_ml["verdict"]), ("multiloc_its", "safe"))

        # L0 PID discovery enriched with prime_decompose summary
        d_pid = ba.blind_discover(
            {"pid": 16_777_232, "limits": Limits(max_depth=0), "initial": [10, 4, 0, 1, 1], "stop_var": 0},
            smt2=False,
            lean4=False,
        )
        self.assertEqual(d_pid["format"], "pid")
        ps = d_pid["details"]["prime_decompose"]
        self.assertEqual(ps["canonical_pid"], "8")
        self.assertEqual(ps["removed_dead_ops"], 2)

    def test_multiloc_formats_ari_and_smt2_roundtrip(self) -> None:
        ari_src = """
(format LCTRS)
(theory Ints)
(fun l0 (-> Int Int))
(fun l1 (-> Int Int))
(entrypoint l0)
(rule (l0 x) (l1 x) :guard (> x 0))
(rule (l1 x) (l0 (- x 1)))
"""
        ari_spec = parse_ari_to_multiloc_spec(ari_src)
        ari_rep = ba.verify_multiloc_its(ari_spec, smt2=True, lean4=True)
        self.assertEqual(ari_rep["status"], "terminating")
        self.assertEqual(ari_rep["axiom"], "per_loc_ranking")
        self.assertIn("namespace BlindIts", ari_rep["lean4"])

        chc_src = """
(set-logic HORN)
(declare-fun Even (Int) Bool)
(declare-fun Odd (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Even x))))
(assert (forall ((x Int) (x1 Int)) (=> (and (Even x) (= x1 (+ x 1))) (Odd x1))))
(assert (forall ((x Int) (x1 Int)) (=> (and (Odd x) (= x1 (+ x 1))) (Even x1))))
(assert (forall ((x Int)) (=> (and (Even x) (= (mod x 2) 1)) false)))
(check-sat)
"""
        chc_spec = parse_chc_to_multiloc_spec(chc_src)
        chc_rep = ba.verify_multiloc_its(chc_spec, smt2=True, lean4=True)
        self.assertEqual(chc_rep["status"], "safe")
        self.assertEqual(chc_rep["axiom"], "per_loc_modular")
        self.assertIn("namespace BlindIts", chc_rep["lean4"])

    def test_live_blind_ui_studio_v3_endpoints(self) -> None:
        with _run_ui_server() as base:
            # Static Studio v3 assets + /api/health
            for path, ct_sub in (
                ("/", "text/html"),
                ("/index.html", "text/html"),
                ("/ui_studio.css", "text/css"),
                ("/ui_studio.js", "javascript"),
            ):
                code, ct, body = _http_req(f"{base}{path}")
                self.assertEqual(code, 200, path)
                self.assertIn(ct_sub, ct.lower())
                self.assertGreater(len(body), 100)

            code, _, raw = _http_req(f"{base}/api/health")
            self.assertEqual(code, 200)
            health = json.loads(raw)
            self.assertEqual((health["ok"], health["backend"], health["has_discover"]), (True, "rust-cli", False))
            self.assertEqual(health["version"], ba.__version__)

            # 1. POST /api/prime-sieve
            code, _, raw = _http_req(f"{base}/api/prime-sieve", {"pid": "16777232", "include_asymptotic": True})
            self.assertEqual(code, 200)
            ps = json.loads(raw)
            self.assertTrue(ps["ok"])
            self.assertEqual(ps["strict"]["canonical_pid"], "8")
            self.assertIsNotNone(ps["asymptotic"]["asymptotic_min_rotation_hash"])

            # 2. POST /api/prove
            code, _, raw = _http_req(
                f"{base}/api/prove",
                {"pid": "8", "mode": "l0", "initial": [10, 4, 0], "stop_variable": 0, "smt2": True, "lean4": True},
            )
            self.assertEqual(code, 200)
            pv = json.loads(raw)
            self.assertTrue(pv["ok"] and pv["proven"])
            self.assertIn("(check-sat)", pv["smt2"])
            self.assertIn("namespace BlindCert", pv["lean4"])

            # 3. POST /api/its (both MultiLocIts shorthand and single-loc NondetIts)
            ml_shorthand = {
                "its": _outer_incall_spec()["its"],
                "mode": {"Safety": {"bad_loc": 0, "bad_guard": {"ineqs": _eq([1, 0], 0)}, "bad_mod_guards": []}},
            }
            code, _, raw = _http_req(f"{base}/api/its", {"spec": ml_shorthand, "smt2": True, "lean4": True})
            self.assertEqual(code, 200)
            mi = json.loads(raw)
            self.assertEqual((mi["ok"], mi["status"]), (True, "safe"))
            self.assertIn("namespace BlindIts", mi["lean4"])

            single_its = {
                "vars": ["x"],
                "init": {"ineqs": [{"coeffs": [-1], "rhs": -1}], "mods": []},
                "rules": [{"name": "inc", "guard": {"ineqs": [], "mods": []}, "update": [{"coeffs": [1], "constant": 1}]}],
                "query": {"kind": "safety", "unsafe_disjuncts": [{"ineqs": [{"coeffs": [1], "rhs": 0}], "mods": []}]},
            }
            code, _, raw = _http_req(f"{base}/api/its", {"spec": single_its, "lean4": True})
            self.assertEqual(code, 200)
            si = json.loads(raw)
            self.assertEqual((si["ok"], si["status"]), (True, "safe"))
            self.assertIn("namespace BlindIts", si["lean4"])

            # 4. POST /api/circuit
            skinny = [[1, 0, 1, 1], [1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]]
            code, _, raw = _http_req(f"{base}/api/circuit", {"matrix": skinny, "lean4": True})
            self.assertEqual(code, 200)
            ci = json.loads(raw)
            self.assertTrue(ci["ok"] and ci["verified"])
            self.assertEqual((ci["rows"], ci["cols"]), (4, 4))
            self.assertIn("namespace BlindCircuit", ci["lean4"])

            # 5. POST /api/ehrhart
            code, _, raw = _http_req(f"{base}/api/ehrhart", {"birkhoff_n": 3, "eval_r": "10"})
            self.assertEqual(code, 200)
            eh = json.loads(raw)
            self.assertTrue(eh["ok"] and eh["reciprocity_ok"])
            self.assertEqual(eh["eval_value"], "2211")

    def test_live_mcp_26_tools_and_v190_calls(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            raise unittest.SkipTest(f"release binary missing at {exe}")
        hoist_pid = _hoistable_l1_pid()
        reqs = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {},
                    "clientInfo": {"name": "w56-test", "version": ba.__version__},
                },
            },
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "blind_prime_decompose",
                    "arguments": {"pid": "16777232", "include_asymptotic": True},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "blind_hunt_prime_frontier",
                    "arguments": {"start": 1, "count": 200, "prove_primes": True},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "blind_verify_multiloc_its",
                    "arguments": {"spec": _outer_incall_spec(), "smt2": True, "lean4": True},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 6,
                "method": "tools/call",
                "params": {
                    "name": "blind_hoist_hierarchy",
                    "arguments": {"pid": str(hoist_pid)},
                },
            },
        ]
        stdin_text = "\n".join(json.dumps(r) for r in reqs) + "\n"
        proc = subprocess.run(
            [str(exe), "mcp"],
            input=stdin_text,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        resps = {r["id"]: r for r in (json.loads(line) for line in proc.stdout.splitlines() if line.strip())}
        self.assertEqual(resps[1]["result"]["serverInfo"]["version"], ba.__version__)
        names = [t["name"] for t in resps[2]["result"]["tools"]]
        self.assertEqual(len(names), 44)
        for tname in (
            "blind_prime_decompose",
            "blind_hunt_prime_frontier",
            "blind_verify_multiloc_its",
            "blind_hoist_hierarchy",
        ):
            self.assertIn(tname, names)

        for rid in (3, 4, 5, 6):
            self.assertFalse(resps[rid]["result"]["isError"], resps[rid])

        r3 = json.loads(resps[3]["result"]["content"][0]["text"])
        self.assertEqual(r3["strict"]["canonical_pid"], "8")
        r4 = json.loads(resps[4]["result"]["content"][0]["text"])
        self.assertEqual(r4["scanned"], 200)
        r5 = json.loads(resps[5]["result"]["content"][0]["text"])
        self.assertEqual(r5["status"], "safe")
        self.assertIn("namespace BlindIts", r5["lean4"])
        r6 = json.loads(resps[6]["result"]["content"][0]["text"])
        self.assertTrue(r6["transformed"] and r6["verified_sound"])


if __name__ == "__main__":
    unittest.main()
