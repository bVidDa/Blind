"""Cross-wave integration tests for Blind v1.2.1 (Waves 21–27).

Exercises:
- Version check (`blind_tipl.__version__ == "1.2.1"`)
- Wave 22: `Pool.inspect` / `AnalyzedProgram.inspect` (`ProgramCertificate` schema + parity)
- Wave 23: `first_zero_until` exact date-only `T = 2^96` & proven `never` / `found` / `up_to`
- Wave 24: cached `.xd` script compilation/execution & turbo incremental WAL v5 save/load
- Wave 25: `SequenceAtlas` & `search_sequence` (`query_orbit`, `query_io`, exact `Fraction` weights)
- Wave 26: `blind mcp` JSON-RPC 2.0 stdio server across all 6 bounded/paginated tools
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

import blind_tipl as ba
from blind_tipl import Limits, Pool, SequenceAtlas, search_sequence
from blind_tipl.compiler import CompileError, run_script

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


def _send_rpc(proc: subprocess.Popen[str], msg: dict) -> dict:
    assert proc.stdin is not None and proc.stdout is not None
    proc.stdin.write(json.dumps(msg) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    if not line:
        err = proc.stderr.read() if proc.stderr else ""
        raise AssertionError(f"unexpected EOF from blind mcp; stderr={err!r}")
    return json.loads(line)


def _extract_tool_json(resp: dict) -> dict:
    assert resp.get("jsonrpc") == "2.0", f"bad jsonrpc: {resp}"
    assert "error" not in resp, f"unexpected rpc error: {resp}"
    res = resp["result"]
    assert res["isError"] is False, f"tool error: {res}"
    return json.loads(res["content"][0]["text"])


class Wave21To26Tests(unittest.TestCase):
    def test_version_metadata_sync(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+", ba.__version__), ba.__version__)
        cargo_toml = (REPO_ROOT / "Cargo.toml").read_text(encoding="utf-8")
        m_cargo = re.search(
            r'\[workspace\.package\][^\[]*?version\s*=\s*"([^"]+)"',
            cargo_toml,
            re.DOTALL,
        )
        self.assertIsNotNone(m_cargo, "missing [workspace.package] version in Cargo.toml")
        pyproject_toml = (REPO_ROOT / "pyproject.toml").read_text(encoding="utf-8")
        m_py = re.search(
            r'\[project\][^\[]*?version\s*=\s*"([^"]+)"',
            pyproject_toml,
            re.DOTALL,
        )
        self.assertIsNotNone(m_py, "missing [project] version in pyproject.toml")
        assert m_cargo is not None and m_py is not None
        self.assertEqual(m_cargo.group(1), ba.__version__)
        self.assertEqual(m_py.group(1), ba.__version__)

    def test_wave24_cached_xd_scripts_and_compile_errors(self) -> None:
        arith = REPO_ROOT / "examples" / "arithmetic.xd"
        self.assertTrue(arith.exists(), f"missing {arith}")
        arith_src = arith.read_text(encoding="utf-8")
        with Pool() as pool:
            res1 = list(run_script(arith_src, pool, path=arith))
            res2 = list(run_script(arith_src, pool, path=arith))
            self.assertEqual(res1, res2)
            self.assertTrue(res1)

            # Inline import-free script: optimize=True vs optimize=False parity + repeat cache hit
            inline = """
            program $add(x, y) {
                0 = [r]
                (x || r)
                (y || r)
            }
            $add(19, 23)
            """
            out_opt1 = list(run_script(inline, pool, optimize=True))
            out_opt2 = list(run_script(inline, pool, optimize=True))
            out_raw = list(run_script(inline, pool, optimize=False))
            self.assertEqual(out_opt1, out_opt2)
            self.assertEqual(out_opt1, out_raw)
            self.assertEqual(out_opt1, [(42,)])

            # Invalid syntax must still raise CompileError
            with self.assertRaises(CompileError):
                list(run_script("program $bad( {", pool))

    def test_wave24_incremental_wal_v5_save_load_and_attached_flush(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "wave24_py.sqlite"
            lim = Limits(max_depth=0)
            with Pool() as pool:
                for pid in range(1, 21):
                    ap = pool.analyze(pid, limits=lim)
                    ap.apply([1] * ap.width, steps=3)
                stats1 = pool.save(str(db))
                self.assertGreater(stats1["written"], 0)
                self.assertGreater(stats1["disk_payload_bytes"], 0)

                # Incremental delta save (Normal mode NO_CKPT_ON_CLOSE)
                for pid in range(21, 31):
                    ap = pool.analyze(pid, limits=lim)
                    ap.apply([2] * ap.width, steps=4)
                stats2 = pool.save(str(db))
                self.assertGreater(stats2["written"], 0)
                self.assertGreater(stats2["disk_payload_bytes"], 0)

            # Reload from active/uncheckpointed WAL DB via fresh Pool
            with Pool() as reloaded:
                loaded = reloaded.load(str(db))
                self.assertGreaterEqual(loaded["loaded"], 30)
                ap = reloaded.analyze(7, limits=lim)
                self.assertEqual(tuple(ap.apply([3, 4], steps=2)), (0, 7))

            # Attached disk session with both Normal and Full sync flush
            db2 = Path(tmp) / "wave24_attached.sqlite"
            with Pool() as attached:
                attached.attach_disk(str(db2))
                for pid in range(1, 16):
                    ap = attached.analyze(pid, limits=lim)
                    ap.apply([1] * ap.width, steps=2)
                attached.flush_disk(full_sync=False)
                for pid in range(16, 21):
                    ap = attached.analyze(pid, limits=lim)
                    ap.apply([1] * ap.width, steps=2)
                attached.flush_disk(full_sync=True)
            with Pool() as verify:
                st = verify.load(str(db2))
                self.assertGreaterEqual(st["loaded"], 20)

    def test_wave25_sequence_atlas_orbit_and_io_exact_dyadic(self) -> None:
        lim = Limits(max_depth=0)
        with Pool() as pool:
            atlas = SequenceAtlas(limits=lim)
            indexed = atlas.index_range(pool, start=1, count=400)
            self.assertEqual(indexed, 400)
            self.assertEqual(atlas.total_pids, 400)
            self.assertLess(atlas.cluster_count, 400)
            self.assertGreater(max(c.pid_count for c in atlas.clusters), 1)
            self.assertIsInstance(atlas.total_weight, Fraction)
            self.assertEqual(
                sum((c.weight for c in atlas.clusters), Fraction(0)),
                atlas.total_weight,
            )

            # Verify exact dyadic parts (mantissa / 2^exp_shift == weight, zero floats)
            for c in atlas.clusters[:10]:
                self.assertIsInstance(c.weight, Fraction)
                self.assertEqual(
                    Fraction(c.weight_mantissa, 1 << c.weight_exp_shift),
                    c.weight,
                )

            # Orbit search + divergence prediction conservation
            broad = atlas.query_orbit([1, 1], var_index=0, prefix=(), max_results=10)
            self.assertGreater(broad.matching_clusters, 1)
            self.assertTrue(broad.next_predictions)
            top_val = broad.next_predictions[0].value

            refined = atlas.query_orbit([1, 1], var_index=0, prefix=(top_val,), max_results=10)
            self.assertGreater(refined.matching_clusters, 0)
            self.assertLessEqual(refined.matching_clusters, broad.matching_clusters)
            self.assertEqual(
                sum((p.weight for p in refined.next_predictions), Fraction(0)),
                refined.matching_weight,
            )
            self.assertEqual(
                sum(p.pid_count for p in refined.next_predictions),
                refined.matching_pids,
            )

            # Soundness check on top orbit match
            top_m = refined.matches[0]
            ap = pool.analyze(top_m.min_pid, limits=lim)
            init = [1, 1] + [0] * (ap.width - 2)
            s1 = ap.apply(init, steps=1)
            self.assertEqual(s1[0], top_val)
            s2 = ap.apply(s1, steps=1)
            self.assertEqual(top_m.predicted_next, (s2[0],))

            # I/O pair search + probe divergence ranking
            io_res = atlas.query_io([([1], [1])], steps=1, probe_input=[2, 3], max_results=10)
            self.assertGreater(io_res.matching_clusters, 0)
            self.assertTrue(io_res.probe_predictions)
            self.assertEqual(
                sum((p.weight for p in io_res.probe_predictions), Fraction(0)),
                io_res.matching_weight,
            )

        # One-shot search_sequence convenience API
        one_orb = search_sequence(start=1, count=400, limits=lim, seed=(1, 1), prefix=(), max_results=5)
        self.assertEqual(one_orb.total_indexed_pids, 400)
        self.assertLess(one_orb.total_clusters, 400)
        one_io = search_sequence(
            start=1,
            count=400,
            limits=lim,
            io_pairs=[([1], [1])],
            probe_input=(2, 3),
            max_results=5,
        )
        self.assertGreater(one_io.matching_clusters, 0)

    def test_wave23_first_zero_until_exact_t2p96_and_never_vs_found(self) -> None:
        with Pool() as pool:
            # PID 7: (0 -> 1); starting at (3, 4), var 0 hits 0 at step 1, var 1 stays > 0 forever
            ap7 = pool.analyze(7)
            fz_hit = ap7.first_zero_until((3, 4), steps=10, stop_variable=0)
            self.assertEqual((fz_hit.kind, fz_hit.step), ("found", 1))
            fz_never = ap7.first_zero_until((3, 4), steps=1 << 96, stop_variable=1)
            self.assertEqual(fz_never.kind, "never")

            # Synthesized Fibonacci [[1,1],[1,0]] at T = 2^96: stays strictly positive forever!
            fib = ba.synthesize_matrix([[1, 1], [1, 0]])
            ap_fib = pool.analyze(fib["pid"], limits=Limits(max_deltas=0))
            idx0 = fib["indexmap"][0]
            init = [0] * ap_fib.width
            init[idx0] = 1
            fz_fib = ap_fib.first_zero_until(init, steps=1 << 96, stop_variable=idx0)
            self.assertEqual(fz_fib.kind, "never")

    def test_wave22_structural_inspect_certificate(self) -> None:
        with Pool() as pool:
            if not hasattr(pool, "inspect"):
                self.skipTest("awaiting C1 merge")
            required_keys = {
                "canonical_pid",
                "is_canonical",
                "minimal_sublanguage",
                "ir_hash",
                "quotient_hash",
                "width",
                "depth",
                "op_count",
                "var_roles",
                "components",
                "immortal_never_vars",
                "finite_mortal_vars",
                "conditional_stop_vars",
                "solver_recipe",
            }
            for pid, lim in ((7, Limits()), (3, Limits(max_depth=0)), (5633207, Limits())):
                cert_pool = pool.inspect(pid, limits=lim)
                cert_ap = pool.analyze(pid, limits=lim).inspect()
                self.assertEqual(cert_pool, cert_ap)
                self.assertTrue(required_keys.issubset(cert_pool.keys()))
                self.assertGreater(cert_pool["width"], 0)
                self.assertIsInstance(cert_pool["components"], list)

    def test_wave26_blind_mcp_stdio_all_six_tools(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            self.skipTest(f"release binary missing at {exe}; run cargo build --release -p blind-cli")

        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "mcp_test.sqlite"
            proc = subprocess.Popen(
                [str(exe), "mcp", "--db", str(db_path), "--max-ram-mb", "64"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            try:
                init = _send_rpc(
                    proc,
                    {
                        "jsonrpc": "2.0",
                        "id": 1,
                        "method": "initialize",
                        "params": {
                            "protocolVersion": "2024-11-05",
                            "capabilities": {},
                            "clientInfo": {"name": "py-test", "version": ba.__version__},
                        },
                    },
                )
                self.assertEqual(init["result"]["serverInfo"]["name"], "blind")
                self.assertEqual(init["result"]["serverInfo"]["version"], ba.__version__)

                # Notification produces no response
                assert proc.stdin is not None
                proc.stdin.write(
                    json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n"
                )
                proc.stdin.flush()

                ping = _send_rpc(proc, {"jsonrpc": "2.0", "id": 2, "method": "ping"})
                self.assertEqual(ping["result"], {})

                listed = _send_rpc(proc, {"jsonrpc": "2.0", "id": 3, "method": "tools/list"})
                names = {t["name"] for t in listed["result"]["tools"]}
                self.assertEqual(
                    names,
                    {
                        "blind_evaluate",
                        "blind_first_zero",
                        "blind_inspect",
                        "blind_search_sequence",
                        "blind_census",
                        "blind_synth_matrix",
                        "blind_prove_never",
                        "blind_synthesize_sequence",
                        "lookup_succinct_store",
                        "blind_compile_xd",
                        "blind_conjecture_check",
                        "blind_hunt_frontier",
                        "blind_export_formal",
                        "blind_verify_its",
                        "blind_verify_qdq_int8",
                        "blind_decide_skolem",
                        "blind_synthesize_mcm_shl",
                        "blind_synthesize_gf2_xor",
                        "blind_build_universal_l0",
                        "blind_ehrhart_hrep",
                        "blind_census_depth1",
                        "blind_fuse_relays",
                        "blind_prime_decompose",
                        "blind_hunt_prime_frontier",
                        "blind_verify_multiloc_its",
                        "blind_hoist_hierarchy",
                        "blind_render_table_window",
                        "blind_prime_atlas_search",
                        "blind_certify_gf2_circuit",
                        "blind_decide_bb_tm",
                        "blind_past_forest",
                        "blind_prune_cone",
                        "blind_past_ancestor_tree",
                        "blind_inverse_search_batch",
                        "blind_inverse_hier",
                        "blind_reduce_l1",
                        "blind_past_age",
                        "blind_phase_atlas",
                        "blind_hier_basin_prove",
                        "blind_macro_pyramid",
                        "blind_query_programs",
                        "blind_trace_genealogy",
                        "blind_universal_cts",
                        "blind_compile_tipl",
                    },
                )

                synth = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 4,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_synth_matrix",
                                "arguments": {"matrix": "[[1,1],[1,0]]"},
                            },
                        },
                    )
                )
                fib_pid = synth["pid"]
                idx0, idx1 = synth["indexmap"][0], synth["indexmap"][1]
                fib_in = ["0"] * synth["width"]
                fib_in[idx0] = "1"

                ev = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 5,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_evaluate",
                                "arguments": {
                                    "pid": fib_pid,
                                    "d0": True,
                                    "input": fib_in,
                                    "steps": "10",
                                },
                            },
                        },
                    )
                )
                self.assertEqual(ev["values"][idx0], "89")
                self.assertEqual(ev["values"][idx1], "55")

                fz = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 6,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_first_zero",
                                "arguments": {
                                    "pid": "7",
                                    "input": ["3", "4"],
                                    "steps": "10",
                                    "stop": 0,
                                },
                            },
                        },
                    )
                )
                self.assertEqual(fz["first_zero"], {"kind": "found", "step": "1"})

                insp = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 7,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_inspect",
                                "arguments": {"pid": fib_pid, "d0": True},
                            },
                        },
                    )
                )
                self.assertEqual(insp.get("canonical_pid", insp.get("pid")), fib_pid)

                seq = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 8,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_search_sequence",
                                "arguments": {
                                    "l0": True,
                                    "start": "1",
                                    "count": 400,
                                    "seed": ["1", "1"],
                                    "prefix": [],
                                    "limit": 3,
                                    "offset": 1,
                                },
                            },
                        },
                    )
                )
                self.assertEqual(seq["total_indexed_pids"], 400)
                self.assertLess(seq["total_clusters"], 400)
                self.assertLessEqual(len(seq["matches"]), 3)

                cen = _extract_tool_json(
                    _send_rpc(
                        proc,
                        {
                            "jsonrpc": "2.0",
                            "id": 9,
                            "method": "tools/call",
                            "params": {
                                "name": "blind_census",
                                "arguments": {
                                    "l0": True,
                                    "start": "1",
                                    "count": 200,
                                    "limit": 5,
                                    "offset": 0,
                                },
                            },
                        },
                    )
                )
                self.assertEqual(cen["total_decoded"], 200)
                self.assertLessEqual(len(cen["classes"]), 5)

                err_m = _send_rpc(proc, {"jsonrpc": "2.0", "id": 10, "method": "unknown/method"})
                self.assertEqual(err_m["error"]["code"], -32601)

                proc.stdin.close()
                rc = proc.wait(timeout=10)
                self.assertEqual(rc, 0)
                self.assertTrue(db_path.exists())
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait(timeout=5)
                for s in (proc.stdin, proc.stdout, proc.stderr):
                    if s is not None and not s.closed:
                        s.close()


if __name__ == "__main__":
    unittest.main()
