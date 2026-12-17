"""Blind v2.4.0 (Waves 73-75) comprehensive test suite & PyO3 == BLIND_FORCE_CTYPES=1 parity."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import blind_tipl as ba  # noqa: E402

FORBIDDEN_LEAN4_TOKENS = (
    "axiom ",
    "\naxiom",
    "sorry",
    "admit",
    "import Mathlib",
    "native_decide",
    "unsafe ",
    "implemented_by",
)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _audit_zero_axiom_lean4(src: str) -> None:
    assert isinstance(src, str) and src.strip()
    for line in src.splitlines():
        code = line.split("--", 1)[0]
        for bad in FORBIDDEN_LEAN4_TOKENS:
            assert bad not in code, f"forbidden Lean 4 token {bad!r} in line: {line!r}"


def _fmt_row_tipl(row: tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]) -> str:
    s, g, t = row
    s_part = "(" + ", ".join(str(v) for v in s) + ")"
    t_part = "(" + ", ".join(str(v) for v in t) + ")"
    if g:
        g_part = "(" + ", ".join(str(v) for v in g) + ")"
        return f"{s_part} | {g_part} -> {t_part}"
    return f"{s_part} -> {t_part}"


def _nodes_to_tipl(nodes: tuple[Any, ...]) -> str:
    lines: list[str] = []
    for node in nodes:
        if isinstance(node, ba.Call):
            s, g, t = node.header
            hdr = "(" + ", ".join(str(v) for v in s) + ")"
            if g:
                hdr += " | (" + ", ".join(str(v) for v in g) + ")"
            if t:
                hdr += " -> (" + ", ".join(str(v) for v in t) + ")"
            body = _nodes_to_tipl(node.body)
            lines.append(f"CALL {hdr} {{ {body} }}")
        else:
            lines.append(_fmt_row_tipl(node))
    return "; ".join(lines)


_PARITY_PROBE_V240 = r"""
import json
import blind_tipl as bt

pyr = bt.render_macro_pyramid(1, 2000, 8, sample_per_tile=32, include_phase_sample=True)
assert isinstance(pyr["elapsed_us"], int) and pyr["elapsed_us"] >= 0
pyr.pop("elapsed_us", None)

qry = bt.query_programs(
    6000,
    2000,
    prime_only=True,
    require_age_tube=True,
    stop_variable=0,
    limit=16,
)
assert isinstance(qry["elapsed_us"], int) and qry["elapsed_us"] >= 0
qry.pop("elapsed_us", None)

qry_mix = bt.query_programs(
    1,
    1000,
    prime_only=True,
    min_width=2,
    max_width=4,
    require_phase_mixed=True,
    limit=16,
)
assert isinstance(qry_mix["elapsed_us"], int) and qry_mix["elapsed_us"] >= 0
qry_mix.pop("elapsed_us", None)

gen_6399 = bt.trace_genealogy(
    6399,
    [3, 10**18, 0],
    stop_variable=0,
    limits="l0",
    past_depth=4,
    max_past_nodes=32,
    future_steps=8,
)
gen_19 = bt.trace_genealogy(
    19,
    [0, 0],
    stop_variable=0,
    limits="canonical",
    past_depth=3,
    max_past_nodes=16,
    future_steps=6,
)

cts_meta = bt.build_universal_cts_l0(lean4=False)
cts_eval = bt.eval_universal_cts_l0(["0", ""], "1", max_steps=50000)

comp_19 = bt.compile_tipl_source("CALL (0) { (1) -> () }", limits="canonical", reduce_l1=True)
comp_l0 = bt.compile_tipl_source("(0, 1) | (2) -> (3)", limits="l0", reduce_l1=False)
call_ray_19 = bt.export_lean4_call_infinite_ray(19, [0, 0])

out = {
    "version": bt.__version__,
    "pyr": pyr,
    "qry": qry,
    "qry_mix": qry_mix,
    "gen_6399": gen_6399,
    "gen_19": gen_19,
    "cts_meta": cts_meta,
    "cts_eval": cts_eval,
    "comp_19": comp_19,
    "comp_l0": comp_l0,
    "call_ray_19": call_ray_19,
}
print(json.dumps(out, sort_keys=True))
"""


class TestBlindV240(unittest.TestCase):
    # ------------------------------------------------------------------
    # Surface exports, version & input validation
    # ------------------------------------------------------------------

    def test_01_version_and_v240_exports(self) -> None:
        self.assertIsNotNone(re.fullmatch(r"\d+\.\d+\.\d+(-?[A-Za-z0-9.]+)?", ba.__version__), ba.__version__)
        expected = (
            "render_macro_pyramid",
            "query_programs",
            "trace_genealogy",
            "build_universal_cts_l0",
            "eval_universal_cts_l0",
            "compile_tipl_source",
            "export_lean4_call_infinite_ray",
        )
        for name in expected:
            self.assertIn(name, ba.__all__)
            self.assertTrue(hasattr(ba, name), f"missing export {name}")

    def test_02_input_validation_errors(self) -> None:
        with self.assertRaises((TypeError, ValueError)):
            ba.render_macro_pyramid(0, 100)
        with self.assertRaises((TypeError, ValueError)):
            ba.render_macro_pyramid(True, 100)  # type: ignore[arg-type]
        with self.assertRaises((TypeError, ValueError)):
            ba.query_programs(0, 100)
        with self.assertRaises((TypeError, ValueError)):
            ba.query_programs(1, 100, min_width=-1)
        with self.assertRaises((TypeError, ValueError)):
            ba.trace_genealogy(0, [1, 2])
        with self.assertRaises((TypeError, ValueError)):
            ba.trace_genealogy(6399, [1, 2, 3, 4], limits="l0")
        with self.assertRaises((TypeError, ValueError)):
            ba.eval_universal_cts_l0([], "1")
        with self.assertRaises((TypeError, ValueError)):
            ba.eval_universal_cts_l0(["02"], "1")
        with self.assertRaises((TypeError, ValueError)):
            ba.eval_universal_cts_l0(["0"], "102")
        with self.assertRaises((TypeError, ValueError)):
            ba.compile_tipl_source("")

    # ------------------------------------------------------------------
    # Wave 73A: render_macro_pyramid
    # ------------------------------------------------------------------

    def test_03_macro_pyramid_exact_tile_sum_and_schema(self) -> None:
        rep = ba.render_macro_pyramid(1, 10000, 16, sample_per_tile=64, include_phase_sample=False)
        self.assertEqual(
            set(rep.keys()),
            {"p0", "total_span", "num_tiles", "total_scanned", "total_primes", "elapsed_us", "tiles"},
        )
        self.assertEqual(rep["p0"], 1)
        self.assertEqual(rep["total_span"], 10000)
        self.assertEqual(rep["num_tiles"], 16)
        self.assertEqual(rep["total_scanned"], 10000)
        self.assertEqual(len(rep["tiles"]), 16)

        cursor = 1
        sum_scanned = 0
        sum_primes = 0
        for idx, tile in enumerate(rep["tiles"]):
            self.assertEqual(tile["tile_index"], idx)
            self.assertEqual(tile["start_pid"], cursor)
            self.assertEqual(tile["end_pid"], cursor + tile["scanned"])
            cursor = tile["end_pid"]
            sum_scanned += tile["scanned"]
            sum_primes += tile["prime_count"]
            self.assertLessEqual(tile["prime_permille"], 1000)
            self.assertLessEqual(tile["zero_test_permille"], 1000)
            self.assertEqual(tile["phase_sampled"], 0)
        self.assertEqual(cursor, 10001)
        self.assertEqual(sum_scanned, rep["total_scanned"])
        self.assertEqual(sum_primes, rep["total_primes"])

    def test_04_macro_pyramid_matches_hunt_prime_frontier(self) -> None:
        pyr = ba.render_macro_pyramid(1, 10000, 32, sample_per_tile=64, include_phase_sample=False)
        frontier = ba.hunt_prime_frontier(1, 10000)
        self.assertEqual(pyr["total_primes"], 176)
        self.assertEqual(pyr["total_primes"], frontier["irreducible_primes"])

    def test_05_macro_pyramid_phase_sampling_and_age_tubes(self) -> None:
        rep = ba.render_macro_pyramid(1, 10000, 16, sample_per_tile=64, include_phase_sample=True)
        total_sampled = sum(t["phase_sampled"] for t in rep["tiles"])
        total_age_tubes = sum(t["age_tube_count"] for t in rep["tiles"])
        self.assertEqual(total_sampled, 176)
        self.assertGreaterEqual(total_age_tubes, 3)
        for tile in rep["tiles"]:
            self.assertLessEqual(tile["phase_halt_permille"], 1000)
            self.assertLessEqual(tile["phase_mixed_permille"], 1000)
            self.assertLessEqual(tile["phase_never_permille"], 1000)
            if tile["prime_count"] > 0:
                ex = tile["exemplar_prime_pid"]
                self.assertIsNotNone(ex)
                self.assertGreaterEqual(ex, tile["start_pid"])
                self.assertLess(ex, tile["end_pid"])

    def test_06_macro_pyramid_32bit_range_and_edge_clamping(self) -> None:
        p0_32 = 1 << 32
        rep32 = ba.render_macro_pyramid(str(p0_32), 1024, 8, sample_per_tile=16, include_phase_sample=True)
        self.assertEqual(rep32["p0"], p0_32)
        self.assertEqual(rep32["total_scanned"], 1024)
        self.assertEqual(len(rep32["tiles"]), 8)
        self.assertEqual(sum(t["scanned"] for t in rep32["tiles"]), 1024)
        self.assertEqual(rep32["tiles"][0]["start_pid"], p0_32)
        self.assertEqual(rep32["tiles"][-1]["end_pid"], p0_32 + 1024)

        clamped_lo = ba.render_macro_pyramid(1, 0, 0)
        self.assertEqual(clamped_lo["num_tiles"], 1)
        self.assertEqual(clamped_lo["total_scanned"], 0)
        self.assertEqual(clamped_lo["total_primes"], 0)

        clamped_hi = ba.render_macro_pyramid(1, 600, 999)
        self.assertEqual(clamped_hi["num_tiles"], 512)
        self.assertEqual(clamped_hi["total_scanned"], 600)

    # ------------------------------------------------------------------
    # Wave 73B: query_programs
    # ------------------------------------------------------------------

    def test_07_query_programs_schema_and_prime_only_filter(self) -> None:
        q_prime = ba.query_programs(1, 2000, prime_only=True, limit=256)
        self.assertEqual(
            set(q_prime.keys()),
            {"start", "count", "scanned", "matched_total", "elapsed_us", "hits"},
        )
        self.assertEqual(q_prime["start"], 1)
        self.assertEqual(q_prime["count"], 2000)
        self.assertEqual(q_prime["scanned"], 2000)
        self.assertGreater(q_prime["matched_total"], 0)
        self.assertTrue(all(h["is_prime"] for h in q_prime["hits"]))

        q_all = ba.query_programs(1, 2000, prime_only=False, limit=64)
        self.assertGreater(q_all["matched_total"], q_prime["matched_total"])
        self.assertEqual(len(q_all["hits"]), 64)

    def test_08_query_programs_width_ops_delta_guard_bounds(self) -> None:
        q = ba.query_programs(
            1,
            5000,
            prime_only=True,
            min_width=3,
            max_width=4,
            min_ops=2,
            max_ops=3,
            require_delta=True,
            require_guard=False,
            limit=128,
        )
        self.assertGreater(len(q["hits"]), 0)
        for h in q["hits"]:
            self.assertTrue(h["is_prime"])
            self.assertGreaterEqual(h["width"], 3)
            self.assertLessEqual(h["width"], 4)
            self.assertGreaterEqual(h["ops_count"], 2)
            self.assertLessEqual(h["ops_count"], 3)
            self.assertTrue(h["has_delta"])
            self.assertFalse(h["has_guard"])

    def test_09_query_programs_monotone_vs_zero_test(self) -> None:
        q_zt = ba.query_programs(1, 10000, prime_only=True, zero_test_only=True, limit=64)
        q_mono = ba.query_programs(1, 10000, prime_only=True, monotone_only=True, limit=64)
        self.assertGreater(len(q_zt["hits"]), 0)
        self.assertGreater(len(q_mono["hits"]), 0)
        self.assertTrue(all(h["zero_test_capable"] for h in q_zt["hits"]))
        self.assertTrue(all(not h["zero_test_capable"] for h in q_mono["hits"]))
        zt_pids = {h["pid"] for h in q_zt["hits"]}
        mono_pids = {h["pid"] for h in q_mono["hits"]}
        self.assertEqual(zt_pids & mono_pids, set())

    def test_10_query_programs_require_age_tube_finds_6399_7303_7627(self) -> None:
        q = ba.query_programs(6000, 2000, prime_only=True, require_age_tube=True, limit=64)
        pids = {h["pid"] for h in q["hits"]}
        for expected_pid in (6399, 7303, 7627):
            self.assertIn(expected_pid, pids, f"missing age-tube PID {expected_pid} in {sorted(pids)}")
        for h in q["hits"]:
            self.assertIsNotNone(h["age_tube_sample_age"])
            self.assertGreaterEqual(int(h["age_tube_sample_age"]), 5)

    def test_11_query_programs_phase_mixed_and_never_all(self) -> None:
        q_mix = ba.query_programs(1, 5000, prime_only=True, require_phase_mixed=True, limit=32)
        self.assertGreater(len(q_mix["hits"]), 0)
        for h in q_mix["hits"]:
            atlas = ba.build_phase_atlas(h["pid"], limits="l0")
            active_phases = sum(
                1
                for k in ("halt_density", "cycle_density", "div_density", "never_density", "open_density")
                if int(atlas[k]["num"]) > 0
            )
            self.assertGreaterEqual(active_phases, 2)

        q_never = ba.query_programs(1, 5000, prime_only=True, require_never_all=True, limit=32)
        self.assertGreater(len(q_never["hits"]), 0)
        for h in q_never["hits"]:
            num = int(h["phase_never_num"])
            den = int(h["phase_never_den"])
            self.assertGreater(den, 0)
            self.assertEqual(num, den)

    def test_12_query_programs_determinism_and_strict_order(self) -> None:
        r1 = ba.query_programs(1, 6000, prime_only=True, min_width=2, max_width=4, limit=64)
        r2 = ba.query_programs(1, 6000, prime_only=True, min_width=2, max_width=4, limit=64)
        self.assertEqual(r1["hits"], r2["hits"])
        self.assertEqual(r1["matched_total"], r2["matched_total"])
        pids = [h["pid"] for h in r1["hits"]]
        self.assertEqual(pids, sorted(set(pids)))

    # ------------------------------------------------------------------
    # Wave 73C: trace_genealogy
    # ------------------------------------------------------------------

    def test_13_trace_genealogy_pid_6399_at_1e18(self) -> None:
        rep = ba.trace_genealogy(
            6399,
            [3, 10**18, 0],
            stop_variable=0,
            limits="l0",
            past_depth=4,
            max_past_nodes=32,
            future_steps=8,
        )
        self.assertEqual(
            set(rep.keys()),
            {
                "pid",
                "width",
                "stop_var",
                "state",
                "age_kind",
                "exact_age",
                "primordial",
                "accelerated_steps",
                "phase",
                "proven_never",
                "fate",
                "halt_density",
                "never_density",
                "nodes",
                "edges",
            },
        )
        self.assertEqual(rep["pid"], "6399")
        self.assertEqual(rep["width"], 3)
        self.assertEqual(rep["stop_var"], 0)
        self.assertEqual(rep["age_kind"], "ExactFinite")
        self.assertEqual(rep["exact_age"], "333333333333333334")
        self.assertEqual(rep["primordial"], ["2", "0", "1"])
        self.assertEqual(rep["phase"], "Diverges")
        self.assertTrue(rep["proven_never"])
        self.assertGreater(int(rep["accelerated_steps"]), 0)
        self.assertIsNotNone(rep["halt_density"])
        self.assertIsNotNone(rep["never_density"])
        roles = {n["role"] for n in rep["nodes"]}
        self.assertIn("root", roles)
        self.assertIn("primordial", roles)
        self.assertGreater(len(rep["edges"]), 0)

    def test_14_trace_genealogy_pid_6399_small_state(self) -> None:
        rep = ba.trace_genealogy(6399, [3, 10, 0], limits="l0", past_depth=4, future_steps=6)
        self.assertEqual(rep["pid"], "6399")
        self.assertEqual(rep["age_kind"], "ExactFinite")
        self.assertIsNotNone(rep["exact_age"])
        self.assertGreater(int(rep["exact_age"]), 0)
        self.assertIsNotNone(rep["primordial"])
        self.assertEqual(rep["phase"], "Diverges")
        self.assertTrue(rep["proven_never"])
        roles = {n["role"] for n in rep["nodes"]}
        self.assertIn("root", roles)
        self.assertIn("future", roles)

    def test_15_trace_genealogy_pid_2_l0(self) -> None:
        rep = ba.trace_genealogy(2, [5, 3], limits=ba.Limits(max_depth=0), past_depth=3, future_steps=6)
        self.assertEqual(rep["pid"], "2")
        self.assertEqual(rep["width"], 2)
        self.assertEqual(rep["state"], ["5", "3"])
        self.assertIn(rep["age_kind"], ("GardenOfEden", "ExactFinite", "InfiniteCycle", "InfiniteRay", "Unknown"))
        self.assertGreaterEqual(len(rep["nodes"]), 1)
        self.assertEqual(rep["nodes"][0]["role"], "root")

    def test_16_trace_genealogy_canonical_pid_19(self) -> None:
        rep = ba.trace_genealogy(19, [0, 0], limits="canonical", past_depth=3, future_steps=6)
        self.assertEqual(rep["pid"], "19")
        self.assertEqual(rep["width"], 2)
        self.assertEqual(rep["state"], ["0", "0"])
        self.assertEqual(rep["fate"], "Halts(0)")
        self.assertEqual(rep["nodes"][0]["role"], "root")
        self.assertEqual(rep["nodes"][0]["state"], ["0", "0"])

    # ------------------------------------------------------------------
    # Wave 74: build_universal_cts_l0 & eval_universal_cts_l0
    # ------------------------------------------------------------------

    def test_17_build_universal_cts_l0_record_metrics_and_decode(self) -> None:
        rep = ba.build_universal_cts_l0(lean4=False)
        self.assertEqual(
            set(rep.keys()),
            {"pid", "pid_bits", "pid_digits", "width", "ops_count", "guard_count", "num_regs", "num_states", "lean4"},
        )
        self.assertEqual(rep["pid_bits"], 785)
        self.assertLess(rep["pid_bits"], 800)
        self.assertEqual(rep["pid_digits"], len(rep["pid"]))
        self.assertEqual(rep["pid_digits"], 237)
        self.assertEqual(rep["width"], 38)
        self.assertEqual(rep["ops_count"], 52)
        self.assertEqual(rep["guard_count"], 0)
        self.assertEqual(rep["num_regs"], 6)
        self.assertEqual(rep["num_states"], 25)
        self.assertIsNone(rep["lean4"])

        # Canonical L0 codec decode roundtrip!
        decoded = ba.decode(int(rep["pid"]), limits=ba.Limits(max_depth=0))
        self.assertEqual(len(decoded), 52)
        for row in decoded:
            self.assertEqual(len(row[1]), 0, "Universal CTS L0 must have zero guards")

    def test_18_build_universal_cts_l0_lean4_zero_forbidden_tokens(self) -> None:
        rep = ba.build_universal_cts_l0(lean4=True)
        src = rep["lean4"]
        self.assertIsInstance(src, str)
        _audit_zero_axiom_lean4(src)
        self.assertIn("theorem stepPass_simulates_fused_bounded", src)
        self.assertIn("theorem control_token_conserved", src)
        self.assertIn("theorem halt_fixed_point", src)

    def test_19_eval_universal_cts_l0_multiple_programs(self) -> None:
        cases = [
            (["0", ""], "1"),
            (["00", ""], "10"),
            (["", "0"], "11"),
            (["0", "0", ""], "101"),
        ]
        for prods, init_bits in cases:
            res = ba.eval_universal_cts_l0(prods, init_bits, max_steps=50000)
            self.assertEqual(
                set(res.keys()),
                {
                    "halted",
                    "at_cts_boundary",
                    "cts_steps_completed",
                    "final_d",
                    "final_m",
                    "final_data",
                    "ref_halted",
                    "ref_steps",
                    "passes_used",
                    "pool_agreed",
                    "exact_match",
                },
            )
            self.assertTrue(res["halted"], f"failed to halt on {prods}, {init_bits}")
            self.assertTrue(res["ref_halted"])
            self.assertTrue(res["exact_match"])
            self.assertEqual(res["final_d"], "0")
            self.assertEqual(res["final_m"], "0")
            self.assertGreater(res["ref_steps"], 0)
            self.assertGreater(res["passes_used"], 0)

    def test_20_eval_universal_cts_l0_cook_two_tag_simulation(self) -> None:
        # Cook (2004) 2-Tag -> Cyclic Tag #1:
        # Alphabet {a=10, b=01}: a -> bb ("0101"), b -> "" ("") on "aaaa" ("10101010")
        # Trajectory: aaaa -> aabb -> bbbb -> bb -> "" (4 2-Tag steps = 16 CTS steps)
        res1 = ba.eval_universal_cts_l0(["0101", "", "", ""], "10101010", max_steps=500000)
        self.assertTrue(res1["halted"])
        self.assertTrue(res1["ref_halted"])
        self.assertEqual(res1["ref_steps"], 16)
        self.assertTrue(res1["exact_match"])
        self.assertEqual(res1["final_d"], "0")
        self.assertEqual(res1["final_m"], "0")

        # Cook (2004) 2-Tag -> Cyclic Tag #2 (3-symbol alphabet {a=100, b=010, c=001}):
        # a -> "", b -> c ("001"), c -> "" on "bbac" ("010010100001") -> 15 CTS steps
        res2 = ba.eval_universal_cts_l0(["", "001", "", "", "", ""], "010010100001", max_steps=500000)
        self.assertTrue(res2["halted"])
        self.assertTrue(res2["ref_halted"])
        self.assertEqual(res2["ref_steps"], 15)
        self.assertTrue(res2["exact_match"])

    # ------------------------------------------------------------------
    # Wave 75: compile_tipl_source
    # ------------------------------------------------------------------

    def test_21_compile_tipl_flat_arrow_tuple_and_x_syntax(self) -> None:
        a = ba.compile_tipl_source("# add\n(0) -> (1)\n", limits="canonical", reduce_l1=False)
        b = ba.compile_tipl_source("((0,), (), (1,))", limits="canonical", reduce_l1=False)
        c = ba.compile_tipl_source("x0 -> x1", limits="canonical", reduce_l1=False)
        self.assertEqual(
            set(a.keys()),
            {"pid", "pid_bits", "width", "depth", "ops_count", "order", "pretty", "limits", "l1_reduction"},
        )
        self.assertEqual(a["pid"], "7")
        self.assertEqual(a["pid"], b["pid"])
        self.assertEqual(a["pid"], c["pid"])
        self.assertEqual((a["width"], a["depth"], a["ops_count"]), (2, 0, 1))
        self.assertIsNone(a["l1_reduction"])

        d1 = ba.compile_tipl_source("(0, 1) | (2) -> (3)", limits="l0")
        d2 = ba.compile_tipl_source("((0, 1), (2,), (3,))", limits="l0")
        d3 = ba.compile_tipl_source("// delta\nx0, x1 | x2 -> x3;", limits="l0")
        self.assertEqual(d1["pid"], d2["pid"])
        self.assertEqual(d1["pid"], d3["pid"])
        self.assertEqual(d1["width"], 4)
        self.assertEqual(d1["limits"], "l0")

    def test_22_compile_tipl_nested_call_and_roundtrip_parity(self) -> None:
        c19_a = ba.compile_tipl_source("CALL((0,), (), ()) { (1,) -> () }")
        c19_b = ba.compile_tipl_source("CALL (0) { (1) -> () }")
        self.assertEqual(c19_a["pid"], "19")
        self.assertEqual(c19_b["pid"], "19")
        self.assertEqual((c19_a["depth"], c19_a["ops_count"]), (1, 2))

        c415 = ba.compile_tipl_source("CALL (0) { CALL (1) { (2) -> () } }")
        self.assertEqual(c415["pid"], "415")
        self.assertEqual((c415["depth"], c415["width"]), (2, 3))

        for pid in (1, 7, 19, 20, 415, 11151, 245319):
            nodes = ba.decode(pid)
            src = _nodes_to_tipl(nodes)
            rep = ba.compile_tipl_source(src, limits="canonical", reduce_l1=False)
            self.assertEqual(rep["pid"], str(pid), f"roundtrip failed for PID {pid}")
            re = ba.compile_tipl_source(rep["pretty"], limits="canonical", reduce_l1=False)
            self.assertEqual(re["pid"], str(pid), f"pretty roundtrip failed for PID {pid}")
            enc_pid, _ = ba.encode(ba.decode(int(rep["pid"])))
            self.assertEqual(enc_pid, pid)

    def test_23_compile_tipl_rejects_invalid_role_overlap_and_sublanguage(self) -> None:
        bad_sources = (
            "(0, 0) -> (1)",
            "(0) | (0) -> (1)",
            "(0) -> (0)",
            "(0) | (1) -> (1)",
            "() -> (1)",
            "(0, 1, 2) -> (3)",
            "CALL (0) { }",
            "CALL (0) { (0) -> (1) }",
        )
        for bad in bad_sources:
            with self.assertRaises(ValueError, msg=f"expected ValueError for {bad!r}"):
                ba.compile_tipl_source(bad)

        with self.assertRaises(ValueError):
            ba.compile_tipl_source("CALL (0) { (1) -> () }", limits="l0")
        with self.assertRaises(ValueError):
            ba.compile_tipl_source("(0, 1) -> (2)", limits="d0")

    def test_24_compile_tipl_reduce_l1_on_call_19_and_call_20(self) -> None:
        r19 = ba.compile_tipl_source("CALL (0) { (1) -> () }", limits="canonical", reduce_l1=True)
        self.assertEqual(r19["pid"], "19")
        red19 = r19["l1_reduction"]
        self.assertIsNotNone(red19)
        self.assertEqual(red19["regime"], "IdempotentPreGuard")
        self.assertEqual(red19["extra_vars"], 0)
        self.assertIsNotNone(red19["pid"])

        src20 = _nodes_to_tipl(ba.decode(20))
        r20 = ba.compile_tipl_source(src20, limits="canonical", reduce_l1=True)
        self.assertEqual(r20["pid"], "20")
        red20 = r20["l1_reduction"]
        self.assertIsNotNone(red20)
        self.assertIsNotNone(red20["pid"])
        self.assertEqual(red20["regime"], ba.reduce_l1_to_l0(20)["regime"])

    # ------------------------------------------------------------------
    # Static WebAssembly demo hygiene & offline checks
    # ------------------------------------------------------------------

    def test_25_web_wasm_demo_static_hygiene_zero_innerhtml_zero_urls(self) -> None:
        demo_dir = REPO_ROOT / "web" / "blind-wasm-demo"
        self.assertTrue(demo_dir.is_dir(), f"missing {demo_dir}")
        files = [demo_dir / "index.html", demo_dir / "blind_wasm.js", demo_dir / "style.css"]
        for path in files:
            self.assertTrue(path.is_file(), f"missing {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("innerHTML", text, f"innerHTML forbidden in {path.name}")
            self.assertNotIn("outerHTML", text, f"outerHTML forbidden in {path.name}")
            self.assertNotIn("document.write", text, f"document.write forbidden in {path.name}")
            self.assertIsNone(
                re.search(r"https?://", text),
                f"external URL forbidden in offline demo {path.name}",
            )
            self.assertIsNone(
                re.search(r"\beval\s*\(", text),
                f"eval() forbidden in {path.name}",
            )

    # ------------------------------------------------------------------
    # Full PyO3 == BLIND_FORCE_CTYPES=1 Parity
    # ------------------------------------------------------------------

    def test_26_pyo3_equals_ctypes_full_v240_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        env_base = dict(os.environ, PYTHONPATH=str(PYTHON_DIR))

        env_pyo3 = dict(env_base)
        env_pyo3.pop("BLIND_FORCE_CTYPES", None)
        p_pyo3 = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V240],
            env=env_pyo3,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        env_ct = dict(env_base)
        env_ct["BLIND_FORCE_CTYPES"] = "1"
        p_ct = subprocess.run(
            [sys.executable, "-B", "-c", _PARITY_PROBE_V240],
            env=env_ct,
            capture_output=True,
            text=True,
            timeout=90,
            check=True,
        )

        d_pyo3 = json.loads(p_pyo3.stdout)
        d_ct = json.loads(p_ct.stdout)
        self.assertEqual(d_pyo3, d_ct, "PyO3 and BLIND_FORCE_CTYPES=1 diverged on v2.4.0 surface!")
        self.assertEqual(d_pyo3["version"], ba.__version__)
        self.assertTrue(d_pyo3["call_ray_19"]["certified"])
        self.assertIn("theorem call_infinite_ray", d_pyo3["call_ray_19"]["lean4"])
        self.assertEqual(d_pyo3["pyr"]["total_scanned"], 2000)
        self.assertEqual(d_pyo3["gen_6399"]["exact_age"], "333333333333333334")
        self.assertEqual(d_pyo3["gen_6399"]["primordial"], ["2", "0", "1"])
        self.assertEqual(d_pyo3["cts_meta"]["pid_bits"], 785)
        self.assertTrue(d_pyo3["cts_eval"]["exact_match"])
        self.assertEqual(d_pyo3["comp_19"]["pid"], "19")

    def test_27_compile_tipl_limits_object_support(self) -> None:
        rep_l0 = ba.compile_tipl_source("(0, 1) -> (2)", limits=ba.Limits(max_depth=0))
        rep_str = ba.compile_tipl_source("(0, 1) -> (2)", limits="l0")
        self.assertEqual(rep_l0, rep_str)

        rep_can = ba.compile_tipl_source("CALL (0) { (1) -> () }", limits=ba.Limits())
        self.assertEqual(rep_can["pid"], "19")

    def test_28_trace_genealogy_nonzero_stop_variable(self) -> None:
        rep = ba.trace_genealogy(6399, [3, 10, 0], stop_variable=2, limits="l0", past_depth=2, future_steps=4)
        self.assertEqual(rep["stop_var"], 2)
        self.assertEqual(rep["fate"], "Halts(0)")
        self.assertEqual(rep["width"], 3)

    def test_29_export_lean4_call_infinite_ray(self) -> None:
        rep = ba.export_lean4_call_infinite_ray(19, [0, 0])
        self.assertTrue(rep["certified"])
        self.assertEqual(rep["theorem_name"], "call_infinite_ray")
        self.assertEqual(rep["width"], 2)
        self.assertIsInstance(rep["lean4"], str)
        self.assertIn("theorem call_infinite_ray", rep["lean4"])
        _audit_zero_axiom_lean4(rep["lean4"])

        rep_named = ba.export_lean4_call_infinite_ray(
            "19", [0, 0], limits="canonical", theorem_name="pid19_ray"
        )
        self.assertTrue(rep_named["certified"])
        self.assertEqual(rep_named["theorem_name"], "pid19_ray")
        self.assertIn("theorem pid19_ray", rep_named["lean4"])
        _audit_zero_axiom_lean4(rep_named["lean4"])

        flat = ba.export_lean4_call_infinite_ray(1, [0], limits="l0")
        self.assertFalse(flat["certified"])
        self.assertIsNone(flat["lean4"])

        if not _skip_dup_ctypes_parity():
            probe = (
                "import json, blind_tipl as bt; "
                "print(json.dumps(bt.export_lean4_call_infinite_ray(19, [0, 0]), sort_keys=True))"
            )
            env_base = dict(os.environ)
            env_base["PYTHONPATH"] = str(PYTHON_DIR)
            env_pyo3 = dict(env_base)
            env_pyo3.pop("BLIND_FORCE_CTYPES", None)
            env_ct = dict(env_base)
            env_ct["BLIND_FORCE_CTYPES"] = "1"
            p_pyo3 = subprocess.run(
                [sys.executable, "-B", "-c", probe],
                env=env_pyo3,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            p_ct = subprocess.run(
                [sys.executable, "-B", "-c", probe],
                env=env_ct,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            self.assertEqual(json.loads(p_pyo3.stdout), json.loads(p_ct.stdout))


if __name__ == "__main__":
    unittest.main()
