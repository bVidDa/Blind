"""Tests for `.xd` compiler syntax, imports sandbox, optimizer, and `examples/*.xd`."""

from __future__ import annotations

import gc
import io
import tempfile
import unittest
import weakref
from pathlib import Path
from unittest.mock import patch

import blind_tipl as ba
from blind_tipl import _bridge
from blind_tipl.compiler import (
    CompileError,
    compile_expression,
    compile_programs,
    compile_tree,
    decompile,
    evaluate_expression,
    evaluate_parsed_expression,
    format_program,
    format_tree,
    run_script,
)
from blind_tipl.compiler.expressions import compile_parsed_expression
from blind_tipl.compiler.imports import read_source
from blind_tipl.compiler.programs import _ANALYZED_CACHE, read_definitions
from blind_tipl.compiler.syntax import Tokens
from blind_tipl.compiler.script import _validate

REPO_ROOT = Path(__file__).resolve().parents[1]


class CompilerXdTests(unittest.TestCase):
    def test_analyzed_cache_reuses_handles_without_retaining_pools(self) -> None:
        program = compile_programs("program $add(x, y) { 0=[r] (x||r) (y||r) }")["$add"]
        for pool_type in dict.fromkeys((ba.Pool, _bridge.Pool)):
            for close in (False, True):
                with self.subTest(backend=pool_type.__module__, close=close):
                    pool = pool_type()
                    ref = weakref.ref(pool)
                    self.assertEqual(program.evaluate(pool, (2, 4)), (6,))
                    handle = program._analyzed(pool, None)
                    self.assertEqual(program.evaluate(pool, (1 << 80, 3)), ((1 << 80) + 3,))
                    self.assertIs(program._analyzed(pool, None), handle)
                    del handle
                    if close:
                        pool.close()
                        with self.assertRaisesRegex(RuntimeError, "Pool is closed"):
                            program.evaluate(pool, (2, 4))
                    del pool
                    gc.collect()
                    self.assertIsNone(ref())

    def test_public_analyzed_program_keeps_temporary_pool_alive(self) -> None:
        for pool_type in dict.fromkeys((ba.Pool, _bridge.Pool)):
            with self.subTest(backend=pool_type.__module__):
                handle = pool_type().analyze(7)
                gc.collect()
                self.assertEqual(handle.apply((3, 4)), (0, 7))

    def test_tree_and_program_roundtrip(self) -> None:
        self.assertEqual(decompile(5633207), "[0\n\t[1 (2)]]\n(3)\n")
        pid, mapping = compile_tree("[a [b (c)]] (d)")
        self.assertEqual(pid, 5633207)
        self.assertEqual(mapping, {"a": 0, "b": 1, "c": 2, "d": 3})
        self.assertEqual(format_tree("[a [b (c)]] (d)"), "[0\n\t[1 (2)]]\n(3)\n")

        progs = compile_programs(
            """
            program $add(x,y) {
                0=[r]
                (x||r)
                (y||r)
            }
            """
        )
        self.assertIn("$add", progs)
        formatted = format_program(progs["$add"])
        self.assertIn("program $add(", formatted)
        expr_opt = compile_expression("$add(7, 9)", progs, optimize=True)
        expr_raw = compile_expression("$add(7, 9)", progs, optimize=False)
        self.assertLessEqual(expr_opt.pid, expr_raw.pid)

    def test_import_sandbox_rejects_escape_and_cycles(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main_f = root / "main.xd"
            with self.assertRaises(CompileError):
                list(run_script('import "../secret.xd"\n0', ba.Pool(), path=main_f))
            a = root / "a.xd"
            b = root / "b.xd"
            a.write_text('import "b.xd"\n', encoding="utf-8")
            b.write_text('import "a.xd"\n', encoding="utf-8")
            with ba.Pool() as pool:
                with self.assertRaises(CompileError):
                    list(run_script(a.read_text(encoding="utf-8"), pool, path=a))

    def test_small_delta_child_across_inline_limits_and_overflow(self) -> None:
        source = (REPO_ROOT / "examples" / "counter_machine.xd").read_text(encoding="utf-8")
        program = read_definitions(Tokens(source, "counter_machine.xd"))["$run_counter"]
        for bits in (64, 128, 1024):
            with ba.Pool(max_value_bits=bits) as pool:
                for ticks in (0, 8, 9, 20, 32, 33):
                    for guard in (0, 1):
                        for acc in (0, 2**64 - 1, 2**80):
                            if acc.bit_length() > bits:
                                continue
                            args = (acc, 100, 7, guard, ticks)
                            moved = min(100, 7 * ticks) if guard else 0
                            if (acc + moved).bit_length() > bits:
                                with self.assertRaises(ba.BudgetError):
                                    program.evaluate(pool, args)
                            else:
                                expected = (acc + moved, 100 - moved, 7, guard)
                                self.assertEqual(program.evaluate(pool, args), expected)

    def test_real_examples_exact_results(self) -> None:
        expected = {
            "arithmetic.xd": [(16,), (132,), (8, 3), (63,)],
            "binomial_inverse.xd": [(5050,), (100, 0), (31, 4)],
            "stern_brocot.xd": [(9, 1, 1), (11, 1, 1), (11, 5, 5)],
            "counter_machine.xd": [(17, 43, 7, 1), (10, 50, 7, 0), (70, 30, 7, 1), (100, 0, 7, 1)],
        }
        with ba.Pool() as pool:
            for name, exp in expected.items():
                p = REPO_ROOT / "examples" / name
                src = p.read_text(encoding="utf-8")
                out = list(run_script(src, pool, path=p))
                self.assertEqual(out, exp, f"mismatch in example {name}")

                # Verify bit-for-bit parity against monolithic compile_parsed_expression.
                compiled_out = []
                globals_by_scope: dict[int, dict[str, tuple[int, ...]]] = {}
                for expr in _validate(src, p.resolve()):
                    values = globals_by_scope.setdefault(expr.scope, {})
                    prog = compile_parsed_expression(
                        expr.actions,
                        all_outputs=True,
                        globals=values,
                    )
                    res = prog.evaluate(pool)
                    direct = evaluate_parsed_expression(
                        expr.actions,
                        pool,
                        all_outputs=True,
                        globals=values,
                    )
                    self.assertEqual(direct, res, f"parity mismatch in {name}")
                    if expr.target is None:
                        compiled_out.append(res)
                    else:
                        values[expr.target] = res
                self.assertEqual(out, compiled_out, f"script vs compiled mismatch in {name}")

    def test_evaluate_expression_parity_and_globals(self) -> None:
        progs = compile_programs(
            """
            program $const42() {
                0=[r]
                42=[c]
                (c||r)
            }
            program $pair() {
                0=[a, b]
                3=[x]
                5=[y]
                (x||a)
                (y||b)
            }
            program $add(x, y) {
                0=[r]
                (x||r)
                (y||r)
            }
            program $mul(x, y) {
                0=[r]
                [x (y||r, t) (t||y)]
            }
            program $divmod(n, d) {
                0=[q, rem]
                1=[one, go]
                (n||rem, t)
                [t|go
                    (rem, d||u)
                    (one||ok, one_bak)
                    (one_bak||one)
                    (ok|d|trash)
                    (u|d|rem, d_add)
                    (u||d)
                    (d_add||d)
                    (go||trash)
                    (ok||go, q)
                ]
            }
            """
        )
        cases = [
            ("0", None),
            ("1", None),
            ("42", None),
            ("$const42()", None),
            ("$pair()", None),
            ("$pair().0", None),
            ("$pair().1", None),
            ("$add($const42(), $pair().1)", None),
            ("$add($mul(6, 7), $divmod(100, 9).1)", None),
            ("$divmod($add($mul(6, 7), 5), 10)", None),
            ("$divmod($add($mul(6, 7), 5), 10).1", None),
            ("$q", {"$q": (6, 1)}),
            ("$q.0", {"$q": (6, 1)}),
            ("$q.1", {"$q": (6, 1)}),
            ("$add($q, $q.1)", {"$q": (6, 1)}),
            ("$divmod($mul($q, 10), $add($q.1, 3))", {"$q": (6, 1)}),
        ]
        with ba.Pool() as pool:
            for source, globs in cases:
                for all_outputs in (False, True):
                    expected = compile_expression(
                        source,
                        progs,
                        globals=globs,
                        all_outputs=all_outputs,
                    ).evaluate(pool)
                    actual = evaluate_expression(
                        source,
                        progs,
                        pool,
                        globals=globs,
                        all_outputs=all_outputs,
                    )
                    self.assertEqual(
                        actual,
                        expected,
                        f"parity mismatch for {source!r} all_outputs={all_outputs}",
                    )

            script = """
            program $divmod(n, d) {
                0=[q, rem]
                1=[one, go]
                (n||rem, t)
                [t|go
                    (rem, d||u)
                    (one||ok, one_bak)
                    (one_bak||one)
                    (ok|d|trash)
                    (u|d|rem, d_add)
                    (u||d)
                    (d_add||d)
                    (go||trash)
                    (ok||go, q)
                ]
            }
            program $add(x, y) {
                0=[r]
                (x||r)
                (y||r)
            }
            $q = $divmod(25, 4)
            $q
            $q.0
            $q.1
            $add($q, $q.1)
            """
            self.assertEqual(list(run_script(script, pool)), [(6,), (6,), (1,), (7,)])

            # Repeated calls reuse cached analysis cleanly across calls, and closed pools fail cleanly.
            self.assertEqual(progs["$add"].evaluate(pool, (20, 22)), (42,))
            self.assertEqual(progs["$add"].evaluate(pool, (1, 2)), (3,))

        with self.assertRaises(RuntimeError):
            progs["$add"].evaluate(pool, (1, 2))

    def test_dos_char_and_statement_bounds_on_scripts_and_imports(self) -> None:
        class BoundedReader(io.StringIO):
            def read(self, size: int = -1) -> str:
                if size < 0:
                    raise AssertionError("unbounded read on bounded input")
                return super().read(min(size, 4))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main_f = root / "main.xd"
            big_lib = root / "big_lib.xd"
            big_lib.write_text("#" * 200 + "\n9\n", encoding="utf-8")

            # read_source enforces character budget incrementally without reading unboundedly.
            tok = _validate("0", main_f)[0].start
            with self.assertRaisesRegex(CompileError, "source character limit"):
                read_source(BoundedReader("a" * 64), tok, 16)
            self.assertEqual(read_source(BoundedReader("\ufeffhello"), tok, 16, strip_bom=True), "hello")

            # Root script source character limit rejects before tokenizing oversized input.
            with (
                patch("blind_tipl.compiler.script.DEFAULT_MAX_INSTRUCTIONS", 2),
                patch("blind_tipl.compiler.script._SOURCE_CHARS_PER_STATEMENT", 10),
                ba.Pool() as pool,
            ):
                with self.assertRaisesRegex(CompileError, "expanded script source character limit"):
                    run_script("1\n" + "#" * 30, pool, path=main_f)

            # Import expansion shares remaining_chars across root + imported files.
            import_src = 'import "big_lib.xd"\n'
            with (
                patch("blind_tipl.compiler.script.DEFAULT_MAX_INSTRUCTIONS", 4),
                patch("blind_tipl.compiler.script._SOURCE_CHARS_PER_STATEMENT", 20),
                ba.Pool() as pool,
            ):
                with self.assertRaisesRegex(CompileError, "expanded script source character limit"):
                    run_script(import_src, pool, path=main_f)

            # Statement count limit bounds root + imported statements.
            small_lib = root / "small_lib.xd"
            small_lib.write_text("$v = 9\n$v\n", encoding="utf-8")
            stmt_src = '7\nimport "small_lib.xd"\nimport "small_lib.xd"\n'
            with ba.Pool() as pool:
                with self.assertRaisesRegex(CompileError, "expanded script statement limit"):
                    run_script(stmt_src, pool, path=main_f, max_instructions=6)
                self.assertEqual(
                    list(run_script(stmt_src, pool, path=main_f, max_instructions=7)),
                    [(7,), (9,), (9,)],
                )
                # Explicit max_instructions=None disables script bounds (unbounded mode).
                self.assertEqual(
                    list(run_script(stmt_src, pool, path=main_f, max_instructions=None)),
                    [(7,), (9,), (9,)],
                )

                # Oversized program body is rejected before encoding when bounded.
                big_prog = "program $p(x) { 0=[r] " + "(x||t) (t||x) " * 10 + "(x||r) }"
                with self.assertRaisesRegex(CompileError, "instruction limit exceeded"):
                    run_script(big_prog + "\n$p(3)\n", pool, max_instructions=5)

    def test_run_script_optimize_true_vs_false_parity_and_preflight(self) -> None:
        with ba.Pool() as pool:
            # 1. All real examples produce identical outputs for optimize=True and optimize=False.
            for name in (
                "arithmetic.xd",
                "binomial_inverse.xd",
                "stern_brocot.xd",
                "counter_machine.xd",
            ):
                p = REPO_ROOT / "examples" / name
                src = p.read_text(encoding="utf-8")
                opt_out = list(run_script(src, pool, optimize=True, path=p))
                raw_out = list(run_script(src, pool, optimize=False, path=p))
                self.assertEqual(raw_out, opt_out, f"optimize parity mismatch in {name}")

            # 2. optimize=False disables _ANALYZED_CACHE usage while matching optimize=True outputs.
            script = """
            program $pair(x, y) {
                0=[a, b]
                (x||a)
                (y||b)
            }
            program $add(x, y) {
                0=[r]
                (x||r)
                (y||r)
            }
            $p = $pair(12, 30)
            0
            42
            $p.0
            $add($p.0, $p.1)
            """
            with ba.Pool() as fresh_raw_pool:
                raw_res = list(run_script(script, fresh_raw_pool, optimize=False))
                self.assertEqual(_ANALYZED_CACHE.get(fresh_raw_pool, {}), {})
            with ba.Pool() as fresh_opt_pool:
                opt_res = list(run_script(script, fresh_opt_pool, optimize=True))
                self.assertGreater(len(_ANALYZED_CACHE.get(fresh_opt_pool, {})), 0)
            self.assertEqual(raw_res, opt_res)
            self.assertEqual(raw_res, [(0,), (42,), (12,), (42,)])

            # 3. Preflight size bound stops large AST expansion under optimize=False BEFORE compile.
            nested_src = (
                "program $step(x) { 0=[r] (x||a) (a||b) (b||c) (c||r) }\n"
                "$step($step($step($step(5))))\n"
            )
            self.assertEqual(list(run_script(nested_src, pool, optimize=True, max_instructions=6)), [(5,)])
            with (
                patch(
                    "blind_tipl.compiler.script.compile_parsed_expression",
                    side_effect=AssertionError("AST expansion must be blocked by preflight"),
                ),
                self.assertRaisesRegex(CompileError, "expanded expression instruction limit"),
            ):
                list(run_script(nested_src, pool, optimize=False, max_instructions=6))
            self.assertEqual(
                list(run_script(nested_src, pool, optimize=False, max_instructions=20)),
                [(5,)],
            )


if __name__ == "__main__":
    unittest.main()
