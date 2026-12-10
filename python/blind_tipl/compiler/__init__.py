"""Textual `.xd` compiler and script interpreter backed by the Rust engine."""

from .codec import compile_tree, decompile, format_tree
from .expressions import (
    compile_expression,
    evaluate_expression,
    evaluate_parsed_expression,
)
from .programs import Program, compile_program, compile_programs, format_program
from .script import run_script
from .syntax import CompileError

__all__ = [
    "CompileError",
    "Program",
    "compile_expression",
    "compile_program",
    "compile_programs",
    "compile_tree",
    "decompile",
    "evaluate_expression",
    "evaluate_parsed_expression",
    "format_program",
    "format_tree",
    "run_script",
]
