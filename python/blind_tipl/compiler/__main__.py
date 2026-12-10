"""CLI entrypoint for `.xd` scripts and programs (`python -m blind_tipl.compiler`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .. import Pool
from . import (
    compile_expression,
    compile_programs,
    compile_tree,
    decompile,
    format_program,
    format_tree,
    run_script,
)
from .decimal_io import format_decimal, parse_decimal


def _read(path: str) -> str:
    return (
        sys.stdin.read().removeprefix("\ufeff")
        if path == "-"
        else Path(path).read_text(encoding="utf-8-sig")
    )


def _source_name(path: str) -> str:
    return "<stdin>" if path == "-" else str(path)


def _json(value) -> None:
    print(json.dumps(value, separators=(",", ":")))


def _make_pool(args) -> Pool:
    bits = None if getattr(args, "unbounded", False) else (1 << 20)
    pool = Pool(max_value_bits=bits)
    db = getattr(args, "db", None)
    if db and Path(db).exists():
        pool.load(db)
    return pool


def _save_pool(pool: Pool, args) -> None:
    db = getattr(args, "db", None)
    if db:
        pool.save(db)


def _run_script_cmd(args) -> None:
    path = None if args.file == "-" else Path(args.file).resolve()
    source = _read("-" if path is None else str(path))
    with _make_pool(args) as pool:
        for values in run_script(source, pool, optimize=args.optimize, path=path):
            print(" ".join(map(format_decimal, values)), flush=True)
        _save_pool(pool, args)


def _run_subcommand(args) -> None:
    if args.kind == "tree":
        if args.action == "decompile":
            sys.stdout.write(decompile(parse_decimal(args.pid)))
        elif args.action == "compile":
            pid, _ = compile_tree(_read(args.file), source_name=_source_name(args.file))
            print(format_decimal(pid))
        else:
            sys.stdout.write(format_tree(_read(args.file), source_name=_source_name(args.file)))
        return

    if args.kind == "expr":
        programs = (
            {}
            if args.file is None
            else compile_programs(
                _read(args.file), source_name=_source_name(args.file), allow_empty=True
            )
        )
        program = compile_expression(
            args.expression,
            programs,
            name=getattr(args, "name", "$result"),
            optimize=args.optimize,
        )
        if args.action == "run":
            with _make_pool(args) as pool:
                _json(list(map(format_decimal, program.evaluate(pool))))
                _save_pool(pool, args)
        elif args.text:
            sys.stdout.write(format_program(program))
        else:
            _json(program.to_dict())
        return

    programs = compile_programs(_read(args.file), source_name=_source_name(args.file))
    if args.action == "compile":
        artifacts = [program.to_dict() for program in programs.values()]
        _json(artifacts[0] if len(artifacts) == 1 else artifacts)
    elif args.action == "format":
        sys.stdout.write("\n".join(map(format_program, programs.values())))
    else:
        if args.name not in programs:
            raise ValueError(f"unknown program {args.name!r}")
        with _make_pool(args) as pool:
            _json(list(map(format_decimal, programs[args.name].evaluate(pool, args.values))))
            _save_pool(pool, args)


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    is_script = bool(argv) and argv[0] not in {"tree", "program", "expr", "-h", "--help"}
    if is_script:
        parser = argparse.ArgumentParser(prog="blind_tipl.compiler")
        parser.add_argument("file")
        parser.add_argument("--no-optimize", dest="optimize", action="store_false")
        parser.add_argument("--unbounded", action="store_true")
        parser.add_argument("--db", metavar="SQLITE")
        args = parser.parse_args(argv)
        try:
            _run_script_cmd(args)
        except (ValueError, OSError, RuntimeError) as exc:
            parser.exit(2, f"{parser.prog}: {exc}\n")
        return 0

    parser = argparse.ArgumentParser(prog="blind_tipl.compiler")
    kinds = parser.add_subparsers(dest="kind", required=True)
    tree = kinds.add_parser("tree").add_subparsers(dest="action", required=True)
    for action in ("compile", "format"):
        tree.add_parser(action).add_argument("file")
    tree.add_parser("decompile").add_argument("pid")

    prog = kinds.add_parser("program").add_subparsers(dest="action", required=True)
    for action in ("compile", "format"):
        prog.add_parser(action).add_argument("file")
    run_p = prog.add_parser("run")
    run_p.add_argument("file")
    run_p.add_argument("name")
    run_p.add_argument("values", nargs="*", type=parse_decimal)
    run_p.add_argument("--unbounded", action="store_true")
    run_p.add_argument("--db", metavar="SQLITE")

    expr = kinds.add_parser("expr").add_subparsers(dest="action", required=True)
    for action in ("compile", "run"):
        cmd = expr.add_parser(action)
        cmd.add_argument("file", nargs="?")
        cmd.add_argument("expression")
        cmd.add_argument("--no-optimize", dest="optimize", action="store_false")
        if action == "compile":
            cmd.add_argument("--name", default="$result")
            cmd.add_argument("--text", action="store_true")
        else:
            cmd.add_argument("--unbounded", action="store_true")
            cmd.add_argument("--db", metavar="SQLITE")

    args = parser.parse_args(argv)
    try:
        _run_subcommand(args)
    except (ValueError, OSError, RuntimeError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
