"""Named `.xd` programs, initialization vectors, and direct Rust Pool evaluation."""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from operator import index as op_index
from weakref import WeakKeyDictionary

from .codec import FORMAT_ID, _tree_lines, encode, read_tree, remap_tree
from .decimal_io import format_decimal, is_decimal, parse_decimal
from .syntax import CompileError, Tokens, is_name, is_program_name

_ANALYZED_CACHE: WeakKeyDictionary[object, dict[tuple[int, int | None], object]] = WeakKeyDictionary()


@dataclass(frozen=True, slots=True)
class Program:
    name: str
    pid: int
    tree: tuple = field(compare=False, repr=False)
    width: int
    parameters: tuple[int, ...]
    constants: tuple[tuple[int, int], ...]
    outputs: tuple[int, ...]

    def initial_values(self, args=()) -> tuple[int, ...]:
        if not isinstance(args, (tuple, list)):
            args = tuple(args)
        if len(args) != len(self.parameters):
            raise ValueError(f"{self.name} expects {len(self.parameters)} arguments, got {len(args)}")
        values = [0] * self.width
        for index, value in self.constants:
            values[index] = value
        for index, value in zip(self.parameters, args):
            if type(value) is not int or value < 0:
                raise ValueError("program arguments must be nonnegative integers")
            values[index] = value
        return tuple(values)

    def _analyzed(
        self,
        pool,
        max_instructions: int | None,
        *,
        use_cache: bool = True,
    ):
        if not use_cache or getattr(pool, "_ptr", True) is None:
            return pool.analyze(self.pid, max_instructions=max_instructions)
        mi = (
            None
            if max_instructions is None
            else (max_instructions if type(max_instructions) is int else op_index(max_instructions))
        )
        key = (self.pid, mi)
        try:
            by_pid = _ANALYZED_CACHE.get(pool)
            if by_pid is None:
                by_pid = {}
                _ANALYZED_CACHE[pool] = by_pid
        except TypeError:
            return pool.analyze(self.pid, max_instructions=max_instructions)
        analyzed = by_pid.get(key)
        if analyzed is None:
            analyze = getattr(pool, "_analyze_for_cache", pool.analyze)
            analyzed = analyze(self.pid, max_instructions=mi)
            by_pid[key] = analyzed
        return analyzed

    def evaluate(
        self,
        pool,
        args=(),
        *,
        max_instructions: int | None = None,
        use_cache: bool = True,
    ) -> tuple[int, ...]:
        initial = self.initial_values(args)
        analyzed = self._analyzed(pool, max_instructions, use_cache=use_cache)
        values = analyzed.apply(initial, steps=1)
        outputs = self.outputs
        n_out = len(outputs)
        if n_out == 1:
            return (values[outputs[0]],)
        if n_out == 2:
            return (values[outputs[0]], values[outputs[1]])
        if not n_out:
            return ()
        return tuple(values[index] for index in outputs)

    def to_dict(self) -> dict:
        return {
            "format": "pid-program-v1",
            "codec": FORMAT_ID,
            "name": self.name,
            "pid": format_decimal(self.pid),
            "width": self.width,
            "parameters": list(self.parameters),
            "constants": [[index, format_decimal(value)] for index, value in self.constants],
            "outputs": list(self.outputs),
        }


@lru_cache(maxsize=256)
def _make_program_cached(
    name: str,
    tree: tuple,
    parameters: tuple,
    constants: tuple,
    outputs: tuple,
) -> Program:
    pid, indices = encode(tree)
    canonical = remap_tree(tree, indices, canonical=True)
    return Program(
        name,
        pid,
        canonical,
        len(indices),
        tuple(indices[v] for v in parameters),
        tuple(sorted((indices[v], value) for v, value in constants if value)),
        tuple(indices[v] for v in outputs),
    )


def make_program(name: str, tree, parameters=(), constants=(), outputs=(), *, encoded=None) -> Program:
    if not is_program_name(name):
        raise ValueError("invalid program name")
    parameters = parameters if type(parameters) is tuple else tuple(parameters)
    constants = constants if type(constants) is tuple else tuple(constants)
    outputs = outputs if type(outputs) is tuple else tuple(outputs)
    if encoded is None:
        try:
            return _make_program_cached(name, tree, parameters, constants, outputs)
        except TypeError:
            pass
    pid, indices = encode(tree) if encoded is None else encoded
    canonical = remap_tree(tree, indices, canonical=True)
    return Program(
        name,
        pid,
        canonical,
        len(indices),
        tuple(indices[v] for v in parameters),
        tuple(sorted((indices[v], value) for v, value in constants if value)),
        tuple(indices[v] for v in outputs),
    )


def _name_list(tokens: Tokens, end: str) -> list:
    accept = tokens.accept
    if accept(end) is not None:
        return []
    take = tokens.take
    result = []
    append = result.append
    while True:
        token = take()
        if not is_name(token.text):
            raise CompileError("expected a variable name", token)
        append(token)
        if accept(",") is None:
            tokens.expect(end)
            return result


def _unique(tokens, known: dict, message: str) -> None:
    for token in tokens:
        text = token.text
        earlier = known.get(text)
        if earlier is not None:
            raise CompileError(f"{message} {text!r} (first at {earlier.location})", token)
        known[text] = token


def _tree_instruction_count(tree: tuple) -> int:
    count = 0
    stack = [tree]
    while stack:
        for node in stack.pop():
            count += 1
            if type(node) is not tuple:
                stack.append(node.body)
    return count


def read_program(tokens: Tokens, *, work_limit: int | None = None):
    expect = tokens.expect
    take = tokens.take
    peek = tokens.peek
    start = expect("program")
    name = take()
    if not is_program_name(name.text):
        raise CompileError("expected a program name starting with '$'", name)
    expect("(")
    parameters = _name_list(tokens, ")")
    initialized: dict = {}
    _unique(parameters, initialized, "duplicate parameter")
    expect("{")

    outputs, constants = None, []
    while is_decimal(peek().text):
        key = take()
        value = parse_decimal(key.text)
        expect("=")
        expect("[")
        group = _name_list(tokens, "]")
        if value == 0:
            if outputs is not None or constants:
                raise CompileError("outputs may be declared once, before positive constants", key)
            outputs = group
        else:
            if not group:
                raise CompileError("a positive constant needs at least one variable", key)
            _unique(group, initialized, "variable already has an initial value")
            constants.extend((variable, value) for variable in group)

    tree, labels = read_tree(tokens, "}")
    expect("}")
    if work_limit is not None and _tree_instruction_count(tree) > work_limit:
        raise CompileError("compiler preparation instruction limit exceeded", start)

    param_coords = []
    for token in parameters:
        idx = labels.get(token.text)
        if idx is None:
            raise CompileError(f"variable {token.text!r} does not appear in the tree", token)
        param_coords.append(idx)

    const_coords = []
    for token, value in constants:
        idx = labels.get(token.text)
        if idx is None:
            raise CompileError(f"variable {token.text!r} does not appear in the tree", token)
        const_coords.append((idx, value))

    out_coords = []
    if outputs:
        for token in outputs:
            idx = labels.get(token.text)
            if idx is None:
                raise CompileError(f"variable {token.text!r} does not appear in the tree", token)
            out_coords.append(idx)

    return name, make_program(
        name.text,
        tree,
        tuple(param_coords),
        tuple(const_coords),
        tuple(out_coords),
    )


def compile_program(source: str) -> Program:
    tokens = Tokens(source)
    _, program = read_program(tokens)
    tokens.expect("")
    return program


def compile_programs(source: str, *, source_name: str | None = None, allow_empty: bool = False):
    tokens = Tokens(source, source_name)
    if not allow_empty and not tokens.peek().text:
        raise CompileError("expected a program definition", tokens.peek())
    programs = read_definitions(tokens)
    tokens.expect("")
    return programs


def read_definitions(tokens: Tokens) -> dict[str, Program]:
    programs: dict[str, Program] = {}
    names: dict[str, object] = {}
    peek = tokens.peek
    while peek().text == "program":
        name, program = read_program(tokens)
        earlier = names.get(name.text)
        if earlier is not None:
            raise CompileError(
                f"duplicate program {name.text!r} (first at {earlier.location})", name
            )
        names[name.text] = name
        programs[name.text] = program
    return programs


def _index_list(indices) -> str:
    return ",".join(map(format_decimal, indices))


def format_program(program: Program | str) -> str:
    if isinstance(program, str):
        program = compile_program(program)
    lines = [f"program {program.name}({_index_list(program.parameters)}) {{"]
    if program.outputs:
        lines.append(f"\t0=[{_index_list(program.outputs)}]")
    groups: dict[int, list[int]] = {}
    for index, value in program.constants:
        groups.setdefault(value, []).append(index)
    for value, indices in sorted(groups.items()):
        lines.append(f"\t{format_decimal(value)}=[{_index_list(indices)}]")
    lines.extend(_tree_lines(program.tree, indent=1))
    lines.append("}")
    return "\n".join(lines) + "\n"
