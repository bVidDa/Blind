"""Textual `.xd` trees connected directly to the Rust `pid-tree-v1` codec."""

from __future__ import annotations

from .. import FORMAT_ID, Call, decode, encode
from .decimal_io import format_decimal
from .syntax import CompileError, Tokens, is_name

if FORMAT_ID != "pid-tree-v1":
    raise RuntimeError(f"unsupported PID codec {FORMAT_ID!r}")


def _fields(row) -> str:
    fields = [",".join(map(format_decimal, role)) for role in row]
    while not fields[-1]:
        fields.pop()
    return "|".join(fields)


def _tree_lines(tree, indent: int = 0) -> list[str]:
    stack = [(iter(tree), indent, False)]
    lines: list[str] = []
    while stack:
        rows, level, close = stack[-1]
        node = next(rows, None)
        if node is None:
            stack.pop()
            if close:
                lines[-1] += "]"
            continue
        prefix = "\t" * level
        if not isinstance(node, Call):
            lines.append(f"{prefix}({_fields(node)})")
            continue
        header = f"{prefix}[{_fields(node.header)}"
        if any(isinstance(child, Call) for child in node.body):
            lines.append(header)
            stack.append((iter(node.body), level + 1, True))
        else:
            body = " ".join(f"({_fields(child)})" for child in node.body)
            lines.append(f"{header} {body}]")
    return lines


def decompile(pid: int) -> str:
    return "\n".join(_tree_lines(decode(pid))) + "\n"


def _read_row(tokens: Tokens, names: dict[str, int], blocked: dict, call: bool):
    limits = (1, 1, 1) if call else (2, 2, 2)
    roles, seen, controls = [], {}, {}
    for role, maximum in enumerate(limits):
        group = []
        if role == 0 or is_name(tokens.peek().text):
            while True:
                token = tokens.take()
                if not is_name(token.text):
                    raise CompileError("expected a variable name", token)
                if len(group) == maximum:
                    raise CompileError("too many variables in this role", token)
                if token.text in seen:
                    previous = seen[token.text]
                    raise CompileError(
                        f"duplicate variable {token.text!r} in instruction (first at {previous.line}:{previous.column})",
                        token,
                    )
                if token.text in blocked:
                    ancestor = blocked[token.text]
                    raise CompileError(
                        f"ancestor control {token.text!r} is inaccessible (declared at {ancestor.line}:{ancestor.column})",
                        token,
                    )
                seen[token.text] = token
                if call and role != 1:
                    controls[token.text] = token
                group.append(names.setdefault(token.text, len(names)))
                if tokens.accept(",") is None:
                    break
        roles.append(tuple(group))
        if role == 2 or tokens.accept("|") is None:
            break
    return tuple(roles) + ((),) * (3 - len(roles)), controls


def read_tree(tokens: Tokens, end: str = ""):
    names: dict[str, int] = {}
    blocked: dict = {}
    stack: list = [(None, [], ())]
    while True:
        header, body, controls = stack[-1]
        token = tokens.peek()
        if token.text == ("]" if header is not None else end):
            if not body:
                raise CompileError("each tree and child body must be nonempty", token)
            if header is None:
                return tuple(body), names
            tokens.take()
            stack.pop()
            for name in controls:
                del blocked[name]
            stack[-1][1].append(Call(header, tuple(body)))
        elif tokens.accept("(") is not None:
            row, _ = _read_row(tokens, names, blocked, False)
            tokens.expect(")")
            body.append(row)
        elif tokens.accept("[") is not None:
            row, controls = _read_row(tokens, names, blocked, True)
            blocked.update(controls)
            stack.append((row, [], controls))
        else:
            if token.text == "import":
                raise CompileError("place import statements outside program bodies", token)
            closer = "]" if header is not None else end
            hint = f" or {closer!r}" if closer else ""
            raise CompileError(f"expected an instruction{hint}", token)


def compile_tree(source: str, *, source_name: str | None = None):
    tokens = Tokens(source, source_name)
    tree, names = read_tree(tokens)
    tokens.expect("")
    pid, positions = encode(tree)
    return pid, {name: positions[label] for name, label in names.items()}


def format_tree(source: str, *, source_name: str | None = None) -> str:
    return decompile(compile_tree(source, source_name=source_name)[0])


def _canonical_role(role: tuple[int, ...], indices: dict[int, int]) -> tuple[int, ...]:
    if not role:
        return ()
    first = indices[role[0]]
    if len(role) == 1:
        return (first,)
    second = indices[role[1]]
    return (first, second) if first < second else (second, first)


def remap_tree(tree, name_to_name: dict[int, int], *, canonical: bool = False):
    stack = [(iter(tree), [], None)]
    while True:
        rows, body, header = stack[-1]
        node = next(rows, None)
        if node is None:
            built = tuple(body)
            stack.pop()
            if not stack:
                return built
            stack[-1][1].append(Call(header, built))
        else:
            row = node.header if isinstance(node, Call) else node
            if canonical:
                sources, guards, targets = row
                mapped = (
                    _canonical_role(sources, name_to_name),
                    _canonical_role(guards, name_to_name),
                    _canonical_role(targets, name_to_name),
                )
            else:
                mapped = tuple(tuple(name_to_name[v] for v in role) for role in row)
            if isinstance(node, Call):
                stack.append((iter(node.body), [], mapped))
            else:
                body.append(mapped)
