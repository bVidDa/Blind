"""Compile closed numeric expressions to a single PID program."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from .codec import remap_tree
from .decimal_io import is_decimal, parse_decimal
from .programs import Program, make_program
from .syntax import CompileError, Token, Tokens, is_name, is_program_name


@dataclass(slots=True)
class _PendingCall:
    program: Program
    name: Token
    arguments: int = 0


@dataclass(frozen=True, slots=True)
class _Invoke:
    program: Program
    output: int | None


@dataclass(frozen=True, slots=True)
class _Result:
    index: int


@dataclass(frozen=True, slots=True)
class _Global:
    name: str
    index: int


def _output_index(tokens: Tokens, name: Token, count: int) -> int | None:
    selector, output = name, None
    if tokens.accept(".") is not None:
        selector = tokens.take()
        if not is_decimal(selector.text):
            raise CompileError("expected a decimal output index after '.'", selector)
        output = parse_decimal(selector.text)
    if not count:
        raise CompileError(f"{name.text} has no outputs", name)
    if output is not None and output >= count:
        raise CompileError(f"output index outside the {count} outputs of {name.text}", selector)
    return output


def _close_call(call: _PendingCall, tokens: Tokens) -> _Invoke:
    program, name = call.program, call.name
    arity = len(program.parameters)
    if call.arguments != arity:
        raise CompileError(f"{name.text} expects {arity} arguments, got {call.arguments}", name)
    return _Invoke(program, _output_index(tokens, name, len(program.outputs)))


def read_expression(
    tokens: Tokens,
    programs: Mapping[str, Program],
    globals: Mapping[str, int] | None = None,
) -> tuple:
    sizes = {} if globals is None else globals
    frames: list[_PendingCall] = []
    actions: list = []
    while True:
        token = tokens.take()
        if is_decimal(token.text):
            actions.append(parse_decimal(token.text))
        elif is_program_name(token.text):
            if tokens.accept("(") is not None:
                program = programs.get(token.text)
                if program is None:
                    raise CompileError(
                        f"unknown program {token.text}; define or import it before calling it",
                        token,
                    )
                call = _PendingCall(program, token)
                if tokens.accept(")") is None:
                    frames.append(call)
                    continue
                actions.append(_close_call(call, tokens))
            else:
                count = sizes.get(token.text)
                if count is None:
                    if token.text in programs:
                        raise CompileError(f"program {token.text} requires parentheses", token)
                    raise CompileError(f"unknown global variable {token.text}", token)
                output = _output_index(tokens, token, count)
                actions.append(_Global(token.text, 0 if output is None else output))
        else:
            if is_name(token.text):
                raise CompileError(
                    "expected a program or global variable name starting with '$'", token
                )
            raise CompileError("expected a decimal literal, program call or global variable", token)

        while frames:
            call = frames[-1]
            call.arguments += 1
            if tokens.accept(",") is not None:
                break
            tokens.expect(")")
            frames.pop()
            actions.append(_close_call(call, tokens))
        else:
            return tuple(actions)


def expression_width(actions) -> int:
    last = actions[-1]
    return len(last.program.outputs) if isinstance(last, _Invoke) and last.output is None else 1


def compile_parsed_expression(
    actions,
    *,
    name: str = "$result",
    optimize: bool = True,
    all_outputs: bool = False,
    globals: Mapping[str, tuple[int, ...]] | None = None,
) -> Program:
    if globals is not None:
        actions = tuple(
            globals[action.name][action.index] if isinstance(action, _Global) else action
            for action in actions
        )
    if isinstance(actions[-1], int):
        value = actions[0]
        if optimize:
            sources = (0, 1) if value else (0,)
            tree, constants = ((sources, (), ()),), ((0, value),) if value else ()
            return make_program(name, tree, constants=constants, outputs=(0,))
        constants = ((0, value),) if value else ()
        tree = (((0,), (), (1,)),)
        return make_program(name, tree, constants=constants, outputs=(1,))

    tree, constants, pending = [], [], []
    next_index = 0
    for position, action in enumerate(actions):
        if isinstance(action, int):
            pending.append(action)
            continue
        program = action.program
        arity = len(program.parameters)
        bindings = {}
        if arity:
            bindings = dict(zip(program.parameters, pending[-arity:]))
            del pending[-arity:]
        labels: dict[int, int] = {}
        for local in range(program.width):
            argument = bindings.get(local)
            if isinstance(argument, _Result):
                labels[local] = argument.index
                continue
            labels[local] = next_index
            if argument:
                constants.append((next_index, argument))
            next_index += 1
        constants.extend((labels[local], value) for local, value in program.constants)
        tree.extend(remap_tree(program.tree, labels))
        selected = 0 if action.output is None else action.output
        result = labels[program.outputs[selected]]
        if position == len(actions) - 1:
            outputs = (
                tuple(labels[output] for output in program.outputs)
                if all_outputs and action.output is None
                else (result,)
            )
        else:
            pending.append(_Result(result))

    encoded = None
    if optimize:
        from .optimize import minimize

        tree, constants, outputs, encoded = minimize(tuple(tree), constants, outputs)
        constants = tuple(constants)
    return make_program(name, tree, constants=constants, outputs=outputs, encoded=encoded)


def compile_expression(
    source: str,
    programs: Mapping[str, Program],
    *,
    name: str = "$result",
    optimize: bool = True,
    globals: Mapping[str, tuple[int, ...]] | None = None,
    all_outputs: bool = False,
) -> Program:
    tokens = Tokens(source)
    sizes = None if globals is None else {key: len(values) for key, values in globals.items()}
    actions = read_expression(tokens, programs, sizes)
    tokens.expect("")
    return compile_parsed_expression(
        actions,
        name=name,
        optimize=optimize,
        all_outputs=all_outputs,
        globals=globals,
    )


def evaluate_parsed_expression(
    actions,
    pool,
    *,
    all_outputs: bool = False,
    globals: Mapping[str, tuple[int, ...]] | None = None,
    max_instructions: int | None = None,
) -> tuple[int, ...]:
    """Evaluate parsed expression RPN actions directly using each Program's PID."""
    if not actions:
        raise ValueError("empty expression")
    stack: list[int] = []
    last = len(actions) - 1
    for position, action in enumerate(actions):
        if isinstance(action, int):
            stack.append(action)
        elif isinstance(action, _Global):
            if globals is None:
                raise KeyError(action.name)
            stack.append(globals[action.name][action.index])
        else:
            program = action.program
            arity = len(program.parameters)
            if arity:
                args = stack[-arity:]
                del stack[-arity:]
            else:
                args = ()
            result = program.evaluate(pool, args, max_instructions=max_instructions)
            if position == last:
                if all_outputs and action.output is None:
                    return result
                return (result[0 if action.output is None else action.output],)
            stack.append(result[0 if action.output is None else action.output])
    if len(stack) != 1:
        raise ValueError("invalid expression actions")
    return (stack[0],)


def evaluate_expression(
    source: str,
    programs: Mapping[str, Program],
    pool,
    *,
    globals: Mapping[str, tuple[int, ...]] | None = None,
    all_outputs: bool = False,
    max_instructions: int | None = None,
) -> tuple[int, ...]:
    """Parse and evaluate a closed `.xd` expression directly against `pool`."""
    tokens = Tokens(source)
    sizes = None if globals is None else {key: len(values) for key, values in globals.items()}
    actions = read_expression(tokens, programs, sizes)
    tokens.expect("")
    return evaluate_parsed_expression(
        actions,
        pool,
        all_outputs=all_outputs,
        globals=globals,
        max_instructions=max_instructions,
    )
