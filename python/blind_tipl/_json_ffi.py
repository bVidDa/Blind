"""Shared ctypes JSON-FFI dispatch and input-normalization helpers."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable
from typing import Any

from ._bridge import Limits, _check_int
from ._native import get_native

_I64_MIN = -(1 << 63)
_I64_MAX = (1 << 63) - 1
_U32_MAX = (1 << 32) - 1
_U64_MAX = (1 << 64) - 1
_U128_MAX = (1 << 128) - 1
_DEFAULT_LIMITS = Limits()


def _call_json_query(symbol: str, payload: dict[str, Any]) -> Any:
    nat = get_native()
    fn = getattr(nat.lib, symbol)
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


def _check_i64(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} entries must be integers")
    if val < _I64_MIN or val > _I64_MAX:
        raise ValueError(f"{name} entry must fit in i64")
    return int(val)


def _norm_dec(val: int | str, name: str, min_val: int = 0) -> str:
    if isinstance(val, bool):
        raise TypeError(f"{name} must be an integer or decimal string")
    if isinstance(val, int):
        if val < min_val:
            raise ValueError(f"{name} must be >= {min_val}")
        return str(val)
    if isinstance(val, str):
        s = val.strip()
        if not s or not s.isdigit():
            raise ValueError(f"invalid {name}: {val!r}")
        if int(s) < min_val:
            raise ValueError(f"{name} must be >= {min_val}")
        return s
    raise TypeError(f"{name} must be an integer or decimal string")


def _norm_u64(val: int | str, name: str, min_val: int = 0) -> int:
    s = _norm_dec(val, name, min_val)
    out = int(s)
    if out > _U64_MAX:
        raise ValueError(f"{name} exceeds u64")
    return out


def _norm_limits(limits: Any) -> Any:
    if limits is None:
        return None
    if isinstance(limits, str):
        return limits
    if isinstance(limits, Limits):
        return {
            "max_depth": limits.max_depth,
            "max_deltas": limits.max_deltas,
            "max_variables": limits.max_variables,
            "max_children": limits.max_children,
        }
    raise TypeError(
        "limits must be 'l0', 'l1', 'd0', 'l1h1_d0', 'canonical', Limits, or None"
    )


def _norm_nat_seq(seq: Iterable[Any], name: str) -> list[str]:
    if isinstance(seq, str):
        raise TypeError(f"{name} must be an iterable of nonnegative integers or decimal strings")
    out: list[str] = []
    for item in seq:
        if isinstance(item, bool):
            raise TypeError(f"{name} entries must be nonnegative integers")
        if isinstance(item, int):
            if item < 0:
                raise ValueError(f"{name} entries must be >= 0")
            out.append(str(item))
        elif isinstance(item, str):
            s = item.strip()
            if not s or not s.isdigit():
                raise ValueError(f"invalid {name} entry: {item!r}")
            out.append(s)
        else:
            raise TypeError(f"{name} entries must be nonnegative integers")
    return out


def _norm_program(program: Any, *, allow_ops: bool = True) -> str | list[list[list[int]]]:
    if isinstance(program, bool):
        raise TypeError(
            "program must be a positive PID or a sequence of (sources, guards, targets) ops"
            if allow_ops
            else "pid must be a positive integer or decimal string"
        )
    if isinstance(program, int):
        if program < 1:
            raise ValueError("pid must be >= 1")
        return str(program)
    if isinstance(program, str):
        s = program.strip()
        if not s or not s.isdigit() or int(s) < 1:
            raise ValueError(f"invalid pid: {program!r}")
        return s
    if not allow_ops:
        raise TypeError("pid must be a positive integer or decimal string")
    ops_out: list[list[list[int]]] = []
    for row in program:
        triple = list(row)
        if len(triple) != 3:
            raise ValueError("each op must be a (sources, guards, targets) triple")
        ops_out.append([[_check_int(v, "var", 0) for v in part] for part in triple])
    return ops_out


def _norm_pairs(
    pairs: Iterable[tuple[Iterable[int], Iterable[int | None]]],
) -> list[list[list[int | None]]]:
    norm_pairs: list[list[list[int | None]]] = []
    for pair in pairs:
        items = list(pair)
        if len(items) != 2:
            raise ValueError("each pair must have 2 vectors (in, out)")
        inp: list[int | None] = []
        for x in items[0]:
            v = _check_int(x, "pairs input", 0)
            if v > _U64_MAX:
                raise OverflowError("pairs input exceeds u64")
            inp.append(v)
        out: list[int | None] = []
        for x in items[1]:
            if x is None:
                out.append(None)
            else:
                v = _check_int(x, "pairs output", 0)
                if v > _U64_MAX:
                    raise OverflowError("pairs output exceeds u64")
                out.append(v)
        norm_pairs.append([inp, out])
    return norm_pairs


def _atlas_payload(p0: int | str, count: int, limits: str) -> dict[str, Any]:
    p0_s = _norm_dec(p0, "p0", 1)
    if int(p0_s) > _U128_MAX:
        raise ValueError("p0 exceeds u128")
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    return {"p0": p0_s, "count": cnt, "limits": str(limits)}
