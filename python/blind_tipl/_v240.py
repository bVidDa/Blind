"""ctypes fallback wrappers for Blind v2.4.0 (Waves 73-75) with 100% PyO3 parity."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable
from typing import Any

from ._bridge import Limits, _check_int
from ._native import get_native

_U64_MAX = (1 << 64) - 1


def _norm_u64(val: int | str, name: str, min_val: int = 0) -> int:
    if isinstance(val, bool):
        raise TypeError(f"{name} must be an integer or decimal string")
    if isinstance(val, int):
        out = val
    elif isinstance(val, str):
        s = val.strip()
        if not s or not s.isdigit():
            raise ValueError(f"invalid {name}: {val!r}")
        out = int(s)
    else:
        raise TypeError(f"{name} must be an integer or decimal string")
    if out < min_val:
        raise ValueError(f"{name} must be >= {min_val}")
    if out > _U64_MAX:
        raise ValueError(f"{name} exceeds u64")
    return out


def _norm_opt_usize(val: int | None, name: str) -> int | None:
    if val is None:
        return None
    out = _check_int(val, name, 0)
    if out > _U64_MAX:
        raise ValueError(f"{name} exceeds usize")
    return out


def _norm_opt_bool(val: bool | None, name: str) -> bool | None:
    if val is None:
        return None
    if not isinstance(val, bool):
        raise TypeError(f"{name} must be a bool or None")
    return val


def _norm_pid_dec(pid: int | str) -> str:
    if isinstance(pid, bool):
        raise TypeError("pid must be a positive integer or decimal string")
    if isinstance(pid, int):
        if pid < 1:
            raise ValueError("pid must be >= 1")
        return str(pid)
    if isinstance(pid, str):
        s = pid.strip()
        if not s or not s.isdigit() or int(s) < 1:
            raise ValueError(f"invalid pid: {pid!r}")
        return str(int(s))
    raise TypeError("pid must be a positive integer or decimal string")


def _norm_state_dec(state: Iterable[int | str]) -> list[str]:
    if isinstance(state, str):
        raise TypeError("state must be an iterable of nonnegative integers or decimal strings")
    out: list[str] = []
    for item in state:
        if isinstance(item, bool):
            raise TypeError("state entries must be nonnegative integers")
        if isinstance(item, int):
            if item < 0:
                raise ValueError("state entries must be >= 0")
            out.append(str(item))
        elif isinstance(item, str):
            s = item.strip()
            if not s or not s.isdigit():
                raise ValueError(f"invalid state entry: {item!r}")
            out.append(str(int(s)))
        else:
            raise TypeError("state entries must be nonnegative integers")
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
    raise TypeError("limits must be 'l0', 'd0', 'canonical', Limits, or None")


def _call_json_query(symbol: str, payload: dict[str, Any]) -> Any:
    nat = get_native()
    fn = getattr(nat.lib, symbol)
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


def render_macro_pyramid(
    p0: int | str,
    total_span: int | str,
    num_tiles: int = 32,
    *,
    sample_per_tile: int = 64,
    include_phase_sample: bool = False,
) -> dict[str, Any]:
    """Render a macro-scale Grand Table pyramid over L0 PIDs `[p0, p0 + total_span)`."""
    if not isinstance(include_phase_sample, bool):
        raise TypeError("include_phase_sample must be a bool")
    return _call_json_query(
        "blind_render_macro_pyramid_json",
        {
            "p0": _norm_u64(p0, "p0", 1),
            "total_span": _norm_u64(total_span, "total_span", 0),
            "num_tiles": _check_int(num_tiles, "num_tiles", 0),
            "sample_per_tile": _check_int(sample_per_tile, "sample_per_tile", 0),
            "include_phase_sample": include_phase_sample,
        },
    )


def query_programs(
    start: int | str,
    count: int | str,
    *,
    prime_only: bool = True,
    min_width: int | None = None,
    max_width: int | None = None,
    min_ops: int | None = None,
    max_ops: int | None = None,
    zero_test_only: bool = False,
    monotone_only: bool = False,
    require_delta: bool | None = None,
    require_guard: bool | None = None,
    require_phase_mixed: bool = False,
    require_never_all: bool = False,
    require_age_tube: bool = False,
    stop_variable: int = 0,
    limit: int = 64,
) -> dict[str, Any]:
    """Structured program search over L0 PIDs `[start, start + count)`."""
    return _call_json_query(
        "blind_query_programs_json",
        {
            "start": _norm_u64(start, "start", 1),
            "count": _norm_u64(count, "count", 0),
            "prime_only": bool(prime_only),
            "min_width": _norm_opt_usize(min_width, "min_width"),
            "max_width": _norm_opt_usize(max_width, "max_width"),
            "min_ops": _norm_opt_usize(min_ops, "min_ops"),
            "max_ops": _norm_opt_usize(max_ops, "max_ops"),
            "zero_test_only": bool(zero_test_only),
            "monotone_only": bool(monotone_only),
            "require_delta": _norm_opt_bool(require_delta, "require_delta"),
            "require_guard": _norm_opt_bool(require_guard, "require_guard"),
            "require_phase_mixed": bool(require_phase_mixed),
            "require_never_all": bool(require_never_all),
            "require_age_tube": bool(require_age_tube),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limit": _check_int(limit, "limit", 0),
        },
    )


def trace_genealogy(
    pid: int | str,
    state: Iterable[int | str],
    *,
    stop_variable: int = 0,
    limits: Any = "l0",
    past_depth: int = 4,
    max_past_nodes: int = 32,
    future_steps: int = 8,
) -> dict[str, Any]:
    """Trace the unified past-age, phase-atlas, fate, and ancestor/future genealogy graph."""
    return _call_json_query(
        "blind_trace_genealogy_json",
        {
            "pid": _norm_pid_dec(pid),
            "state": _norm_state_dec(state),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
            "past_depth": _check_int(past_depth, "past_depth", 0),
            "max_past_nodes": _check_int(max_past_nodes, "max_past_nodes", 0),
            "future_steps": _check_int(future_steps, "future_steps", 0),
        },
    )


def build_universal_cts_l0(*, lean4: bool = False) -> dict[str, Any]:
    """Build the 785-bit guardless Universal Cyclic Tag System L0 record (with optional Lean 4 proof)."""
    return _call_json_query(
        "blind_build_universal_cts_l0_json",
        {"lean4": bool(lean4)},
    )


def eval_universal_cts_l0(
    productions: Iterable[str],
    init_bits: str,
    *,
    max_steps: int = 50000,
) -> dict[str, Any]:
    """Evaluate a Cyclic Tag System `(productions, init_bits)` on the fixed Universal CTS L0 PID."""
    if isinstance(productions, str):
        raise TypeError("productions must be an iterable of binary strings")
    prod_list: list[str] = []
    for item in productions:
        if not isinstance(item, str):
            raise TypeError("productions entries must be strings")
        prod_list.append(item)
    if not isinstance(init_bits, str):
        raise TypeError("init_bits must be a string")
    return _call_json_query(
        "blind_eval_universal_cts_l0_json",
        {
            "productions": prod_list,
            "init_bits": init_bits,
            "max_steps": _check_int(max_steps, "max_steps", 0),
        },
    )


def compile_tipl_source(
    source: str,
    *,
    limits: Any = "canonical",
    reduce_l1: bool = False,
) -> dict[str, Any]:
    """Compile readable TIPL source into a canonical `pid-tree-v1` program report."""
    if not isinstance(source, str):
        raise TypeError("source must be a string")
    return _call_json_query(
        "blind_compile_tipl_source_json",
        {
            "source": source,
            "limits": _norm_limits(limits),
            "reduce_l1": bool(reduce_l1),
        },
    )
