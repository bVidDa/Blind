"""ctypes fallback wrappers for La Gran Tabla windows, cell inspection, pyramids, and genealogy."""

from __future__ import annotations

import base64
from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._json_ffi import _U64_MAX, _call_json_query, _norm_dec, _norm_limits, _norm_u64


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


def render_table_window(
    p0: int | str = "1",
    s0: int | str = "1",
    rows: int = 64,
    cols: int = 64,
    coord: str = "godel",
    mode: str = "one_step",
    horizon: int = 1,
    limits: str = "l0",
    prime_only: bool = False,
    morton_width: int = 4,
    as_bytes: bool = False,
) -> dict[str, Any]:
    """Render an exact 2D window of La Gran Tabla (Godel p-adic or Morton Z-order)."""
    hor = _check_int(horizon, "horizon", 0)
    if hor > _U64_MAX:
        raise ValueError("horizon exceeds u64")
    payload = {
        "p0": _norm_dec(p0, "p0", 1),
        "s0": _norm_dec(s0, "s0", 0),
        "rows": _check_int(rows, "rows", 0),
        "cols": _check_int(cols, "cols", 0),
        "coord": str(coord),
        "mode": str(mode),
        "horizon": hor,
        "limits": str(limits),
        "prime_only": bool(prime_only),
        "morton_width": _check_int(morton_width, "morton_width", 1),
    }
    if as_bytes:
        rep = _call_json_query("blind_render_table_window_b64_json", payload)
        rep["codes"] = base64.b64decode(rep.pop("codes_b64"))
        rep["magnitudes"] = base64.b64decode(rep.pop("magnitudes_b64"))
        return rep
    return _call_json_query("blind_render_table_window_json", payload)


def inspect_table_cell(
    pid: int | str = "1",
    s: int | str = "1",
    coord: str = "godel",
    horizon: int = 1,
    limits: str = "l0",
    morton_width: int = 4,
    mode: str | None = None,
) -> dict[str, Any]:
    """Deep exact mathematical inspection of a single cell (pid, s) on La Gran Tabla."""
    hor = _check_int(horizon, "horizon", 0)
    if hor > _U64_MAX:
        raise ValueError("horizon exceeds u64")
    payload: dict[str, Any] = {
        "pid": _norm_dec(pid, "pid", 1),
        "s": _norm_dec(s, "s", 0),
        "coord": str(coord),
        "horizon": hor,
        "limits": str(limits),
        "morton_width": _check_int(morton_width, "morton_width", 1),
    }
    if mode is not None:
        payload["mode"] = str(mode)
    return _call_json_query("blind_inspect_table_cell_json", payload)


def render_macro_pyramid(
    p0: int | str,
    total_span: int | str,
    num_tiles: int = 32,
    *,
    sample_per_tile: int = 64,
    include_phase_sample: bool = False,
    limits: Any = "l0",
) -> dict[str, Any]:
    """Render a macro-scale Grand Table pyramid over PIDs `[p0, p0 + total_span)`."""
    if not isinstance(include_phase_sample, bool):
        raise TypeError("include_phase_sample must be a bool")
    norm_lim = "canonical" if limits is None else _norm_limits(limits)
    rep = _call_json_query(
        "blind_render_macro_pyramid_json",
        {
            "p0": _norm_u64(p0, "p0", 1),
            "total_span": _norm_u64(total_span, "total_span", 0),
            "num_tiles": _check_int(num_tiles, "num_tiles", 0),
            "sample_per_tile": _check_int(sample_per_tile, "sample_per_tile", 0),
            "include_phase_sample": include_phase_sample,
            "limits": norm_lim,
        },
    )
    for tile in rep.get("tiles", ()):
        if isinstance(tile.get("end_pid"), str):
            tile["end_pid"] = int(tile["end_pid"])
    return rep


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
