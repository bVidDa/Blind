"""ctypes fallback wrappers for Blind v2.0.0 (Waves 57-60) exact surfaces."""

from __future__ import annotations

import base64
import ctypes
import json
from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._native import get_native

_U64_MAX = (1 << 64) - 1
_U128_MAX = (1 << 128) - 1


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


def _call_json_query(symbol: str, payload: dict[str, Any]) -> dict[str, Any]:
    nat = get_native()
    fn = getattr(nat.lib, symbol)
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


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


def _atlas_payload(p0: int | str, count: int, limits: str) -> dict[str, Any]:
    p0_s = _norm_dec(p0, "p0", 1)
    if int(p0_s) > _U128_MAX:
        raise ValueError("p0 exceeds u128")
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    return {"p0": p0_s, "count": cnt, "limits": str(limits)}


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


def build_prime_atlas(
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
) -> dict[str, Any]:
    """Build an exact irreducible PrimeAtlas over [p0, p0 + count)."""
    return _call_json_query("blind_build_prime_atlas_json", _atlas_payload(p0, count, limits))


def inverse_search_primes(
    pairs: Iterable[tuple[Iterable[int], Iterable[int | None]]],
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
    max_compose_depth: int = 2,
) -> dict[str, Any]:
    """Compositional inverse program synthesis over PrimeAtlas (supports None output wildcards)."""
    payload = _atlas_payload(p0, count, limits)
    payload["max_compose_depth"] = _check_int(max_compose_depth, "max_compose_depth", 0)
    payload["pairs"] = _norm_pairs(pairs)
    return _call_json_query("blind_inverse_search_primes_json", payload)


def inverse_search_primes_batch(
    queries: Iterable[Iterable[tuple[Iterable[int], Iterable[int | None]]]],
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
    max_compose_depth: int = 2,
) -> list[dict[str, Any]]:
    """Ordered batch compositional inverse synthesis sharing one PrimeAtlas."""
    payload = _atlas_payload(p0, count, limits)
    payload["max_compose_depth"] = _check_int(max_compose_depth, "max_compose_depth", 0)
    payload["queries"] = [_norm_pairs(pairs) for pairs in queries]
    return _call_json_query("blind_inverse_search_primes_batch_json", payload)


def certify_gf2_circuit(
    matrix_rows: Iterable[int | str | Iterable[int]],
    cols: int,
    ops: Iterable[tuple[int, int] | list[int]],
    outputs: Iterable[int],
    emit_lean4: bool = True,
) -> dict[str, Any]:
    """Independently verify and certify an external GF(2) XOR circuit (cols <= 128)."""
    cols_i = _check_int(cols, "cols", 0)
    norm_rows: list[str | list[int]] = []
    for row in matrix_rows:
        if isinstance(row, bool):
            raise TypeError("matrix_rows elements must be ints, strings, or bit sequences")
        if isinstance(row, int):
            if row < 0 or row > _U128_MAX:
                raise ValueError("matrix_rows integer mask out of u128 range")
            norm_rows.append(str(row))
        elif isinstance(row, str):
            norm_rows.append(row.strip())
        else:
            norm_rows.append([_check_int(b, "matrix bit", 0) for b in row])
    norm_ops = [[_check_int(a, "lhs", 0), _check_int(b, "rhs", 0)] for a, b in ops]
    norm_outs = [_check_int(w, "output wire", 0) for w in outputs]
    return _call_json_query(
        "blind_certify_gf2_circuit_json",
        {
            "matrix_rows": norm_rows,
            "cols": cols_i,
            "ops": norm_ops,
            "outputs": norm_outs,
            "emit_lean4": bool(emit_lean4),
        },
    )


def synthesize_gf2_v3(
    matrix: Iterable[Iterable[int]],
    max_depth: int | None = None,
    num_trials: int | None = None,
    seed: int | None = None,
    parallel: bool = True,
    emit_lean4: bool = False,
) -> dict[str, Any]:
    """Synthesize a GF(2) XOR circuit via the Wave 59A v3 algebraic rewriter (cols <= 128)."""
    norm_mat = [[_check_int(b, "matrix bit", 0) for b in row] for row in matrix]
    payload: dict[str, Any] = {
        "matrix": norm_mat,
        "parallel": bool(parallel),
        "emit_lean4": bool(emit_lean4),
    }
    if max_depth is not None:
        payload["max_depth"] = _check_int(max_depth, "max_depth", 0)
    if num_trials is not None:
        payload["num_trials"] = _check_int(num_trials, "num_trials", 1)
    if seed is not None:
        payload["seed"] = _check_int(seed, "seed", 0)
    return _call_json_query("blind_synthesize_gf2_v3_json", payload)


def decide_bb_tm(
    tm_str: str,
    max_steps: int = 10000,
    emit_lean4: bool = True,
) -> dict[str, Any]:
    """Decide a standard bbchallenge Turing machine with sound cycle/CTL & Lean 4 proofs."""
    if not isinstance(tm_str, str):
        raise TypeError("tm_str must be a str")
    if "\x00" in tm_str:
        raise ValueError("tm_str cannot contain an embedded NUL")
    steps = _check_int(max_steps, "max_steps", 0)
    if steps > _U64_MAX:
        raise ValueError("max_steps exceeds u64")
    flags = 1 if emit_lean4 else 0
    nat = get_native()
    fn = nat.lib.blind_decide_bb_tm_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(tm_str.encode("utf-8"), steps, flags)
    return nat.take_json(ptr)["report"]
