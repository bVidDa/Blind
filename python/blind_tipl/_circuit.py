"""ctypes fallback wrappers for hardware & cryptographic circuit synthesis (`blind-circuit`)."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._json_ffi import _U128_MAX, _call_json_query, _check_i64
from ._native import get_native


def synthesize_mcm_shl(
    targets: Iterable[int],
    *,
    max_shift: int = 12,
    max_ops: int | None = None,
    max_nodes: int | None = None,
    lean4: bool = False,
) -> dict:
    t_list = [_check_i64(v, "targets") for v in targets]
    ms = _check_int(max_shift, "max_shift", 0)
    if ms > 61:
        raise ValueError(f"max_shift must be <= 61 (got {ms})")
    payload: dict[str, Any] = {
        "targets": t_list,
        "max_shift": ms,
        "lean4": bool(lean4),
    }
    if max_ops is not None:
        payload["max_ops"] = _check_int(max_ops, "max_ops", 0)
    if max_nodes is not None:
        payload["max_nodes"] = _check_int(max_nodes, "max_nodes", 0)
    return _call_json_query("blind_synthesize_mcm_shl_query_json", payload)


def synthesize_cmm_shl(
    matrix: Iterable[Iterable[int]],
    *,
    max_shift: int = 12,
    max_depth: int | None = None,
    lean4: bool = False,
) -> dict[str, Any]:
    mat: list[list[int]] = []
    expected_cols: int | None = None
    for r_idx, row in enumerate(matrix):
        out_row = [_check_i64(v, f"matrix[{r_idx}]") for v in row]
        if expected_cols is None:
            expected_cols = len(out_row)
        elif len(out_row) != expected_cols:
            raise ValueError(f"matrix row {r_idx} has len {len(out_row)}, expected {expected_cols}")
        mat.append(out_row)
    ms = _check_int(max_shift, "max_shift", 0)
    if ms > 61:
        raise ValueError(f"max_shift must be <= 61 (got {ms})")
    payload: dict[str, Any] = {
        "matrix": mat,
        "max_shift": ms,
        "lean4": bool(lean4),
    }
    if max_depth is not None:
        payload["max_depth"] = _check_int(max_depth, "max_depth", 0)
    return _call_json_query("blind_synthesize_cmm_shl_json", payload)


def synthesize_gf2_xor(
    matrix: Iterable[Iterable[int]],
    *,
    exact_limit: int | None = None,
    max_depth: int | None = None,
    num_trials: int | None = None,
    lean4: bool = False,
) -> dict:
    mat: list[list[int]] = []
    for r_idx, row in enumerate(matrix):
        out_row: list[int] = []
        for c_idx, el in enumerate(row):
            if isinstance(el, bool) or not isinstance(el, int):
                raise TypeError(f"matrix[{r_idx}][{c_idx}] must be integer 0 or 1")
            if el not in (0, 1):
                raise ValueError(f"matrix[{r_idx}][{c_idx}] = {el} is not in GF(2) ({{0, 1}})")
            out_row.append(int(el))
        mat.append(out_row)
    lim = -1 if exact_limit is None else _check_int(exact_limit, "exact_limit", 0)
    mdepth = -1 if max_depth is None else _check_int(max_depth, "max_depth", 0)
    trials = -1 if num_trials is None else _check_int(num_trials, "num_trials", 1)
    flags = 1 if lean4 else 0
    nat = get_native()
    fn = nat.lib.blind_synthesize_gf2_xor_v2_json
    if fn.argtypes is None:
        fn.argtypes = [
            ctypes.c_char_p,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_uint32,
        ]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(mat).encode("utf-8"), lim, mdepth, trials, flags)
    return nat.take_json(ptr)["report"]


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
