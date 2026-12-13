"""Matrix and leaf-matrix ctypes bridge helpers re-exported by `_bridge`."""

from __future__ import annotations

import ctypes
import json
from operator import index as op_index

from ._native import BlindLimitsC, get_native

_I64_MAX = (1 << 63) - 1


def _take_out_json(nat, rc: int, out_ptr: ctypes.c_void_p, take_json) -> dict:
    if out_ptr.value:
        return take_json(nat, out_ptr.value, strip_ok=True)
    raise RuntimeError(f"native FFI call failed (code {rc})")


def _encode_square_matrix(matrix, allow_negative: bool = False) -> list[list]:
    rows = list(matrix)
    n = len(rows)
    if n == 0:
        raise ValueError("matrix must be nonempty")
    payload = []
    for r_idx, row in enumerate(rows):
        row_list = list(row)
        if len(row_list) != n:
            raise ValueError(
                f"matrix must be square ({n}x{n}), row {r_idx} has len {len(row_list)}"
            )
        encoded_row = []
        for entry in row_list:
            if isinstance(entry, bool):
                raise TypeError("matrix entries must be integers")
            iv = op_index(entry)
            if allow_negative:
                if iv < -_I64_MAX - 1 or iv > _I64_MAX:
                    raise ValueError("signed matrix entry must fit in i64")
                encoded_row.append(iv)
            else:
                if iv < 0:
                    raise ValueError("matrix entries must be nonnegative")
                encoded_row.append(str(iv))
        payload.append(encoded_row)
    return payload


def synthesize_matrix_impl(matrix, shortest: bool, canonical: bool, take_json) -> dict:
    payload = _encode_square_matrix(matrix, allow_negative=False)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    if canonical:
        rc = nat.lib.blind_synthesize_matrix(
            json.dumps(payload).encode("utf-8"), 1, ctypes.byref(out_ptr)
        )
    else:
        rc = nat.lib.blind_synth_matrix_json(
            json.dumps(payload).encode("utf-8"), 1 if shortest else 0, ctypes.byref(out_ptr)
        )
    d = _take_out_json(nat, rc, out_ptr, take_json)
    d["pid"] = int(d["pid"])
    return d


def synthesize_signed_matrix_impl(matrix, canonical: bool, take_json) -> dict:
    payload = _encode_square_matrix(matrix, allow_negative=True)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    rc = nat.lib.blind_synthesize_signed_matrix(
        json.dumps(payload).encode("utf-8"), 1 if canonical else 0, ctypes.byref(out_ptr)
    )
    d = _take_out_json(nat, rc, out_ptr, take_json)
    d["pid"] = int(d["pid"])
    return d


def leaf_matrix_impl(
    pid: int,
    limits,
    resynth: bool,
    synthesize: bool,
    mode: str,
    check_int,
    limits_cls,
    take_json,
) -> dict:
    pid_i = check_int(pid, "pid", 1)
    if limits is not None and not isinstance(limits, limits_cls):
        raise TypeError("limits must be Limits or None")
    mode_bits = {"auto": 0, "edge_dd_v2": 2, "leaf_matrix_v1": 4, "edge_dd_v3": 6}.get(mode)
    if mode_bits is None:
        raise ValueError("mode must be 'auto', 'edge_dd_v2', 'edge_dd_v3', or 'leaf_matrix_v1'")
    lim_ptr = None
    if limits is not None:
        lim_c = BlindLimitsC(
            -1 if limits.max_depth is None else limits.max_depth,
            -1 if limits.max_deltas is None else limits.max_deltas,
            -1 if limits.max_variables is None else limits.max_variables,
            -1 if limits.max_children is None else limits.max_children,
        )
        lim_ptr = ctypes.byref(lim_c)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    flags = (1 if (resynth or synthesize) else 0) | mode_bits
    rc = nat.lib.blind_leaf_matrix_json(
        str(pid_i).encode("ascii"), lim_ptr, flags, ctypes.byref(out_ptr)
    )
    d = _take_out_json(nat, rc, out_ptr, take_json)
    if "synthesis" in d:
        d["synthesis"]["pid"] = int(d["synthesis"]["pid"])
    return d


def synthesize_leaf_matrix_impl(expr: str, take_json) -> dict:
    if not isinstance(expr, str):
        raise TypeError("expr must be a string")
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    rc = nat.lib.blind_synth_leaf_matrix_json(expr.encode("utf-8"), ctypes.byref(out_ptr))
    d = _take_out_json(nat, rc, out_ptr, take_json)
    d["pid"] = int(d["pid"])
    return d
