"""ctypes fallback wrappers for Blind v1.8.0 (Waves 49-52) exact surfaces."""

from __future__ import annotations

import ctypes
import json
from typing import Iterable

from ._bridge import _check_int
from ._native import get_native

_I64_MIN = -(1 << 63)
_I64_MAX = (1 << 63) - 1
_U32_MAX = (1 << 32) - 1
_U64_MAX = (1 << 64) - 1


def _check_i64(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} entries must be integers")
    if val < _I64_MIN or val > _I64_MAX:
        raise ValueError(f"{name} entry must fit in i64")
    return int(val)


def _check_signed_str(val: object, ctx: str) -> str:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{ctx} must be an integer")
    return str(int(val))


def build_universal_l0(*, lean4: bool = False, preset: str = "universal") -> dict:
    if not isinstance(preset, str):
        raise TypeError("preset must be a string")
    flags = 1 if lean4 else 0
    nat = get_native()
    fn = nat.lib.blind_build_universal_l0_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(preset.encode("utf-8"), flags)
    return nat.take_json(ptr)["report"]


def fuse_relays(ops: Iterable[object], initial: Iterable[int]) -> dict:
    init_strs = [str(_check_int(v, "initial value", 0)) for v in initial]
    ops_payload: list[list[list[int]]] = []
    for idx, row in enumerate(ops):
        parts = list(row)  # type: ignore[arg-type]
        if len(parts) != 3:
            raise ValueError(f"ops[{idx}] must be a 3-tuple (sources, guards, targets)")
        parsed_parts: list[list[int]] = []
        for role_name, part in zip(("sources", "guards", "targets"), parts):
            vals: list[int] = []
            for el in part:
                v = _check_int(el, f"ops[{idx}].{role_name}", 0)
                if v > _U32_MAX:
                    raise ValueError(f"ops[{idx}].{role_name} entry {v} out of u32 range")
                vals.append(v)
            parsed_parts.append(vals)
        ops_payload.append(parsed_parts)

    nat = get_native()
    fn = nat.lib.blind_fuse_relays_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(
        json.dumps(ops_payload).encode("utf-8"),
        json.dumps(init_strs).encode("utf-8"),
    )
    return nat.take_json(ptr)["report"]


def census_depth1_frontier(
    start: int,
    count: int,
    *,
    sample_init: Iterable[int] | None = None,
) -> dict:
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    if st > _U64_MAX:
        raise ValueError("start exceeds u64")
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    if sample_init is None:
        seed_bytes = b"null"
    else:
        seed_list: list[int] = []
        for i, el in enumerate(sample_init):
            v = _check_int(el, f"sample_init[{i}]", 0)
            if v > _U64_MAX:
                raise ValueError(f"sample_init[{i}] exceeds u64")
            seed_list.append(v)
        seed_bytes = json.dumps(seed_list).encode("utf-8")

    nat = get_native()
    fn = nat.lib.blind_census_depth1_frontier_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(st, cnt, seed_bytes)
    return nat.take_json(ptr)["report"]


def ehrhart_hrep(
    *,
    a: Iterable[Iterable[int]] | None = None,
    b: Iterable[int] | None = None,
    eq_a: Iterable[Iterable[int]] | None = None,
    eq_b: Iterable[int] | None = None,
    normaliz_in: str | None = None,
    birkhoff_n: int | None = None,
    magic_n: int | None = None,
    eval_r: int | None = None,
) -> dict:
    payload: dict[str, object] = {}
    if a is not None:
        payload["a"] = [
            [_check_signed_str(el, f"a[{r}][{c}]") for c, el in enumerate(row)]
            for r, row in enumerate(a)
        ]
    if b is not None:
        payload["b"] = [_check_signed_str(el, f"b[{i}]") for i, el in enumerate(b)]
    if eq_a is not None:
        payload["eq_a"] = [
            [_check_signed_str(el, f"eq_a[{r}][{c}]") for c, el in enumerate(row)]
            for r, row in enumerate(eq_a)
        ]
    if eq_b is not None:
        payload["eq_b"] = [_check_signed_str(el, f"eq_b[{i}]") for i, el in enumerate(eq_b)]
    if normaliz_in is not None:
        if not isinstance(normaliz_in, str):
            raise TypeError("normaliz_in must be a string")
        payload["normaliz_in"] = normaliz_in
    if birkhoff_n is not None:
        payload["birkhoff_n"] = _check_int(birkhoff_n, "birkhoff_n", 1)
    if magic_n is not None:
        payload["magic_n"] = _check_int(magic_n, "magic_n", 1)
    if eval_r is not None:
        payload["eval_r"] = str(_check_int(eval_r, "eval_r", 0))

    nat = get_native()
    fn = nat.lib.blind_ehrhart_hrep_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


def verify_qdq_int8(
    spec: dict | str,
    *,
    max_splits: int = 256,
    smt2: bool = False,
    lean4: bool = False,
) -> dict:
    if isinstance(spec, str):
        raw_bytes = spec.encode("utf-8")
    elif isinstance(spec, dict):
        raw_bytes = json.dumps(spec).encode("utf-8")
    else:
        raise TypeError("spec must be a dict or JSON string")
    ms = _check_int(max_splits, "max_splits", 1)
    flags = (1 if smt2 else 0) | (2 if lean4 else 0)
    nat = get_native()
    fn = nat.lib.blind_verify_qdq_int8_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(raw_bytes, ms, flags)
    return nat.take_json(ptr)["report"]


def synthesize_mcm_shl(
    targets: Iterable[int],
    *,
    max_shift: int = 12,
    max_ops: int | None = None,
    lean4: bool = False,
) -> dict:
    t_list = [_check_i64(v, "targets") for v in targets]
    ms = _check_int(max_shift, "max_shift", 0)
    if ms > 61:
        raise ValueError(f"max_shift must be <= 61 (got {ms})")
    mops = -1 if max_ops is None else _check_int(max_ops, "max_ops", 0)
    flags = 1 if lean4 else 0
    nat = get_native()
    fn = nat.lib.blind_synthesize_mcm_shl_v2_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32, ctypes.c_int64, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(t_list).encode("utf-8"), ms, mops, flags)
    return nat.take_json(ptr)["report"]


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
