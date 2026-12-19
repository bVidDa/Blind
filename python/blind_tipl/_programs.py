"""ctypes fallback wrappers for program synthesis, census, universality, hierarchy, and queries."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._json_ffi import (
    _U32_MAX,
    _U64_MAX,
    _call_json_query,
    _norm_limits,
    _norm_program,
    _norm_u64,
)
from ._native import get_native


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


def synthesize_sequence(
    sequence: Iterable[int],
    *,
    max_order: int = 5,
    max_ops: int | None = None,
) -> dict | None:
    terms = [str(_check_int(v, "sequence term", 0)) for v in sequence]
    mo = _check_int(max_order, "max_order", 1)
    mops = -1 if max_ops is None else _check_int(max_ops, "max_ops", 1)
    nat = get_native()
    ptr = nat.lib.blind_synthesize_sequence_json(json.dumps(terms).encode("utf-8"), mo, mops)
    return nat.take_json(ptr).get("program")


def synthesize_sequences(
    sequences: Iterable[Iterable[int]],
    max_order: int,
    max_ops: int | None,
    max_cache_bytes: int,
) -> list[dict | None]:
    rows = [[str(_check_int(v, "sequence term", 0)) for v in seq] for seq in sequences]
    nat = get_native()
    ptr = nat.lib.blind_synthesize_sequences_json(
        json.dumps(rows).encode("utf-8"),
        max_order,
        -1 if max_ops is None else max_ops,
        max_cache_bytes,
    )
    return nat.take_json(ptr)["programs"]


def simd_census_l0(
    start: int,
    count: int,
    *,
    threads: int | None = None,
    collect_frontier: bool = False,
) -> dict:
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    th = 0 if threads is None else _check_int(threads, "threads", 1)
    nat = get_native()
    ptr = nat.lib.blind_simd_census_l0_json(st, cnt, th, 1 if collect_frontier else 0)
    return nat.take_json(ptr)["summary"]


def hunt_frontier_batch(
    start: int,
    count: int,
    *,
    probe_inputs: Iterable[Iterable[int]] | None = None,
    max_steps: int = 5000,
    threads: int = 0,
    primes_only: bool = False,
) -> dict:
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    ms = _check_int(max_steps, "max_steps", 0)
    th = _check_int(threads, "threads", 0)
    if th > _U32_MAX:
        raise ValueError("threads must fit in u32")
    if not isinstance(primes_only, bool):
        raise TypeError("primes_only must be a bool")
    if probe_inputs is None:
        probes_bytes = b"null"
    else:
        parsed = [[_check_int(v, "probe value", 0) for v in row] for row in probe_inputs]
        probes_bytes = json.dumps(parsed).encode("utf-8")
    nat = get_native()
    if hasattr(nat.lib, "blind_hunt_frontier_batch_filtered_json"):
        fn = nat.lib.blind_hunt_frontier_batch_filtered_json
        if fn.argtypes is None:
            fn.argtypes = [
                ctypes.c_uint64,
                ctypes.c_uint64,
                ctypes.c_char_p,
                ctypes.c_uint64,
                ctypes.c_uint32,
                ctypes.c_uint8,
            ]
            fn.restype = ctypes.c_void_p
        ptr = fn(st, cnt, probes_bytes, ms, th, 1 if primes_only else 0)
    else:
        if primes_only:
            raise RuntimeError(
                "loaded blind_ffi library does not export blind_hunt_frontier_batch_filtered_json"
            )
        fn = nat.lib.blind_hunt_frontier_batch_json
        if fn.argtypes is None:
            fn.argtypes = [
                ctypes.c_uint64,
                ctypes.c_uint64,
                ctypes.c_char_p,
                ctypes.c_uint64,
                ctypes.c_uint32,
            ]
            fn.restype = ctypes.c_void_p
        ptr = fn(st, cnt, probes_bytes, ms, th)
    return nat.take_json(ptr)["report"]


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


def build_universal_bct_l0(
    *,
    lean4: bool = False,
    one_op_bound_lean4: bool = False,
) -> dict[str, Any]:
    """Build the 340-bit guarded native BCT Universal L0 record (with optional Lean 4 proofs)."""
    return _call_json_query(
        "blind_build_universal_bct_l0_json",
        {
            "lean4": bool(lean4),
            "one_op_bound_lean4": bool(one_op_bound_lean4),
        },
    )


def eval_universal_bct_l0(
    prog_bits: str,
    init_data: str,
    *,
    max_steps: int = 50000,
) -> dict[str, Any]:
    """Evaluate a Bitwise Cyclic Tag program `(prog_bits, init_data)` on the Universal BCT L0 PID."""
    if not isinstance(prog_bits, str):
        raise TypeError("prog_bits must be a string")
    if not isinstance(init_data, str):
        raise TypeError("init_data must be a string")
    return _call_json_query(
        "blind_eval_universal_bct_l0_json",
        {
            "prog_bits": prog_bits,
            "init_data": init_data,
            "max_steps": _check_int(max_steps, "max_steps", 0),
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


def flatten_l1_to_l0(pid: int) -> dict | None:
    """Flatten a single-CALL L1 PID into an exact 1-token JZDEC stuttering flat L0 program."""
    pid_i = _check_int(pid, "pid", 1)
    nat = get_native()
    fn = nat.lib.blind_flatten_l1_to_l0_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(str(pid_i).encode("ascii"))
    return nat.take_json(ptr).get("report")


def hoist_hierarchy_info(pid: int) -> dict:
    """Analyze cross-level L1/L2/L3 Mazurkiewicz hoisting & sibling fusion plan for a PID."""
    pid_i = _check_int(pid, "pid", 1)
    nat = get_native()
    fn = nat.lib.blind_hoist_hierarchy_info_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(str(pid_i).encode("ascii"))
    return nat.take_json(ptr)["report"]


def reduce_l1_to_l0(
    pid: int | str,
    *,
    lean4: bool = False,
    limits: Any = None,
) -> dict[str, Any] | None:
    """Exact symbolic L1 -> L0 reduction with optional zero-axiom Lean 4.37.0 equivalence proof."""
    return _call_json_query(
        "blind_reduce_l1_to_l0_json",
        {
            "pid": _norm_program(pid, allow_ops=False),
            "lean4": bool(lean4),
            "limits": _norm_limits(limits),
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


def _norm_minsky_instr(item: Any, idx: int) -> Any:
    if isinstance(item, str):
        return item
    if isinstance(item, dict):
        out: dict[str, Any] = {}
        for k, v in item.items():
            if not isinstance(k, str):
                raise TypeError(f"program[{idx}] keys must be strings")
            out[k] = v if isinstance(v, str) else _check_int(v, f"program[{idx}].{k}", 0)
        return out
    arr: list[Any] = []
    for j, el in enumerate(item):
        if j == 0 and isinstance(el, str):
            arr.append(el)
        else:
            arr.append(_check_int(el, f"program[{idx}][{j}]", 0))
    return arr


def build_universal_rc2cm(variant: str = "canon", *, lean4: bool = False) -> dict[str, Any]:
    """Build a verified U-RC2CM L1 universal machine ('canon', 'tight', or 'd0')."""
    if not isinstance(variant, str):
        raise TypeError("variant must be a string")
    return _call_json_query(
        "blind_build_universal_rc2cm_json",
        {
            "variant": variant,
            "lean4": bool(lean4),
        },
    )


def eval_universal_rc2cm(
    program: Iterable[Any],
    init_c1: int = 0,
    init_c2: int = 0,
    *,
    variant: str = "canon",
    max_steps: int = 1000,
) -> dict[str, Any]:
    """Evaluate a 2-counter Minsky machine program on U-RC2CM ('canon', 'tight', or 'd0')."""
    if isinstance(program, str):
        raise TypeError("program must be an iterable of Minsky instructions")
    if not isinstance(variant, str):
        raise TypeError("variant must be a string")
    c1 = _check_int(init_c1, "init_c1", 0)
    c2 = _check_int(init_c2, "init_c2", 0)
    if c1 > _U64_MAX:
        raise ValueError("init_c1 exceeds u64")
    if c2 > _U64_MAX:
        raise ValueError("init_c2 exceeds u64")
    prog_payload = [_norm_minsky_instr(item, idx) for idx, item in enumerate(program)]
    return _call_json_query(
        "blind_eval_universal_rc2cm_json",
        {
            "variant": variant,
            "program": prog_payload,
            "init_c1": c1,
            "init_c2": c2,
            "max_steps": _check_int(max_steps, "max_steps", 0),
        },
    )


def export_universal_rc2cm_lean4(variant: str = "canon") -> str:
    """Export standalone Lean 4.37.0 soundness proof for U-RC2CM ('canon' or 'd0')."""
    if not isinstance(variant, str):
        raise TypeError("variant must be a string")
    rep = _call_json_query("blind_export_universal_rc2cm_lean4_json", {"variant": variant})
    return str(rep["lean4"])


def champion_catalog() -> list[dict[str, Any]]:
    """Return the verified catalog of 13 minimal Blind TIPL champion programs."""
    return list(_call_json_query("blind_champion_catalog_json", {}))


def export_two_op_decidable_lean4() -> str:
    """Export the standalone Lean 4.37.0 k >= 3 theorem discharging all 771 k = 2 L0 primes."""
    rep = _call_json_query("blind_export_two_op_decidable_lean4_json", {})
    return str(rep["lean4"])


def export_l1h1_d0_decidable_lean4() -> str:
    """Export the standalone Lean 4.37.0 L1H1-D0 |B|=1 decidability dichotomy module."""
    rep = _call_json_query("blind_export_l1h1_d0_decidable_lean4_json", {})
    return str(rep["lean4"])
