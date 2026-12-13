"""ctypes fallback wrappers for Blind v2.3.0 (Waves 69-72) with 100% PyO3 parity."""

from __future__ import annotations

import ctypes
import json
import os
from collections.abc import Iterable
from typing import Any

from ._bridge import Limits, _check_int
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


def _norm_program_or_pid(program: Any, allow_ops: bool = True) -> str | list[list[list[int]]]:
    if isinstance(program, bool):
        raise TypeError("pid must be a positive integer or decimal string")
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


def _norm_nat_seq(seq: Iterable[Any], name: str) -> list[str]:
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


def _call_json_query(symbol: str, payload: dict[str, Any]) -> Any:
    nat = get_native()
    fn = getattr(nat.lib, symbol)
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


def inverse_search_hier(
    pairs: Iterable[tuple[Iterable[int], Iterable[int | None]]],
    *,
    p0: int | str = 1,
    count: int = 10000,
    max_timer: int = 64,
    allow_guarded: bool = True,
) -> dict[str, Any]:
    """Hierarchical CALL-Lift inverse program synthesis over PrimeAtlas (supports None wildcards)."""
    p0_s = _norm_dec(p0, "p0", 1)
    if int(p0_s) > _U128_MAX:
        raise ValueError("p0 exceeds u128")
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    mt = _check_int(max_timer, "max_timer", 0)
    if mt > _U64_MAX:
        raise ValueError("max_timer exceeds u64")
    return _call_json_query(
        "blind_inverse_search_hier_json",
        {
            "pairs": _norm_pairs(pairs),
            "p0": p0_s,
            "count": cnt,
            "max_timer": mt,
            "allow_guarded": bool(allow_guarded),
        },
    )


def reduce_l1_to_l0(
    pid: int | str,
    *,
    lean4: bool = False,
    limits: Any = None,
) -> dict[str, Any] | None:
    """Exact symbolic L1 -> L0 reduction with optional zero-axiom Lean 4.36.0 equivalence proof."""
    return _call_json_query(
        "blind_reduce_l1_to_l0_json",
        {
            "pid": _norm_program_or_pid(pid, allow_ops=False),
            "lean4": bool(lean4),
            "limits": _norm_limits(limits),
        },
    )


def past_age(
    pid: Any,
    state: Iterable[int | str],
    *,
    limits: Any = "l0",
    max_steps: int = 64,
) -> dict[str, Any]:
    """Compute exact backward age P^{-T}(state) with affine spine acceleration up to 10^18+."""
    return _call_json_query(
        "blind_past_age_json",
        {
            "pid": _norm_program_or_pid(pid, allow_ops=True),
            "state": _norm_nat_seq(state, "state"),
            "limits": _norm_limits(limits),
            "max_steps": _check_int(max_steps, "max_steps", 0),
        },
    )


def hier_backward_basin_prove(
    pid: int | str,
    initial: Iterable[int | str],
    stop_variable: int = 0,
    *,
    lean4: bool = False,
) -> dict[str, Any] | None:
    """Hierarchical Axiom 18 non-termination prover for depth-1 CALL programs."""
    return _call_json_query(
        "blind_hier_backward_basin_prove_json",
        {
            "pid": _norm_program_or_pid(pid, allow_ops=False),
            "initial": _norm_nat_seq(initial, "initial"),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "lean4": bool(lean4),
        },
    )


def build_phase_atlas(
    pid: Any,
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
    lean4: bool = False,
    smt2: bool = False,
) -> dict[str, Any] | None:
    """Build the global zero-float PhaseAtlas over N^width with optional Lean 4 / QF_LIA SMT2 exports."""
    return _call_json_query(
        "blind_build_phase_atlas_json",
        {
            "pid": _norm_program_or_pid(pid, allow_ops=True),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
            "lean4": bool(lean4),
            "smt2": bool(smt2),
        },
    )


def phase_atlas_classify(
    pid: Any,
    state: Iterable[int | str],
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
) -> dict[str, Any]:
    """Classify a concrete state in N^width against the program's exact PhaseAtlas."""
    return _call_json_query(
        "blind_phase_atlas_classify_json",
        {
            "pid": _norm_program_or_pid(pid, allow_ops=True),
            "state": _norm_nat_seq(state, "state"),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
        },
    )


def save_prime_atlas_disk(
    db_path: str | os.PathLike[str],
    *,
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
) -> dict[str, Any]:
    """Build and persist a PrimeAtlas into DiskStore v5 slot 114."""
    p0_s = _norm_dec(p0, "p0", 1)
    if int(p0_s) > _U128_MAX:
        raise ValueError("p0 exceeds u128")
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    return _call_json_query(
        "blind_save_prime_atlas_disk_json",
        {
            "db_path": os.fspath(db_path),
            "p0": p0_s,
            "count": cnt,
            "limits": str(limits),
        },
    )


def load_prime_atlas_disk(
    db_path: str | os.PathLike[str],
    *,
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
) -> dict[str, Any] | None:
    """Load a persisted PrimeAtlas from DiskStore v5 slot 114 (None if absent)."""
    p0_s = _norm_dec(p0, "p0", 1)
    if int(p0_s) > _U128_MAX:
        raise ValueError("p0 exceeds u128")
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    return _call_json_query(
        "blind_load_prime_atlas_disk_json",
        {
            "db_path": os.fspath(db_path),
            "p0": p0_s,
            "count": cnt,
            "limits": str(limits),
        },
    )


def save_phase_atlas_disk(
    db_path: str | os.PathLike[str],
    pid: Any,
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
) -> dict[str, Any]:
    """Build and persist a typed PhaseAtlas into DiskStore v5 slot 111."""
    return _call_json_query(
        "blind_save_phase_atlas_disk_json",
        {
            "db_path": os.fspath(db_path),
            "pid": _norm_program_or_pid(pid, allow_ops=True),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
        },
    )


def load_phase_atlas_disk(
    db_path: str | os.PathLike[str],
    pid: Any,
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
) -> dict[str, Any] | None:
    """Load a persisted typed PhaseAtlas from DiskStore v5 slot 111 (None if absent)."""
    return _call_json_query(
        "blind_load_phase_atlas_disk_json",
        {
            "db_path": os.fspath(db_path),
            "pid": _norm_program_or_pid(pid, allow_ops=True),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
        },
    )


def save_quotient_disk(
    db_path: str | os.PathLike[str],
    pid: int | str,
    *,
    limits: Any = "canonical",
) -> dict[str, Any]:
    """Compute and persist a behavioral quotient record into DiskStore v5 slots 112 & 113."""
    return _call_json_query(
        "blind_save_quotient_disk_json",
        {
            "db_path": os.fspath(db_path),
            "pid": _norm_program_or_pid(pid, allow_ops=False),
            "limits": _norm_limits(limits),
        },
    )


def lookup_quotient_disk(
    db_path: str | os.PathLike[str],
    behavioral_hash_hex: str,
) -> list[dict[str, Any]]:
    """Lookup all QuotientRecords sharing behavioral_hash_hex from DiskStore v5 slot 113."""
    if not isinstance(behavioral_hash_hex, str):
        raise TypeError("behavioral_hash_hex must be a str")
    return _call_json_query(
        "blind_lookup_quotient_disk_json",
        {
            "db_path": os.fspath(db_path),
            "behavioral_hash_hex": behavioral_hash_hex,
        },
    )
