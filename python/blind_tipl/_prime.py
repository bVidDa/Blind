"""ctypes fallback wrappers for Prime PID Sieve, PrimeAtlas, and inverse synthesis."""

from __future__ import annotations

import ctypes
from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._json_ffi import (
    _U64_MAX,
    _U128_MAX,
    _atlas_payload,
    _call_json_query,
    _norm_dec,
    _norm_limits,
    _norm_pairs,
    _norm_program,
)
from ._native import get_native


def prime_decompose(
    pid: int | str,
    include_asymptotic: bool = False,
    *,
    limits: Any = "l0",
) -> dict[str, Any]:
    """3-level Prime PID Sieve decomposition for a flat L0 or hierarchical PID."""
    pid_s = _norm_dec(pid, "pid", 1)
    lim = _norm_limits(limits)
    nat = get_native()
    if hasattr(nat.lib, "blind_prime_decompose_query_json"):
        return _call_json_query(
            "blind_prime_decompose_query_json",
            {
                "pid": pid_s,
                "include_asymptotic": bool(include_asymptotic),
                "limits": lim,
            },
        )
    flags = 1 if include_asymptotic else 0
    fn = nat.lib.blind_prime_decompose_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(pid_s.encode("ascii"), flags)
    return nat.take_json(ptr)["report"]


def prime_decompose_level3(
    program: Any,
    width: int | None = None,
    limits: str = "l0",
) -> dict[str, Any]:
    """Run Level 3 Prime Sieve decomposition (Pass-1 exact homogeneous-cone pruning + Level 1+2)."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "limits": str(limits),
    }
    if width is not None:
        payload["width"] = _check_int(width, "width", 0)
    return _call_json_query("blind_prime_decompose_level3_json", payload)


def hunt_prime_frontier(start: int, count: int, prove_primes: bool = False) -> dict:
    """Fast exact L0 Prime PID Frontier scanner over [start, start + count)."""
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    if st > _U64_MAX:
        raise ValueError("start exceeds u64")
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    flags = 1 if prove_primes else 0
    nat = get_native()
    fn = nat.lib.blind_hunt_prime_frontier_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(st, cnt, flags)
    return nat.take_json(ptr)["report"]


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
