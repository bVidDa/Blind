"""ctypes fallback wrappers for Blind v1.9.0 (Waves 53-56) exact surfaces."""

from __future__ import annotations

import ctypes
import json

from ._bridge import _check_int
from ._native import get_native

_U64_MAX = (1 << 64) - 1


def prime_decompose(pid: int, include_asymptotic: bool = False) -> dict:
    """3-level Prime PID Sieve decomposition for a flat L0 PID."""
    pid_i = _check_int(pid, "pid", 1)
    flags = 1 if include_asymptotic else 0
    nat = get_native()
    fn = nat.lib.blind_prime_decompose_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(str(pid_i).encode("ascii"), flags)
    return nat.take_json(ptr)["report"]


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


def verify_multiloc_its(spec: dict | str, smt2: bool = False, lean4: bool = False) -> dict:
    """Verify a multi-location Integer Transition System (MultiLocIts) for Safety or Termination."""
    if isinstance(spec, str):
        raw_bytes = spec.encode("utf-8")
    elif isinstance(spec, dict):
        raw_bytes = json.dumps(spec).encode("utf-8")
    else:
        raise TypeError("spec must be a dict or JSON string")
    flags = (1 if smt2 else 0) | (2 if lean4 else 0)
    nat = get_native()
    fn = nat.lib.blind_verify_multiloc_its_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(raw_bytes, flags)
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
