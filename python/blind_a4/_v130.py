"""ctypes fallback wrappers for Blind-A4 v1.3.0 (Waves 28-31) exact surfaces."""

from __future__ import annotations

import ctypes
import json
from typing import Iterable

from ._bridge import Limits, _check_int
from ._native import get_native

_DEFAULT_LIMITS = Limits()


def prove_never(
    pid: int,
    initial: Iterable[int],
    stop_variable: int,
    *,
    limits: Limits | None = None,
    lean4: bool = False,
    smt2: bool = False,
    parametric: bool = False,
    split_spec: bool = False,
) -> dict | None:
    pid_i = _check_int(pid, "pid", 1)
    sv = _check_int(stop_variable, "stop_variable", 0)
    lim = _DEFAULT_LIMITS if limits is None else limits
    if not isinstance(lim, Limits):
        raise TypeError("limits must be Limits or None")
    vals = [str(_check_int(v, "initial value", 0)) for v in initial]
    flags = (
        (1 if lean4 else 0)
        | (2 if smt2 else 0)
        | (4 if parametric else 0)
        | (8 if split_spec else 0)
    )
    nat = get_native()
    ptr = nat.lib.blind_prove_never_json(
        str(pid_i).encode("ascii"),
        json.dumps(vals).encode("utf-8"),
        sv,
        lim.to_json_bytes(),
        flags,
    )
    data = nat.take_json(ptr)
    if not data.get("proven"):
        return None
    out: dict = {
        "certificate": data["certificate"],
        "lean4": data.get("lean4"),
        "smt2": data.get("smt2"),
    }
    if parametric or split_spec:
        out["parametric"] = bool(data.get("parametric", False))
    if split_spec:
        out["lean4_spec"] = data.get("lean4_spec")
        out["lean4_proof"] = data.get("lean4_proof")
    return out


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


def cone_densities(
    pid: int,
    *,
    stop_variable: int | None = None,
    limits: Limits | None = None,
) -> dict | None:
    pid_i = _check_int(pid, "pid", 1)
    sv = -1 if stop_variable is None else _check_int(stop_variable, "stop_variable", 0)
    lim = _DEFAULT_LIMITS if limits is None else limits
    if not isinstance(lim, Limits):
        raise TypeError("limits must be Limits or None")
    nat = get_native()
    ptr = nat.lib.blind_cone_densities_json(str(pid_i).encode("ascii"), sv, lim.to_json_bytes())
    return nat.take_json(ptr).get("report")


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
) -> dict:
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    ms = _check_int(max_steps, "max_steps", 0)
    th = _check_int(threads, "threads", 0)
    if th > (1 << 32) - 1:
        raise ValueError("threads must fit in u32")
    if probe_inputs is None:
        probes_bytes = b"null"
    else:
        parsed = [[_check_int(v, "probe value", 0) for v in row] for row in probe_inputs]
        probes_bytes = json.dumps(parsed).encode("utf-8")
    nat = get_native()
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
