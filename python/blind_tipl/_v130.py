"""ctypes fallback wrappers for Blind v1.3.0 (Waves 28-31) exact surfaces."""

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


def synthesize_sequences(
    sequences: Iterable[Iterable[int]],
    max_order: int,
    max_ops: int | None,
    max_cache_bytes: int,
) -> list[dict | None]:
    rows = [[str(_check_int(v, "sequence term", 0)) for v in seq] for seq in sequences]
    nat = get_native()
    ptr = nat.lib.blind_synthesize_sequences_json(
        json.dumps(rows).encode("utf-8"), max_order, -1 if max_ops is None else max_ops, max_cache_bytes,
    )
    return nat.take_json(ptr)["programs"]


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


def _parse_arc_list(arcs: object) -> list[list[object]]:
    if isinstance(arcs, dict):
        return [[str(k), _check_int(v, "arc weight", 0)] for k, v in arcs.items()]
    out: list[list[object]] = []
    for pair in arcs:  # type: ignore[union-attr]
        items = list(pair)
        if len(items) != 2:
            raise ValueError("arc entry must be (place, weight)")
        out.append([str(items[0]), _check_int(items[1], "arc weight", 0)])
    return out


def lower_petri_net(places: object, transitions: object) -> dict:
    if isinstance(places, dict):
        p_payload = [[str(k), str(_check_int(v, "place marking", 0))] for k, v in places.items()]
    else:
        p_payload = []
        for pair in places:  # type: ignore[union-attr]
            items = list(pair)
            if len(items) != 2:
                raise ValueError("place entry must be (name, marking)")
            p_payload.append([str(items[0]), str(_check_int(items[1], "place marking", 0))])

    t_payload: list[dict] = []
    for idx, tr in enumerate(transitions):  # type: ignore[arg-type]
        if isinstance(tr, dict):
            name = f"T{idx}" if tr.get("name") is None else str(tr["name"])
            ins = _parse_arc_list(tr.get("inputs", ()))
            outs = _parse_arc_list(tr.get("outputs", ()))
        else:
            items = list(tr)
            if len(items) != 3:
                raise ValueError("transition must be (name, inputs, outputs) or dict")
            name = str(items[0])
            ins = _parse_arc_list(items[1])
            outs = _parse_arc_list(items[2])
        t_payload.append({"name": name, "inputs": ins, "outputs": outs})

    nat = get_native()
    fn = nat.lib.blind_lower_petri_net_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(
        json.dumps(p_payload).encode("utf-8"),
        json.dumps(t_payload).encode("utf-8"),
    )
    return nat.take_json(ptr)["lowered"]


def verify_its(
    spec: dict | str,
    *,
    smt2: bool = False,
    lean4: bool = False,
) -> dict:
    if isinstance(spec, str):
        raw_bytes = spec.encode("utf-8")
    elif isinstance(spec, dict):
        raw_bytes = json.dumps(spec).encode("utf-8")
    else:
        raise TypeError("spec must be a dict or JSON string")
    flags = (1 if smt2 else 0) | (2 if lean4 else 0)
    nat = get_native()
    fn = nat.lib.blind_verify_its_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(raw_bytes, flags)
    return nat.take_json(ptr)["report"]


_I64_MIN = -(1 << 63)
_I64_MAX = (1 << 63) - 1


def _check_i64(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} entries must be integers")
    if val < _I64_MIN or val > _I64_MAX:
        raise ValueError(f"{name} entry must fit in i64")
    return int(val)


def decide_skolem_lrs(
    coeffs: Iterable[int],
    init: Iterable[int],
    *,
    horizon: int | None = None,
    smt2: bool = False,
) -> dict:
    c_list = [_check_i64(v, "coeffs") for v in coeffs]
    i_list = [_check_i64(v, "init") for v in init]
    hor = -1 if horizon is None else _check_int(horizon, "horizon", 0)
    flags = 1 if smt2 else 0
    nat = get_native()
    fn = nat.lib.blind_decide_skolem_lrs_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int64, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(
        json.dumps(c_list).encode("utf-8"),
        json.dumps(i_list).encode("utf-8"),
        hor,
        flags,
    )
    return nat.take_json(ptr)["report"]


from ._v180 import synthesize_gf2_xor, synthesize_mcm_shl, verify_qdq_int8  # noqa: E402, F401
