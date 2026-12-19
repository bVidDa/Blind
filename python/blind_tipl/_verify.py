"""ctypes fallback wrappers for verification, ITS, Petri, and Skolem surfaces."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable

from ._bridge import Limits, _check_int
from ._json_ffi import _DEFAULT_LIMITS, _check_i64
from ._native import get_native


def _encode_spec_bytes(spec: dict | str) -> bytes:
    if isinstance(spec, str):
        return spec.encode("utf-8")
    if isinstance(spec, dict):
        return json.dumps(spec).encode("utf-8")
    raise TypeError("spec must be a dict or JSON string")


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
    raw_bytes = _encode_spec_bytes(spec)
    flags = (1 if smt2 else 0) | (2 if lean4 else 0)
    nat = get_native()
    fn = nat.lib.blind_verify_its_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(raw_bytes, flags)
    return nat.take_json(ptr)["report"]


def verify_multiloc_its(spec: dict | str, smt2: bool = False, lean4: bool = False) -> dict:
    """Verify a multi-location Integer Transition System (MultiLocIts) for Safety or Termination."""
    raw_bytes = _encode_spec_bytes(spec)
    flags = (1 if smt2 else 0) | (2 if lean4 else 0)
    nat = get_native()
    fn = nat.lib.blind_verify_multiloc_its_json
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
        fn.restype = ctypes.c_void_p
    ptr = fn(raw_bytes, flags)
    return nat.take_json(ptr)["report"]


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
