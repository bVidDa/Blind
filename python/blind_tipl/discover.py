"""Universal auto-detecting entry point (`blind_discover`) for Blind v1.9.0."""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from typing import Any

import blind_tipl as ba
from . import bb_bridge

_BB_TM_RE = re.compile(r"^[0-9A-Za-z\-]{6,}(?:_[0-9A-Za-z\-]{6,})*$")
_DEFAULT_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _is_multiloc_mapping(source: Mapping[str, Any]) -> bool:
    if isinstance(source.get("its"), Mapping) and "num_locs" in source["its"]:
        return True
    if "num_locs" in source and isinstance(source.get("rules"), Sequence):
        rules = source["rules"]
        return (not rules) or any(
            isinstance(r, Mapping) and "from_loc" in r and "to_loc" in r for r in rules
        )
    return False


def _detect_format(source: Any) -> str:
    if isinstance(source, bool):
        raise TypeError("source must not be a bool")
    if isinstance(source, int):
        if source < 1:
            raise ValueError("PID integer source must be >= 1")
        return "pid"
    if isinstance(source, str):
        stripped = source.strip()
        if "amb_space" in stripped:
            return "normaliz"
        if "_" in stripped and _BB_TM_RE.match(stripped):
            return "bbchallenge"
        if stripped.isdigit() and int(stripped) >= 1:
            return "pid"
        raise ValueError("could not auto-detect string format (expected Normaliz .in, bbchallenge TM, or PID)")
    if isinstance(source, Mapping):
        if _is_multiloc_mapping(source):
            return "multiloc_its"
        if "places" in source and "transitions" in source:
            return "petri"
        if "layers" in source or ("network" in source and ("unsafe_property" in source or "clauses" in source)):
            return "qdq"
        if "vars" in source and "rules" in source and "query" in source:
            return "its"
        if "pid" in source:
            return "pid"
        if "tm" in source:
            return "bbchallenge"
        raise ValueError(
            "could not auto-detect dict format (expected multiloc_its, its, qdq, petri, pid, or tm)"
        )
    if isinstance(source, Sequence):
        if source and all(isinstance(x, int) and not isinstance(x, bool) for x in source):
            return "sequence"
        raise ValueError("sequence source must be a non-empty sequence of integers")
    raise TypeError(f"unsupported source type for blind_discover: {type(source).__name__}")


def _discover_normaliz(source: str) -> dict[str, Any]:
    rep = ba.ehrhart_hrep(normaliz_in=source)
    return {
        "format": "normaliz",
        "engine": "blind_ehrhart",
        "verdict": "computed" if rep["reciprocity_ok"] else "unverified",
        "smt2": None,
        "lean4": None,
        "details": rep,
    }


def _discover_sequence(seq: Sequence[int], *, smt2: bool) -> dict[str, Any]:
    vals = [int(x) for x in seq]
    synth: dict[str, Any] | None = None
    skolem: dict[str, Any] | None = None
    if all(v >= 0 for v in vals):
        synth = ba.synthesize_sequence(vals)
        if synth is not None and synth.get("recurrence_coeffs"):
            rec = [int(c) for c in synth["recurrence_coeffs"]]
            if len(rec) >= 2 and rec[0] == 1:
                sk_coeffs = [-c for c in rec[1:]]
                order = len(sk_coeffs)
                if 1 <= order <= 12 and len(vals) >= order:
                    skolem = ba.decide_skolem_lrs(sk_coeffs, vals[:order], smt2=smt2)
    verdict = (
        skolem["verdict"]
        if skolem is not None
        else ("synthesized" if synth is not None else "unknown")
    )
    return {
        "format": "sequence",
        "engine": "seq_synth+skolem_lrs" if skolem is not None else "seq_synth",
        "verdict": verdict,
        "smt2": None if skolem is None else skolem.get("smt2"),
        "lean4": None,
        "details": {"sequence": vals, "synthesis": synth, "skolem": skolem},
    }


def _discover_bb(source: str | Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    if isinstance(source, Mapping) and ("rules" in source or "its_spec" in source):
        res = bb_bridge.prove_tm_holdout_nonhalt(source, smt2=smt2, lean4=lean4)
        return {
            "format": "bbchallenge",
            "engine": "bb_bridge+verify_its",
            "verdict": "nonhalting" if res["proven_nonhalt"] else str(res["status"]),
            "smt2": res.get("smt2"),
            "lean4": res.get("lean4"),
            "details": res,
        }
    tm_str = str(source["tm"]) if isinstance(source, Mapping) else str(source)
    tm = bb_bridge.parse_bb_tm(tm_str)
    det = bb_bridge.detect_tm_cycle(tm, max_steps=2_000)
    if isinstance(det, bb_bridge.Halted):
        return {
            "format": "bbchallenge",
            "engine": "bb_bridge",
            "verdict": "halted",
            "smt2": None,
            "lean4": None,
            "details": det.to_dict(),
        }
    inferred = bb_bridge.infer_inductive_tape_rules(tm, max_steps=2_000, smt2=smt2, lean4=lean4)
    verdict = "nonhalting" if inferred["proven_nonhalt"] else det.status
    return {
        "format": "bbchallenge",
        "engine": "bb_bridge+infer_inductive_tape_rules",
        "verdict": verdict,
        "smt2": inferred.get("smt2"),
        "lean4": inferred.get("lean4"),
        "details": {"detector": det.to_dict(), "inductive": inferred},
    }


def _discover_multiloc_its(source: Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    rep = ba.verify_multiloc_its(dict(source), smt2=smt2, lean4=lean4)
    return {
        "format": "multiloc_its",
        "engine": "blind_its_multiloc",
        "verdict": str(rep["status"]),
        "smt2": rep.get("smt2"),
        "lean4": rep.get("lean4"),
        "details": rep,
    }


def _discover_its(source: Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    if _is_multiloc_mapping(source):
        return _discover_multiloc_its(source, smt2=smt2, lean4=lean4)
    rep = ba.verify_its(dict(source), smt2=smt2, lean4=lean4)
    return {
        "format": "its",
        "engine": "blind_its",
        "verdict": str(rep["status"]),
        "smt2": rep.get("smt2"),
        "lean4": rep.get("lean4"),
        "details": rep,
    }


def _discover_qdq(source: Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    rep = ba.verify_qdq_int8(dict(source), smt2=smt2, lean4=lean4)
    return {
        "format": "qdq",
        "engine": "qdq_int8",
        "verdict": str(rep["verdict"]),
        "smt2": rep.get("smt2"),
        "lean4": rep.get("lean4"),
        "details": rep,
    }


def _discover_petri(source: Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    lowered = ba.lower_petri_net(source["places"], source["transitions"])
    pid = int(lowered["pid"])
    init = [int(v) for v in lowered["initial"]]
    stop_place = source.get("stop_place")
    if stop_place is not None:
        stop_var = int(lowered["place_to_var"][str(stop_place)])
    elif "stop_var" in source:
        stop_var = int(source["stop_var"])
    else:
        pos_vars = [v for v in lowered["place_to_var"].values() if init[v] > 0]
        stop_var = pos_vars[0] if pos_vars else 0
    proof = ba.prove_never(
        pid,
        init,
        stop_var,
        limits=ba.Limits(max_depth=0),
        smt2=smt2,
        lean4=lean4,
    )
    return {
        "format": "petri",
        "engine": "petri_lowering+prove_never",
        "verdict": "never_zero" if proof is not None else "unknown",
        "smt2": None if proof is None else proof.get("smt2"),
        "lean4": None if proof is None else proof.get("lean4"),
        "details": {
            "lowered": lowered,
            "stop_var": stop_var,
            "certificate": None if proof is None else proof["certificate"],
        },
    }


def _discover_pid(source: int | str | Mapping[str, Any], *, smt2: bool, lean4: bool) -> dict[str, Any]:
    if isinstance(source, Mapping):
        pid = int(source["pid"])
        lim = source.get("limits")
        init_opt = source.get("initial")
        stop_var = int(source.get("stop_var", 0))
    else:
        pid = int(source)
        lim = None
        init_opt = None
        stop_var = 0
    with ba.Pool() as pool:
        cert = pool.inspect(pid, limits=lim)
    width = int(cert["width"])
    init = (
        [int(x) for x in init_opt]
        if init_opt is not None
        else [_DEFAULT_PRIMES[i % len(_DEFAULT_PRIMES)] for i in range(width)]
    )
    proof = ba.prove_never(pid, init, stop_var, limits=lim, smt2=smt2, lean4=lean4)
    prime_summary: dict[str, Any] | None = None
    if int(cert.get("depth", 0)) == 0:
        l0_lim = ba.Limits(max_depth=0)
        try:
            l0_pid = (
                pid
                if (lim is not None and lim.max_depth == 0 and lim.max_deltas is None)
                else ba.translate(pid, lim, l0_lim)
            )
            pd = ba.prime_decompose(l0_pid)
            strict = pd["strict"]
            fac = pd["factorization"]
            prime_summary = {
                "l0_pid": str(l0_pid),
                "strict_hash": strict["strict_hash"],
                "canonical_pid": strict["canonical_pid"],
                "is_irreducible_prime": bool(fac["is_irreducible_prime"]),
                "factor_count": len(fac["factors"]),
                "passive_sinks": list(fac["passive_sinks"]),
                "const_guard_count": len(fac["const_guards"]),
                "removed_dead_ops": int(strict["removed_dead_ops"]),
                "removed_dead_targets": int(strict["removed_dead_targets"]),
            }
        except (ValueError, ba.BlindError):
            prime_summary = None
    details: dict[str, Any] = {
        "pid": str(pid),
        "initial": init,
        "stop_var": stop_var,
        "inspect": cert,
        "certificate": None if proof is None else proof["certificate"],
    }
    if prime_summary is not None:
        details["prime_decompose"] = prime_summary
    return {
        "format": "pid",
        "engine": f"inspect+prove_never({cert.get('engine_class', 'unknown')})",
        "verdict": "never_zero" if proof is not None else "unknown",
        "smt2": None if proof is None else proof.get("smt2"),
        "lean4": None if proof is None else proof.get("lean4"),
        "details": details,
    }


def blind_discover(
    source: Any,
    *,
    fmt: str = "auto",
    smt2: bool = True,
    lean4: bool = True,
) -> dict[str, Any]:
    """Auto-detect input format and dispatch to the appropriate Blind verification/synthesis engine.

    Supported formats (`fmt="auto"` or explicit):
    - `"normaliz"`: Normaliz `.in` polytope -> `ehrhart_hrep`
    - `"sequence"`: integer sequence -> `synthesize_sequence` + `decide_skolem_lrs`
    - `"bbchallenge"`: Busy Beaver TM string/dict -> `bb_bridge` (+ inductive tape-rule ITS proof)
    - `"its"`: `NondetIts` spec dict -> `verify_its`
    - `"qdq"`: signed `INT8 QDQ` network spec dict -> `verify_qdq_int8`
    - `"petri"`: Petri net `{places, transitions}` dict -> `lower_petri_net` + `prove_never`
    - `"pid"`: TIPL PID integer (or `{pid, ...}` dict) -> `Pool.inspect` + `prove_never`
    """
    resolved = _detect_format(source) if fmt == "auto" else fmt
    if resolved == "normaliz":
        return _discover_normaliz(str(source))
    if resolved == "sequence":
        return _discover_sequence(source, smt2=smt2)
    if resolved == "bbchallenge":
        return _discover_bb(source, smt2=smt2, lean4=lean4)
    if resolved == "multiloc_its":
        return _discover_multiloc_its(source, smt2=smt2, lean4=lean4)
    if resolved == "its":
        return _discover_its(source, smt2=smt2, lean4=lean4)
    if resolved == "qdq":
        return _discover_qdq(source, smt2=smt2, lean4=lean4)
    if resolved == "petri":
        return _discover_petri(source, smt2=smt2, lean4=lean4)
    if resolved == "pid":
        return _discover_pid(source, smt2=smt2, lean4=lean4)
    raise ValueError(f"unsupported blind_discover format: {resolved!r}")


__all__ = ["blind_discover"]
