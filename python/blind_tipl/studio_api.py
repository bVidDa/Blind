"""Blind Studio v3 Python `/api/discover` bridge (`blind_tipl.blind_discover`)."""

from __future__ import annotations

import json
import re
from fractions import Fraction
from typing import Any

import blind_tipl as ba
from blind_tipl.observatory_api import frac_dec

_MAX_SOURCE_BYTES = 262_144
_MAX_SEQ_LEN = 256
_MAX_CODE_CHARS = 524_288
_MAX_JSON_DEPTH = 16
_VALID_FORMATS = frozenset({
    "auto",
    "pid",
    "sequence",
    "normaliz",
    "its",
    "multiloc_its",
    "qdq",
    "petri",
    "bbchallenge",
})
_SEQ_TOKEN_RE = re.compile(r"^-?\d+$")


def _parse_bool(val: Any, name: str, default: bool) -> bool:
    if val is None:
        return default
    if isinstance(val, bool):
        return val
    raise ValueError(f"{name} must be a boolean")


def _parse_csv_sequence(text: str) -> list[int] | None:
    tokens = [tok for tok in re.split(r"[\s,;]+", text.strip()) if tok]
    if len(tokens) < 2:
        return None
    if not all(_SEQ_TOKEN_RE.match(tok) for tok in tokens):
        return None
    if len(tokens) > _MAX_SEQ_LEN:
        raise ValueError(f"sequence exceeds maximum length of {_MAX_SEQ_LEN} terms")
    return [int(tok) for tok in tokens]


def _normalize_source(raw: Any, fmt: str) -> Any:
    if raw is None:
        raise ValueError("missing required field 'source'")
    if isinstance(raw, bool):
        raise ValueError("source must not be a boolean")

    if isinstance(raw, str):
        if len(raw.encode("utf-8")) > _MAX_SOURCE_BYTES:
            raise ValueError(f"source exceeds maximum size of {_MAX_SOURCE_BYTES} bytes")
        stripped = raw.strip()
        if not stripped:
            raise ValueError("source must not be empty")
        if fmt == "normaliz" or (fmt == "auto" and "amb_space" in stripped):
            return stripped
        if fmt == "sequence":
            if stripped.startswith("["):
                parsed = json.loads(stripped)
                if not isinstance(parsed, list):
                    raise ValueError("sequence source must be a list of integers")
                if len(parsed) > _MAX_SEQ_LEN:
                    raise ValueError(f"sequence exceeds maximum length of {_MAX_SEQ_LEN} terms")
                return parsed
            seq = _parse_csv_sequence(stripped)
            if seq is None:
                raise ValueError("sequence source must contain at least 2 comma- or space-separated integers")
            return seq
        if stripped.startswith(("{", "[")):
            try:
                parsed = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise ValueError(f"invalid JSON artifact: {exc.msg}") from exc
            if isinstance(parsed, list) and len(parsed) > _MAX_SEQ_LEN:
                raise ValueError(f"sequence exceeds maximum length of {_MAX_SEQ_LEN} terms")
            return parsed
        if fmt == "auto":
            if stripped.startswith("(format ") or "(rule " in stripped:
                raise ValueError(
                    "ARI/LCTRS S-expression text is not supported by Python blind_discover; "
                    "submit an ITS JSON object or use the Rust CLI"
                )
            seq = _parse_csv_sequence(stripped)
            if seq is not None:
                return seq
        return stripped

    if isinstance(raw, (dict, list)):
        encoded = json.dumps(raw, separators=(",", ":")).encode("utf-8")
        if len(encoded) > _MAX_SOURCE_BYTES:
            raise ValueError(f"source exceeds maximum size of {_MAX_SOURCE_BYTES} bytes")
        if isinstance(raw, list) and len(raw) > _MAX_SEQ_LEN:
            raise ValueError(f"sequence exceeds maximum length of {_MAX_SEQ_LEN} terms")
        return raw

    if isinstance(raw, int):
        if raw < 1:
            raise ValueError("PID integer source must be >= 1")
        return raw

    raise ValueError(f"unsupported source type: {type(raw).__name__}")


def _json_safe(obj: Any, *, depth: int = 0) -> Any:
    if depth >= _MAX_JSON_DEPTH:
        return str(obj)
    if obj is None or isinstance(obj, (bool, str)):
        return obj
    if isinstance(obj, Fraction):
        return {"num": str(obj.numerator), "den": str(obj.denominator), "decimal": frac_dec(obj)}
    if isinstance(obj, int):
        return str(obj) if obj.bit_length() > 53 else obj
    if isinstance(obj, float):
        return obj
    if isinstance(obj, bytes):
        return obj.hex()
    if isinstance(obj, dict):
        return {str(k): _json_safe(v, depth=depth + 1) for k, v in obj.items()}
    if isinstance(obj, (list, tuple, set, frozenset)):
        return [_json_safe(item, depth=depth + 1) for item in obj]
    if hasattr(obj, "to_dict") and callable(obj.to_dict):
        return _json_safe(obj.to_dict(), depth=depth + 1)
    return str(obj)


def _bound_code(code: Any) -> tuple[str | None, bool]:
    if code is None:
        return None, False
    text = str(code)
    if len(text) <= _MAX_CODE_CHARS:
        return text, False
    return text[:_MAX_CODE_CHARS] + "\n-- [truncated by studio_api]\n", True


def handle_discover(payload: dict[str, Any]) -> dict[str, Any]:
    """Validate a `/api/discover` JSON payload and run `blind_tipl.blind_discover`."""
    if not isinstance(payload, dict):
        raise ValueError("request body must be a JSON object")

    raw_fmt = payload.get("format", payload.get("fmt", "auto"))
    if not isinstance(raw_fmt, str):
        raise ValueError("format must be a string")
    fmt = raw_fmt.strip().lower() or "auto"
    if fmt not in _VALID_FORMATS:
        valid = ", ".join(sorted(_VALID_FORMATS))
        raise ValueError(f"unsupported format {raw_fmt!r}; expected one of: {valid}")

    smt2 = _parse_bool(payload.get("smt2"), "smt2", True)
    lean4 = _parse_bool(payload.get("lean4"), "lean4", True)

    raw_source = payload.get("source")
    if raw_source is None and "artifact" in payload:
        raw_source = payload["artifact"]
    elif raw_source is None and "input" in payload:
        raw_source = payload["input"]
    source = _normalize_source(raw_source, fmt)

    result = ba.blind_discover(source, fmt=fmt, smt2=smt2, lean4=lean4)
    smt2_text, smt2_trunc = _bound_code(result.get("smt2"))
    lean4_text, lean4_trunc = _bound_code(result.get("lean4"))

    return {
        "ok": True,
        "format": str(result.get("format", fmt)),
        "engine": str(result.get("engine", "blind_discover")),
        "verdict": str(result.get("verdict", "unknown")),
        "smt2": smt2_text,
        "lean4": lean4_text,
        "truncated": bool(smt2_trunc or lean4_trunc),
        "details": _json_safe(result.get("details")),
    }


__all__ = ["handle_discover"]
