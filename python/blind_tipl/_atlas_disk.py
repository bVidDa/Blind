"""ctypes fallback wrappers for persistent DiskStore v5 atlas & quotient storage."""

from __future__ import annotations

import os
from typing import Any

from ._bridge import _check_int
from ._json_ffi import _atlas_payload, _call_json_query, _norm_limits, _norm_program


def save_prime_atlas_disk(
    db_path: str | os.PathLike[str],
    *,
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
) -> dict[str, Any]:
    """Build and persist a PrimeAtlas into DiskStore v5 slot 114."""
    payload = _atlas_payload(p0, count, limits)
    payload["db_path"] = os.fspath(db_path)
    return _call_json_query("blind_save_prime_atlas_disk_json", payload)


def load_prime_atlas_disk(
    db_path: str | os.PathLike[str],
    *,
    p0: int | str = 1,
    count: int = 10000,
    limits: str = "l0",
) -> dict[str, Any] | None:
    """Load a persisted PrimeAtlas from DiskStore v5 slot 114 (None if absent)."""
    payload = _atlas_payload(p0, count, limits)
    payload["db_path"] = os.fspath(db_path)
    return _call_json_query("blind_load_prime_atlas_disk_json", payload)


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
            "pid": _norm_program(pid, allow_ops=True),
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
            "pid": _norm_program(pid, allow_ops=True),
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
            "pid": _norm_program(pid, allow_ops=False),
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
