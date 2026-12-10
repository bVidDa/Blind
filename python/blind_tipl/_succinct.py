"""ctypes fallback wrappers for `SuccinctStore`, `build_succinct_store`, and `behavioral_hash`."""

from __future__ import annotations

import ctypes
import os
from pathlib import Path

from ._bridge import BlindError, Limits, _check_int
from ._native import NativeLib, get_native

_DEFAULT_LIMITS = Limits()
_U64_MAX = (1 << 64) - 1
_BOUND_LIBS: set[int] = set()


def _bind_succinct(nat: NativeLib) -> NativeLib:
    key = id(nat.lib)
    if key in _BOUND_LIBS:
        return nat
    lib = nat.lib
    c_char_p, c_void_p, c_u64 = ctypes.c_char_p, ctypes.c_void_p, ctypes.c_uint64
    c_void_p_p = ctypes.POINTER(c_void_p)
    sigs = (
        ("blind_succinct_build", [c_char_p, c_char_p, c_u64, c_char_p, c_char_p], c_void_p),
        ("blind_succinct_open", [c_char_p, c_void_p_p], c_void_p),
        ("blind_succinct_close", [c_void_p], None),
        ("blind_succinct_len", [c_void_p], c_u64),
        ("blind_succinct_file_bytes", [c_void_p], c_u64),
        ("blind_succinct_get", [c_void_p, c_u64], c_void_p),
        ("blind_succinct_lookup_hash", [c_void_p, c_char_p], c_void_p),
        ("blind_behavioral_hash", [c_char_p, c_char_p], c_void_p),
    )
    for name, argtypes, restype in sigs:
        fn = getattr(lib, name)
        fn.argtypes = argtypes
        fn.restype = restype
    _BOUND_LIBS.add(key)
    return nat


def _normalize_cluster(raw: dict | None) -> dict | None:
    if raw is None:
        return None
    return {
        "quotient_hash": str(raw["quotient_hash"]),
        "min_pid": int(raw["min_pid"]),
        "pid_count": int(raw["pid_count"]),
        "weight_mantissa": int(raw["weight_mantissa"]),
        "weight_exp_shift": int(raw["weight_exp_shift"]),
        "weight_ratio": str(raw["weight_ratio"]),
        "width": int(raw["width"]),
        "engine_tag": int(raw["engine_tag"]),
        "engine_class": str(raw["engine_class"]),
    }


def _check_limits(limits: Limits | None) -> Limits:
    if limits is None:
        return _DEFAULT_LIMITS
    if not isinstance(limits, Limits):
        raise TypeError("limits must be Limits or None")
    return limits


class SuccinctStore:
    """Zero-copy mmap-backed immutable `BLNDSUCC` v1 quotient/behavioral store."""

    def __init__(self, path: str | os.PathLike[str]) -> None:
        path_str = os.fspath(path)
        if not isinstance(path_str, str):
            raise TypeError("path must be a str or os.PathLike[str]")
        nat = _bind_succinct(get_native())
        err_ptr = ctypes.c_void_p()
        handle = nat.lib.blind_succinct_open(path_str.encode("utf-8"), ctypes.byref(err_ptr))
        if not handle:
            msg = nat.take_cstr(err_ptr.value) if err_ptr.value else "failed to open SuccinctStore"
            raise BlindError(msg)
        self._nat = nat
        self._ptr: int | None = int(handle)
        self._path = path_str

    @classmethod
    def open(cls, path: str | os.PathLike[str]) -> SuccinctStore:
        return cls(path)

    def _require_open(self) -> int:
        if self._ptr is None:
            raise BlindError("SuccinctStore is closed")
        return self._ptr

    def len(self) -> int:
        return int(self._nat.lib.blind_succinct_len(self._require_open()))

    def __len__(self) -> int:
        return self.len()

    def file_bytes(self) -> int:
        return int(self._nat.lib.blind_succinct_file_bytes(self._require_open()))

    def get(self, cid: int) -> dict | None:
        idx = _check_int(cid, "cid", 0)
        ptr = self._require_open()
        if idx > _U64_MAX:
            return None
        try:
            data = self._nat.take_json(self._nat.lib.blind_succinct_get(ptr, idx))
        except ValueError as exc:
            raise BlindError(str(exc)) from None
        return _normalize_cluster(data.get("cluster"))

    def lookup_hash(self, hash_hex: str) -> dict | None:
        if not isinstance(hash_hex, str):
            raise TypeError("hash_hex must be a str")
        s = hash_hex.strip()
        if len(s) != 32:
            raise ValueError(f"expected 32 hex chars, got {len(s)}")
        try:
            bytes.fromhex(s)
        except ValueError as exc:
            raise ValueError(f"invalid hex string: {exc}") from None
        ptr = self._require_open()
        try:
            data = self._nat.take_json(
                self._nat.lib.blind_succinct_lookup_hash(ptr, s.encode("ascii"))
            )
        except ValueError as exc:
            raise BlindError(str(exc)) from None
        return _normalize_cluster(data.get("cluster"))

    def close(self) -> None:
        if self._ptr is not None:
            ptr, self._ptr = self._ptr, None
            self._nat.lib.blind_succinct_close(ptr)

    def __enter__(self) -> SuccinctStore:
        return self

    def __exit__(self, _exc_type, _exc_val, _exc_tb) -> bool:
        self.close()
        return False

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass

    def __repr__(self) -> str:
        if self._ptr is None:
            return f"SuccinctStore(path={self._path!r}, closed=True)"
        return (
            f"SuccinctStore(path={self._path!r}, clusters={self.len()}, "
            f"file_bytes={self.file_bytes()})"
        )


def build_succinct_store(
    path: str | os.PathLike[str],
    start: int,
    count: int,
    *,
    limits: Limits | None = None,
    mode: str = "behavioral",
) -> dict:
    path_str = os.fspath(Path(path))
    st = _check_int(start, "start", 1)
    cnt = _check_int(count, "count", 0)
    if cnt > _U64_MAX:
        raise ValueError("count exceeds u64")
    lim = _check_limits(limits)
    if not isinstance(mode, str):
        raise TypeError("mode must be a str")
    nat = _bind_succinct(get_native())
    ptr = nat.lib.blind_succinct_build(
        path_str.encode("utf-8"),
        str(st).encode("ascii"),
        cnt,
        lim.to_json_bytes(),
        mode.encode("utf-8"),
    )
    try:
        data = nat.take_json(ptr)
    except ValueError as exc:
        raise BlindError(str(exc)) from None
    return {
        "path": str(data["path"]),
        "indexed_pids": int(data["indexed_pids"]),
        "skipped_pids": int(data["skipped_pids"]),
        "clusters": int(data["clusters"]),
        "file_bytes": int(data["file_bytes"]),
        "mode": str(data["mode"]),
    }


def behavioral_hash(pid: int, *, limits: Limits | None = None) -> str:
    pid_i = _check_int(pid, "pid", 1)
    lim = _check_limits(limits)
    nat = _bind_succinct(get_native())
    ptr = nat.lib.blind_behavioral_hash(str(pid_i).encode("ascii"), lim.to_json_bytes())
    try:
        data = nat.take_json(ptr)
    except ValueError as exc:
        raise BlindError(str(exc)) from None
    return str(data["hash"])
