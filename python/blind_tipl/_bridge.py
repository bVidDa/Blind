"""Ctypes fallback backend and compatibility shims for Blind."""

from __future__ import annotations

import ctypes
import json
import struct
from dataclasses import dataclass
from operator import index as op_index
from pathlib import Path
from weakref import proxy

from ._native import BlindLimitsC, BlindProgramMetaC, get_native

FORMAT_ID = "pid-tree-v1"
DEFAULT_MAX_INSTRUCTIONS = 100_000
_U64_MAX = (1 << 64) - 1
_I64_MAX = (1 << 63) - 1
_PACK_U32 = struct.Struct("<I").pack
_UNPACK_U32 = struct.Struct("<I").unpack_from


class BlindError(ValueError):
    """Base error raised by Blind native engine operations."""


class BudgetError(BlindError):
    """Raised when an evaluation exceeds BitBudget or instruction limits."""


class DecodeError(BlindError):
    """Raised when PID decoding, encoding, or translation fails."""


def _map_native_error(msg: str) -> ValueError:
    low = msg.lower()
    if "bit limit" in low or "budget" in low:
        return BudgetError(msg)
    if (
        "instruction limit" in low
        or "decode" in low
        or "encode" in low
        or "depth limit" in low
        or "delta limit" in low
        or "variable limit" in low
        or "children limit" in low
        or "pid must be" in low
    ):
        return DecodeError(msg)
    return BlindError(msg)


def _check_int(val, name: str, min_val: int) -> int:
    if isinstance(val, bool):
        raise TypeError(f"{name} must be an integer")
    iv = op_index(val)
    if iv < min_val:
        raise ValueError(f"{name} must be >= {min_val}")
    return iv


def _take_json(nat, ptr: int, strip_ok: bool = False) -> dict:
    data = json.loads(nat.take_cstr(ptr))
    if not data.get("ok"):
        raise _map_native_error(data.get("error", "unknown native error"))
    if strip_ok:
        data.pop("ok", None)
    return data


def _make_stop(code: int, val: int) -> StopResult:
    if code == 0:
        return StopResult("found", val)
    if code == 1:
        return StopResult("up_to", val)
    return StopResult("never", None)


@dataclass(frozen=True, slots=True)
class Call:
    header: tuple
    body: tuple


@dataclass(frozen=True, slots=True)
class Limits:
    max_depth: int | None = None
    max_deltas: int | None = None
    max_variables: int | None = None
    max_children: int | None = None

    def __post_init__(self) -> None:
        for name in ("max_depth", "max_deltas", "max_variables", "max_children"):
            val = getattr(self, name)
            if val is not None:
                min_val = 1 if name == "max_variables" else 0
                object.__setattr__(self, name, _check_int(val, name, min_val))

    def to_json_bytes(self) -> bytes:
        return json.dumps(
            {
                "max_depth": self.max_depth,
                "max_deltas": self.max_deltas,
                "max_variables": self.max_variables,
                "max_children": self.max_children,
            }
        ).encode("utf-8")


_DEFAULT_LIMITS = Limits()


@dataclass(frozen=True, slots=True)
class StopResult:
    kind: str  # "found" | "up_to" | "never"
    step: int | None


@dataclass(frozen=True, slots=True)
class EvalResult:
    values: tuple[int, ...]
    steps: int
    first_zero: StopResult
    terminated: bool


class _CoreCompatLib:
    def __init__(self, pool) -> None:
        self._pool = pool

    def blind_pool_evaluate_json(
        self,
        _pool_ptr,
        program_id: int,
        inputs_json: bytes,
        steps_dec: bytes,
        stop_var: int,
    ) -> dict:
        try:
            inputs = json.loads(inputs_json.decode("utf-8"))
            vals, steps_s, kind, fz, term = self._pool._eval_json_compat(
                int(program_id),
                [str(x) for x in inputs],
                steps_dec.decode("ascii"),
                int(stop_var),
            )
            return {
                "ok": True,
                "values": vals,
                "steps": steps_s,
                "first_zero_kind": kind,
                "first_zero": fz,
                "terminated": term,
            }
        except Exception as exc:
            return {"ok": False, "error": str(exc)}

    def blind_pool_evaluate_bin(
        self,
        _pool_ptr,
        _program_id: int,
        _req: bytes,
        _req_len: int,
        _stop_var: int,
        out_len_ref,
    ) -> bytes:
        msg = b"unknown program_id"
        frame = b"\x00\x04\x00" + _PACK_U32(len(msg)) + msg
        out_len_ref._obj.value = len(frame)
        return frame


class _CoreCompatNative:
    def __init__(self, pool) -> None:
        self.lib = _CoreCompatLib(pool)

    def take_json(self, resp: dict) -> dict:
        if not resp.get("ok"):
            raise _map_native_error(resp.get("error", "unknown native error"))
        return resp

    def take_bytes(self, buf: bytes, length: int) -> bytes:
        return buf[:length]


def _resolve_limits(limits, max_depth, max_deltas, max_variables, max_children) -> Limits:
    bounds = (max_depth, max_deltas, max_variables, max_children)
    if limits is not None:
        if not isinstance(limits, Limits):
            raise TypeError("limits must be Limits or None")
        if any(v is not None for v in bounds):
            raise TypeError("use limits or individual bounds, not both")
        return limits
    return Limits(*bounds)


def _json_to_ast(items: list) -> tuple:
    out = []
    for item in items:
        if isinstance(item, list):
            out.append(tuple(tuple(g) for g in item))
        else:
            hdr = tuple(tuple(g) for g in item["header"])
            out.append(Call(hdr, _json_to_ast(item["body"])))
    return tuple(out)


def _ast_to_json(nodes) -> list:
    out = []
    for node in nodes:
        if isinstance(node, Call):
            out.append({"header": [list(g) for g in node.header], "body": _ast_to_json(node.body)})
        else:
            out.append([list(g) for g in node])
    return out


def decode(
    pid: int,
    *,
    limits: Limits | None = None,
    max_depth: int | None = None,
    max_deltas: int | None = None,
    max_variables: int | None = None,
    max_children: int | None = None,
    max_instructions: int | None = None,
) -> tuple:
    pid = _check_int(pid, "pid", 1)
    lim = _resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)
    mi = -1 if max_instructions is None else op_index(max_instructions)
    if max_instructions is not None and mi < 0:
        raise ValueError("max_instructions must be >= 0")

    nat = get_native()
    ptr = nat.lib.blind_decode_json(str(pid).encode("ascii"), lim.to_json_bytes(), mi)
    return _json_to_ast(_take_json(nat, ptr)["tree"])


def encode(
    program,
    *,
    limits: Limits | None = None,
    max_depth: int | None = None,
    max_deltas: int | None = None,
    max_variables: int | None = None,
    max_children: int | None = None,
    index_to_name: bool = False,
) -> tuple[int, dict | tuple]:
    lim = _resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)
    nat = get_native()
    payload = json.dumps(_ast_to_json(program)).encode("utf-8")
    resp = _take_json(nat, nat.lib.blind_encode_json(payload, lim.to_json_bytes()))
    pid = int(resp["pid"])
    order = tuple(resp["index_to_name"])
    if index_to_name:
        return pid, order
    return pid, {label: idx for idx, label in enumerate(order)}


def translate(pid: int, source: Limits | None = None, target: Limits | None = None) -> int:
    pid = _check_int(pid, "pid", 1)
    src = Limits() if source is None else source
    dst = Limits() if target is None else target
    if not isinstance(src, Limits):
        raise TypeError("source must be Limits or None")
    if not isinstance(dst, Limits):
        raise TypeError("target must be Limits or None")
    nat = get_native()
    ptr = nat.lib.blind_translate_decimal(
        str(pid).encode("ascii"), src.to_json_bytes(), dst.to_json_bytes()
    )
    return int(_take_json(nat, ptr)["pid"])


def census(
    start: int = 1,
    count: int = 10_000,
    limits: Limits | None = None,
    samples: int = 5,
    threads: int | None = None,
    quotient: bool = False,
    *,
    max_depth: int | None = None,
    max_deltas: int | None = None,
    max_variables: int | None = None,
    max_children: int | None = None,
) -> dict:
    start_i = _check_int(start, "start", 1)
    count_i = _check_int(count, "count", 0)
    samples_i = _check_int(samples, "samples", 0)
    if threads is None:
        threads_u32 = 0
    else:
        threads_u32 = _check_int(threads, "threads", 1)
        if threads_u32 > 0xFFFFFFFF:
            raise ValueError("threads must fit in u32")

    lim = _resolve_limits(limits, max_depth, max_deltas, max_variables, max_children)
    nat = get_native()
    ptr = nat.lib.blind_census_json_ext(
        str(start_i).encode("ascii"),
        count_i,
        lim.to_json_bytes(),
        samples_i,
        threads_u32,
        1 if quotient else 0,
    )
    return _take_json(nat, ptr, strip_ok=True)


def _take_out_json(nat, rc: int, out_ptr: ctypes.c_void_p) -> dict:
    if out_ptr.value:
        return _take_json(nat, out_ptr.value, strip_ok=True)
    raise RuntimeError(f"native FFI call failed (code {rc})")


def _encode_square_matrix(matrix, allow_negative: bool = False) -> list[list]:
    rows = list(matrix)
    n = len(rows)
    if n == 0:
        raise ValueError("matrix must be nonempty")
    payload = []
    for r_idx, row in enumerate(rows):
        row_list = list(row)
        if len(row_list) != n:
            raise ValueError(f"matrix must be square ({n}x{n}), row {r_idx} has len {len(row_list)}")
        encoded_row = []
        for entry in row_list:
            if isinstance(entry, bool):
                raise TypeError("matrix entries must be integers")
            iv = op_index(entry)
            if allow_negative:
                if iv < -_I64_MAX - 1 or iv > _I64_MAX:
                    raise ValueError("signed matrix entry must fit in i64")
                encoded_row.append(iv)
            else:
                if iv < 0:
                    raise ValueError("matrix entries must be nonnegative")
                encoded_row.append(str(iv))
        payload.append(encoded_row)
    return payload


def synthesize_matrix(matrix, shortest: bool = False, canonical: bool = False) -> dict:
    payload = _encode_square_matrix(matrix, allow_negative=False)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    if canonical:
        rc = nat.lib.blind_synthesize_matrix(
            json.dumps(payload).encode("utf-8"), 1, ctypes.byref(out_ptr)
        )
    else:
        rc = nat.lib.blind_synth_matrix_json(
            json.dumps(payload).encode("utf-8"), 1 if shortest else 0, ctypes.byref(out_ptr)
        )
    d = _take_out_json(nat, rc, out_ptr)
    d["pid"] = int(d["pid"])
    return d


def synthesize_signed_matrix(matrix, canonical: bool = False) -> dict:
    payload = _encode_square_matrix(matrix, allow_negative=True)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    rc = nat.lib.blind_synthesize_signed_matrix(
        json.dumps(payload).encode("utf-8"), 1 if canonical else 0, ctypes.byref(out_ptr)
    )
    d = _take_out_json(nat, rc, out_ptr)
    d["pid"] = int(d["pid"])
    return d


def leaf_matrix(
    pid: int,
    limits: Limits | None = None,
    resynth: bool = False,
    synthesize: bool = False,
    mode: str = "auto",
) -> dict:
    pid_i = _check_int(pid, "pid", 1)
    if limits is not None and not isinstance(limits, Limits):
        raise TypeError("limits must be Limits or None")
    mode_bits = {"auto": 0, "edge_dd_v2": 2, "leaf_matrix_v1": 4, "edge_dd_v3": 6}.get(mode)
    if mode_bits is None:
        raise ValueError("mode must be 'auto', 'edge_dd_v2', 'edge_dd_v3', or 'leaf_matrix_v1'")
    lim_ptr = None
    if limits is not None:
        lim_c = BlindLimitsC(
            -1 if limits.max_depth is None else limits.max_depth,
            -1 if limits.max_deltas is None else limits.max_deltas,
            -1 if limits.max_variables is None else limits.max_variables,
            -1 if limits.max_children is None else limits.max_children,
        )
        lim_ptr = ctypes.byref(lim_c)
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    flags = (1 if (resynth or synthesize) else 0) | mode_bits
    rc = nat.lib.blind_leaf_matrix_json(str(pid_i).encode("ascii"), lim_ptr, flags, ctypes.byref(out_ptr))
    d = _take_out_json(nat, rc, out_ptr)
    if "synthesis" in d:
        d["synthesis"]["pid"] = int(d["synthesis"]["pid"])
    return d


def leaf_matrix_info(
    pid: int, limits: Limits | None = None, resynth: bool = False, synthesize: bool = False, mode: str = "auto"
) -> dict:
    return leaf_matrix(pid, limits=limits, resynth=resynth, synthesize=synthesize, mode=mode)


def synthesize_leaf_matrix(expr: str) -> dict:
    if not isinstance(expr, str):
        raise TypeError("expr must be a string")
    nat = get_native()
    out_ptr = ctypes.c_void_p(0)
    rc = nat.lib.blind_synth_leaf_matrix_json(expr.encode("utf-8"), ctypes.byref(out_ptr))
    d = _take_out_json(nat, rc, out_ptr)
    d["pid"] = int(d["pid"])
    return d


def _parse_buffer_states(states, width: int) -> list[tuple[int, ...]] | None:
    if not hasattr(states, "ndim"):
        return None
    is_mv, is_nd = hasattr(states, "format"), hasattr(states, "dtype")
    if not is_mv and not is_nd:
        return None
    if states.ndim != 2:
        raise ValueError(f"expected 2D u64 buffer, got {states.ndim}D")
    rows, cols = states.shape
    if cols != width:
        raise ValueError(f"expected buffer width {width}, got {cols}")
    if is_mv:
        if states.itemsize != 8 or states.format not in ("Q", "<Q", "=Q", "L", "<L", "=L"):
            raise TypeError("expected uint64 memoryview ('Q'/'L', itemsize=8)")
    else:
        dt = states.dtype
        if dt.kind != "u" or dt.itemsize != 8:
            raise TypeError("expected uint64 array (kind='u', itemsize=8)")
        if dt.byteorder == ">":
            raise TypeError("big-endian u64 arrays are not supported")
    raw = states.tobytes()
    vals = struct.unpack(f"<{rows * width}Q", raw) if rows * width else ()
    return [vals[r * width : (r + 1) * width] for r in range(rows)]


def _pack_bin_req(vals, steps_i: int) -> bytes:
    parts: list[bytes] = []
    if steps_i:
        sb = steps_i.to_bytes((steps_i.bit_length() + 7) >> 3, "little")
        parts.extend((_PACK_U32(len(sb)), sb))
    else:
        parts.append(b"\x00\x00\x00\x00")
    parts.append(_PACK_U32(len(vals)))
    for v in vals:
        if v:
            vb = v.to_bytes((v.bit_length() + 7) >> 3, "little")
            parts.extend((_PACK_U32(len(vb)), vb))
        else:
            parts.append(b"\x00\x00\x00\x00")
    return b"".join(parts)


class AnalyzedProgram:
    __slots__ = (
        "_pool", "program_id", "_ir_hash_lo", "_ir_hash_hi", "_ir_hash_str",
        "width", "depth", "has_deltas", "has_guards", "has_calls",
        "_in_buf", "_out_buf", "_prefer_bin_steps", "_needs_bigint",
    )

    def __init__(self, pool: Pool, meta: dict) -> None:
        self.program_id: int = meta["program_id"]
        if pool._nat.acquire_on_analyze:
            pool._nat.acquire_on_analyze(pool._ptr, self.program_id)
        self._pool = pool
        self._ir_hash_lo = 0
        self._ir_hash_hi = 0
        self._ir_hash_str: str | None = meta["ir_hash"]
        self.width: int = meta["width"]
        self.depth: int = meta["depth"]
        self.has_deltas: bool = meta["has_deltas"]
        self.has_guards: bool = meta["has_guards"]
        self.has_calls: bool = meta["has_calls"]
        self._in_buf, self._out_buf = pool._u64_buffers(self.width)
        self._prefer_bin_steps: int | None = None
        self._needs_bigint: bool = False

    @classmethod
    def _from_meta_c(cls, pool: Pool, meta: BlindProgramMetaC) -> AnalyzedProgram:
        obj = cls.__new__(cls)
        obj.program_id = int(meta.program_id)
        if pool._nat.acquire_on_analyze:
            pool._nat.acquire_on_analyze(pool._ptr, obj.program_id)
        obj._pool = pool
        obj._ir_hash_lo = int(meta.ir_hash_lo)
        obj._ir_hash_hi = int(meta.ir_hash_hi)
        obj._ir_hash_str = None
        obj.width = int(meta.width)
        obj.depth = int(meta.depth)
        flags = int(meta.flags)
        obj.has_deltas = bool(flags & 1)
        obj.has_guards = bool(flags & 2)
        obj.has_calls = bool(flags & 4)
        obj._in_buf, obj._out_buf = pool._u64_buffers(obj.width)
        obj._prefer_bin_steps = None
        obj._needs_bigint = False
        return obj

    def __copy__(self) -> AnalyzedProgram:
        obj = type(self).__new__(type(self))
        for field in AnalyzedProgram.__slots__:
            if field != "_pool":
                setattr(obj, field, getattr(self, field))
        pool = self._pool
        if pool._ptr and pool._nat.acquire_program:
            pool._nat.acquire_program(pool._ptr, self.program_id)
        obj._pool = pool
        return obj

    def __del__(self) -> None:
        pool = getattr(self, "_pool", None)
        try:
            if pool is not None and pool._ptr and pool._nat.release_program:
                pool._nat.release_program(pool._ptr, self.program_id)
        except ReferenceError:
            pass  # The .xd weak proxy outlived its pool and native registry.

    @property
    def ir_hash(self) -> str:
        if self._ir_hash_str is None:
            self._ir_hash_str = (
                self._ir_hash_lo.to_bytes(8, "little") + self._ir_hash_hi.to_bytes(8, "little")
            ).hex()
        return self._ir_hash_str

    def _eval_bin(self, vals, steps_i: int, sv: int, want_result: bool):
        pool = self._pool
        ptr = pool._ptr
        if not ptr:
            raise RuntimeError("Pool is closed")

        req = _pack_bin_req(vals, steps_i)

        raw_ptr = pool._eval_bin_fn(ptr, self.program_id, req, len(req), sv, pool._ref_bin_len)
        raw = pool._nat.take_bytes(raw_ptr, pool._bin_len.value)
        ok, kind, term = raw[0], raw[1], bool(raw[2])
        mv = memoryview(raw)
        pos = 3
        if ok == 0:
            msg_len = _UNPACK_U32(mv, pos)[0]
            pos += 4
            msg = raw[pos : pos + msg_len].decode("utf-8", errors="replace")
            if kind == 1:
                raise BudgetError(msg)
            if kind == 2:
                raise DecodeError(msg)
            raise BlindError(msg)

        steps_len = _UNPACK_U32(mv, pos)[0]
        pos += 4
        res_steps = int.from_bytes(mv[pos : pos + steps_len], "little") if want_result and steps_len else 0
        pos += steps_len

        fz_len = _UNPACK_U32(mv, pos)[0]
        pos += 4
        if want_result:
            fz_val = int.from_bytes(mv[pos : pos + fz_len], "little") if fz_len else 0
            fz = _make_stop(kind, fz_val)
        pos += fz_len

        width = _UNPACK_U32(mv, pos)[0]
        pos += 4
        vals_out: list[int] = []
        for _ in range(width):
            vlen = _UNPACK_U32(mv, pos)[0]
            pos += 4
            vals_out.append(int.from_bytes(mv[pos : pos + vlen], "little") if vlen else 0)
            pos += vlen
        out_vals = tuple(vals_out)
        if not want_result:
            return out_vals
        return EvalResult(values=out_vals, steps=res_steps, first_zero=fz, terminated=term)

    def _eval_impl(self, values, steps, stop_variable, want_result: bool):
        sv = -1 if stop_variable is None else (stop_variable if type(stop_variable) is int else op_index(stop_variable))
        if stop_variable is not None and not (0 <= sv < self.width):
            raise ValueError("stop_variable out of range")
        n = self.width
        pool = self._pool
        ptr = pool._ptr
        if not ptr:
            raise RuntimeError("Pool is closed")
        steps_i = steps if type(steps) is int else op_index(steps)
        if steps_i < 0:
            raise ValueError("steps must be >= 0")

        prefer_bin = self._prefer_bin_steps
        if len(values) == n and steps_i <= _U64_MAX and (prefer_bin is None or steps_i < prefer_bin):
            in_buf = self._in_buf
            fits = True
            for i, raw_v in enumerate(values):
                v = raw_v if type(raw_v) is int else op_index(raw_v)
                if v < 0:
                    raise ValueError("state values must be nonnegative")
                if v > _U64_MAX:
                    fits = False
                    break
                in_buf[i] = v
            if fits:
                out_buf = self._out_buf
                rc = pool._eval_u64_fn(
                    ptr, self.program_id, in_buf, n, steps_i, sv, out_buf, pool._ref_steps, pool._ref_status, pool._ref_fz
                )
                if rc == 0:
                    out_vals = tuple(out_buf[:n])
                    if not want_result:
                        return out_vals
                    st, fz_val = int(pool._out_status.value), int(pool._out_fz.value)
                    return EvalResult(
                        values=out_vals,
                        steps=int(pool._out_steps.value),
                        first_zero=_make_stop(st, fz_val),
                        terminated=(st == 0 and fz_val <= steps_i),
                    )
                if rc == 1:
                    self._needs_bigint = True
                    if prefer_bin is None or steps_i < prefer_bin:
                        self._prefer_bin_steps = steps_i

        vals = tuple(v if type(v) is int else op_index(v) for v in values)
        if len(vals) != n:
            raise ValueError(f"expected {n} values, got {len(vals)}")
        for v in vals:
            if v < 0:
                raise ValueError("state values must be nonnegative")
        return self._eval_bin(vals, steps_i, sv, want_result)

    def evaluate(self, values, steps: int = 1, stop_variable: int | None = None) -> EvalResult:
        return self._eval_impl(values, steps, stop_variable, True)

    def apply(self, values, steps: int = 1) -> tuple[int, ...]:
        return self._eval_impl(values, steps, None, False)

    def first_zero_until(self, values, steps: int, stop_variable: int) -> StopResult:
        if stop_variable is None:
            raise TypeError("stop_variable must be an integer")
        sv = stop_variable if type(stop_variable) is int else op_index(stop_variable)
        n = self.width
        if not (0 <= sv < n):
            raise ValueError("stop_variable out of range")
        pool = self._pool
        ptr = pool._ptr
        if not ptr:
            raise RuntimeError("Pool is closed")
        steps_i = steps if type(steps) is int else op_index(steps)
        if steps_i < 0:
            raise ValueError("steps must be >= 0")
        vals = tuple(v if type(v) is int else op_index(v) for v in values)
        if len(vals) != n:
            raise ValueError(f"expected {n} values, got {len(vals)}")
        for v in vals:
            if v < 0:
                raise ValueError("state values must be nonnegative")
        req = _pack_bin_req(vals, steps_i)
        raw_ptr = pool._first_zero_bin_fn(
            ptr,
            self.program_id,
            req,
            len(req),
            sv,
            pool._ref_status,
            pool._ref_fz,
            pool._ref_bin_len,
        )
        if not raw_ptr:
            st = int(pool._out_status.value)
            if st < 0:
                raise RuntimeError("native first_zero_until failed")
            return _make_stop(st, int(pool._out_fz.value))
        raw = pool._nat.take_bytes(raw_ptr, pool._bin_len.value)
        ok, kind = raw[0], raw[1]
        payload_len = _UNPACK_U32(raw, 3)[0]
        payload = raw[7 : 7 + payload_len]
        if ok == 0:
            msg = payload.decode("utf-8", errors="replace")
            if kind == 1:
                raise BudgetError(msg)
            if kind == 2:
                raise DecodeError(msg)
            raise BlindError(msg)
        return _make_stop(kind, int.from_bytes(payload, "little") if payload_len else 0)

    def evaluate_batch(self, queries) -> list[EvalResult]:
        items = list(queries)
        if not items:
            return []
        pool = self._pool
        ptr = pool._ptr
        if not ptr:
            raise RuntimeError("Pool is closed")

        n = self.width
        parsed: list[tuple[tuple[int, ...], int, int]] = []
        all_u64 = True
        max_steps = 0
        for q in items:
            if len(q) == 2:
                raw_vals, raw_steps = q
                raw_sv = None
            elif len(q) == 3:
                raw_vals, raw_steps, raw_sv = q
            else:
                raise ValueError("each batch query must be (values, steps[, stop_variable])")
            sv = -1 if raw_sv is None else (raw_sv if type(raw_sv) is int else op_index(raw_sv))
            if raw_sv is not None and not (0 <= sv < n):
                raise ValueError("stop_variable out of range")
            vals = tuple(v if type(v) is int else op_index(v) for v in raw_vals)
            if len(vals) != n:
                raise ValueError(f"expected {n} values, got {len(vals)}")
            for v in vals:
                if v < 0:
                    raise ValueError("state values must be nonnegative")
                if v > _U64_MAX:
                    all_u64 = False
            st_i = raw_steps if type(raw_steps) is int else op_index(raw_steps)
            if st_i < 0:
                raise ValueError("steps must be >= 0")
            if st_i > _U64_MAX:
                all_u64 = False
            elif st_i > max_steps:
                max_steps = st_i
            parsed.append((vals, st_i, sv))

        prefer_bin = self._prefer_bin_steps
        if not all_u64 or (prefer_bin is not None and max_steps >= prefer_bin):
            return [self._eval_bin(vals, st_i, sv, True) for vals, st_i, sv in parsed]

        count = len(parsed)
        in_arr = (ctypes.c_uint64 * max(count * n, 1))()
        steps_arr = (ctypes.c_uint64 * count)()
        sv_arr = (ctypes.c_int64 * count)()
        out_arr = (ctypes.c_uint64 * max(count * n, 1))()
        out_steps = (ctypes.c_uint64 * count)()
        out_status = (ctypes.c_int32 * count)()
        out_fz = (ctypes.c_uint64 * count)()
        for i, (vals, st_i, sv) in enumerate(parsed):
            base = i * n
            for j, v in enumerate(vals):
                in_arr[base + j] = v
            steps_arr[i] = st_i
            sv_arr[i] = sv

        rc = pool._eval_batch_u64_fn(
            ptr, self.program_id, count, in_arr, n, steps_arr, sv_arr, out_arr, out_steps, out_status, out_fz
        )
        if rc < 0:
            return [self._eval_bin(vals, st_i, sv, True) for vals, st_i, sv in parsed]

        results: list[EvalResult] = []
        for i, (vals, st_i, sv) in enumerate(parsed):
            st = int(out_status[i])
            if st == 3:
                self._needs_bigint = True
                if self._prefer_bin_steps is None or st_i < self._prefer_bin_steps:
                    self._prefer_bin_steps = st_i
                results.append(self._eval_bin(vals, st_i, sv, True))
                continue
            fz_val = int(out_fz[i])
            base = i * n
            results.append(
                EvalResult(
                    values=tuple(out_arr[base : base + n]),
                    steps=int(out_steps[i]),
                    first_zero=_make_stop(st, fz_val),
                    terminated=(st == 0 and fz_val <= st_i),
                )
            )
        return results

    def batch_apply(self, states, steps: int = 1) -> list[tuple[int, ...]]:
        buf_rows = _parse_buffer_states(states, self.width)
        row_iter = buf_rows if buf_rows is not None else states
        if isinstance(steps, int):
            queries = [(s, steps) for s in row_iter]
        else:
            queries = list(zip(row_iter, steps, strict=True))
        return [r.values for r in self.evaluate_batch(queries)]

    def apply_batch(self, states, steps: int = 1) -> list[tuple[int, ...]]:
        return self.batch_apply(states, steps=steps)

    def inspect(self, *, quotient_budget: int | None = None) -> dict:
        qb = -1 if quotient_budget is None else _check_int(quotient_budget, "quotient_budget", 0)
        ptr = self._pool._nat.lib.blind_pool_inspect_program_json(self._pool._require_ptr(), self.program_id, qb)
        return _take_json(self._pool._nat, ptr)["certificate"]


def batch_apply(program: AnalyzedProgram, states, steps: int = 1) -> list[tuple[int, ...]]:
    return program.batch_apply(states, steps=steps)


class Pool:
    def __init__(self, *, max_ram_bytes: int | None = None, max_value_bits: int | None = 1 << 20) -> None:
        nat = get_native()
        ram = 0 if max_ram_bytes is None else int(max_ram_bytes)
        bits = 0 if max_value_bits is None else int(max_value_bits)
        ptr = nat.new_pool(ram, bits)
        if not ptr:
            raise RuntimeError("failed to allocate native BlindPool")
        self._ptr: int | None = ptr
        self._nat = nat
        self._analyze_u64_fn = nat.lib.blind_pool_analyze_u64
        self._eval_u64_fn = nat.lib.blind_pool_evaluate_u64
        self._eval_bin_fn = nat.lib.blind_pool_evaluate_bin
        self._first_zero_bin_fn = nat.lib.blind_pool_first_zero_bin
        self._eval_batch_u64_fn = nat.lib.blind_pool_evaluate_batch_u64
        self._in_buf = (ctypes.c_uint64 * 64)()
        self._out_buf = (ctypes.c_uint64 * 64)()
        self._wide_bufs: dict[int, tuple] = {}
        self._out_steps = ctypes.c_uint64(0)
        self._out_status = ctypes.c_int32(0)
        self._out_fz = ctypes.c_uint64(0)
        self._ref_steps = ctypes.byref(self._out_steps)
        self._ref_status = ctypes.byref(self._out_status)
        self._ref_fz = ctypes.byref(self._out_fz)
        self._bin_len = ctypes.c_size_t(0)
        self._ref_bin_len = ctypes.byref(self._bin_len)
        self._meta_buf = BlindProgramMetaC()
        self._ref_meta = ctypes.byref(self._meta_buf)
        self._attached_path: str | Path | None = None

    def _u64_buffers(self, width: int) -> tuple:
        if width <= 64:
            return self._in_buf, self._out_buf
        pair = self._wide_bufs.get(width)
        if pair is None:
            arr_t = ctypes.c_uint64 * width
            pair = (arr_t(), arr_t())
            self._wide_bufs[width] = pair
        return pair

    def close(self) -> None:
        if self._ptr:
            self._nat.lib.blind_pool_free(self._ptr)
            self._ptr = None

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass

    def __enter__(self) -> Pool:
        return self

    def __exit__(self, *_exc) -> None:
        self.close()

    def _require_ptr(self) -> int:
        if not self._ptr:
            raise RuntimeError("Pool is closed")
        return self._ptr

    def analyze(
        self, pid: int, *, limits: Limits | None = None, max_instructions: int | None = None
    ) -> AnalyzedProgram:
        ptr_h = self._require_ptr()
        pid_i = pid if type(pid) is int else op_index(pid)
        if pid_i < 1:
            raise ValueError("pid must be >= 1")
        lim = _DEFAULT_LIMITS if limits is None else limits
        if not isinstance(lim, Limits):
            raise TypeError("limits must be Limits or None")
        mi = (
            -1
            if max_instructions is None
            else (max_instructions if type(max_instructions) is int else op_index(max_instructions))
        )
        if max_instructions is not None and mi < 0:
            raise ValueError("max_instructions must be >= 0")
        if pid_i <= _U64_MAX and mi <= _I64_MAX:
            md = -1 if lim.max_depth is None else lim.max_depth
            mdl = -1 if lim.max_deltas is None else lim.max_deltas
            mv = -1 if lim.max_variables is None else lim.max_variables
            mc = -1 if lim.max_children is None else lim.max_children
            if md <= _I64_MAX and mdl <= _I64_MAX and mv <= _I64_MAX and mc <= _I64_MAX:
                rc = self._analyze_u64_fn(ptr_h, pid_i, md, mdl, mv, mc, mi, self._ref_meta)
                if rc == 0:
                    return AnalyzedProgram._from_meta_c(self, self._meta_buf)
        ptr = self._nat.lib.blind_pool_analyze(
            ptr_h, str(pid_i).encode("ascii"), lim.to_json_bytes(), mi
        )
        return AnalyzedProgram(self, _take_json(self._nat, ptr))

    def _analyze_for_cache(self, pid: int, *, max_instructions: int | None) -> AnalyzedProgram:
        # Program.evaluate holds the pool during use. Its weak-key cache must not
        # retain the key through the handle, unlike a public analyze() result.
        handle = self.analyze(pid, max_instructions=max_instructions)
        handle._pool = proxy(self)
        return handle

    def inspect(self, pid: int, *, limits: Limits | None = None, quotient_budget: int | None = None) -> dict:
        ptr_h = self._require_ptr()
        pid_i = _check_int(pid, "pid", 1)
        lim = _DEFAULT_LIMITS if limits is None else limits
        if not isinstance(lim, Limits):
            raise TypeError("limits must be Limits or None")
        qb = -1 if quotient_budget is None else _check_int(quotient_budget, "quotient_budget", 0)
        ptr = self._nat.lib.blind_pool_inspect_json(ptr_h, str(pid_i).encode("ascii"), lim.to_json_bytes(), qb)
        return _take_json(self._nat, ptr)["certificate"]

    def stats(self) -> dict:
        return _take_json(self._nat, self._nat.lib.blind_pool_stats_json(self._require_ptr()), strip_ok=True)

    def shrink_to_fit(self) -> None:
        if self._nat.lib.blind_pool_shrink_to_fit(self._require_ptr()) != 0:
            raise RuntimeError("failed to shrink Pool")

    def save(self, path: str | Path, full_sync: bool = False) -> dict:
        ptr_h, path_b = self._require_ptr(), str(path).encode("utf-8")
        fn = self._nat.lib.blind_pool_save_disk_ex if full_sync else self._nat.lib.blind_pool_save_disk
        ptr = fn(ptr_h, path_b, 1) if full_sync else fn(ptr_h, path_b)
        return _take_json(self._nat, ptr, strip_ok=True)

    def save_disk(self, path: str | Path, full_sync: bool = False) -> dict:
        return self.save(path, full_sync=full_sync)

    def load(self, path: str | Path) -> dict:
        ptr = self._nat.lib.blind_pool_load_disk(self._require_ptr(), str(path).encode("utf-8"))
        return _take_json(self._nat, ptr, strip_ok=True)

    def load_selected_disk(self, path: str | Path, requests) -> dict:
        ptr_h, payload = self._require_ptr(), []
        for item in requests:
            if isinstance(item, (tuple, list)):
                if len(item) != 2:
                    raise ValueError("each request must be pid or (pid, limits)")
                raw_pid, lim = item
            else:
                raw_pid, lim = item, None
            pid_i = _check_int(raw_pid, "pid", 1)
            if lim is not None and not isinstance(lim, Limits):
                raise TypeError("limits must be Limits or None")
            lim_obj = None if lim is None else {
                "max_depth": lim.max_depth, "max_deltas": lim.max_deltas,
                "max_variables": lim.max_variables, "max_children": lim.max_children,
            }
            payload.append({"pid": str(pid_i), "limits": lim_obj})
        ptr = self._nat.lib.blind_pool_load_selected_disk(ptr_h, str(path).encode("utf-8"), json.dumps(payload).encode("utf-8"))
        return _take_json(self._nat, ptr, strip_ok=True)

    def attach_disk(self, path: str | Path) -> int:
        ptr_h = self._require_ptr()
        out_loaded = ctypes.c_uint64(0)
        rc = self._nat.lib.blind_pool_attach_disk(ptr_h, str(path).encode("utf-8"), ctypes.byref(out_loaded))
        if rc != 0:
            raise RuntimeError(f"failed to attach disk store '{path}' (code {rc})")
        self._attached_path = path
        return int(out_loaded.value)

    def flush_disk(self, full_sync: bool = False) -> int:
        ptr_h = self._require_ptr()
        if full_sync:
            if self._attached_path is None:
                raise RuntimeError("no disk store attached to Pool")
            ptr = self._nat.lib.blind_pool_save_disk_ex(ptr_h, str(self._attached_path).encode("utf-8"), 1)
            return int(_take_json(self._nat, ptr)["written"])
        out_written = ctypes.c_uint64(0)
        rc = self._nat.lib.blind_pool_flush_disk(ptr_h, ctypes.byref(out_written))
        if rc == -2:
            raise RuntimeError("no disk store attached to Pool")
        if rc != 0:
            raise RuntimeError(f"failed to flush attached disk store (code {rc})")
        return int(out_written.value)

    def prune_disk(self, path: str | Path, max_bytes: int) -> int:
        self._require_ptr()
        mb = _check_int(max_bytes, "max_bytes", 0)
        return int(_take_json(self._nat, self._nat.lib.blind_pool_prune_disk(str(path).encode("utf-8"), mb))["deleted"])

    def _lookup_reverse_pid(self, kind: int, hash_hex: str) -> int | None:
        ptr_h = self._require_ptr()
        if not isinstance(hash_hex, str):
            raise TypeError("hash_hex must be a string")
        out_ptr = ctypes.c_void_p(0)
        rc = self._nat.lib.blind_pool_lookup_reverse_pid(
            ptr_h, kind, hash_hex.encode("ascii"), ctypes.byref(out_ptr)
        )
        if rc == 1:
            return int(self._nat.take_cstr(out_ptr.value))
        if rc == 0:
            return None
        raise ValueError(f"invalid reverse PID lookup (kind={kind}, hash_hex={hash_hex!r})")

    def lookup_matrix_pid(self, hash_hex: str) -> int | None:
        return self._lookup_reverse_pid(1, hash_hex)

    def lookup_leaf_matrix_pid(self, hash_hex: str) -> int | None:
        return self._lookup_reverse_pid(2, hash_hex)
