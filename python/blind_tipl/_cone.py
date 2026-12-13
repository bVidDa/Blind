"""ctypes fallback wrappers for `blind-cone` homogeneous cones & dead-op pruning."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable, Sequence
from typing import Any

from ._bridge import _check_int
from ._json_ffi import _call_json_query, _norm_program
from ._native import get_native

DEFAULT_MAX_RAYS = 256
_I128_MIN = -(1 << 127)
_I128_MAX = (1 << 127) - 1


def _norm_i128(val: Any, ctx: str = "delta") -> str:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{ctx} entries must be integers")
    if val < _I128_MIN or val > _I128_MAX:
        raise OverflowError(f"{ctx} entry exceeds i128 range")
    return str(val)


def _norm_i128_vec(seq: Sequence[Any] | Iterable[Any], ctx: str = "delta") -> list[str]:
    return [_norm_i128(x, ctx) for x in seq]


def _norm_branch(branch: Any) -> int | str:
    if isinstance(branch, bool):
        raise ValueError("branch must be 1/2/3 or 'lt'/'eq'/'gt'")
    if isinstance(branch, int):
        if branch not in (1, 2, 3):
            raise ValueError(f"branch must be 1 (LT), 2 (EQ), or 3 (GT), got {branch}")
        return branch
    if isinstance(branch, str):
        if branch in ("lt", "LT", "<", "eq", "EQ", "=", "==", "gt", "GT", ">"):
            return branch
        raise ValueError(f"unsupported branch: {branch}")
    raise ValueError("branch must be 1/2/3 or 'lt'/'eq'/'gt'")


def _norm_path(path: Iterable[Any], expected_dim: int) -> list[list[Any]]:
    out: list[list[Any]] = []
    for i, item in enumerate(path):
        pair = list(item)
        if len(pair) != 2:
            raise ValueError("each path item must be a (delta, branch) pair")
        d = _norm_i128_vec(pair[0], f"path[{i}].delta")
        if len(d) != expected_dim:
            raise ValueError(
                f"path constraint {i} has dimension {len(d)}, expected {expected_dim}"
            )
        out.append([d, _norm_branch(pair[1])])
    return out


def resolve_delta_sign(
    delta: Iterable[int],
    path: Iterable[Any],
    assume_path_feasible: bool = True,
    max_rays: int = DEFAULT_MAX_RAYS,
) -> int | None:
    """Stateless exact homogeneous-cone delta-sign resolver (1=LT, 2=EQ, 3=GT, 0=infeasible, None=unforced)."""
    d = _norm_i128_vec(delta, "delta")
    p = _norm_path(path, len(d))
    return _call_json_query(
        "blind_cone_resolve_delta_sign_json",
        {
            "delta": d,
            "path": p,
            "assume_path_feasible": bool(assume_path_feasible),
            "max_rays": _check_int(max_rays, "max_rays", 1),
        },
    )


def resolve_delta_sign_batch(
    queries: Iterable[Any],
    assume_path_feasible: bool = True,
    max_rays: int = DEFAULT_MAX_RAYS,
) -> tuple[list[int | None], int]:
    """Batch version of `resolve_delta_sign` returning `(results, elapsed_ns)`."""
    norm_q: list[list[Any]] = []
    for item in queries:
        pair = list(item)
        if len(pair) != 2:
            raise ValueError("each query must be (delta, path)")
        d = _norm_i128_vec(pair[0], "delta")
        p = _norm_path(pair[1], len(d))
        norm_q.append([d, p])
    rep = _call_json_query(
        "blind_cone_resolve_delta_sign_batch_json",
        {
            "queries": norm_q,
            "assume_path_feasible": bool(assume_path_feasible),
            "max_rays": _check_int(max_rays, "max_rays", 1),
        },
    )
    return list(rep["results"]), int(rep["elapsed_ns"])


def query_sign_possibilities(
    delta: Iterable[int],
    path: Iterable[Any],
    assume_path_feasible: bool = True,
    max_rays: int = DEFAULT_MAX_RAYS,
) -> tuple[bool, bool, bool]:
    """Exact `(can_lt, can_eq, can_gt)` sign possibilities for `delta . x` given `path`."""
    d = _norm_i128_vec(delta, "delta")
    p = _norm_path(path, len(d))
    rep = _call_json_query(
        "blind_cone_query_sign_possibilities_json",
        {
            "delta": d,
            "path": p,
            "assume_path_feasible": bool(assume_path_feasible),
            "max_rays": _check_int(max_rays, "max_rays", 1),
        },
    )
    return (bool(rep[0]), bool(rep[1]), bool(rep[2]))


def path_is_feasible(
    dim: int,
    path: Iterable[Any],
    max_rays: int = DEFAULT_MAX_RAYS,
) -> bool:
    """Exact strict feasibility check for a homogeneous `path` on `x in R^dim_{> 0}`."""
    dim_i = _check_int(dim, "dim", 0)
    p = _norm_path(path, dim_i)
    return bool(
        _call_json_query(
            "blind_cone_path_is_feasible_json",
            {
                "dim": dim_i,
                "path": p,
                "max_rays": _check_int(max_rays, "max_rays", 1),
            },
        )
    )


def prune_cone_dead_ops(
    program: Any,
    width: int | None = None,
) -> dict[str, Any]:
    """Exact `N^W`-equivalent homogeneous-cone dead-op & dead-branch pruning pass."""
    payload: dict[str, Any] = {"program": _norm_program(program)}
    if width is not None:
        payload["width"] = _check_int(width, "width", 0)
    rep = _call_json_query("blind_cone_prune_dead_ops_json", payload)
    ops_tup = [(list(o[0]), list(o[1]), list(o[2])) for o in rep["ops"]]
    forced_tup = [
        (int(pc), (bool(r[0]), bool(r[1]), bool(r[2]))) for pc, r in rep["forced_deltas"]
    ]
    post_raw = rep.get("post_pass1_ops")
    post_tup = (
        None
        if post_raw is None
        else [(list(o[0]), list(o[1]), list(o[2])) for o in post_raw]
    )
    return {
        "ops": ops_tup,
        "dead_op_indices": [int(i) for i in rep["dead_op_indices"]],
        "forced_deltas": forced_tup,
        "leaves_explored": int(rep["leaves_explored"]),
        "complete": bool(rep["complete"]),
        "post_pass1_ops": post_tup,
    }


class PathCone:
    """Stateful incremental homogeneous cone (`PathCone`) backed by `blind-ffi` C ABI."""

    __slots__ = ("_ptr", "_nat")

    def __init__(self, _ptr: int) -> None:
        if not _ptr:
            raise RuntimeError("failed to allocate PathCone handle")
        self._ptr: int = int(_ptr)
        self._nat = get_native()

    def __del__(self) -> None:
        ptr = getattr(self, "_ptr", 0)
        if ptr:
            self._ptr = 0
            try:
                fn = self._nat.lib.blind_path_cone_free
                if fn.argtypes is None:
                    fn.argtypes = [ctypes.c_void_p]
                    fn.restype = None
                fn(ctypes.c_void_p(ptr))
            except Exception:
                pass

    @classmethod
    def positive_orthant(cls, dim: int, max_rays: int = DEFAULT_MAX_RAYS) -> PathCone:
        nat = get_native()
        fn = nat.lib.blind_path_cone_positive_orthant
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_size_t, ctypes.c_size_t]
            fn.restype = ctypes.c_void_p
        ptr = fn(_check_int(dim, "dim", 0), _check_int(max_rays, "max_rays", 1))
        return cls(ptr)

    @classmethod
    def empty_cone(cls, dim: int) -> PathCone:
        nat = get_native()
        fn = nat.lib.blind_path_cone_empty
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_size_t]
            fn.restype = ctypes.c_void_p
        ptr = fn(_check_int(dim, "dim", 0))
        return cls(ptr)

    def _info(self) -> dict[str, Any]:
        fn = self._nat.lib.blind_path_cone_info_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p]
            fn.restype = ctypes.c_void_p
        return self._nat.take_json(fn(ctypes.c_void_p(self._ptr)))["report"]

    @property
    def dim(self) -> int:
        return int(self._info()["dim"])

    @property
    def is_empty(self) -> bool:
        return bool(self._info()["is_empty"])

    @property
    def num_rays(self) -> int | None:
        v = self._info()["num_rays"]
        return None if v is None else int(v)

    def query_sign(self, delta: Iterable[int]) -> tuple[bool, bool, bool]:
        d = _norm_i128_vec(delta, "delta")
        fn = self._nat.lib.blind_path_cone_query_sign_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
            fn.restype = ctypes.c_void_p
        rep = self._nat.take_json(
            fn(ctypes.c_void_p(self._ptr), json.dumps(d).encode("utf-8"))
        )["report"]
        return (bool(rep[0]), bool(rep[1]), bool(rep[2]))

    def intersect(self, delta: Iterable[int], branch: Any) -> PathCone:
        d = _norm_i128_vec(delta, "delta")
        b = _norm_branch(branch)
        out = ctypes.c_void_p()
        fn = self._nat.lib.blind_path_cone_intersect_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_void_p)]
            fn.restype = ctypes.c_void_p
        ptr = fn(
            ctypes.c_void_p(self._ptr),
            json.dumps({"delta": d, "branch": b}).encode("utf-8"),
            ctypes.byref(out),
        )
        self._nat.take_json(ptr)
        return PathCone(out.value or 0)

    def intersect_path(self, path: Iterable[Any]) -> PathCone:
        p = _norm_path(path, self.dim)
        out = ctypes.c_void_p()
        fn = self._nat.lib.blind_path_cone_intersect_path_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_void_p)]
            fn.restype = ctypes.c_void_p
        ptr = fn(
            ctypes.c_void_p(self._ptr),
            json.dumps(p).encode("utf-8"),
            ctypes.byref(out),
        )
        self._nat.take_json(ptr)
        return PathCone(out.value or 0)

    def split_ternary(self, delta: Iterable[int]) -> tuple[PathCone, PathCone, PathCone]:
        d = _norm_i128_vec(delta, "delta")
        out_lt = ctypes.c_void_p()
        out_eq = ctypes.c_void_p()
        out_gt = ctypes.c_void_p()
        fn = self._nat.lib.blind_path_cone_split_ternary_json
        if fn.argtypes is None:
            fn.argtypes = [
                ctypes.c_void_p,
                ctypes.c_char_p,
                ctypes.POINTER(ctypes.c_void_p),
                ctypes.POINTER(ctypes.c_void_p),
                ctypes.POINTER(ctypes.c_void_p),
            ]
            fn.restype = ctypes.c_void_p
        ptr = fn(
            ctypes.c_void_p(self._ptr),
            json.dumps(d).encode("utf-8"),
            ctypes.byref(out_lt),
            ctypes.byref(out_eq),
            ctypes.byref(out_gt),
        )
        self._nat.take_json(ptr)
        return (PathCone(out_lt.value or 0), PathCone(out_eq.value or 0), PathCone(out_gt.value or 0))

    def rays(self) -> list[tuple[int, ...]] | None:
        fn = self._nat.lib.blind_path_cone_rays_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p]
            fn.restype = ctypes.c_void_p
        rep = self._nat.take_json(fn(ctypes.c_void_p(self._ptr)))["report"]
        if rep is None:
            return None
        return [tuple(int(x) for x in r) for r in rep]

    def linear_image(self, matrix: Iterable[Iterable[int]]) -> list[tuple[int, ...]] | None:
        rows = [_norm_i128_vec(row, "matrix") for row in matrix]
        fn = self._nat.lib.blind_path_cone_linear_image_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
            fn.restype = ctypes.c_void_p
        rep = self._nat.take_json(
            fn(ctypes.c_void_p(self._ptr), json.dumps(rows).encode("utf-8"))
        )["report"]
        if rep is None:
            return None
        return [tuple(int(x) for x in r) for r in rep]

    def interior_witness(self) -> tuple[int, ...] | None:
        fn = self._nat.lib.blind_path_cone_interior_witness_json
        if fn.argtypes is None:
            fn.argtypes = [ctypes.c_void_p]
            fn.restype = ctypes.c_void_p
        rep = self._nat.take_json(fn(ctypes.c_void_p(self._ptr)))["report"]
        if rep is None:
            return None
        return tuple(int(x) for x in rep)

    def __repr__(self) -> str:
        info = self._info()
        return (
            f"PathCone(dim={info['dim']}, empty={info['is_empty']}, "
            f"num_rays={info['num_rays']!r})"
        )
