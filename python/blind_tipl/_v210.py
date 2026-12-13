"""ctypes fallback wrappers for Blind v2.1.0 (`blind-cone`, Forest of the Past, Axiom 18, Level 3 Sieve)."""

from __future__ import annotations

import ctypes
import json
from collections.abc import Iterable, Sequence
from typing import Any

from ._bridge import Limits, _check_int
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


def _norm_program(program: Any) -> str | list[list[list[int]]]:
    if isinstance(program, bool):
        raise TypeError(
            "program must be a positive PID or a sequence of (sources, guards, targets) ops"
        )
    if isinstance(program, int):
        if program < 1:
            raise ValueError("program PID must be >= 1")
        return str(program)
    if isinstance(program, str):
        s = program.strip()
        if not s or not s.isdigit() or int(s) < 1:
            raise ValueError(f"invalid PID: {program!r}")
        return s
    ops_out: list[list[list[int]]] = []
    for row in program:
        triple = list(row)
        if len(triple) != 3:
            raise ValueError("each op must be a (sources, guards, targets) triple")
        ops_out.append([[_check_int(v, "var", 0) for v in part] for part in triple])
    return ops_out


def _norm_nat_seq(seq: Iterable[Any], name: str) -> list[str]:
    out: list[str] = []
    for item in seq:
        if isinstance(item, bool):
            raise TypeError(f"{name} entries must be nonnegative integers")
        if isinstance(item, int):
            if item < 0:
                raise ValueError(f"{name} entries must be >= 0")
            out.append(str(item))
        elif isinstance(item, str):
            s = item.strip()
            if not s or not s.isdigit():
                raise ValueError(f"invalid {name} entry: {item!r}")
            out.append(s)
        else:
            raise TypeError(f"{name} entries must be nonnegative integers")
    return out


def _call_json_query(symbol: str, payload: dict[str, Any]) -> Any:
    nat = get_native()
    fn = getattr(nat.lib, symbol)
    if fn.argtypes is None:
        fn.argtypes = [ctypes.c_char_p]
        fn.restype = ctypes.c_void_p
    ptr = fn(json.dumps(payload).encode("utf-8"))
    return nat.take_json(ptr)["report"]


# ============================================================================
# blind-cone stateless & prune_cone_dead_ops ctypes parity
# ============================================================================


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


# ============================================================================
# Stateful `PathCone` ctypes wrapper (100% PyO3 `PathCone` parity)
# ============================================================================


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


# ============================================================================
# Blind v2.1.0 Forest of the Past, Axiom 18 & Level 3 Sieve ctypes wrappers
# ============================================================================


def _norm_limits(limits: Any) -> Any:
    if limits is None:
        return None
    if isinstance(limits, str):
        return limits
    if isinstance(limits, Limits):
        return {
            "max_depth": limits.max_depth,
            "max_deltas": limits.max_deltas,
            "max_variables": limits.max_variables,
            "max_children": limits.max_children,
        }
    raise TypeError("limits must be 'l0', 'd0', 'canonical', Limits, or None")


def past_predecessors(
    program: Any,
    state: Iterable[int | str],
    width: int | None = None,
    max_preds: int = 64,
    limits: Any = "l0",
) -> dict[str, Any]:
    """Compute exact 1-step concrete backward pre-image P^{-1}(state) for flat or CALL regions."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "state": _norm_nat_seq(state, "state"),
        "max_preds": _check_int(max_preds, "max_preds", 0),
        "limits": _norm_limits(limits),
    }
    if width is not None:
        payload["width"] = _check_int(width, "width", 0)
    return _call_json_query("blind_past_predecessors_json", payload)


def past_ancestor_tree(
    prog: Any,
    root: Iterable[int | str],
    *,
    max_depth: int = 4,
    max_nodes: int = 256,
    stop_variable: int | None = None,
    limits: Any = None,
) -> dict[str, Any]:
    """Compute bounded BFS backward ancestor tree P^{-k}(root) for flat or CALL regions."""
    payload: dict[str, Any] = {
        "program": _norm_program(prog),
        "root": _norm_nat_seq(root, "root"),
        "max_depth": _check_int(max_depth, "max_depth", 0),
        "max_nodes": _check_int(max_nodes, "max_nodes", 0),
        "stop_variable": None if stop_variable is None else _check_int(stop_variable, "stop_variable", 0),
        "limits": _norm_limits(limits),
    }
    return _call_json_query("blind_past_ancestor_tree_json", payload)


def past_forest_profile(
    program: Any,
    width: int | None = None,
    stop_variable: int = 0,
    limits: str = "l0",
) -> dict[str, Any]:
    """Compute Forest-of-the-Past profile (`is_conservative`, `box_goe_permille`, `exact_goe_density`, basin)."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "stop_variable": _check_int(stop_variable, "stop_variable", 0),
        "limits": str(limits),
    }
    if width is not None:
        payload["width"] = _check_int(width, "width", 0)
    return _call_json_query("blind_past_forest_profile_json", payload)


def backward_basin_prove(
    program: Any,
    initial: Iterable[int | str],
    stop_variable: int = 0,
    lean4: bool = False,
    smt2: bool = False,
    limits: str = "l0",
) -> dict[str, Any]:
    """Prove non-termination via Axiom 18 (`BackwardBasinSaturation`) with optional Lean 4 / SMT-LIB2."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "initial": _norm_nat_seq(initial, "initial"),
        "stop_variable": _check_int(stop_variable, "stop_variable", 0),
        "lean4": bool(lean4),
        "smt2": bool(smt2),
        "limits": str(limits),
    }
    return _call_json_query("blind_backward_basin_prove_json", payload)


def cone_router_prove(
    program: Any,
    initial: Iterable[int | str],
    stop_variable: int = 0,
    lean4: bool = False,
    smt2: bool = False,
    limits: str = "l0",
) -> dict[str, Any]:
    """Prove non-termination via Axiom 17 (`ConeRouterLock`) with optional Lean 4 / SMT-LIB2."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "initial": _norm_nat_seq(initial, "initial"),
        "stop_variable": _check_int(stop_variable, "stop_variable", 0),
        "lean4": bool(lean4),
        "smt2": bool(smt2),
        "limits": str(limits),
    }
    return _call_json_query("blind_cone_router_prove_json", payload)


def prime_decompose_level3(
    program: Any,
    width: int | None = None,
    limits: str = "l0",
) -> dict[str, Any]:
    """Run Level 3 Prime Sieve decomposition (Pass-1 exact homogeneous-cone pruning + Level 1+2)."""
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "limits": str(limits),
    }
    if width is not None:
        payload["width"] = _check_int(width, "width", 0)
    return _call_json_query("blind_prime_decompose_level3_json", payload)
