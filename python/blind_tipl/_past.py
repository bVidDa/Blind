"""ctypes fallback wrappers for Forest of the Past, backward age, Axioms 17-18, and PhaseAtlas."""

from __future__ import annotations

from collections.abc import Iterable
from typing import Any

from ._bridge import _check_int
from ._json_ffi import _call_json_query, _norm_limits, _norm_nat_seq, _norm_program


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
        "stop_variable": None
        if stop_variable is None
        else _check_int(stop_variable, "stop_variable", 0),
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


def past_age(
    pid: Any,
    state: Iterable[int | str],
    *,
    limits: Any = "l0",
    max_steps: int = 64,
) -> dict[str, Any]:
    """Compute exact backward age P^{-T}(state) with affine spine acceleration up to 10^18+."""
    return _call_json_query(
        "blind_past_age_json",
        {
            "pid": _norm_program(pid, allow_ops=True),
            "state": _norm_nat_seq(state, "state"),
            "limits": _norm_limits(limits),
            "max_steps": _check_int(max_steps, "max_steps", 0),
        },
    )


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


def hier_backward_basin_prove(
    pid: int | str,
    initial: Iterable[int | str],
    stop_variable: int = 0,
    *,
    lean4: bool = False,
) -> dict[str, Any] | None:
    """Hierarchical Axiom 18 non-termination prover for depth-1 CALL programs."""
    return _call_json_query(
        "blind_hier_backward_basin_prove_json",
        {
            "pid": _norm_program(pid, allow_ops=False),
            "initial": _norm_nat_seq(initial, "initial"),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "lean4": bool(lean4),
        },
    )


def export_lean4_call_infinite_ray(
    program: Any,
    state: Iterable[int | str],
    *,
    limits: Any = "canonical",
    theorem_name: str = "call_infinite_ray",
) -> dict[str, Any]:
    """Export a standalone Lean 4 proof certifying an infinite backward pre-image ray for a CALL program."""
    if not isinstance(theorem_name, str):
        raise TypeError("theorem_name must be a string")
    payload: dict[str, Any] = {
        "program": _norm_program(program),
        "state": _norm_nat_seq(state, "state"),
        "limits": _norm_limits(limits),
        "theorem_name": theorem_name,
    }
    return _call_json_query("blind_export_lean4_call_infinite_ray_json", payload)


def build_phase_atlas(
    pid: Any,
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
    lean4: bool = False,
    smt2: bool = False,
) -> dict[str, Any] | None:
    """Build the global zero-float PhaseAtlas over N^width with optional Lean 4 / QF_LIA SMT2 exports.
    all_regions_resolved checks recorded regions only. is_pointwise_closed
    certifies full coverage. False means coverage is not established."""
    return _call_json_query(
        "blind_build_phase_atlas_json",
        {
            "pid": _norm_program(pid, allow_ops=True),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
            "lean4": bool(lean4),
            "smt2": bool(smt2),
        },
    )


def phase_atlas_classify(
    pid: Any,
    state: Iterable[int | str],
    stop_variable: int = 0,
    *,
    limits: Any = "l0",
) -> dict[str, Any]:
    """Classify a concrete state in N^width against the program's exact PhaseAtlas.
    On an uncovered L0 boundary, LiteralReplay certifies a halt or repeated
    state within 32 passes using checked u64 arithmetic. Otherwise returns Open."""
    return _call_json_query(
        "blind_phase_atlas_classify_json",
        {
            "pid": _norm_program(pid, allow_ops=True),
            "state": _norm_nat_seq(state, "state"),
            "stop_variable": _check_int(stop_variable, "stop_variable", 0),
            "limits": _norm_limits(limits),
        },
    )
