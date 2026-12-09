"""Blind-A4 Python API backed by PyO3 (`_core`) with automatic `ctypes` (`_native`) fallback."""

from __future__ import annotations

import os

from ._bridge import DEFAULT_MAX_INSTRUCTIONS, FORMAT_ID, Call

__version__ = "1.5.0"

__all__ = [
    "__version__",
    "AnalyzedProgram",
    "BlindError",
    "BudgetError",
    "Call",
    "DEFAULT_MAX_INSTRUCTIONS",
    "DecodeError",
    "EvalResult",
    "FORMAT_ID",
    "Limits",
    "Pool",
    "SequenceAtlas",
    "StopResult",
    "SuccinctStore",
    "batch_apply",
    "behavioral_hash",
    "build_succinct_store",
    "census",
    "cone_densities",
    "decode",
    "encode",
    "hunt_frontier_batch",
    "leaf_matrix",
    "leaf_matrix_info",
    "prove_never",
    "search_sequence",
    "simd_census_l0",
    "synthesize_leaf_matrix",
    "synthesize_matrix",
    "synthesize_sequence",
    "synthesize_signed_matrix",
    "translate",
]


_USE_CTYPES = os.environ.get("BLIND_A4_FORCE_CTYPES") == "1"
_core_mod = None
if not _USE_CTYPES:
    try:
        from . import _core as _core_mod
    except ImportError:
        _core_mod = None

if _core_mod is not None:
    AnalyzedProgram = _core_mod.AnalyzedProgram
    BlindError = _core_mod.BlindError
    BudgetError = _core_mod.BudgetError
    DecodeError = _core_mod.DecodeError
    EvalResult = _core_mod.EvalResult
    Limits = _core_mod.Limits
    Pool = _core_mod.Pool
    StopResult = _core_mod.StopResult
    SuccinctStore = _core_mod.SuccinctStore
    batch_apply = _core_mod.batch_apply
    behavioral_hash = _core_mod.behavioral_hash
    build_succinct_store = _core_mod.build_succinct_store
    census = _core_mod.census
    cone_densities = _core_mod.cone_densities
    decode = _core_mod.decode
    encode = _core_mod.encode
    hunt_frontier_batch = _core_mod.hunt_frontier_batch
    leaf_matrix_info = _core_mod.leaf_matrix_info
    leaf_matrix = _core_mod.leaf_matrix_info
    prove_never = _core_mod.prove_never
    simd_census_l0 = _core_mod.simd_census_l0
    synthesize_leaf_matrix = _core_mod.synthesize_leaf_matrix
    synthesize_matrix = _core_mod.synthesize_matrix
    synthesize_sequence = _core_mod.synthesize_sequence
    synthesize_signed_matrix = _core_mod.synthesize_signed_matrix
    translate = _core_mod.translate
else:
    from ._bridge import (
        AnalyzedProgram,
        BlindError,
        BudgetError,
        DecodeError,
        EvalResult,
        Limits,
        Pool,
        StopResult,
        batch_apply,
        census,
        decode,
        encode,
        leaf_matrix,
        leaf_matrix_info,
        synthesize_leaf_matrix,
        synthesize_matrix,
        synthesize_signed_matrix,
        translate,
    )
    from ._succinct import SuccinctStore, behavioral_hash, build_succinct_store
    from ._v130 import (
        cone_densities,
        hunt_frontier_batch,
        prove_never,
        simd_census_l0,
        synthesize_sequence,
    )

from .search import SequenceAtlas, search_sequence  # noqa: E402
