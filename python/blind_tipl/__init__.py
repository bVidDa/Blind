"""Blind Python API backed by PyO3 (`_core`) with automatic `ctypes` (`_native`) fallback."""

from __future__ import annotations

import os

from ._bridge import DEFAULT_MAX_INSTRUCTIONS, FORMAT_ID, Call

__version__ = "1.9.1"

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
    "bb_bridge",
    "behavioral_hash",
    "blind_discover",
    "build_succinct_store",
    "build_universal_l0",
    "census",
    "census_depth1_frontier",
    "cone_densities",
    "decide_skolem_lrs",
    "decode",
    "ehrhart_hrep",
    "encode",
    "flatten_l1_to_l0",
    "fuse_relays",
    "hoist_hierarchy_info",
    "hunt_frontier_batch",
    "hunt_prime_frontier",
    "leaf_matrix",
    "leaf_matrix_info",
    "lower_petri_net",
    "prime_decompose",
    "prove_never",
    "search_sequence",
    "simd_census_l0",
    "synthesize_gf2_xor",
    "synthesize_leaf_matrix",
    "synthesize_matrix",
    "synthesize_mcm_shl",
    "synthesize_sequence",
    "synthesize_signed_matrix",
    "translate",
    "verify_its",
    "verify_multiloc_its",
    "verify_qdq_int8",
]


_USE_CTYPES = os.environ.get("BLIND_FORCE_CTYPES") == "1"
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
    build_universal_l0 = _core_mod.build_universal_l0
    census = _core_mod.census
    census_depth1_frontier = _core_mod.census_depth1_frontier
    cone_densities = _core_mod.cone_densities
    decide_skolem_lrs = _core_mod.decide_skolem_lrs
    decode = _core_mod.decode
    ehrhart_hrep = _core_mod.ehrhart_hrep
    encode = _core_mod.encode
    flatten_l1_to_l0 = _core_mod.flatten_l1_to_l0
    fuse_relays = _core_mod.fuse_relays
    hoist_hierarchy_info = _core_mod.hoist_hierarchy_info
    hunt_frontier_batch = _core_mod.hunt_frontier_batch
    hunt_prime_frontier = _core_mod.hunt_prime_frontier
    leaf_matrix_info = _core_mod.leaf_matrix_info
    leaf_matrix = _core_mod.leaf_matrix_info
    lower_petri_net = _core_mod.lower_petri_net
    prime_decompose = _core_mod.prime_decompose
    prove_never = _core_mod.prove_never
    simd_census_l0 = _core_mod.simd_census_l0
    synthesize_gf2_xor = _core_mod.synthesize_gf2_xor
    synthesize_leaf_matrix = _core_mod.synthesize_leaf_matrix
    synthesize_matrix = _core_mod.synthesize_matrix
    synthesize_mcm_shl = _core_mod.synthesize_mcm_shl
    synthesize_sequence = _core_mod.synthesize_sequence
    synthesize_signed_matrix = _core_mod.synthesize_signed_matrix
    translate = _core_mod.translate
    verify_its = _core_mod.verify_its
    verify_multiloc_its = _core_mod.verify_multiloc_its
    verify_qdq_int8 = _core_mod.verify_qdq_int8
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
        decide_skolem_lrs,
        hunt_frontier_batch,
        lower_petri_net,
        prove_never,
        simd_census_l0,
        synthesize_sequence,
        verify_its,
    )
    from ._v180 import (
        build_universal_l0,
        census_depth1_frontier,
        ehrhart_hrep,
        fuse_relays,
        synthesize_gf2_xor,
        synthesize_mcm_shl,
        verify_qdq_int8,
    )
    from ._v190 import (
        flatten_l1_to_l0,
        hoist_hierarchy_info,
        hunt_prime_frontier,
        prime_decompose,
        verify_multiloc_its,
    )

from . import bb_bridge  # noqa: E402
from .discover import blind_discover  # noqa: E402
from .search import SequenceAtlas, search_sequence  # noqa: E402
