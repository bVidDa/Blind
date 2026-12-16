"""Blind Python API backed by PyO3 (`_core`) with automatic `ctypes` (`_native`) fallback."""

from __future__ import annotations

import os
from collections.abc import Iterable

from ._bridge import DEFAULT_MAX_INSTRUCTIONS, FORMAT_ID, Call, _check_int

__version__ = "3.0.0-rc1"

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
    "PathCone",
    "Pool",
    "SequenceAtlas",
    "StopResult",
    "SuccinctStore",
    "backward_basin_prove",
    "batch_apply",
    "bb_bridge",
    "bb_decider",
    "behavioral_hash",
    "blind_discover",
    "build_phase_atlas",
    "build_prime_atlas",
    "build_succinct_store",
    "build_universal_bct_l0",
    "build_universal_cts_l0",
    "build_universal_l0",
    "build_universal_rc2cm",
    "census",
    "census_depth1_frontier",
    "certify_gf2_circuit",
    "champion_catalog",
    "compile_tipl_source",
    "cone_densities",
    "cone_router_prove",
    "decide_bb_tm",
    "decide_skolem_lrs",
    "decode",
    "ehrhart_hrep",
    "encode",
    "eval_universal_bct_l0",
    "eval_universal_cts_l0",
    "eval_universal_rc2cm",
    "export_lean4_call_infinite_ray",
    "export_two_op_decidable_lean4",
    "export_universal_rc2cm_lean4",
    "flatten_l1_to_l0",
    "fuse_relays",
    "hier_backward_basin_prove",
    "hoist_hierarchy_info",
    "hunt_frontier_batch",
    "hunt_prime_frontier",
    "inspect_table_cell",
    "inverse_search_hier",
    "inverse_search_primes",
    "inverse_search_primes_batch",
    "leaf_matrix",
    "leaf_matrix_info",
    "load_phase_atlas_disk",
    "load_prime_atlas_disk",
    "lookup_quotient_disk",
    "lower_petri_net",
    "past_age",
    "past_ancestor_tree",
    "past_forest_profile",
    "past_predecessors",
    "path_is_feasible",
    "phase_atlas_classify",
    "prime_decompose",
    "prime_decompose_level3",
    "prove_never",
    "prune_cone_dead_ops",
    "query_programs",
    "query_sign_possibilities",
    "reduce_l1_to_l0",
    "render_macro_pyramid",
    "render_table_window",
    "resolve_delta_sign",
    "resolve_delta_sign_batch",
    "save_phase_atlas_disk",
    "save_prime_atlas_disk",
    "save_quotient_disk",
    "search_sequence",
    "simd_census_l0",
    "synthesize_cmm_shl",
    "synthesize_gf2_v3",
    "synthesize_gf2_xor",
    "synthesize_leaf_matrix",
    "synthesize_matrix",
    "synthesize_mcm_shl",
    "synthesize_sequence",
    "synthesize_sequences",
    "synthesize_signed_matrix",
    "trace_genealogy",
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
    PathCone = _core_mod.PathCone
    Pool = _core_mod.Pool
    StopResult = _core_mod.StopResult
    SuccinctStore = _core_mod.SuccinctStore
    backward_basin_prove = _core_mod.backward_basin_prove
    batch_apply = _core_mod.batch_apply
    behavioral_hash = _core_mod.behavioral_hash
    build_phase_atlas = _core_mod.build_phase_atlas
    build_prime_atlas = _core_mod.build_prime_atlas
    build_succinct_store = _core_mod.build_succinct_store
    build_universal_bct_l0 = _core_mod.build_universal_bct_l0
    build_universal_cts_l0 = _core_mod.build_universal_cts_l0
    build_universal_l0 = _core_mod.build_universal_l0
    build_universal_rc2cm = _core_mod.build_universal_rc2cm
    census = _core_mod.census
    census_depth1_frontier = _core_mod.census_depth1_frontier
    certify_gf2_circuit = _core_mod.certify_gf2_circuit
    champion_catalog = _core_mod.champion_catalog
    compile_tipl_source = _core_mod.compile_tipl_source
    cone_densities = _core_mod.cone_densities
    cone_router_prove = _core_mod.cone_router_prove
    decide_bb_tm = _core_mod.decide_bb_tm
    decide_skolem_lrs = _core_mod.decide_skolem_lrs
    decode = _core_mod.decode
    ehrhart_hrep = _core_mod.ehrhart_hrep
    encode = _core_mod.encode
    eval_universal_bct_l0 = _core_mod.eval_universal_bct_l0
    eval_universal_cts_l0 = _core_mod.eval_universal_cts_l0
    eval_universal_rc2cm = _core_mod.eval_universal_rc2cm
    export_lean4_call_infinite_ray = _core_mod.export_lean4_call_infinite_ray
    export_two_op_decidable_lean4 = _core_mod.export_two_op_decidable_lean4
    export_universal_rc2cm_lean4 = _core_mod.export_universal_rc2cm_lean4
    flatten_l1_to_l0 = _core_mod.flatten_l1_to_l0
    fuse_relays = _core_mod.fuse_relays
    hier_backward_basin_prove = _core_mod.hier_backward_basin_prove
    hoist_hierarchy_info = _core_mod.hoist_hierarchy_info
    hunt_frontier_batch = _core_mod.hunt_frontier_batch
    hunt_prime_frontier = _core_mod.hunt_prime_frontier
    inspect_table_cell = _core_mod.inspect_table_cell
    inverse_search_hier = _core_mod.inverse_search_hier
    inverse_search_primes = _core_mod.inverse_search_primes
    inverse_search_primes_batch = _core_mod.inverse_search_primes_batch
    leaf_matrix_info = _core_mod.leaf_matrix_info
    leaf_matrix = _core_mod.leaf_matrix_info
    load_phase_atlas_disk = _core_mod.load_phase_atlas_disk
    load_prime_atlas_disk = _core_mod.load_prime_atlas_disk
    lookup_quotient_disk = _core_mod.lookup_quotient_disk
    lower_petri_net = _core_mod.lower_petri_net
    past_age = _core_mod.past_age
    past_ancestor_tree = _core_mod.past_ancestor_tree
    past_forest_profile = _core_mod.past_forest_profile
    past_predecessors = _core_mod.past_predecessors
    path_is_feasible = _core_mod.path_is_feasible
    phase_atlas_classify = _core_mod.phase_atlas_classify
    prime_decompose = _core_mod.prime_decompose
    prime_decompose_level3 = _core_mod.prime_decompose_level3
    prove_never = _core_mod.prove_never
    prune_cone_dead_ops = _core_mod.prune_cone_dead_ops
    query_programs = _core_mod.query_programs
    query_sign_possibilities = _core_mod.query_sign_possibilities
    reduce_l1_to_l0 = _core_mod.reduce_l1_to_l0
    render_macro_pyramid = _core_mod.render_macro_pyramid
    render_table_window = _core_mod.render_table_window
    resolve_delta_sign = _core_mod.resolve_delta_sign
    resolve_delta_sign_batch = _core_mod.resolve_delta_sign_batch
    save_phase_atlas_disk = _core_mod.save_phase_atlas_disk
    save_prime_atlas_disk = _core_mod.save_prime_atlas_disk
    save_quotient_disk = _core_mod.save_quotient_disk
    simd_census_l0 = _core_mod.simd_census_l0
    synthesize_cmm_shl = _core_mod.synthesize_cmm_shl
    synthesize_gf2_v3 = _core_mod.synthesize_gf2_v3
    synthesize_gf2_xor = _core_mod.synthesize_gf2_xor
    synthesize_leaf_matrix = _core_mod.synthesize_leaf_matrix
    synthesize_matrix = _core_mod.synthesize_matrix
    synthesize_mcm_shl = _core_mod.synthesize_mcm_shl
    synthesize_sequence = _core_mod.synthesize_sequence
    synthesize_signed_matrix = _core_mod.synthesize_signed_matrix
    trace_genealogy = _core_mod.trace_genealogy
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
    from ._atlas_disk import (
        load_phase_atlas_disk,
        load_prime_atlas_disk,
        lookup_quotient_disk,
        save_phase_atlas_disk,
        save_prime_atlas_disk,
        save_quotient_disk,
    )
    from ._circuit import (
        certify_gf2_circuit,
        synthesize_cmm_shl,
        synthesize_gf2_v3,
        synthesize_gf2_xor,
        synthesize_mcm_shl,
    )
    from ._cone import (
        PathCone,
        path_is_feasible,
        prune_cone_dead_ops,
        query_sign_possibilities,
        resolve_delta_sign,
        resolve_delta_sign_batch,
    )
    from ._past import (
        backward_basin_prove,
        build_phase_atlas,
        cone_router_prove,
        export_lean4_call_infinite_ray,
        hier_backward_basin_prove,
        past_age,
        past_ancestor_tree,
        past_forest_profile,
        past_predecessors,
        phase_atlas_classify,
    )
    from ._prime import (
        build_prime_atlas,
        hunt_prime_frontier,
        inverse_search_hier,
        inverse_search_primes,
        inverse_search_primes_batch,
        prime_decompose,
        prime_decompose_level3,
    )
    from ._programs import (
        build_universal_bct_l0,
        build_universal_cts_l0,
        build_universal_l0,
        build_universal_rc2cm,
        census_depth1_frontier,
        champion_catalog,
        compile_tipl_source,
        eval_universal_bct_l0,
        eval_universal_cts_l0,
        eval_universal_rc2cm,
        export_two_op_decidable_lean4,
        export_universal_rc2cm_lean4,
        flatten_l1_to_l0,
        fuse_relays,
        hoist_hierarchy_info,
        hunt_frontier_batch,
        query_programs,
        reduce_l1_to_l0,
        simd_census_l0,
        synthesize_sequence,
    )
    from ._succinct import SuccinctStore, behavioral_hash, build_succinct_store
    from ._table import (
        inspect_table_cell,
        render_macro_pyramid,
        render_table_window,
        trace_genealogy,
    )
    from ._verify import (
        cone_densities,
        decide_bb_tm,
        decide_skolem_lrs,
        ehrhart_hrep,
        lower_petri_net,
        prove_never,
        verify_its,
        verify_multiloc_its,
        verify_qdq_int8,
    )

from . import bb_bridge, bb_decider  # noqa: E402
from .discover import blind_discover  # noqa: E402
from .search import SequenceAtlas, search_sequence  # noqa: E402


def synthesize_sequences(
    sequences: Iterable[Iterable[int]], *, max_order: int = 5, max_ops: int | None = None,
    max_cache_bytes: int = 8192,
) -> list[dict | None]:
    """Synthesize related sequences in order, preserving None for unsolved prefixes.

    Reuse up to four certified D0 templates for this call only. The estimated
    template budget is capped at 8192 bytes. Pass zero to disable reuse.
    """
    order = _check_int(max_order, "max_order", 1)
    ops = None if max_ops is None else _check_int(max_ops, "max_ops", 1)
    budget = min(_check_int(max_cache_bytes, "max_cache_bytes", 0), 8192)
    if order >= 2**32 or (ops is not None and ops >= 2**63):
        raise OverflowError("synthesis limit exceeds the native argument range")
    if _core_mod is not None:
        return _core_mod.synthesize_sequences(sequences, order, ops, budget)
    from . import _programs
    return _programs.synthesize_sequences(sequences, order, ops, budget)
