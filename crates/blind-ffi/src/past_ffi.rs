//! Forest of the Past, Axioms 17-18 non-termination provers, and PhaseAtlas C ABI surface.

use blind_dispatch::past::{
    backward_basin_prove_report, cone_router_prove_report, export_lean4_call_infinite_ray,
    hier_backward_basin_prove_report, past_age_report, past_ancestor_tree_report,
    past_forest_profile_report, past_predecessors_report, HierBasinProfile, PastAgeProfile,
    PastTreeProfile,
};
use blind_dispatch::phase_atlas::{
    phase_atlas_classify_report, phase_atlas_report, PhaseAtlasProfile,
};
use core::ffi::c_char;

use crate::dispatch_cstr_report;

/// Compute exact 1-step concrete backward pre-image `P^{-1}(state)` over JSON
/// (supports both flat L0 programs and hierarchical `CALL` regions via `inv_region_concrete`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_predecessors_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_past_predecessors_json",
        past_predecessors_report,
    )
}

/// Compute bounded BFS backward ancestor tree `P^{-k}(root)` over JSON
/// (uses `past_ancestor_tree` on flat regions and `inv_region_concrete` on `CALL` regions).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_ancestor_tree_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_past_ancestor_tree_json", |req| {
        past_ancestor_tree_report(req, PastTreeProfile::ffi())
    })
}

/// Compute full Forest-of-the-Past profile (`is_conservative`, `box_goe_permille`,
/// `exact_goe_density`, `basin_saturated`, `basin_layers`, `basin_cones`) over JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_forest_profile_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_past_forest_profile_json",
        past_forest_profile_report,
    )
}

/// Exact backward age computation (`P^{-T}(state)`).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_past_age_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_past_age_json", |req| {
        past_age_report(req, PastAgeProfile::compact())
    })
}

/// Attempt an Axiom 18 (`BackwardBasinSaturation`) non-termination proof with optional Lean 4 / SMT2.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_backward_basin_prove_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_backward_basin_prove_json",
        backward_basin_prove_report,
    )
}

/// Attempt an Axiom 17 (`ConeRouterLock`) non-termination proof with optional Lean 4 / SMT2.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_cone_router_prove_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_cone_router_prove_json",
        cone_router_prove_report,
    )
}

/// Hierarchical Axiom 18 non-termination prover for depth-1 `CALL` programs.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_hier_backward_basin_prove_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_hier_backward_basin_prove_json", |req| {
        hier_backward_basin_prove_report(req, HierBasinProfile::Ffi)
    })
}

/// Export a standalone Lean 4 proof certifying an infinite backward pre-image ray for a depth-1 `CALL` program.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_export_lean4_call_infinite_ray_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_export_lean4_call_infinite_ray_json",
        export_lean4_call_infinite_ray,
    )
}

/// Build global zero-float `PhaseAtlas` over `N^width` with optional Lean 4 / SMT2 exports.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_phase_atlas_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_build_phase_atlas_json", |req| {
        phase_atlas_report(req, PhaseAtlasProfile::CompactRaw)
    })
}

/// Classify a concrete state in `N^width` against the program's exact `PhaseAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_phase_atlas_classify_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_phase_atlas_classify_json",
        phase_atlas_classify_report,
    )
}
