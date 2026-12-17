//! Prime PID Sieve, PrimeAtlas, and compositional / hierarchical inverse synthesis C ABI surface.

use blind_dispatch::inverse::{
    inverse_search_hier_report, inverse_search_primes_batch_report, inverse_search_primes_report,
    InverseBatchProfile, InverseHierProfile, InversePrimesProfile,
};
use blind_dispatch::parse::parse_pos_pid;
use blind_dispatch::prime::{
    build_prime_atlas_report, hunt_prime_frontier_report, prime_decompose_by_pid,
    prime_decompose_level3_report, prime_decompose_report, PrimeAtlasProfile,
};
use core::ffi::c_char;
use serde_json::json;

use crate::{dispatch_cstr_report, dispatch_report, read_cstr};

/// 3-level Prime PID Sieve decomposition for a flat L0 PID.
///
/// `flags`: bit 0 (`1`) includes Level 3 asymptotic conjugacy tag.
///
/// # Safety
/// `pid_cstr` must be a valid NUL-terminated decimal string (`>= 1`).
#[no_mangle]
pub unsafe extern "C" fn blind_prime_decompose_json(
    pid_cstr: *const c_char,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_prime_decompose_json", || {
        let raw = read_cstr(pid_cstr)?;
        let pid_nat = parse_pos_pid(raw)?;
        prime_decompose_by_pid(&pid_nat, (flags & 1) != 0, None)
    })
}

/// 3-level Prime PID Sieve decomposition from a JSON query `{pid, include_asymptotic?, limits?}`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_prime_decompose_query_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_prime_decompose_query_json",
        prime_decompose_report,
    )
}

/// Level 3 Prime Sieve decomposition (Pass-1 exact homogeneous-cone arithmetic pruning + Level 1+2).
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_prime_decompose_level3_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_prime_decompose_level3_json",
        prime_decompose_level3_report,
    )
}

/// Fast exact L0 Prime PID Frontier scanner over `[start, start + count)`.
///
/// `flags`: bit 0 (`1`) enables `prove_primes`.
///
/// # Safety
/// Caller must free the returned C string with `blind_free_cstr`.
#[no_mangle]
pub unsafe extern "C" fn blind_hunt_prime_frontier_json(
    start: u64,
    count: u64,
    flags: u32,
) -> *mut c_char {
    dispatch_report("blind_hunt_prime_frontier_json", || {
        let req = json!({
            "start": start,
            "count": count,
            "prove_primes": (flags & 1) != 0,
        });
        hunt_prime_frontier_report(&req, None)
    })
}

/// Build an exact irreducible `PrimeAtlas` over `[p0, p0 + count)` and return stats + entries JSON.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_build_prime_atlas_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_build_prime_atlas_json", |req| {
        build_prime_atlas_report(req, PrimeAtlasProfile::ffi())
    })
}

/// Compositional inverse program synthesis over `PrimeAtlas` from a JSON query object.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_primes_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_inverse_search_primes_json", |req| {
        inverse_search_primes_report(req, InversePrimesProfile::ffi())
    })
}

/// Ordered batch compositional inverse program synthesis sharing one `PrimeAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_primes_batch_json(
    query_json: *const c_char,
) -> *mut c_char {
    dispatch_cstr_report(
        query_json,
        "blind_inverse_search_primes_batch_json",
        |req| inverse_search_primes_batch_report(req, InverseBatchProfile::ffi()),
    )
}

/// Hierarchical `CALL`-Lift Inverse Program Synthesis over `PrimeAtlas`.
///
/// # Safety
/// `query_json` must be a valid NUL-terminated UTF-8 JSON string.
#[no_mangle]
pub unsafe extern "C" fn blind_inverse_search_hier_json(query_json: *const c_char) -> *mut c_char {
    dispatch_cstr_report(query_json, "blind_inverse_search_hier_json", |req| {
        inverse_search_hier_report(req, InverseHierProfile::ffi())
    })
}
