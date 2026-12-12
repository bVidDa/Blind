//! Stream bounded chunks of pool-local program IDs and priors. No pool or
//! program pointers are retained between calls.
use crate::{err_json, read_cstr, to_c_string, BlindPool};
use blind_store::orbit_bridge::{IndexedOrbit, OrbitRow};
use core::ffi::{c_char, c_int};
use serde::Serialize;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Serialize)]
struct Reply {
    ok: bool,
    results: Vec<OrbitRow>,
}

/// Open one query batch, returning null if the parameters are unsupported.
///
/// # Safety
/// request is a NUL-terminated UTF-8 JSON tuple of seed, coordinate, prefixes
/// and cap. Every non-null handle must be consumed by blind_orbit_finish_json.
#[no_mangle]
pub unsafe extern "C" fn blind_orbit_new_json(request: *const c_char) -> *mut IndexedOrbit {
    catch_unwind(|| {
        let (seed, var, prefixes, limit) = serde_json::from_str(read_cstr(request).ok()?).ok()?;
        let batch = IndexedOrbit::new(seed, var, prefixes, limit)?;
        Some(Box::into_raw(Box::new(batch)))
    })
    .ok()
    .flatten()
    .unwrap_or(std::ptr::null_mut())
}

/// Append rows of (program ID, min PID, count, numerator, exponent). Return
/// zero on success. On failure discard the batch and use scalar queries.
///
/// # Safety
/// Both handles must be live and exclusively borrowed. rows points to count
/// readable, aligned arrays of five u64s. Each chunk holds at most 64 rows.
#[no_mangle]
pub unsafe extern "C" fn blind_pool_orbit_push(
    pool: *mut BlindPool,
    handle: *mut IndexedOrbit,
    rows: *const [u64; 5],
    count: usize,
) -> c_int {
    catch_unwind(AssertUnwindSafe(|| {
        let bp = pool.as_mut()?;
        let batch = handle.as_mut()?;
        if rows.is_null() || count > 64 {
            return None;
        }
        for &[id, pid, n, weight, shift] in std::slice::from_raw_parts(rows, count) {
            let ir = bp.programs.resolve(&bp.pool, id)?;
            if !batch.push(
                &mut bp.pool,
                ir,
                (pid, n, weight.into(), shift.try_into().ok()?),
            ) {
                return None;
            }
        }
        Some(0)
    }))
    .ok()
    .flatten()
    .unwrap_or(-1)
}

/// Consume a batch, returning an owned C string on success or null on discard.
///
/// # Safety
/// handle is null or an exclusively owned handle from blind_orbit_new_json.
/// It cannot be reused. Release a non-null reply with blind_free_cstr.
#[no_mangle]
pub unsafe extern "C" fn blind_orbit_finish_json(
    handle: *mut IndexedOrbit,
    discard: c_int,
) -> *mut c_char {
    if handle.is_null() {
        return std::ptr::null_mut();
    }
    catch_unwind(AssertUnwindSafe(|| {
        let batch = Box::from_raw(handle);
        if discard != 0 {
            return std::ptr::null_mut();
        }
        let reply = Reply {
            ok: true,
            results: batch.finish(),
        };
        match serde_json::to_string(&reply) {
            Ok(s) => to_c_string(s),
            Err(e) => err_json(e),
        }
    }))
    .unwrap_or_else(|_| err_json("panic in orbit batch"))
}
