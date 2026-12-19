//! Axiom 10 (`PeriodicOrbit`): Exact finite-lasso detection and independent verification
//! proving `state[stop_var] > 0` for all `t >= 0` whenever the trajectory enters a finite
//! deterministic cycle without ever hitting `state[stop_var] == 0`.
//!
//! Zero floats, 100% sound: the independent verifier literally simulates `prefix_steps`
//! steps, snapshots `anchor`, simulates `period` steps confirming `state[stop_var] > 0`
//! at every step `0..=(prefix_steps + period)`, and verifies exact equality `state == anchor`.

use blind_bigint::Nat;
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use serde::Serialize;

use crate::literal::{step_ops_nat, try_step_ops_u64};

/// Maximum `prefix_steps` accepted by the independent `PeriodicOrbit` verifier.
pub const MAX_PERIODIC_PREFIX: usize = 2048;

/// Maximum `period` accepted by the independent `PeriodicOrbit` verifier.
pub const MAX_PERIODIC_PERIOD: usize = 256;

/// Maximum total literal steps (`prefix_steps + period`) explored by the fast detector.
const MAX_DETECT_STEPS: usize = MAX_PERIODIC_PREFIX + MAX_PERIODIC_PERIOD;

/// Maximum `width` explored by the fast detector (verifier accepts any `width > 0`).
const MAX_DETECT_WIDTH: usize = 12;

/// Maximum `ops.len()` explored by the fast detector (verifier accepts any `ops.len()`).
const MAX_DETECT_OPS: usize = 16;

/// Maximum initial value bit-length explored by the fast detector (verifier accepts any size).
const MAX_DETECT_INIT_BITS: u64 = 128;

/// Extra bit-length headroom allowed during fast detection before aborting growing orbits.
const DETECT_BIT_HEADROOM: u64 = 512;

/// Extra bit-length safety cap in the independent verifier against forged exploding certificates.
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// Independently verifiable finite-lasso witness proving `state[stop_var] > 0` forever.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PeriodicOrbitCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub period: usize,
}

/// Fast exact lasso detector (`<= 2304` literal steps, `u64` fast loop with `Nat` fallback)
/// for `ProofAxiom::PeriodicOrbit`.
///
/// Uses an exact hash table over states to find the minimal `(prefix_steps, period)` such
/// that `runSteps (prefix_steps + period) initial == runSteps prefix_steps initial` and
/// `state[stop_var] > 0` for every step `0..=(prefix_steps + period)`.
#[must_use]
pub fn try_prove_never_periodic_orbit(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PeriodicOrbitCert> {
    if width == 0
        || initial.len() != width
        || stop_var >= width
        || initial[stop_var].is_zero()
        || width > MAX_DETECT_WIDTH
        || ops.len() > MAX_DETECT_OPS
    {
        return None;
    }
    let init_max_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    if init_max_bits > MAX_DETECT_INIT_BITS {
        return None;
    }
    let bit_cap = init_max_bits.saturating_add(DETECT_BIT_HEADROOM);

    let mut seen: FxHashMap<Vec<Nat>, usize> = FxHashMap::default();
    let mut start_step = 0usize;
    let mut st: Vec<Nat>;

    if initial.iter().all(|v| v.to_u64().is_some()) {
        let mut cur = [0u64; MAX_DETECT_WIDTH];
        for (i, v) in initial.iter().enumerate() {
            cur[i] = v.to_u64().unwrap();
        }
        let mut seen_u: FxHashMap<[u64; MAX_DETECT_WIDTH], usize> = FxHashMap::default();
        seen_u.reserve(64);
        seen_u.insert(cur, 0);
        let mut overflowed = false;
        for step in 1..=MAX_DETECT_STEPS {
            let prev = cur;
            if !try_step_ops_u64(ops, &mut cur[..width]) {
                cur = prev;
                start_step = step - 1;
                overflowed = true;
                break;
            }
            if cur[stop_var] == 0 {
                return None;
            }
            if let Some(&prefix_steps) = seen_u.get(&cur) {
                let period = step - prefix_steps;
                if prefix_steps <= MAX_PERIODIC_PREFIX && period <= MAX_PERIODIC_PERIOD {
                    let cert = PeriodicOrbitCert {
                        stop_var,
                        prefix_steps,
                        period,
                    };
                    return verify_periodic_orbit_cert(ops, width, initial, &cert).then_some(cert);
                }
                return None;
            }
            seen_u.insert(cur, step);
        }
        if !overflowed {
            return None;
        }
        st = cur[..width].iter().copied().map(Nat::from_u64).collect();
        seen.reserve(seen_u.len());
        for (k, v) in seen_u {
            seen.insert(k[..width].iter().copied().map(Nat::from_u64).collect(), v);
        }
    } else {
        st = initial.to_vec();
        seen.reserve(32);
        seen.insert(st.clone(), 0);
    }

    for step in (start_step + 1)..=MAX_DETECT_STEPS {
        step_ops_nat(ops, &mut st);
        if st[stop_var].is_zero() {
            return None;
        }
        if let Some(&prefix_steps) = seen.get(&st) {
            let period = step - prefix_steps;
            if prefix_steps <= MAX_PERIODIC_PREFIX && period <= MAX_PERIODIC_PERIOD {
                let cert = PeriodicOrbitCert {
                    stop_var,
                    prefix_steps,
                    period,
                };
                return verify_periodic_orbit_cert(ops, width, initial, &cert).then_some(cert);
            }
            return None;
        }
        if st.iter().any(|v| v.bit_len() > bit_cap) {
            return None;
        }
        seen.insert(st.clone(), step);
    }
    None
}

/// Completely independent micro-verifier for `PeriodicOrbitCert`.
///
/// Literally simulates `prefix_steps` passes from `initial`, checks `st[sv] > 0` at every
/// step `0..=prefix_steps`, snapshots `anchor = st`, simulates `period` passes checking
/// `st[sv] > 0` at every step, and verifies `st == anchor`.
#[must_use]
pub fn verify_periodic_orbit_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &PeriodicOrbitCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.period == 0
        || cert.period > MAX_PERIODIC_PERIOD
        || cert.prefix_steps > MAX_PERIODIC_PREFIX
    {
        return false;
    }
    let init_max_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    let bit_cap = init_max_bits.saturating_add(VERIFY_BIT_HEADROOM);

    if let Some(mut cur) = initial
        .iter()
        .map(Nat::to_u64)
        .collect::<Option<Vec<u64>>>()
    {
        let mut prev = cur.clone();
        let mut pfx_done = 0usize;
        let mut overflow = false;
        for _ in 0..cert.prefix_steps {
            prev.copy_from_slice(&cur);
            if !try_step_ops_u64(ops, &mut cur) {
                cur.copy_from_slice(&prev);
                overflow = true;
                break;
            }
            if cur[sv] == 0 {
                return false;
            }
            pfx_done += 1;
        }
        if !overflow {
            let anchor_u = cur.clone();
            let mut per_done = 0usize;
            for _ in 0..cert.period {
                prev.copy_from_slice(&cur);
                if !try_step_ops_u64(ops, &mut cur) {
                    cur.copy_from_slice(&prev);
                    overflow = true;
                    break;
                }
                if cur[sv] == 0 {
                    return false;
                }
                per_done += 1;
            }
            if !overflow {
                return cur == anchor_u;
            }
            let anchor: Vec<Nat> = anchor_u.into_iter().map(Nat::from_u64).collect();
            let mut st: Vec<Nat> = cur.into_iter().map(Nat::from_u64).collect();
            for _ in per_done..cert.period {
                step_ops_nat(ops, &mut st);
                if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
                    return false;
                }
            }
            return st == anchor;
        }
        let mut st: Vec<Nat> = cur.into_iter().map(Nat::from_u64).collect();
        for _ in pfx_done..cert.prefix_steps {
            step_ops_nat(ops, &mut st);
            if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
                return false;
            }
        }
        let anchor = st.clone();
        for _ in 0..cert.period {
            step_ops_nat(ops, &mut st);
            if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
                return false;
            }
        }
        return st == anchor;
    }

    let mut st = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
            return false;
        }
    }
    let anchor = st.clone();
    for _ in 0..cert.period {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
            return false;
        }
    }
    st == anchor
}

/// Fast structural hint: returns `true` iff the cycle contains a constant nonzero affine ray
/// of `>= 3` consecutive identical steps (e.g., an Axiom 8 Euclidean sawtooth descent).
#[must_use]
pub(crate) fn orbit_has_linear_ray(
    ops: &[CompactOp],
    initial: &[Nat],
    cert: &PeriodicOrbitCert,
) -> bool {
    if cert.period < 12 {
        return false;
    }
    let mut st = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
    }
    let mut s1 = st.clone();
    step_ops_nat(ops, &mut s1);
    let mut run = 0usize;
    let mut prev_eq = false;
    for _ in 0..cert.period {
        let mut s2 = s1.clone();
        step_ops_nat(ops, &mut s2);
        // Constant affine step: s2 - s1 == s1 - st  <=>  s2 + st == 2 * s1 (zero floats, Nat only).
        let is_lin = s1 != st
            && st
                .iter()
                .zip(&s1)
                .zip(&s2)
                .all(|((a, b), c)| a.add_ref(c) == b.add_ref(b));
        if is_lin {
            run = if prev_eq { run + 1 } else { 2 };
            if run >= 4 {
                return true;
            }
        } else {
            run = 0;
        }
        prev_eq = is_lin;
        st = s1;
        s1 = s2;
    }
    false
}
