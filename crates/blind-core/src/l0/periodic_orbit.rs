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

use crate::literal::step_ops_nat;

/// Maximum `prefix_steps` accepted by the independent `PeriodicOrbit` verifier.
pub const MAX_PERIODIC_PREFIX: usize = 256;

/// Maximum `period` accepted by the independent `PeriodicOrbit` verifier.
pub const MAX_PERIODIC_PERIOD: usize = 256;

/// Maximum total literal steps (`prefix_steps + period`) explored by the fast detector.
const MAX_DETECT_STEPS: usize = 256;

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

/// Fast exact lasso detector (`<= 256` literal steps) for `ProofAxiom::PeriodicOrbit`.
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

    let mut st = initial.to_vec();
    let mut seen: FxHashMap<Vec<Nat>, usize> = FxHashMap::default();
    seen.reserve(32);
    seen.insert(st.clone(), 0);

    for step in 1..=MAX_DETECT_STEPS {
        step_ops_nat(ops, &mut st);
        if st[stop_var].is_zero() {
            return None;
        }
        if let Some(&prefix_steps) = seen.get(&st) {
            let period = step - prefix_steps;
            let cert = PeriodicOrbitCert {
                stop_var,
                prefix_steps,
                period,
            };
            return verify_periodic_orbit_cert(ops, width, initial, &cert).then_some(cert);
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
