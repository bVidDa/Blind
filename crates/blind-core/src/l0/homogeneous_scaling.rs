//! Axiom 21 (`HomogeneousScaling`): Exact 1-homogeneous ray-scaling non-termination solver &
//! independent micro-verifier for flat L0/D0 programs.
//!
//! Because every flat L0/D0 `CompactOp` is strictly 1-homogeneous (`stepOp (k * st) = k * stepOp st`
//! for all `k > 0`), if `anchor = runSteps prefix_steps init` satisfies `st[stop_var] > 0`
//! throughout `0..=(prefix_steps + period)` and `runSteps period anchor = scale * anchor` with
//! `scale >= 2`, then `runSteps (period * q + r) anchor = (scale^q) * runSteps r anchor`, proving
//! `x[stop_var] > 0` for all `t >= 0`.
//!
//! Valid strictly for flat L0/D0 programs (`CALL` loops are not 1-homogeneous and reject this
//! axiom in `hier_prove.rs`).

use blind_bigint::Nat;
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use serde::Serialize;

use crate::literal::{step_ops_nat, try_step_ops_u64};

/// Maximum `prefix_steps` accepted by the independent `HomogeneousScaling` verifier.
pub const MAX_SCALING_PREFIX: usize = 256;

/// Maximum `period` accepted by the independent `HomogeneousScaling` verifier.
pub const MAX_SCALING_PERIOD: usize = 64;

/// Maximum `width` explored by the fast detector (verifier accepts any `width > 0`).
const MAX_DETECT_WIDTH: usize = 12;

/// Maximum `ops.len()` explored by the fast detector (verifier accepts any `ops.len()`).
const MAX_DETECT_OPS: usize = 24;

/// Maximum initial bit-length explored by the fast detector.
const MAX_DETECT_INIT_BITS: u64 = 128;

/// Extra bit-length headroom allowed during fast detection.
const DETECT_BIT_HEADROOM: u64 = 2048;

/// Extra bit-length safety cap in the independent verifier against forged certificates.
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// Independently verifiable 1-homogeneous ray-scaling witness proving `state[stop_var] > 0` forever.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HomogeneousScalingCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub period: usize,
    pub scale: u64,
}

#[inline]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

fn primitive_dir_u64(st: &[u64]) -> Option<(Vec<u64>, u64)> {
    let g = st.iter().copied().fold(0u64, gcd_u64);
    if g == 0 {
        return None;
    }
    let dir: Vec<u64> = st.iter().map(|&v| v / g).collect();
    Some((dir, g))
}

fn primitive_dir_nat(st: &[Nat]) -> Option<(Vec<Nat>, Nat)> {
    let mut g = Nat::ZERO;
    for v in st {
        if !v.is_zero() {
            g = if g.is_zero() {
                v.clone()
            } else {
                gcd_nat(g, v.clone())
            };
            if g == Nat::ONE {
                break;
            }
        }
    }
    if g.is_zero() {
        return None;
    }
    let dir: Vec<Nat> = if g == Nat::ONE {
        st.to_vec()
    } else {
        st.iter().map(|v| v.div_rem(&g).0).collect()
    };
    Some((dir, g))
}

/// Fast `O(T)` primitive-direction detector for `ProofAxiom::HomogeneousScaling`.
#[must_use]
pub fn try_prove_never_homogeneous_scaling(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HomogeneousScalingCert> {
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
    let max_total = MAX_SCALING_PREFIX + MAX_SCALING_PERIOD;
    let bit_cap = init_max_bits.saturating_add(DETECT_BIT_HEADROOM);

    let mut seen: FxHashMap<Vec<Nat>, Vec<(usize, Nat)>> = FxHashMap::default();
    seen.reserve(64);
    let mut start_step = 0usize;
    let mut st_nat: Vec<Nat>;

    if let Some(mut u) = initial
        .iter()
        .map(Nat::to_u64)
        .collect::<Option<Vec<u64>>>()
    {
        let mut seen_u: FxHashMap<Vec<u64>, Vec<(usize, u64)>> = FxHashMap::default();
        seen_u.reserve(64);
        if let Some((dir0, g0)) = primitive_dir_u64(&u) {
            seen_u.entry(dir0).or_default().push((0, g0));
        }
        let mut prev = u.clone();
        let mut overflowed = false;
        for step in 1..=max_total {
            prev.copy_from_slice(&u);
            if !try_step_ops_u64(ops, &mut u) {
                u = prev;
                start_step = step - 1;
                overflowed = true;
                break;
            }
            if u[stop_var] == 0 {
                return None;
            }
            if let Some((dir, g)) = primitive_dir_u64(&u) {
                if let Some(entries) = seen_u.get(&dir) {
                    for &(t0, g0) in entries.iter().rev() {
                        let period = step - t0;
                        if t0 <= MAX_SCALING_PREFIX
                            && (1..=MAX_SCALING_PERIOD).contains(&period)
                            && g0 > 0
                            && g % g0 == 0
                        {
                            let scale = g / g0;
                            if scale >= 2 {
                                let cert = HomogeneousScalingCert {
                                    stop_var,
                                    prefix_steps: t0,
                                    period,
                                    scale,
                                };
                                if verify_homogeneous_scaling_cert(ops, width, initial, &cert) {
                                    return Some(cert);
                                }
                            }
                        }
                    }
                }
                if step <= MAX_SCALING_PREFIX {
                    seen_u.entry(dir).or_default().push((step, g));
                }
            }
        }
        if !overflowed {
            return None;
        }
        st_nat = u.into_iter().map(Nat::from_u64).collect();
        for (dir_u, entries) in seen_u {
            let dir_n: Vec<Nat> = dir_u.into_iter().map(Nat::from_u64).collect();
            let ent_n: Vec<(usize, Nat)> = entries
                .into_iter()
                .map(|(t, g)| (t, Nat::from_u64(g)))
                .collect();
            seen.insert(dir_n, ent_n);
        }
    } else {
        st_nat = initial.to_vec();
        if let Some((dir0, g0)) = primitive_dir_nat(&st_nat) {
            seen.entry(dir0).or_default().push((0, g0));
        }
    }

    for step in (start_step + 1)..=max_total {
        step_ops_nat(ops, &mut st_nat);
        if st_nat[stop_var].is_zero() || st_nat.iter().any(|v| v.bit_len() > bit_cap) {
            return None;
        }
        if let Some((dir, g)) = primitive_dir_nat(&st_nat) {
            if let Some(entries) = seen.get(&dir) {
                for (t0, g0) in entries.iter().rev() {
                    let period = step - *t0;
                    if *t0 <= MAX_SCALING_PREFIX
                        && (1..=MAX_SCALING_PERIOD).contains(&period)
                        && !g0.is_zero()
                    {
                        let (q, rem) = g.div_rem(g0);
                        if rem.is_zero() {
                            if let Some(scale) = q.to_u64().filter(|&s| s >= 2) {
                                let cert = HomogeneousScalingCert {
                                    stop_var,
                                    prefix_steps: *t0,
                                    period,
                                    scale,
                                };
                                if verify_homogeneous_scaling_cert(ops, width, initial, &cert) {
                                    return Some(cert);
                                }
                            }
                        }
                    }
                }
            }
            if step <= MAX_SCALING_PREFIX {
                seen.entry(dir).or_default().push((step, g));
            }
        }
    }
    None
}

/// Independent micro-verifier for `HomogeneousScalingCert` (flat L0/D0 only).
#[must_use]
pub fn verify_homogeneous_scaling_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &HomogeneousScalingCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.period == 0
        || cert.period > MAX_SCALING_PERIOD
        || cert.prefix_steps > MAX_SCALING_PREFIX
        || cert.scale < 2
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
    let scale_nat = Nat::from_u64(cert.scale);
    anchor
        .iter()
        .zip(&st)
        .all(|(a, b)| a.mul_ref(&scale_nat) == *b)
}
