//! 3-prime 31-bit CRT-NTT multiplication & squaring for large `BigUint` operands.
//!
//! Primes (all strictly `< 2^31`, zero `u32` overflow in butterflies):
//! - `P1 = 998_244_353 = 119 * 2^23 + 1` (`g = 3`)
//! - `P2 = 2_013_265_921 = 15 * 2^27 + 1` (`g = 31`)
//! - `P3 = 2_130_706_433 = 127 * 2^24 + 1` (`g = 3`)
//!
//! Combined modulus `M = P1 * P2 * P3 ≈ 2^91.79` exceeds `27 * N * (2^32 - 1)^2` up to
//! `N = 2^23` (128 Mbit operands), reconstructing exact base-`2^32` convolution sums in `u128`.

use num_bigint::BigUint;

pub(crate) const P1: u32 = 998_244_353;
pub(crate) const G1: u32 = 3;
pub(crate) const P2: u32 = 2_013_265_921;
pub(crate) const G2: u32 = 31;
pub(crate) const P3: u32 = 2_130_706_433;
pub(crate) const G3: u32 = 3;

pub(crate) const P1_P2: u64 = (P1 as u64) * (P2 as u64);
pub(crate) const INV_P1_MOD_P2: u32 = 1_913_434_555;
pub(crate) const INV_P1P2_MOD_P3: u32 = 707_980_796;

pub(crate) const NTT_MIN_LIMBS: usize = 512;
pub(crate) const NTT_MAX_OUT_LIMBS: usize = 1 << 23;

const P1_INV: u32 = mont_neg_inv(P1);
const P2_INV: u32 = mont_neg_inv(P2);
const P3_INV: u32 = mont_neg_inv(P3);

const fn mont_neg_inv(p: u32) -> u32 {
    let mut inv = 1u32;
    let mut i = 0;
    while i < 5 {
        inv = inv.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

const fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u32 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    res as u32
}

#[inline(always)]
fn mont_reduce<const P: u32, const P_INV: u32>(t: u64) -> u32 {
    let m = (t as u32).wrapping_mul(P_INV);
    let u = ((t + (m as u64) * (P as u64)) >> 32) as u32;
    if u >= P {
        u - P
    } else {
        u
    }
}

#[inline(always)]
fn add_mod<const P: u32>(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P {
        s - P
    } else {
        s
    }
}

#[inline(always)]
fn sub_mod<const P: u32>(a: u32, b: u32) -> u32 {
    if a >= b {
        a - b
    } else {
        a + P - b
    }
}

fn build_roots<const P: u32, const P_INV: u32, const G: u32, const INV: bool>(
    n: usize,
) -> Vec<u32> {
    let mut roots = vec![0u32; n];
    let half = n >> 1;
    let mut step = mod_pow(G as u64, ((P - 1) / (n as u32)) as u64, P as u64);
    if INV {
        step = mod_pow(step as u64, (P - 2) as u64, P as u64);
    }
    let w_mont = (((step as u64) << 32) % (P as u64)) as u32;
    let one_mont = ((1u64 << 32) % (P as u64)) as u32;
    roots[half] = one_mont;
    for j in 1..half {
        roots[half + j] = mont_reduce::<P, P_INV>((roots[half + j - 1] as u64) * (w_mont as u64));
    }
    let mut h = half >> 1;
    while h >= 1 {
        for j in 0..h {
            roots[h + j] = roots[(h << 1) + (j << 1)];
        }
        h >>= 1;
    }
    roots
}

fn ntt_dif<const P: u32, const P_INV: u32>(a: &mut [u32], roots: &[u32]) {
    let mut half = a.len() >> 1;
    while half >= 1 {
        let len = half << 1;
        let stage = &roots[half..len];
        for chunk in a.chunks_exact_mut(len) {
            let (lo, hi) = chunk.split_at_mut(half);
            for ((u_ref, v_ref), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(stage.iter()) {
                let (u, v) = (*u_ref, *v_ref);
                *u_ref = add_mod::<P>(u, v);
                *v_ref = mont_reduce::<P, P_INV>((sub_mod::<P>(u, v) as u64) * (w as u64));
            }
        }
        half >>= 1;
    }
}

fn ntt_dit_inv<const P: u32, const P_INV: u32>(a: &mut [u32], inv_roots: &[u32]) {
    let n = a.len();
    let mut half = 1;
    while half < n {
        let len = half << 1;
        let stage = &inv_roots[half..len];
        for chunk in a.chunks_exact_mut(len) {
            let (lo, hi) = chunk.split_at_mut(half);
            for ((u_ref, v_ref), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(stage.iter()) {
                let u = *u_ref;
                let v = mont_reduce::<P, P_INV>((*v_ref as u64) * (w as u64));
                *u_ref = add_mod::<P>(u, v);
                *v_ref = sub_mod::<P>(u, v);
            }
        }
        half = len;
    }
    let inv_n = mod_pow(n as u64, (P - 2) as u64, P as u64) as u64;
    let r = (1u64 << 32) % (P as u64);
    let r2 = (r * r) % (P as u64);
    let scale = (inv_n * r2) % (P as u64);
    for x in a.iter_mut() {
        *x = mont_reduce::<P, P_INV>((*x as u64) * scale);
    }
}

fn convolve_mod<const P: u32, const P_INV: u32, const G: u32>(
    a: &BigUint,
    b: &BigUint,
    n: usize,
    scratch: &mut [u32],
) -> Vec<u32> {
    let mut fa = vec![0u32; n];
    for (dst, d) in fa.iter_mut().zip(a.iter_u32_digits()) {
        *dst = d % P;
    }
    let mut lb = 0usize;
    for (dst, d) in scratch.iter_mut().zip(b.iter_u32_digits()) {
        *dst = d % P;
        lb += 1;
    }
    scratch[lb..].fill(0);
    let fwd = build_roots::<P, P_INV, G, false>(n);
    ntt_dif::<P, P_INV>(&mut fa, &fwd);
    ntt_dif::<P, P_INV>(scratch, &fwd);
    for (x, &y) in fa.iter_mut().zip(scratch.iter()) {
        *x = mont_reduce::<P, P_INV>((*x as u64) * (y as u64));
    }
    let inv = build_roots::<P, P_INV, G, true>(n);
    ntt_dit_inv::<P, P_INV>(&mut fa, &inv);
    fa
}

fn square_mod<const P: u32, const P_INV: u32, const G: u32>(a: &BigUint, n: usize) -> Vec<u32> {
    let mut fa = vec![0u32; n];
    for (dst, d) in fa.iter_mut().zip(a.iter_u32_digits()) {
        *dst = d % P;
    }
    let fwd = build_roots::<P, P_INV, G, false>(n);
    ntt_dif::<P, P_INV>(&mut fa, &fwd);
    for x in &mut fa {
        let v = *x as u64;
        *x = mont_reduce::<P, P_INV>(v * v);
    }
    let inv = build_roots::<P, P_INV, G, true>(n);
    ntt_dit_inv::<P, P_INV>(&mut fa, &inv);
    fa
}

fn crt_reconstruct(r1: &[u32], r2: &[u32], r3: &[u32], out_len: usize) -> BigUint {
    let mut out = Vec::with_capacity(out_len + 2);
    let mut carry = 0u128;
    for k in 0..out_len {
        let a1 = r1[k] as u64;
        let a2 = r2[k] as u64;
        let a3 = r3[k] as u64;
        let d1 = if a2 >= a1 {
            a2 - a1
        } else {
            a2 + P2 as u64 - a1
        };
        let t1 = (d1 * INV_P1_MOD_P2 as u64) % P2 as u64;
        let x12 = a1 + t1 * P1 as u64;
        let x12_m3 = x12 % P3 as u64;
        let d2 = if a3 >= x12_m3 {
            a3 - x12_m3
        } else {
            a3 + P3 as u64 - x12_m3
        };
        let t2 = (d2 * INV_P1P2_MOD_P3 as u64) % P3 as u64;
        let coeff = (x12 as u128) + (t2 as u128) * (P1_P2 as u128);
        let sum = coeff + carry;
        out.push(sum as u32);
        carry = sum >> 32;
    }
    while carry > 0 {
        out.push(carry as u32);
        carry >>= 32;
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    BigUint::new(out)
}

#[inline]
pub(crate) fn should_use_ntt(a: &BigUint, b: &BigUint) -> bool {
    let la = a.iter_u32_digits().len();
    let lb = b.iter_u32_digits().len();
    la.min(lb) >= NTT_MIN_LIMBS && la.saturating_add(lb) <= NTT_MAX_OUT_LIMBS
}

#[must_use]
pub(crate) fn mul_biguint(a: &BigUint, b: &BigUint) -> BigUint {
    let la = a.iter_u32_digits().len();
    let lb = b.iter_u32_digits().len();
    let out_len = la.saturating_add(lb);
    if la.min(lb) < NTT_MIN_LIMBS || out_len > NTT_MAX_OUT_LIMBS {
        return a * b;
    }
    let n = out_len.next_power_of_two();
    let mut scratch = vec![0u32; n];
    let r1 = convolve_mod::<P1, P1_INV, G1>(a, b, n, &mut scratch);
    let r2 = convolve_mod::<P2, P2_INV, G2>(a, b, n, &mut scratch);
    let r3 = convolve_mod::<P3, P3_INV, G3>(a, b, n, &mut scratch);
    drop(scratch);
    crt_reconstruct(&r1, &r2, &r3, out_len)
}

#[must_use]
pub(crate) fn sqr_biguint(a: &BigUint) -> BigUint {
    let la = a.iter_u32_digits().len();
    let out_len = la.saturating_mul(2);
    if la < NTT_MIN_LIMBS || out_len > NTT_MAX_OUT_LIMBS {
        return a * a;
    }
    let n = out_len.next_power_of_two();
    let r1 = square_mod::<P1, P1_INV, G1>(a, n);
    let r2 = square_mod::<P2, P2_INV, G2>(a, n);
    let r3 = square_mod::<P3, P3_INV, G3>(a, n);
    crt_reconstruct(&r1, &r2, &r3, out_len)
}
