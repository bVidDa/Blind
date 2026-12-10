//! Fast zero-float Hankel / Berlekamp-Massey & finite-difference modular pre-screening over `F_P`.
//!
//! Uses exact `u64`/`u128` arithmetic over the 61-bit Mersenne prime `P = 2^61 - 1`
//! (`2_305_843_009_213_693_951`) with ZERO `BigInt` allocations and ZERO floating-point types.
//!
//! Soundness:
//! - Any exact integer polynomial of degree `d` satisfies `Delta^{d+1} == 0 (mod P)`, so
//!   `poly_degree_mod_p` is always `Some(dp)` with `dp <= d` (whenever `len >= d + 2`).
//!   Thus if `poly_degree_mod_p` is `None` or exceeds a degree cap, no exact polynomial of
//!   degree within that cap can exist.
//! - Any exact monic C-finite linear recurrence of order `d` over `Z` reduces to a linear
//!   recurrence of order `<= d` over `F_P`. Because Berlekamp-Massey computes the exact minimal
//!   LFSR order `L = min_lrs_order_mod_p = rank_{F_P}(H)`, `L <= d` is a provable lower bound on
//!   the exact `Q`-order (`rank_{F_P}(H) <= rank_Q(H)`).

use blind_bigint::{Nat, SignedInt};

/// 61-bit Mersenne prime `P = 2^61 - 1` for zero-overflow exact `u64`/`u128` modular arithmetic.
pub const HANKEL_MOD_P: u64 = (1u64 << 61) - 1; // 2_305_843_009_213_693_951

/// Stack-allocated fast-path length threshold (zero heap allocation for `len <= 64`).
const STACK_CAP: usize = 64;

/// Maximum polynomial degree probed by the finite-difference modular pre-screen.
pub const MAX_HANKEL_POLY_DEG: usize = 16;

/// Result of `< 1 us` exact modular Hankel & finite-difference screening over `F_P`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HankelScreen {
    /// Minimal polynomial degree `d` (`0 <= d <= min(len - 2, MAX_HANKEL_POLY_DEG)`) such that
    /// `Delta^{d+1} terms == 0 (mod P)` across all `len - d - 1 >= 1` differences, or `None` if
    /// no polynomial of degree `<= min(len - 2, MAX_HANKEL_POLY_DEG)` fits mod `P`.
    pub poly_degree_mod_p: Option<usize>,
    /// Exact minimal linear recurrence order `L` over `F_P` via Berlekamp-Massey (`0 <= L <= len`).
    pub min_lrs_order_mod_p: usize,
    /// Number of input terms screened.
    pub len: usize,
}

/// Fast division-free reduction of `x: u64` modulo `P = 2^61 - 1`.
#[inline]
#[must_use]
pub const fn reduce_u64_mod_p(x: u64) -> u64 {
    let lo = x & HANKEL_MOD_P;
    let hi = x >> 61;
    let s = lo + hi;
    if s >= HANKEL_MOD_P {
        s - HANKEL_MOD_P
    } else {
        s
    }
}

/// Exact `(a + b) mod P` for `a, b < P`.
#[inline]
#[must_use]
pub const fn add_mod_p(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= HANKEL_MOD_P {
        s - HANKEL_MOD_P
    } else {
        s
    }
}

/// Exact `(a - b) mod P` for `a, b < P`.
#[inline]
#[must_use]
pub const fn sub_mod_p(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + HANKEL_MOD_P - b
    }
}

/// Exact `(a * b) mod P` for `a, b < P` via `u128` Mersenne folding (zero division, zero overflow).
#[inline]
#[must_use]
pub const fn mul_mod_p(a: u64, b: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let lo = (prod as u64) & HANKEL_MOD_P;
    let hi = (prod >> 61) as u64;
    let s = lo + hi;
    if s >= HANKEL_MOD_P {
        s - HANKEL_MOD_P
    } else {
        s
    }
}

/// Exact modular exponentiation `base^exp mod P`.
#[inline]
#[must_use]
pub const fn pow_mod_p(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = mul_mod_p(acc, base);
        }
        base = mul_mod_p(base, base);
        exp >>= 1;
    }
    acc
}

#[inline]
const fn sq_n_mod_p(mut x: u64, mut n: u32) -> u64 {
    while n > 0 {
        x = mul_mod_p(x, x);
        n -= 1;
    }
    x
}

/// Exact modular inverse `a^{-1} mod P` for `0 < a < P` via optimal addition chain for `2^61 - 3`.
///
/// Uses only 60 squarings + 10 multiplications (versus 60 + 60 in generic binary exponentiation).
#[inline]
#[must_use]
pub const fn inv_mod_p(a: u64) -> u64 {
    let x2 = mul_mod_p(mul_mod_p(a, a), a); // 2^2 - 1
    let x3 = mul_mod_p(mul_mod_p(x2, x2), a); // 2^3 - 1
    let x6 = mul_mod_p(sq_n_mod_p(x3, 3), x3); // 2^6 - 1
    let x12 = mul_mod_p(sq_n_mod_p(x6, 6), x6); // 2^12 - 1
    let x15 = mul_mod_p(sq_n_mod_p(x12, 3), x3); // 2^15 - 1
    let x30 = mul_mod_p(sq_n_mod_p(x15, 15), x15); // 2^30 - 1
    let x45 = mul_mod_p(sq_n_mod_p(x30, 15), x15); // 2^45 - 1
    let x57 = mul_mod_p(sq_n_mod_p(x45, 12), x12); // 2^57 - 1
    let x59 = mul_mod_p(sq_n_mod_p(x57, 2), x2); // 2^59 - 1
    mul_mod_p(sq_n_mod_p(x59, 2), a) // 4*(2^59 - 1) + 1 = 2^61 - 3 = P - 2
}

/// Exact zero-allocation reduction of `&Nat` modulo `P = 2^61 - 1`.
///
/// Exploits `2^64 = 8 * 2^61 == 8 (mod 2^61 - 1)` to evaluate multi-limb `BigUint`s via
/// MSB-first Horner's rule without any heap allocation.
#[inline]
#[must_use]
pub fn nat_mod_p(n: &Nat) -> u64 {
    match n {
        Nat::Small(v) => reduce_u64_mod_p(*v),
        Nat::Big(b) => {
            let mut acc = 0u64;
            for digit in b.iter_u64_digits().rev() {
                acc = add_mod_p(mul_mod_p(acc, 8), reduce_u64_mod_p(digit));
            }
            acc
        }
    }
}

/// Exact zero-allocation reduction of `&SignedInt` modulo `P = 2^61 - 1` into `[0, P - 1]`.
#[inline]
#[must_use]
pub fn signed_mod_p(x: &SignedInt) -> u64 {
    match x {
        SignedInt::Small(v) => v.rem_euclid(HANKEL_MOD_P as i128) as u64,
        SignedInt::Big(b) => {
            let mut acc = 0u64;
            for digit in b.magnitude().iter_u64_digits().rev() {
                acc = add_mod_p(mul_mod_p(acc, 8), reduce_u64_mod_p(digit));
            }
            if x.is_negative() && acc != 0 {
                HANKEL_MOD_P - acc
            } else {
                acc
            }
        }
    }
}

/// Compute minimal polynomial degree `d <= min(n - 2, MAX_HANKEL_POLY_DEG)` such that
/// `Delta^{d+1} vals == 0 (mod P)` identically on all `n - d - 1 >= 1` differences.
fn poly_degree_mod_p_slice(vals: &[u64]) -> Option<usize> {
    let n = vals.len();
    if n < 2 {
        return None;
    }
    let max_deg = (n - 2).min(MAX_HANKEL_POLY_DEG);
    let mut stack_buf = [0u64; STACK_CAP];
    let mut heap_buf: Vec<u64>;
    let buf: &mut [u64] = if n <= STACK_CAP {
        stack_buf[..n].copy_from_slice(vals);
        &mut stack_buf[..n]
    } else {
        heap_buf = vals.to_vec();
        &mut heap_buf[..n]
    };

    for deg in 0..=max_deg {
        let rem_len = n - deg - 1;
        let mut all_zero = true;
        for i in 0..rem_len {
            let d = sub_mod_p(buf[i + 1], buf[i]);
            buf[i] = d;
            if d != 0 {
                all_zero = false;
            }
        }
        if all_zero {
            return Some(deg);
        }
    }
    None
}

/// Exact Berlekamp-Massey minimal LFSR order `L` over `F_P` (Massey 1969).
///
/// Uses fixed stack arrays (zero heap allocations) for sequences up to `STACK_CAP` terms.
fn berlekamp_massey_order_mod_p(vals: &[u64]) -> usize {
    let n = vals.len();
    if n == 0 {
        return 0;
    }
    if n <= STACK_CAP {
        berlekamp_massey_stack(vals)
    } else {
        berlekamp_massey_heap(vals)
    }
}

fn berlekamp_massey_stack(vals: &[u64]) -> usize {
    let n = vals.len();
    let mut c = [0u64; STACK_CAP + 1];
    let mut b = [0u64; STACK_CAP + 1];
    let mut t = [0u64; STACK_CAP + 1];
    c[0] = 1;
    b[0] = 1;
    let mut c_len = 1usize;
    let mut b_len = 1usize;
    let mut l = 0usize;
    let mut m = 1usize;
    let mut b_inv = 1u64;

    for i in 0..n {
        let mut d = vals[i];
        for j in 1..=l {
            let cj = c[j];
            if cj != 0 {
                d = add_mod_p(d, mul_mod_p(cj, vals[i - j]));
            }
        }
        if d == 0 {
            m += 1;
        } else {
            let need_len = b_len + m;
            let update_len = 2 * l <= i;
            let saved_c_len = c_len;
            if update_len {
                t[..c_len].copy_from_slice(&c[..c_len]);
            }
            if need_len > c_len {
                c[c_len..need_len].fill(0);
                c_len = need_len;
            }
            let coef = mul_mod_p(d, b_inv);
            for j in 0..b_len {
                let bj = b[j];
                if bj != 0 {
                    c[j + m] = sub_mod_p(c[j + m], mul_mod_p(coef, bj));
                }
            }
            if update_len {
                l = i + 1 - l;
                b[..saved_c_len].copy_from_slice(&t[..saved_c_len]);
                b_len = saved_c_len;
                b_inv = inv_mod_p(d);
                m = 1;
            } else {
                m += 1;
            }
        }
    }
    l
}

fn berlekamp_massey_heap(vals: &[u64]) -> usize {
    let n = vals.len();
    let mut c = vec![0u64; n + 1];
    let mut b = vec![0u64; n + 1];
    let mut t = vec![0u64; n + 1];
    c[0] = 1;
    b[0] = 1;
    let mut c_len = 1usize;
    let mut b_len = 1usize;
    let mut l = 0usize;
    let mut m = 1usize;
    let mut b_inv = 1u64;

    for i in 0..n {
        let mut d = vals[i];
        for j in 1..=l {
            let cj = c[j];
            if cj != 0 {
                d = add_mod_p(d, mul_mod_p(cj, vals[i - j]));
            }
        }
        if d == 0 {
            m += 1;
        } else {
            let need_len = b_len + m;
            let update_len = 2 * l <= i;
            let saved_c_len = c_len;
            if update_len {
                t[..c_len].copy_from_slice(&c[..c_len]);
            }
            if need_len > c_len {
                c[c_len..need_len].fill(0);
                c_len = need_len;
            }
            let coef = mul_mod_p(d, b_inv);
            for j in 0..b_len {
                let bj = b[j];
                if bj != 0 {
                    c[j + m] = sub_mod_p(c[j + m], mul_mod_p(coef, bj));
                }
            }
            if update_len {
                l = i + 1 - l;
                b[..saved_c_len].copy_from_slice(&t[..saved_c_len]);
                b_len = saved_c_len;
                b_inv = inv_mod_p(d);
                m = 1;
            } else {
                m += 1;
            }
        }
    }
    l
}

/// Core modular Hankel + finite-difference screening on pre-reduced residues `vals[i] < P`.
#[must_use]
pub fn hankel_fast_screen_mod_p(vals: &[u64]) -> HankelScreen {
    HankelScreen {
        poly_degree_mod_p: poly_degree_mod_p_slice(vals),
        min_lrs_order_mod_p: berlekamp_massey_order_mod_p(vals),
        len: vals.len(),
    }
}

/// Fast `< 1 us` exact modular Hankel & finite-difference pre-screen over `F_P` for `&[SignedInt]`.
///
/// Performs ZERO `BigInt` allocations (and zero heap allocations for `terms.len() <= 64`).
#[must_use]
pub fn hankel_fast_screen(terms: &[SignedInt]) -> HankelScreen {
    let n = terms.len();
    if n <= STACK_CAP {
        let mut buf = [0u64; STACK_CAP];
        for (slot, term) in buf[..n].iter_mut().zip(terms.iter()) {
            *slot = signed_mod_p(term);
        }
        hankel_fast_screen_mod_p(&buf[..n])
    } else {
        let buf: Vec<u64> = terms.iter().map(signed_mod_p).collect();
        hankel_fast_screen_mod_p(&buf)
    }
}

/// Fast `< 1 us` exact modular Hankel & finite-difference pre-screen over `F_P` for `&[Nat]`.
///
/// Performs ZERO `BigInt` or `SignedInt` allocations (and zero heap allocations for `terms.len() <= 64`).
#[must_use]
pub fn hankel_fast_screen_nat(terms: &[Nat]) -> HankelScreen {
    let n = terms.len();
    if n <= STACK_CAP {
        let mut buf = [0u64; STACK_CAP];
        for (slot, term) in buf[..n].iter_mut().zip(terms.iter()) {
            *slot = nat_mod_p(term);
        }
        hankel_fast_screen_mod_p(&buf[..n])
    } else {
        let buf: Vec<u64> = terms.iter().map(nat_mod_p).collect();
        hankel_fast_screen_mod_p(&buf)
    }
}
