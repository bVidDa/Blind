//! Gödel p-adic sliding sieve over the first `W` primes for arbitrary-precision `s0`.
//!
//! Zero factorization of `s`: slides modularly across `p_i^{k_max}` (`u64`), performing exact
//! `Nat` division only on the rare columns where `p_i^{k_max} | (s0 + j)`, guaranteeing 100%
//! bit-exactness even for high prime powers like `2^40`, `2^100`, or `s0 = 10^300`.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;

use crate::classify::FastHashMap;
use core::hash::BuildHasherDefault;

const FIRST_64_PRIMES: [u64; 64] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311,
];

/// Return the first `count` prime numbers `[2, 3, 5, 7, ...]`.
#[must_use]
pub fn first_primes(count: usize) -> Vec<u64> {
    if count <= FIRST_64_PRIMES.len() {
        return FIRST_64_PRIMES[..count].to_vec();
    }
    let mut primes = Vec::with_capacity(count);
    primes.extend_from_slice(&FIRST_64_PRIMES);
    let mut cand = 313u64;
    while primes.len() < count {
        let mut is_prime = true;
        for &p in &primes {
            if p * p > cand {
                break;
            }
            if cand.is_multiple_of(p) {
                is_prime = false;
                break;
            }
        }
        if is_prime {
            primes.push(cand);
        }
        cand += 2;
    }
    primes
}

/// Largest power `p^k` fitting in `u64` (returns `(p^k, k)`).
#[inline]
#[must_use]
pub const fn max_prime_power_u64(p: u64) -> (u64, u32) {
    if p == 2 {
        return (1u64 << 63, 63);
    }
    let mut pow = p;
    let mut k = 1u32;
    while let Some(next) = pow.checked_mul(p) {
        pow = next;
        k += 1;
    }
    (pow, k)
}

/// Exact p-adic valuation `v_p(n)` of an arbitrary-precision `Nat` without factoring `n`.
/// Returns `0` for `n == 0`.
#[must_use]
pub fn exact_padic_valuation(n: &Nat, p: u64) -> u64 {
    if n.is_zero() || p < 2 {
        return 0;
    }
    if let Some(mut v) = n.to_u64() {
        if p == 2 {
            return v.trailing_zeros() as u64;
        }
        let mut cnt = 0u64;
        while v % p == 0 {
            v /= p;
            cnt += 1;
        }
        return cnt;
    }
    let (m, k_max) = max_prime_power_u64(p);
    let mut cur = n.clone();
    let mut total = 0u64;
    loop {
        let (q, rem) = cur.div_rem_u64(m);
        if rem == 0 {
            total += k_max as u64;
            cur = q;
            if cur.is_zero() {
                break;
            }
        } else {
            if p == 2 {
                total += rem.trailing_zeros() as u64;
            } else {
                let mut r = rem;
                while r % p == 0 {
                    r /= p;
                    total += 1;
                }
            }
            break;
        }
    }
    total
}

/// Exact Gödel state decoding `(v_{p_0}(s), ..., v_{p_{W-1}}(s))` for a single column `s`.
#[must_use]
pub fn godel_decode_single(s: &Nat, width: usize) -> Vec<u64> {
    if width == 0 || s.is_zero() {
        return vec![0; width];
    }
    let primes = first_primes(width);
    primes
        .iter()
        .map(|&p| exact_padic_valuation(s, p))
        .collect()
}

/// Pre-sieved Gödel p-adic valuation table over `[s0, s0 + cols)` for the first `width` primes.
#[derive(Clone, Debug)]
pub struct GodelSieveWindow {
    pub width: usize,
    pub cols: usize,
    pub primes: Vec<u64>,
    /// Flat row-major by column: `vals[col * width + var] = v_{p_var}(s0 + col)`.
    pub vals: Vec<u64>,
    /// Support bitmask per column for variables `0..width.min(128)`.
    pub nz_masks: Vec<u128>,
    /// Distinct column indices (representatives) across the full `width`.
    pub unique_cols: Vec<usize>,
    /// Map `col -> index in unique_cols`.
    pub col_to_unique: Vec<usize>,
    /// Count of rare exact-`Nat` fallback divisions triggered by `p^k_max | (s0 + j)`.
    pub exact_high_power_hits: u64,
}

impl GodelSieveWindow {
    /// Build the exact p-adic sliding sieve over `[s0, s0 + cols)` for `width` primes.
    #[must_use]
    pub fn build(s0: &Nat, cols: usize, width: usize) -> Self {
        let primes = first_primes(width);
        let mut vals = vec![0u64; cols.saturating_mul(width)];
        let mut nz_masks = vec![0u128; cols];
        let mut exact_high_power_hits = 0u64;

        if cols > 0 && width > 0 {
            let s0_is_zero = s0.is_zero();
            for (i, &p) in primes.iter().enumerate() {
                let (m, _k_max) = max_prime_power_u64(p);
                let (_, rem0) = s0.div_rem_u64(m);
                let rem_p = rem0 % p;
                let j0 = if rem_p == 0 { 0 } else { (p - rem_p) as usize };
                let step = p as usize;
                let m128 = m as u128;
                let rem128 = rem0 as u128;
                let bit_mask = if i < 128 { 1u128 << i } else { 0u128 };

                let mut j = j0;
                while j < cols {
                    if j == 0 && s0_is_zero {
                        j += step;
                        continue;
                    }
                    let u = ((rem128 + j as u128) % m128) as u64;
                    let v = if u == 0 {
                        exact_high_power_hits += 1;
                        let sj = s0.add_u64(j as u64);
                        exact_padic_valuation(&sj, p)
                    } else if p == 2 {
                        u.trailing_zeros() as u64
                    } else {
                        let mut t = u / p;
                        let mut cnt = 1u64;
                        while t.is_multiple_of(p) {
                            t /= p;
                            cnt += 1;
                        }
                        cnt
                    };
                    vals[j * width + i] = v;
                    if v > 0 {
                        nz_masks[j] |= bit_mask;
                    }
                    j += step;
                }
            }
        }

        // Global deduplication across all `width` primes.
        let mut unique_cols = Vec::with_capacity(cols.min(256));
        let mut col_to_unique = vec![0usize; cols];
        if cols > 0 {
            if width == 0 {
                unique_cols.push(0);
            } else {
                let mut seen: FastHashMap<&[u64], usize> =
                    FastHashMap::with_capacity_and_hasher(cols, BuildHasherDefault::default());
                for j in 0..cols {
                    let slice = &vals[j * width..(j + 1) * width];
                    if let Some(&uid) = seen.get(slice) {
                        col_to_unique[j] = uid;
                    } else {
                        let uid = unique_cols.len();
                        unique_cols.push(j);
                        seen.insert(slice, uid);
                        col_to_unique[j] = uid;
                    }
                }
            }
        }

        Self {
            width,
            cols,
            primes,
            vals,
            nz_masks,
            unique_cols,
            col_to_unique,
            exact_high_power_hits,
        }
    }

    #[inline]
    #[must_use]
    pub fn col_slice(&self, col: usize) -> &[u64] {
        &self.vals[col * self.width..(col + 1) * self.width]
    }
}

/// O(1) bitmask no-op filter for a flat L0 program of width `<= 128`.
///
/// Soundness: if no instruction's required positive support `(sources | guards)` is a subset
/// of the initial nonzero mask, then by induction over the pass zero instructions can fire,
/// guaranteeing `y == x` (`is_identity == true`).
#[derive(Clone, Debug)]
pub struct OpNoOpFilter {
    pub enabled: bool,
    pub reads_mask: u128,
    pub writes_mask: u128,
    pub width_mask: u128,
    pub req_masks: Vec<u128>,
    pub read_vars: Vec<u32>,
}

impl OpNoOpFilter {
    #[must_use]
    pub fn from_flat_ops(ops: &[CompactOp], width: usize) -> Self {
        if width > 128 {
            return Self {
                enabled: false,
                reads_mask: 0,
                writes_mask: 0,
                width_mask: 0,
                req_masks: Vec::new(),
                read_vars: Vec::new(),
            };
        }
        let width_mask = if width == 128 {
            u128::MAX
        } else if width == 0 {
            0
        } else {
            (1u128 << width) - 1
        };
        let mut reads_mask = 0u128;
        let mut writes_mask = 0u128;
        let mut req_masks: Vec<u128> = Vec::with_capacity(ops.len().min(8));

        for op in ops {
            if op.nsrc == 0 {
                continue;
            }
            let mut req = 0u128;
            for &v in op.src_slice() {
                let b = 1u128 << v;
                req |= b;
                writes_mask |= b;
            }
            for &v in op.guard_slice() {
                req |= 1u128 << v;
            }
            for &v in op.target_slice() {
                writes_mask |= 1u128 << v;
            }
            reads_mask |= req;
            // Only keep minimal trigger masks (drop supersets of existing triggers).
            if !req_masks.iter().any(|&m| (req & m) == m) {
                req_masks.retain(|&m| (m & req) != req);
                req_masks.push(req);
            }
        }

        let mut read_vars = Vec::with_capacity(reads_mask.count_ones() as usize);
        let mut m = reads_mask;
        while m != 0 {
            let v = m.trailing_zeros();
            read_vars.push(v);
            m &= m - 1;
        }

        Self {
            enabled: true,
            reads_mask,
            writes_mask,
            width_mask,
            req_masks,
            read_vars,
        }
    }

    /// Returns `true` iff ZERO instructions in the pass can fire on `nz_mask`.
    #[inline]
    #[must_use]
    pub fn is_guaranteed_noop(&self, nz_mask: u128) -> bool {
        if !self.enabled {
            return false;
        }
        if self.req_masks.is_empty() || (nz_mask & self.reads_mask) == 0 {
            return true;
        }
        for &req in &self.req_masks {
            if (nz_mask & req) == req {
                return false;
            }
        }
        true
    }
}

/// Exact symbolic delta vector `y - x` over `Z^W`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaVec {
    pub deltas: Vec<SignedInt>,
    pub is_identity: bool,
}

/// Exact reduced rational multiplier `M(p, s) = num / den` with `gcd(num, den) = 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalMultiplier {
    pub num: Nat,
    pub den: Nat,
    /// Set to `true` if exact exponentiation exceeded the safety bit budget (`num`/`den` omitted).
    pub exceeded_budget: bool,
}

/// Compute exact symbolic delta `y - x` and reduced Gödel multiplier `prod p_i^{delta_i}`.
///
/// Because `p_i` are distinct primes, `num = prod_{delta_i > 0} p_i^{delta_i}` and
/// `den = prod_{delta_i < 0} p_i^{-delta_i}` are automatically coprime without computing `gcd`
/// and without factoring or materializing `s`.
#[must_use]
pub fn compute_godel_delta_and_multiplier(
    state_in: &[Nat],
    state_out: &[Nat],
    primes: &[u64],
    max_bits: u64,
) -> (DeltaVec, RationalMultiplier) {
    debug_assert_eq!(state_in.len(), state_out.len());
    let mut deltas = Vec::with_capacity(state_in.len());
    let mut is_identity = true;
    let budget = BitBudget {
        max_value_bits: Some(max_bits),
        ..BitBudget::default()
    };
    let mut num = Nat::ONE;
    let mut den = Nat::ONE;
    let mut exceeded_budget = false;

    for (i, (xi, yi)) in state_in.iter().zip(state_out.iter()).enumerate() {
        let (d, abs_d, neg) = if yi >= xi {
            let diff = yi.sub_checked(xi).unwrap();
            (SignedInt::from_nat(&diff), diff, false)
        } else {
            let diff = xi.sub_checked(yi).unwrap();
            (SignedInt::from_nat(&diff).neg_ref(), diff, true)
        };
        if !d.is_zero() {
            is_identity = false;
            if !exceeded_budget {
                let p = Nat::from_u64(primes[i]);
                match p.pow_nat_budget(&abs_d, &budget) {
                    Ok(factor) => {
                        let res = if neg {
                            den.checked_mul_budget(&factor, &budget)
                        } else {
                            num.checked_mul_budget(&factor, &budget)
                        };
                        match res {
                            Ok(prod) => {
                                if d.is_negative() {
                                    den = prod;
                                } else {
                                    num = prod;
                                }
                            }
                            Err(_) => exceeded_budget = true,
                        }
                    }
                    Err(_) => exceeded_budget = true,
                }
            }
        }
        deltas.push(d);
    }

    (
        DeltaVec {
            deltas,
            is_identity,
        },
        RationalMultiplier {
            num,
            den,
            exceeded_budget,
        },
    )
}
