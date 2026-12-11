//! Exact zero-float O(1) `BitBudget` lower-bound pre-check for nonnegative matrix powers `M^T * x`.
//!
//! Soundness theorem (zero false positives):
//! Since `M >= 0` and `x >= 0` are integer-valued, if coordinate `i` is reachable from some
//! `x[j] > 0` in `d < n` steps (`(M^d)[i, j] >= 1`, so `(M^d x)[i] >= x[j] >= 2^{init_e}`),
//! and `(M^p)[i, i] >= g >= 2` for some `p >= 1`, then for any `T >= d` with `q = (T - d) / p`
//! and `r = (T - d) % p`:
//! - `(M^{d + q*p} x)[i] >= g^q * 2^{init_e}`,
//! - because `(M^p)[i, i] = sum_k (M^{p-r})[i, k] * (M^r)[k, i] > 0`, there exists `k` with
//!   `(M^r)[k, i] >= 1`, hence `(M^T x)[k] >= g^q * 2^{init_e}`.
//!
//! Thus `max_k bit_len((M^T x)[k]) >= floor(log2(g^q)) + init_e + 1`.
//! If this certified lower bound strictly exceeds `budget.max_value_bits`, returning
//! `Err(EvalError::Budget(LimitError::ValueBitsExceeded { .. }))` is guaranteed exact.

use blind_bigint::{BitBudget, LimitError, Nat};

use crate::d0::matrix::NatMatrix;
use crate::types::EvalError;

/// Maximum matrix dimension handled by the bitmask-accelerated budget pre-check.
const MAX_PRECHECK_DIM: usize = 32;
/// Clamping cap `2^58` for lower-bound `u64` matrix powers:
/// for `n <= 32`, `32 * (2^58)^2 = 2^121 < 2^128`, so `u128` accumulation never overflows.
const CLAMP_CAP: u64 = 1u64 << 58;

#[inline]
fn mul_clamped(a: &[u64], b: &[u64], n: usize, out: &mut [u64]) {
    let len = n * n;
    out[..len].fill(0);
    for r in 0..n {
        let a_row = r * n;
        let out_row = r * n;
        for k in 0..n {
            let aik = a[a_row + k];
            if aik == 0 {
                continue;
            }
            let aik128 = u128::from(aik);
            let b_row = k * n;
            for c in 0..n {
                let bkc = b[b_row + c];
                if bkc == 0 {
                    continue;
                }
                let idx = out_row + c;
                let acc = u128::from(out[idx]) + aik128 * u128::from(bkc);
                out[idx] = acc.min(u128::from(CLAMP_CAP)) as u64;
            }
        }
    }
}

#[inline]
fn check_diag_witness(
    steps: &Nat,
    d: u8,
    init_e: u64,
    p: u64,
    g_u64: Option<u64>,
    g_floor_log2: u64,
    max_bits: u64,
) -> Result<(), EvalError> {
    if g_floor_log2 == 0 {
        return Ok(());
    }
    let Some(rem_t) = steps.sub_u64_checked(u64::from(d)) else {
        return Ok(());
    };
    let (q_nat, _) = rem_t.div_rem_u64(p);
    if q_nat.is_zero() {
        return Ok(());
    }
    let Some(q) = q_nat.to_u64() else {
        // q >= 2^64 and g >= 2 => bit length >= 2^64 + 1.
        if max_bits < u64::MAX {
            return Err(EvalError::Budget(LimitError::ValueBitsExceeded {
                bits: u64::MAX,
                limit: max_bits,
            }));
        }
        return Ok(());
    };

    let min_bits = q
        .saturating_mul(g_floor_log2)
        .saturating_add(init_e)
        .saturating_add(1);
    if min_bits > max_bits {
        return Err(EvalError::Budget(LimitError::ValueBitsExceeded {
            bits: min_bits,
            limit: max_bits,
        }));
    }

    // Sharpen non-power-of-two bases via exact u128 powering `g^k >= 2^{b_gk}`.
    if let Some(g) = g_u64 {
        if !g.is_power_of_two() && q >= 2 {
            let g128 = u128::from(g);
            let mut g_pow = g128;
            let mut k = 1u64;
            while k < q && k < 64 {
                let Some(next) = g_pow.checked_mul(g128) else {
                    break;
                };
                g_pow = next;
                k += 1;
            }
            if k > 1 {
                let b_gk = u64::from(127 - g_pow.leading_zeros());
                let (q2, r2) = (q / k, q % k);
                let sharp_bits = q2
                    .saturating_mul(b_gk)
                    .saturating_add(r2.saturating_mul(g_floor_log2))
                    .saturating_add(init_e)
                    .saturating_add(1);
                if sharp_bits > max_bits {
                    return Err(EvalError::Budget(LimitError::ValueBitsExceeded {
                        bits: sharp_bits,
                        limit: max_bits,
                    }));
                }
            }
        }
    }
    Ok(())
}

/// Certified zero-float lower-bound pre-check before squaring matrices for `mat^steps * x`.
///
/// Returns `Err(EvalError::Budget(LimitError::ValueBitsExceeded { .. }))` ONLY when it is
/// mathematically guaranteed that `max_k bit_len((mat^steps * x)[k]) > budget.max_value_bits`.
pub fn check_matrix_power_budget(
    mat: &NatMatrix,
    x: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Result<(), EvalError> {
    let Some(max_bits) = budget.max_value_bits else {
        return Ok(());
    };
    let n = mat.rows;
    if n == 0 || n != mat.cols || n != x.len() || n > MAX_PRECHECK_DIM {
        return Ok(());
    }
    if steps.to_u64().is_some_and(|t| t <= 16) {
        return Ok(());
    }

    let mut src_mask: u32 = 0;
    let mut max_x_bits: u64 = 0;
    for (j, xj) in x.iter().enumerate() {
        if !xj.is_zero() {
            src_mask |= 1u32 << j;
            max_x_bits = max_x_bits.max(xj.bit_len());
        }
    }
    if src_mask == 0 {
        return Ok(());
    }

    // O(n^2) upper-bound skip: each step grows bit-length by at most `max_m_bits + ceil(log2(n))`.
    if let Some(t_u64) = steps.to_u64() {
        let max_m_bits = mat.data.iter().map(Nat::bit_len).max().unwrap_or(0);
        let n_bits = if n <= 1 {
            0u64
        } else {
            u64::from(usize::BITS - (n - 1).leading_zeros())
        };
        let step_growth = max_m_bits.saturating_add(n_bits);
        let upper = max_x_bits.saturating_add(t_u64.saturating_mul(step_growth));
        if upper <= max_bits {
            return Ok(());
        }
    }

    // Build support adjacency (flow edge c -> r iff M[r, c] > 0) and >= 2 edge bitmasks.
    let mut adj = [0u32; MAX_PRECHECK_DIM];
    let mut gt1 = [0u32; MAX_PRECHECK_DIM];
    for r in 0..n {
        let row_off = r * n;
        let r_bit = 1u32 << r;
        for c in 0..n {
            let v = &mat.data[row_off + c];
            if !v.is_zero() {
                adj[c] |= r_bit;
                if !v.is_one() {
                    gt1[c] |= r_bit;
                }
            }
        }
    }

    // Warshall transitive closure: `reach[c]` = nodes reachable from `c` in >= 1 steps.
    let mut reach = adj;
    for k in 0..n {
        let rk = reach[k];
        let k_bit = 1u32 << k;
        for slot in reach.iter_mut().take(n) {
            if (*slot & k_bit) != 0 {
                *slot |= rk;
            }
        }
    }

    // Nodes reachable from `x` in >= 0 steps.
    let mut x_reach = src_mask;
    for (j, &rj) in reach.iter().enumerate().take(n) {
        if ((src_mask >> j) & 1) != 0 {
            x_reach |= rj;
        }
    }

    // Fast filter: only nodes in an SCC with an internal weight >= 2 or internal out-degree >= 2
    // can ever satisfy `(M^p)[i, i] >= 2`. Unipotent/cyclotomic/bounded matrices exit here in ~30ns.
    let mut exp_nodes: u32 = 0;
    let mut checked_scc: u32 = 0;
    for u in 0..n {
        let u_bit = 1u32 << u;
        if (x_reach & u_bit) == 0 || (checked_scc & u_bit) != 0 || (reach[u] & u_bit) == 0 {
            continue;
        }
        let mut scc_mask = u_bit;
        for (v, &rv) in reach.iter().enumerate().take(n) {
            if ((reach[u] >> v) & 1) != 0 && ((rv >> u) & 1) != 0 {
                scc_mask |= 1u32 << v;
            }
        }
        checked_scc |= scc_mask;
        let mut is_exp = false;
        let mut m = scc_mask;
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            if (gt1[v] & scc_mask) != 0 || (adj[v] & scc_mask).count_ones() >= 2 {
                is_exp = true;
                break;
            }
        }
        if is_exp {
            exp_nodes |= scc_mask & x_reach;
        }
    }
    if exp_nodes == 0 {
        return Ok(());
    }

    // BFS shortest distance `dist[i]` and guaranteed initial bit-exponent `init_exp[i]` from `x`.
    let mut dist = [u8::MAX; MAX_PRECHECK_DIM];
    let mut init_exp = [0u64; MAX_PRECHECK_DIM];
    for (j, xj) in x.iter().enumerate().take(n) {
        if ((src_mask >> j) & 1) != 0 {
            dist[j] = 0;
            init_exp[j] = xj.bit_len().saturating_sub(1);
        }
    }
    let mut frontier = src_mask;
    let mut visited = src_mask;
    let mut d = 0u8;
    while frontier != 0 && (d as usize) < n {
        let mut next_frontier = 0u32;
        let mut f = frontier;
        while f != 0 {
            let u = f.trailing_zeros() as usize;
            f &= f - 1;
            let u_exp = init_exp[u];
            let mut nbrs = adj[u] & !visited;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                if dist[v] == u8::MAX || u_exp > init_exp[v] {
                    dist[v] = d + 1;
                    init_exp[v] = u_exp;
                }
                next_frontier |= 1u32 << v;
            }
        }
        visited |= next_frontier;
        frontier = next_frontier;
        d += 1;
    }

    // Check p = 1 directly on exact Nat entries (handles huge matrix coefficients without clamping).
    let mut em = exp_nodes;
    while em != 0 {
        let i = em.trailing_zeros() as usize;
        em &= em - 1;
        let diag = mat.get(i, i);
        let bl = diag.bit_len();
        if bl >= 2 {
            check_diag_witness(
                steps,
                dist[i],
                init_exp[i],
                1,
                diag.to_u64(),
                bl - 1,
                max_bits,
            )?;
        }
    }

    // Compute clamped lower-bound powers M^p <= exact M^p and reject on first witness.
    let len = n * n;
    let mut m1 = vec![0u64; len];
    for (dst, src) in m1.iter_mut().zip(&mat.data) {
        *dst = src.to_u64().map_or(CLAMP_CAP, |v| v.min(CLAMP_CAP));
    }
    let check_mat = |m: &[u64], p: u64| -> Result<(), EvalError> {
        let mut mask = exp_nodes;
        while mask != 0 {
            let i = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let g = m[i * n + i];
            if g >= 2 {
                let floor_log2 = u64::from(63 - g.leading_zeros());
                check_diag_witness(
                    steps,
                    dist[i],
                    init_exp[i],
                    p,
                    Some(g),
                    floor_log2,
                    max_bits,
                )?;
            }
        }
        Ok(())
    };

    let mut m2 = vec![0u64; len];
    mul_clamped(&m1, &m1, n, &mut m2);
    check_mat(&m2, 2)?;
    let mut m3 = vec![0u64; len];
    mul_clamped(&m2, &m1, n, &mut m3);
    check_mat(&m3, 3)?;
    let mut m4 = vec![0u64; len];
    mul_clamped(&m2, &m2, n, &mut m4);
    check_mat(&m4, 4)?;
    let mut tmp = vec![0u64; len];
    mul_clamped(&m4, &m1, n, &mut tmp);
    check_mat(&tmp, 5)?;
    let mut m6 = vec![0u64; len];
    mul_clamped(&m3, &m3, n, &mut m6);
    check_mat(&m6, 6)?;
    mul_clamped(&m6, &m1, n, &mut tmp);
    check_mat(&tmp, 7)?;
    let mut m8 = vec![0u64; len];
    mul_clamped(&m4, &m4, n, &mut m8);
    check_mat(&m8, 8)?;
    let mut m12 = vec![0u64; len];
    mul_clamped(&m6, &m6, n, &mut m12);
    check_mat(&m12, 12)?;
    mul_clamped(&m8, &m8, n, &mut tmp);
    check_mat(&tmp, 16)?;
    mul_clamped(&m12, &m12, n, &mut m4);
    check_mat(&m4, 24)?;
    mul_clamped(&tmp, &tmp, n, &mut m8);
    check_mat(&m8, 32)?;
    mul_clamped(&m8, &m8, n, &mut tmp);
    check_mat(&tmp, 64)?;

    Ok(())
}
