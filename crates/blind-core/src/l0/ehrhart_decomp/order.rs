use super::*;

/// Exact number of linear extensions `e(P)` of a `k`-element poset (`1 <= k <= 12`) given
/// precedence edges `(hi, lo)` meaning `x_hi >= x_lo`. Returns `Nat::ZERO` if a directed
/// cycle of length `>= 2` exists (forcing `x_u == x_v`, Lebesgue measure `0`).
#[must_use]
pub fn order_polytope_linear_extensions(k: usize, edges: &[(usize, usize)]) -> Nat {
    if k == 0 || k > MAX_DECOMP_DIM || order_topo_sort(k, edges).is_none() {
        return Nat::ZERO;
    }
    let mut pred_mask = [0usize; MAX_DECOMP_DIM];
    for &(hi, lo) in edges {
        if hi < k && lo < k && hi != lo {
            pred_mask[lo] |= 1usize << hi;
        }
    }
    let states = 1usize << k;
    // `k <= 12` => `e(P) <= 12! = 479,001,600 < u64::MAX`, so exact `u64` DP avoids BigInt churn.
    let mut dp = vec![0u64; states];
    dp[0] = 1;
    for mask in 0..states {
        let ways = dp[mask];
        if ways == 0 {
            continue;
        }
        for v in 0..k {
            if (mask & (1usize << v)) == 0 && (pred_mask[v] & mask) == pred_mask[v] {
                dp[mask | (1usize << v)] += ways;
            }
        }
    }
    Nat::from_u64(dp[states - 1])
}

/// Kahn's topological sort for decreasing linear extension `x_{pi[0]} > ... > x_{pi[k-1]}`.
/// Returns `None` iff the precedence graph contains a directed cycle of length `>= 2`.
fn order_topo_sort(k: usize, edges: &[(usize, usize)]) -> Option<Vec<usize>> {
    let mut adj = [0u16; MAX_DECOMP_DIM];
    let mut indeg = [0usize; MAX_DECOMP_DIM];
    for &(hi, lo) in edges {
        if hi < k && lo < k && hi != lo && (adj[hi] & (1u16 << lo)) == 0 {
            adj[hi] |= 1u16 << lo;
            indeg[lo] += 1;
        }
    }
    let mut q: VecDeque<usize> = (0..k).filter(|&v| indeg[v] == 0).collect();
    let mut order = Vec::with_capacity(k);
    while let Some(u) = q.pop_front() {
        order.push(u);
        for (v, deg) in indeg.iter_mut().enumerate().take(k) {
            if (adj[u] & (1u16 << v)) != 0 {
                *deg -= 1;
                if *deg == 0 {
                    q.push_back(v);
                }
            }
        }
    }
    (order.len() == k).then_some(order)
}

/// Exact volume + optional strictly-interior rational witness in `(0, 1)^k` for a pure
/// order polytope `{ y in [0, 1]^k : forall (hi, lo), y_hi >= y_lo }`.
pub(super) fn solve_order_polytope(
    k: usize,
    edges: &[(usize, usize)],
    need_witness: bool,
) -> (Rat, Option<Vec<Rat>>) {
    let Some(topo) = order_topo_sort(k, edges) else {
        return (Rat::zero(), None);
    };
    let e_p = order_polytope_linear_extensions(k, edges);
    if e_p.is_zero() {
        return (Rat::zero(), None);
    }
    let vol = Rat::from_parts(SignedInt::from_nat(&e_p), factorial_nat(k));
    let wit = need_witness.then(|| {
        let denom = Nat::from_u64((k + 1) as u64);
        let mut pt = vec![Rat::zero(); k];
        for (rank, &var) in topo.iter().enumerate() {
            pt[var] = Rat::from_parts(SignedInt::from_i64((k - rank) as i64), denom.clone());
        }
        pt
    });
    (vol, wit)
}

/// Extract `(hi, lo)` if `coeffs` has exactly one `+c` and one `-c` (`c > 0`).
pub(super) fn extract_pair_order(coeffs: &[i64]) -> Option<(usize, usize)> {
    let mut pos: Option<(usize, i64)> = None;
    let mut neg: Option<(usize, i64)> = None;
    for (i, &c) in coeffs.iter().enumerate() {
        if c > 0 {
            if pos.is_some() {
                return None;
            }
            pos = Some((i, c));
        } else if c < 0 {
            if neg.is_some() {
                return None;
            }
            neg = Some((i, -c));
        }
    }
    match (pos, neg) {
        (Some((hi, cp)), Some((lo, cn))) if cp == cn => Some((hi, lo)),
        _ => None,
    }
}

/// Extract pure pairwise order edges `(hi, lo)` if every halfspace has `rhs == 0` and `x_hi >= x_lo`.
pub(super) fn extract_pure_order_edges(
    halfspaces: &[LinearHalfspace],
) -> Option<Vec<(usize, usize)>> {
    halfspaces
        .iter()
        .map(|h| {
            (h.rhs == 0)
                .then(|| extract_pair_order(&h.coeffs))
                .flatten()
        })
        .collect()
}
