//! Exact zero-float polytope decomposition & combinatorial volume engine (`d <= 12`).
//!
//! Computes exact rational volumes and strictly-interior witnesses for `{ x in [0, 1]^d : A x >= b }`
//! without `d!` Kuhn triangulation blowup via:
//! 1. Free-coordinate elimination and Cartesian connected-component factorization (`d <= 12`).
//! 2. Exact `O(k * 2^k)` bitmask DP for pure pairwise order polytopes `x_u >= x_v` (`k <= 12`).
//! 3. Exact unimodular triangular reduction (`|det T| = 1`) + 2-color polarity flip mapping
//!    coupled alternating delta-chain / tree cones onto order polytopes (`k <= 12`).
//! 4. Exact Kuhn simplicial clipping fallback for irreducible non-order components (`k <= 5`).

use std::collections::VecDeque;

use blind_bigint::{Nat, SignedInt};

use crate::l0::ehrhart::{
    abs_nat, factorial_nat, gcd_nat, kuhn_volume_and_witness, LinearHalfspace, Rat,
};

/// Maximum ambient dimension supported by Cartesian decomposition & order-polytope DP.
pub const MAX_DECOMP_DIM: usize = 12;

/// Maximum irreducible non-order component dimension delegated to exact Kuhn triangulation.
pub(super) const MAX_KUHN_COMP_DIM: usize = 5;

#[inline]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn normalize_homogeneous_coeffs(coeffs: &[i64]) -> Vec<i64> {
    let mut g = 0u64;
    for &c in coeffs {
        let ac = c.unsigned_abs();
        if ac > 0 {
            g = gcd_u64(g, ac);
            if g == 1 {
                return coeffs.to_vec();
            }
        }
    }
    if g <= 1 {
        return coeffs.to_vec();
    }
    let gi = g as i64;
    coeffs.iter().map(|&c| c / gi).collect()
}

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
    let mut dp = vec![Nat::ZERO; states];
    dp[0] = Nat::ONE;
    for mask in 0..states {
        if dp[mask].is_zero() {
            continue;
        }
        let ways = dp[mask].clone();
        for v in 0..k {
            if (mask & (1usize << v)) == 0 && (pred_mask[v] & mask) == pred_mask[v] {
                dp[mask | (1usize << v)].add_assign_ref(&ways);
            }
        }
    }
    dp[states - 1].clone()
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
fn solve_order_polytope(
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
fn extract_pair_order(coeffs: &[i64]) -> Option<(usize, usize)> {
    let mut pos: Option<(usize, i64)> = None;
    let mut neg: Option<(usize, i64)> = None;
    for (i, &c) in coeffs.iter().enumerate() {
        if c > 0 {
            if pos.is_some() { return None; }
            pos = Some((i, c));
        } else if c < 0 {
            if neg.is_some() { return None; }
            neg = Some((i, -c));
        }
    }
    match (pos, neg) {
        (Some((hi, cp)), Some((lo, cn))) if cp == cn => Some((hi, lo)),
        _ => None,
    }
}

/// Extract pure pairwise order edges `(hi, lo)` if every halfspace has `rhs == 0` and `x_hi >= x_lo`.
fn extract_pure_order_edges(halfspaces: &[LinearHalfspace]) -> Option<Vec<(usize, usize)>> {
    halfspaces.iter().map(|h| (h.rhs == 0).then(|| extract_pair_order(&h.coeffs)).flatten()).collect()
}

/// Exact 1D polytope `{ x in [0, 1] : forall h, h.coeffs[0] * x >= h.rhs }`.
fn solve_dim1(halfspaces: &[LinearHalfspace], need_witness: bool) -> (Rat, Option<Vec<Rat>>) {
    let (mut lo, mut hi) = (Rat::zero(), Rat::one());
    for h in halfspaces {
        let (a, b) = (h.coeffs[0], h.rhs);
        if a == 0 {
            if b > 0 {
                return (Rat::zero(), None);
            }
            continue;
        }
        let bound = Rat::from_i64(b).div(&Rat::from_i64(a));
        if a > 0 && bound.sub(&lo).is_pos() {
            lo = bound;
        } else if a < 0 && hi.sub(&bound).is_pos() {
            hi = bound;
        }
    }
    let len = hi.sub(&lo);
    if !len.is_pos() {
        return (Rat::zero(), None);
    }
    let wit = need_witness.then(|| {
        let half = Rat::from_parts(SignedInt::ONE, Nat::from_u64(2));
        vec![lo.add(&hi).mul(&half)]
    });
    (len, wit)
}

#[derive(Clone, Copy)]
enum SmallExpr {
    Single(usize),
    Sum(usize, usize),
    Diff(usize, usize),
}

#[derive(Clone, Copy)]
enum URel {
    Le(usize, usize),       // u_a <= u_b
    SumLeOne(usize, usize), // u_a + u_b <= 1
}

/// Attempt exact unimodular (`|det T| = 1`) reduction of a homogeneous cone (`rhs == 0`) over
/// `[0, 1]^k` (`2 <= k <= 12`) into a pure order polytope via incremental triangular peeling
/// plus bipartite polarity reflection (`y_a = u_a` or `y_a = 1 - u_a`).
fn try_unimodular_order_polytope(
    k: usize,
    halfspaces: &[LinearHalfspace],
    need_witness: bool,
) -> Option<(Rat, Option<Vec<Rat>>)> {
    if !(2..=MAX_DECOMP_DIM).contains(&k) {
        return None;
    }
    let mut norm_hs = Vec::with_capacity(halfspaces.len());
    for h in halfspaces {
        if h.rhs != 0 {
            return None;
        }
        let n = normalize_homogeneous_coeffs(&h.coeffs);
        if n.iter().any(|&c| c.abs() > 1) {
            return None;
        }
        norm_hs.push(n);
    }
    (0..k).find_map(|seed| try_unimodular_from_seed(k, &norm_hs, seed, need_witness))
}

fn try_unimodular_from_seed(
    k: usize,
    norm_hs: &[Vec<i64>],
    seed: usize,
    need_witness: bool,
) -> Option<(Rat, Option<Vec<Rat>>)> {
    let m = norm_hs.len();
    let mut rem_x = norm_hs.to_vec();
    let mut u_part = vec![vec![0i64; k]; m];
    let mut used_h = vec![false; m];
    let mut x_in_u: Vec<Option<SmallExpr>> = vec![None; k];

    x_in_u[seed] = Some(SmallExpr::Single(0));
    for r in 0..m {
        if rem_x[r][seed] != 0 {
            u_part[r][0] = rem_x[r][seed];
            rem_x[r][seed] = 0;
        }
    }
    let mut assigned = 1usize;

    while assigned < k {
        let mut chosen: Option<(usize, usize, i64, usize)> = None;
        for r in 0..m {
            if used_h[r] {
                continue;
            }
            let (mut rx_cnt, mut rx_var, mut rx_coef) = (0usize, 0usize, 0i64);
            for (j, &c) in rem_x[r].iter().enumerate() {
                if c != 0 {
                    rx_cnt += 1;
                    rx_var = j;
                    rx_coef = c;
                }
            }
            if rx_cnt != 1 || rx_coef.abs() != 1 {
                continue;
            }
            let (mut u_cnt, mut u_idx, mut u_coef) = (0usize, 0usize, 0i64);
            for (a, &c) in u_part[r].iter().enumerate().take(assigned) {
                if c != 0 {
                    u_cnt += 1;
                    u_idx = a;
                    u_coef = c;
                }
            }
            if u_cnt == 0 {
                if rx_coef < 0 {
                    return Some((Rat::zero(), None));
                }
                used_h[r] = true;
                continue;
            }
            if u_cnt == 1 && rx_coef * u_coef == -1 {
                chosen = Some((r, rx_var, rx_coef, u_idx));
                break;
            }
        }
        let (h_idx, j, rx_coef, a) = chosen?;
        let new_u = assigned;
        assigned += 1;
        used_h[h_idx] = true;
        let expr = if rx_coef == 1 {
            SmallExpr::Sum(new_u, a)
        } else {
            SmallExpr::Diff(a, new_u)
        };
        x_in_u[j] = Some(expr);
        for r in 0..m {
            if used_h[r] || rem_x[r][j] == 0 {
                continue;
            }
            let c = rem_x[r][j];
            rem_x[r][j] = 0;
            match expr {
                SmallExpr::Sum(u1, u2) => {
                    u_part[r][u1] = u_part[r][u1].checked_add(c)?;
                    u_part[r][u2] = u_part[r][u2].checked_add(c)?;
                }
                SmallExpr::Diff(u1, u2) => {
                    u_part[r][u1] = u_part[r][u1].checked_add(c)?;
                    u_part[r][u2] = u_part[r][u2].checked_sub(c)?;
                }
                SmallExpr::Single(u1) => {
                    u_part[r][u1] = u_part[r][u1].checked_add(c)?;
                }
            }
        }
    }

    let mut bounded_one = vec![false; k];
    let mut rels = Vec::new();
    for expr in x_in_u.iter().flatten() {
        match *expr {
            SmallExpr::Single(a) => bounded_one[a] = true,
            SmallExpr::Sum(a, b) => {
                rels.push(URel::SumLeOne(a, b));
                bounded_one[a] = true;
                bounded_one[b] = true;
            }
            SmallExpr::Diff(a, b) => rels.push(URel::Le(b, a)),
        }
    }
    for r in 0..m {
        if used_h[r] {
            continue;
        }
        let u = &u_part[r];
        if u.iter().all(|&c| c >= 0) {
            continue;
        }
        if u.iter().all(|&c| c <= 0) {
            return Some((Rat::zero(), None));
        }
        let (hi, lo) = extract_pair_order(u)?;
        rels.push(URel::Le(lo, hi));
    }

    // Propagate `u_a <= 1` via `u_b <= u_a` so `T(P_x) == P_u` is algebraically exact.
    loop {
        let mut changed = false;
        for &rel in &rels {
            if let URel::Le(lo, hi) = rel {
                if bounded_one[hi] && !bounded_one[lo] {
                    bounded_one[lo] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if !bounded_one.iter().all(|&b| b) {
        return None;
    }

    let pol = two_color_polarity(k, &rels)?;
    let edges: Vec<(usize, usize)> = rels
        .iter()
        .map(|&rel| match rel {
            URel::Le(a, b) => if !pol[a] { (b, a) } else { (a, b) },
            URel::SumLeOne(a, b) => if !pol[a] && pol[b] { (b, a) } else { (a, b) },
        })
        .collect();

    let (vol, opt_y) = solve_order_polytope(k, &edges, need_witness);
    if vol.is_zero() {
        return Some((Rat::zero(), None));
    }
    let opt_x = opt_y.map(|y_wit| {
        let u_wit: Vec<Rat> = (0..k)
            .map(|a| if pol[a] { Rat::one().sub(&y_wit[a]) } else { y_wit[a].clone() })
            .collect();
        (0..k)
            .map(|i| match x_in_u[i].unwrap() {
                SmallExpr::Single(a) => u_wit[a].clone(),
                SmallExpr::Sum(a, b) => u_wit[a].add(&u_wit[b]),
                SmallExpr::Diff(a, b) => u_wit[a].sub(&u_wit[b]),
            })
            .collect()
    });
    Some((vol, opt_x))
}

fn two_color_polarity(k: usize, rels: &[URel]) -> Option<Vec<bool>> {
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); k];
    for &rel in rels {
        match rel {
            URel::Le(a, b) => {
                adj[a].push((b, false));
                adj[b].push((a, false));
            }
            URel::SumLeOne(a, b) => {
                if a == b {
                    return None;
                }
                adj[a].push((b, true));
                adj[b].push((a, true));
            }
        }
    }
    let mut pol: Vec<Option<bool>> = vec![None; k];
    for start in 0..k {
        if pol[start].is_some() {
            continue;
        }
        pol[start] = Some(false);
        let mut q = VecDeque::from([start]);
        while let Some(u) = q.pop_front() {
            let pu = pol[u].unwrap();
            for &(v, diff_pol) in &adj[u] {
                let want = pu ^ diff_pol;
                match pol[v] {
                    None => {
                        pol[v] = Some(want);
                        q.push_back(v);
                    }
                    Some(cur) if cur != want => return None,
                    Some(_) => {}
                }
            }
        }
    }
    Some(pol.into_iter().map(|p| p.unwrap_or(false)).collect())
}

fn component_volume_and_witness(
    k: usize,
    halfspaces: &[LinearHalfspace],
    need_witness: bool,
) -> Option<(Rat, Option<Vec<Rat>>)> {
    if k == 1 {
        return Some(solve_dim1(halfspaces, need_witness));
    }
    if let Some(edges) = extract_pure_order_edges(halfspaces) {
        return Some(solve_order_polytope(k, &edges, need_witness));
    }
    if let Some(res) = try_unimodular_order_polytope(k, halfspaces, need_witness) {
        return Some(res);
    }
    (k <= MAX_KUHN_COMP_DIM)
        .then(|| kuhn_volume_and_witness(k, halfspaces, need_witness))
        .flatten()
}

/// Exact rational volume (and optional strictly-interior rational witness in `(0, 1)^d`) of
/// `{ x in [0, 1]^d : forall h in halfspaces, h(x) >= 0 }` for `1 <= d <= 12`.
#[must_use]
pub fn polytope_volume_and_witness_decomp(
    d: usize,
    halfspaces: &[LinearHalfspace],
    need_witness: bool,
) -> Option<(Rat, Option<Vec<Rat>>)> {
    if d == 0 || d > MAX_DECOMP_DIM {
        return None;
    }
    let mut filtered = Vec::with_capacity(halfspaces.len());
    for h in halfspaces {
        if h.coeffs.len() != d {
            return None;
        }
        if h.coeffs.iter().all(|&c| c == 0) {
            if h.rhs > 0 {
                return Some((Rat::zero(), None));
            }
            continue;
        }
        if h.rhs == 0 {
            if h.coeffs.iter().all(|&c| c >= 0) {
                continue;
            }
            if h.coeffs.iter().all(|&c| c <= 0) {
                return Some((Rat::zero(), None));
            }
        }
        filtered.push(h.clone());
    }

    let mut active = vec![false; d];
    let mut adj = vec![0u16; d];
    for h in &filtered {
        let mut mask = 0u16;
        for (i, &c) in h.coeffs.iter().enumerate() {
            if c != 0 {
                active[i] = true;
                mask |= 1u16 << i;
            }
        }
        for (i, slot) in adj.iter_mut().enumerate() {
            if (mask & (1u16 << i)) != 0 {
                *slot |= mask & !(1u16 << i);
            }
        }
    }

    let half_rat = Rat::from_parts(SignedInt::ONE, Nat::from_u64(2));
    let mut witness = if need_witness { vec![half_rat; d] } else { Vec::new() };
    let mut comp_id = vec![usize::MAX; d];
    let mut components: Vec<Vec<usize>> = Vec::new();
    for start in 0..d {
        if !active[start] || comp_id[start] != usize::MAX {
            continue;
        }
        let cid = components.len();
        let mut nodes = Vec::new();
        let mut q = VecDeque::from([start]);
        comp_id[start] = cid;
        while let Some(u) = q.pop_front() {
            nodes.push(u);
            for (v, slot) in comp_id.iter_mut().enumerate().take(d) {
                if (adj[u] & (1u16 << v)) != 0 && *slot == usize::MAX {
                    *slot = cid;
                    q.push_back(v);
                }
            }
        }
        nodes.sort_unstable();
        components.push(nodes);
    }

    let mut comp_hs: Vec<Vec<LinearHalfspace>> = vec![Vec::new(); components.len()];
    for h in &filtered {
        let first_var = h.coeffs.iter().position(|&c| c != 0)?;
        let cid = comp_id[first_var];
        comp_hs[cid].push(LinearHalfspace {
            coeffs: components[cid].iter().map(|&v| h.coeffs[v]).collect(),
            rhs: h.rhs,
        });
    }

    let mut total_vol = Rat::one();
    for (nodes, local_hs) in components.iter().zip(&comp_hs) {
        let (vol_i, opt_w) = component_volume_and_witness(nodes.len(), local_hs, need_witness)?;
        if vol_i.is_zero() {
            return Some((Rat::zero(), None));
        }
        total_vol = total_vol.mul(&vol_i);
        if need_witness {
            for (&orig_v, val) in nodes.iter().zip(opt_w?) {
                witness[orig_v] = val;
            }
        }
    }
    Some((total_vol, need_witness.then_some(witness)))
}

/// Convert a strictly-positive rational core witness `wit_rat` in `(0, 1)^k` into a full-width
/// strictly-positive `Nat` witness vector by clearing denominators via exact LCM.
#[must_use]
pub fn rational_witness_to_nat(
    wit_rat: &[Rat],
    width: usize,
    core_vars: &[usize],
) -> Option<Vec<Nat>> {
    if wit_rat.len() != core_vars.len() {
        return None;
    }
    let mut scale = Nat::ONE;
    for r in wit_rat {
        if !r.is_pos() {
            return None;
        }
        let g = gcd_nat(scale.clone(), r.den.clone());
        scale = scale.div_rem(&g).0.mul_ref(&r.den);
    }
    let mut full = vec![Nat::ONE; width];
    for (ci, &pv) in core_vars.iter().enumerate() {
        if pv >= width {
            return None;
        }
        let num = abs_nat(&wit_rat[ci].num).mul_ref(&scale.div_rem(&wit_rat[ci].den).0);
        if num.is_zero() {
            return None;
        }
        full[pv] = num;
    }
    Some(full)
}
