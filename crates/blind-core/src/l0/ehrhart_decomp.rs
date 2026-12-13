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
use blind_cone::{
    cone_interior_point_big, path_is_feasible, resolve_delta_sign, Branch, DeltaSign,
    PathConstraint, ResolveOptions, DEFAULT_MAX_RAYS,
};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::l0::ehrhart::{
    abs_nat, factorial_nat, gcd_nat, kuhn_volume_and_witness, LinearHalfspace, Rat,
};

/// Maximum ambient dimension supported by Cartesian decomposition & order-polytope DP.
pub const MAX_DECOMP_DIM: usize = 12;

/// Maximum irreducible non-order component dimension delegated to exact Kuhn triangulation.
pub(super) const MAX_KUHN_COMP_DIM: usize = 5;
const MAX_WIDE_INEQS: usize = 24;
const MAX_WIDE_LEAVES: usize = 512;
const MAX_WIDE_DELTAS: usize = 16;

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

mod order;
pub use order::order_polytope_linear_extensions;
use order::{extract_pair_order, extract_pure_order_edges, solve_order_polytope};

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
            URel::Le(a, b) => {
                if !pol[a] {
                    (b, a)
                } else {
                    (a, b)
                }
            }
            URel::SumLeOne(a, b) => {
                if !pol[a] && pol[b] {
                    (b, a)
                } else {
                    (a, b)
                }
            }
        })
        .collect();

    let (vol, opt_y) = solve_order_polytope(k, &edges, need_witness);
    if vol.is_zero() {
        return Some((Rat::zero(), None));
    }
    let opt_x = opt_y.map(|y_wit| {
        let u_wit: Vec<Rat> = (0..k)
            .map(|a| {
                if pol[a] {
                    Rat::one().sub(&y_wit[a])
                } else {
                    y_wit[a].clone()
                }
            })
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
    if k <= MAX_KUHN_COMP_DIM {
        // O(us) exact feasibility pre-filter for homogeneous cones before d! Kuhn triangulation.
        if halfspaces.len() >= 2 && halfspaces.iter().all(|h| h.rhs == 0) {
            let rows: SmallVec<[[i128; MAX_DECOMP_DIM]; 24]> = halfspaces
                .iter()
                .map(|h| {
                    let mut r = [0i128; MAX_DECOMP_DIM];
                    for (slot, &c) in r.iter_mut().zip(h.coeffs.iter()).take(k) {
                        *slot = i128::from(c);
                    }
                    r
                })
                .collect();
            let pcs: SmallVec<[PathConstraint<'_>; 24]> = rows
                .iter()
                .map(|r| PathConstraint::new(&r[..k], Branch::Gt))
                .collect();
            if !path_is_feasible(k, &pcs, DEFAULT_MAX_RAYS) {
                return Some((Rat::zero(), None));
            }
        }
        return kuhn_volume_and_witness(k, halfspaces, need_witness);
    }
    None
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
    let mut witness = if need_witness {
        vec![half_rat; d]
    } else {
        Vec::new()
    };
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

/// Free strictly-interior primitive `Nat` witness `x* = (1/g) * sum_i r_i` for a homogeneous
/// open cone `{ x ∈ (0, inf)^k : forall h in halfspaces, h(x) > 0 }` (`1 <= k <= 12`)
/// backed directly by `blind-cone` (zero `Rat`, zero LCM, works for irreducible `k = 6..12`).
#[must_use]
pub fn cone_interior_witness_nat(
    k: usize,
    halfspaces: &[LinearHalfspace],
    width: usize,
    core_vars: &[usize],
) -> Option<Vec<Nat>> {
    if k == 0 || k > MAX_DECOMP_DIM || core_vars.len() != k {
        return None;
    }
    if halfspaces.iter().any(|h| h.rhs != 0 || h.coeffs.len() != k) {
        return None;
    }
    let rows: SmallVec<[[i128; MAX_DECOMP_DIM]; 32]> = halfspaces
        .iter()
        .map(|h| {
            let mut r = [0i128; MAX_DECOMP_DIM];
            for (slot, &c) in r.iter_mut().zip(h.coeffs.iter()).take(k) {
                *slot = i128::from(c);
            }
            r
        })
        .collect();
    let pcs: SmallVec<[PathConstraint<'_>; 32]> = rows
        .iter()
        .map(|r| PathConstraint::new(&r[..k], Branch::Gt))
        .collect();
    let wit_big = cone_interior_point_big(k, &pcs, DEFAULT_MAX_RAYS)?;
    let mut full = vec![Nat::ONE; width];
    for (ci, &pv) in core_vars.iter().enumerate() {
        if pv >= width {
            return None;
        }
        let val = Nat::from_decimal_str(&wit_big[ci].to_str_radix(10)).ok()?;
        if val.is_zero() {
            return None;
        }
        full[pv] = val;
    }
    Some(full)
}

/// Homogeneous linear form `sum_{i=0..k} c[i] * x_i` over `1 <= k <= 12` core coordinates (`i64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct WideExpr {
    pub c: [i64; MAX_DECOMP_DIM],
}

impl WideExpr {
    pub const ZERO: Self = Self {
        c: [0; MAX_DECOMP_DIM],
    };

    #[inline]
    pub fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_DECOMP_DIM];
        c[i] = 1;
        Self { c }
    }

    #[inline]
    pub fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    pub fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i].checked_add(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i].checked_sub(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn neg(&self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i].checked_neg()?;
        }
        Some(Self { c: out })
    }

    pub fn normalize(&self, k: usize) -> Self {
        let mut g = 0u64;
        for &v in &self.c[..k] {
            let av = v.unsigned_abs();
            if av == 1 {
                return *self;
            }
            if av > 1 {
                g = gcd_u64(g, av);
                if g == 1 {
                    return *self;
                }
            }
        }
        if g <= 1 {
            return *self;
        }
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i] / g as i64;
        }
        Self { c: out }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WideSign {
    Zero,
    Pos,
    Neg,
    Unknown,
}

/// Strict open homogeneous cone `{ x in (0, inf)^k : forall u in ineqs, u(x) > 0 }` (`k <= 12`)
/// with O(1) transitive pairwise order cycle pruning (`gt_mask`) and exact `blind-cone` fallback
/// for multi-row non-order cones.
#[derive(Clone, Debug)]
pub(super) struct WideCone {
    pub k: usize,
    pub ineqs: Vec<WideExpr>,
    pub gt_mask: [u16; MAX_DECOMP_DIM],
    /// True iff at least one stored inequality is NOT a pure pairwise order `x_hi > x_lo`.
    pub has_non_order: bool,
}

impl WideCone {
    pub fn all_pos(k: usize) -> Self {
        Self {
            k,
            ineqs: Vec::new(),
            gt_mask: [0u16; MAX_DECOMP_DIM],
            has_non_order: false,
        }
    }

    pub fn halfspaces(&self) -> Vec<LinearHalfspace> {
        self.ineqs
            .iter()
            .map(|e| LinearHalfspace {
                coeffs: e.c[..self.k].to_vec(),
                rhs: 0,
            })
            .collect()
    }

    /// Free strictly-interior primitive `Nat` witness `x* = (1/g) * sum_i r_i` via `blind-cone`.
    pub fn interior_witness_nat(&self, width: usize, core_vars: &[usize]) -> Option<Vec<Nat>> {
        cone_interior_witness_nat(self.k, &self.halfspaces(), width, core_vars)
    }

    fn dominated_by_one(&self, e: &WideExpr, u: &WideExpr) -> bool {
        let (mut lo_n, mut lo_d, mut hi): (u128, u128, Option<(u128, u128)>) = (0, 1, None);
        for i in 0..self.k {
            let (ei, ui) = (e.c[i], u.c[i]);
            if ui >= 0 && ei < 0 {
                return false;
            }
            if ui > 0 {
                let (en, ud) = (ei as u128, ui as u128);
                if let Some((hn, hd)) = hi {
                    let (Some(l), Some(r)) = (en.checked_mul(hd), hn.checked_mul(ud)) else {
                        return false;
                    };
                    if l < r {
                        hi = Some((en, ud));
                    }
                } else {
                    hi = Some((en, ud));
                }
            } else if ui < 0 && ei < 0 {
                let (en, ud) = (u128::from(ei.unsigned_abs()), u128::from(ui.unsigned_abs()));
                let (Some(l), Some(r)) = (en.checked_mul(lo_d), lo_n.checked_mul(ud)) else {
                    return false;
                };
                if l > r {
                    (lo_n, lo_d) = (en, ud);
                }
            }
        }
        hi.is_none_or(|(hn, hd)| {
            hn > 0
                && lo_n
                    .checked_mul(hd)
                    .zip(hn.checked_mul(lo_d))
                    .is_some_and(|(l, r)| l <= r)
        })
    }

    pub fn classify_sign(&self, e: &WideExpr) -> WideSign {
        if e.is_zero(self.k) {
            return WideSign::Zero;
        }
        if e.c[..self.k].iter().all(|&v| v >= 0) {
            return WideSign::Pos;
        }
        if e.c[..self.k].iter().all(|&v| v <= 0) {
            return WideSign::Neg;
        }
        if let Some((hi, lo)) = extract_pair_order(&e.c[..self.k]) {
            if ((self.gt_mask[hi] >> lo) & 1) != 0 {
                return WideSign::Pos;
            }
            if ((self.gt_mask[lo] >> hi) & 1) != 0 {
                return WideSign::Neg;
            }
        }
        let neg_e = e.neg(self.k);
        for u in &self.ineqs {
            if self.dominated_by_one(e, u) {
                return WideSign::Pos;
            }
            if neg_e
                .as_ref()
                .is_some_and(|ne| self.dominated_by_one(ne, u))
            {
                return WideSign::Neg;
            }
        }
        // Exact multi-row fallback via `blind-cone` whenever >= 2 constraints can interact.
        if self.ineqs.len() >= 2 {
            let rows: SmallVec<[[i128; MAX_DECOMP_DIM]; MAX_WIDE_INEQS]> = self
                .ineqs
                .iter()
                .map(|u| {
                    let mut r = [0i128; MAX_DECOMP_DIM];
                    for (slot, &c) in r.iter_mut().zip(u.c.iter()).take(self.k) {
                        *slot = i128::from(c);
                    }
                    r
                })
                .collect();
            let pcs: SmallVec<[PathConstraint<'_>; MAX_WIDE_INEQS]> = rows
                .iter()
                .map(|r| PathConstraint::new(&r[..self.k], Branch::Gt))
                .collect();
            let mut d = [0i128; MAX_DECOMP_DIM];
            for (slot, &c) in d.iter_mut().zip(e.c.iter()).take(self.k) {
                *slot = i128::from(c);
            }
            match resolve_delta_sign(&d[..self.k], &pcs, ResolveOptions::default()) {
                DeltaSign::Forced(Branch::Gt) => return WideSign::Pos,
                DeltaSign::Forced(Branch::Lt) => return WideSign::Neg,
                DeltaSign::Forced(Branch::Eq) | DeltaSign::InfeasiblePath => return WideSign::Zero,
                DeltaSign::Unforced => {}
            }
        }
        WideSign::Unknown
    }

    /// Push strict inequality `raw_e(x) > 0`; `Ok(None)` = pruned infeasible, `Err(())` = cap hit.
    pub fn with_strict_pos(&self, raw_e: WideExpr) -> Result<Option<Self>, ()> {
        let e = raw_e.normalize(self.k);
        match self.classify_sign(&e) {
            WideSign::Pos => return Ok(Some(self.clone())),
            WideSign::Zero | WideSign::Neg => return Ok(None),
            WideSign::Unknown => {}
        }
        let pair = extract_pair_order(&e.c[..self.k]);
        if pair.is_some_and(|(hi, lo)| ((self.gt_mask[lo] >> hi) & 1) != 0) {
            return Ok(None);
        }
        if self.ineqs.iter().any(|u| {
            u.add(&e, self.k)
                .is_some_and(|s| s.c[..self.k].iter().all(|&v| v <= 0))
        }) {
            return Ok(None);
        }
        if self.ineqs.len() >= MAX_WIDE_INEQS {
            return Err(());
        }
        let mut next = self.clone();
        next.ineqs.push(e);
        if let Some((hi, lo)) = pair {
            let reach = (1u16 << lo) | next.gt_mask[lo];
            for (u, slot) in next.gt_mask.iter_mut().enumerate().take(self.k) {
                if u == hi || ((*slot >> hi) & 1) != 0 {
                    *slot |= reach;
                }
            }
        } else {
            next.has_non_order = true;
        }
        // Pure pairwise-order cones are already exactly pruned by `gt_mask` in O(1);
        // for any multi-row non-order cone, verify exact strict feasibility via `blind-cone`.
        if next.has_non_order && next.ineqs.len() >= 2 {
            let rows: SmallVec<[[i128; MAX_DECOMP_DIM]; MAX_WIDE_INEQS]> = next
                .ineqs
                .iter()
                .map(|u| {
                    let mut r = [0i128; MAX_DECOMP_DIM];
                    for (slot, &c) in r.iter_mut().zip(u.c.iter()).take(self.k) {
                        *slot = i128::from(c);
                    }
                    r
                })
                .collect();
            let pcs: SmallVec<[PathConstraint<'_>; MAX_WIDE_INEQS]> = rows
                .iter()
                .map(|r| PathConstraint::new(&r[..self.k], Branch::Gt))
                .collect();
            if !path_is_feasible(self.k, &pcs, DEFAULT_MAX_RAYS) {
                return Ok(None);
            }
        }
        Ok(Some(next))
    }
}

pub(super) struct WidePassOut {
    pub cone: WideCone,
    pub core: Vec<WideExpr>,
    pub sinks: Vec<WideExpr>,
}

/// Split variables into core (source or guard) and sink (target-only) for `d <= 12`.
pub(super) fn split_core_and_sinks_wide(
    ops: &[CompactOp],
    width: usize,
) -> (Vec<usize>, Vec<usize>, u16) {
    let (mut is_src, mut is_guard, mut is_written) =
        (vec![false; width], vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice() {
            if (v as usize) < width {
                is_src[v as usize] = true;
            }
        }
        for &g in op.guard_slice() {
            if (g as usize) < width {
                is_guard[g as usize] = true;
            }
        }
        for &t in op.target_slice() {
            if (t as usize) < width {
                is_written[t as usize] = true;
            }
        }
    }
    let (mut core, mut sinks, mut never_src_mask) = (Vec::new(), Vec::new(), 0u16);
    for v in 0..width {
        if is_src[v] || is_guard[v] {
            if !is_src[v] && core.len() < MAX_DECOMP_DIM {
                never_src_mask |= 1u16 << core.len();
            }
            core.push(v);
        } else if is_written[v] {
            sinks.push(v);
        }
    }
    (core, sinks, never_src_mask)
}

fn add_wide_targets(
    op: &CompactOp,
    amt: &WideExpr,
    k: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    core: &mut [WideExpr],
    sinks: &mut [WideExpr],
) -> Option<()> {
    if amt.is_zero(k) {
        return Some(());
    }
    for &t in op.target_slice() {
        if let Some(ct) = core_idx[t as usize] {
            core[ct] = core[ct].add(amt, k)?;
        } else if let Some(st) = sink_idx[t as usize] {
            sinks[st] = sinks[st].add(amt, k)?;
        }
    }
    Some(())
}

#[allow(clippy::too_many_arguments)]
fn step_wide_ops(
    ops: &[CompactOp],
    pc: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: WideCone,
    mut core: Vec<WideExpr>,
    mut sinks: Vec<WideExpr>,
    out: &mut Vec<WidePassOut>,
    max_leaves: usize,
) -> Option<()> {
    if out.len() >= max_leaves {
        return None;
    }
    let k = cone.k;
    for (i, &op) in ops.iter().enumerate().skip(pc) {
        if op
            .guard_slice()
            .iter()
            .any(|&g| core_idx[g as usize].is_none_or(|ci| core[ci].is_zero(k)))
        {
            continue;
        }
        if !op.is_delta() {
            let s0 = core_idx[op.sources[0] as usize]?;
            let amt = core[s0];
            core[s0] = WideExpr::ZERO;
            add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            continue;
        }
        let (s0, s1) = (
            core_idx[op.sources[0] as usize]?,
            core_idx[op.sources[1] as usize]?,
        );
        if core[s0].is_zero(k) || core[s1].is_zero(k) {
            continue;
        }
        let diff = core[s1].sub(&core[s0], k)?;
        match cone.classify_sign(&diff) {
            WideSign::Zero => {
                let amt = core[s0];
                (core[s0], core[s1]) = (WideExpr::ZERO, WideExpr::ZERO);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Pos => {
                let amt = core[s0];
                (core[s0], core[s1]) = (WideExpr::ZERO, diff);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Neg => {
                let amt = core[s1];
                (core[s1], core[s0]) = (WideExpr::ZERO, diff.neg(k)?);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Unknown => {
                if let Some(ca) = cone.with_strict_pos(diff).ok()? {
                    let (mut c_a, mut s_a) = (core.clone(), sinks.clone());
                    let amt = c_a[s0];
                    (c_a[s0], c_a[s1]) = (WideExpr::ZERO, diff);
                    add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut c_a, &mut s_a)?;
                    step_wide_ops(
                        ops,
                        i + 1,
                        core_idx,
                        sink_idx,
                        ca,
                        c_a,
                        s_a,
                        out,
                        max_leaves,
                    )?;
                }
                let nd = diff.neg(k)?;
                if let Some(cb) = cone.with_strict_pos(nd).ok()? {
                    let amt = core[s1];
                    (core[s1], core[s0]) = (WideExpr::ZERO, nd);
                    add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                    return step_wide_ops(
                        ops,
                        i + 1,
                        core_idx,
                        sink_idx,
                        cb,
                        core,
                        sinks,
                        out,
                        max_leaves,
                    );
                }
                return Some(());
            }
        }
    }
    if out.len() >= max_leaves {
        return None;
    }
    out.push(WidePassOut { cone, core, sinks });
    Some(())
}

/// Build the exact 1-pass open-cone partition for any flat L0 program (`1 <= k <= 12`, `<= 512` leaves).
pub(super) fn build_wide_cone_partition(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
) -> Option<Vec<WidePassOut>> {
    let k = core_vars.len();
    if ops.is_empty()
        || width == 0
        || k == 0
        || k > MAX_DECOMP_DIM
        || ops.iter().filter(|op| op.is_delta()).count() > MAX_WIDE_DELTAS
        || !ops.iter().all(|op| {
            op.src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
                .all(|&v| (v as usize) < width)
        })
    {
        return None;
    }
    let (mut core_idx, mut sink_idx) = (vec![None; width], vec![None; width]);
    for (ci, &gv) in core_vars.iter().enumerate() {
        core_idx[gv] = Some(ci);
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        sink_idx[sv] = Some(si);
    }
    let mut out = Vec::new();
    step_wide_ops(
        ops,
        0,
        &core_idx,
        &sink_idx,
        WideCone::all_pos(k),
        (0..k).map(WideExpr::unit).collect(),
        vec![WideExpr::ZERO; sink_vars.len()],
        &mut out,
        MAX_WIDE_LEAVES,
    )?;
    Some(out)
}

/// Execute `steps` unbranched passes on `cone`, returning `None` if any delta branches or `sv_c` drops to 0.
pub(super) fn step_wide_unbranched(
    ops: &[CompactOp],
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    sink_len: usize,
    cone: &WideCone,
    steps: usize,
    sv_c: usize,
) -> Option<(Vec<WideExpr>, Vec<WideExpr>)> {
    let (mut core, mut sinks) = (
        (0..cone.k).map(WideExpr::unit).collect::<Vec<_>>(),
        vec![WideExpr::ZERO; sink_len],
    );
    for _ in 0..steps {
        if !matches!(cone.classify_sign(&core[sv_c]), WideSign::Pos) {
            return None;
        }
        let mut stepped = Vec::new();
        step_wide_ops(
            ops,
            0,
            core_idx,
            sink_idx,
            cone.clone(),
            core,
            sinks,
            &mut stepped,
            2,
        )?;
        if stepped.len() != 1 || stepped[0].cone.ineqs.len() != cone.ineqs.len() {
            return None;
        }
        let out = stepped.pop().unwrap();
        (core, sinks) = (out.core, out.sinks);
    }
    matches!(cone.classify_sign(&core[sv_c]), WideSign::Pos).then_some((core, sinks))
}
