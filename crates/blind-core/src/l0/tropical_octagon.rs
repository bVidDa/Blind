//! Exact zero-float tropical ($\min$-plus) & octagon (`DBM`) abstract domain for coupled L0 deltas.
//!
//! Models $\pm x_i \pm x_j \le c$ over $\mathbb{Z}$ (`i128`) with Miné's exact integer strong
//! closure ($O(W^3)$), exact case-splitting for delta operations $\min(x_a, x_b)$, inductive
//! octagon invariant verification for `StopResult::Never`, and inductive branch-dominance
//! certification for `>= 2` coupled deltas where pure `CVASS`/Farkas loses ordering constraints.

#[path = "tropical_octagon_cert.rs"]
mod tropical_octagon_cert;
pub use tropical_octagon_cert::{
    find_inductive_dominant_deltas, step_pass_octagon, try_prove_never_octagon,
    verify_octagon_never_cert,
};

use blind_bigint::Nat;
use serde::Serialize;

const MAX_OCT_VARS: usize = 16;
const MAX_OCT_TRANSIENT: usize = 3;
const MAX_SPLIT_BRANCHES: usize = 8;

type RelBounds = (
    usize,
    Option<i128>,
    Option<i128>,
    Option<i128>,
    Option<i128>,
);

/// Single exact octagon inequality `(+/- x_lhs) + (+/- x_rhs) <= rhs_const`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OctagonBound {
    pub lhs_var: usize,
    pub lhs_neg: bool,
    pub rhs_var: usize,
    pub rhs_neg: bool,
    pub rhs_const: i128,
}

impl OctagonBound {
    #[inline]
    const fn new(
        lhs_var: usize,
        lhs_neg: bool,
        rhs_var: usize,
        rhs_neg: bool,
        rhs_const: i128,
    ) -> Self {
        Self {
            lhs_var,
            lhs_neg,
            rhs_var,
            rhs_neg,
            rhs_const,
        }
    }
}

/// Independently verifiable inductive octagon certificate proving `state[stop_var] > 0` for all `t >= 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OctagonNeverCert {
    pub stop_var: usize,
    pub transient_steps: u8,
    pub invariants: Vec<OctagonBound>,
}

/// Certified branch dominance on a delta op `((a, b) | g | targets)` inside an inductive octagon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DominantDelta {
    pub op_index: usize,
    pub winner_var: usize,
    pub loser_var: usize,
}

/// Exact integer Difference Bound Matrix (`2 * w` signed literals: `2*v = +x_v`, `2*v+1 = -x_v`).
/// Entry `m[i][j] = Some(c)` encodes `L_j - L_i <= c` over $\mathbb{Z}$.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OctagonDbm {
    w: usize,
    dim: usize,
    m: Vec<Option<i128>>,
}

#[inline]
const fn pos_lit(v: usize) -> usize {
    2 * v
}
#[inline]
const fn neg_lit(v: usize) -> usize {
    2 * v + 1
}
#[inline]
const fn bar(l: usize) -> usize {
    l ^ 1
}
#[inline]
fn div_floor2(x: i128) -> i128 {
    x >> 1
}
#[inline]
fn opt_min(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}
#[inline]
fn opt_max(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    a.zip(b).map(|(x, y)| x.max(y))
}
#[inline]
fn opt_add(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    a.zip(b).and_then(|(x, y)| x.checked_add(y))
}

impl OctagonDbm {
    /// Universal non-negative orthant `x_v >= 0` for all `v in 0..w`.
    #[must_use]
    pub fn top_nonneg(w: usize) -> Self {
        let dim = 2 * w;
        let mut m = vec![None; dim * dim];
        for i in 0..dim {
            m[i * dim + i] = Some(0);
        }
        let mut dbm = Self { w, dim, m };
        for v in 0..w {
            dbm.constrain_lower(v, 0);
        }
        dbm
    }

    /// Exact singleton point `{ x }` (returns `None` if any coordinate overflows `i128 / 4`).
    #[must_use]
    pub fn from_point(x: &[Nat]) -> Option<Self> {
        let w = x.len();
        if w == 0 || w > MAX_OCT_VARS {
            return None;
        }
        let mut vals = Vec::with_capacity(w);
        for v in x {
            let u = v.to_u128()?;
            let iv = i128::try_from(u).ok()?;
            if iv > (i128::MAX / 8) {
                return None;
            }
            vals.push(iv);
        }
        let mut dbm = Self::top_nonneg(w);
        for (v, &iv) in vals.iter().enumerate() {
            dbm.constrain_lower(v, iv);
            dbm.constrain_upper(v, iv);
        }
        dbm.close_strong().then_some(dbm)
    }

    #[inline]
    fn idx(&self, i: usize, j: usize) -> usize {
        i * self.dim + j
    }

    #[inline]
    pub fn get(&self, i: usize, j: usize) -> Option<i128> {
        self.m[self.idx(i, j)]
    }

    #[inline]
    fn tighten(&mut self, i: usize, j: usize, c: i128) {
        let k1 = self.idx(i, j);
        self.m[k1] = opt_min(self.m[k1], Some(c));
        let k2 = self.idx(bar(j), bar(i));
        self.m[k2] = opt_min(self.m[k2], Some(c));
    }

    /// Add `x_v >= lo` (`-2 * x_v <= -2 * lo`).
    #[inline]
    pub fn constrain_lower(&mut self, v: usize, lo: i128) {
        if let Some(c) = lo.checked_mul(-2) {
            self.tighten(pos_lit(v), neg_lit(v), c);
        }
    }

    /// Add `x_v <= hi` (`2 * x_v <= 2 * hi`).
    #[inline]
    pub fn constrain_upper(&mut self, v: usize, hi: i128) {
        if let Some(c) = hi.checked_mul(2) {
            self.tighten(neg_lit(v), pos_lit(v), c);
        }
    }

    /// Add `x_a - x_b <= c`.
    #[inline]
    pub fn constrain_diff(&mut self, a: usize, b: usize, c: i128) {
        self.tighten(pos_lit(b), pos_lit(a), c);
    }

    /// Add `x_a + x_b <= c`.
    #[inline]
    pub fn constrain_sum_upper(&mut self, a: usize, b: usize, c: i128) {
        self.tighten(neg_lit(b), pos_lit(a), c);
    }

    /// Add `x_a + x_b >= c` (`-x_a - x_b <= -c`).
    #[inline]
    pub fn constrain_sum_lower(&mut self, a: usize, b: usize, c: i128) {
        if let Some(nc) = c.checked_neg() {
            self.tighten(pos_lit(b), neg_lit(a), nc);
        }
    }

    /// Exact integer lower bound on `x_v` (`>= 0`).
    #[inline]
    pub fn lower(&self, v: usize) -> Option<i128> {
        self.get(pos_lit(v), neg_lit(v)).map(|c| -div_floor2(c))
    }

    /// Exact integer upper bound on `x_v`.
    #[inline]
    pub fn upper(&self, v: usize) -> Option<i128> {
        self.get(neg_lit(v), pos_lit(v)).map(div_floor2)
    }

    /// Exact lower bound on `x_a - x_b` (`-ub(x_b - x_a)`).
    #[inline]
    pub fn diff_lower(&self, a: usize, b: usize) -> Option<i128> {
        self.get(pos_lit(a), pos_lit(b)).and_then(i128::checked_neg)
    }

    /// Exact upper bound on `x_a - x_b`.
    #[inline]
    pub fn diff_upper(&self, a: usize, b: usize) -> Option<i128> {
        self.get(pos_lit(b), pos_lit(a))
    }

    /// Exact lower bound on `x_a + x_b`.
    #[inline]
    pub fn sum_lower(&self, a: usize, b: usize) -> Option<i128> {
        self.get(pos_lit(b), neg_lit(a)).and_then(i128::checked_neg)
    }

    /// Exact upper bound on `x_a + x_b`.
    #[inline]
    pub fn sum_upper(&self, a: usize, b: usize) -> Option<i128> {
        self.get(neg_lit(b), pos_lit(a))
    }

    /// Miné's exact integer strong closure ($O(W^3)$). Returns `false` iff empty / inconsistent.
    pub fn close_strong(&mut self) -> bool {
        let d = self.dim;
        // Enforce non-negativity of all Blind variables.
        for v in 0..self.w {
            self.tighten(pos_lit(v), neg_lit(v), 0);
        }
        // Floyd-Warshall shortest path closure.
        for k in 0..d {
            for i in 0..d {
                let ik = self.m[i * d + k];
                if ik.is_none() {
                    continue;
                }
                for j in 0..d {
                    let kj = self.m[k * d + j];
                    if let Some(cand) = opt_add(ik, kj) {
                        let slot = &mut self.m[i * d + j];
                        *slot = opt_min(*slot, Some(cand));
                    }
                }
            }
            if self.m[k * d + k].is_some_and(|v| v < 0) {
                return false;
            }
        }
        // Integer tightening on unary bounds `m[i][bar(i)] = 2 * floor(m[i][bar(i)] / 2)`.
        for i in 0..d {
            if let Some(c) = self.m[i * d + bar(i)] {
                let even = div_floor2(c) * 2;
                self.m[i * d + bar(i)] = Some(even);
            }
        }
        // Check unary consistency `m[2v][2v+1] + m[2v+1][2v] >= 0`.
        for v in 0..self.w {
            if let Some(s) = opt_add(
                self.m[pos_lit(v) * d + neg_lit(v)],
                self.m[neg_lit(v) * d + pos_lit(v)],
            ) {
                if s < 0 {
                    return false;
                }
            }
        }
        // Strong strengthening: `m[i][j] = min(m[i][j], (m[i][bar(i)] + m[bar(j)][j]) / 2)`.
        for i in 0..d {
            let ib = self.m[i * d + bar(i)];
            if ib.is_none() {
                continue;
            }
            for j in 0..d {
                if let Some(s) = opt_add(ib, self.m[bar(j) * d + j]) {
                    let half = div_floor2(s);
                    let slot = &mut self.m[i * d + j];
                    *slot = opt_min(*slot, Some(half));
                }
            }
        }
        // Enforce coherence `m[bar(j)][bar(i)] = m[i][j]` and verify diagonal.
        for i in 0..d {
            if self.m[i * d + i].is_some_and(|v| v < 0) {
                return false;
            }
            self.m[i * d + i] = Some(0);
            for j in 0..d {
                let c = opt_min(self.m[i * d + j], self.m[bar(j) * d + bar(i)]);
                self.m[i * d + j] = c;
                self.m[bar(j) * d + bar(i)] = c;
            }
        }
        true
    }

    /// Exact convex hull (join) of two closed octagons: `m[i][j] = max(a[i][j], b[i][j])`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        debug_assert_eq!(self.w, other.w);
        let m = self
            .m
            .iter()
            .zip(&other.m)
            .map(|(&a, &b)| opt_max(a, b))
            .collect();
        let mut out = Self {
            w: self.w,
            dim: self.dim,
            m,
        };
        let _ = out.close_strong();
        out
    }

    /// Exact inclusion test `self ⊆ other` (`forall i, j: other[i][j] = Some(c) => self[i][j] <= c`).
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        debug_assert_eq!(self.w, other.w);
        for (a, b) in self.m.iter().zip(&other.m) {
            if let Some(cb) = *b {
                match *a {
                    Some(ca) if ca <= cb => {}
                    _ => return false,
                }
            }
        }
        true
    }

    /// Forget all constraints involving variable `v` except `x_v >= 0`.
    fn forget_var(&mut self, v: usize) {
        let p = pos_lit(v);
        let n = neg_lit(v);
        for k in 0..self.dim {
            if k != p {
                self.m[p * self.dim + k] = None;
                self.m[k * self.dim + p] = None;
            }
            if k != n {
                self.m[n * self.dim + k] = None;
                self.m[k * self.dim + n] = None;
            }
        }
        self.m[p * self.dim + p] = Some(0);
        self.m[n * self.dim + n] = Some(0);
        self.constrain_lower(v, 0);
    }

    /// Soundly assign `x_dst := x_dst + scale * x_src` (`scale in {1, 2}`) using a fresh temp slot,
    /// preserving all implied unary, sum, and difference relations against all other variables.
    fn assign_add_scaled(&mut self, dst: usize, src: usize, scale: i128) -> bool {
        if dst == src {
            // x_dst := (1 + scale) * x_dst
            let factor = 1 + scale;
            let lo = self.lower(dst).and_then(|v| v.checked_mul(factor));
            let hi = self.upper(dst).and_then(|v| v.checked_mul(factor));
            let mut diffs_lo = Vec::with_capacity(self.w);
            let mut sums_lo = Vec::with_capacity(self.w);
            for k in 0..self.w {
                if k == dst {
                    continue;
                }
                // (1+scale)*x_dst - x_k >= (x_dst - x_k) + scale * lo(x_dst)
                let dl = opt_add(
                    self.diff_lower(dst, k),
                    self.lower(dst).and_then(|l| l.checked_mul(scale)),
                );
                let sl = opt_add(
                    self.sum_lower(dst, k),
                    self.lower(dst).and_then(|l| l.checked_mul(scale)),
                );
                diffs_lo.push((k, dl));
                sums_lo.push((k, sl));
            }
            self.forget_var(dst);
            if let Some(l) = lo {
                self.constrain_lower(dst, l);
            }
            if let Some(h) = hi {
                self.constrain_upper(dst, h);
            }
            for (k, dl) in diffs_lo {
                if let Some(d) = dl.and_then(i128::checked_neg) {
                    self.constrain_diff(k, dst, d);
                }
            }
            for (k, sl) in sums_lo {
                if let Some(s) = sl {
                    self.constrain_sum_lower(dst, k, s);
                }
            }
            return self.close_strong();
        }

        // Exact sound bounds on `u = x_dst + scale * x_src` before mutating `dst`:
        let ld = self.lower(dst);
        let ud = self.upper(dst);
        let ls = self.lower(src);
        let us = self.upper(src);
        let u_lo = if scale == 1 {
            opt_max(self.sum_lower(dst, src), opt_add(ld, ls))
        } else {
            opt_max(
                opt_add(self.sum_lower(dst, src), ls),
                opt_add(ld, ls.and_then(|v| v.checked_mul(scale))),
            )
        };
        let u_hi = if scale == 1 {
            opt_min(self.sum_upper(dst, src), opt_add(ud, us))
        } else {
            opt_min(
                opt_add(self.sum_upper(dst, src), us),
                opt_add(ud, us.and_then(|v| v.checked_mul(scale))),
            )
        };
        // Collect relational bounds against every k != dst:
        // u - x_k = x_dst + scale*x_src - x_k
        let mut rels: Vec<RelBounds> = Vec::with_capacity(self.w);
        for k in 0..self.w {
            if k == dst {
                continue;
            }
            let diff_lo = if k == src {
                // u - x_src = x_dst + (scale - 1) * x_src
                opt_add(ld, ls.and_then(|v| v.checked_mul(scale - 1)))
            } else {
                let b1 = opt_add(
                    self.diff_lower(dst, k),
                    ls.and_then(|v| v.checked_mul(scale)),
                );
                let b2 = opt_add(
                    ld,
                    opt_add(
                        self.diff_lower(src, k),
                        ls.and_then(|v| v.checked_mul(scale - 1)),
                    ),
                );
                opt_max(b1, b2)
            };
            let diff_hi = if k == src {
                opt_add(ud, us.and_then(|v| v.checked_mul(scale - 1)))
            } else {
                let b1 = opt_add(
                    self.diff_upper(dst, k),
                    us.and_then(|v| v.checked_mul(scale)),
                );
                let b2 = opt_add(
                    ud,
                    opt_add(
                        self.diff_upper(src, k),
                        us.and_then(|v| v.checked_mul(scale - 1)),
                    ),
                );
                opt_min(b1, b2)
            };
            let sum_lo = if k == src {
                // u + x_src = x_dst + (scale + 1)*x_src
                opt_max(
                    opt_add(
                        self.sum_lower(dst, src),
                        ls.and_then(|v| v.checked_mul(scale)),
                    ),
                    opt_add(ld, ls.and_then(|v| v.checked_mul(scale + 1))),
                )
            } else {
                let b1 = opt_add(u_lo, self.lower(k));
                let b2 = opt_add(
                    self.sum_lower(dst, k),
                    ls.and_then(|v| v.checked_mul(scale)),
                );
                let b3 = opt_add(
                    self.sum_lower(src, k),
                    opt_add(ld, ls.and_then(|v| v.checked_mul(scale - 1))),
                );
                opt_max(opt_max(b1, b2), b3)
            };
            let sum_hi = if k == src {
                opt_min(
                    opt_add(
                        self.sum_upper(dst, src),
                        us.and_then(|v| v.checked_mul(scale)),
                    ),
                    opt_add(ud, us.and_then(|v| v.checked_mul(scale + 1))),
                )
            } else {
                let b1 = opt_add(u_hi, self.upper(k));
                let b2 = opt_add(
                    self.sum_upper(dst, k),
                    us.and_then(|v| v.checked_mul(scale)),
                );
                let b3 = opt_add(
                    self.sum_upper(src, k),
                    opt_add(ud, us.and_then(|v| v.checked_mul(scale - 1))),
                );
                opt_min(opt_min(b1, b2), b3)
            };
            rels.push((k, diff_lo, diff_hi, sum_lo, sum_hi));
        }
        self.apply_var_bounds(dst, u_lo, u_hi, &rels)
    }

    fn apply_var_bounds(
        &mut self,
        dst: usize,
        u_lo: Option<i128>,
        u_hi: Option<i128>,
        rels: &[RelBounds],
    ) -> bool {
        self.forget_var(dst);
        if let Some(l) = u_lo {
            self.constrain_lower(dst, l);
        }
        if let Some(h) = u_hi {
            self.constrain_upper(dst, h);
        }
        for &(k, dlo, dhi, slo, shi) in rels {
            if let Some(d) = dlo.and_then(i128::checked_neg) {
                self.constrain_diff(k, dst, d);
            }
            if let Some(d) = dhi {
                self.constrain_diff(dst, k, d);
            }
            if let Some(s) = slo {
                self.constrain_sum_lower(dst, k, s);
            }
            if let Some(s) = shi {
                self.constrain_sum_upper(dst, k, s);
            }
        }
        self.close_strong()
    }

    /// Soundly assign `x_dst := x_dst - x_src` assuming `x_dst >= x_src` already holds in `self`.
    fn assign_sub_ge(&mut self, dst: usize, src: usize) -> bool {
        debug_assert_ne!(dst, src);
        let u_lo = opt_max(Some(0), self.diff_lower(dst, src));
        let u_hi = self.diff_upper(dst, src);
        let ls = self.lower(src);
        let us = self.upper(src);
        let mut rels: Vec<RelBounds> = Vec::with_capacity(self.w);
        for k in 0..self.w {
            if k == dst {
                continue;
            }
            let diff_lo = if k == src {
                // (x_dst - x_src) - x_src = (x_dst - x_src) - x_src
                opt_add(u_lo, us.and_then(i128::checked_neg))
            } else {
                // (x_dst - x_src) - x_k = (x_dst - x_k) - x_src
                opt_add(self.diff_lower(dst, k), us.and_then(i128::checked_neg))
            };
            let diff_hi = if k == src {
                opt_add(u_hi, ls.and_then(i128::checked_neg))
            } else {
                // (x_dst - x_src) - x_k = (x_dst - x_k) - x_src <= ub(x_dst - x_k) - lb(x_src)
                opt_min(
                    opt_add(self.diff_upper(dst, k), ls.and_then(i128::checked_neg)),
                    opt_add(u_hi, self.lower(k).and_then(i128::checked_neg)),
                )
            };
            let sum_lo = if k == src {
                // (x_dst - x_src) + x_src == x_dst (EXACT!)
                self.lower(dst)
            } else {
                // (x_dst - x_src) + x_k >= lb(x_dst - x_src) + lb(x_k)
                opt_max(
                    opt_add(u_lo, self.lower(k)),
                    opt_add(self.sum_lower(dst, k), us.and_then(i128::checked_neg)),
                )
            };
            let sum_hi = if k == src {
                self.upper(dst)
            } else {
                opt_min(
                    opt_add(u_hi, self.upper(k)),
                    opt_add(self.sum_upper(dst, k), ls.and_then(i128::checked_neg)),
                )
            };
            rels.push((k, diff_lo, diff_hi, sum_lo, sum_hi));
        }
        self.apply_var_bounds(dst, u_lo, u_hi, &rels)
    }

    fn assign_zero(&mut self, v: usize) {
        self.forget_var(v);
        self.constrain_lower(v, 0);
        self.constrain_upper(v, 0);
        let _ = self.close_strong();
    }

    /// Export all non-trivial finite octagon bounds (`x_i >= 0` omitted) for proof serialization.
    #[must_use]
    pub fn export_bounds(&self) -> Vec<OctagonBound> {
        let mut out = Vec::new();
        for v in 0..self.w {
            if let Some(lo) = self.lower(v).filter(|&lo| lo > 0) {
                out.push(OctagonBound::new(v, true, v, true, -2 * lo));
            }
            if let Some(hi) = self.upper(v) {
                out.push(OctagonBound::new(v, false, v, false, 2 * hi));
            }
        }
        for i in 0..self.w {
            for j in (i + 1)..self.w {
                if let Some(c) = self.diff_upper(i, j) {
                    out.push(OctagonBound::new(i, false, j, true, c));
                }
                if let Some(c) = self.diff_upper(j, i) {
                    out.push(OctagonBound::new(j, false, i, true, c));
                }
                if let Some(c) = self.sum_upper(i, j) {
                    out.push(OctagonBound::new(i, false, j, false, c));
                }
                if let Some(c) = self.sum_lower(i, j).filter(|&c| c > 0) {
                    out.push(OctagonBound::new(i, true, j, true, -c));
                }
            }
        }
        out
    }

    /// Reconstruct a closed octagon from serialized `OctagonBound` constraints.
    #[must_use]
    pub fn from_bounds(w: usize, bounds: &[OctagonBound]) -> Option<Self> {
        let mut dbm = Self::top_nonneg(w);
        for b in bounds {
            if b.lhs_var >= w || b.rhs_var >= w {
                return None;
            }
            if b.lhs_var == b.rhs_var && b.lhs_neg == b.rhs_neg {
                if b.lhs_neg {
                    dbm.tighten(pos_lit(b.lhs_var), neg_lit(b.lhs_var), b.rhs_const);
                } else {
                    dbm.tighten(neg_lit(b.lhs_var), pos_lit(b.lhs_var), b.rhs_const);
                }
            } else {
                let lj = if b.lhs_neg {
                    neg_lit(b.lhs_var)
                } else {
                    pos_lit(b.lhs_var)
                };
                let li = if b.rhs_neg {
                    pos_lit(b.rhs_var)
                } else {
                    neg_lit(b.rhs_var)
                };
                dbm.tighten(li, lj, b.rhs_const);
            }
        }
        dbm.close_strong().then_some(dbm)
    }
}
