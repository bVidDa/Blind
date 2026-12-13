//! Exact symbolic backward pre-image `op^{-1}(C)` and `P^{-1}(C)` over homogeneous mixed cones
//! in `N^W` with zero extra variables and zero floating-point arithmetic.
//!
//! **Exact Linear-Substitution Pullback Theorem:**
//! Every TIPL instruction `op = (srcs, guards, tgts)` partitions `N^k` into disjoint homogeneous
//! cone domains `D_b` on each of which `op(x) = M_b x` is an exact linear map:
//! - Guard-fail branches (`i = 0..guards.len()`): `x[g_j] > 0 (j < i), x[g_i] == 0`, `M = I`.
//! - Fire branches (`x[g] > 0` for all `g`):
//!   - Single source `s0`: `y[s0] = 0`, `y[t] = x[t] + x[s0]`.
//!   - Delta `(s0, s1)`:
//!     - Branch A (`x[s1] - x[s0] >= 0`): `y[s0] = 0`, `y[s1] = x[s1] - x[s0]`, `y[t] = x[t] + x[s0]`.
//!     - Branch B (`x[s0] - x[s1] > 0`): `y[s1] = 0`, `y[s0] = x[s0] - x[s1]`, `y[t] = x[t] + x[s1]`.
//!
//! Pulling back a post-cone `C(y)` along `M_b` yields `C(M_b x) ∩ D_b` with zero extra variables,
//! working uniformly for conservative ops, shrinking ops, and pure sinks (`tgts = []`).

use core::cmp::Ordering;

use blind_bigint::{Nat, SignedInt};
use blind_cone::mixed::{
    check_mixed_feasible_default, classify_mixed_sign_default, MixedFeas, MixedSign,
};
use serde::{Serialize, Serializer};
use smallvec::SmallVec;

use crate::ir::CompactOp;

/// Maximum coordinate width supported by exact symbolic past cones.
pub const MAX_PAST_VARS: usize = 12;

/// Maximum number of non-trivial mixed linear inequalities stored inline per `PastCone`.
pub const MAX_PAST_INEQS: usize = 24;

/// Returned when a `PastCone` operation exceeds `MAX_PAST_INEQS` or exact `i64` arithmetic range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PastConeLimit;

/// Homogeneous linear expression `sum_{i=0}^{k-1} c[i] * x_i` with exact `i64` coefficients.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct PastExpr {
    pub c: [i64; MAX_PAST_VARS],
}

impl PastExpr {
    pub const ZERO: Self = Self {
        c: [0; MAX_PAST_VARS],
    };

    #[inline]
    #[must_use]
    pub const fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_PAST_VARS];
        c[i] = 1;
        Self { c }
    }

    #[must_use]
    pub fn from_slice(coeffs: &[i64]) -> Self {
        let mut c = [0i64; MAX_PAST_VARS];
        let n = coeffs.len().min(MAX_PAST_VARS);
        c[..n].copy_from_slice(&coeffs[..n]);
        Self { c }
    }

    #[inline]
    #[must_use]
    pub fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    #[must_use]
    pub fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        self.add_scaled(rhs, 1, k)
    }

    #[must_use]
    pub fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        self.add_scaled(rhs, -1, k)
    }

    #[must_use]
    pub fn neg(&self, k: usize) -> Option<Self> {
        Self::ZERO.add_scaled(self, -1, k)
    }

    #[must_use]
    pub fn add_scaled(&self, rhs: &Self, scale: i64, k: usize) -> Option<Self> {
        if scale == 0 {
            return Some(*self);
        }
        let mut out = self.c;
        for i in 0..k {
            if rhs.c[i] != 0 {
                out[i] = out[i].checked_add(rhs.c[i].checked_mul(scale)?)?;
            }
        }
        Some(Self { c: out })
    }

    #[must_use]
    pub fn mask_zeros(&self, zero_mask: u16, k: usize) -> Self {
        let mut out = *self;
        for (i, slot) in out.c.iter_mut().enumerate().take(k) {
            if (zero_mask >> i) & 1 != 0 {
                *slot = 0;
            }
        }
        out.c[k..].fill(0);
        out
    }

    #[must_use]
    pub fn normalize(&self, k: usize) -> Self {
        let mut out = *self;
        out.c[k..].fill(0);
        let mut g = 0u64;
        for &v in &out.c[..k] {
            let av = v.unsigned_abs();
            if av == 1 {
                return out;
            }
            if av > 1 {
                g = gcd_u64(g, av);
                if g == 1 {
                    return out;
                }
            }
        }
        if g > 1 {
            let gi = g as i64;
            for slot in &mut out.c[..k] {
                *slot /= gi;
            }
        }
        out
    }

    /// Exact sign of `sum_{i=0}^{k-1} c[i] * x[i]` over arbitrary-precision `Nat` coordinates.
    #[must_use]
    pub fn eval_sign_nat(&self, x: &[Nat], k: usize) -> Ordering {
        let mut acc_i128: Option<i128> = Some(0);
        for (xi, &ci) in x.iter().zip(self.c.iter()).take(k) {
            if ci == 0 || xi.is_zero() {
                continue;
            }
            acc_i128 = acc_i128.and_then(|acc| {
                let prod = i128::from(ci).checked_mul(i128::from(xi.to_u64()?))?;
                acc.checked_add(prod)
            });
            if acc_i128.is_none() {
                break;
            }
        }
        if let Some(v) = acc_i128 {
            return v.cmp(&0);
        }
        let mut acc = SignedInt::ZERO;
        for (xi, &ci) in x.iter().zip(self.c.iter()).take(k) {
            if ci != 0 && !xi.is_zero() {
                acc = acc.add_ref(&SignedInt::from_i64(ci).mul_ref(&SignedInt::from_nat(xi)));
            }
        }
        acc.cmp(&SignedInt::ZERO)
    }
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

fn serialize_ineqs<S: Serializer>(
    ineqs: &SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    ineqs.as_slice().serialize(serializer)
}

/// Exact homogeneous mixed cone over `N^k` supporting zero faces (`zero_mask`),
/// strict variables (`pos_mask`), and mixed linear inequalities `(expr, strict)`
/// where `strict = false` means `expr >= 0` and `strict = true` means `expr > 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PastCone {
    pub k: usize,
    pub zero_mask: u16,
    pub pos_mask: u16,
    #[serde(serialize_with = "serialize_ineqs")]
    pub ineqs: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]>,
}

impl PastCone {
    fn from_masks(k: usize, zero_mask: u16, pos_mask: u16) -> Self {
        debug_assert!(k <= MAX_PAST_VARS);
        Self {
            k,
            zero_mask,
            pos_mask,
            ineqs: SmallVec::new(),
        }
    }

    /// Full non-negative orthant `R^k_{>= 0}` (all `N^k`).
    #[must_use]
    pub fn full_nonneg(k: usize) -> Self {
        Self::from_masks(k, 0, 0)
    }

    /// Coordinate hyperplane `{ x ∈ N^k : x[v] == 0 }`.
    #[must_use]
    pub fn with_zero_var(k: usize, v: usize) -> Self {
        debug_assert!(v < k);
        Self::from_masks(k, 1u16 << v, 0)
    }

    /// Open half-orthant `{ x ∈ N^k : x[v] > 0 }`.
    #[must_use]
    pub fn with_pos_var(k: usize, v: usize) -> Self {
        debug_assert!(v < k);
        Self::from_masks(k, 0, 1u16 << v)
    }

    fn build_i128_rows(&self) -> SmallVec<[([i128; MAX_PAST_VARS], bool); MAX_PAST_INEQS]> {
        self.ineqs
            .iter()
            .map(|&(u, st)| {
                let mut r = [0i128; MAX_PAST_VARS];
                for (slot, &c) in r.iter_mut().zip(u.c.iter()).take(self.k) {
                    *slot = i128::from(c);
                }
                (r, st)
            })
            .collect()
    }

    /// Exact feasibility check backed by `blind_cone::mixed::check_mixed_feasible_default`.
    #[must_use]
    pub fn is_feasible(&self) -> bool {
        if (self.zero_mask & self.pos_mask) != 0 {
            return false;
        }
        if self.ineqs.is_empty() {
            return true;
        }
        let rows = self.build_i128_rows();
        let refs: SmallVec<[(&[i128], bool); MAX_PAST_INEQS]> =
            rows.iter().map(|(r, st)| (&r[..self.k], *st)).collect();
        check_mixed_feasible_default(
            self.k,
            u64::from(self.zero_mask),
            u64::from(self.pos_mask),
            &refs,
        ) == MixedFeas::Sat
    }

    /// Exact 6-way sign classification of `raw` over this feasible cone.
    #[must_use]
    pub fn classify_sign(&self, raw: &PastExpr) -> MixedSign {
        let e = raw.mask_zeros(self.zero_mask, self.k);
        if e.is_zero(self.k) {
            return MixedSign::Zero;
        }
        let (mut all_ge, mut all_le, mut has_pos, mut has_neg) = (true, true, false, false);
        for (i, &c) in e.c.iter().enumerate().take(self.k) {
            let is_pos = (self.pos_mask >> i) & 1 != 0;
            if c > 0 {
                all_le = false;
                has_pos |= is_pos;
            } else if c < 0 {
                all_ge = false;
                has_neg |= is_pos;
            }
        }
        if all_ge && has_pos {
            return MixedSign::Pos;
        }
        if all_le && has_neg {
            return MixedSign::Neg;
        }
        if self.ineqs.is_empty() {
            return if all_ge {
                MixedSign::NonNeg
            } else if all_le {
                MixedSign::NonPos
            } else {
                MixedSign::Unknown
            };
        }
        let mut expr_i128 = [0i128; MAX_PAST_VARS];
        for (slot, &c) in expr_i128.iter_mut().zip(e.c.iter()).take(self.k) {
            *slot = i128::from(c);
        }
        let rows = self.build_i128_rows();
        let refs: SmallVec<[(&[i128], bool); MAX_PAST_INEQS]> =
            rows.iter().map(|(r, st)| (&r[..self.k], *st)).collect();
        classify_mixed_sign_default(
            self.k,
            u64::from(self.zero_mask),
            u64::from(self.pos_mask),
            &refs,
            &expr_i128[..self.k],
        )
        .unwrap_or(MixedSign::Zero)
    }

    /// Exact membership test for a concrete `Nat` state vector `x`.
    #[must_use]
    pub fn contains_nat(&self, x: &[Nat]) -> bool {
        if x.len() < self.k {
            return false;
        }
        for (i, xi) in x.iter().enumerate().take(self.k) {
            let bit = 1u16 << i;
            if ((self.zero_mask & bit) != 0 && !xi.is_zero())
                || ((self.pos_mask & bit) != 0 && xi.is_zero())
            {
                return false;
            }
        }
        self.ineqs.iter().all(|&(e, strict)| {
            let ord = e.eval_sign_nat(x, self.k);
            if strict {
                ord == Ordering::Greater
            } else {
                ord != Ordering::Less
            }
        })
    }

    /// Normalize masks and inequalities to a fixed point. Returns `false` if trivially infeasible.
    fn propagate_trivial(&mut self) -> bool {
        loop {
            if (self.zero_mask & self.pos_mask) != 0 {
                return false;
            }
            let (prev_zero, prev_pos) = (self.zero_mask, self.pos_mask);
            let mut cleaned: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
            for &(raw_u, st) in &self.ineqs {
                let u = raw_u.mask_zeros(self.zero_mask, self.k).normalize(self.k);
                if u.is_zero(self.k) {
                    if st {
                        return false;
                    }
                    continue;
                }
                let (mut nz, mut last_i, mut all_ge, mut all_le) = (0usize, 0usize, true, true);
                let mut has_pos = false;
                for (i, &c) in u.c.iter().enumerate().take(self.k) {
                    if c != 0 {
                        nz += 1;
                        last_i = i;
                        all_le &= c < 0;
                        all_ge &= c > 0;
                        has_pos |= c > 0 && ((self.pos_mask >> i) & 1 != 0);
                    }
                }
                if all_le {
                    if st {
                        return false;
                    }
                    for (i, &c) in u.c.iter().enumerate().take(self.k) {
                        if c < 0 {
                            self.zero_mask |= 1u16 << i;
                        }
                    }
                    continue;
                }
                if all_ge {
                    if st && nz == 1 {
                        self.pos_mask |= 1u16 << last_i;
                        continue;
                    }
                    if !st || has_pos {
                        continue;
                    }
                }
                if let Some(pos) = cleaned.iter().position(|&(ex, _)| ex == u) {
                    cleaned[pos].1 |= st;
                } else {
                    cleaned.push((u, st));
                }
            }
            cleaned.sort_unstable();
            self.ineqs = cleaned;
            if self.zero_mask == prev_zero && self.pos_mask == prev_pos {
                return (self.zero_mask & self.pos_mask) == 0;
            }
        }
    }

    /// Drop redundant inequalities when the inequality list gets large.
    fn compact_if_large(&mut self) {
        if self.ineqs.len() < 16 {
            return;
        }
        let mut i = 0;
        while i < self.ineqs.len() {
            let (cand, st) = self.ineqs[i];
            let mut without = self.clone();
            without.ineqs.remove(i);
            let s = without.classify_sign(&cand);
            let redundant = if st {
                s == MixedSign::Pos
            } else {
                matches!(s, MixedSign::Pos | MixedSign::NonNeg | MixedSign::Zero)
            };
            if redundant {
                self.ineqs.remove(i);
            } else {
                i += 1;
            }
        }
    }

    fn finish_modified(mut self) -> Option<Self> {
        if !self.propagate_trivial() || !self.is_feasible() {
            return None;
        }
        self.compact_if_large();
        Some(self)
    }

    fn push_ineq_checked(&mut self, e: PastExpr, strict: bool) -> Result<(), PastConeLimit> {
        if let Some(pos) = self.ineqs.iter().position(|&(u, _)| u == e) {
            self.ineqs[pos].1 |= strict;
            return Ok(());
        }
        if self.ineqs.len() >= MAX_PAST_INEQS {
            self.compact_if_large();
            if self.ineqs.len() >= MAX_PAST_INEQS {
                return Err(PastConeLimit);
            }
        }
        self.ineqs.push((e, strict));
        Ok(())
    }

    /// Add `raw >= 0` (`strict = false`) or `raw > 0` (`strict = true`).
    /// Returns `Ok(None)` if infeasible, `Err(PastConeLimit)` if inequality cap or overflow is hit.
    pub fn with_ineq(&self, raw: PastExpr, strict: bool) -> Result<Option<Self>, PastConeLimit> {
        let e = raw.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Ok((!strict).then(|| self.clone()));
        }
        match (self.classify_sign(&e), strict) {
            (MixedSign::Pos, _) | (MixedSign::NonNeg | MixedSign::Zero, false) => {
                return Ok(Some(self.clone()));
            }
            (MixedSign::Neg, _) | (MixedSign::Zero | MixedSign::NonPos, true) => return Ok(None),
            (MixedSign::NonPos, false) => return self.with_eq_zero(e),
            (MixedSign::NonNeg, true) | (MixedSign::Unknown, _) => {}
        }
        let mut next = self.clone();
        next.push_ineq_checked(e, strict)?;
        Ok(next.finish_modified())
    }

    /// Add `raw == 0`. Returns `Ok(None)` if infeasible, `Err(PastConeLimit)` if cap or overflow is hit.
    pub fn with_eq_zero(&self, raw: PastExpr) -> Result<Option<Self>, PastConeLimit> {
        let e = raw.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Ok(Some(self.clone()));
        }
        if e.c[..self.k].iter().all(|&v| v >= 0) || e.c[..self.k].iter().all(|&v| v <= 0) {
            let mut next = self.clone();
            for (i, &c) in e.c.iter().enumerate().take(self.k) {
                if c != 0 {
                    next.zero_mask |= 1u16 << i;
                }
            }
            return Ok(next.finish_modified());
        }
        let ne = e.neg(self.k).ok_or(PastConeLimit)?;
        let mut next = self.clone();
        next.push_ineq_checked(e, false)?;
        next.push_ineq_checked(ne, false)?;
        Ok(next.finish_modified())
    }
}

/// Pull back `post_cone(y)` through `y = map * x` intersected with pre-domain `domain(x)`.
fn substitute_linear(
    post_cone: &PastCone,
    mut acc: PastCone,
    map: &[PastExpr; MAX_PAST_VARS],
) -> Result<Option<PastCone>, PastConeLimit> {
    let k = post_cone.k;
    for (v, &expr) in map.iter().enumerate().take(k) {
        if (post_cone.zero_mask >> v) & 1 != 0 {
            let Some(next) = acc.with_eq_zero(expr)? else {
                return Ok(None);
            };
            acc = next;
        }
        if (post_cone.pos_mask >> v) & 1 != 0 {
            let Some(next) = acc.with_ineq(expr, true)? else {
                return Ok(None);
            };
            acc = next;
        }
    }
    for &(u, strict) in &post_cone.ineqs {
        let mut pulled = PastExpr::ZERO;
        for (v, &expr) in map.iter().enumerate().take(k) {
            if u.c[v] != 0 {
                pulled = pulled.add_scaled(&expr, u.c[v], k).ok_or(PastConeLimit)?;
            }
        }
        let Some(next) = acc.with_ineq(pulled, strict)? else {
            return Ok(None);
        };
        acc = next;
    }
    Ok(Some(acc))
}

/// Exact 1-step symbolic pullback `op^{-1}(cone)` returning `None` only on budget/overflow.
#[must_use]
pub fn pullback_op_checked(op: &CompactOp, cone: &PastCone) -> Option<Vec<PastCone>> {
    let k = cone.k;
    if k > MAX_PAST_VARS {
        return None;
    }
    if !cone.is_feasible() {
        return Some(Vec::new());
    }
    if op.nsrc == 0 {
        return Some(vec![cone.clone()]);
    }
    if op.src_slice().iter().any(|&v| v as usize >= k)
        || op.guard_slice().iter().any(|&v| v as usize >= k)
        || op.target_slice().iter().any(|&v| v as usize >= k)
    {
        return None;
    }

    let mut out = Vec::new();
    let guards = op.guard_slice();

    // 1. Disjoint guard-fail branches: g_0..g_{i-1} > 0, g_i == 0, map = I.
    for (gi, &g_fail) in guards.iter().enumerate() {
        let mut c = cone.clone();
        let mut ok = true;
        for &g_prev in &guards[..gi] {
            match c.with_ineq(PastExpr::unit(g_prev as usize), true).ok()? {
                Some(next) => c = next,
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            if let Some(next) = c.with_eq_zero(PastExpr::unit(g_fail as usize)).ok()? {
                out.push(next);
            }
        }
    }

    // 2. Guard-pass domain: all guards > 0.
    let mut pass_domain = PastCone::full_nonneg(k);
    for &g in guards {
        pass_domain.pos_mask |= 1u16 << (g as usize);
    }

    let mut id_map = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in id_map.iter_mut().enumerate().take(k) {
        *slot = PastExpr::unit(i);
    }

    if !op.is_delta() {
        let s0 = op.sources[0] as usize;
        let mut map = id_map;
        map[s0] = PastExpr::ZERO;
        for &t in op.target_slice() {
            map[t as usize] = map[t as usize].add(&PastExpr::unit(s0), k)?;
        }
        if let Some(c) = substitute_linear(cone, pass_domain, &map).ok()? {
            out.push(c);
        }
    } else {
        let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
        let mut pull_delta = |s_min: usize, s_rem: usize, strict: bool| -> Option<()> {
            let diff = PastExpr::unit(s_rem).sub(&PastExpr::unit(s_min), k)?;
            if let Some(dom) = pass_domain.with_ineq(diff, strict).ok()? {
                let mut map = id_map;
                map[s_min] = PastExpr::ZERO;
                map[s_rem] = diff;
                for &t in op.target_slice() {
                    map[t as usize] = map[t as usize].add(&PastExpr::unit(s_min), k)?;
                }
                if let Some(c) = substitute_linear(cone, dom, &map).ok()? {
                    out.push(c);
                }
            }
            Some(())
        };
        pull_delta(s0, s1, false)?; // Branch A: x[s0] <= x[s1]
        pull_delta(s1, s0, true)?; // Branch B: x[s1] < x[s0]
    }

    merge_and_prune_cones(&mut out);
    Some(out)
}

/// Exact 1-step symbolic pullback `op^{-1}(cone)` returning all feasible pre-image cones.
#[must_use]
pub fn pullback_op(op: &CompactOp, cone: &PastCone) -> Vec<PastCone> {
    pullback_op_checked(op, cone).unwrap_or_default()
}

/// Exact cone inclusion test: returns `true` iff `candidate ⊆ container` over `R^k_{>= 0}`.
#[must_use]
pub fn cone_subsumes(container: &PastCone, candidate: &PastCone) -> bool {
    if container.k != candidate.k {
        return false;
    }
    if container == candidate || !candidate.is_feasible() {
        return true;
    }
    for i in 0..container.k {
        let bit = 1u16 << i;
        if (container.zero_mask & bit) != 0
            && (candidate.zero_mask & bit) == 0
            && ((candidate.pos_mask & bit) != 0
                || candidate.classify_sign(&PastExpr::unit(i)) != MixedSign::Zero)
        {
            return false;
        }
        if (container.pos_mask & bit) != 0
            && (candidate.pos_mask & bit) == 0
            && ((candidate.zero_mask & bit) != 0
                || candidate.classify_sign(&PastExpr::unit(i)) != MixedSign::Pos)
        {
            return false;
        }
    }
    container.ineqs.iter().all(|&(u, strict)| {
        let s = candidate.classify_sign(&u);
        if strict {
            s == MixedSign::Pos
        } else {
            matches!(s, MixedSign::Pos | MixedSign::NonNeg | MixedSign::Zero)
        }
    })
}

/// Attempt exact union merge of two complementary cones `a ∪ b`.
fn try_merge_complementary(a: &PastCone, b: &PastCone) -> Option<PastCone> {
    if a.k != b.k {
        return None;
    }
    if a.ineqs == b.ineqs {
        let z_diff = a.zero_mask ^ b.zero_mask;
        let p_diff = a.pos_mask ^ b.pos_mask;
        if z_diff.is_power_of_two()
            && z_diff == p_diff
            && (((a.zero_mask & z_diff) != 0 && (b.pos_mask & z_diff) != 0)
                || ((b.zero_mask & z_diff) != 0 && (a.pos_mask & z_diff) != 0))
        {
            return Some(PastCone {
                k: a.k,
                zero_mask: a.zero_mask & b.zero_mask,
                pos_mask: a.pos_mask & b.pos_mask,
                ineqs: a.ineqs.clone(),
            });
        }
    }
    if a.zero_mask == b.zero_mask
        && a.pos_mask == b.pos_mask
        && a.ineqs.len() == b.ineqs.len()
        && !a.ineqs.is_empty()
    {
        let (mut only_a, mut only_b) = (None, None);
        let mut shared: SmallVec<[(PastExpr, bool); MAX_PAST_INEQS]> = SmallVec::new();
        for &item in &a.ineqs {
            if b.ineqs.contains(&item) {
                shared.push(item);
            } else if only_a.replace(item).is_some() {
                return None;
            }
        }
        for &item in &b.ineqs {
            if !a.ineqs.contains(&item) && only_b.replace(item).is_some() {
                return None;
            }
        }
        if let (Some((ea, sa)), Some((eb, sb))) = (only_a, only_b) {
            if !(sa && sb) && ea.neg(a.k) == Some(eb) {
                shared.sort_unstable();
                return Some(PastCone {
                    k: a.k,
                    zero_mask: a.zero_mask,
                    pos_mask: a.pos_mask,
                    ineqs: shared,
                });
            }
        }
    }
    None
}

fn insert_unsubsumed(dst: &mut Vec<PastCone>, cone: PastCone) {
    if !dst.iter().any(|e| cone_subsumes(e, &cone)) {
        dst.retain(|e| !cone_subsumes(&cone, e));
        dst.push(cone);
    }
}

/// Deduplicate subsumed cones and merge exact complementary pairs in place.
pub(crate) fn merge_and_prune_cones(cones: &mut Vec<PastCone>) {
    let mut kept: Vec<PastCone> = Vec::with_capacity(cones.len());
    for c in cones.drain(..) {
        insert_unsubsumed(&mut kept, c);
    }
    let mut changed = true;
    while changed && kept.len() >= 2 {
        changed = false;
        'outer: for i in 0..kept.len() {
            for j in (i + 1)..kept.len() {
                if let Some(merged) = try_merge_complementary(&kept[i], &kept[j]) {
                    kept.remove(j);
                    kept.remove(i);
                    insert_unsubsumed(&mut kept, merged);
                    changed = true;
                    break 'outer;
                }
            }
        }
    }
    *cones = kept;
}

/// Exact symbolic pre-image `P^{-1}(⋃ cones)` chaining `ops.iter().rev()`.
/// Returns `None` iff the cone budget `max_cones` or arithmetic limit is exceeded.
#[must_use]
pub fn pullback_prog(
    ops: &[CompactOp],
    cones: &[PastCone],
    max_cones: usize,
) -> Option<Vec<PastCone>> {
    let mut cur: Vec<PastCone> = cones.iter().filter(|c| c.is_feasible()).cloned().collect();
    merge_and_prune_cones(&mut cur);
    if cur.len() > max_cones {
        return None;
    }
    for op in ops.iter().rev() {
        if cur.is_empty() {
            return Some(Vec::new());
        }
        let mut next: Vec<PastCone> = Vec::new();
        for c in &cur {
            for p in pullback_op_checked(op, c)? {
                insert_unsubsumed(&mut next, p);
                if next.len() > max_cones {
                    merge_and_prune_cones(&mut next);
                    if next.len() > max_cones {
                        return None;
                    }
                }
            }
        }
        merge_and_prune_cones(&mut next);
        if next.len() > max_cones {
            return None;
        }
        cur = next;
    }
    Some(cur)
}

/// Returns `true` iff `target_cone` is provably a symbolic Garden of Eden under `ops`
/// (i.e., `pullback_prog` completes within budget and returns empty).
#[must_use]
pub fn is_symbolic_garden_of_eden(ops: &[CompactOp], width: usize, target_cone: &PastCone) -> bool {
    width <= MAX_PAST_VARS
        && target_cone.k == width
        && matches!(pullback_prog(ops, core::slice::from_ref(target_cone), 256), Some(v) if v.is_empty())
}

/// Forward linear piece `(cone, vals)` of a flat TIPL block over `N^k`.
#[derive(Clone, Debug)]
pub(crate) struct ForwardPiece {
    pub cone: PastCone,
    pub vals: [PastExpr; MAX_PAST_VARS],
}

/// Exhaustively partition `N^width` into exact linear pieces `(cone, vals)` for `ops`.
pub(crate) fn enumerate_forward_pieces(
    ops: &[CompactOp],
    width: usize,
    max_pieces: usize,
) -> Option<Vec<ForwardPiece>> {
    if width > MAX_PAST_VARS {
        return None;
    }
    let mut vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in vals.iter_mut().enumerate().take(width) {
        *slot = PastExpr::unit(i);
    }
    let mut out = Vec::new();
    let init = PastCone::full_nonneg(width);
    step_forward_rec(ops, 0, 0, init, vals, max_pieces, &mut out)?;
    Some(out)
}

fn step_forward_rec(
    ops: &[CompactOp],
    pc: usize,
    guard_pos: usize,
    cone: PastCone,
    mut vals: [PastExpr; MAX_PAST_VARS],
    max_pieces: usize,
    out: &mut Vec<ForwardPiece>,
) -> Option<()> {
    if out.len() >= max_pieces {
        return None;
    }
    let k = cone.k;
    for (i, &op) in ops.iter().enumerate().skip(pc) {
        if op.nsrc == 0 {
            continue;
        }
        let g_start = if i == pc { guard_pos } else { 0 };
        let mut guard_dead = false;
        for (gi, &gv) in op.guard_slice().iter().enumerate().skip(g_start) {
            match cone.classify_sign(&vals[gv as usize]) {
                MixedSign::Zero => {
                    guard_dead = true;
                    break;
                }
                MixedSign::Pos => {}
                MixedSign::NonNeg => {
                    if let Some(c0) = cone.with_eq_zero(vals[gv as usize]).ok()? {
                        step_forward_rec(ops, i + 1, 0, c0, vals, max_pieces, out)?;
                    }
                    if let Some(cp) = cone.with_ineq(vals[gv as usize], true).ok()? {
                        return step_forward_rec(ops, i, gi + 1, cp, vals, max_pieces, out);
                    }
                    return Some(());
                }
                _ => return None,
            }
        }
        if guard_dead {
            continue;
        }
        if !op.is_delta() {
            let s0 = op.sources[0] as usize;
            let amt = core::mem::replace(&mut vals[s0], PastExpr::ZERO);
            for &t in op.target_slice() {
                vals[t as usize] = vals[t as usize].add(&amt, k)?;
            }
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let diff = vals[s1].sub(&vals[s0], k)?;
            let mut run = |bc: PastCone, s_min: usize, s_rem: usize| -> Option<()> {
                let mut v2 = vals;
                let amt = core::mem::replace(&mut v2[s_min], PastExpr::ZERO);
                v2[s_rem] = v2[s_rem].sub(&amt, k)?;
                for &t in op.target_slice() {
                    v2[t as usize] = v2[t as usize].add(&amt, k)?;
                }
                step_forward_rec(ops, i + 1, 0, bc, v2, max_pieces, out)
            };
            match cone.classify_sign(&diff) {
                MixedSign::Zero | MixedSign::Pos | MixedSign::NonNeg => return run(cone, s0, s1),
                MixedSign::Neg => return run(cone, s1, s0),
                MixedSign::NonPos | MixedSign::Unknown => {
                    if let Some(c_ge) = cone.with_ineq(diff, false).ok()? {
                        run(c_ge, s0, s1)?;
                    }
                    if let Some(c_lt) = cone.with_ineq(diff.neg(k)?, true).ok()? {
                        run(c_lt, s1, s0)?;
                    }
                    return Some(());
                }
            }
        }
    }
    if out.len() >= max_pieces {
        return None;
    }
    out.push(ForwardPiece { cone, vals });
    Some(())
}
