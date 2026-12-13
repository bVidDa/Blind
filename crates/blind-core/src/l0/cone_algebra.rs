use std::cell::RefCell;

use blind_bigint::Nat;
use blind_cone::mixed::{MixedCone, MixedSign};
use smallvec::SmallVec;

#[path = "cone_algebra_expr.rs"]
mod expr;
pub(super) use expr::*;

#[derive(Clone, Debug)]
struct CachedMixedCone {
    zero_mask: u8,
    pos_mask: u8,
    ineqs: SmallVec<[(LinExpr, bool); 10]>,
    cone: MixedCone,
}

/// Homogeneous polyhedral cone over `N^k` (`x_i >= 0`), represented with exact `i128` constraints
/// and a lazy coherent incremental `MixedCone` cache (zero stateless DD rebuilds).
#[derive(Clone, Debug)]
pub(super) struct Cone {
    pub k: usize,
    pub zero_mask: u8,
    pub pos_mask: u8,
    pub has_eq: bool,
    pub ineqs: SmallVec<[(LinExpr, bool); 10]>,
    mixed_cache: RefCell<Option<CachedMixedCone>>,
}

impl Cone {
    pub fn from_parts(
        k: usize,
        zero_mask: u8,
        pos_mask: u8,
        has_eq: bool,
        ineqs: SmallVec<[(LinExpr, bool); 10]>,
    ) -> Self {
        Self {
            k,
            zero_mask,
            pos_mask,
            has_eq,
            ineqs,
            mixed_cache: RefCell::new(None),
        }
    }

    pub fn all(k: usize) -> Self {
        Self::from_parts(k, 0, 0, false, SmallVec::new())
    }

    pub fn from_masks(k: usize, zero_mask: u8, pos_mask: u8) -> Self {
        Self::from_parts(k, zero_mask, pos_mask & !zero_mask, false, SmallVec::new())
    }

    pub fn from_masks_and_eqs(
        k: usize,
        zero_mask: u8,
        pos_mask: u8,
        eq_pairs: &[(usize, usize)],
    ) -> Self {
        let mut c = Self::from_masks(k, zero_mask, pos_mask);
        for &(i, j) in eq_pairs {
            if c.ineqs.len() + 2 > MAX_INEQS {
                break;
            }
            if let Some(d) = LinExpr::unit(i).sub(&LinExpr::unit(j), k) {
                if let Some(nd) = d.neg(k) {
                    c.ineqs.push((d, false));
                    c.ineqs.push((nd, false));
                    c.has_eq = true;
                }
            }
        }
        c
    }

    pub fn matches_nat(&self, core_x: &[Nat]) -> bool {
        for (i, v) in core_x.iter().enumerate().take(self.k) {
            if (self.zero_mask >> i) & 1 != 0 && !v.is_zero() {
                return false;
            }
            if (self.pos_mask >> i) & 1 != 0 && v.is_zero() {
                return false;
            }
        }
        for &(e, strict) in &self.ineqs {
            let (s, _) = e.eval_nat_sign(core_x);
            if (strict && s <= 0) || (!strict && s < 0) {
                return false;
            }
        }
        true
    }

    fn dominated_by_one(&self, e: &LinExpr, u: &LinExpr, u_strict: bool) -> Option<bool> {
        let (mut lo_n, mut lo_d) = (0u128, 1u128);
        let mut hi: Option<(u128, u128)> = None;
        for i in 0..self.k {
            if (self.zero_mask >> i) & 1 != 0 {
                continue;
            }
            let (ei, ui) = (e.c[i], u.c[i]);
            if ui == 0 {
                if ei < 0 {
                    return None;
                }
            } else if ui > 0 {
                if ei < 0 {
                    return None;
                }
                let (en, ud) = (ei as u128, ui as u128);
                if let Some((hn, hd)) = hi {
                    if en.checked_mul(hd)? < hn.checked_mul(ud)? {
                        hi = Some((en, ud));
                    }
                } else {
                    hi = Some((en, ud));
                }
            } else if ei < 0 {
                let (en, ud) = (u128::from(ei.unsigned_abs()), u128::from(ui.unsigned_abs()));
                if en.checked_mul(lo_d)? > lo_n.checked_mul(ud)? {
                    (lo_n, lo_d) = (en, ud);
                }
            }
        }
        let (p, q) = match hi {
            None => (lo_n.max(1), lo_d),
            Some((hn, hd)) => {
                if hn == 0 || lo_n.checked_mul(hd)? > hn.checked_mul(lo_d)? {
                    return None;
                }
                if lo_n > 0 {
                    (lo_n, lo_d)
                } else {
                    (hn, hd)
                }
            }
        };
        if u_strict {
            return Some(true);
        }
        let (pi, qi) = (i128::try_from(p).ok()?, i128::try_from(q).ok()?);
        for i in 0..self.k {
            if (self.pos_mask >> i) & 1 != 0
                && qi
                    .checked_mul(i128::from(e.c[i]))?
                    .checked_sub(pi.checked_mul(i128::from(u.c[i]))?)?
                    > 0
            {
                return Some(true);
            }
        }
        Some(false)
    }

    fn classify_sign_fast(&self, raw_e: &LinExpr) -> Sign {
        let e = raw_e.mask_zeros(self.zero_mask, self.k);
        if e.is_zero(self.k) {
            return Sign::Zero;
        }
        let (mut all_ge, mut all_le, mut hit_pos) = (true, true, false);
        for (i, &v) in e.c.iter().enumerate().take(self.k) {
            if v < 0 {
                all_ge = false;
            }
            if v > 0 {
                all_le = false;
                if (self.pos_mask >> i) & 1 != 0 {
                    hit_pos = true;
                }
            }
        }
        if all_ge {
            if hit_pos
                || self
                    .ineqs
                    .iter()
                    .any(|&(u, st)| st && self.dominated_by_one(&e, &u, true) == Some(true))
            {
                return Sign::Pos;
            }
            return Sign::NonNeg;
        }
        if all_le {
            let neg_hit = (0..self.k).any(|i| e.c[i] < 0 && ((self.pos_mask >> i) & 1 != 0));
            if neg_hit
                || e.neg(self.k).is_some_and(|ne| {
                    self.ineqs
                        .iter()
                        .any(|&(u, st)| st && self.dominated_by_one(&ne, &u, true) == Some(true))
                })
            {
                return Sign::Neg;
            }
            return Sign::NonPos;
        }
        let (mut best_ge, mut best_le) = (false, false);
        let neg_e = e.neg(self.k);
        for &(u, st) in &self.ineqs {
            if let Some(strict) = self.dominated_by_one(&e, &u, st) {
                if strict {
                    return Sign::Pos;
                }
                best_ge = true;
            }
            if let Some(ref ne) = neg_e {
                if let Some(strict) = self.dominated_by_one(ne, &u, st) {
                    if strict {
                        return Sign::Neg;
                    }
                    best_le = true;
                }
            }
        }
        match (best_ge, best_le) {
            (true, true) => Sign::Zero,
            (true, false) => Sign::NonNeg,
            (false, true) => Sign::NonPos,
            (false, false) => Sign::Unknown,
        }
    }

    #[inline]
    fn expr_to_i128(&self, e: &LinExpr) -> [i128; MAX_CORE_VARS] {
        let mut buf = [0i128; MAX_CORE_VARS];
        for i in 0..self.k {
            buf[i] = i128::from(e.c[i]);
        }
        buf
    }

    /// Synchronize and borrow the coherent incremental `MixedCone` (building or incrementally
    /// advancing only new tail inequalities — never rebuilding from scratch on unchanged/appended cones).
    fn with_mixed_cone<R>(&self, f: impl FnOnce(&MixedCone) -> R) -> R {
        let mut slot = self.mixed_cache.borrow_mut();
        let needs_rebuild = match slot.as_mut() {
            Some(c)
                if c.zero_mask == self.zero_mask
                    && (c.pos_mask & !self.pos_mask) == 0
                    && self.ineqs.len() >= c.ineqs.len()
                    && self.ineqs[..c.ineqs.len()] == c.ineqs[..] =>
            {
                let added_pos = self.pos_mask & !c.pos_mask;
                for i in 0..self.k {
                    if (added_pos >> i) & 1 != 0 {
                        let mut u = [0i128; MAX_CORE_VARS];
                        u[i] = 1;
                        c.cone.cut_in_place(&u[..self.k], true);
                    }
                }
                c.pos_mask = self.pos_mask;
                for &(u, st) in &self.ineqs[c.ineqs.len()..] {
                    let r = self.expr_to_i128(&u);
                    c.cone.cut_in_place(&r[..self.k], st);
                    c.ineqs.push((u, st));
                }
                false
            }
            _ => true,
        };
        if needs_rebuild {
            let mut mc = MixedCone::nonneg_orthant(
                self.k,
                u64::from(self.zero_mask),
                u64::from(self.pos_mask),
            );
            for &(u, st) in &self.ineqs {
                let r = self.expr_to_i128(&u);
                if !mc.cut_in_place(&r[..self.k], st) {
                    break;
                }
            }
            *slot = Some(CachedMixedCone {
                zero_mask: self.zero_mask,
                pos_mask: self.pos_mask,
                ineqs: self.ineqs.clone(),
                cone: mc,
            });
        }
        f(&slot.as_ref().unwrap().cone)
    }

    /// Exact closed/mixed-face inclusion check `M(self) ⊆ target` via `MixedCone` mapped rays
    /// (`O(|R| * k)` in `i128`, zero `canonical_extreme_rays`).
    pub fn linear_image_enters_cone(&self, core_map: &[LinExpr], target: &Cone) -> Option<bool> {
        let k = target.k;
        if self.k != k || core_map.len() < k {
            return None;
        }
        let mat_rows: SmallVec<[[i128; MAX_CORE_VARS]; MAX_CORE_VARS]> = core_map
            .iter()
            .take(k)
            .map(|e| self.expr_to_i128(e))
            .collect();
        let mat_refs: SmallVec<[&[i128]; MAX_CORE_VARS]> =
            mat_rows.iter().map(|r| &r[..k]).collect();
        let h_rows: SmallVec<[[i128; MAX_CORE_VARS]; MAX_INEQS]> = target
            .ineqs
            .iter()
            .map(|&(e, _)| self.expr_to_i128(&e))
            .collect();
        let h_refs: SmallVec<[(&[i128], bool); MAX_INEQS]> = h_rows
            .iter()
            .zip(&target.ineqs)
            .map(|(r, &(_, st))| (&r[..k], st))
            .collect();
        self.with_mixed_cone(|mc| {
            mc.linear_image_satisfies_hrep_closed(
                &mat_refs,
                u64::from(target.zero_mask),
                u64::from(target.pos_mask),
                &h_refs,
            )
        })
    }

    pub fn classify_sign(&self, raw_e: &LinExpr) -> Sign {
        let fast = self.classify_sign_fast(raw_e);
        if matches!(fast, Sign::Zero | Sign::Pos | Sign::Neg)
            || self.ineqs.len() < 2
            || !consume_work(1)
        {
            return fast;
        }
        let e = raw_e.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        let expr_i128 = self.expr_to_i128(&e);
        match self.with_mixed_cone(|mc| {
            if mc.is_feasible() {
                mc.classify_sign(&expr_i128[..self.k])
            } else {
                MixedSign::Zero
            }
        }) {
            MixedSign::Zero => Sign::Zero,
            MixedSign::Pos => Sign::Pos,
            MixedSign::NonNeg => Sign::NonNeg,
            MixedSign::Neg => Sign::Neg,
            MixedSign::NonPos => Sign::NonPos,
            MixedSign::Unknown => Sign::Unknown,
        }
    }

    pub fn is_feasible(&self) -> Feas {
        if (self.zero_mask & self.pos_mask) != 0 {
            return Feas::Unsat;
        }
        if self.ineqs.is_empty() {
            return Feas::Sat;
        }
        if !consume_work(1) {
            return Feas::Unknown;
        }
        if self.with_mixed_cone(MixedCone::is_feasible) {
            Feas::Sat
        } else {
            Feas::Unsat
        }
    }

    pub fn with_eq_zero(&self, raw_e: LinExpr) -> Option<Self> {
        let e = raw_e.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Some(self.clone());
        }
        if matches!(self.classify_sign(&e), Sign::Pos | Sign::Neg) {
            return None;
        }
        self.with_eq_zero_known_sat(e, true)
    }

    fn with_eq_zero_known_sat(&self, raw_e: LinExpr, check_feas: bool) -> Option<Self> {
        let e = raw_e.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Some(self.clone());
        }
        let all_ge = e.c[..self.k].iter().all(|&v| v >= 0);
        let all_le = e.c[..self.k].iter().all(|&v| v <= 0);
        if all_ge || all_le {
            let mut next = self.clone();
            for (i, &v) in e.c.iter().enumerate().take(self.k) {
                if v != 0 {
                    if (next.pos_mask >> i) & 1 != 0 {
                        return None;
                    }
                    next.zero_mask |= 1 << i;
                }
            }
            if !next.ineqs.is_empty() {
                let mut new_ineqs = SmallVec::new();
                for (u, st) in next.ineqs.iter().copied() {
                    let u2 = u.mask_zeros(next.zero_mask, next.k).normalize(next.k);
                    if u2.is_zero(next.k) {
                        if st {
                            return None;
                        }
                        continue;
                    }
                    new_ineqs.push((u2, st));
                }
                next.ineqs = new_ineqs;
                if check_feas || !next.ineqs.is_empty() {
                    return (next.is_feasible() != Feas::Unsat).then_some(next);
                }
            }
            return Some(next);
        }
        let ne = e.neg(self.k)?;
        let mut next = self.clone();
        if next.ineqs.len() + 2 <= MAX_INEQS {
            next.ineqs.push((e, false));
            next.ineqs.push((ne, false));
            next.has_eq = true;
        }
        if check_feas || self.ineqs.len() == 1 {
            (next.is_feasible() != Feas::Unsat).then_some(next)
        } else {
            Some(next)
        }
    }

    fn push_ineq_known_sat(&self, raw_e: LinExpr, strict: bool, check_feas: bool) -> Option<Self> {
        let e = raw_e.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        let mut next = self.clone();
        if strict {
            let mut pos_idx = None;
            let mut multi = false;
            for (i, &v) in e.c.iter().enumerate().take(self.k) {
                if v > 0 {
                    if pos_idx.is_some() {
                        multi = true;
                        break;
                    }
                    pos_idx = Some(i);
                }
            }
            if !multi {
                if let Some(pi) = pos_idx {
                    if (next.zero_mask >> pi) & 1 != 0 {
                        return None;
                    }
                    next.pos_mask |= 1 << pi;
                    if e.c[..self.k]
                        .iter()
                        .enumerate()
                        .all(|(j, &v)| j == pi || v == 0)
                    {
                        return if check_feas || self.ineqs.len() == 1 {
                            (next.is_feasible() != Feas::Unsat).then_some(next)
                        } else {
                            Some(next)
                        };
                    }
                }
            }
        }
        if next.ineqs.len() < MAX_INEQS {
            next.ineqs.push((e, strict));
        }
        if check_feas || self.ineqs.len() == 1 {
            (next.is_feasible() != Feas::Unsat).then_some(next)
        } else {
            Some(next)
        }
    }

    pub fn exprs_equal(&self, a: &LinExpr, b: &LinExpr) -> bool {
        let Some(d) = a.sub(b, self.k) else {
            return false;
        };
        let dm = d.mask_zeros(self.zero_mask, self.k);
        if dm.is_zero(self.k) {
            return true;
        }
        if !self.has_eq && self.ineqs.iter().filter(|&&(_, st)| !st).count() < 2 {
            return false;
        }
        let fast = self.classify_sign_fast(&dm);
        match fast {
            Sign::Zero => true,
            Sign::Pos | Sign::Neg => false,
            Sign::NonNeg | Sign::NonPos | Sign::Unknown => {
                if self.ineqs.len() < 2 {
                    return false;
                }
                matches!(self.classify_sign(&dm), Sign::Zero)
            }
        }
    }

    pub fn states_equal_masked(&self, a: &[LinExpr], b: &[LinExpr], ignore_mask: u8) -> bool {
        (0..self.k).all(|i| ((ignore_mask >> i) & 1 != 0) || self.exprs_equal(&a[i], &b[i]))
    }
}

#[cfg(test)]
#[path = "cone_algebra_tests.rs"]
mod tests;
