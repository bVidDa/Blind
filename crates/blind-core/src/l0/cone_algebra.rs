use std::cell::{Cell, RefCell};

use blind_bigint::Nat;
use blind_cone::mixed::{MixedCone, MixedSign};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;

pub(super) const MAX_CORE_VARS: usize = 8;
pub(super) const MAX_INEQS: usize = 24;

/// Homogeneous linear form `sum_{i=0..k} c[i] * x_i` over initial core coordinates (`i64`, zero floats).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LinExpr {
    pub c: [i64; MAX_CORE_VARS],
}

impl LinExpr {
    pub const ZERO: Self = Self {
        c: [0; MAX_CORE_VARS],
    };

    #[inline]
    pub fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_CORE_VARS];
        c[i] = 1;
        Self { c }
    }

    #[inline]
    pub fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    #[inline]
    pub fn mask_zeros(mut self, zero_mask: u8, k: usize) -> Self {
        for (i, slot) in self.c.iter_mut().enumerate().take(k) {
            if (zero_mask >> i) & 1 != 0 {
                *slot = 0;
            }
        }
        self
    }

    pub fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_add(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_sub(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn neg(&self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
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
        let gi = g as i64;
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i] / gi;
        }
        Self { c: out }
    }

    /// Compose `self(state)`: substitute `x_i -> state[i]`.
    pub fn compose(&self, state: &[LinExpr], k: usize) -> Option<Self> {
        let mut acc = [0i64; MAX_CORE_VARS];
        for (i, st) in state.iter().enumerate().take(k) {
            let coef = self.c[i];
            if coef == 0 {
                continue;
            }
            for (slot, &sv) in acc[..k].iter_mut().zip(&st.c[..k]) {
                if sv != 0 {
                    *slot = slot.checked_add(coef.checked_mul(sv)?)?;
                }
            }
        }
        Some(Self { c: acc })
    }

    /// Evaluate exact sign of `self(x)` on a concrete `Nat` core vector: `(-1, 0, +1)` + `|val|`.
    pub fn eval_nat_sign(&self, x: &[Nat]) -> (i8, Nat) {
        let (mut pos, mut neg) = (Nat::ZERO, Nat::ZERO);
        for (&coef, val) in self.c.iter().zip(x) {
            if coef == 0 || val.is_zero() {
                continue;
            }
            let term = val.mul_ref(&Nat::from_u64(coef.unsigned_abs()));
            if coef > 0 {
                pos = pos.add_ref(&term);
            } else {
                neg = neg.add_ref(&term);
            }
        }
        if pos > neg {
            (1, pos.sub_checked(&neg).unwrap())
        } else if neg > pos {
            (-1, neg.sub_checked(&pos).unwrap())
        } else {
            (0, Nat::ZERO)
        }
    }

    pub fn eval_nat_nonneg(&self, x: &[Nat]) -> Option<Nat> {
        let (s, mag) = self.eval_nat_sign(x);
        (s >= 0).then_some(mag)
    }
}

#[inline]
pub(super) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Sign {
    Zero,
    Pos,
    NonNeg,
    Neg,
    NonPos,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Feas {
    Sat,
    Unsat,
    Unknown,
}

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

thread_local! {
    static FM_BUDGET: Cell<u32> = const { Cell::new(u32::MAX) };
}

pub(super) fn swap_work_budget(new_budget: u32) -> u32 {
    FM_BUDGET.with(|b| b.replace(new_budget))
}

pub(super) fn work_budget_exhausted() -> bool {
    FM_BUDGET.with(|b| b.get() == 0)
}

#[inline]
pub(super) fn consume_work(cost: u32) -> bool {
    FM_BUDGET.with(|b| {
        let rem = b.get();
        if rem == 0 {
            false
        } else {
            if rem != u32::MAX {
                b.set(rem.saturating_sub(cost));
            }
            true
        }
    })
}

pub(super) struct PassOut {
    pub cone: Cone,
    pub core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    pub sinks: Vec<LinExpr>,
}

fn add_amt_to_targets(
    op: &CompactOp,
    amt: &LinExpr,
    k: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    core: &mut [LinExpr],
    sinks: &mut [LinExpr],
) -> Option<()> {
    for &t in op.target_slice() {
        if let Some(ct) = core_idx[t as usize] {
            core[ct] = core[ct].add(amt, k)?;
        } else if let Some(st) = sink_idx[t as usize] {
            sinks[st] = sinks[st].add(amt, k)?;
        }
    }
    Some(())
}

/// Symbolically execute `ops` for one pass from `(cone, core, sinks)`, branching on undecided guards/deltas.
#[allow(clippy::too_many_arguments)]
pub(super) fn step_symbolic_ops(
    ops: &[CompactOp],
    pc: usize,
    guard_start: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: Cone,
    mut core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    mut sinks: Vec<LinExpr>,
    out: &mut Vec<PassOut>,
    max_leaves: usize,
) -> Option<()> {
    if out.len() >= max_leaves || work_budget_exhausted() {
        return None;
    }
    let k = cone.k;
    for i in pc..ops.len() {
        let op = ops[i];
        let gs = if i == pc { guard_start } else { 0 };
        let mut op_dead = false;
        for (g_idx, &g) in op.guard_slice().iter().enumerate().skip(gs) {
            let ci = core_idx[g as usize]?;
            match cone.classify_sign(&core[ci]) {
                Sign::Zero => {
                    op_dead = true;
                    break;
                }
                Sign::Pos => {}
                Sign::NonNeg | Sign::Unknown => {
                    if cone.ineqs.len() >= MAX_INEQS || work_budget_exhausted() {
                        return None;
                    }
                    if let Some(c0) = cone.with_eq_zero_known_sat(core[ci], false) {
                        step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
                            core_idx,
                            sink_idx,
                            c0,
                            core.clone(),
                            sinks.clone(),
                            out,
                            max_leaves,
                        )?;
                    }
                    let Some(c1) = cone.push_ineq_known_sat(core[ci], true, false) else {
                        return Some(());
                    };
                    return step_symbolic_ops(
                        ops,
                        i,
                        g_idx + 1,
                        core_idx,
                        sink_idx,
                        c1,
                        core,
                        sinks,
                        out,
                        max_leaves,
                    );
                }
                Sign::Neg | Sign::NonPos => return None,
            }
        }
        if op_dead {
            continue;
        }
        if !op.is_delta() {
            let s0 = core_idx[op.sources[0] as usize]?;
            let amt = core[s0];
            core[s0] = LinExpr::ZERO;
            add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
        } else {
            let s0 = core_idx[op.sources[0] as usize]?;
            let s1 = core_idx[op.sources[1] as usize]?;
            let diff = core[s1].sub(&core[s0], k)?;
            match cone.classify_sign(&diff) {
                Sign::Zero | Sign::Pos | Sign::NonNeg => {
                    let amt = core[s0];
                    core[s0] = LinExpr::ZERO;
                    core[s1] = diff;
                    add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                }
                Sign::Neg | Sign::NonPos => {
                    let amt = core[s1];
                    core[s1] = LinExpr::ZERO;
                    core[s0] = diff.neg(k)?;
                    add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                }
                Sign::Unknown => {
                    if cone.ineqs.len() >= MAX_INEQS || work_budget_exhausted() {
                        return None;
                    }
                    if let Some(ca) = cone.push_ineq_known_sat(diff, false, false) {
                        let (mut c_a, mut s_a) = (core.clone(), sinks.clone());
                        let amt = c_a[s0];
                        c_a[s0] = LinExpr::ZERO;
                        c_a[s1] = diff;
                        add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut c_a, &mut s_a)?;
                        step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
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
                    if let Some(cb) = cone.push_ineq_known_sat(nd, true, false) {
                        let amt = core[s1];
                        core[s1] = LinExpr::ZERO;
                        core[s0] = nd;
                        add_amt_to_targets(
                            &op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks,
                        )?;
                        return step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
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
    }
    if out.len() >= max_leaves || !consume_work(1) {
        return None;
    }
    out.push(PassOut { cone, core, sinks });
    Some(())
}

pub(super) fn split_core_and_sinks(
    ops: &[CompactOp],
    width: usize,
) -> (SmallVec<[usize; MAX_CORE_VARS]>, Vec<usize>, u8) {
    let mut is_src = vec![false; width];
    let mut is_guard = vec![false; width];
    let mut is_written = vec![false; width];
    for op in ops {
        for &v in op.src_slice() {
            is_src[v as usize] = true;
        }
        for &g in op.guard_slice() {
            is_guard[g as usize] = true;
        }
        for &t in op.target_slice() {
            is_written[t as usize] = true;
        }
    }
    let (mut core, mut sinks, mut never_src_mask) = (SmallVec::new(), Vec::new(), 0u8);
    for v in 0..width {
        if is_src[v] || is_guard[v] {
            if !is_src[v] && core.len() < MAX_CORE_VARS {
                never_src_mask |= 1 << core.len();
            }
            core.push(v);
        } else if is_written[v] {
            sinks.push(v);
        }
    }
    (core, sinks, never_src_mask)
}

pub(super) fn build_full_nat_matrix(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_out: &[LinExpr],
    sink_out: &[LinExpr],
) -> Option<NatMatrix> {
    let k = core_vars.len();
    let mut data = vec![Nat::ZERO; width * width];
    let mut is_core = vec![false; width];
    for &gv in core_vars {
        is_core[gv] = true;
    }
    for (ci, &gv) in core_vars.iter().enumerate() {
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = core_out[ci].c[cj];
            if coef < 0 {
                return None;
            }
            if coef > 0 {
                data[gv * width + cv] = Nat::from_u64(coef as u64);
            }
        }
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        data[sv * width + sv] = Nat::ONE;
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = sink_out[si].c[cj];
            if coef < 0 {
                return None;
            }
            if coef > 0 {
                data[sv * width + cv] = Nat::from_u64(coef as u64);
            }
        }
    }
    for v in 0..width {
        if !is_core[v] && !sink_vars.contains(&v) {
            data[v * width + v] = Nat::ONE;
        }
    }
    Some(NatMatrix::from_dense(width, width, data))
}

#[cfg(test)]
#[path = "cone_algebra_tests.rs"]
mod tests;
