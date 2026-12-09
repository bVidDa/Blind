use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;

use crate::l0::poly_roots::{earliest_zero, same_sign_horizon, sign_of};
use crate::literal::{check_state_budget, step_ops_nat, try_step_burst_u128};
use crate::types::{EvalError, EvalResult, StopResult};

/// Exact polynomial in Newton basis `sum_{i=0..=deg} c[i] * C(k, i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewtonPoly {
    pub c: Vec<SignedInt>,
}

impl NewtonPoly {
    #[must_use]
    pub fn zero(deg: usize) -> Self {
        Self { c: vec![SignedInt::ZERO; deg + 1] }
    }
    #[must_use]
    pub fn eval(&self, k: &Nat) -> SignedInt {
        SignedInt::eval_newton(&self.c, k)
    }
    /// Shift `P(k) -> P(k + 1)` in Newton basis: `c'_i = c_i + c_{i+1}`.
    #[must_use]
    pub fn shift_one(&self) -> Self {
        let mut out = self.c.clone();
        for i in 0..out.len().saturating_sub(1) {
            out[i] = out[i].add_ref(&self.c[i + 1]);
        }
        Self { c: out }
    }
    fn combine(&self, rhs: &Self, add: bool) -> Self {
        let len = self.c.len().max(rhs.c.len());
        let c = (0..len)
            .map(|i| {
                let a = self.c.get(i).unwrap_or(&SignedInt::ZERO);
                let b = rhs.c.get(i).unwrap_or(&SignedInt::ZERO);
                if add { a.add_ref(b) } else { a.sub_ref(b) }
            })
            .collect();
        Self { c }
    }
    #[must_use]
    pub fn add_ref(&self, rhs: &Self) -> Self { self.combine(rhs, true) }
    #[must_use]
    pub fn sub_ref(&self, rhs: &Self) -> Self { self.combine(rhs, false) }
    #[must_use]
    pub fn is_identically_zero(&self) -> bool { self.c.iter().all(SignedInt::is_zero) }
    #[must_use]
    pub fn delta(&self) -> Self {
        if self.c.len() <= 1 { Self::zero(0) } else { Self { c: self.c[1..].to_vec() } }
    }
    /// Sound upper horizon `Some(k_max)` (or `None` meaning infinite) where `self.eval(k)`
    /// keeps the exact same sign (`>0`, `==0`, `<0`) as `self.eval(0)` for all `k in 0..=k_max`.
    #[must_use]
    pub fn same_sign_horizon(&self, cap: &Nat) -> Option<Nat> { same_sign_horizon(self, cap) }
    /// Find earliest integer `k in 0..=limit` where `P(k) == 0`, if guaranteed same-sign before zero.
    #[must_use]
    pub fn earliest_zero(&self, limit: &Nat) -> Option<Nat> { earliest_zero(self, limit) }
}

fn bisect_last_fn<F: Fn(&Nat) -> bool>(cap: &Nat, pred: F) -> Nat {
    if !pred(&Nat::ZERO) {
        return Nat::ZERO;
    }
    let (mut lo, mut hi, mut probe) = (Nat::ZERO, cap.clone(), Nat::ONE);
    while &probe <= cap {
        if pred(&probe) {
            lo = probe.clone();
            if &probe == cap {
                return cap.clone();
            }
            probe = probe.mul_ref(&Nat::from_u64(2)).min_ref(cap).clone();
        } else {
            hi = probe;
            break;
        }
    }
    while lo.add_u64(1) < hi {
        let mid = lo.add_ref(&hi).div_rem_u64(2).0;
        if pred(&mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn eval_res(values: Vec<Nat>, steps: Nat, first_zero: StopResult, terminated: bool) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    }
}

struct DynCtx<'a> {
    ops: &'a [CompactOp],
    stop_variable: Option<usize>,
    budget: &'a BitBudget,
}

struct DynCursor {
    state: Vec<Nat>,
    done: Nat,
    rem: Nat,
}

impl DynCursor {
    fn step_one(&mut self, ctx: &DynCtx<'_>) -> Result<Option<EvalResult>, EvalError> {
        step_ops_nat(ctx.ops, &mut self.state);
        check_state_budget(&self.state, ctx.budget)?;
        self.done = self.done.add_u64(1);
        self.rem = self.rem.sub_u64_checked(1).unwrap();
        Ok(self.check_stop(ctx))
    }

    fn check_stop(&self, ctx: &DynCtx<'_>) -> Option<EvalResult> {
        ctx.stop_variable
            .filter(|&sv| self.state[sv].is_zero())
            .map(|_| {
                eval_res(
                    self.state.clone(),
                    self.done.clone(),
                    StopResult::Found(self.done.clone()),
                    true,
                )
            })
    }

    fn extend_samples<F>(
        &mut self,
        ctx: &DynCtx<'_>,
        samples: &mut Vec<Vec<Nat>>,
        target_len: usize,
        pred_dormant: &mut F,
    ) -> Result<Option<DynamicLeapOutcome>, EvalError>
    where
        F: FnMut(&[Nat]) -> bool,
    {
        while samples.len() < target_len && !self.rem.is_zero() {
            if let Some(res) = self.step_one(ctx)? {
                return Ok(Some(DynamicLeapOutcome::Terminated(res)));
            }
            if pred_dormant(&self.state) {
                return Ok(Some(DynamicLeapOutcome::Dormant));
            }
            samples.push(self.state.clone());
        }
        Ok(None)
    }
}

pub(crate) enum DynamicLeapOutcome {
    Terminated(EvalResult),
    Jumped,
    Dormant,
    NoFit,
}

pub(crate) fn try_dynamic_leap_phase<F>(
    ops: &[CompactOp],
    state: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    mut pred_dormant: F,
) -> Result<DynamicLeapOutcome, EvalError>
where
    F: FnMut(&[Nat]) -> bool,
{
    let ctx = DynCtx {
        ops,
        stop_variable,
        budget,
    };
    let mut cur = DynCursor {
        state: core::mem::take(state),
        done: core::mem::take(done),
        rem: core::mem::take(rem),
    };
    let mut samples = Vec::with_capacity(13);
    samples.push(cur.state.clone());
    let mut outcome = DynamicLeapOutcome::NoFit;
    let mut proven_never = false;

    'search: for &(period, max_deg) in &[(1usize, 4usize), (2, 3), (3, 3)] {
        for deg in 1..=max_deg {
            let needed = period * (deg + 1) + 1;
            if let Some(exit) = cur.extend_samples(&ctx, &mut samples, needed, &mut pred_dormant)? {
                if matches!(exit, DynamicLeapOutcome::Terminated(_)) {
                    return Ok(exit);
                }
                outcome = exit;
                break 'search;
            }
            if samples.len() < needed {
                break 'search;
            }
            let offset = samples.len() - needed;
            if let Some(pn) =
                try_jump_newton_period(&ctx, &samples[offset..], period, deg, &mut cur)?
            {
                (outcome, proven_never) = (DynamicLeapOutcome::Jumped, pn);
                break 'search;
            }
            if (period == 1 || period == 2)
                && deg == 1
                && try_jump_geo_affine(
                    &ctx,
                    &samples[offset..],
                    period,
                    &mut cur,
                    &mut proven_never,
                )?
            {
                outcome = DynamicLeapOutcome::Jumped;
                break 'search;
            }
        }
    }

    if matches!(outcome, DynamicLeapOutcome::Jumped) {
        if let Some(res) = cur.check_stop(&ctx) {
            return Ok(DynamicLeapOutcome::Terminated(res));
        }
        if stop_variable.is_some() && proven_never && cur.rem.is_zero() {
            return Ok(DynamicLeapOutcome::Terminated(eval_res(
                cur.state,
                cur.done,
                StopResult::Never,
                false,
            )));
        }
    }
    (*state, *done, *rem) = (cur.state, cur.done, cur.rem);
    Ok(outcome)
}

/// Dynamic finite-difference inductive accelerator for any flat L0 component.
pub fn eval_l0_dynamic(
    ops: &[CompactOp],
    _width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let ctx = DynCtx {
        ops,
        stop_variable,
        budget,
    };
    let mut cur = DynCursor {
        state: initial.to_vec(),
        done: Nat::ZERO,
        rem: steps.clone(),
    };
    let (mut stalled_iters, mut need_burst) = (0u32, false);

    while !cur.rem.is_zero() {
        let lit_steps = if need_burst {
            need_burst = false;
            let burst = 16u64 << stalled_iters.min(5).saturating_sub(1);
            Some(burst.min(cur.rem.to_u64().unwrap_or(burst)))
        } else {
            cur.rem.to_u64().filter(|&t| t < 8)
        };
        if let Some(count) = lit_steps {
            let (taken, hit_stop) =
                try_step_burst_u128(ops, &mut cur.state, count, stop_variable, budget);
            if taken > 0 {
                cur.done = cur.done.add_u64(taken);
                cur.rem = cur.rem.sub_u64_checked(taken).unwrap();
                if hit_stop {
                    return Ok(cur.check_stop(&ctx).unwrap());
                }
            }
            for _ in 0..(count - taken) {
                if cur.rem.is_zero() {
                    break;
                }
                if let Some(res) = cur.step_one(&ctx)? {
                    return Ok(res);
                }
            }
            continue;
        }
        match try_dynamic_leap_phase(
            ops,
            &mut cur.state,
            &mut cur.done,
            &mut cur.rem,
            stop_variable,
            budget,
            |_| false,
        )? {
            DynamicLeapOutcome::Terminated(res) => return Ok(res),
            DynamicLeapOutcome::Jumped | DynamicLeapOutcome::Dormant => stalled_iters = 0,
            DynamicLeapOutcome::NoFit => {
                stalled_iters = stalled_iters.saturating_add(1);
                need_burst = true;
            }
        }
    }

    let fz = if stop_variable.is_some() {
        StopResult::UpTo(cur.done.clone())
    } else {
        StopResult::Never
    };
    Ok(eval_res(cur.state, cur.done, fz, false))
}

fn try_jump_newton_period(
    ctx: &DynCtx<'_>,
    samples: &[Vec<Nat>],
    period: usize,
    deg: usize,
    cur: &mut DynCursor,
) -> Result<Option<bool>, EvalError> {
    let width = cur.state.len();
    let Some(polys) = fit_newton_strided(samples, width, deg, period) else {
        return Ok(None);
    };
    let m_cycles = (deg + 1) as u64;
    let (rem_cycles, _) = cur.rem.div_rem_u64(period as u64);
    let mut sym = polys.clone();
    let mut k_safe = rem_cycles.add_u64(m_cycles);
    let mut valid_forever = true;
    let mut sub_phases = Vec::with_capacity(period);
    for _ in 0..period {
        sub_phases.push(sym.clone());
        if !step_symbolic_pass(ctx.ops, &mut sym, &(), &mut k_safe, &mut valid_forever) {
            return Ok(None);
        }
    }
    if !polys
        .iter()
        .zip(sym.iter())
        .all(|(b, a)| &b.shift_one() == a)
    {
        return Ok(None);
    }
    let Some((actual_jump_cycles, sv_never)) = resolve_jump_cycles(
        &sub_phases,
        &(),
        &k_safe,
        valid_forever,
        m_cycles,
        &rem_cycles,
        ctx.stop_variable,
    ) else {
        return Ok(None);
    };

    let target_k = actual_jump_cycles.add_u64(m_cycles);
    let mut next_state = Vec::with_capacity(width);
    for p in &polys {
        let nat = p
            .eval(&target_k)
            .to_nat()
            .expect("verified polynomial state nonnegative");
        ctx.budget.check_value_bits(nat.bit_len())?;
        next_state.push(nat);
    }
    let jump_steps = actual_jump_cycles.mul_ref(&Nat::from_u64(period as u64));
    cur.state = next_state;
    cur.done = cur.done.add_ref(&jump_steps);
    cur.rem = cur.rem.sub_checked(&jump_steps).unwrap();

    if sv_never && ctx.stop_variable.is_some() {
        while !cur.rem.is_zero() {
            cur.step_one(ctx)?;
        }
        return Ok(Some(true));
    }
    Ok(Some(false))
}

/// Fit Newton polynomials of exact degree `deg` from `deg + 2` consecutive samples; returns `Some` iff
/// `(deg + 1)`-th forward difference vanishes identically across all coordinates.
pub fn fit_newton_if_exact(
    samples: &[Vec<Nat>],
    width: usize,
    deg: usize,
) -> Option<Vec<NewtonPoly>> {
    fit_newton_strided(samples, width, deg, 1)
}

#[inline]
fn nat_low_u64(n: &Nat) -> u64 {
    match n {
        Nat::Small(v) => *v,
        Nat::Big(b) => b.iter_u64_digits().next().unwrap_or(0),
    }
}

/// Zero-alloc mod-2^64 forward-difference pre-filter rejecting non-polynomials in ~2ns.
#[inline]
fn passes_newton_mod64(samples: &[Vec<Nat>], width: usize, deg: usize, stride: usize) -> bool {
    let n_pts = deg + 2;
    if deg == 1 {
        let (s0, s1, s2) = (&samples[0], &samples[stride], &samples[2 * stride]);
        return (0..width).all(|v| {
            nat_low_u64(&s0[v]).wrapping_add(nat_low_u64(&s2[v]))
                == nat_low_u64(&s1[v]).wrapping_shl(1)
        });
    }
    if deg == 2 {
        let (s0, s1, s2, s3) = (
            &samples[0],
            &samples[stride],
            &samples[2 * stride],
            &samples[3 * stride],
        );
        return (0..width).all(|v| {
            nat_low_u64(&s0[v]).wrapping_add(nat_low_u64(&s2[v]).wrapping_mul(3))
                == nat_low_u64(&s3[v]).wrapping_add(nat_low_u64(&s1[v]).wrapping_mul(3))
        });
    }
    if n_pts > 8 {
        return true;
    }
    (0..width).all(|v| {
        let mut row = [0u64; 8];
        for (i, slot) in row.iter_mut().enumerate().take(n_pts) {
            *slot = nat_low_u64(&samples[i * stride][v]);
        }
        for len in (2..=n_pts).rev() {
            for i in 0..len - 1 {
                row[i] = row[i + 1].wrapping_sub(row[i]);
            }
        }
        row[0] == 0
    })
}

pub(crate) fn fit_newton_strided(
    samples: &[Vec<Nat>],
    width: usize,
    deg: usize,
    stride: usize,
) -> Option<Vec<NewtonPoly>> {
    debug_assert_eq!(samples.len(), stride * (deg + 1) + 1);
    if !passes_newton_mod64(samples, width, deg, stride) {
        return None;
    }
    let n_pts = deg + 2;
    let mut polys = vec![NewtonPoly::zero(deg); width];
    let mut row_buf: Vec<SignedInt> = Vec::with_capacity(n_pts);
    for (v, poly) in polys.iter_mut().enumerate() {
        row_buf.clear();
        row_buf.extend((0..n_pts).map(|i| SignedInt::from_nat(&samples[i * stride][v])));
        poly.c[0] = row_buf[0].clone();
        for (order, slot) in poly.c.iter_mut().enumerate().skip(1) {
            for i in 0..n_pts - order {
                row_buf[i] = row_buf[i + 1].sub_ref(&row_buf[i]);
            }
            *slot = row_buf[0].clone();
        }
        if row_buf[1] != row_buf[0] {
            return None;
        }
    }
    Some(polys)
}

pub(crate) trait SymVal: Clone {
    type Ctx;
    fn zero_like(&self) -> Self;
    fn add_val(&self, rhs: &Self) -> Self;
    fn sub_val(&self, rhs: &Self) -> Self;
    fn val_at_zero(&self) -> SignedInt;
    fn sign_horizon(&self, ctx: &Self::Ctx, cap: &Nat) -> Option<Nat>;
}

impl SymVal for NewtonPoly {
    type Ctx = ();
    fn zero_like(&self) -> Self {
        Self::zero(self.c.len() - 1)
    }
    fn add_val(&self, rhs: &Self) -> Self {
        self.add_ref(rhs)
    }
    fn sub_val(&self, rhs: &Self) -> Self {
        self.sub_ref(rhs)
    }
    fn val_at_zero(&self) -> SignedInt {
        self.c[0].clone()
    }
    fn sign_horizon(&self, _ctx: &(), cap: &Nat) -> Option<Nat> {
        self.same_sign_horizon(cap)
    }
}

pub(crate) fn step_symbolic_pass<T: SymVal>(
    ops: &[CompactOp],
    cur: &mut [T],
    ctx: &T::Ctx,
    k_safe: &mut Nat,
    valid_forever: &mut bool,
) -> bool {
    for op in ops {
        let mut any_guard_always_zero = false;
        for &g in op.guard_slice() {
            let v0 = cur[g as usize].val_at_zero();
            if v0.is_negative() {
                return false;
            }
            if let Some(h) = cur[g as usize].sign_horizon(ctx, k_safe) {
                *valid_forever = false;
                *k_safe = k_safe.min_ref(&h).clone();
            }
            if v0.is_zero() {
                any_guard_always_zero = true;
            }
        }
        if any_guard_always_zero {
            continue;
        }
        let amt = if !op.is_delta() {
            let s = op.sources[0] as usize;
            let amt = cur[s].clone();
            cur[s] = amt.zero_like();
            amt
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let diff = cur[s0].sub_val(&cur[s1]);
            if let Some(h) = diff.sign_horizon(ctx, k_safe) {
                *valid_forever = false;
                *k_safe = k_safe.min_ref(&h).clone();
            }
            let d0 = diff.val_at_zero();
            let min_v = if d0.is_negative() || d0.is_zero() {
                cur[s0].clone()
            } else {
                cur[s1].clone()
            };
            cur[s0] = cur[s0].sub_val(&min_v);
            cur[s1] = cur[s1].sub_val(&min_v);
            min_v
        };
        for &d in op.target_slice() {
            cur[d as usize] = cur[d as usize].add_val(&amt);
        }
    }
    true
}

/// Exact affine-geometric symbolic expression `(r_coeff * r^k + k_coeff * k + const_coeff) / denom`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct GeoExpr {
    r_coeff: SignedInt,
    k_coeff: SignedInt,
    const_coeff: SignedInt,
}

impl SymVal for GeoExpr {
    type Ctx = Nat;
    fn zero_like(&self) -> Self {
        Self::new(SignedInt::ZERO, SignedInt::ZERO, SignedInt::ZERO)
    }
    fn add_val(&self, rhs: &Self) -> Self {
        self.combine(rhs, true)
    }
    fn sub_val(&self, rhs: &Self) -> Self {
        self.combine(rhs, false)
    }
    fn val_at_zero(&self) -> SignedInt {
        self.r_coeff.add_ref(&self.const_coeff)
    }
    fn sign_horizon(&self, r: &Nat, cap: &Nat) -> Option<Nat> {
        self.same_sign_horizon(r, cap)
    }
}

impl GeoExpr {
    fn new(r_coeff: SignedInt, k_coeff: SignedInt, const_coeff: SignedInt) -> Self {
        Self {
            r_coeff,
            k_coeff,
            const_coeff,
        }
    }

    fn combine(&self, rhs: &Self, add: bool) -> Self {
        let op = |a: &SignedInt, b: &SignedInt| if add { a.add_ref(b) } else { a.sub_ref(b) };
        Self::new(
            op(&self.r_coeff, &rhs.r_coeff),
            op(&self.k_coeff, &rhs.k_coeff),
            op(&self.const_coeff, &rhs.const_coeff),
        )
    }

    fn shift_one(&self, r_s: &SignedInt) -> Self {
        Self::new(
            self.r_coeff.mul_ref(r_s),
            self.k_coeff.clone(),
            self.const_coeff.add_ref(&self.k_coeff),
        )
    }

    fn eval_scaled(&self, rk: &Nat, k: &Nat) -> SignedInt {
        let mut acc = self.const_coeff.clone();
        if !self.r_coeff.is_zero() {
            acc = acc.add_ref(&self.r_coeff.mul_ref(&SignedInt::from_nat(rk)));
        }
        if !self.k_coeff.is_zero() {
            acc = acc.add_ref(&self.k_coeff.mul_ref(&SignedInt::from_nat(k)));
        }
        acc
    }

    fn eval_sign_at(&self, r: &Nat, k: &Nat) -> i8 {
        if self.r_coeff.is_zero() {
            return sign_of(&self.eval_scaled(&Nat::ONE, k));
        }
        let max_bits = self
            .k_coeff
            .to_bigint()
            .bits()
            .max(self.const_coeff.to_bigint().bits())
            .max(64);
        if k.to_u64().is_none_or(|ku| ku >= 2 * max_bits + 16) {
            return sign_of(&self.r_coeff);
        }
        match r.pow_nat_budget(k, &BitBudget::unbounded()) {
            Ok(rk) => sign_of(&self.eval_scaled(&rk, k)),
            Err(_) => sign_of(&self.r_coeff),
        }
    }

    fn same_sign_horizon(&self, r: &Nat, cap: &Nat) -> Option<Nat> {
        let v0 = self.val_at_zero();
        if self.r_coeff.is_zero() {
            return NewtonPoly {
                c: vec![v0, self.k_coeff.clone()],
            }
            .same_sign_horizon(cap);
        }

        let d_r = self
            .r_coeff
            .mul_ref(&SignedInt::from_nat(r).sub_ref(&SignedInt::ONE));
        let dr_pos = d_r.is_positive();
        let target_sign = sign_of(&v0);
        let check_mono = |mono_cap: &Nat| -> Option<Nat> {
            (target_sign != 0)
                .then(|| bisect_last_fn(mono_cap, |k| self.eval_sign_at(r, k) == target_sign))
                .or(Some(Nat::ZERO))
        };

        let same_side =
            (dr_pos && !self.k_coeff.is_negative()) || (!dr_pos && !self.k_coeff.is_positive());
        let d0 = d_r.add_ref(&self.k_coeff);
        if same_side || (dr_pos && !d0.is_negative()) || (!dr_pos && !d0.is_positive()) {
            if (dr_pos && target_sign > 0) || (!dr_pos && target_sign < 0) {
                return None;
            }
            return check_mono(cap);
        }
        if target_sign == 0 {
            return Some(Nat::ZERO);
        }
        let (mut pow_r, mut k_turn) = (Nat::ONE, Nat::ZERO);
        while &k_turn < cap {
            let next_pow = pow_r.mul_ref(r);
            let delta = d_r
                .mul_ref(&SignedInt::from_nat(&next_pow))
                .add_ref(&self.k_coeff);
            if (dr_pos && !delta.is_negative()) || (!dr_pos && !delta.is_positive()) {
                break;
            }
            pow_r = next_pow;
            k_turn = k_turn.add_u64(1);
        }
        let mono_cap = k_turn.add_u64(1).min_ref(cap).clone();
        if (dr_pos && target_sign < 0) || (!dr_pos && target_sign > 0) {
            return Some(mono_cap);
        }
        check_mono(&mono_cap)
    }
}

fn exact_nat_diff_ratio_ge2(y0: &Nat, y1: &Nat, y2: &Nat) -> Option<Nat> {
    let (a0, a1, a2) = if y1 > y0 && y2 > y1 {
        (y0, y1, y2)
    } else if y0 > y1 && y1 > y2 {
        (y2, y1, y0)
    } else {
        return None;
    };
    if let (Some(u0), Some(u1), Some(u2)) = (a0.to_u64(), a1.to_u64(), a2.to_u64()) {
        let (d0, d1) = if y1 > y0 {
            (u128::from(u1 - u0), u128::from(u2 - u1))
        } else {
            (u128::from(u2 - u1), u128::from(u1 - u0))
        };
        return (d1 >= d0 * 2 && d1.is_multiple_of(d0)).then(|| Nat::from_u128(d1 / d0));
    }
    let (d0, d1) = if y1 > y0 {
        (y1.sub_checked(y0)?, y2.sub_checked(y1)?)
    } else {
        (y0.sub_checked(y1)?, y1.sub_checked(y2)?)
    };
    if d1.bit_len() <= d0.bit_len() {
        return None;
    }
    let (q, rem) = d1.div_rem(&d0);
    (rem.is_zero() && q >= Nat::from_u64(2)).then_some(q)
}

fn exact_div_si(num: &SignedInt, den: &SignedInt) -> Option<SignedInt> {
    let neg = num.is_negative() ^ den.is_negative();
    let abs = |x: &SignedInt| if x.is_negative() { x.neg_ref() } else { x.clone() }.to_nat();
    let (an, ad) = (abs(num)?, abs(den).filter(|d| !d.is_zero())?);
    let (q, rem) = an.div_rem(&ad);
    rem.is_zero().then(|| {
        let sq = SignedInt::from_nat(&q);
        if neg { sq.neg_ref() } else { sq }
    })
}

fn fit_geo_affine(
    samples: &[Vec<Nat>],
    width: usize,
    period: usize,
) -> Option<(Nat, SignedInt, Vec<GeoExpr>)> {
    let base = samples.len().checked_sub(2 * period + 1)?;
    let sl = [
        &samples[base],
        &samples[base + period],
        &samples[base + 2 * period],
    ];
    let diff = |s: usize, v: usize| {
        SignedInt::from_nat(&sl[s + 1][v]).sub_ref(&SignedInt::from_nat(&sl[s][v]))
    };
    let r = (0..width).find_map(|v| exact_nat_diff_ratio_ge2(&sl[0][v], &sl[1][v], &sl[2][v]))?;
    let denom = SignedInt::from_nat(&r).sub_ref(&SignedInt::ONE);
    let mut exprs = Vec::with_capacity(width);
    for (v, s0) in sl[0].iter().enumerate().take(width) {
        let y0 = SignedInt::from_nat(s0);
        let (d0, d1) = (diff(0, v), diff(1, v));
        let a = exact_div_si(&d1.sub_ref(&d0), &denom)?;
        let k_int = d0.sub_ref(&a);
        exprs.push(GeoExpr::new(
            a.clone(),
            k_int.mul_ref(&denom),
            y0.mul_ref(&denom).sub_ref(&a),
        ));
    }
    Some((r, denom, exprs))
}

fn resolve_jump_cycles<T: SymVal>(
    phases: &[Vec<T>],
    ctx: &T::Ctx,
    k_safe: &Nat,
    valid_forever: bool,
    m_cycles: u64,
    rem_cycles: &Nat,
    stop_variable: Option<usize>,
) -> Option<(Nat, bool)> {
    let valid_up_to = k_safe.add_u64(1);
    let mut sv_never = valid_forever && stop_variable.is_some();
    let mut safe_k = valid_up_to.clone();
    if let Some(sv) = stop_variable {
        for (j, phase) in phases.iter().enumerate() {
            let limit = if j == 0 { &valid_up_to } else { k_safe };
            match phase[sv].sign_horizon(ctx, limit) {
                Some(hp) => {
                    sv_never = false;
                    safe_k = safe_k.min_ref(&hp.add_u64(1)).clone();
                }
                None if !phase[sv].val_at_zero().is_positive() => {
                    return None;
                }
                None => {}
            }
        }
    }
    if safe_k <= Nat::from_u64(m_cycles) {
        return None;
    }
    let actual = safe_k
        .sub_u64_checked(m_cycles)
        .unwrap()
        .min_ref(rem_cycles)
        .clone();
    (!actual.is_zero()).then_some((actual, sv_never))
}

fn try_jump_geo_affine(
    ctx: &DynCtx<'_>,
    samples: &[Vec<Nat>],
    period: usize,
    cur_state: &mut DynCursor,
    proven_never: &mut bool,
) -> Result<bool, EvalError> {
    let Some((r, denom, exprs)) = fit_geo_affine(samples, cur_state.state.len(), period) else {
        return Ok(false);
    };
    let m = 2u64;
    let (rem_cycles, _) = cur_state.rem.div_rem_u64(period as u64);
    if rem_cycles.is_zero() {
        return Ok(false);
    }
    let mut cur = exprs.clone();
    let mut k_safe = rem_cycles.add_u64(m);
    let mut valid_forever = true;
    let mut sub_phases = Vec::with_capacity(period);
    for _ in 0..period {
        sub_phases.push(cur.clone());
        if !step_symbolic_pass(ctx.ops, &mut cur, &r, &mut k_safe, &mut valid_forever) {
            return Ok(false);
        }
    }
    let r_s = SignedInt::from_nat(&r);
    if !exprs
        .iter()
        .zip(cur.iter())
        .all(|(b, a)| &b.shift_one(&r_s) == a)
    {
        return Ok(false);
    }
    let Some((actual_jump, sv_never)) = resolve_jump_cycles(
        &sub_phases,
        &r,
        &k_safe,
        valid_forever,
        m,
        &rem_cycles,
        ctx.stop_variable,
    ) else {
        return Ok(false);
    };

    let has_geo_var = exprs.iter().any(|e| !e.r_coeff.is_zero());
    let bit_cap = ctx
        .budget
        .max_value_bits
        .unwrap_or(1 << 20)
        .saturating_add(128);
    let capped_jump = if has_geo_var {
        Nat::from_u64(bit_cap).min_ref(&actual_jump).clone()
    } else {
        actual_jump.clone()
    };
    let mut padded = *ctx.budget;
    padded.max_value_bits = padded.max_value_bits.map(|l| l.saturating_add(128));

    let eval_at = |jump: &Nat| -> Result<Vec<Nat>, EvalError> {
        let target_k = jump.add_u64(m);
        let rk = if has_geo_var {
            r.pow_nat_budget(&target_k, &padded)?
        } else {
            Nat::ONE
        };
        exprs
            .iter()
            .map(|e| {
                let nat = e
                    .eval_scaled(&rk, &target_k)
                    .div_floor(&denom)
                    .to_nat()
                    .ok_or_else(|| EvalError::InvalidInput("negative GeoExpr state".into()))?;
                ctx.budget.check_value_bits(nat.bit_len())?;
                Ok(nat)
            })
            .collect()
    };

    let (chosen_jump, next_state) = match eval_at(&capped_jump) {
        Ok(st) => (capped_jump, st),
        Err(EvalError::Budget(_)) => {
            let (mut lo, mut hi, mut best) = (Nat::ZERO, capped_jump, None);
            while lo.add_u64(1) < hi {
                let (mid, _) = lo.add_ref(&hi).div_rem_u64(2);
                match eval_at(&mid) {
                    Ok(st) => (lo, best) = (mid, Some(st)),
                    Err(EvalError::Budget(_)) => hi = mid,
                    Err(e) => return Err(e),
                }
            }
            match best {
                Some(st) if !lo.is_zero() => (lo, st),
                _ => return Ok(false),
            }
        }
        Err(e) => return Err(e),
    };

    let p_nat = Nat::from_u64(period as u64);
    let jump_steps = chosen_jump.mul_ref(&p_nat);
    cur_state.state = next_state;
    cur_state.done = cur_state.done.add_ref(&jump_steps);
    cur_state.rem = cur_state.rem.sub_checked(&jump_steps).unwrap();
    if sv_never && chosen_jump == actual_jump && cur_state.rem < p_nat {
        while !cur_state.rem.is_zero() {
            if cur_state.step_one(ctx)?.is_some() {
                return Ok(true);
            }
        }
        *proven_never = true;
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::literal::eval_region_literal;
    use blind_ir::region_from_flat_ops;

    fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp { CompactOp::from_slices(s, g, t) }
    fn nats(xs: &[u64]) -> Vec<Nat> { xs.iter().copied().map(Nat::from_u64).collect() }
    fn run(ops: &[CompactOp], w: usize, init: &[Nat], t: u64, sv: Option<usize>) -> EvalResult {
        eval_l0_dynamic(ops, w, init, &Nat::from_u64(t), sv, &BitBudget::default()).unwrap()
    }
    fn assert_lit(ops: &[CompactOp], w: usize, init: &[u64], t: u64, sv: Option<usize>) {
        let (reg, x0, tn, b) = (region_from_flat_ops(ops.to_vec(), w), nats(init), Nat::from_u64(t), BitBudget::default());
        let (fast, lit) = (run(ops, w, &x0, t, sv), eval_region_literal(&reg, &x0, &tn, sv, &b).unwrap());
        assert_eq!((fast.values, fast.steps, fast.terminated), (lit.values, lit.steps, lit.terminated));
    }

    #[test]
    fn valid_forever_proves_stop_result_never() {
        let ops = [
            op(&[0, 1], &[], &[2, 3]),
            op(&[2], &[], &[0, 1]),
            op(&[3], &[], &[4]),
        ];
        let res = run(&ops, 5, &nats(&[10, 3, 0, 0, 0]), 1_000_000, Some(0));
        assert_eq!(res.first_zero, StopResult::Never);
        assert!(!res.terminated && res.values[4] == Nat::from_u64(3_000_000));
    }

    #[test]
    fn period_2_flip_flop_quadratic_and_midcycle_stop() {
        let ops = [
            op(&[0], &[], &[2]),
            op(&[1], &[], &[0]),
            op(&[2], &[], &[1]),
            op(&[3, 0], &[], &[4]),
            op(&[4], &[], &[0]),
            op(&[6], &[], &[1, 7]),
            op(&[7], &[], &[6]),
        ];
        for t in [15u64, 16, 40] {
            assert_lit(&ops, 8, &[1, 10, 0, 200, 0, 0, 1, 0], t, None);
            assert_lit(&ops, 8, &[1, 10, 0, 200, 0, 0, 1, 0], t, Some(3));
        }
        let x0 = nats(&[1, 2, 0, 500_000, 0, 0, 1, 0]);
        let res = run(&ops, 8, &x0, 1_000_000, Some(3));
        assert!(res.terminated && res.values[3].is_zero());
    }

    #[test]
    fn affine_geometric_doubling_matches_literal_and_budget() {
        let ops = [
            op(&[0, 1], &[], &[2]),
            op(&[2], &[], &[0, 3]),
            op(&[3], &[], &[1, 1]),
        ];
        assert_lit(&ops, 4, &[1000, 1, 0, 0], 15, Some(0));
        assert_lit(&ops, 4, &[1000, 1, 0, 0], 15, None);
        let b = BitBudget::default();
        let big = [
            Nat::from_u64(10).pow_u64_budget(30, &b).unwrap(),
            Nat::ONE,
            Nat::ZERO,
            Nat::ZERO,
        ];
        let res = run(&ops, 4, &big, 50, Some(0));
        assert_eq!(res.first_zero, StopResult::UpTo(Nat::from_u64(50)));
        assert_eq!(res.values[1], Nat::from_u64(1u64 << 50));
        let tiny = BitBudget {
            max_value_bits: Some(64),
            ..b
        };
        let x = nats(&[1u64 << 60, 1, 0, 0]);
        assert!(matches!(
            eval_l0_dynamic(&ops, 4, &x, &Nat::from_u64(500), None, &tiny),
            Err(EvalError::Budget(_))
        ));
    }
}
