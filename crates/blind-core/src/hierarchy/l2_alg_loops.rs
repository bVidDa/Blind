//! General `L2` algebraic loop composition (`IteratedDiv`, `IteratedMul`, `ValP`) over `RegionIr`.
//!
//! Pure structural & symbolic single-pass analysis (`depth == 1` regions wrapping flat `L1`
//! `CallNode`s): zero script/PID special-casing, zero floats, `wasm32`-clean, exact `STOP` & `BitBudget`.

mod analyze;
mod sym;

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::RegionIr;
use smallvec::SmallVec;

use crate::hierarchy::step_region_with_pool;
use crate::literal::check_state_budget;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

pub use analyze::analyze_l2_alg_plan;
use analyze::wiring_ok;

pub(super) const MAX_L2_WIDTH: usize = 64;

/// Cached algebraic loop plan for a `depth == 1` `RegionIr`.
#[derive(Clone, Debug)]
pub struct L2AlgPlan {
    pub kind: L2AlgKind,
}

#[derive(Clone, Debug)]
pub enum L2AlgKind {
    IteratedDiv {
        frame: LoopFrame,
        accs: SmallVec<[AccRate; 4]>,
        div_zero_ok: bool,
    },
    IteratedMul {
        frame: LoopFrame,
        factor: u64,
        accs: SmallVec<[AccRate; 4]>,
        zero_x_ok: bool,
    },
    ValP {
        frame: LoopFrame,
        go_var: usize,
        accs: SmallVec<[AccRate; 4]>,
        zero_mode: ValPZeroMode,
    },
}

#[derive(Clone, Debug)]
pub struct LoopFrame {
    pub x_var: usize,
    pub base_var: usize,
    pub const_ones: SmallVec<[usize; 4]>,
    pub pos_guards: SmallVec<[usize; 4]>,
    pub scratch: SmallVec<[usize; 16]>,
}

/// Write-only accumulator per-pass rate.
/// - For `Div`/`ValP`: `pos = [c_dq, c_q, c_r, c_d, c_0]`, `zero = [z_d, z_0]`.
/// - For `Mul`: `pos = [0, c_x, 0, c_d, c_0]`, `zero = [z_d, z_0]`.
#[derive(Clone, Copy, Debug)]
pub struct AccRate {
    pub var: usize,
    pub pos: [u64; 5],
    pub zero: [u64; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValPZeroMode {
    Continue,
    StopInOne,
    Unsupported,
}

impl LoopFrame {
    fn check_precond(&self, initial: &[Nat], min_base: u64) -> bool {
        initial[self.base_var] >= Nat::from_u64(min_base)
            && self.const_ones.iter().all(|&v| initial[v].is_one())
            && self.pos_guards.iter().all(|&v| !initial[v].is_zero())
            && self.scratch.iter().all(|&v| initial[v].is_zero())
    }

    fn sv_monotone(&self, sv: usize, region: &RegionIr, accs: &[AccRate]) -> bool {
        sv == self.x_var
            || sv == self.base_var
            || self.const_ones.contains(&sv)
            || self.pos_guards.contains(&sv)
            || accs.iter().any(|a| a.var == sv)
            || !region.ports.writes().contains(&(sv as u32))
    }
}

// ---- Exact zero-float BigInt helpers ----

#[inline]
fn nat_tz(n: &Nat) -> u64 {
    match n {
        Nat::Small(v) => v.trailing_zeros() as u64,
        Nat::Big(b) => b.trailing_zeros().unwrap_or(0),
    }
}

#[inline]
fn nat_pow2_shift(n: &Nat) -> Option<u64> {
    match n {
        Nat::Small(v) => (*v >= 2 && v.is_power_of_two()).then_some(v.trailing_zeros() as u64),
        Nat::Big(b) => {
            let tz = b.trailing_zeros().unwrap_or(0);
            (tz >= 1 && b.bits() == tz + 1).then_some(tz)
        }
    }
}

#[inline]
fn nat_shr(n: &Nat, shift: u64) -> Nat {
    if shift == 0 {
        return n.clone();
    }
    if shift >= n.bit_len() {
        return Nat::ZERO;
    }
    match n {
        Nat::Small(v) => Nat::Small(v >> shift),
        Nat::Big(b) => Nat::from_biguint(&**b >> shift),
    }
}

fn low_digit_sum_pow2(n: &Nat, m: u64, k: u64) -> Nat {
    if k == 0 || n.is_zero() {
        return Nat::ZERO;
    }
    let digits = n.bit_len().div_ceil(m).min(k);
    let mask = if m == 64 { u64::MAX } else { (1u64 << m) - 1 };
    let limbs: SmallVec<[u64; 8]> = match n {
        Nat::Small(v) => smallvec::smallvec![*v],
        Nat::Big(b) => b.iter_u64_digits().collect(),
    };
    let (mut acc, mut bp) = (Nat::ZERO, 0u64);
    for _ in 0..digits {
        let (wi, bo) = ((bp / 64) as usize, (bp % 64) as u32);
        let lo = limbs.get(wi).copied().unwrap_or(0) >> bo;
        let val = if bo == 0 || (bo as u64) + m <= 64 {
            lo & mask
        } else {
            (lo | (limbs.get(wi + 1).copied().unwrap_or(0) << (64 - bo))) & mask
        };
        acc.add_assign_owned(&Nat::from_u64(val));
        bp += m;
    }
    acc
}

/// Exact `floor(x / base^k)` (`base >= 2`), short-circuiting to `0` when
/// `k * floor(log2(base)) >= bit_len(x)` without allocating huge `base^k`.
fn floor_div_pow(x: &Nat, base: &Nat, k: &Nat) -> Nat {
    if x.is_zero() || k.is_zero() {
        return x.clone();
    }
    let (xb, fl2b) = (x.bit_len(), base.bit_len().saturating_sub(1));
    let Some(ku) = k.to_u64() else {
        return Nat::ZERO;
    };
    if u128::from(ku) * u128::from(fl2b) >= u128::from(xb) {
        return Nat::ZERO;
    }
    if let Some(m) = nat_pow2_shift(base) {
        return nat_shr(x, ku * m);
    }
    let pb = BitBudget {
        max_value_bits: Some(xb),
        ..BitBudget::unbounded()
    };
    match base.pow_u64_budget(ku, &pb) {
        Ok(bk) => x.div_rem(&bk).0,
        Err(_) => Nat::ZERO,
    }
}

/// Exact smallest `L >= 1` with `floor(x / base^L) == 0` (`x >= 1, base >= 2`).
fn exact_base_digits(x: &Nat, base: &Nat) -> u64 {
    if let Some(m) = nat_pow2_shift(base) {
        return x.bit_len().div_ceil(m);
    }
    let (xb, mut pows, mut ce, mut cp) = (x.bit_len(), Vec::new(), 1u64, base.clone());
    while &cp <= x {
        pows.push((ce, cp.clone()));
        if (2 * cp.bit_len()).saturating_sub(1) > xb {
            break;
        }
        cp = cp.mul_ref(&cp);
        ce = ce.saturating_mul(2);
    }
    let (mut rem, mut steps) = (x.clone(), 0u64);
    for (e, p) in pows.into_iter().rev() {
        if rem >= p {
            rem = rem.div_rem(&p).0;
            steps += e;
        }
    }
    steps + 1
}

/// Exact `(s, x / base^s)` where `s = min(v_base(x), cap)` (`x >= 1, base >= 2`).
/// Uses O(1) `trailing_zeros` for powers of 2 and O(log s) binary power doubling for general bases.
fn extract_valuation_capped(x: &Nat, base: &Nat, cap: &Nat) -> (u64, Nat) {
    let cu = cap.to_u64().unwrap_or(u64::MAX);
    if cu == 0 {
        return (0, x.clone());
    }
    if let Some(m) = nat_pow2_shift(base) {
        let s = (nat_tz(x) / m).min(cu);
        return (s, nat_shr(x, s * m));
    }
    let (mut cur, mut v, mut pows, mut ce, mut cp) =
        (x.clone(), 0u64, Vec::new(), 1u64, base.clone());
    while ce <= cu - v && cur >= cp {
        let (q, rem) = cur.div_rem(&cp);
        if !rem.is_zero() {
            break;
        }
        (cur, v) = (q, v + ce);
        pows.push((ce, cp.clone()));
        if (2 * cp.bit_len()).saturating_sub(1) > cur.bit_len() {
            break;
        }
        cp = cp.mul_ref(&cp);
        ce = ce.saturating_mul(2);
    }
    for (e, p) in pows.into_iter().rev() {
        if e <= cu - v && cur >= p {
            let (q, rem) = cur.div_rem(&p);
            if rem.is_zero() {
                (cur, v) = (q, v + e);
            }
        }
    }
    (v, cur)
}

// ---- Pool caching ----

#[must_use]
pub(crate) fn has_l2_alg_plan(region: &RegionIr) -> bool {
    analyze_l2_alg_plan(region).is_some()
}

fn get_or_analyze(pool: &mut Pool, region: &RegionIr) -> Option<Arc<L2AlgPlan>> {
    if !region.has_calls || region.depth != 1 || region.width == 0 || region.width > MAX_L2_WIDTH {
        return None;
    }
    if let Some(cached) = pool.l2_alg_plans.get(&region.ir_hash) {
        return cached.clone();
    }
    if pool.l2_alg_plans.len() >= 1024 {
        pool.l2_alg_plans.clear();
    }
    let plan = analyze_l2_alg_plan(region).map(Arc::new);
    pool.l2_alg_plans.insert(region.ir_hash, plan.clone());
    plan
}

// ---- Exact runtime evaluators ----

fn add_lin(
    dst: &mut Nat,
    n: &Nat,
    b: &Nat,
    cd: u64,
    c0: u64,
    bud: &BitBudget,
) -> Result<(), EvalError> {
    if n.is_zero() || (cd == 0 && c0 == 0) {
        return Ok(());
    }
    let mut per = Nat::from_u64(c0);
    if cd > 0 {
        per.add_assign_val(b.checked_mul_budget(&Nat::from_u64(cd), bud)?);
        bud.check_value_bits(per.bit_len())?;
    }
    dst.add_assign_val(n.checked_mul_budget(&per, bud)?);
    bud.check_value_bits(dst.bit_len())?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn apply_accs(
    out: &mut [Nat],
    accs: &[AccRate],
    b: &Nat,
    sp: &Nat,
    sz: &Nat,
    terms: [&Nat; 3],
    bud: &BitBudget,
) -> Result<(), EvalError> {
    for a in accs {
        for (c, val) in a.pos[..3].iter().copied().zip(terms) {
            if c > 0 && !val.is_zero() {
                out[a.var].add_assign_val(val.checked_mul_budget(&Nat::from_u64(c), bud)?);
            }
        }
        add_lin(&mut out[a.var], sp, b, a.pos[3], a.pos[4], bud)?;
        add_lin(&mut out[a.var], sz, b, a.zero[0], a.zero[1], bud)?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn eval_div(
    f: &LoopFrame,
    accs: &[AccRate],
    z_ok: bool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bud: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if !f.check_precond(initial, 2) || sv.is_some_and(|s| !f.sv_monotone(s, region, accs)) {
        return Ok(None);
    }
    let (base, x0, sv_x) = (&initial[f.base_var], &initial[f.x_var], sv == Some(f.x_var));
    let need_ds = accs
        .iter()
        .any(|a| a.pos[0] > 0 || a.pos[1] > 0 || a.pos[2] > 0);
    let p2m = nat_pow2_shift(base).filter(|&m| m <= 64);
    if need_ds && p2m.is_none() {
        return Ok(None);
    }
    let (done, sp, sz, xf, fz, term) = if x0.is_zero() {
        if !z_ok {
            return Ok(None);
        }
        (
            steps.clone(),
            Nat::ZERO,
            steps.clone(),
            Nat::ZERO,
            StopResult::Never,
            false,
        )
    } else {
        let xa = floor_div_pow(x0, base, steps);
        if !xa.is_zero() {
            let fz = if sv_x {
                StopResult::UpTo(steps.clone())
            } else {
                StopResult::Never
            };
            (steps.clone(), steps.clone(), Nat::ZERO, xa, fz, false)
        } else if sv_x {
            let l = Nat::from_u64(exact_base_digits(x0, base));
            (
                l.clone(),
                l.clone(),
                Nat::ZERO,
                Nat::ZERO,
                StopResult::Found(l),
                true,
            )
        } else {
            if !z_ok {
                return Ok(None);
            }
            let diff = need_ds
                || accs
                    .iter()
                    .any(|a| a.pos[3] != a.zero[0] || a.pos[4] != a.zero[1]);
            let (sp, sz) = if diff {
                let l = exact_base_digits(x0, base);
                (Nat::from_u64(l), steps.sub_u64_checked(l).unwrap())
            } else {
                (steps.clone(), Nat::ZERO)
            };
            (steps.clone(), sp, sz, Nat::ZERO, StopResult::Never, false)
        }
    };
    let mut out = initial.to_vec();
    out[f.x_var] = xf;
    let (sdq, sq, sr) = if need_ds && !sp.is_zero() {
        let sb = low_digit_sum_pow2(x0, p2m.unwrap(), sp.to_u64().unwrap());
        let d = x0.sub_checked(&out[f.x_var]).unwrap();
        let sq = d
            .sub_checked(&sb)
            .unwrap()
            .div_rem(&base.sub_u64_checked(1).unwrap())
            .0;
        (d.add_ref(&sq), sq, sb)
    } else {
        (Nat::ZERO, Nat::ZERO, Nat::ZERO)
    };
    apply_accs(&mut out, accs, base, &sp, &sz, [&sdq, &sq, &sr], bud)?;
    check_state_budget(&out, bud)?;
    Ok(Some(EvalResult {
        values: out,
        steps: done,
        first_zero: fz,
        terminated: term,
    }))
}

#[allow(clippy::too_many_arguments)]
fn eval_mul(
    f: &LoopFrame,
    factor: u64,
    accs: &[AccRate],
    z_ok: bool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bud: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if !f.check_precond(initial, 1) || sv.is_some_and(|s| !f.sv_monotone(s, region, accs)) {
        return Ok(None);
    }
    let (mut out, base, x0) = (initial.to_vec(), &initial[f.base_var], &initial[f.x_var]);
    if x0.is_zero() {
        if !z_ok {
            return Ok(None);
        }
        apply_accs(
            &mut out,
            accs,
            base,
            &Nat::ZERO,
            steps,
            [&Nat::ZERO; 3],
            bud,
        )?;
    } else {
        let mult = if factor == 1 {
            base.clone()
        } else {
            base.checked_mul_budget(&Nat::from_u64(factor), bud)?
        };
        let need_sx = accs.iter().any(|a| a.pos[1] > 0);
        let (xf, sx) = if mult.is_one() {
            (
                x0.clone(),
                if need_sx {
                    steps.checked_mul_budget(x0, bud)?
                } else {
                    Nat::ZERO
                },
            )
        } else {
            let xf = x0.checked_mul_budget(&mult.pow_nat_budget(steps, bud)?, bud)?;
            let sx = if need_sx {
                xf.sub_checked(x0)
                    .unwrap()
                    .div_rem(&mult.sub_u64_checked(1).unwrap())
                    .0
            } else {
                Nat::ZERO
            };
            (xf, sx)
        };
        out[f.x_var] = xf;
        apply_accs(
            &mut out,
            accs,
            base,
            steps,
            &Nat::ZERO,
            [&Nat::ZERO, &sx, &Nat::ZERO],
            bud,
        )?;
    }
    check_state_budget(&out, bud)?;
    Ok(Some(EvalResult {
        values: out,
        steps: steps.clone(),
        first_zero: StopResult::Never,
        terminated: false,
    }))
}

#[allow(clippy::too_many_arguments)]
fn eval_val_p(
    pool: &mut Pool,
    f: &LoopFrame,
    go: usize,
    accs: &[AccRate],
    zm: ValPZeroMode,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    bud: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if sv != Some(go) || !initial[go].is_one() || !f.check_precond(initial, 2) {
        return Ok(None);
    }
    let (mut out, base, x0) = (initial.to_vec(), &initial[f.base_var], &initial[f.x_var]);
    if x0.is_zero() {
        return match zm {
            ValPZeroMode::Continue => {
                apply_accs(
                    &mut out,
                    accs,
                    base,
                    &Nat::ZERO,
                    steps,
                    [&Nat::ZERO; 3],
                    bud,
                )?;
                check_state_budget(&out, bud)?;
                Ok(Some(EvalResult {
                    values: out,
                    steps: steps.clone(),
                    first_zero: StopResult::Never,
                    terminated: false,
                }))
            }
            ValPZeroMode::StopInOne => {
                step_region_with_pool(pool, region, &mut out)?;
                check_state_budget(&out, bud)?;
                Ok(Some(EvalResult {
                    values: out,
                    steps: Nat::ONE,
                    first_zero: StopResult::Found(Nat::ONE),
                    terminated: true,
                }))
            }
            ValPZeroMode::Unsupported => Ok(None),
        };
    }
    let (s, cur) = extract_valuation_capped(x0, base, steps);
    if s > 0 {
        out[f.x_var] = cur.clone();
        let (sdq, sq) = if accs.iter().any(|a| a.pos[0] > 0 || a.pos[1] > 0) {
            let d = x0.sub_checked(&cur).unwrap();
            let sq = d.div_rem(&base.sub_u64_checked(1).unwrap()).0;
            (d.add_ref(&sq), sq)
        } else {
            (Nat::ZERO, Nat::ZERO)
        };
        apply_accs(
            &mut out,
            accs,
            base,
            &Nat::from_u64(s),
            &Nat::ZERO,
            [&sdq, &sq, &Nat::ZERO],
            bud,
        )?;
        check_state_budget(&out, bud)?;
    }
    if Nat::from_u64(s) == *steps {
        return Ok(Some(EvalResult {
            values: out,
            steps: steps.clone(),
            first_zero: StopResult::UpTo(steps.clone()),
            terminated: false,
        }));
    }
    step_region_with_pool(pool, region, &mut out)?;
    check_state_budget(&out, bud)?;
    let done = Nat::from_u64(s + 1);
    debug_assert!(out[go].is_zero());
    Ok(Some(EvalResult {
        values: out,
        steps: done.clone(),
        first_zero: StopResult::Found(done),
        terminated: true,
    }))
}

/// Evaluate a top-level `L2` algebraic loop body (`depth == 1` `RegionIr`) for `steps` passes.
pub fn try_eval_l2_alg_loop(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if steps.is_zero()
        || !region.has_calls
        || region.depth != 1
        || initial.len() != region.width
        || stop_variable.is_some_and(|sv| sv >= region.width || initial[sv].is_zero())
    {
        return Ok(None);
    }
    let Some(plan) = get_or_analyze(pool, region) else {
        return Ok(None);
    };
    let bud = pool.config().bit_budget;
    match &plan.kind {
        L2AlgKind::IteratedDiv {
            frame,
            accs,
            div_zero_ok,
        } => eval_div(
            frame,
            accs,
            *div_zero_ok,
            region,
            initial,
            steps,
            stop_variable,
            &bud,
        ),
        L2AlgKind::IteratedMul {
            frame,
            factor,
            accs,
            zero_x_ok,
        } => eval_mul(
            frame,
            *factor,
            accs,
            *zero_x_ok,
            region,
            initial,
            steps,
            stop_variable,
            &bud,
        ),
        L2AlgKind::ValP {
            frame,
            go_var,
            accs,
            zero_mode,
        } => eval_val_p(
            pool,
            frame,
            *go_var,
            accs,
            *zero_mode,
            region,
            initial,
            steps,
            stop_variable,
            &bud,
        ),
    }
}

/// Accelerate an embedded `L2` `RegionItem::CallNode` inside a larger `RegionIr` pass.
/// Returns `Ok(true)` iff the call item was executed in place on `state`.
pub fn try_step_l2_call_item(
    pool: &mut Pool,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
    state: &mut [Nat],
) -> Result<bool, EvalError> {
    if !child.has_calls || child.depth != 1 || !wiring_ok(timer, guard, counter, local_to_parent) {
        return Ok(false);
    }
    let b = state[timer as usize].clone();
    if b.is_zero() || guard.is_some_and(|gv| state[gv as usize].is_zero()) {
        return Ok(true);
    }
    let gl = guard.and_then(|gv| local_to_parent.iter().position(|&pv| pv == gv));
    let sub_in: SmallVec<[Nat; 16]> = local_to_parent
        .iter()
        .map(|&pv| state[pv as usize].clone())
        .collect();
    let Some(res) = try_eval_l2_alg_loop(pool, child, &sub_in, &b, gl)? else {
        return Ok(false);
    };
    for (val, &pv) in res.values.into_iter().zip(local_to_parent.iter()) {
        state[pv as usize] = val;
    }
    state[timer as usize].sub_assign_ref(&res.steps);
    if let Some(cv) = counter {
        state[cv as usize].add_assign_owned(&res.steps);
    }
    check_state_budget(state, &pool.config().bit_budget)?;
    Ok(true)
}
