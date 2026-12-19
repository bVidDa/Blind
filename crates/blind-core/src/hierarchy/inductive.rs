#[path = "feedback.rs"]
pub mod feedback;
#[path = "feedback_clock.rs"]
pub mod feedback_clock;
#[path = "feedback_split.rs"]
pub mod feedback_split;
#[path = "l2_compose.rs"]
pub mod l2_compose;
#[path = "lower.rs"]
pub mod lower;

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr, RegionItem};

use crate::d0::{MaskKey, NatMatrix};
use crate::hierarchy::summary::{eval_pure_d0_child_power, shrink_horizon};
use crate::l0::dynamic::{fit_newton_if_exact, NewtonPoly};
use crate::literal::check_state_budget;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// Multi-level finite-difference inductive & periodic-cycle accelerator for any `RegionIr`.
///
/// Supports:
/// - Stride-1 (deg 1..=4) and Period-2 (deg 1..=2) symbolic polynomial induction.
/// - Sound `valid_forever` tracking for `StopResult::Never` proofs.
/// - Guarded & unguarded `PureD0` children via `SupportGraph` + `M^B` / unipotent-order-2.
/// - Bounded-core Brent cycle detection with linear scaling for `write_only` observer vars.
pub fn eval_region_inductive(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    eval_region_inductive_inner(pool, region, initial, steps, stop_variable, budget)
}

pub(super) struct BrentState {
    pub(super) tortoise: Vec<Nat>,
    power: u64,
    lam: u64,
}

impl BrentState {
    fn new(state: &[Nat]) -> Self {
        Self {
            tortoise: state.to_vec(),
            power: 1,
            lam: 0,
        }
    }

    pub(super) fn reset(&mut self, state: &[Nat]) {
        self.tortoise.clear();
        self.tortoise.extend_from_slice(state);
        self.power = 1;
        self.lam = 0;
    }

    pub(super) fn observe(&mut self, state: &[Nat], is_write_only: &[bool]) -> Option<u64> {
        self.lam += 1;
        if cores_equal(state, &self.tortoise, is_write_only) {
            return Some(self.lam);
        }
        if self.lam == self.power {
            self.tortoise.clear();
            self.tortoise.extend_from_slice(state);
            self.power = self.power.saturating_mul(2);
            self.lam = 0;
        }
        None
    }
}

pub(super) struct BrentTracker<'a> {
    pub(super) state: &'a mut BrentState,
    pub(super) write_only: &'a [usize],
    pub(super) is_write_only: &'a [bool],
}

impl BrentTracker<'_> {
    pub(super) fn observe_or_finish(
        &mut self,
        pool: &mut Pool,
        region: &RegionIr,
        state: &mut [Nat],
        done: &mut Nat,
        rem: &mut Nat,
        budget: &BitBudget,
    ) -> Result<Option<EvalResult>, EvalError> {
        let Some(lam) = self.state.observe(state, self.is_write_only) else {
            return Ok(None);
        };
        Ok(Some(
            self.finish_lam(pool, region, state, done, rem, budget, lam)?,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish_lam(
        &self,
        pool: &mut Pool,
        region: &RegionIr,
        state: &mut [Nat],
        done: &mut Nat,
        rem: &mut Nat,
        budget: &BitBudget,
        lam: u64,
    ) -> Result<EvalResult, EvalError> {
        if !rem.is_zero() {
            let (laps, tail) = rem.div_rem_u64(lam);
            if !laps.is_zero() {
                for &wo in self.write_only {
                    let delta = state[wo]
                        .sub_checked(&self.state.tortoise[wo])
                        .expect("write_only observer must be nondecreasing");
                    if !delta.is_zero() {
                        let add = delta.checked_mul_budget(&laps, budget)?;
                        state[wo].add_assign_owned(&add);
                        budget.check_value_bits(state[wo].bit_len())?;
                    }
                }
                let jumped = laps.mul_ref(&Nat::from_u64(lam));
                *done = done.add_ref(&jumped);
                *rem = Nat::from_u64(tail);
            }
            while !rem.is_zero() {
                crate::hierarchy::step_region_with_pool(pool, region, state)?;
                check_state_budget(state, budget)?;
                *done = done.add_u64(1);
                *rem = rem.sub_u64_checked(1).unwrap();
            }
        }
        Ok(EvalResult {
            values: state.to_vec(),
            steps: done.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        })
    }
}

struct IndCtx<'a> {
    pool: &'a mut Pool,
    region: &'a RegionIr,
    sv: Option<usize>,
    budget: &'a BitBudget,
    write_only: &'a [usize],
    is_write_only: &'a [bool],
    brent: &'a mut BrentState,
}

impl IndCtx<'_> {
    fn step_one(
        &mut self,
        state: &mut [Nat],
        done: &mut Nat,
        rem: &mut Nat,
    ) -> Result<Option<EvalResult>, EvalError> {
        crate::hierarchy::step_region_with_pool(self.pool, self.region, state)?;
        check_state_budget(state, self.budget)?;
        *done = done.add_u64(1);
        *rem = rem.sub_u64_checked(1).unwrap();
        if self.sv.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(Some(EvalResult {
                values: state.to_vec(),
                steps: done.clone(),
                first_zero: StopResult::Found(done.clone()),
                terminated: true,
            }));
        }
        let mut tr = BrentTracker {
            state: self.brent,
            write_only: self.write_only,
            is_write_only: self.is_write_only,
        };
        tr.observe_or_finish(self.pool, self.region, state, done, rem, self.budget)
    }

    fn extend_samples(
        &mut self,
        samples: &mut Vec<Vec<Nat>>,
        target_len: usize,
        done: &mut Nat,
        rem: &mut Nat,
    ) -> Result<Option<EvalResult>, EvalError> {
        while samples.len() < target_len && !rem.is_zero() {
            let mut next = samples.last().unwrap().clone();
            if let Some(res) = self.step_one(&mut next, done, rem)? {
                return Ok(Some(res));
            }
            samples.push(next);
        }
        Ok(None)
    }
}

pub(crate) fn eval_region_inductive_inner(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let (width, mut state, mut done, mut rem) =
        (region.width, initial.to_vec(), Nat::ZERO, steps.clone());
    let (mut stall_count, mut in_stall_burst, mut proven_never_zero) = (0usize, false, false);
    let write_only: Vec<_> = region.ports.write_only().map(|v| v as usize).collect();
    let mut is_write_only = vec![false; width];
    write_only.iter().for_each(|&wo| is_write_only[wo] = true);
    let mut brent = BrentState::new(&state);
    let mut cx = IndCtx {
        pool,
        region,
        sv: stop_variable,
        budget,
        write_only: &write_only,
        is_write_only: &is_write_only,
        brent: &mut brent,
    };

    while !rem.is_zero() {
        if in_stall_burst {
            let probe_limit = match stall_count {
                1 => 1,
                2 => 4,
                _ => (16usize << (stall_count - 3).min(4)).min(256),
            } as u64;
            let mut taken = 0u64;
            while taken < probe_limit && !rem.is_zero() {
                if let Some(res) = cx.step_one(&mut state, &mut done, &mut rem)? {
                    return Ok(res);
                }
                taken += 1;
            }
            in_stall_burst = false;
            continue;
        }
        if rem.to_u64().is_some_and(|t| t < 8) {
            while !rem.is_zero() {
                if let Some(res) = cx.step_one(&mut state, &mut done, &mut rem)? {
                    return Ok(res);
                }
            }
            break;
        }

        let mut samples = vec![state.clone()];
        let mut jumped = false;

        // Stride-1 polynomial induction (degrees 1..=4).
        for deg in 1usize..=4 {
            if let Some(res) = cx.extend_samples(&mut samples, deg + 2, &mut done, &mut rem)? {
                return Ok(res);
            }
            if samples.len() < deg + 2 {
                break;
            }
            if let Some(polys) = fit_newton_if_exact(&samples, width, deg) {
                let m = (samples.len() - 1) as u64;
                let total_cap = rem.add_u64(m);
                if let Some(opt_k_safe) =
                    verify_symbolic_region_pass(cx.pool, cx.region, &polys, &total_cap)
                {
                    match try_apply_poly_jump(
                        &polys,
                        m,
                        1,
                        opt_k_safe,
                        true,
                        &mut state,
                        &mut done,
                        &mut rem,
                        cx.sv,
                        cx.budget,
                        &mut proven_never_zero,
                    )? {
                        JumpOutcome::Terminated(term) => return Ok(term),
                        JumpOutcome::Jumped => {
                            cx.brent.reset(&state);
                            jumped = true;
                            break;
                        }
                        JumpOutcome::NoJump => {}
                    }
                }
            }
        }

        // Stride-2 (period-2) polynomial induction (degrees 1..=2).
        if !jumped && !rem.is_zero() {
            if let Some(res) = try_period2_induction(
                &mut cx,
                &mut samples,
                &mut state,
                &mut done,
                &mut rem,
                &mut jumped,
                &mut proven_never_zero,
            )? {
                return Ok(res);
            }
        }

        if jumped {
            stall_count = 0;
        } else {
            state = samples.pop().unwrap();
            if !rem.is_zero() {
                if stall_count == 0 {
                    if let Some(mut res) =
                        lower::try_eval_lowered(cx.pool, cx.region, &state, &rem, cx.sv, cx.budget)?
                    {
                        if !res.terminated && matches!(res.first_zero, StopResult::Found(_)) {
                            res.first_zero = StopResult::UpTo(rem.clone());
                        }
                        res.steps = done.add_ref(&res.steps);
                        if let StopResult::Found(t) | StopResult::UpTo(t) = &mut res.first_zero {
                            *t = done.add_ref(t);
                        }
                        return Ok(res);
                    }
                }
                let mut tr = BrentTracker {
                    state: cx.brent,
                    write_only: cx.write_only,
                    is_write_only: cx.is_write_only,
                };
                if let Some((res, done_all)) = feedback::step_with_brent(
                    cx.pool,
                    cx.region,
                    &mut state,
                    &mut done,
                    &mut rem,
                    cx.sv,
                    cx.budget,
                    Some(&mut tr),
                )? {
                    if done_all {
                        return Ok(res);
                    }
                    stall_count = 0;
                    continue;
                }
                stall_count += 1;
                in_stall_burst = true;
            }
        }
    }

    Ok(EvalResult {
        values: state,
        steps: done.clone(),
        first_zero: if stop_variable.is_some() && !proven_never_zero {
            StopResult::UpTo(done)
        } else {
            StopResult::Never
        },
        terminated: false,
    })
}

enum JumpOutcome {
    NoJump,
    Jumped,
    Terminated(EvalResult),
}

#[allow(clippy::too_many_arguments)]
fn try_apply_poly_jump(
    polys: &[NewtonPoly],
    m: u64,
    stride: u64,
    opt_k_safe: Option<Nat>,
    all_phases_unbounded_stop: bool,
    state: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    proven_never_zero: &mut bool,
) -> Result<JumpOutcome, EvalError> {
    let max_laps_rem = if stride == 1 {
        rem.clone()
    } else {
        rem.div_rem_u64(stride).0
    };
    if max_laps_rem.is_zero() {
        return Ok(JumpOutcome::NoJump);
    }

    let valid_up_to = opt_k_safe.as_ref().map(|k| k.add_u64(1));
    let max_jump = match &valid_up_to {
        None => max_laps_rem.clone(),
        Some(vut) => {
            if vut <= &Nat::from_u64(m) {
                return Ok(JumpOutcome::NoJump);
            }
            vut.sub_u64_checked(m)
                .unwrap()
                .min_ref(&max_laps_rem)
                .clone()
        }
    };

    let horizon_cap = valid_up_to
        .clone()
        .unwrap_or_else(|| max_laps_rem.add_u64(m));
    let actual_jump = if let Some(sv) = stop_variable {
        match polys[sv].same_sign_horizon(&horizon_cap) {
            None => {
                if valid_up_to.is_none() && all_phases_unbounded_stop {
                    *proven_never_zero = true;
                }
                max_jump
            }
            Some(hp) => hp
                .add_u64(1)
                .sub_u64_checked(m)
                .map_or(Nat::ZERO, |d| d.min_ref(&max_jump).clone()),
        }
    } else {
        max_jump
    };

    if actual_jump.is_zero() {
        return Ok(JumpOutcome::NoJump);
    }

    let target_k = actual_jump.add_u64(m);
    let mut next_state = Vec::with_capacity(polys.len());
    for p in polys {
        let nat = p.eval(&target_k).to_nat().expect("nonneg poly");
        budget.check_value_bits(nat.bit_len())?;
        next_state.push(nat);
    }
    let step_delta = if stride == 1 {
        actual_jump
    } else {
        actual_jump.mul_ref(&Nat::from_u64(stride))
    };
    *state = next_state;
    *done = done.add_ref(&step_delta);
    *rem = rem.sub_checked(&step_delta).unwrap();
    if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
        return Ok(JumpOutcome::Terminated(EvalResult {
            values: state.clone(),
            steps: done.clone(),
            first_zero: StopResult::Found(done.clone()),
            terminated: true,
        }));
    }
    Ok(JumpOutcome::Jumped)
}

fn try_period2_induction(
    cx: &mut IndCtx<'_>,
    samples: &mut Vec<Vec<Nat>>,
    state: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    jumped: &mut bool,
    proven_never_zero: &mut bool,
) -> Result<Option<EvalResult>, EvalError> {
    let width = cx.region.width;
    // Try deg=1 on [1, 3, 5], then deg=2 on [0, 2, 4, 6] and [1, 3, 5, 7].
    for (deg, start_idx, needed_len) in [(1usize, 1usize, 6usize), (2, 0, 7), (2, 1, 8)] {
        if let Some(res) = cx.extend_samples(samples, needed_len, done, rem)? {
            return Ok(Some(res));
        }
        if samples.len() < needed_len {
            break;
        }
        let sub_samples: Vec<Vec<Nat>> = (0..(deg + 2))
            .map(|k| samples[start_idx + 2 * k].clone())
            .collect();
        if let Some(polys) = fit_newton_if_exact(&sub_samples, width, deg) {
            let m_laps = (deg + 1) as u64;
            let cap_laps = rem.div_rem_u64(2).0.add_u64(m_laps);
            if let Some((opt_k_safe, odd_unbounded)) =
                verify_symbolic_region_stride2(cx.pool, cx.region, &polys, &cap_laps, cx.sv)
            {
                match try_apply_poly_jump(
                    &polys,
                    m_laps,
                    2,
                    opt_k_safe,
                    odd_unbounded,
                    state,
                    done,
                    rem,
                    cx.sv,
                    cx.budget,
                    proven_never_zero,
                )? {
                    JumpOutcome::Terminated(term) => return Ok(Some(term)),
                    JumpOutcome::Jumped => {
                        cx.brent.reset(state);
                        *jumped = true;
                        return Ok(None);
                    }
                    JumpOutcome::NoJump => {}
                }
            }
        }
    }
    Ok(None)
}

#[inline]
fn cores_equal(a: &[Nat], b: &[Nat], is_write_only: &[bool]) -> bool {
    for ((va, vb), &wo) in a.iter().zip(b.iter()).zip(is_write_only.iter()) {
        if !wo && va != vb {
            return false;
        }
    }
    true
}

/// Returns `None` if verification fails, `Some(None)` if valid for ALL `k >= 0`,
/// or `Some(Some(k_safe))` if valid for `k in 0..=k_safe`.
fn verify_symbolic_region_pass(
    pool: &mut Pool,
    region: &RegionIr,
    polys: &[NewtonPoly],
    cap: &Nat,
) -> Option<Option<Nat>> {
    let mut cur = polys.to_vec();
    let mut k_safe: Option<Nat> = None;
    if !step_symbolic_region_body(pool, region, &mut cur, &mut k_safe, cap, 0) {
        return None;
    }
    for (before, after) in polys.iter().zip(cur.iter()) {
        if &before.shift_one() != after {
            return None;
        }
    }
    Some(k_safe)
}

/// Verify 2 composed symbolic passes (`polys(k) -> odd(k) -> polys(k+1)`).
/// Returns `Some((opt_k_safe, odd_stop_unbounded))`.
fn verify_symbolic_region_stride2(
    pool: &mut Pool,
    region: &RegionIr,
    polys: &[NewtonPoly],
    cap_laps: &Nat,
    stop_variable: Option<usize>,
) -> Option<(Option<Nat>, bool)> {
    let mut cur = polys.to_vec();
    let mut k_safe: Option<Nat> = None;
    if !step_symbolic_region_body(pool, region, &mut cur, &mut k_safe, cap_laps, 0) {
        return None;
    }
    let mut odd_unbounded = true;
    if let Some(sv) = stop_variable {
        let odd_sv = cur[sv].clone();
        if !odd_sv.c[0].is_positive() {
            return None;
        }
        let eff_cap = k_safe.as_ref().unwrap_or(cap_laps);
        if let Some(h) = odd_sv.same_sign_horizon(eff_cap) {
            odd_unbounded = false;
            k_safe = Some(match k_safe.take() {
                Some(c) => c.min_ref(&h).clone(),
                None => h,
            });
        }
    }
    if !step_symbolic_region_body(pool, region, &mut cur, &mut k_safe, cap_laps, 0) {
        return None;
    }
    for (before, after) in polys.iter().zip(cur.iter()) {
        if &before.shift_one() != after {
            return None;
        }
    }
    Some((k_safe, odd_unbounded))
}

pub(crate) fn step_symbolic_region_body(
    pool: &mut Pool,
    region: &RegionIr,
    cur: &mut [NewtonPoly],
    k_safe: &mut Option<Nat>,
    cap: &Nat,
    depth: usize,
) -> bool {
    if depth > 6 {
        return false;
    }
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !step_symbolic_ops(ops, cur, k_safe, cap, None) {
                    return false;
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let deg = cur[0].c.len() - 1;
                // Check guard before call:
                if let Some(gv) = *guard {
                    let gpoly = cur[gv as usize].clone();
                    if gpoly.c[0].is_negative() {
                        return false;
                    }
                    shrink_horizon(k_safe, &gpoly, cap);
                    if gpoly.c[0].is_zero() {
                        continue; // Call never enters on 0..=k_safe!
                    }
                }

                // Check timer on 0..=k_safe:
                let tpoly = cur[*timer as usize].clone();
                if tpoly.c[0].is_negative() {
                    return false;
                }
                shrink_horizon(k_safe, &tpoly, cap);
                if tpoly.c[0].is_zero() {
                    continue;
                }

                let guard_local =
                    guard.and_then(|gv| local_to_parent.iter().position(|&pv| pv == gv));
                let apply_child_result =
                    |cur: &mut [NewtonPoly], sub_out: &[NewtonPoly], done_poly: &NewtonPoly| {
                        for (li, &pv) in local_to_parent.iter().enumerate() {
                            cur[pv as usize] = sub_out[li].clone();
                        }
                        cur[*timer as usize] = cur[*timer as usize].sub_ref(done_poly);
                        if let Some(cv) = *counter {
                            cur[cv as usize] = cur[cv as usize].add_ref(done_poly);
                        }
                    };
                let sub_in: Vec<NewtonPoly> = local_to_parent
                    .iter()
                    .map(|&pv| cur[pv as usize].clone())
                    .collect();

                // Case 1: Constant timer B fast paths for unguarded PureD0 / PureD0Tree.
                let b_nat_const = tpoly
                    .c
                    .iter()
                    .skip(1)
                    .all(SignedInt::is_zero)
                    .then(|| tpoly.c[0].to_nat().unwrap());
                if let (Some(b_nat), false, false) =
                    (&b_nat_const, child.has_deltas, child.has_guards)
                {
                    let res = if !child.has_calls {
                        eval_pure_d0_child_power(
                            pool,
                            child,
                            &sub_in,
                            b_nat,
                            guard_local,
                            k_safe,
                            cap,
                            deg,
                        )
                    } else {
                        crate::hierarchy::eval_pure_d0_tree_const_timer(
                            pool,
                            child,
                            &sub_in,
                            b_nat,
                            guard_local,
                            k_safe,
                            cap,
                            deg,
                        )
                    };
                    if let Some((sub_out, executed)) = res {
                        apply_child_result(cur, &sub_out, &l2_compose::const_poly(&executed, deg));
                        continue;
                    }
                }

                // Case 2: PureD0 / PureD0Tree / GuardedD0 (const or polynomial timer B(k)).
                let mut sx = l2_compose::SymCtx {
                    pool,
                    ks: k_safe,
                    cap,
                    deg,
                };
                if !child.has_deltas {
                    if let Some((sub_out, done_poly)) = l2_compose::eval_pure_d0_poly_or_tree(
                        &mut sx,
                        child,
                        &sub_in,
                        &tpoly,
                        guard_local,
                    ) {
                        apply_child_result(cur, &sub_out, &done_poly);
                        continue;
                    }
                } else if let Some((sub_out, done_poly)) = l2_compose::eval_delta_call_symbolic(
                    &mut sx,
                    child,
                    &sub_in,
                    guard_local,
                    &tpoly,
                    depth,
                ) {
                    apply_child_result(cur, &sub_out, &done_poly);
                    continue;
                }

                if let Some(b_nat) = b_nat_const {
                    let max_lit = if !child.has_calls && !child.has_deltas && child.has_guards {
                        16
                    } else {
                        8
                    };
                    if let Some(b_u64) = b_nat.to_u64().filter(|&v| v <= max_lit) {
                        let mut sub_polys = sub_in;
                        let mut completed = b_u64;
                        for pass_idx in 0..b_u64 {
                            if let Some(gl) = guard_local {
                                let gp = sub_polys[gl].clone();
                                if gp.c[0].is_negative() {
                                    return false;
                                }
                                shrink_horizon(k_safe, &gp, cap);
                                if gp.c[0].is_zero() {
                                    completed = pass_idx;
                                    break;
                                }
                            }
                            if !step_symbolic_region_body(
                                pool,
                                child,
                                &mut sub_polys,
                                k_safe,
                                cap,
                                depth + 1,
                            ) {
                                return false;
                            }
                        }
                        apply_child_result(
                            cur,
                            &sub_polys,
                            &l2_compose::const_poly(&Nat::from_u64(completed), deg),
                        );
                        continue;
                    }
                }

                return false;
            }
        }
    }
    true
}

pub(crate) fn step_symbolic_ops(
    ops: &[CompactOp],
    cur: &mut [NewtonPoly],
    k_safe: &mut Option<Nat>,
    cap: &Nat,
    mut trace: Option<&mut Vec<u8>>,
) -> bool {
    let deg = cur[0].c.len() - 1;
    for op in ops {
        let mut guard_zero = false;
        for &g in op.guard_slice() {
            let gpoly = cur[g as usize].clone();
            if gpoly.c[0].is_negative() {
                return false;
            }
            shrink_horizon(k_safe, &gpoly, cap);
            let gz = gpoly.c[0].is_zero();
            if let Some(tr) = trace.as_deref_mut() {
                tr.push(u8::from(gz));
            }
            if gz {
                guard_zero = true;
            }
        }
        if guard_zero {
            continue;
        }
        if !op.is_delta() {
            let s = op.sources[0] as usize;
            let amt = cur[s].clone();
            cur[s] = NewtonPoly::zero(deg);
            for &d in op.target_slice() {
                cur[d as usize] = cur[d as usize].add_ref(&amt);
            }
        } else {
            let s0 = op.sources[0] as usize;
            let s1 = op.sources[1] as usize;
            let diff = cur[s0].sub_ref(&cur[s1]);
            // At a tie either source realizes the minimum. Since C(k,i) >= 0
            // for natural k, one-sided coefficients certify the same choice
            // for the whole horizon. A zero guard still needs strict tracking.
            let pick_s0 = if diff.c[0].is_zero() && diff.c[1..].iter().all(|c| !c.is_negative()) {
                false
            } else if diff.c[0].is_zero() && diff.c[1..].iter().all(|c| !c.is_positive()) {
                true
            } else {
                shrink_horizon(k_safe, &diff, cap);
                !diff.c[0].is_positive()
            };
            if let Some(tr) = trace.as_deref_mut() {
                tr.push(if diff.is_identically_zero() {
                    2
                } else {
                    u8::from(pick_s0)
                });
            }
            let min_poly = if pick_s0 {
                cur[s0].clone()
            } else {
                cur[s1].clone()
            };
            cur[s0] = cur[s0].sub_ref(&min_poly);
            cur[s1] = cur[s1].sub_ref(&min_poly);
            for &d in op.target_slice() {
                cur[d as usize] = cur[d as usize].add_ref(&min_poly);
            }
        }
    }
    true
}

pub(crate) fn tree_control_mask(region: &RegionIr, guard_local: Option<usize>) -> MaskKey {
    let w = region.width;
    let mut rel = vec![false; w];
    if let Some(gl) = guard_local {
        rel[gl] = true;
    }
    fn mark(r: &RegionIr, map: &[usize], rel: &mut [bool]) {
        for item in &r.items {
            match item {
                RegionItem::FlatBlock(ops) => ops
                    .iter()
                    .flat_map(|o| o.guard_slice())
                    .for_each(|&g| rel[map[g as usize]] = true),
                RegionItem::CallNode {
                    timer,
                    guard,
                    child,
                    local_to_parent,
                    ..
                } => {
                    rel[map[*timer as usize]] = true;
                    if let Some(gv) = guard {
                        rel[map[*gv as usize]] = true;
                    }
                    let cm: Vec<_> = local_to_parent.iter().map(|&p| map[p as usize]).collect();
                    mark(child, &cm, rel);
                }
            }
        }
    }
    mark(region, &(0..w).collect::<Vec<_>>(), &mut rel);
    let mut ch = true;
    while core::mem::take(&mut ch) {
        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops.iter().rev() {
                        if op.target_slice().iter().any(|&t| rel[t as usize]) {
                            for &v in op.src_slice().iter().chain(op.guard_slice()) {
                                ch |= !core::mem::replace(&mut rel[v as usize], true);
                            }
                        }
                    }
                }
                RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent: l2p,
                } => {
                    let wr = counter.is_some_and(|c| rel[c as usize])
                        || child
                            .ports
                            .writes()
                            .any(|cw| rel[l2p[cw as usize] as usize]);
                    if wr {
                        for v in core::iter::once(*timer)
                            .chain(*guard)
                            .chain(l2p.iter().copied())
                        {
                            ch |= !core::mem::replace(&mut rel[v as usize], true);
                        }
                    }
                }
            }
        }
    }
    let mut mask = MaskKey::zeros(w);
    (0..w).filter(|&i| rel[i]).for_each(|i| mask.set(i));
    mask
}

pub(crate) fn mask_from_flags(flags: &[bool]) -> MaskKey {
    let mut m = MaskKey::zeros(flags.len());
    flags
        .iter()
        .enumerate()
        .filter(|&(_, &f)| f)
        .for_each(|(i, _)| m.set(i));
    m
}

pub(crate) fn compose_mats(mats: &[NatMatrix], w: usize, b: &BitBudget) -> Option<NatMatrix> {
    mats.iter()
        .try_fold(NatMatrix::identity(w), |acc, m| m.mul_mat(&acc, b).ok())
}

pub(crate) fn compile_guard_face_and_next(
    ops: &[CompactOp],
    width: usize,
    mask: &MaskKey,
    relevant_mask: &MaskKey,
) -> (MaskKey, NatMatrix) {
    let mut pos: Vec<bool> = (0..width).map(|i| mask.test(i)).collect();
    let mut active_ops = Vec::with_capacity(ops.len());
    for op in ops {
        if op.guard_slice().iter().all(|&g| pos[g as usize]) {
            if core::mem::replace(&mut pos[op.sources[0] as usize], false) {
                op.target_slice()
                    .iter()
                    .for_each(|&d| pos[d as usize] = true);
            }
            active_ops.push(*op);
        }
    }
    let mat = NatMatrix::from_d0_ops(&active_ops, width);
    let mut next = MaskKey::zeros(width);
    for r in 0..width {
        if relevant_mask.test(r) && (0..width).any(|c| mask.test(c) && !mat.get(r, c).is_zero()) {
            next.set(r);
        }
    }
    (next, mat)
}
