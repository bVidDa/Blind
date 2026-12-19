use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{CompactOp, IrHash, L0Topology};

use crate::d0::MaskKey;
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::cone_router_eval::try_eval_cone_router;
use crate::l0::dynamic::{try_dynamic_leap_phase, DynamicLeapOutcome};
use crate::l0::macro_step::{detect_macro_step_budget, MAX_MACRO_PERIOD};
use crate::l0::modular_epoch::try_eval_modular_epoch;
use crate::l0::pair::try_eval_synchronized_pair;
use crate::l0::parametric_util::try_eval_parametric_l0;
use crate::l0::periodic_block::try_eval_wave18_with_plan;
use crate::l0::periodic_stride::try_eval_periodic_stride;
use crate::l0::phase::eval_l0_collaborative;
use crate::l0::pisano_accel::try_eval_pisano_after_initial_check;
use crate::l0::plan::{
    any_delta_can_fire_mask, deg2_nonneg_horizon, eval_deg2_i128, probe_fast_deg12, DeltaPlan,
    FastProbe, L0Plan, L0PlanExt, PostPass1, Wave18Plan,
};
use crate::l0::positive_regime::try_eval_positive_regime;
use crate::l0::resources::{
    combine_tail_checked, eval_classified_component, eval_l0_component, eval_nat_matrix,
    eval_pure_d0, mk_res, stopped_res,
};
use crate::l0::returns::try_eval_finite_returns;
use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
use crate::pool::l0_cache::Reduction;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

#[allow(clippy::too_many_arguments)]
fn apply_fast_jump(
    c: &[[i128; 3]],
    w: usize,
    m: u64,
    stride: u64,
    base_steps: u64,
    ks: Option<u128>,
    state: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<Option<EvalResult>>, EvalError> {
    let vut = ks.map(|k| Nat::from_u128(k).add_u64(1));
    let rem_m = rem.sub_u64_checked(base_steps).unwrap_or(Nat::ZERO);
    let rem_laps = if stride == 1 {
        rem_m
    } else {
        rem_m.div_rem_u64(stride).0
    };
    let max_j = match &vut {
        None => rem_laps,
        Some(v) => match v.sub_u64_checked(m) {
            Some(av) if !av.is_zero() => av.min_ref(&rem_laps).clone(),
            _ => return Ok(None),
        },
    };
    let mut proven_never = false;
    let jump = if let Some(si) = sv {
        let [a0, a1, a2] = c[si];
        if a0 <= 0 {
            return Ok(None);
        }
        match deg2_nonneg_horizon(a0 - 1, a1, a2) {
            Err(()) => return Ok(None),
            Ok(None) => {
                proven_never = vut.is_none();
                max_j
            }
            Ok(Some(h)) => match Nat::from_u128(h).add_u64(1).sub_u64_checked(m) {
                Some(d) if !d.is_zero() => d.min_ref(&max_j).clone(),
                _ => return Ok(None),
            },
        }
    } else {
        max_j
    };
    if jump.is_zero() {
        return Ok(None);
    }
    let tk_laps = jump.add_u64(m);
    let step_delta = if stride == 1 {
        tk_laps.clone()
    } else {
        jump.mul_ref(&Nat::from_u64(stride)).add_u64(base_steps)
    };
    let (mut next, tk_u) = (Vec::with_capacity(w), tk_laps.to_u128());
    for &[a0, a1, a2] in &c[..w] {
        let nat = match tk_u.and_then(|u| eval_deg2_i128(a0, a1, a2, u).filter(|&v| v >= 0)) {
            Some(v) => Nat::from_u128(v as u128),
            None => {
                let d = [a0, a1, a2].map(SignedInt::from_i128);
                let Some(n) = SignedInt::eval_newton(&d, &tk_laps).to_nat() else {
                    return Ok(None);
                };
                n
            }
        };
        budget.check_value_bits(nat.bit_len())?;
        next.push(nat);
    }
    (*state, *done, *rem) = (
        next,
        done.add_ref(&step_delta),
        rem.sub_checked(&step_delta).unwrap(),
    );
    if sv.is_some_and(|i| state[i].is_zero()) {
        return Ok(Some(Some(stopped_res(state.clone(), done.clone()))));
    }
    if sv.is_some() && proven_never && rem.is_zero() {
        return Ok(Some(Some(mk_res(
            state.clone(),
            done.clone(),
            StopResult::Never,
            false,
        ))));
    }
    Ok(Some(None))
}

#[derive(Default)]
struct DeltaLoopState {
    poly_cooldown: usize,
    fast_tried: bool,
    w18_tried: bool,
    cone_tried: bool,
    param_tried: bool,
    pisano_tried: bool,
    stride_tried: bool,
    epoch_tried: bool,
    router_tried: bool,
    dyn_jumps: usize,
    nofit_streak: u32,
    fast_fails: u8,
    short_dormancies: u8,
    macro_fails: u8,
    w18_attempts: u8,
    param_attempts: u8,
    dormant_resets: u8,
}

impl DeltaLoopState {
    fn on_jump(&mut self, clear_fast: bool) {
        (self.poly_cooldown, self.nofit_streak, self.macro_fails) = (0, 0, 0);
        if clear_fast {
            self.fast_tried = false;
        }
        self.dyn_jumps += 1;
    }
    fn on_dormant(&mut self, jumped: bool) {
        self.dyn_jumps = 0;
        if jumped {
            self.short_dormancies = 0;
            self.macro_fails = 0;
            if self.dormant_resets < 4 {
                self.dormant_resets += 1;
                (self.fast_tried, self.poly_cooldown, self.nofit_streak) = (false, 0, 0);
            }
        } else {
            self.short_dormancies = self.short_dormancies.saturating_add(1);
            if self.fast_fails < 2 && self.nofit_streak < 4 {
                self.fast_tried = false;
            }
        }
        self.w18_tried = self.w18_attempts >= 2;
        self.param_tried = self.param_attempts >= 2;
    }
}

#[inline]
fn can_fire_delta(plan: &L0Plan, st: &[Nat]) -> bool {
    if plan.width <= 64 {
        let m = st
            .iter()
            .enumerate()
            .fold(0u64, |a, (i, v)| a | (u64::from(!v.is_zero()) << i));
        any_delta_can_fire_mask(&plan.pruned_ops, m)
    } else {
        plan.any_delta_can_fire(&MaskKey::from_state(st))
    }
}

#[inline]
fn step_one_checked(
    ops: &[CompactOp],
    st: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let prev = st.to_vec();
    step_ops_nat(ops, st);
    check_state_budget(st, bgt)?;
    (*done, *rem) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap());
    if sv.is_some_and(|i| st[i].is_zero()) {
        return Ok(Some(stopped_res(st.to_vec(), done.clone())));
    }
    Ok((st == prev.as_slice())
        .then(|| mk_res(st.to_vec(), done.add_ref(rem), StopResult::Never, false)))
}

enum BurstOutcome {
    Terminated(EvalResult),
    Completed,
    Dormant,
    ReachLost,
    NatFallback,
}

#[allow(clippy::too_many_arguments)]
fn try_u64_burst(
    plan: &L0Plan,
    burst: u64,
    allow_single_dormant: bool,
    st: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> BurstOutcome {
    let (ops, w) = (&plan.pruned_ops, plan.width);
    if w == 0 || w > 32 || !bgt.max_value_bits.is_none_or(|b| b >= 64) {
        return BurstOutcome::NatFallback;
    }
    let (mut u, mut pm) = ([0u64; 32], 0u64);
    for (i, v) in st.iter().enumerate() {
        let Some(val) = v.to_u64() else {
            return BurstOutcome::NatFallback;
        };
        (u[i], pm) = (val, pm | (u64::from(val != 0) << i));
    }
    let (mut taken, mut term, mut consec_dormant) = (0u64, None, 0u8);
    let mut exit_kind: Option<BurstOutcome> = None;
    while taken < burst {
        let saved = u;
        if !try_step_ops_u64(ops, &mut u[..w]) {
            u = saved;
            break;
        }
        taken += 1;
        if sv.is_some_and(|i| u[i] == 0) || u[..w] == saved[..w] {
            term = Some(sv.is_some_and(|i| u[i] == 0));
            break;
        }
        let cm = u[..w]
            .iter()
            .enumerate()
            .fold(0u64, |m, (i, &v)| m | (u64::from(v != 0) << i));
        if (pm & !cm) != 0 && !plan.all_ops_reachable_mask(cm) {
            exit_kind = Some(BurstOutcome::ReachLost);
            break;
        }
        if !any_delta_can_fire_mask(ops, cm) {
            consec_dormant = consec_dormant.saturating_add(1);
            if !allow_single_dormant || consec_dormant >= 2 {
                exit_kind = Some(BurstOutcome::Dormant);
                break;
            }
        } else {
            consec_dormant = 0;
        }
        pm = cm;
    }
    if taken == 0 {
        return BurstOutcome::NatFallback;
    }
    st.iter_mut()
        .zip(&u[..w])
        .for_each(|(d, &v)| *d = Nat::from_u64(v));
    if term == Some(false) {
        return BurstOutcome::Terminated(mk_res(
            st.to_vec(),
            done.add_ref(rem),
            StopResult::Never,
            false,
        ));
    }
    (*done, *rem) = (done.add_u64(taken), rem.sub_u64_checked(taken).unwrap());
    if term == Some(true) {
        return BurstOutcome::Terminated(stopped_res(st.to_vec(), done.clone()));
    }
    exit_kind.unwrap_or(BurstOutcome::Completed)
}

#[allow(clippy::too_many_arguments)]
fn try_macro_step_jump(
    ops: &[CompactOp],
    w: usize,
    st: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<Option<EvalResult>>, EvalError> {
    if rem.to_u64().is_some_and(|r| r < 4) {
        return Ok(None);
    }
    let max_p = rem
        .div_rem_u64(2)
        .0
        .to_usize()
        .map_or(MAX_MACRO_PERIOD, |v| v.min(MAX_MACRO_PERIOD));
    if max_p == 0 {
        return Ok(None);
    }
    let Some(accel) = detect_macro_step_budget(ops, w, st, max_p, bgt)? else {
        return Ok(None);
    };
    let rem_blocks = rem.div_rem_u64(accel.period as u64).0;
    let safe_blocks = match sv {
        Some(s) => accel.max_blocks_keeping_nonzero(s),
        None => accel.max_blocks.clone(),
    };
    let q = safe_blocks.min(rem_blocks);
    if q < Nat::from_u64(2) {
        return Ok(None);
    }
    let next = accel.apply_blocks_budget(st, &q, bgt)?;
    let skipped = q.mul_ref(&Nat::from_u64(accel.period as u64));
    *st = next;
    *done = done.add_ref(&skipped);
    *rem = rem.sub_checked(&skipped).unwrap();
    if sv.is_some_and(|i| st[i].is_zero()) {
        return Ok(Some(Some(stopped_res(st.clone(), done.clone()))));
    }
    Ok(Some(None))
}

#[inline]
fn wave18_has_static_solver(w18: &Wave18Plan) -> bool {
    w18.grading.is_some()
        || w18.periodic.quotient.has_outer_d0
        || w18.periodic.quotient.disjoint_components.len() >= 2
}

impl Pool {
    #[allow(clippy::too_many_arguments)]
    fn try_general_solvers(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
        run_w18: bool,
        ls: &mut DeltaLoopState,
    ) -> Result<Option<EvalResult>, EvalError> {
        let (ops, w, bgt) = (&plan.pruned_ops, plan.width, self.config.bit_budget);
        if !ls.pisano_tried {
            ls.pisano_tried = true;
            if let Some(t) = try_eval_pisano_after_initial_check(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if !ls.stride_tried {
            ls.stride_tried = true;
            if let Some(t) = try_eval_periodic_stride(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if run_w18 && !ls.w18_tried {
            (ls.w18_tried, ls.w18_attempts) = (true, ls.w18_attempts.saturating_add(1));
            if let Some(t) = self.eval_wave18_cached(h, plan, dp, st, rem, sv)? {
                return Ok(Some(t));
            }
        }
        if !ls.epoch_tried {
            ls.epoch_tried = true;
            if let Some(t) = try_eval_modular_epoch(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if !ls.router_tried {
            ls.router_tried = true;
            if let Some(t) = try_eval_cone_router(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if !ls.param_tried {
            (ls.param_tried, ls.param_attempts) = (true, ls.param_attempts.saturating_add(1));
            for f in [try_eval_positive_regime, try_eval_parametric_l0] {
                if let Some(t) = f(ops, w, st, rem, sv, &bgt)? {
                    return Ok(Some(t));
                }
            }
        }
        Ok(None)
    }

    pub(super) fn eval_delta_plan(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let (bgt, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        let (ops, w) = (&plan.pruned_ops, plan.width);
        let (mut st, mut done, mut rem) = (init.to_vec(), Nat::ZERO, steps.clone());
        let mut ls = DeltaLoopState::default();
        let fin = |t, d: &Nat| Ok(combine_tail_checked(ops, w, sv, &bgt, d, t));

        while !rem.is_zero() {
            if !done.is_zero() && !plan.all_ops_reachable(&st) {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                let sub = rem
                    .to_u64()
                    .is_none_or(|t| t > 8)
                    .then(|| self.reachable_residual(h, plan, &st))
                    .flatten();
                let t = match sub {
                    Some(s) => s.evaluate(self, &st, &rem, sv)?,
                    None => eval_l0_collaborative(ops, w, &st, &rem, sv, &bgt, dyn_en)?,
                };
                return fin(t, &done);
            }
            if let Some(pp1) = &dp.post_pass1 {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                let t = match pp1 {
                    PostPass1::LinearAfterOne(m) => eval_nat_matrix(m, &st, &rem, sv, &bgt)?,
                    PostPass1::ReducedOps(to) => self
                        .residual(h, Reduction::PostPass, w, || Some(to.to_vec()))
                        .expect("post-pass ops")
                        .evaluate(self, &st, &rem, sv)?,
                };
                return fin(t, &done);
            }
            if !can_fire_delta(plan, &st) {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                if can_fire_delta(plan, &st) {
                    ls.on_dormant(false);
                    continue;
                }
                let pred = self.eval_dormant_cached(h, plan, dp, &st, &rem, sv)?;
                if pred.eval.terminated || !pred.triggered || pred.eval.steps == rem {
                    return fin(pred.eval, &done);
                }
                done = done.add_ref(&pred.eval.steps);
                rem = rem.sub_checked(&pred.eval.steps).unwrap();
                st = pred.eval.values;
                ls.on_dormant(true);
                continue;
            }
            match &dp.topology {
                L0Topology::PureD0 => {
                    return fin(eval_pure_d0(ops, w, &st, &rem, sv, &bgt)?, &done)
                }
                L0Topology::Nonrenewable
                | L0Topology::FiniteSupply { .. }
                | L0Topology::ResourceLoop { .. } => {
                    for _ in 0..2 {
                        if let Some(r) =
                            step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)?
                        {
                            return Ok(r);
                        }
                        if rem.is_zero() || !can_fire_delta(plan, &st) {
                            break;
                        }
                    }
                    if rem.is_zero() {
                        break;
                    }
                    if !can_fire_delta(plan, &st) {
                        (ls.fast_tried, ls.w18_tried, ls.param_tried, ls.dyn_jumps) =
                            (false, false, false, 0);
                        continue;
                    }
                    // The two checked steps may have disabled part of the plan.
                    // Reuse its topology only if every op remains reachable.
                    let tail = if plan.all_ops_reachable(&st) {
                        eval_classified_component(
                            ops,
                            w,
                            &st,
                            &rem,
                            sv,
                            &bgt,
                            dyn_en,
                            &dp.topology,
                        )?
                    } else {
                        eval_l0_component(ops, w, &st, &rem, sv, &bgt, dyn_en)?
                    };
                    return fin(tail, &done);
                }
                L0Topology::GeneralL0 => {
                    if !ls.w18_tried && !matches!(dp.cone_plan, Some(Some(_))) {
                        if let L0PlanExt::Wave18(ref w18) = dp.ext {
                            if wave18_has_static_solver(w18) {
                                (ls.w18_tried, ls.w18_attempts) =
                                    (true, ls.w18_attempts.saturating_add(1));
                                let (p, g) = (&w18.periodic, w18.grading.as_ref());
                                if let Some(t) = try_eval_wave18_with_plan(
                                    ops, &st, &rem, sv, &bgt, dyn_en, p, g,
                                )? {
                                    return fin(t, &done);
                                }
                            }
                        }
                    }
                    if !ls.cone_tried {
                        ls.cone_tried = true;
                        if let Some(t) = self.eval_cone_unroll_cached(h, plan, dp, &st, &rem, sv)? {
                            return fin(t, &done);
                        }
                        if !ls.w18_tried {
                            if let Some(t) =
                                self.eval_wave18_static_cached(h, plan, dp, &st, &rem, sv)?
                            {
                                return fin(t, &done);
                            }
                        }
                    }
                    if ls.dyn_jumps >= 2 || ls.short_dormancies >= 2 {
                        let run_w18 = ls.short_dormancies >= 2;
                        if let Some(t) =
                            self.try_general_solvers(h, plan, dp, &st, &rem, sv, run_w18, &mut ls)?
                        {
                            return fin(t, &done);
                        }
                    }
                    let try_fast = |s: &mut Vec<Nat>, d: &mut Nat, r: &mut Nat| {
                        let mut c = [[0i128; 3]; 32];
                        match probe_fast_deg12(ops, w, s, d, r, sv, &bgt, &mut c)? {
                            FastProbe::Terminated(res) => Ok(Some(Some(res))),
                            FastProbe::Verified {
                                m,
                                stride: sd,
                                base_steps: bs,
                                ks,
                            } => apply_fast_jump(&c, w, m, sd, bs, ks, s, d, r, sv, &bgt),
                            FastProbe::None => Ok(None),
                        }
                    };
                    if dyn_en && ls.poly_cooldown == 0 && !ls.fast_tried {
                        match try_fast(&mut st, &mut done, &mut rem)? {
                            Some(Some(r)) => return Ok(r),
                            Some(None) => {
                                ls.on_jump(false);
                                ls.w18_tried &= ls.w18_attempts >= 2;
                                continue;
                            }
                            None => {
                                ls.fast_tried = true;
                                ls.fast_fails = ls.fast_fails.saturating_add(1);
                            }
                        }
                    }
                    if dp.pair_capable {
                        if let Some(t) =
                            try_eval_synchronized_pair(ops, w, &st, &rem, sv, &bgt, dyn_en)?
                        {
                            return fin(t, &done);
                        }
                    }
                    if dp.returns_capable {
                        if let Some(t) = try_eval_finite_returns(ops, w, &st, &rem, sv, &bgt)? {
                            return fin(t, &done);
                        }
                    }
                    let tgt = if ls.poly_cooldown > 0 {
                        (8 * ls.poly_cooldown as u64).min(256)
                    } else {
                        8
                    };
                    let burst = tgt.min(rem.to_u64().unwrap_or(tgt));
                    let allow_single_dormant = ls.short_dormancies >= 2;
                    let mut exit_early = false;
                    match try_u64_burst(
                        plan,
                        burst,
                        allow_single_dormant,
                        &mut st,
                        &mut done,
                        &mut rem,
                        sv,
                        &bgt,
                    ) {
                        BurstOutcome::Terminated(r) => return Ok(r),
                        BurstOutcome::Dormant | BurstOutcome::ReachLost => exit_early = true,
                        BurstOutcome::Completed => ls.poly_cooldown = 0,
                        BurstOutcome::NatFallback => {
                            let mut consec_dormant = 0u8;
                            for _ in 0..8u64.min(rem.to_u64().unwrap_or(8)) {
                                let pm = MaskKey::from_state(&st);
                                if let Some(r) =
                                    step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)?
                                {
                                    return Ok(r);
                                }
                                if rem.is_zero() {
                                    break;
                                }
                                let cm = MaskKey::from_state(&st);
                                let lost =
                                    pm.words.iter().zip(&cm.words).any(|(&p, &c)| (p & !c) != 0);
                                if lost && !plan.all_ops_reachable(&st) {
                                    exit_early = true;
                                    break;
                                }
                                if !plan.any_delta_can_fire(&cm) {
                                    consec_dormant = consec_dormant.saturating_add(1);
                                    if !allow_single_dormant || consec_dormant >= 2 {
                                        exit_early = true;
                                        break;
                                    }
                                } else {
                                    consec_dormant = 0;
                                }
                            }
                        }
                    }
                    if rem.is_zero() || exit_early {
                        continue;
                    }
                    if dyn_en {
                        if ls.poly_cooldown == 0 {
                            match try_fast(&mut st, &mut done, &mut rem)? {
                                Some(Some(r)) => return Ok(r),
                                Some(None) => {
                                    ls.on_jump(true);
                                    continue;
                                }
                                None => {
                                    ls.fast_fails = ls.fast_fails.saturating_add(1);
                                }
                            }
                            let ignore_d = ls.short_dormancies >= 2;
                            let is_d = |s: &[Nat]| !ignore_d && !can_fire_delta(plan, s);
                            match try_dynamic_leap_phase(
                                ops, &mut st, &mut done, &mut rem, sv, &bgt, is_d,
                            )? {
                                DynamicLeapOutcome::Terminated(r) => return Ok(r),
                                DynamicLeapOutcome::Jumped => ls.on_jump(true),
                                DynamicLeapOutcome::Dormant => ls.on_dormant(true),
                                DynamicLeapOutcome::NoFit => {
                                    if let Some(t) = self.try_general_solvers(
                                        h, plan, dp, &st, &rem, sv, true, &mut ls,
                                    )? {
                                        return fin(t, &done);
                                    }
                                    if ls.macro_fails < 3 {
                                        match try_macro_step_jump(
                                            ops, w, &mut st, &mut done, &mut rem, sv, &bgt,
                                        )? {
                                            Some(Some(r)) => return Ok(r),
                                            Some(None) => {
                                                ls.on_jump(false);
                                                continue;
                                            }
                                            None => {
                                                ls.macro_fails = ls.macro_fails.saturating_add(1);
                                            }
                                        }
                                    }
                                    ls.nofit_streak = ls.nofit_streak.saturating_add(1);
                                    ls.poly_cooldown = (1usize << ls.nofit_streak.min(6)).min(64);
                                }
                            }
                        } else {
                            ls.poly_cooldown -= 1;
                        }
                    } else if let Some(t) =
                        self.try_general_solvers(h, plan, dp, &st, &rem, sv, true, &mut ls)?
                    {
                        return fin(t, &done);
                    }
                }
            }
        }
        let fz = match sv {
            Some(i) if try_prove_never_after_horizon(ops, w, &st, i, &bgt) => StopResult::Never,
            Some(_) => StopResult::UpTo(done.clone()),
            None => StopResult::Never,
        };
        Ok(mk_res(st, done, fz, false))
    }
}
