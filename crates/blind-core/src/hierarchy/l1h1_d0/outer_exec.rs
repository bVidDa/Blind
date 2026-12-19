//! Outer execution (`try_eval_l1h1_d0`) and date-only STOP oracle (`try_first_zero_l1h1_d0`)
//! for canonical single-CALL delta-free `L1H1-D0` regions.

use blind_bigint::{BitBudget, Nat};
use blind_ir::RegionIr;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::NatMatrix;
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::evict::ChildOrbit;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

use super::body_orbit::BodyOrbitSummary;
use super::{
    compile_budget, compile_ops_face, lcm_u32_capped, low_bits_mask, state_mask,
    step_ops_mask_only, L1H1D0Plan, PhaseSig,
};

const MAX_PHASE_MODULUS: u32 = 4096;
const MAX_R1_TRACE: usize = 512;
const MAX_NONLINEAR_PASSES: usize = 64;
const MAX_STOP_STEPS: usize = 512;

fn finish_r1_cycle(
    pool: Option<&mut Pool>,
    state: &[Nat],
    trace: &[NatMatrix],
    cyc_start: usize,
    rem: &Nat,
    steps: &Nat,
    budget: &BitBudget,
) -> Result<EvalResult, EvalError> {
    let cyc_len = trace.len() - cyc_start;
    let mut m_cyc = trace[cyc_start].clone();
    for m in &trace[cyc_start + 1..] {
        m_cyc = m.mul_mat(&m_cyc, budget)?;
    }
    let (q, r) = rem.div_rem_u64(cyc_len as u64);
    let mut cur = if q.is_zero() {
        state.to_vec()
    } else if let Some(p) = pool {
        p.eval_matrix_power_cached_ephemeral(&m_cyc, state, &q)?
    } else {
        m_cyc.apply_power(state, &q, budget)?
    };
    for m in trace.iter().skip(cyc_start).take(r as usize) {
        cur = m.mul_vec(&cur, budget)?;
    }
    check_state_budget(&cur, budget)?;
    Ok(EvalResult {
        values: cur,
        steps: steps.clone(),
        first_zero: StopResult::Never,
        terminated: false,
    })
}

#[allow(clippy::too_many_arguments)]
fn try_gt_countdown_jump(
    pool: Option<&mut Pool>,
    plan: &L1H1D0Plan,
    state: &[Nat],
    k: &Nat,
    k_stop: usize,
    body_kstop: &NatMatrix,
    m_in: u64,
    m_pre: &NatMatrix,
    m_after_pre: u64,
    bm: u64,
    rem: &Nat,
    budget: &BitBudget,
) -> Result<Option<(Vec<Nat>, Nat)>, EvalError> {
    if !plan.timer_decoupled || k_stop == 0 || rem.to_u64().is_some_and(|r| r < 2) {
        return Ok(None);
    }
    let (q_nat, _) = k.div_rem_u64(k_stop as u64);
    if q_nat.to_u64().is_some_and(|q| q < 2) {
        return Ok(None);
    }
    let mut body_out_mask = 0u64;
    for r in 0..plan.body_width {
        for c in 0..plan.body_width {
            if ((bm >> c) & 1) != 0 && !body_kstop.get(r, c).is_zero() {
                body_out_mask |= 1u64 << r;
                break;
            }
        }
    }
    let mut m_after_call = m_after_pre;
    for (li, &pv) in plan.local_to_parent.iter().enumerate() {
        if ((body_out_mask >> li) & 1) != 0 {
            m_after_call |= 1u64 << pv;
        } else {
            m_after_call &= !(1u64 << pv);
        }
    }
    if let Some(c) = plan.counter {
        m_after_call |= 1u64 << c;
    }
    let (m_post, m_out) = compile_ops_face(&plan.post_ops, plan.width, m_after_call);
    let timer_bit = 1u64 << plan.timer;
    if (m_out & !timer_bit) != (m_in & !timer_bit) {
        return Ok(None);
    }
    let jump = q_nat.min_ref(rem).clone();
    let b_call = plan.embed_call_matrix(body_kstop, Nat::ONE, Nat::from_u64(k_stop as u64));
    let b_aug = m_post.mul_mat(&b_call.mul_mat(m_pre, budget)?, budget)?;
    let mut aug = state.to_vec();
    aug[plan.timer] = Nat::ONE;
    let mut next_state = match pool {
        Some(p) => p.eval_matrix_power_cached_ephemeral(&b_aug, &aug, &jump)?,
        None => b_aug.apply_power(&aug, &jump, budget)?,
    };
    next_state[plan.timer] = k
        .sub_checked(&jump.mul_ref(&Nat::from_u64(k_stop as u64)))
        .unwrap();
    check_state_budget(&next_state, budget)?;
    Ok(Some((next_state, jump)))
}

#[inline]
fn found_result(values: Vec<Nat>, done: Nat) -> EvalResult {
    EvalResult {
        values,
        steps: done.clone(),
        first_zero: StopResult::Found(done),
        terminated: true,
    }
}

/// Evaluate a canonical `L1H1-D0` region with exact R1 finite-phase linear automaton,
/// R2 polynomial/unipotent execution, `GuardTerminating` countdown jump, and O(1) R3 budget cutoff.
pub fn try_eval_l1h1_d0(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    let budget = pool.config().bit_budget;
    if initial.len() != region.width {
        return Err(EvalError::InvalidInput(format!(
            "expected {} inputs, got {}",
            region.width,
            initial.len()
        )));
    }
    if let Some(sv) = stop_var {
        if sv >= region.width {
            return Err(EvalError::InvalidInput(format!(
                "stop_variable {sv} out of range {}",
                region.width
            )));
        }
    }
    check_state_budget(initial, &budget)?;
    if stop_var.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(found_result(initial.to_vec(), Nat::ZERO)));
    }
    if steps.is_zero() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: stop_var.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO)),
            terminated: false,
        }));
    }

    let Some(plan) = pool.get_or_compile_l1h1_d0(region) else {
        return Ok(None);
    };
    try_eval_l1h1_d0_with_plan_opt(Some(pool), &plan, initial, steps, stop_var, &budget)
}

/// Evaluate a precompiled [`L1H1D0Plan`] directly (used by `eval_call_fast` via `RegionSummary`).
pub(crate) fn try_eval_l1h1_d0_with_plan(
    plan: &L1H1D0Plan,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    try_eval_l1h1_d0_with_plan_opt(None, plan, initial, steps, stop_var, budget)
}

fn try_eval_l1h1_d0_with_plan_opt(
    mut pool: Option<&mut Pool>,
    plan: &L1H1D0Plan,
    initial: &[Nat],
    steps: &Nat,
    stop_var: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if initial.len() != plan.width {
        return Err(EvalError::InvalidInput(format!(
            "expected {} inputs, got {}",
            plan.width,
            initial.len()
        )));
    }
    if let Some(sv) = stop_var {
        if sv >= plan.width {
            return Err(EvalError::InvalidInput(format!(
                "stop_variable {sv} out of range {}",
                plan.width
            )));
        }
    }
    check_state_budget(initial, budget)?;
    if stop_var.is_some_and(|sv| initial[sv].is_zero()) {
        return Ok(Some(found_result(initial.to_vec(), Nat::ZERO)));
    }
    if steps.is_zero() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: Nat::ZERO,
            first_zero: stop_var.map_or(StopResult::Never, |_| StopResult::UpTo(Nat::ZERO)),
            terminated: false,
        }));
    }
    let w = plan.width;
    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let (mut cap_lim, mut modulus) = (1u32, 1u32);
    let (mut trace, mut seen) = (
        Vec::<NatMatrix>::new(),
        FxHashMap::<PhaseSig, usize>::default(),
    );
    let mut nonlinear_passes = 0usize;

    while !rem.is_zero() {
        let sig_in = PhaseSig::from_state(&state, cap_lim, modulus);
        if let Some(&cyc_start) = seen.get(&sig_in) {
            return Ok(Some(finish_r1_cycle(
                pool, &state, &trace, cyc_start, &rem, steps, budget,
            )?));
        }

        let m_in = state_mask(&state);
        let (m_pre, m_after_pre) = compile_ops_face(&plan.pre_ops, w, m_in);
        let mut x1 = state.clone();
        step_ops_nat(&plan.pre_ops, &mut x1);
        check_state_budget(&x1, budget)?;

        let k = x1[plan.timer].clone();
        let guard_ok = plan.guard.is_none_or(|g| !x1[g].is_zero());
        if k.is_zero() || !guard_ok {
            let (m_post, _) = compile_ops_face(&plan.post_ops, w, m_after_pre);
            step_ops_nat(&plan.post_ops, &mut x1);
            check_state_budget(&x1, budget)?;
            if trace.len() < MAX_R1_TRACE {
                if let Ok(m_pass) = m_post.mul_mat(&m_pre, budget) {
                    seen.insert(sig_in, trace.len());
                    trace.push(m_pass);
                } else {
                    seen.clear();
                    trace.clear();
                }
            }
            state = x1;
            done = done.add_u64(1);
            rem = rem.sub_u64_checked(1).unwrap();
            if stop_var.is_some_and(|sv| state[sv].is_zero()) {
                return Ok(Some(found_result(state, done)));
            }
            continue;
        }

        let bm = plan.extract_local_mask(m_after_pre);
        let summary = plan.get_or_compile_orbit(bm);

        if let BodyOrbitSummary::Periodic { k0_eff, p_eff, .. } = &*summary {
            let (need_cap, need_mod) = ((*k0_eff).max(1) as u32, *p_eff as u32);
            if need_cap > cap_lim || !modulus.is_multiple_of(need_mod) {
                if let Some(new_mod) = lcm_u32_capped(modulus, need_mod, MAX_PHASE_MODULUS) {
                    (cap_lim, modulus) = (cap_lim.max(need_cap), new_mod);
                    seen.clear();
                    trace.clear();
                }
            }
        }
        if let BodyOrbitSummary::GuardTerminating {
            k_stop,
            prefix_mats,
        } = &*summary
        {
            if let Some((next_state, jump)) = try_gt_countdown_jump(
                pool.as_deref_mut(),
                plan,
                &state,
                &k,
                *k_stop,
                &prefix_mats[*k_stop],
                m_in,
                &m_pre,
                m_after_pre,
                bm,
                &rem,
                budget,
            )? {
                state = next_state;
                done = done.add_ref(&jump);
                rem = rem.sub_checked(&jump).unwrap();
                seen.clear();
                trace.clear();
                if stop_var.is_some_and(|sv| state[sv].is_zero()) {
                    return Ok(Some(found_result(state, done)));
                }
                continue;
            }
        }

        // Resolve pass `t` completely (and check `stop_var`) BEFORE ever rejecting pass `t + 1`.
        let v_in: SmallVec<[Nat; 16]> = plan
            .local_to_parent
            .iter()
            .map(|&pv| x1[pv as usize].clone())
            .collect();
        let Some((v_out, completed)) = summary.apply(&v_in, &k, budget)? else {
            return Ok(None);
        };
        for (val, &pv) in v_out.into_iter().zip(plan.local_to_parent.iter()) {
            x1[pv as usize] = val;
        }
        x1[plan.timer].sub_assign_ref(&completed);
        if let Some(c) = plan.counter {
            x1[c].add_assign_owned(&completed);
        }
        check_state_budget(&x1, budget)?;
        let (m_post, _) = compile_ops_face(&plan.post_ops, w, state_mask(&x1));
        step_ops_nat(&plan.post_ops, &mut x1);
        check_state_budget(&x1, budget)?;

        if let BodyOrbitSummary::Periodic { k0_eff, p_eff, .. } = &*summary {
            if (*k0_eff as u32) <= cap_lim
                && modulus.is_multiple_of(*p_eff as u32)
                && trace.len() < MAX_R1_TRACE
            {
                let sig_now = PhaseSig::from_state(&state, cap_lim, modulus);
                let (ge, idx) = if let Some(ku) = k.to_u64().filter(|&u| (u as usize) < *k0_eff) {
                    (false, ku as usize)
                } else {
                    let rem_k = k.sub_u64_checked(*k0_eff as u64).unwrap();
                    (true, rem_k.div_rem_u64(*p_eff as u64).1 as usize)
                };
                if let Ok(Some(body_mat)) = summary.periodic_matrix(ge, idx, budget) {
                    let m_call = plan.embed_call_matrix(&body_mat, Nat::ZERO, Nat::ONE);
                    if let Ok(mid) = m_call.mul_mat(&m_pre, budget) {
                        if let Ok(m_pass) = m_post.mul_mat(&mid, budget) {
                            seen.insert(sig_now, trace.len());
                            trace.push(m_pass);
                        }
                    }
                }
            }
        } else {
            seen.clear();
            trace.clear();
            nonlinear_passes += 1;
        }

        state = x1;
        done = done.add_u64(1);
        rem = rem.sub_u64_checked(1).unwrap();
        if stop_var.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(Some(found_result(state, done)));
        }
        if nonlinear_passes >= MAX_NONLINEAR_PASSES && !rem.is_zero() {
            return Ok(None);
        }
    }

    Ok(Some(EvalResult {
        values: state,
        steps: done.clone(),
        first_zero: stop_var.map_or(StopResult::Never, |_| StopResult::UpTo(done)),
        terminated: false,
    }))
}

enum SigStep {
    Next(PhaseSig),
    Refine { cap_lim: u32, modulus: u32 },
    Unsupported,
}

fn step_phase_sig(
    plan: &L1H1D0Plan,
    sig: &PhaseSig,
    cap_lim: u32,
    modulus: u32,
    cbudget: &BitBudget,
    used_pure_support_nonlinear: &mut bool,
) -> SigStep {
    let w = plan.width;
    let m_in = sig.support_mask();
    let (m_pre, m_after_pre) = compile_ops_face(&plan.pre_ops, w, m_in);
    let sig1 = sig.step_mat(&m_pre, cap_lim, modulus);
    let k_cap = sig1.cap[plan.timer];
    let guard_ok = plan.guard.is_none_or(|g| sig1.cap[g] > 0);
    if k_cap == 0 || !guard_ok {
        let (m_post, _) = compile_ops_face(&plan.post_ops, w, m_after_pre);
        return SigStep::Next(sig1.step_mat(&m_post, cap_lim, modulus));
    }
    let summary = plan.get_or_compile_orbit(plan.extract_local_mask(m_after_pre));
    match &*summary {
        BodyOrbitSummary::Periodic { k0_eff, p_eff, .. } => {
            let (need_cap, need_mod) = ((*k0_eff).max(1) as u32, *p_eff as u32);
            if need_cap > cap_lim || !modulus.is_multiple_of(need_mod) {
                if *used_pure_support_nonlinear {
                    return SigStep::Unsupported;
                }
                let Some(new_mod) = lcm_u32_capped(modulus, need_mod, MAX_PHASE_MODULUS) else {
                    return SigStep::Unsupported;
                };
                return SigStep::Refine {
                    cap_lim: cap_lim.max(need_cap),
                    modulus: new_mod,
                };
            }
            let (ge, idx) = if (k_cap as usize) < *k0_eff {
                (false, k_cap as usize)
            } else if *p_eff == 1 {
                (true, 0)
            } else {
                let p32 = *p_eff as u32;
                let rem_off = (sig1.rem[plan.timer] % p32 + p32 - (*k0_eff % *p_eff) as u32) % p32;
                (true, rem_off as usize)
            };
            let Ok(Some(body_mat)) = summary.periodic_matrix(ge, idx, cbudget) else {
                return SigStep::Unsupported;
            };
            let m_call = plan.embed_call_matrix(&body_mat, Nat::ZERO, Nat::ONE);
            let sig2 = sig1.step_mat(&m_call, cap_lim, modulus);
            let (m_post, _) = compile_ops_face(&plan.post_ops, w, sig2.support_mask());
            SigStep::Next(sig2.step_mat(&m_post, cap_lim, modulus))
        }
        BodyOrbitSummary::Polynomial(_) | BodyOrbitSummary::Exponential { .. } => {
            if cap_lim != 1 || modulus != 1 {
                return SigStep::Unsupported;
            }
            let Some(out_bm) = summary.constant_positive_support() else {
                return SigStep::Unsupported;
            };
            *used_pure_support_nonlinear = true;
            let mut m2 = m_after_pre & !(1u64 << plan.timer);
            if let Some(c) = plan.counter {
                m2 |= 1u64 << c;
            }
            for (li, &pv) in plan.local_to_parent.iter().enumerate() {
                if ((out_bm >> li) & 1) != 0 {
                    m2 |= 1u64 << pv;
                } else {
                    m2 &= !(1u64 << pv);
                }
            }
            let m3 = step_ops_mask_only(&plan.post_ops, m2) & low_bits_mask(w);
            let cap = (0..w).map(|i| u32::from(((m3 >> i) & 1) != 0)).collect();
            SigStep::Next(PhaseSig {
                cap,
                rem: SmallVec::new(),
            })
        }
        BodyOrbitSummary::GuardTerminating { .. } | BodyOrbitSummary::Fallback => {
            SigStep::Unsupported
        }
    }
}

/// Exact date-only `STOP` oracle for `L1H1-D0` in `(min(x, C), x mod M)` space without BigInts.
pub fn try_first_zero_l1h1_d0(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_var: usize,
) -> Option<StopResult> {
    if initial.len() != region.width || stop_var >= region.width {
        return None;
    }
    if initial[stop_var].is_zero() {
        return Some(StopResult::Found(Nat::ZERO));
    }
    if steps.is_zero() {
        return Some(StopResult::UpTo(Nat::ZERO));
    }
    let plan = pool.get_or_compile_l1h1_d0(region)?;
    let cbudget = compile_budget();
    let (mut cap_lim, mut modulus) = (1u32, 1u32);

    'restart: for _ in 0..8 {
        let mut sig = PhaseSig::from_state(initial, cap_lim, modulus);
        let mut seen: FxHashMap<PhaseSig, usize> = FxHashMap::default();
        let mut used_pure_support_nonlinear = false;

        for step in 1..=MAX_STOP_STEPS {
            if seen.insert(sig.clone(), step - 1).is_some() {
                return Some(StopResult::Never);
            }
            sig = match step_phase_sig(
                &plan,
                &sig,
                cap_lim,
                modulus,
                &cbudget,
                &mut used_pure_support_nonlinear,
            ) {
                SigStep::Next(nxt) => nxt,
                SigStep::Refine {
                    cap_lim: nc,
                    modulus: nm,
                } => {
                    (cap_lim, modulus) = (nc, nm);
                    continue 'restart;
                }
                SigStep::Unsupported => return None,
            };

            let step_nat = Nat::from_u64(step as u64);
            if sig.cap[stop_var] == 0 {
                return Some(if &step_nat <= steps {
                    StopResult::Found(step_nat)
                } else {
                    StopResult::UpTo(steps.clone())
                });
            }
            if &step_nat == steps {
                return Some(if seen.contains_key(&sig) {
                    StopResult::Never
                } else {
                    StopResult::UpTo(steps.clone())
                });
            }
        }
        return None;
    }
    None
}

/// Build an exact periodic/pre-periodic `ChildOrbit` for `stop_var` on an `L1H1-D0` plan.
pub(crate) fn build_l1h1_d0_support_orbit(
    plan: &L1H1D0Plan,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ChildOrbit> {
    if initial.len() != plan.width || stop_var >= plan.width {
        return None;
    }
    let cbudget = compile_budget();
    let (mut cap_lim, mut modulus) = (1u32, 1u32);
    'restart: for _ in 0..8 {
        let mut sig = PhaseSig::from_state(initial, cap_lim, modulus);
        let mut seen: FxHashMap<PhaseSig, usize> = FxHashMap::default();
        let mut zeros = Vec::new();
        let mut used_pure_support_nonlinear = false;

        for step in 0..256 {
            if let Some(&prior) = seen.get(&sig) {
                return Some(ChildOrbit {
                    prefix: prior,
                    zeros,
                });
            }
            seen.insert(sig.clone(), step);
            zeros.push(sig.cap[stop_var] == 0);
            sig = match step_phase_sig(
                plan,
                &sig,
                cap_lim,
                modulus,
                &cbudget,
                &mut used_pure_support_nonlinear,
            ) {
                SigStep::Next(nxt) => nxt,
                SigStep::Refine {
                    cap_lim: nc,
                    modulus: nm,
                } => {
                    (cap_lim, modulus) = (nc, nm);
                    continue 'restart;
                }
                SigStep::Unsupported => return None,
            };
        }
        return None;
    }
    None
}

fn eval_row_const(
    mat: &NatMatrix,
    row: usize,
    vals: &[Option<Nat>],
    budget: &BitBudget,
) -> Result<Option<Nat>, EvalError> {
    let w = mat.rows;
    let mut acc = Nat::ZERO;
    for (c, val) in vals.iter().enumerate().take(w) {
        let coef = mat.get(row, c);
        if coef.is_zero() {
            continue;
        }
        let Some(v) = val else {
            return Ok(None);
        };
        let prod = coef.mul_ref(v);
        acc.add_assign_owned(&prod);
        budget.check_value_bits(acc.bit_len())?;
    }
    Ok(Some(acc))
}

fn timer_dependency_cone(plan: &L1H1D0Plan, region: &RegionIr) -> u64 {
    let mut cone = 1u64 << plan.timer;
    loop {
        let prev = cone;
        for op in plan.pre_ops.iter().chain(&plan.post_ops) {
            if op.target_slice().iter().any(|&t| ((cone >> t) & 1) != 0) {
                for &s in op.src_slice() {
                    cone |= 1u64 << s;
                }
            }
        }
        for item in &region.items {
            if let blind_ir::RegionItem::CallNode {
                timer,
                counter,
                child,
                local_to_parent: l2p,
                ..
            } = item
            {
                if counter.is_some_and(|c| ((cone >> c) & 1) != 0) {
                    cone |= 1u64 << *timer;
                }
                if l2p.iter().any(|&pv| ((cone >> pv) & 1) != 0) {
                    if let Some(ops) = child.flat_ops() {
                        for op in ops {
                            if op
                                .target_slice()
                                .iter()
                                .any(|&lt| ((cone >> l2p[lt as usize]) & 1) != 0)
                            {
                                for &ls in op.src_slice() {
                                    cone |= 1u64 << l2p[ls as usize];
                                }
                            }
                        }
                    }
                }
            }
        }
        if cone == prev {
            break;
        }
    }
    cone
}

/// Compile an exact `k`-pass `NatMatrix` for an unguarded R1-`Periodic` `L1H1-D0` plan
/// when the timer dependency cone has known constant values in `sub_vals`.
pub(crate) fn compile_l1h1_d0_k_pass_matrix(
    plan: &L1H1D0Plan,
    region: &RegionIr,
    sub_vals: &[Option<Nat>],
    k: &Nat,
    budget: &BitBudget,
) -> Result<Option<NatMatrix>, EvalError> {
    if region.has_guards || plan.guard.is_some() || sub_vals.len() != plan.width {
        return Ok(None);
    }
    let w = plan.width;
    let body_summary = plan.get_or_compile_orbit(low_bits_mask(plan.body_width));
    let BodyOrbitSummary::Periodic { k0_eff, p_eff, .. } = &*body_summary else {
        return Ok(None);
    };
    let m_pre = NatMatrix::from_d0_ops(&plan.pre_ops, w);
    let m_post = NatMatrix::from_d0_ops(&plan.post_ops, w);
    let cone = timer_dependency_cone(plan, region);
    let cone_vars: Vec<usize> = (0..w).filter(|&i| ((cone >> i) & 1) != 0).collect();

    let mut cur_vals = sub_vals.to_vec();
    let mut trace: Vec<NatMatrix> = Vec::new();
    let mut seen: FxHashMap<Vec<Option<Nat>>, usize> = FxHashMap::default();
    let k_u64 = k.to_u64();

    for step in 0..32usize {
        if k_u64 == Some(step as u64) {
            let mut acc = NatMatrix::identity(w);
            for m in &trace {
                acc = m.mul_mat(&acc, budget)?;
            }
            return Ok(Some(acc));
        }
        let key: Vec<Option<Nat>> = cone_vars.iter().map(|&i| cur_vals[i].clone()).collect();
        if let Some(&cyc_start) = seen.get(&key) {
            let mut m_pref = NatMatrix::identity(w);
            for m in &trace[..cyc_start] {
                m_pref = m.mul_mat(&m_pref, budget)?;
            }
            let cyc_len = trace.len() - cyc_start;
            let mut m_cyc = NatMatrix::identity(w);
            for m in &trace[cyc_start..] {
                m_cyc = m.mul_mat(&m_cyc, budget)?;
            }
            let rem = k.sub_u64_checked(cyc_start as u64).unwrap();
            let (q, r) = rem.div_rem_u64(cyc_len as u64);
            let mut acc = if q.is_zero() {
                m_pref
            } else {
                m_cyc.pow(&q, budget)?.mul_mat(&m_pref, budget)?
            };
            for m in trace.iter().skip(cyc_start).take(r as usize) {
                acc = m.mul_mat(&acc, budget)?;
            }
            return Ok(Some(acc));
        }
        let Some(kt) = eval_row_const(&m_pre, plan.timer, &cur_vals, budget)? else {
            return Ok(None);
        };
        let m_call = if kt.is_zero() {
            NatMatrix::identity(w)
        } else {
            let (ge, idx) = if let Some(ku) = kt.to_u64().filter(|&u| (u as usize) < *k0_eff) {
                (false, ku as usize)
            } else {
                let rem_k = kt.sub_u64_checked(*k0_eff as u64).unwrap();
                (true, rem_k.div_rem_u64(*p_eff as u64).1 as usize)
            };
            let Some(body_mat) = body_summary.periodic_matrix(ge, idx, budget)? else {
                return Ok(None);
            };
            plan.embed_call_matrix(&body_mat, Nat::ZERO, Nat::ONE)
        };
        let m_pass = m_post.mul_mat(&m_call.mul_mat(&m_pre, budget)?, budget)?;
        seen.insert(key, trace.len());
        let mut next_vals = Vec::with_capacity(w);
        for r in 0..w {
            let nv = eval_row_const(&m_pass, r, &cur_vals, budget)?;
            if nv.as_ref().is_some_and(|v| v.bit_len() > 512) {
                return Ok(None);
            }
            next_vals.push(nv);
        }
        trace.push(m_pass);
        cur_vals = next_vals;
    }
    if k_u64 == Some(trace.len() as u64) {
        let mut acc = NatMatrix::identity(w);
        for m in &trace {
            acc = m.mul_mat(&acc, budget)?;
        }
        return Ok(Some(acc));
    }
    Ok(None)
}
