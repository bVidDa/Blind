//! Outer execution (`try_eval_l1h1_d0`) and date-only STOP oracle (`try_first_zero_l1h1_d0`)
//! for canonical single-CALL delta-free `L1H1-D0` regions.

use blind_bigint::{BitBudget, Nat};
use blind_ir::RegionIr;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::NatMatrix;
use crate::literal::{check_state_budget, step_ops_nat};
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
    let mut next_state = b_aug.apply_power(&aug, &jump, budget)?;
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
                &state, &trace, cyc_start, &rem, steps, &budget,
            )?));
        }

        let m_in = state_mask(&state);
        let (m_pre, m_after_pre) = compile_ops_face(&plan.pre_ops, w, m_in);
        let mut x1 = state.clone();
        step_ops_nat(&plan.pre_ops, &mut x1);
        check_state_budget(&x1, &budget)?;

        let k = x1[plan.timer].clone();
        let guard_ok = plan.guard.is_none_or(|g| !x1[g].is_zero());
        if k.is_zero() || !guard_ok {
            let (m_post, _) = compile_ops_face(&plan.post_ops, w, m_after_pre);
            step_ops_nat(&plan.post_ops, &mut x1);
            check_state_budget(&x1, &budget)?;
            if trace.len() < MAX_R1_TRACE {
                if let Ok(m_pass) = m_post.mul_mat(&m_pre, &budget) {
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
                &plan,
                &state,
                &k,
                *k_stop,
                &prefix_mats[*k_stop],
                m_in,
                &m_pre,
                m_after_pre,
                bm,
                &rem,
                &budget,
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
        let Some((v_out, completed)) = summary.apply(&v_in, &k, &budget)? else {
            return Ok(None);
        };
        for (val, &pv) in v_out.into_iter().zip(plan.local_to_parent.iter()) {
            x1[pv as usize] = val;
        }
        x1[plan.timer].sub_assign_ref(&completed);
        if let Some(c) = plan.counter {
            x1[c].add_assign_owned(&completed);
        }
        check_state_budget(&x1, &budget)?;
        let (m_post, _) = compile_ops_face(&plan.post_ops, w, state_mask(&x1));
        step_ops_nat(&plan.post_ops, &mut x1);
        check_state_budget(&x1, &budget)?;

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
                if let Ok(Some(body_mat)) = summary.periodic_matrix(ge, idx, &budget) {
                    let m_call = plan.embed_call_matrix(&body_mat, Nat::ZERO, Nat::ONE);
                    if let Ok(mid) = m_call.mul_mat(&m_pre, &budget) {
                        if let Ok(m_pass) = m_post.mul_mat(&mid, &budget) {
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
    let (w, cbudget) = (plan.width, compile_budget());
    let (mut cap_lim, mut modulus) = (1u32, 1u32);

    'restart: for _ in 0..8 {
        let mut sig = PhaseSig::from_state(initial, cap_lim, modulus);
        let mut seen: FxHashMap<PhaseSig, usize> = FxHashMap::default();
        let mut used_pure_support_nonlinear = false;

        for step in 1..=MAX_STOP_STEPS {
            if seen.insert(sig.clone(), step - 1).is_some() {
                return Some(StopResult::Never);
            }
            let m_in = sig.support_mask();
            let (m_pre, m_after_pre) = compile_ops_face(&plan.pre_ops, w, m_in);
            let sig1 = sig.step_mat(&m_pre, cap_lim, modulus);
            let k_cap = sig1.cap[plan.timer];
            let guard_ok = plan.guard.is_none_or(|g| sig1.cap[g] > 0);

            sig = if k_cap == 0 || !guard_ok {
                let (m_post, _) = compile_ops_face(&plan.post_ops, w, m_after_pre);
                sig1.step_mat(&m_post, cap_lim, modulus)
            } else {
                let summary = plan.get_or_compile_orbit(plan.extract_local_mask(m_after_pre));
                match &*summary {
                    BodyOrbitSummary::Periodic { k0_eff, p_eff, .. } => {
                        let (need_cap, need_mod) = ((*k0_eff).max(1) as u32, *p_eff as u32);
                        if need_cap > cap_lim || !modulus.is_multiple_of(need_mod) {
                            if used_pure_support_nonlinear {
                                return None;
                            }
                            modulus = lcm_u32_capped(modulus, need_mod, MAX_PHASE_MODULUS)?;
                            cap_lim = cap_lim.max(need_cap);
                            continue 'restart;
                        }
                        let (ge, idx) = if (k_cap as usize) < *k0_eff {
                            (false, k_cap as usize)
                        } else if *p_eff == 1 {
                            (true, 0)
                        } else {
                            let p32 = *p_eff as u32;
                            let rem_off = (sig1.rem[plan.timer] % p32 + p32
                                - (*k0_eff % *p_eff) as u32)
                                % p32;
                            (true, rem_off as usize)
                        };
                        let body_mat = summary.periodic_matrix(ge, idx, &cbudget).ok()??;
                        let m_call = plan.embed_call_matrix(&body_mat, Nat::ZERO, Nat::ONE);
                        let sig2 = sig1.step_mat(&m_call, cap_lim, modulus);
                        let (m_post, _) = compile_ops_face(&plan.post_ops, w, sig2.support_mask());
                        sig2.step_mat(&m_post, cap_lim, modulus)
                    }
                    BodyOrbitSummary::Polynomial(_) | BodyOrbitSummary::Exponential { .. } => {
                        if cap_lim != 1 || modulus != 1 {
                            return None;
                        }
                        let out_bm = summary.constant_positive_support()?;
                        used_pure_support_nonlinear = true;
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
                        PhaseSig {
                            cap,
                            rem: SmallVec::new(),
                        }
                    }
                    BodyOrbitSummary::GuardTerminating { .. } | BodyOrbitSummary::Fallback => {
                        return None;
                    }
                }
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
