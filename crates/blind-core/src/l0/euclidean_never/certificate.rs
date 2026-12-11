use super::*;

/// Discover an independently verifiable `EuclideanNeverCert` proving `state[stop_var] > 0` forever.
#[must_use]
pub fn try_prove_never_euclidean(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<EuclideanNeverCert> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let eff =
        resolve_ro_guards_for_state(&component_for_var(ops, width, stop_var)?, width, initial);
    if eff.is_empty() || !matches!(classify_l0_topology(&eff, width), L0Topology::GeneralL0) {
        return None;
    }
    let plan = compile_euclidean_component(&eff, width, false)?;
    let cx0 = core_vec(&plan.core_vars, initial);
    let (
        _,
        EucLeafKind::Descent {
            transient,
            rule,
            sawtooth,
        },
    ) = plan.leaves.iter().find(|(c, _)| c.matches_nat(&cx0))?
    else {
        return None;
    };
    let budget = BitBudget::unbounded();
    let mut state = initial.to_vec();
    if !step_lit_pos(&eff, &mut state, stop_var, *transient) {
        return None;
    }
    let s0_saved = state.clone();
    let q1 = rule
        .exact_exit_steps(&core_vec(&plan.core_vars, &state))
        .unwrap_or(Nat::ZERO);
    if !q1.is_zero()
        && (!rule
            .apply_steps(&plan.core_vars, &plan.sink_vars, &mut state, &q1, &budget)
            .ok()?
            || state[stop_var].is_zero())
    {
        return None;
    }
    let spec = EuclideanConeSpec {
        core_vars: plan.core_vars.to_vec(),
        zero_mask: rule.cone.zero_mask,
        pos_mask: rule.cone.pos_mask,
        ineqs: cone_to_ineqs_vec(&rule.cone),
    };
    let mut hist = vec![state.clone()];
    for post in 1u8..=6 {
        step_ops_nat(&eff, &mut state);
        if state[stop_var].is_zero() {
            return None;
        }
        let lat = latched_pos_mask(&plan.core_vars, plan.never_src_mask, &state);
        if post <= 4 && core_matches_masked(&plan.core_vars, &state, &s0_saved, lat) {
            let cert = EuclideanNeverCert {
                stop_var,
                transient_steps: *transient as u8,
                descent: spec,
                terminal: EuclideanTerminalKind::SawtoothCycle {
                    post_steps_1: post,
                    post_steps_2: None,
                },
                descent_steps: q1.to_decimal_string(),
            };
            return verify_euclidean_never_cert(ops, width, initial, &cert).then_some(cert);
        }
        if let Some(pi) = (0..hist.len())
            .rev()
            .find(|&i| core_matches_masked(&plan.core_vars, &state, &hist[i], lat))
        {
            let period = hist.len() - pi;
            if pi <= 4 && (1..=3).contains(&period) {
                let cert = EuclideanNeverCert {
                    stop_var,
                    transient_steps: *transient as u8,
                    descent: spec,
                    terminal: EuclideanTerminalKind::Periodic {
                        post_steps: pi as u8,
                        period: period as u8,
                    },
                    descent_steps: q1.to_decimal_string(),
                };
                return verify_euclidean_never_cert(ops, width, initial, &cert).then_some(cert);
            }
        }
        hist.push(state.clone());
        if *sawtooth && post <= 4 && rule.cone.matches_nat(&core_vec(&plan.core_vars, &state)) {
            let anchor = state.clone();
            let q2 = rule.exact_exit_steps(&core_vec(&plan.core_vars, &anchor))?;
            if !rule
                .apply_steps(&plan.core_vars, &plan.sink_vars, &mut state, &q2, &budget)
                .ok()?
                || state[stop_var].is_zero()
            {
                return None;
            }
            for p2 in 1u8..=4 {
                step_ops_nat(&eff, &mut state);
                if state[stop_var].is_zero() {
                    return None;
                }
                let lat2 = latched_pos_mask(&plan.core_vars, plan.never_src_mask, &state);
                if core_matches_masked(&plan.core_vars, &state, &anchor, lat2) {
                    let cert = EuclideanNeverCert {
                        stop_var,
                        transient_steps: *transient as u8,
                        descent: spec,
                        terminal: EuclideanTerminalKind::SawtoothCycle {
                            post_steps_1: post,
                            post_steps_2: Some(p2),
                        },
                        descent_steps: q1.to_decimal_string(),
                    };
                    return verify_euclidean_never_cert(ops, width, initial, &cert).then_some(cert);
                }
            }
            return None;
        }
    }
    None
}

/// Completely independent micro-verifier for `EuclideanNeverCert`.
#[must_use]
pub fn verify_euclidean_never_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &EuclideanNeverCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.transient_steps > 4
    {
        return false;
    }
    let Some(comp) = component_for_var(ops, width, sv) else {
        return false;
    };
    let eff = resolve_ro_guards_for_state(&comp, width, initial);
    if eff.is_empty() {
        return false;
    }
    let _guard = WorkBudgetReset::new(EUC_WORK_BUDGET);
    let (core_vars, sink_vars, never_src_mask) = split_core_and_sinks(&eff, width);
    if cert.descent.core_vars != core_vars.as_slice() {
        return false;
    }
    let k = core_vars.len();
    let Some(cone) = cone_from_spec(
        k,
        cert.descent.zero_mask,
        cert.descent.pos_mask,
        &cert.descent.ineqs,
    ) else {
        return false;
    };
    let Some(leaf) = step_cone_single_leaf(&eff, width, &core_vars, &sink_vars, &cone) else {
        return false;
    };
    let Some(rule) = DescentRule::from_pass_out(&leaf, k) else {
        return false;
    };
    let Ok(q_cert) = Nat::from_decimal_str(&cert.descent_steps) else {
        return false;
    };
    let budget = BitBudget::unbounded();
    let mut state = initial.to_vec();
    if !step_lit_pos(&eff, &mut state, sv, cert.transient_steps as usize) {
        return false;
    }
    let s0_saved = state.clone();
    if !q_cert.is_zero()
        && (!matches!(
            rule.apply_steps(&core_vars, &sink_vars, &mut state, &q_cert, &budget),
            Ok(true)
        ) || state[sv].is_zero())
    {
        return false;
    }
    let check_match = |now: &[Nat], target: &[Nat]| -> bool {
        let lat = latched_pos_mask(&core_vars, never_src_mask, target);
        core_matches_masked(&core_vars, now, target, lat)
            && sink_vars.iter().all(|&s| now[s] >= target[s])
    };
    match cert.terminal {
        EuclideanTerminalKind::Periodic { post_steps, period } => {
            if post_steps > 4
                || !(1..=3).contains(&period)
                || !step_lit_pos(&eff, &mut state, sv, post_steps as usize)
            {
                return false;
            }
            let anchor = state.clone();
            step_lit_pos(&eff, &mut state, sv, period as usize) && check_match(&state, &anchor)
        }
        EuclideanTerminalKind::SawtoothCycle {
            post_steps_1,
            post_steps_2,
        } => {
            if post_steps_1 == 0
                || post_steps_1 > 4
                || !step_lit_pos(&eff, &mut state, sv, post_steps_1 as usize)
            {
                return false;
            }
            match post_steps_2 {
                None => check_match(&state, &s0_saved),
                Some(p2) => {
                    if p2 == 0 || p2 > 4 {
                        return false;
                    }
                    let anchor = state.clone();
                    let Some(q2) = rule.exact_exit_steps(&core_vec(&core_vars, &anchor)) else {
                        return false;
                    };
                    matches!(
                        rule.apply_steps(&core_vars, &sink_vars, &mut state, &q2, &budget),
                        Ok(true)
                    ) && !state[sv].is_zero()
                        && step_lit_pos(&eff, &mut state, sv, p2 as usize)
                        && check_match(&state, &anchor)
                }
            }
        }
    }
}
