use super::*;

/// Discover an independently verifiable `GeometricNeverCert` proving `state[stop_var] > 0` forever.
#[must_use]
pub fn try_prove_never_geometric(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<GeometricNeverCert> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let eff =
        resolve_ro_guards_for_state(&component_for_var(ops, width, stop_var)?, width, initial);
    if eff.is_empty() || !matches!(classify_l0_topology(&eff, width), L0Topology::GeneralL0) {
        return None;
    }
    let plan = compile_geometric_component(&eff, width, false)?;
    let cx0 = core_vec(&plan.core_vars, initial);
    let (_, kind) = plan.leaves.iter().find(|(c, _)| c.matches_nat(&cx0))?;
    let (mut state, mut sat_steps) = (initial.to_vec(), 0u64);
    let term: &SatTerminal = match kind {
        GeoLeafKind::Terminal(t) => t,
        GeoLeafKind::Transient {
            transient,
            plan: tr,
        } => {
            if !step_lit_pos(&eff, &mut state, stop_var, *transient) {
                return None;
            }
            sat_steps += *transient as u64;
            let cx = core_vec(&plan.core_vars, &state);
            if tr.trans_cone.matches_nat(&cx) {
                if tr
                    .dec_expr
                    .eval_nat_nonneg(&cx)
                    .unwrap_or(Nat::ZERO)
                    .is_zero()
                {
                    return None;
                }
                let gap0 = tr.exit_ineq.eval_nat_nonneg(&cx).unwrap_or(Nat::ZERO);
                let cap = ((tr.stride as u64) * (gap0.bit_len() + 6)).min(MAX_GEO_VERIFY_STEPS);
                while tr
                    .trans_cone
                    .matches_nat(&core_vec(&plan.core_vars, &state))
                {
                    if sat_steps >= cap {
                        return None;
                    }
                    step_ops_nat(&eff, &mut state);
                    sat_steps += 1;
                    if state[stop_var].is_zero() {
                        return None;
                    }
                }
            }
            &tr.exits
                .iter()
                .find(|(c, _)| c.matches_nat(&core_vec(&plan.core_vars, &state)))?
                .1
        }
    };
    let (settle, term_cert) = match term {
        SatTerminal::AffineDrift { settle, rule } => (
            *settle,
            SaturatedTerminalCert::AffineDrift {
                core_vars: plan.core_vars.to_vec(),
                zero_mask: rule.cone.zero_mask,
                pos_mask: rule.cone.pos_mask,
                ineqs: cone_to_ineqs_vec(&rule.cone),
                period: rule.period as u8,
            },
        ),
        SatTerminal::LinearMatrix { settle, cone, .. } => (
            *settle,
            SaturatedTerminalCert::LinearMatrix {
                core_vars: plan.core_vars.to_vec(),
                zero_mask: cone.zero_mask,
                pos_mask: cone.pos_mask,
                ineqs: cone_to_ineqs_vec(cone),
            },
        ),
        SatTerminal::Periodic { .. } => return None,
    };
    if !step_lit_pos(&eff, &mut state, stop_var, settle) {
        return None;
    }
    sat_steps += settle as u64;
    if sat_steps > MAX_GEO_VERIFY_STEPS {
        return None;
    }
    let cert = GeometricNeverCert {
        stop_var,
        saturation_steps: sat_steps,
        terminal: term_cert,
    };
    verify_geometric_never_cert(ops, width, initial, &cert).then_some(cert)
}

/// Completely independent micro-verifier for `GeometricNeverCert`.
#[must_use]
pub fn verify_geometric_never_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &GeometricNeverCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.saturation_steps > MAX_GEO_VERIFY_STEPS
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
    let mut state = initial.to_vec();
    if !step_lit_pos(&eff, &mut state, sv, cert.saturation_steps as usize) {
        return false;
    }
    let _guard = WorkBudgetReset::new(GEO_WORK_BUDGET);
    let (core_vars, sink_vars, _) = split_core_and_sinks(&eff, width);
    let k = core_vars.len();
    match &cert.terminal {
        SaturatedTerminalCert::AffineDrift {
            core_vars: cv,
            zero_mask,
            pos_mask,
            ineqs,
            period,
        } => {
            if cv.as_slice() != core_vars.as_slice() || !(*period == 1 || *period == 2) {
                return false;
            }
            let Some(cone) = cone_from_spec(k, *zero_mask, *pos_mask, ineqs) else {
                return false;
            };
            if !cone.matches_nat(&core_vec(&core_vars, &state))
                || build_affine_drift_rule(
                    &eff,
                    width,
                    &core_vars,
                    &sink_vars,
                    &cone,
                    *period as usize,
                )
                .is_none()
            {
                return false;
            }
            step_lit_pos(&eff, &mut state, sv, (*period as usize).saturating_sub(1))
        }
        SaturatedTerminalCert::LinearMatrix {
            core_vars: cv,
            zero_mask,
            pos_mask,
            ineqs,
        } => {
            if cv.as_slice() != core_vars.as_slice() {
                return false;
            }
            let Some(cone) = cone_from_spec(k, *zero_mask, *pos_mask, ineqs) else {
                return false;
            };
            if !cone.matches_nat(&core_vec(&core_vars, &state)) {
                return false;
            }
            let Some((l1, _)) =
                step_cone_period_single(&eff, width, &core_vars, &sink_vars, &cone, 1)
            else {
                return false;
            };
            let mc: Vec<_> = l1
                .core
                .iter()
                .map(|e| e.mask_zeros(cone.zero_mask, k))
                .collect();
            let ms: Vec<_> = l1
                .sinks
                .iter()
                .map(|e| e.mask_zeros(cone.zero_mask, k))
                .collect();
            let Some(mat) = build_full_nat_matrix(width, &core_vars, &sink_vars, &mc, &ms) else {
                return false;
            };
            SupportGraph::new(SupportMatrix::from_nat_matrix(&mat))
                .first_zero(&MaskKey::from_state(&state), sv)
                == StopResult::Never
        }
    }
}
