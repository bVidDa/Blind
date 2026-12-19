use super::*;

fn eval_nonneg_affine_budget(
    u: &SignedInt,
    c: &SignedInt,
    q: &Nat,
    budget: &BitBudget,
) -> Result<Nat, EvalError> {
    let u_nat = u
        .to_nat()
        .ok_or_else(|| EvalError::InvalidInput("negative slope".into()))?;
    let uq = if u_nat.is_zero() {
        Nat::ZERO
    } else {
        q.checked_mul_budget(&u_nat, budget)?
    };
    let val = if c.is_negative() {
        uq.sub_checked(&c.neg_ref().to_nat().unwrap_or(Nat::ZERO))
            .ok_or_else(|| EvalError::InvalidInput("epoch underflow".into()))?
    } else {
        uq.add_ref(&c.to_nat().unwrap_or(Nat::ZERO))
    };
    budget.check_value_bits(val.bit_len())?;
    Ok(val)
}

fn eval_epoch_state_budget(
    pm: &ParsedMode,
    q: &Nat,
    j: &Nat,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    let mut out = Vec::with_capacity(pm.a.len());
    for w in 0..pm.a.len() {
        let base = eval_nonneg_affine_budget(&pm.a[w], &pm.b[w], q, budget)?;
        let val = if j.is_zero() || pm.sweep_delta[w].is_zero() {
            base
        } else if pm.sweep_delta[w].is_negative() {
            let sub = j.checked_mul_budget(
                &pm.sweep_delta[w].neg_ref().to_nat().unwrap_or(Nat::ZERO),
                budget,
            )?;
            base.sub_checked(&sub)
                .ok_or_else(|| EvalError::InvalidInput("sweep underflow".into()))?
        } else {
            base.add_ref(
                &j.checked_mul_budget(&pm.sweep_delta[w].to_nat().unwrap_or(Nat::ZERO), budget)?,
            )
        };
        budget.check_value_bits(val.bit_len())?;
        out.push(val);
    }
    Ok(out)
}

/// Evaluate `T^{steps}(initial)` in exact `O(log T)` arithmetic via a verified
/// `ModularEpochReturn` automaton, checking `BitBudget` before every jump.
pub fn try_eval_modular_epoch(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || initial.len() != width || steps.is_zero() {
        return Ok(None);
    }
    check_state_budget(initial, budget)?;
    if let Some(sv) = stop_variable {
        if sv >= width {
            return Ok(None);
        }
        if initial[sv].is_zero() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: Nat::ZERO,
                first_zero: StopResult::Found(Nat::ZERO),
                terminated: true,
            }));
        }
    }
    let Some((cert, mut q, parsed)) = discover_modular_epoch(ops, width, initial, stop_variable)
    else {
        return Ok(None);
    };
    let stop_res = StopResult::Never;
    let t0_nat = Nat::from_u64(cert.prefix_steps as u64);
    let mut st = initial.to_vec();
    if steps <= &t0_nat {
        for _ in 0..steps.to_usize().unwrap() {
            step_ops_nat(ops, &mut st);
            check_state_budget(&st, budget)?;
        }
        return Ok(Some(EvalResult {
            values: st,
            steps: steps.clone(),
            first_zero: stop_res,
            terminated: false,
        }));
    }
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        check_state_budget(&st, budget)?;
    }

    let (mut rem, mut mode, mut jumps) =
        (steps.sub_checked(&t0_nat).unwrap(), cert.init_mode, 0usize);
    while !rem.is_zero() {
        if jumps >= MAX_EPOCH_JUMPS {
            return Ok(None);
        }
        jumps += 1;
        let (m, pm) = (&cert.modes[mode], &parsed[mode]);
        let sweep_len = eval_nonneg_affine_budget(
            &s_u64(m.sweep_a),
            &SignedInt::from_i64(m.sweep_b),
            &q,
            budget,
        )?;
        let epoch_len = sweep_len.add_ref(&Nat::from_u64(m.bounce_len as u64));
        if rem < epoch_len {
            let values = if rem <= sweep_len {
                eval_epoch_state_budget(pm, &q, &rem, budget)?
            } else {
                let mut cur = eval_epoch_state_budget(pm, &q, &sweep_len, budget)?;
                for _ in 0..rem.sub_checked(&sweep_len).unwrap().to_usize().unwrap() {
                    step_ops_nat(ops, &mut cur);
                    check_state_budget(&cur, budget)?;
                }
                cur
            };
            return Ok(Some(EvalResult {
                values,
                steps: steps.clone(),
                first_zero: stop_res,
                terminated: false,
            }));
        }
        let _ = eval_epoch_state_budget(pm, &q, &Nat::ZERO, budget)?;
        let mut bounce_st = eval_epoch_state_budget(pm, &q, &sweep_len, budget)?;
        if budget.max_value_bits.is_some() && m.bounce_len > 1 {
            for _ in 1..m.bounce_len {
                step_ops_nat(ops, &mut bounce_st);
                check_state_budget(&bounce_st, budget)?;
            }
        }
        let next_q = eval_nonneg_affine_budget(
            &s_u64(m.next_q_alpha),
            &SignedInt::from_i64(m.next_q_beta),
            &q,
            budget,
        )?;
        let _ = eval_epoch_state_budget(&parsed[m.next_mode], &next_q, &Nat::ZERO, budget)?;
        rem = rem.sub_checked(&epoch_len).unwrap();
        q = next_q;
        mode = m.next_mode;
    }
    let values = eval_epoch_state_budget(&parsed[mode], &q, &Nat::ZERO, budget)?;
    Ok(Some(EvalResult {
        values,
        steps: steps.clone(),
        first_zero: stop_res,
        terminated: false,
    }))
}
