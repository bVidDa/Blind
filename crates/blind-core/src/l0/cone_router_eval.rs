//! Exact `O(log T)` evaluator for higher-period (`p in 3..=8`) single-branch homogeneous
//! cone cycles discovered by `cone_router::discover_cone_cycle_witness`.

use blind_bigint::{BitBudget, LimitError, Nat, SignedInt};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    build_full_nat_matrix, split_core_and_sinks, LinExpr, MAX_CORE_VARS,
};
use crate::l0::cone_router::discover_cone_cycle_witness;
use crate::l0::parametric_util::{build_var_indices, resolve_ro_guards_for_state, WorkBudgetReset};
use crate::l0::resources::{mk_res, stopped_res};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const ROUTER_EVAL_WORK_BUDGET: u32 = 16_000;
const MAX_ROUTER_EVAL_WIDTH: usize = 16;

fn check_signed_budget(v: &SignedInt, budget: &BitBudget) -> Result<u64, EvalError> {
    let bits = v.to_bigint().bits();
    if let Some(limit) = budget.max_value_bits {
        if bits > limit {
            return Err(EvalError::Budget(LimitError::ValueBitsExceeded {
                bits,
                limit,
            }));
        }
    }
    Ok(bits)
}

fn signed_mat_mul(
    a: &[SignedInt],
    b: &[SignedInt],
    n: usize,
    budget: &BitBudget,
) -> Result<Vec<SignedInt>, EvalError> {
    let mut out = vec![SignedInt::ZERO; n * n];
    let mut total_bits = 0u64;
    for r in 0..n {
        for c in 0..n {
            let mut acc = SignedInt::ZERO;
            for k in 0..n {
                let ark = &a[r * n + k];
                let bkc = &b[k * n + c];
                if !ark.is_zero() && !bkc.is_zero() {
                    acc = acc.add_ref(&ark.mul_ref(bkc));
                }
            }
            total_bits = total_bits.saturating_add(check_signed_budget(&acc, budget)?);
            out[r * n + c] = acc;
        }
    }
    budget.check_matrix_bits(total_bits)?;
    Ok(out)
}

fn signed_mat_vec(
    m: &[SignedInt],
    v: &[SignedInt],
    n: usize,
    budget: &BitBudget,
) -> Result<Vec<SignedInt>, EvalError> {
    let mut out = Vec::with_capacity(n);
    for r in 0..n {
        let mut acc = SignedInt::ZERO;
        for (c, vc) in v.iter().enumerate().take(n) {
            let mrc = &m[r * n + c];
            if !mrc.is_zero() && !vc.is_zero() {
                acc = acc.add_ref(&mrc.mul_ref(vc));
            }
        }
        check_signed_budget(&acc, budget)?;
        out.push(acc);
    }
    Ok(out)
}

fn signed_mat_apply_power(
    mat: &[SignedInt],
    n: usize,
    x: &[Nat],
    exp: &Nat,
    budget: &BitBudget,
) -> Result<Option<Vec<Nat>>, EvalError> {
    let mut base = mat.to_vec();
    let mut cur: Vec<SignedInt> = x.iter().map(SignedInt::from_nat).collect();
    let bytes = exp.to_le_bytes();
    let total_bits = exp.bit_len();
    for bit_idx in 0..total_bits {
        if ((bytes[(bit_idx / 8) as usize] >> (bit_idx % 8)) & 1) == 1 {
            cur = signed_mat_vec(&base, &cur, n, budget)?;
        }
        if bit_idx + 1 < total_bits {
            base = signed_mat_mul(&base, &base, n, budget)?;
        }
    }
    let mut out = Vec::with_capacity(n);
    for v in &cur {
        let Some(nat) = v.to_nat() else {
            return Ok(None);
        };
        budget.check_value_bits(nat.bit_len())?;
        out.push(nat);
    }
    Ok(Some(out))
}

fn build_full_signed_matrix(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_out: &[LinExpr],
    sink_out: &[LinExpr],
) -> Vec<SignedInt> {
    let k = core_vars.len();
    let mut data = vec![SignedInt::ZERO; width * width];
    let mut is_core = vec![false; width];
    for &gv in core_vars {
        is_core[gv] = true;
    }
    for (ci, &gv) in core_vars.iter().enumerate() {
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = core_out[ci].c[cj];
            if coef != 0 {
                data[gv * width + cv] = SignedInt::from_i64(coef);
            }
        }
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        data[sv * width + sv] = SignedInt::ONE;
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = sink_out[si].c[cj];
            if coef != 0 {
                data[sv * width + cv] = SignedInt::from_i64(coef);
            }
        }
    }
    for v in 0..width {
        if !is_core[v] && !sink_vars.contains(&v) {
            data[v * width + v] = SignedInt::ONE;
        }
    }
    data
}

/// Evaluate `T^{steps}(initial)` in exact `O(log T)` via a verified `p`-cone cycle (`p in 3..=8`).
pub(crate) fn try_eval_cone_router(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty()
        || width == 0
        || width > MAX_ROUTER_EVAL_WIDTH
        || initial.len() != width
        || steps.is_zero()
    {
        return Ok(None);
    }
    check_state_budget(initial, budget)?;
    if let Some(sv) = stop_variable {
        if sv >= width {
            return Ok(None);
        }
        if initial[sv].is_zero() {
            return Ok(Some(stopped_res(initial.to_vec(), Nat::ZERO)));
        }
    }
    let eff = resolve_ro_guards_for_state(ops, width, initial);
    if eff.is_empty() {
        return Ok(Some(mk_res(
            initial.to_vec(),
            steps.clone(),
            StopResult::Never,
            false,
        )));
    }
    let (core_vars, sink_vars, _) = split_core_and_sinks(&eff, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_CORE_VARS {
        return Ok(None);
    }
    let (core_idx, _) = build_var_indices(width, &core_vars, &sink_vars);
    let _wb = WorkBudgetReset::new(ROUTER_EVAL_WORK_BUDGET);
    let periods = [3usize, 4, 5, 6, 7, 8];
    let Some(w) = discover_cone_cycle_witness(
        &eff,
        width,
        &core_vars,
        &sink_vars,
        &core_idx,
        initial,
        stop_variable,
        &periods,
    ) else {
        return Ok(None);
    };

    // Compose the `p` verified linear leaves into one `p`-pass map on `cones[0]`.
    let p = w.leaves.len();
    let mut comp_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut comp_sinks: Vec<LinExpr> = vec![LinExpr::ZERO; sink_vars.len()];
    for (q, leaf) in w.leaves.iter().enumerate() {
        let zm = w.cones[q].zero_mask;
        let mut next_sinks = Vec::with_capacity(sink_vars.len());
        for si in 0..sink_vars.len() {
            let Some(delta) = leaf.sinks[si].mask_zeros(zm, k).compose(&comp_core, k) else {
                return Ok(None);
            };
            let Some(added) = comp_sinks[si].add(&delta, k) else {
                return Ok(None);
            };
            next_sinks.push(added);
        }
        let mut next_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = SmallVec::with_capacity(k);
        for ci in 0..k {
            let Some(mapped) = leaf.core[ci].mask_zeros(zm, k).compose(&comp_core, k) else {
                return Ok(None);
            };
            next_core.push(mapped);
        }
        (comp_core, comp_sinks) = (next_core, next_sinks);
    }
    let zm0 = w.cones[0].zero_mask;
    for e in comp_core.iter_mut().chain(comp_sinks.iter_mut()) {
        *e = e.mask_zeros(zm0, k);
    }

    // Step literal transient prefix checking budget & stop_variable at every pass.
    let mut st = initial.to_vec();
    let t0_nat = Nat::from_u64(w.transient_steps as u64);
    let pfx_n = if steps <= &t0_nat {
        steps.to_usize().unwrap()
    } else {
        w.transient_steps
    };
    for step_i in 1..=pfx_n {
        step_ops_nat(ops, &mut st);
        check_state_budget(&st, budget)?;
        if stop_variable.is_some_and(|sv| st[sv].is_zero()) {
            return Ok(Some(stopped_res(st, Nat::from_u64(step_i as u64))));
        }
    }
    if steps <= &t0_nat {
        return Ok(Some(mk_res(st, steps.clone(), StopResult::Never, false)));
    }

    let rem = steps.sub_checked(&t0_nat).unwrap();
    let (q, r) = rem.div_rem_u64(p as u64);
    if !q.is_zero() {
        st = if let Some(mat_p) =
            build_full_nat_matrix(width, &core_vars, &sink_vars, &comp_core, &comp_sinks)
        {
            mat_p.apply_power(&st, &q, budget)?
        } else {
            let smat =
                build_full_signed_matrix(width, &core_vars, &sink_vars, &comp_core, &comp_sinks);
            let Some(next) = signed_mat_apply_power(&smat, width, &st, &q, budget)? else {
                return Ok(None);
            };
            next
        };
        check_state_budget(&st, budget)?;
    }
    for _ in 0..r {
        step_ops_nat(ops, &mut st);
        check_state_budget(&st, budget)?;
    }
    Ok(Some(mk_res(st, steps.clone(), StopResult::Never, false)))
}
