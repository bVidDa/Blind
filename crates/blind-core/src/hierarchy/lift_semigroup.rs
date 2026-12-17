use blind_bigint::{BitBudget, Nat};
use blind_ir::RegionIr;

use crate::d0::{MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::hierarchy::lift::{eval_const_dot, try_eval_l1_inner};
use crate::hierarchy::{inductive, step_region_with_pool};
use crate::literal::check_state_budget;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_semigroup(
    pool: &mut Pool,
    region: &RegionIr,
    m_mat: &NatMatrix,
    deb_rows: &[Vec<Nat>],
    res: &[usize],
    initial: &[Nat],
    u0: &[Nat],
    steps: &Nat,
    stop: Option<usize>,
    b: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let (w, nr) = (m_mat.rows, res.len());
    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let u1 = m_mat.mul_vec(u0, b)?;
    let u0_opt: Vec<Option<Nat>> = u0.iter().cloned().map(Some).collect();
    let deb1: Vec<Nat> = deb_rows
        .iter()
        .map(|r| Ok(eval_const_dot(r, &u0_opt, b)?.unwrap()))
        .collect::<Result<_, EvalError>>()?;
    let avail: Vec<Nat> = res
        .iter()
        .map(|&f| {
            if stop == Some(f) {
                state[f].sub_u64_checked(1).unwrap()
            } else {
                state[f].clone()
            }
        })
        .collect();
    let mut sv_u_never = false;
    if u1.as_slice() == u0 {
        if deb1.iter().all(Nat::is_zero) {
            return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
        }
        let mq = deb1
            .iter()
            .enumerate()
            .filter(|(_, d)| !d.is_zero())
            .map(|(r, d)| avail[r].div_rem(d).0)
            .fold(rem.clone(), |a, q| a.min_ref(&q).clone());
        if !mq.is_zero() {
            for (r, &f) in res.iter().enumerate() {
                if !deb1[r].is_zero() {
                    state[f].sub_assign_ref(&mq.mul_ref(&deb1[r]));
                }
            }
            (done, rem) = (done.add_ref(&mq), rem.sub_checked(&mq).unwrap());
        }
    } else {
        let mut eff_rem = rem.clone();
        if let Some(sv) = stop.filter(|sv| !res.contains(sv)) {
            let mut sg = SupportGraph::new(SupportMatrix::from_nat_matrix(m_mat));
            match sg.first_zero(&MaskKey::from_state(u0), sv) {
                StopResult::Found(t) => eff_rem = eff_rem.min_ref(&t).clone(),
                StopResult::Never => sv_u_never = true,
                StopResult::UpTo(_) => {}
            }
        }
        let (dim, mut aug0) = (w + nr, u0.to_vec());
        let mut aug = vec![Nat::ZERO; dim * dim];
        for r in 0..w {
            aug[r * dim..][..w].clone_from_slice(&m_mat.data[r * w..][..w]);
        }
        for ri in 0..nr {
            aug[(w + ri) * dim..][..w].clone_from_slice(&deb_rows[ri]);
            aug[(w + ri) * dim + w + ri] = Nat::ONE;
        }
        aug0.resize(dim, Nat::ZERO);
        let mut pows = Vec::new();
        if deb1.iter().enumerate().all(|(ri, d)| d <= &state[res[ri]]) {
            pows.push((NatMatrix::from_dense(dim, dim, aug), Nat::ONE));
            while let Some((pm, pw)) = pows.last() {
                let npw = pw.mul_ref(&Nat::from_u64(2));
                if npw > eff_rem {
                    break;
                }
                let Ok(np) = pm.mul_mat(pm, b) else { break };
                let ok = np
                    .mul_vec(&aug0, b)
                    .is_ok_and(|v| (0..nr).all(|i| v[w + i] <= state[res[i]]));
                if !ok {
                    break;
                }
                pows.push((np, npw));
            }
        }
        if !pows.is_empty() && deb1.iter().zip(&avail).all(|(d, a)| d <= a) {
            let (mut ck, mut cur) = (Nat::ZERO, aug0);
            for (pm, p2) in pows.iter().rev() {
                let nk = ck.add_ref(p2);
                if nk <= eff_rem {
                    if let Some(v) = pm
                        .mul_vec(&cur, b)
                        .ok()
                        .filter(|v| (0..nr).all(|i| v[w + i] <= avail[i]))
                    {
                        (ck, cur) = (nk, v);
                    }
                }
            }
            if !ck.is_zero() {
                state[..w].clone_from_slice(&cur[..w]);
                for (ri, &f) in res.iter().enumerate() {
                    state[f] = initial[f].sub_checked(&cur[w + ri]).unwrap();
                }
                (done, rem) = (done.add_ref(&ck), rem.sub_checked(&ck).unwrap());
                if stop.is_some_and(|sv| state[sv].is_zero()) {
                    let d = done.clone();
                    return Ok(Some(mk_res(state, done, StopResult::Found(d), true)));
                }
            }
        }
    }

    let mut bsteps = 0usize;
    while !rem.is_zero() {
        if bsteps >= 4
            && pool.config().enable_hierarchy_induction
            && rem.to_u64().is_none_or(|t| t >= 12)
        {
            return Ok(Some(shift_res(
                inductive::eval_region_inductive(pool, region, &state, &rem, stop, b)?,
                &done,
            )));
        }
        step_region_with_pool(pool, region, &mut state)?;
        check_state_budget(&state, b)?;
        (done, rem, bsteps) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap(), bsteps + 1);
        if stop.is_some_and(|sv| state[sv].is_zero()) {
            let d = done.clone();
            return Ok(Some(mk_res(state, done, StopResult::Found(d), true)));
        }
        if !rem.is_zero() && res.iter().any(|&f| state[f].is_zero()) {
            if let Some(tail) = try_eval_l1_inner(pool, region, &state, &rem, stop, true)? {
                return Ok(Some(shift_res(tail, &done)));
            }
        }
    }
    let all_deb_zero = deb_rows.iter().all(|r| r.iter().all(Nat::is_zero));
    let fz = match stop {
        None => StopResult::Never,
        Some(sv) if all_deb_zero && (res.contains(&sv) || u1.as_slice() == u0 || sv_u_never) => {
            StopResult::Never
        }
        Some(_) => StopResult::UpTo(done.clone()),
    };
    Ok(Some(mk_res(state, done, fz, false)))
}

pub(crate) fn mk_res(
    values: Vec<Nat>,
    steps: Nat,
    first_zero: StopResult,
    terminated: bool,
) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    }
}

pub(crate) fn shift_res(mut tail: EvalResult, off: &Nat) -> EvalResult {
    tail.steps = off.add_ref(&tail.steps);
    tail.first_zero = match tail.first_zero {
        StopResult::Found(t) => StopResult::Found(off.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(off.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    tail
}
