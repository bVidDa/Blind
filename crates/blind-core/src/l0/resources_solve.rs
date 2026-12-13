use blind_bigint::{BitBudget, Nat};
use blind_ir::CompactOp;

use super::{
    eval_l0_component, mk_res, offset_tail, res_fast, stopped_res, unfinished_res,
};
use crate::d0::{MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::l0::positive_fir::{try_shortcut_reservoir_step, ReservoirShortcutOutcome};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

fn apply_power_linear_fast(
    m_mat: &NatMatrix,
    u0: &[Nat],
    u1: &[Nat],
    k: &Nat,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    if k.is_zero() {
        return Ok(u0.to_vec());
    }
    if u1 == u0 || k.is_one() {
        return Ok(u1.to_vec());
    }
    if let Some(du) = u1
        .iter()
        .zip(u0)
        .map(|(b, a)| b.sub_checked(a))
        .collect::<Option<Vec<Nat>>>()
    {
        if m_mat.mul_vec(&du, budget)? == du {
            let mut out = Vec::with_capacity(u0.len());
            for (a, d) in u0.iter().zip(&du) {
                let val = if d.is_zero() {
                    a.clone()
                } else {
                    a.add_ref(&k.checked_mul_budget(d, budget)?)
                };
                budget.check_value_bits(val.bit_len())?;
                out.push(val);
            }
            return Ok(out);
        }
    }
    let u2 = m_mat.mul_vec(u1, budget)?;
    if u2 == u1 {
        return Ok(u1.to_vec());
    }
    if let Some(du) = u2
        .iter()
        .zip(u1)
        .map(|(b, a)| b.sub_checked(a))
        .collect::<Option<Vec<Nat>>>()
    {
        if m_mat.mul_vec(&du, budget)? == du {
            let km1 = k.sub_u64_checked(1).unwrap();
            let mut out = Vec::with_capacity(u1.len());
            for (a, d) in u1.iter().zip(&du) {
                let val = if d.is_zero() {
                    a.clone()
                } else {
                    a.add_ref(&km1.checked_mul_budget(d, budget)?)
                };
                budget.check_value_bits(val.bit_len())?;
                out.push(val);
            }
            return Ok(out);
        }
    }
    m_mat.apply_power(u0, k, budget)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_eval_reservoir_semigroup(
    ops: &[CompactOp],
    width: usize,
    res_vars: &[usize],
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    enable_dynamic: bool,
) -> Result<Option<EvalResult>, EvalError> {
    let num_res = res_vars.len();
    let (mut is_res, mut res_idx) = (vec![false; width], vec![None; width]);
    for (r, &f) in res_vars.iter().enumerate() {
        (is_res[f], res_idx[f]) = (true, Some(r));
    }
    let mut u_state = initial.to_vec();
    for &f in res_vars {
        u_state[f] = Nat::ZERO;
    }
    let mut rows = vec![Nat::ZERO; width * width];
    for i in 0..width {
        rows[i * width + i] = Nat::ONE;
    }
    let (mut debit_rows, mut f_used_as_guard) =
        (vec![vec![Nat::ZERO; width]; num_res], vec![false; num_res]);
    let (mut u_guard_checks, mut u_step_ops) = (Vec::new(), Vec::with_capacity(ops.len()));

    for op in ops {
        if op.nguard > 0 {
            let (mut active0, mut umasks, mut rguards, mut pzero) =
                (true, Vec::new(), Vec::new(), None);
            for &g in op.guard_slice() {
                let g = g as usize;
                if is_res[g] {
                    rguards.push(res_idx[g].unwrap());
                } else {
                    let g_row = &rows[g * width..(g + 1) * width];
                    if g_row
                        .iter()
                        .enumerate()
                        .any(|(c, v)| is_res[c] && !v.is_zero())
                    {
                        return Ok(None);
                    }
                    let (mut mask, mut pos0) = (MaskKey::zeros(width), false);
                    for (c, _v) in g_row.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
                        mask.set(c);
                        pos0 |= !u_state[c].is_zero();
                    }
                    if !pos0 {
                        (active0, pzero) = (false, Some(mask));
                        break;
                    }
                    umasks.push(mask);
                }
            }
            if !active0 {
                if let Some(m) = pzero {
                    u_guard_checks.push((m, false));
                }
                continue;
            }
            for r in rguards {
                f_used_as_guard[r] = true;
            }
            u_guard_checks.extend(umasks.into_iter().map(|m| (m, true)));
        }

        let (u_src, deb_r) = if !op.is_delta() {
            (op.sources[0] as usize, None)
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let (f, u) = match (is_res[s0], is_res[s1]) {
                (true, false) => (s0, s1),
                (false, true) => (s1, s0),
                _ => return Ok(None),
            };
            (u, Some(res_idx[f].unwrap()))
        };
        let u_copy = rows[u_src * width..(u_src + 1) * width].to_vec();
        if deb_r.is_some() && res_vars.iter().any(|&rf| !u_copy[rf].is_zero()) {
            return Ok(None);
        }
        for c in 0..width {
            if let Some(r) = deb_r {
                debit_rows[r][c].add_assign_owned(&u_copy[c]);
            }
            rows[u_src * width + c] = Nat::ZERO;
        }
        for &d in op.target_slice() {
            for c in 0..width {
                rows[(d as usize) * width + c].add_assign_owned(&u_copy[c]);
            }
        }
        u_step_ops.push(CompactOp::from_slices(
            &[u_src as u32],
            &[],
            op.target_slice(),
        ));
    }

    if debit_rows.iter().all(|row| row.iter().all(Nat::is_zero)) {
        return Ok(None);
    }

    let m_mat = NatMatrix::from_dense(width, width, rows);
    let u1 = m_mat.mul_vec(&u_state, budget)?;
    let start_mask = MaskKey::from_state(&u_state);
    let mut sgraph_opt = None;
    if u1 != u_state && !u_guard_checks.is_empty() {
        let mut sg = SupportGraph::new(SupportMatrix::from_nat_matrix(&m_mat));
        if !verify_guards_invariant(&mut sg, &start_mask, &u_guard_checks) {
            return Ok(None);
        }
        sgraph_opt = Some(sg);
    }

    let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
    let mut one_pass_deb = Vec::with_capacity(num_res);
    for row in &debit_rows {
        one_pass_deb.push(m_mat_dot(row, &u_state, budget)?);
    }
    let (mut avail, mut max_deb_stop) = (Vec::with_capacity(num_res), Vec::with_capacity(num_res));
    for (r, &f) in res_vars.iter().enumerate() {
        let a = if stop_variable == Some(f) || f_used_as_guard[r] {
            state[f].sub_u64_checked(1).unwrap()
        } else {
            state[f].clone()
        };
        max_deb_stop.push(if f_used_as_guard[r] {
            a.clone()
        } else {
            state[f].clone()
        });
        avail.push(a);
    }
    let debit_const = u1 == u_state
        || debit_rows
            .iter()
            .zip(&one_pass_deb)
            .all(|(r, d)| debit_is_constant(r, &m_mat, &u_state, d, budget));
    let (sv_hit, sv_u_never) = match stop_variable.filter(|&s| u1 != u_state && !is_res[s]) {
        Some(sv) => {
            let sg = sgraph_opt
                .get_or_insert_with(|| SupportGraph::new(SupportMatrix::from_nat_matrix(&m_mat)));
            match sg.first_zero(&start_mask, sv) {
                StopResult::Found(t) if t <= rem => (Some(t), false),
                StopResult::Never => (None, true),
                _ => (None, false),
            }
        }
        None => (None, false),
    };

    if debit_const {
        if u1 == u_state && one_pass_deb.iter().all(Nat::is_zero) {
            return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
        }
        if let Some(t) = sv_hit {
            if one_pass_deb
                .iter()
                .zip(&max_deb_stop)
                .all(|(d, c)| t.mul_ref(d) <= *c)
            {
                let mut next_u = apply_power_linear_fast(&m_mat, &u_state, &u1, &t, budget)?;
                for (r, &f) in res_vars.iter().enumerate() {
                    next_u[f] = state[f].sub_checked(&t.mul_ref(&one_pass_deb[r])).unwrap();
                }
                return Ok(Some(stopped_res(next_u, done.add_ref(&t))));
            }
        }
        let min_q = one_pass_deb
            .iter()
            .enumerate()
            .filter(|(_, d)| !d.is_zero())
            .map(|(r, d)| avail[r].div_rem(d).0)
            .fold(rem.clone(), Ord::min);
        if !min_q.is_zero() {
            if u1 != u_state {
                let next_u = apply_power_linear_fast(&m_mat, &u_state, &u1, &min_q, budget)?;
                for (i, val) in next_u.into_iter().enumerate().filter(|(i, _)| !is_res[*i]) {
                    state[i] = val;
                }
            }
            for (r, &f) in res_vars.iter().enumerate() {
                if !one_pass_deb[r].is_zero() {
                    state[f].sub_assign_ref(&min_q.mul_ref(&one_pass_deb[r]));
                }
            }
            done = done.add_ref(&min_q);
            rem = rem.sub_checked(&min_q).unwrap();
        }
    } else if let Some(outcome) = match try_shortcut_reservoir_step(
        &m_mat,
        &debit_rows,
        &u_state,
        &avail,
        &max_deb_stop,
        &rem,
        sv_hit.as_ref(),
        budget,
    )? {
        Some(o) => Some(o),
        None => res_fast::try_cycle_mean_rate_step(
            &m_mat,
            &debit_rows,
            &u_state,
            &avail,
            &max_deb_stop,
            &rem,
            sv_hit.as_ref(),
            budget,
        )?,
    } {
        match outcome {
            ReservoirShortcutOutcome::Stopped {
                mut next_u,
                next_debits,
                steps: t,
            } => {
                for (r, &f) in res_vars.iter().enumerate() {
                    next_u[f] = state[f].sub_checked(&next_debits[r]).unwrap();
                }
                return Ok(Some(stopped_res(next_u, done.add_ref(&t))));
            }
            ReservoirShortcutOutcome::Jumped {
                next_u,
                debits,
                steps: k_safe,
            } if !k_safe.is_zero() => {
                state = next_u;
                for (r, &f) in res_vars.iter().enumerate() {
                    state[f] = initial[f].sub_checked(&debits[r]).unwrap();
                }
                done = done.add_ref(&k_safe);
                rem = rem.sub_checked(&k_safe).unwrap();
            }
            _ => {}
        }
    } else if let Some((stopped, next_u, next_deb, k)) = eval_doubling_jump(
        &m_mat,
        debit_rows,
        &u_state,
        &one_pass_deb,
        &avail,
        &max_deb_stop,
        &rem,
        sv_hit.as_ref(),
        budget,
    ) {
        state = next_u;
        for (r, &f) in res_vars.iter().enumerate() {
            state[f] = initial[f].sub_checked(&next_deb[r]).unwrap();
        }
        done = done.add_ref(&k);
        if stopped {
            return Ok(Some(stopped_res(state, done)));
        }
        rem = rem.sub_checked(&k).unwrap();
    }

    while !rem.is_zero() {
        step_ops_nat(ops, &mut state);
        check_state_budget(&state, budget)?;
        done = done.add_u64(1);
        rem = rem.sub_u64_checked(1).unwrap();
        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(Some(stopped_res(state, done)));
        }
        if !rem.is_zero() && res_vars.iter().any(|&f| state[f].is_zero()) {
            let live_ops: Vec<CompactOp> = ops
                .iter()
                .copied()
                .filter(|op| {
                    !op.src_slice()
                        .iter()
                        .any(|&s| is_res[s as usize] && state[s as usize].is_zero())
                        && !op
                            .guard_slice()
                            .iter()
                            .any(|&g| is_res[g as usize] && state[g as usize].is_zero())
                })
                .collect();
            if live_ops.is_empty() {
                return Ok(Some(mk_res(state, steps.clone(), StopResult::Never, false)));
            }
            let tail = eval_l0_component(
                &live_ops,
                width,
                &state,
                &rem,
                stop_variable,
                budget,
                enable_dynamic,
            )?;
            return Ok(Some(offset_tail(&done, tail)));
        }
    }
    let proven_never = stop_variable.is_some_and(|sv| {
        (debit_const
            && one_pass_deb.iter().all(Nat::is_zero)
            && (is_res[sv] || u1 == u_state || sv_u_never))
            || crate::l0::bounds::try_prove_never_after_horizon(ops, width, &state, sv, budget)
    });
    if proven_never {
        return Ok(Some(mk_res(state, done, StopResult::Never, false)));
    }
    Ok(Some(unfinished_res(state, done, stop_variable)))
}

fn build_doubling_tables(
    m_mat: &NatMatrix,
    debit_rows: Vec<Vec<Nat>>,
    u_state: &[Nat],
    one_pass_deb: &[Nat],
    max_deb_stop: &[Nat],
    rem: &Nat,
    budget: &BitBudget,
) -> Vec<(NatMatrix, Vec<Vec<Nat>>, Nat)> {
    let mut tables = Vec::new();
    if !one_pass_deb
        .iter()
        .zip(max_deb_stop)
        .all(|(d, cap)| d <= cap)
    {
        return tables;
    }
    tables.push((m_mat.clone(), debit_rows, Nat::ONE));
    loop {
        let (p_prev, d_prev, pow_prev) = tables.last().unwrap();
        let pow_next = pow_prev.mul_ref(&Nat::from_u64(2));
        if &pow_next > rem {
            break;
        }
        let mut d_next = Vec::with_capacity(d_prev.len());
        for (r, row) in d_prev.iter().enumerate() {
            let Ok(nr) = row_mul_mat_acc(row, p_prev, true, budget) else {
                return tables;
            };
            if m_mat_dot(&nr, u_state, budget)
                .ok()
                .is_none_or(|d| d > max_deb_stop[r])
            {
                return tables;
            }
            d_next.push(nr);
        }
        let Ok(p_next) = p_prev.mul_mat(p_prev, budget) else {
            break;
        };
        tables.push((p_next, d_next, pow_next));
    }
    tables
}

pub(crate) fn row_mul_mat_acc(
    row: &[Nat],
    mat: &NatMatrix,
    add_self: bool,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    let mut out = if add_self {
        row.to_vec()
    } else {
        vec![Nat::ZERO; row.len()]
    };
    for (k, rk) in row.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
        for (c, out_c) in out.iter_mut().enumerate() {
            let mkc = mat.get(k, c);
            if !mkc.is_zero() {
                out_c.add_assign_owned(&rk.checked_mul_budget(mkc, budget)?);
                budget.check_value_bits(out_c.bit_len())?;
            }
        }
    }
    Ok(out)
}

fn debit_is_constant(
    row: &[Nat],
    mat: &NatMatrix,
    u_state: &[Nat],
    deb0: &Nat,
    budget: &BitBudget,
) -> bool {
    let Ok(r1) = row_mul_mat_acc(row, mat, false, budget) else {
        return false;
    };
    r1 == row
        || row_mul_mat_acc(&r1, mat, false, budget)
            .ok()
            .is_some_and(|r2| {
                r2 == r1 && m_mat_dot(&r1, u_state, budget).ok().as_ref() == Some(deb0)
            })
}

fn verify_guards_invariant(
    sgraph: &mut SupportGraph,
    start: &MaskKey,
    checks: &[(MaskKey, bool)],
) -> bool {
    sgraph.ensure_orbit(start);
    let node = sgraph.nodes.get(start).unwrap().clone();
    let cycle = &sgraph.cycles[node.cycle_id];
    if node.dist_to_cycle + cycle.len() > 256 {
        return false;
    }
    let ok = |m: &MaskKey| {
        checks
            .iter()
            .all(|(gm, exp)| !gm.bit_and(m).words.iter().all(|&w| w == 0) == *exp)
    };
    let mut cur = start.clone();
    for _ in 0..node.dist_to_cycle {
        if !ok(&cur) {
            return false;
        }
        cur = sgraph.nodes[&cur].next.clone();
    }
    cycle.iter().all(ok)
}

pub(crate) fn m_mat_dot(row: &[Nat], x: &[Nat], budget: &BitBudget) -> Result<Nat, EvalError> {
    let mut acc = Nat::ZERO;
    for (a, b) in row
        .iter()
        .zip(x)
        .filter(|(a, b)| !a.is_zero() && !b.is_zero())
    {
        acc.add_assign_owned(&a.checked_mul_budget(b, budget)?);
        budget.check_value_bits(acc.bit_len())?;
    }
    Ok(acc)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_doubling_jump(
    m_mat: &NatMatrix,
    debit_rows: Vec<Vec<Nat>>,
    u_state: &[Nat],
    one_pass_deb: &[Nat],
    avail: &[Nat],
    max_deb: &[Nat],
    rem: &Nat,
    sv_hit: Option<&Nat>,
    budget: &BitBudget,
) -> Option<(bool, Vec<Nat>, Vec<Nat>, Nat)> {
    if budget.check_matrix_dims(m_mat.rows, m_mat.cols).is_err() {
        return None;
    }
    let acc_deb = |d_rows: &[Vec<Nat>], cu: &[Nat], cd: &[Nat], lim: &[Nat]| -> Option<Vec<Nat>> {
        d_rows
            .iter()
            .enumerate()
            .map(|(r, row)| {
                let s = cd[r].add_ref(&m_mat_dot(row, cu, budget).ok()?);
                (s <= lim[r]).then_some(s)
            })
            .collect()
    };
    let tables = build_doubling_tables(
        m_mat,
        debit_rows,
        u_state,
        one_pass_deb,
        max_deb,
        rem,
        budget,
    );
    let n_res = avail.len();
    if let Some(t) = sv_hit.filter(|t| (t.bit_len() as usize) <= tables.len()) {
        let (mut cu, mut cd, bytes, mut ok) = (
            u_state.to_vec(),
            vec![Nat::ZERO; n_res],
            t.to_le_bytes(),
            true,
        );
        for (bi, (pi, di, _)) in tables.iter().enumerate() {
            if bi < t.bit_len() as usize && ((bytes[bi / 8] >> (bi % 8)) & 1) == 1 {
                let (Some(nd), Ok(nu)) = (acc_deb(di, &cu, &cd, max_deb), pi.mul_vec(&cu, budget))
                else {
                    ok = false;
                    break;
                };
                (cd, cu) = (nd, nu);
            }
        }
        if ok {
            return Some((true, cu, cd, t.clone()));
        }
    }
    if tables.is_empty() || !one_pass_deb.iter().zip(avail).all(|(d, a)| d <= a) {
        return None;
    }
    let (mut ck, mut cu, mut cd) = (Nat::ZERO, u_state.to_vec(), vec![Nat::ZERO; n_res]);
    for (pi, di, p2) in tables.iter().rev() {
        let cand_k = ck.add_ref(p2);
        if &cand_k <= rem {
            if let (Some(nd), Ok(nu)) = (acc_deb(di, &cu, &cd, avail), pi.mul_vec(&cu, budget)) {
                (ck, cu, cd) = (cand_k, nu, nd);
            }
        }
    }
    (!ck.is_zero()).then_some((false, cu, cd, ck))
}
