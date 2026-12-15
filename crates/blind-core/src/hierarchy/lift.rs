use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashSet;

use crate::d0::{MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::summary::eval_guarded_d0_const_matrix;
use crate::hierarchy::{inductive, step_region_with_pool};
use crate::literal::check_state_budget;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// Structural sub-classification of hierarchical `RegionIr` nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HierarchyClass {
    PureD0Tree,
    AutonomousCalls,
    ConstantTimerLinear,
    GeneralHierarchical,
}

/// Returns `true` if `region` or any descendant `CallNode` contains a delta op.
#[must_use]
pub fn has_deltas_anywhere(region: &RegionIr) -> bool {
    region.has_deltas
        || region.items.iter().any(|it| match it {
            RegionItem::FlatBlock(ops) => ops.iter().any(CompactOp::is_delta),
            RegionItem::CallNode { child, .. } => has_deltas_anywhere(child),
        })
}

/// Mask of variables mutated anywhere in `region`; `false` entries are read-only parameters.
#[must_use]
pub fn compute_written_vars(region: &RegionIr) -> Vec<bool> {
    let mut written = vec![false; region.width];
    region
        .ports
        .writes()
        .for_each(|v| written[v as usize] = true);
    written
}

pub(crate) fn has_no_duplicates(slice: &[u32]) -> bool {
    let mut mask = 0u64;
    for &v in slice {
        if v >= 64 {
            let mut seen = FxHashSet::with_capacity_and_hasher(slice.len(), Default::default());
            return slice.iter().all(|&x| seen.insert(x));
        }
        if (mask >> v) & 1 != 0 {
            return false;
        }
        mask |= 1u64 << v;
    }
    true
}

#[inline]
fn for_each_item_var(item: &RegionItem, mut f: impl FnMut(u32)) {
    match item {
        RegionItem::FlatBlock(ops) => ops.iter().for_each(|op| {
            let it = op.src_slice().iter().chain(op.guard_slice());
            it.chain(op.target_slice()).for_each(|&v| f(v));
        }),
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            local_to_parent: l,
            ..
        } => {
            f(*timer);
            guard.iter().chain(counter).chain(l).for_each(|&v| f(v));
        }
    }
}

#[inline]
fn item_var_mask_u64(item: &RegionItem) -> u64 {
    let mut m = 0u64;
    for_each_item_var(item, |v| m |= 1u64 << v);
    m
}

pub(crate) fn collect_item_vars(item: &RegionItem, width: usize) -> Vec<bool> {
    let mut t = vec![false; width];
    for_each_item_var(item, |v| t[v as usize] = true);
    t
}

#[inline]
fn scan_reservoirs(region: &RegionIr, mut on_d: impl FnMut(u32), mut on_nr: impl FnMut(u32)) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => ops.iter().for_each(|op| {
                op.target_slice().iter().for_each(|&t| on_nr(t));
                if op.is_delta() {
                    on_d(op.sources[0]);
                    on_d(op.sources[1]);
                } else if op.nsrc == 1 {
                    on_nr(op.sources[0]);
                }
            }),
            RegionItem::CallNode { .. } => for_each_item_var(item, &mut on_nr),
        }
    }
}

#[inline]
fn pure_reservoir_mask_u64(region: &RegionIr) -> u64 {
    let (mut in_d, mut non_r) = (0u64, 0u64);
    scan_reservoirs(region, |v| in_d |= 1u64 << v, |v| non_r |= 1u64 << v);
    in_d & !non_r
}

#[inline(always)]
fn classify_with<W: Fn(u32) -> bool + Copy, S: Fn(u32) -> bool, R: Fn(u32) -> bool>(
    region: &RegionIr,
    is_wr: W,
    is_sh: S,
    mk_res: impl FnOnce() -> (bool, R),
) -> HierarchyClass {
    if region.items.iter().any(|it| {
        matches!(it, RegionItem::CallNode { timer, guard, counter, local_to_parent: l, .. }
            if guard.is_none_or(|g| !is_wr(g)) && call_wiring_ok(*timer, *counter, l)
                && l.iter().all(|&p| !is_sh(p)))
    }) {
        return HierarchyClass::AutonomousCalls;
    }
    let (res_ok, is_res) = mk_res();
    let ctl = region.has_calls
        && res_ok
        && region.items.iter().all(|it| match it {
            RegionItem::FlatBlock(ops) => ops.iter().all(|op| {
                op.guard_slice().iter().all(|&g| !is_wr(g))
                    && (!op.is_delta() || is_res(op.sources[0]) != is_res(op.sources[1]))
            }),
            RegionItem::CallNode { .. } => call_ok(it, is_wr, false),
        });
    if ctl {
        HierarchyClass::ConstantTimerLinear
    } else {
        HierarchyClass::GeneralHierarchical
    }
}

/// Classify a `RegionIr` into its structural sub-engine class.
#[must_use]
pub fn classify_hierarchy_kind(region: &RegionIr) -> HierarchyClass {
    if !has_deltas_anywhere(region) {
        return HierarchyClass::PureD0Tree;
    }
    if region.width <= 64 {
        let (wr, mut once, mut multi) = (region.ports.writes_mask, 0u64, 0u64);
        for it in &region.items {
            let m = item_var_mask_u64(it);
            (multi, once) = (multi | (once & m), once | m);
        }
        let bit = |m: u64| move |v: u32| (m >> v) & 1 != 0;
        return classify_with(region, bit(wr), bit(wr & multi), || {
            let rm = pure_reservoir_mask_u64(region);
            (rm.count_ones() <= 1, bit(rm))
        });
    }
    let (w, wr) = (region.width, compute_written_vars(region));
    let (mut once, mut multi) = (vec![false; w], vec![false; w]);
    for it in &region.items {
        for (v, &b) in collect_item_vars(it, w).iter().enumerate() {
            if b {
                (multi[v], once[v]) = (multi[v] | once[v], true);
            }
        }
    }
    classify_with(
        region,
        |v| wr[v as usize],
        |v| wr[v as usize] && multi[v as usize],
        || {
            let (mut d, mut nr) = (vec![false; w], vec![false; w]);
            scan_reservoirs(region, |v| d[v as usize] = true, |v| nr[v as usize] = true);
            let r: Vec<bool> = (0..w).map(|v| d[v] && !nr[v]).collect();
            let ok = r.iter().filter(|&&b| b).count() <= 1;
            (ok, move |v| r[v as usize])
        },
    )
}

#[inline]
fn call_wiring_ok(t: u32, c: Option<u32>, l2p: &[u32]) -> bool {
    !l2p.contains(&t) && c.is_none_or(|cv| !l2p.contains(&cv) && cv != t) && has_no_duplicates(l2p)
}

fn child_tree_ok(r: &RegionIr, guarded: bool) -> bool {
    (guarded
        && try_macro_lower_child_flat_direct(r)
            .is_some_and(|ops| !ops.iter().any(CompactOp::is_delta)))
        || (!r.has_deltas
            && !r.has_guards
            && r.items.iter().all(|it| match it {
                RegionItem::FlatBlock(_) => true,
                RegionItem::CallNode {
                    timer: t,
                    guard: g,
                    counter: c,
                    child,
                    local_to_parent: l,
                } => g.is_none() && call_wiring_ok(*t, *c, l) && child_tree_ok(child, guarded),
            }))
}

fn call_ok(item: &RegionItem, is_wr: impl Fn(u32) -> bool, guarded: bool) -> bool {
    matches!(
        item,
        RegionItem::CallNode { timer: t, guard: g, counter: c, child, local_to_parent: l }
            if g.is_none_or(|gv| !is_wr(gv)) && child_tree_ok(child, guarded) && call_wiring_ok(*t, *c, l)
    )
}

/// Lift L1 `ResourceLoop` (or non-autonomous `PureD0Tree`) with constant-refilled or
/// identity `PureD0` children into an exact `(M, debit_rows)` semigroup over `O(log T)`.
pub fn try_eval_l1_resource_loop(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || region.width == 0 || region.width > 32 || steps.is_zero() {
        return Ok(None);
    }
    try_eval_l1_inner(pool, region, initial, steps, stop_variable, true)
}

fn try_eval_l1_inner(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop: Option<usize>,
    peel: bool,
) -> Result<Option<EvalResult>, EvalError> {
    let b = pool.config().bit_budget;
    b.check_matrix_dims(region.width, region.width)?;
    let w = region.width;
    let wr = compute_written_vars(region);
    let rm = pure_reservoir_mask_u64(region);
    let res_vars: Vec<usize> = (0..w).filter(|&v| (rm >> v) & 1 != 0).collect();
    let is_res: Vec<bool> = (0..w).map(|v| (rm >> v) & 1 != 0).collect();
    let mut vals: Vec<_> = initial.iter().cloned().map(Some).collect();
    let mut u0 = initial.to_vec();
    for &f in &res_vars {
        (vals[f], u0[f]) = (None, Nat::ZERO);
    }
    let Some((mat, debits, timers)) = build_model_inner(
        region,
        &vals,
        Some((initial, &wr, &res_vars, &is_res)),
        &b,
        0,
    )?
    else {
        return Ok(None);
    };
    let u0_opt: Vec<Option<Nat>> = u0.iter().cloned().map(Some).collect();
    if !verify_timers(&timers, &mat, &u0_opt, &b)? {
        if peel && steps > &Nat::ONE {
            let mut p1 = initial.to_vec();
            step_region_with_pool(pool, region, &mut p1)?;
            check_state_budget(&p1, &b)?;
            if stop.is_some_and(|sv| p1[sv].is_zero()) {
                return Ok(Some(mk_res(
                    p1,
                    Nat::ONE,
                    StopResult::Found(Nat::ONE),
                    true,
                )));
            }
            let rem1 = steps.sub_u64_checked(1).unwrap();
            if let Some(t) = try_eval_l1_inner(pool, region, &p1, &rem1, stop, false)? {
                return Ok(Some(shift_res(t, &Nat::ONE)));
            }
        }
        return Ok(None);
    }
    let active: Vec<_> = res_vars
        .into_iter()
        .zip(debits)
        .filter(|(f, r)| !initial[*f].is_zero() && r.iter().any(|v| !v.is_zero()))
        .collect();
    if active.is_empty() {
        let mut fz = StopResult::Never;
        if let Some(sv) = stop {
            let (_, sh, _) = pool.intern_matrix_and_support(mat.clone());
            let mut sg = pool.get_support(&sh).unwrap().clone();
            match sg.first_zero(&MaskKey::from_state(initial), sv) {
                StopResult::Found(t) if &t <= steps => {
                    let v = pool.eval_matrix_power_cached(&mat, initial, &t)?;
                    return Ok(Some(mk_res(v, t.clone(), StopResult::Found(t), true)));
                }
                known => fz = known,
            }
        }
        let v = pool.eval_matrix_power_cached(&mat, initial, steps)?;
        return Ok(Some(mk_res(v, steps.clone(), fz, false)));
    }
    let (ares, adeb): (Vec<_>, Vec<_>) = active.into_iter().unzip();
    eval_semigroup(
        pool, region, &mat, &adeb, &ares, initial, &u0, steps, stop, &b,
    )
}

fn add_scaled(dst: &mut [Nat], src: &[Nat], sc: &Nat, b: &BitBudget) -> Result<(), EvalError> {
    if sc.is_zero() {
        return Ok(());
    }
    let one = sc.is_one();
    for (d, s) in dst.iter_mut().zip(src) {
        if !s.is_zero() {
            if one {
                d.add_assign_owned(s);
            } else {
                d.add_assign_owned(&sc.checked_mul_budget(s, b)?);
            }
            b.check_value_bits(d.bit_len())?;
        }
    }
    Ok(())
}

type BuiltModel = (NatMatrix, Vec<Vec<Nat>>, Vec<(Vec<Nat>, Nat)>);
type TreePass = (NatMatrix, Vec<(Vec<Nat>, Nat)>);
type L1Ctx<'a> = (&'a [Nat], &'a [bool], &'a [usize], &'a [bool]);

fn build_model_inner(
    region: &RegionIr,
    vals: &[Option<Nat>],
    l1: Option<L1Ctx<'_>>,
    b: &BitBudget,
    depth: usize,
) -> Result<Option<BuiltModel>, EvalError> {
    if depth > 6 {
        return Ok(None);
    }
    let (w, nr) = (region.width, l1.map_or(0, |c| c.2.len()));
    let mut rows = vec![Nat::ZERO; w * w];
    (0..w).for_each(|i| rows[i * w + i] = Nat::ONE);
    let (mut debits, mut timers) = (vec![vec![Nat::ZERO; w]; nr], Vec::new());

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if let Some((initial, wr, _, _)) = l1 {
                        let gs = op.guard_slice();
                        if gs.iter().any(|&g| wr[g as usize]) {
                            return Ok(None);
                        }
                        if gs.iter().any(|&g| initial[g as usize].is_zero()) {
                            continue;
                        }
                    }
                    let (s, cp) = if !op.is_delta() {
                        let s = op.sources[0] as usize;
                        (s, rows[s * w..][..w].to_vec())
                    } else {
                        let Some((initial, _, res, is_res)) = l1 else {
                            return Ok(None);
                        };
                        let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
                        let (f, u) = match (is_res[s0], is_res[s1]) {
                            (true, false) => (s0, s1),
                            (false, true) => (s1, s0),
                            _ => return Ok(None),
                        };
                        if initial[f].is_zero() {
                            continue;
                        }
                        let cp = rows[u * w..][..w].to_vec();
                        if res.iter().any(|&rf| !cp[rf].is_zero()) {
                            return Ok(None);
                        }
                        let ri = res.iter().position(|&x| x == f).unwrap();
                        add_scaled(&mut debits[ri], &cp, &Nat::ONE, b)?;
                        (u, cp)
                    };
                    rows[s * w..][..w].fill(Nat::ZERO);
                    for &d in op.target_slice() {
                        add_scaled(&mut rows[d as usize * w..][..w], &cp, &Nat::ONE, b)?;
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
                if let Some((initial, wr, _, _)) = l1 {
                    if !call_ok(item, |v| wr[v as usize], true) {
                        return Ok(None);
                    }
                    if guard.is_some_and(|g| initial[g as usize].is_zero()) {
                        continue;
                    }
                } else if guard.is_some() || !child_tree_ok(child, true) {
                    return Ok(None);
                }
                let t = *timer as usize;
                let t_row = rows[t * w..][..w].to_vec();
                let Some(b_val) = eval_const_dot(&t_row, vals, b)? else {
                    return Ok(None);
                };
                rows[t * w..][..w].fill(Nat::ZERO);
                if t_row.iter().all(Nat::is_zero) {
                    continue;
                }
                if !(!child.has_deltas
                    && !child.has_guards
                    && child
                        .flat_ops()
                        .is_some_and(|ops| NatMatrix::from_d0_ops(ops, child.width).is_identity()))
                {
                    timers.push((t_row.clone(), b_val.clone()));
                    if !b_val.is_zero() {
                        let entry: Vec<_> = l2p
                            .iter()
                            .map(|&p| rows[p as usize * w..][..w].to_vec())
                            .collect();
                        let sub_vals: Vec<_> = entry
                            .iter()
                            .map(|r| eval_const_dot(r, vals, b))
                            .collect::<Result<_, _>>()?;
                        let Some((p_mat, c_timers)) =
                            eval_pure_d0_tree_matrix(child, &sub_vals, &b_val, b, depth + 1)?
                        else {
                            return Ok(None);
                        };
                        for (c_tr, c_bv) in c_timers {
                            let mut root_tr = vec![Nat::ZERO; w];
                            for (i, w_i) in c_tr.iter().enumerate() {
                                add_scaled(&mut root_tr, &entry[i], w_i, b)?;
                            }
                            if eval_const_dot(&root_tr, vals, b)?.is_none() {
                                return Ok(None);
                            }
                            timers.push((root_tr, c_bv));
                        }
                        for (li, &pv) in l2p.iter().enumerate() {
                            let dst = &mut rows[pv as usize * w..][..w];
                            dst.fill(Nat::ZERO);
                            for (lj, sr) in entry.iter().enumerate() {
                                add_scaled(dst, sr, p_mat.get(li, lj), b)?;
                            }
                        }
                    }
                }
                if let Some(cv) = *counter {
                    add_scaled(&mut rows[cv as usize * w..][..w], &t_row, &Nat::ONE, b)?;
                }
            }
        }
    }
    Ok(Some((NatMatrix::from_dense(w, w, rows), debits, timers)))
}

fn eval_const_dot(
    row: &[Nat],
    vals: &[Option<Nat>],
    b: &BitBudget,
) -> Result<Option<Nat>, EvalError> {
    let mut acc = Nat::ZERO;
    for (a, ov) in row.iter().zip(vals) {
        if !a.is_zero() {
            let Some(v) = ov else { return Ok(None) };
            if !v.is_zero() {
                acc.add_assign_owned(&a.checked_mul_budget(v, b)?);
                b.check_value_bits(acc.bit_len())?;
            }
        }
    }
    Ok(Some(acc))
}

pub(crate) fn build_tree_pass(
    region: &RegionIr,
    vals: &[Option<Nat>],
    b: &BitBudget,
) -> Result<Option<BuiltModel>, EvalError> {
    build_model_inner(region, vals, None, b, 0)
}

fn map_mat_row(tr: &[Nat], mat: &NatMatrix, b: &BitBudget) -> Result<Vec<Nat>, EvalError> {
    let mut out = vec![Nat::ZERO; mat.cols];
    for (k, rk) in tr.iter().enumerate() {
        add_scaled(&mut out, &mat.data[k * mat.cols..][..mat.cols], rk, b)?;
    }
    Ok(out)
}

pub(crate) fn eval_pure_d0_tree_matrix(
    region: &RegionIr,
    vals: &[Option<Nat>],
    b_nat: &Nat,
    b: &BitBudget,
    depth: usize,
) -> Result<Option<TreePass>, EvalError> {
    if b_nat.is_zero() {
        return Ok(Some((NatMatrix::identity(region.width), Vec::new())));
    }
    if depth > 6 {
        return Ok(None);
    }
    if let Some(ops) =
        try_macro_lower_child_flat_direct(region).filter(|ops| !ops.iter().any(CompactOp::is_delta))
    {
        if !ops.iter().any(|o| o.nguard > 0) {
            let m = NatMatrix::from_d0_ops(&ops, region.width).pow(b_nat, b)?;
            return Ok(Some((m, Vec::new())));
        }
        let Some((m, rc)) = eval_guarded_d0_const_matrix(&ops, region.width, vals, b_nat, b) else {
            return Ok(None);
        };
        let t_rows = rc
            .into_iter()
            .map(|(li, v)| {
                let mut row = vec![Nat::ZERO; region.width];
                row[li] = Nat::ONE;
                (row, v)
            })
            .collect();
        return Ok(Some((m, t_rows)));
    }
    if region.has_deltas || region.has_guards {
        return Ok(None);
    }
    let Some((m1, _, mut timers1)) = build_model_inner(region, vals, None, b, depth)? else {
        return Ok(None);
    };
    if b_nat.is_one() || verify_timers(&timers1, &m1, vals, b)? {
        return Ok(Some((m1.pow(b_nat, b)?, timers1)));
    }
    let w = region.width;
    let vals2: Vec<Option<Nat>> = (0..w)
        .map(|r| eval_const_dot(&m1.data[r * w..][..w], vals, b))
        .collect::<Result<_, _>>()?;
    let Some((m2, _, timers2)) = build_model_inner(region, &vals2, None, b, depth)? else {
        return Ok(None);
    };
    if !verify_timers(&timers2, &m2, &vals2, b)? {
        return Ok(None);
    }
    for (tr2, bv2) in timers2 {
        timers1.push((map_mat_row(&tr2, &m1, b)?, bv2));
    }
    let tail = m2.pow(&b_nat.sub_u64_checked(1).unwrap(), b)?;
    Ok(Some((tail.mul_mat(&m1, b)?, timers1)))
}

pub(crate) fn verify_timers(
    timers: &[(Vec<Nat>, Nat)],
    mat: &NatMatrix,
    vals: &[Option<Nat>],
    b: &BitBudget,
) -> Result<bool, EvalError> {
    for (t_row, b_val) in timers {
        let (mut hist, mut closed) = (vec![t_row.clone()], false);
        for _ in 0..4 {
            let next = map_mat_row(hist.last().unwrap(), mat, b)?;
            if hist.contains(&next) {
                closed = true;
                break;
            }
            if eval_const_dot(&next, vals, b)? != Some(b_val.clone()) {
                return Ok(false);
            }
            hist.push(next);
        }
        if !closed {
            return Ok(false);
        }
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn eval_semigroup(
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

fn mk_res(values: Vec<Nat>, steps: Nat, first_zero: StopResult, terminated: bool) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero,
        terminated,
    }
}

fn shift_res(mut tail: EvalResult, off: &Nat) -> EvalResult {
    tail.steps = off.add_ref(&tail.steps);
    tail.first_zero = match tail.first_zero {
        StopResult::Found(t) => StopResult::Found(off.add_ref(&t)),
        StopResult::UpTo(t) => StopResult::UpTo(off.add_ref(&t)),
        StopResult::Never => StopResult::Never,
    };
    tail
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::literal::eval_region_literal;
    use blind_codec::{encode, Limits, Node, Row};

    fn ops(list: &[(&[u32], &[u32], &[u32])]) -> Vec<Node> {
        list.iter()
            .map(|&(a, g, t)| Node::Ordinary(Row::new(a, g, t)))
            .collect()
    }
    const SWAP: &[(&[u32], &[u32], &[u32])] = &[(&[0], &[], &[1]), (&[1], &[], &[0])];
    fn call_n(t: u32, g: Option<u32>, c: Option<u32>, body: Vec<Node>) -> Node {
        let f = |x: Option<u32>| x.into_iter().collect::<Vec<_>>();
        Node::Call {
            header: Row::new(&[t][..], f(g), f(c)),
            body,
        }
    }
    fn call(t: u32, g: Option<u32>, c: Option<u32>, body: &[(&[u32], &[u32], &[u32])]) -> Node {
        call_n(t, g, c, ops(body))
    }
    fn cook(pool: &mut Pool, nodes: &[Node]) -> (std::sync::Arc<RegionIr>, Vec<u32>) {
        let (pid, ord) = encode(nodes, &Limits::default()).unwrap();
        (pool.analyze(&pid, &Limits::default(), None).unwrap(), ord)
    }
    fn mi(ord: &[u32], orig: &[u64]) -> Vec<Nat> {
        ord.iter()
            .map(|&v| Nat::from_u64(orig[v as usize]))
            .collect()
    }
    fn p(ord: &[u32], v: u32) -> usize {
        ord.iter().position(|&x| x == v).unwrap()
    }
    fn ev(pool: &mut Pool, ir: &RegionIr, init: &[Nat], t: u64, sv: Option<usize>) -> EvalResult {
        pool.evaluate(ir, init, &Nat::from_u64(t), sv).unwrap()
    }
    fn par(pool: &mut Pool, ir: &RegionIr, init: &[Nat], t: u64, sv: Option<usize>) {
        let (f, tn) = (ev(pool, ir, init, t, sv), Nat::from_u64(t));
        let l = eval_region_literal(ir, init, &tn, sv, &pool.config().bit_budget).unwrap();
        assert_eq!((&f.values, &f.steps), (&l.values, &l.steps));
        assert_eq!(f.terminated, l.terminated);
        if matches!(l.first_zero, StopResult::Found(_)) {
            assert_eq!(f.first_zero, l.first_zero);
        }
    }
    fn cl(pool: &mut Pool, nodes: &[Node], cls: HierarchyClass) {
        assert_eq!(classify_hierarchy_kind(&cook(pool, nodes).0), cls);
    }

    #[test]
    fn hierarchy_lift_and_guarded_delta_coverage() {
        let mut pool = Pool::default();
        let c1 = vec![call(2, None, None, &[(&[0], &[], &[1])])];
        let mut c2 = vec![call(3, Some(4), None, &[(&[0, 1], &[], &[2])])];
        c2.extend(ops(&[(&[5], &[], &[3, 6]), (&[6], &[], &[5])]));
        let mut c3 = vec![call(3, None, None, &[(&[0], &[], &[1])])];
        c3.extend(ops(&[
            (&[4, 1], &[], &[5]),
            (&[2], &[], &[3, 6]),
            (&[6], &[], &[2]),
        ]));
        let mut c4 = vec![call(3, Some(4), None, &[(&[0, 1], &[], &[2])])];
        c4.extend(ops(&[(&[4], &[], &[0])]));
        cl(&mut pool, &c1, HierarchyClass::PureD0Tree);
        cl(&mut pool, &c2, HierarchyClass::AutonomousCalls);
        cl(&mut pool, &c3, HierarchyClass::ConstantTimerLinear);
        cl(&mut pool, &c4, HierarchyClass::GeneralHierarchical);

        let mut t1 = vec![call(2, Some(4), Some(3), SWAP)];
        t1.extend(ops(&[(&[5], &[], &[2, 6]), (&[6], &[], &[5])]));
        let (ir, ord) = cook(&mut pool, &t1);
        let dead = mi(&ord, &[7, 0, 1, 0, 0, 2, 0]);
        for t in [5u64, 17] {
            par(&mut pool, &ir, &dead, t, None);
            par(&mut pool, &ir, &dead, t, Some(p(&ord, 0)));
        }
        let b2: &[(&[u32], &[u32], &[u32])] =
            &[(&[0], &[], &[1]), (&[1], &[], &[2]), (&[2], &[], &[0])];
        let mut t2 = vec![call(3, Some(4), Some(5), b2)];
        t2.extend(ops(&[(&[6], &[], &[3, 7]), (&[7], &[], &[6])]));
        let (air, aord) = cook(&mut pool, &t2);
        let live = mi(&aord, &[10, 20, 30, 0, 1, 0, 1, 0]);
        par(&mut pool, &air, &live, 11, None);
        let big = ev(&mut pool, &air, &live, 1_000_000_000, None);
        assert_eq!(big.values[p(&aord, 5)], Nat::from_u64(999_999_999));
        assert_eq!(big.values[p(&aord, 0)], Nat::from_u64(60));
    }

    #[test]
    fn l1_resource_loop_and_depth2_constant_timer_folding() {
        let mut pool = Pool::default();
        let mut t = ops(&[(&[2], &[], &[3, 6]), (&[6], &[], &[2])]);
        let b3: &[(&[u32], &[u32], &[u32])] =
            &[(&[0], &[], &[7]), (&[7], &[], &[1]), (&[1], &[], &[0])];
        t.push(call(3, None, None, b3));
        t.extend(ops(&[(&[4, 0], &[], &[5]), (&[5], &[], &[0])]));
        let (ir, ord) = cook(&mut pool, &t);
        let ctl = HierarchyClass::ConstantTimerLinear;
        assert_eq!(classify_hierarchy_kind(&ir), ctl);
        let init = mi(&ord, &[5, 2, 3, 0, 25, 0, 0, 0]);
        for k in [4u64, 7, 15, 25] {
            par(&mut pool, &ir, &init, k, None);
            par(&mut pool, &ir, &init, k, Some(p(&ord, 4)));
        }
        let big = mi(&ord, &[5, 2, 3, 0, 10_000_000_000, 0, 0, 0]);
        let res = ev(&mut pool, &ir, &big, 10_000_000_000, Some(p(&ord, 4)));
        assert!(res.terminated && res.values[p(&ord, 4)].is_zero());

        let mut mid = ops(&[(&[5], &[], &[2, 6]), (&[6], &[], &[5])]);
        mid.push(call(2, None, None, SWAP));
        let mut l2 = vec![call_n(3, None, Some(4), mid)];
        l2.extend(ops(&[(&[7], &[], &[3, 8]), (&[8], &[], &[7])]));
        l2.extend(ops(&[(&[9, 0], &[], &[10]), (&[10], &[], &[0])]));
        let (d2ir, d2ord) = cook(&mut pool, &l2);
        assert_eq!(classify_hierarchy_kind(&d2ir), ctl);
        let d2i = mi(&d2ord, &[4, 2, 0, 5, 0, 3, 0, 100, 0, 50, 0]);
        for k in [1u64, 4, 15] {
            par(&mut pool, &d2ir, &d2i, k, None);
        }
        let d2b = mi(&d2ord, &[4, 2, 0, 5, 0, 3, 0, 100, 0, 1_000_000, 0]);
        let d2r = ev(&mut pool, &d2ir, &d2b, 1_000_000, Some(p(&d2ord, 9)));
        assert!(d2r.terminated && d2r.values[p(&d2ord, 9)].is_zero());

        let nr_c = call(1, None, None, &[(&[0], &[], &[3])]);
        let mut nr = vec![call_n(2, None, None, vec![nr_c])];
        nr.extend(ops(&[(&[4], &[], &[2, 5]), (&[5], &[], &[4])]));
        let (nrir, nrord) = cook(&mut pool, &nr);
        let nr_i = mi(&nrord, &[7, 500, 1_000_000, 0, 1_000_000, 0]);
        let nr_r = ev(&mut pool, &nrir, &nr_i, 100, None);
        assert_eq!(nr_r.values[p(&nrord, 3)], Nat::from_u64(7));
    }

    #[test]
    fn guarded_delta_pids_526_528_570_and_l2_outer_loop_t1e6() {
        let (mut pool, lim) = (Pool::default(), Limits::default());
        for pid in [526u64, 528, 570] {
            let ir = pool.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
            for st in [[10u64, 3, 5, 0], [10, 5, 3, 0], [10, 0, 5, 0]] {
                let init: Vec<Nat> = st[..ir.width].iter().copied().map(Nat::from_u64).collect();
                for t in [1u64, 5, 20] {
                    par(&mut pool, &ir, &init, t, None);
                    par(&mut pool, &ir, &init, t, Some(0));
                }
                let r = ev(&mut pool, &ir, &init, 1_000_000, None);
                assert_eq!(r.values, ev(&mut pool, &ir, &init, 20, None).values);
            }
        }
        let mut l2 = vec![call(0, Some(1), Some(3), &[(&[1, 2], &[], &[])])];
        l2.extend(ops(&[(&[4], &[], &[0, 5]), (&[5], &[], &[4])]));
        let (oir, oord) = cook(&mut pool, &l2);
        for (g, exp_c) in [(3u64, 1u64), (5, 1_000_001)] {
            let init = mi(&oord, &[2, g, 4, 0, 1, 0]);
            for t in [1u64, 5, 18] {
                par(&mut pool, &oir, &init, t, None);
            }
            let r = ev(&mut pool, &oir, &init, 1_000_000, None);
            assert_eq!(r.values[p(&oord, 3)], Nat::from_u64(exp_c));
        }
    }

    #[test]
    fn stern_brocot_large_horizon_and_oracle_parity() {
        let mut pool = Pool::default();
        let mut t = ops(&[
            (&[10], &[], &[1, 12]),
            (&[11], &[], &[2, 13]),
            (&[12], &[], &[4]),
            (&[13], &[], &[4]),
        ]);
        let sb = ops(&[
            (&[1, 2], &[], &[5]),
            (&[3], &[], &[6, 7]),
            (&[7], &[], &[3]),
            (&[6], &[1], &[0]),
            (&[3], &[], &[8, 9]),
            (&[9], &[], &[3]),
            (&[8], &[2], &[0]),
            (&[5], &[1], &[2]),
            (&[5], &[2], &[1]),
            (&[5], &[], &[1, 2]),
        ]);
        t.push(call_n(4, None, None, sb));
        let (ir, ord) = cook(&mut pool, &t);
        let gh = HierarchyClass::GeneralHierarchical;
        assert_eq!(classify_hierarchy_kind(&ir), gh);
        let oracle = |mut a: u64, mut b: u64| {
            let (mut s, mut f1, mut f2) = (0u64, 0u64, 0u64);
            while a != b {
                let gt = a > b;
                let q = if gt { (a - 1) / b } else { (b - 1) / a };
                s += q + if gt { f1 } else { f2 };
                if gt {
                    (f1, f2, a) = (0, f2 + q, a - q * b);
                } else {
                    (f2, f1, b) = (0, f1 + q, b - q * a);
                }
            }
            (s, a, b)
        };
        let c1 = [(13, 8), (21, 13), (100, 35)];
        let c2 = [(1_000_000_000, 7), (100_000_000, 61_803_399)];
        for (a, b) in c1.into_iter().chain(c2) {
            let init = mi(&ord, &[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, a, b, 0, 0]);
            let v = ev(&mut pool, &ir, &init, 1, None).values;
            let u = |k| v[p(&ord, k)].to_u64().unwrap();
            assert_eq!((u(0), u(1), u(2)), oracle(a, b));
        }
    }
}
