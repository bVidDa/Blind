//! Sound backward box-propagation and unbounded backward-ray certificates for `past::age`.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use smallvec::SmallVec;

use crate::ir::CompactOp;
use crate::past::age::{add_vec, ImageConstraints};
use crate::past::concrete::inv_prog_concrete;

const ALL_GOE_BOX_BUDGET: usize = 64;

type MinZeroClause = SmallVec<[u32; 4]>;
type MinZeroClauses = SmallVec<[MinZeroClause; 4]>;

fn opt_nat_min(a: Option<Nat>, b: &Option<Nat>) -> Option<Nat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y.clone())),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y.clone()),
        (None, None) => None,
    }
}

fn opt_nat_add(a: &Option<Nat>, b: &Option<Nat>) -> Option<Nat> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.add_ref(y)),
        _ => None,
    }
}

/// Exact prefix mutual-exclusion invariants: clauses `C` (of 2..=4 variables) guaranteed
/// to satisfy `min_{v in C} x[v] == 0` after executing `ops[0..=idx]` on any input `x_0 ∈ N^W`.
fn compute_must_min_zero_after(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
) -> Vec<MinZeroClauses> {
    let mut out = Vec::with_capacity(ops.len());
    let mut clauses: MinZeroClauses = SmallVec::new();
    for (idx, op) in ops.iter().enumerate() {
        if op.nsrc > 0 {
            let prev_mz = idx.checked_sub(1).map(|p| &constraints.must_zero_after[p]);
            let noop = prev_mz.is_some_and(|mz| {
                op.guard_slice().iter().any(|&g| mz[g as usize])
                    || op.src_slice().iter().any(|&s| mz[s as usize])
            }) || clauses.iter().any(|cl| {
                cl.iter()
                    .all(|v| op.src_slice().contains(v) || op.guard_slice().contains(v))
            });
            if !noop {
                for &t in op.target_slice() {
                    clauses.retain(|cl| !cl.contains(&t));
                }
                let mut cl: MinZeroClause = SmallVec::new();
                for &v in op.src_slice().iter().chain(op.guard_slice()) {
                    if !cl.contains(&v) {
                        cl.push(v);
                    }
                }
                if cl.len() >= 2 && cl.iter().all(|v| !op.target_slice().contains(v)) {
                    cl.sort_unstable();
                    if !clauses.contains(&cl) {
                        clauses.push(cl);
                    }
                }
            }
        }
        out.push(clauses.clone());
    }
    out
}

/// Soundly tighten box `[x_lo, x_hi]` against the image invariants of `ops[0..=prev_idx]`.
/// Returns `false` if the intersection is provably empty (vacuously GoE).
fn tighten_post_prefix(
    constraints: &ImageConstraints,
    min_zero_after: &[MinZeroClauses],
    prev_idx: usize,
    x_lo: &mut [Nat],
    x_hi: &mut [Option<Nat>],
) -> bool {
    for (v, &z) in constraints.must_zero_after[prev_idx].iter().enumerate() {
        if z {
            if !x_lo[v].is_zero() {
                return false;
            }
            x_hi[v] = Some(Nat::ZERO);
        }
    }
    for cl in &min_zero_after[prev_idx] {
        let mut non_pos_var: Option<usize> = None;
        let mut non_pos_count = 0usize;
        for &v in cl {
            let vi = v as usize;
            if x_lo[vi].is_zero() {
                non_pos_var = Some(vi);
                non_pos_count += 1;
            }
        }
        if non_pos_count == 0 {
            return false;
        }
        if non_pos_count == 1 {
            x_hi[non_pos_var.unwrap()] = Some(Nat::ZERO);
        }
    }
    for (lo, hi) in x_lo.iter().zip(x_hi.iter()) {
        if hi.as_ref().is_some_and(|h| h < lo) {
            return false;
        }
    }
    true
}

#[inline]
fn target_is_simple(op: &CompactOp, t: u32) -> bool {
    !op.src_slice().contains(&t) && op.target_slice().iter().filter(|&&x| x == t).count() == 1
}

/// Sound over-approximating backward interval propagator proving `P^{-1}(u) ⊆ GoE`.
///
/// Returns `true` ONLY when every concrete predecessor `x ∈ P^{-1}(u)` is provably
/// Garden of Eden (`P^{-1}(x) = ∅`), even when `|P^{-1}(u)| = ∞`.
pub(super) fn all_predecessors_guaranteed_goe(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    u: &[Nat],
) -> bool {
    if ops.is_empty() {
        return false;
    }
    let min_zero_after = compute_must_min_zero_after(ops, constraints);
    let lo = u.to_vec();
    let hi: Vec<Option<Nat>> = u.iter().cloned().map(Some).collect();
    let mut budget = ALL_GOE_BOX_BUDGET;
    walk_box_all_goe(
        ops,
        constraints,
        &min_zero_after,
        ops.len() - 1,
        &lo,
        &hi,
        &mut budget,
    )
}

/// Sound 1-pass reverse box propagation proving `[lo, hi] ∩ P(N^W) = ∅` (every state in the box is GoE).
fn is_box_guaranteed_goe(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    min_zero_after: &[MinZeroClauses],
    lo: &[Nat],
    hi: &[Option<Nat>],
) -> bool {
    if constraints.is_lower_bound_guaranteed_goe(ops, lo) {
        return true;
    }
    let mut cur_lo = lo.to_vec();
    let mut cur_hi = hi.to_vec();
    for j in (0..ops.len()).rev() {
        if !tighten_post_prefix(constraints, min_zero_after, j, &mut cur_lo, &mut cur_hi) {
            return true;
        }
        let op = &ops[j];
        if op.nsrc == 0 {
            continue;
        }
        let srcs = op.src_slice();
        let guards = op.guard_slice();
        let tgts = op.target_slice();
        let target_zero = tgts
            .iter()
            .any(|&t| cur_hi[t as usize].as_ref().is_some_and(Nat::is_zero));
        if target_zero
            && srcs.iter().all(|&s| !cur_lo[s as usize].is_zero())
            && guards.iter().all(|&g| !cur_lo[g as usize].is_zero())
        {
            return true;
        }
        let guard_zero = guards.iter().any(|&g| {
            !srcs.contains(&g)
                && !tgts.contains(&g)
                && cur_hi[g as usize].as_ref().is_some_and(Nat::is_zero)
        });
        if target_zero || guard_zero {
            continue;
        }
        for &s in srcs {
            let si = s as usize;
            if tgts.contains(&s) {
                cur_lo[si] = Nat::ZERO;
            }
            cur_hi[si] = None;
        }
        for &t in tgts {
            let ti = t as usize;
            cur_lo[ti] = Nat::ZERO;
            if srcs.contains(&t) {
                cur_hi[ti] = None;
            }
        }
    }
    false
}

fn walk_box_all_goe(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    min_zero_after: &[MinZeroClauses],
    idx: usize,
    lo: &[Nat],
    hi: &[Option<Nat>],
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;

    let step_down = |x_lo: &[Nat], x_hi: &[Option<Nat>], b: &mut usize| -> bool {
        if idx == 0 {
            is_box_guaranteed_goe(ops, constraints, min_zero_after, x_lo, x_hi)
        } else {
            let (mut n_lo, mut n_hi) = (x_lo.to_vec(), x_hi.to_vec());
            if !tighten_post_prefix(constraints, min_zero_after, idx - 1, &mut n_lo, &mut n_hi) {
                return true;
            }
            walk_box_all_goe(ops, constraints, min_zero_after, idx - 1, &n_lo, &n_hi, b)
        }
    };

    let op = &ops[idx];
    if op.nsrc == 0 {
        return step_down(lo, hi, budget);
    }

    // Branch 1: any guard can be zero -> op is a no-op.
    for &g in op.guard_slice() {
        let gi = g as usize;
        if lo[gi].is_zero() {
            let mut n_hi = hi.to_vec();
            n_hi[gi] = Some(Nat::ZERO);
            if !step_down(lo, &n_hi, budget) {
                return false;
            }
        }
    }

    // Branch 2: all guards positive -> op fired.
    if op
        .guard_slice()
        .iter()
        .any(|&g| hi[g as usize].as_ref().is_some_and(Nat::is_zero))
    {
        return true;
    }
    let mut act_lo = lo.to_vec();
    let mut act_hi = hi.to_vec();
    for &g in op.guard_slice() {
        let gi = g as usize;
        if act_lo[gi].is_zero() {
            act_lo[gi] = Nat::ONE;
        }
    }

    let transfer_bounds = |t_lo: &[Nat], t_hi: &[Option<Nat>]| -> Option<(Nat, Option<Nat>, u8)> {
        let mut d_lo = Nat::ZERO;
        let mut d_hi: Option<Nat> = None;
        let mut forced_mask = 0u8;
        for &t in op.target_slice() {
            d_hi = opt_nat_min(d_hi, &t_hi[t as usize]);
        }
        if idx > 0 {
            let prev_mz = &constraints.must_zero_after[idx - 1];
            let prev_clauses = &min_zero_after[idx - 1];
            for _ in 0..2 {
                let mut changed = false;
                for (slot, &t) in op.target_slice().iter().enumerate() {
                    if (forced_mask >> slot) & 1 != 0 || !target_is_simple(op, t) {
                        continue;
                    }
                    let ti = t as usize;
                    let mut forced = prev_mz[ti];
                    if !forced {
                        for cl in prev_clauses {
                            if !cl.contains(&t) {
                                continue;
                            }
                            let all_others_pos = cl.iter().all(|&other| {
                                if other == t {
                                    return true;
                                }
                                let oi = other as usize;
                                if !op.target_slice().contains(&other) {
                                    !t_lo[oi].is_zero()
                                        || (op.src_slice().contains(&other) && !d_lo.is_zero())
                                } else {
                                    target_is_simple(op, other)
                                        && d_hi.as_ref().is_some_and(|h| t_lo[oi] > *h)
                                }
                            });
                            if all_others_pos {
                                forced = true;
                                break;
                            }
                        }
                    }
                    if forced {
                        forced_mask |= 1u8 << slot;
                        if t_lo[ti] > d_lo {
                            d_lo = t_lo[ti].clone();
                            changed = true;
                        }
                    }
                }
                for cl in prev_clauses {
                    if cl.iter().all(|&v| target_is_simple(op, v)) {
                        if let Some(min_lo) = cl.iter().map(|&v| &t_lo[v as usize]).min() {
                            if *min_lo > d_lo {
                                d_lo = min_lo.clone();
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        if d_hi.as_ref().is_some_and(|h| d_lo > *h) {
            return None;
        }
        Some((d_lo, d_hi, forced_mask))
    };

    let apply_targets = |x_lo: &mut [Nat],
                         x_hi: &mut [Option<Nat>],
                         d_lo: &Nat,
                         d_hi: &Option<Nat>,
                         forced_mask: u8| {
        for (slot, &t) in op.target_slice().iter().enumerate() {
            let ti = t as usize;
            if (forced_mask >> slot) & 1 != 0 {
                x_lo[ti] = Nat::ZERO;
                x_hi[ti] = Some(Nat::ZERO);
            } else {
                x_lo[ti] = d_hi
                    .as_ref()
                    .and_then(|h| x_lo[ti].sub_checked(h))
                    .unwrap_or(Nat::ZERO);
                x_hi[ti] = x_hi[ti]
                    .as_ref()
                    .map(|h| h.sub_checked(d_lo).unwrap_or(Nat::ZERO));
            }
        }
    };

    let eval_interval_or_split = |base_lo: &[Nat],
                                  base_hi: &[Option<Nat>],
                                  d_lo: &Nat,
                                  d_hi: &Option<Nat>,
                                  forced_mask: u8,
                                  src_pair: Option<(usize, usize)>,
                                  b: &mut usize|
     -> bool {
        let run_sub = |sub_lo: &Nat, sub_hi: &Option<Nat>, b: &mut usize| -> bool {
            let (mut x_lo, mut x_hi) = (base_lo.to_vec(), base_hi.to_vec());
            apply_targets(&mut x_lo, &mut x_hi, sub_lo, sub_hi, forced_mask);
            match src_pair {
                None => {
                    let s = op.sources[0] as usize;
                    x_lo[s] = sub_lo.clone();
                    x_hi[s] = sub_hi.clone();
                }
                Some((sm, bg)) => {
                    x_lo[sm] = sub_lo.clone();
                    x_hi[sm] = sub_hi.clone();
                    x_lo[bg] = x_lo[bg].add_ref(sub_lo);
                    x_hi[bg] = opt_nat_add(&x_hi[bg], sub_hi);
                }
            }
            step_down(&x_lo, &x_hi, b)
        };
        if run_sub(d_lo, d_hi, b) {
            return true;
        }
        let Some(hi_d) = d_hi else {
            return false;
        };
        if d_lo >= hi_d {
            return false;
        }
        if !run_sub(d_lo, &Some(d_lo.clone()), b) || !run_sub(hi_d, &Some(hi_d.clone()), b) {
            return false;
        }
        let mid_lo = d_lo.add_u64(1);
        if let Some(mid_hi) = hi_d.sub_checked(&Nat::ONE) {
            if mid_lo <= mid_hi && !run_sub(&mid_lo, &Some(mid_hi), b) {
                return false;
            }
        }
        true
    };

    if !op.is_delta() {
        let s = op.sources[0] as usize;
        if !act_lo[s].is_zero() {
            return true;
        }
        act_hi[s] = Some(Nat::ZERO);
        let Some((d_lo, d_hi, forced_mask)) = transfer_bounds(&act_lo, &act_hi) else {
            return true;
        };
        eval_interval_or_split(&act_lo, &act_hi, &d_lo, &d_hi, forced_mask, None, budget)
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        for &(sm, bg) in &[(a, b), (b, a)] {
            if !act_lo[sm].is_zero() {
                continue;
            }
            let (x_lo, mut x_hi) = (act_lo.clone(), act_hi.clone());
            x_hi[sm] = Some(Nat::ZERO);
            let Some((d_lo, d_hi, forced_mask)) = transfer_bounds(&x_lo, &x_hi) else {
                continue;
            };
            if !eval_interval_or_split(
                &x_lo,
                &x_hi,
                &d_lo,
                &d_hi,
                forced_mask,
                Some((sm, bg)),
                budget,
            ) {
                return false;
            }
        }
        true
    }
}

fn sub_nonneg_nz(a: &[Nat], b: &[Nat]) -> Option<Vec<Nat>> {
    let mut diff = Vec::with_capacity(a.len());
    let mut any_nz = false;
    for (ai, bi) in a.iter().zip(b.iter()) {
        let d = ai.sub_checked(bi)?;
        any_nz |= !d.is_zero();
        diff.push(d);
    }
    any_nz.then_some(diff)
}

/// Soundly certify an unbounded backward ray from `u` using sampled predecessors `preds`
/// (and 1-step lookahead from non-GoE predecessors, plus exact coordinate-step probes).
pub(super) fn try_certify_ray_from_preds(
    ops: &[CompactOp],
    width: usize,
    u: &[Nat],
    preds: &[Vec<Nat>],
) -> bool {
    for pr in preds {
        if let Some(delta) = sub_nonneg_nz(pr, u) {
            if certify_unbounded_backward_ray(ops, u, &delta) {
                return true;
            }
        }
    }
    for pr in preds.iter().take(16) {
        let info2 = inv_prog_concrete(ops, width, pr, 16);
        for pr2 in &info2.predecessors {
            if let Some(delta) = sub_nonneg_nz(pr2, pr) {
                if certify_unbounded_backward_ray(ops, pr, &delta) {
                    return true;
                }
            }
        }
    }
    let mut delta = vec![Nat::ZERO; width];
    for v in 0..width {
        for uv in u {
            if uv.is_zero() {
                continue;
            }
            delta[v] = uv.clone();
            if certify_unbounded_backward_ray(ops, u, &delta) {
                return true;
            }
        }
        delta[v] = Nat::ZERO;
    }
    false
}

/// Certify an infinite acyclic backward ray `y_k = u + k * delta` (`delta >= 0, delta != 0`)
/// where `P(u + k * delta) = u + (k - 1) * delta` holds for every `k >= 1`.
pub(super) fn certify_unbounded_backward_ray(ops: &[CompactOp], u: &[Nat], delta: &[Nat]) -> bool {
    let mut lo = add_vec(u, delta);
    let mut d_vec = delta.to_vec();
    for op in ops {
        if op.nsrc == 0 {
            continue;
        }
        let mut guard_zero = false;
        for &g in op.guard_slice() {
            let gi = g as usize;
            let lz = lo[gi].is_zero();
            let dz = d_vec[gi].is_zero();
            if lz && dz {
                guard_zero = true;
                break;
            }
            if lz {
                return false;
            }
        }
        if guard_zero {
            continue;
        }
        let (al, ad) = if !op.is_delta() {
            let s = op.sources[0] as usize;
            (
                core::mem::replace(&mut lo[s], Nat::ZERO),
                core::mem::replace(&mut d_vec[s], Nat::ZERO),
            )
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            if (lo[a].is_zero() && d_vec[a].is_zero()) || (lo[b].is_zero() && d_vec[b].is_zero()) {
                continue;
            }
            let (sm, bg) = if lo[a] <= lo[b] && d_vec[a] <= d_vec[b] {
                (a, b)
            } else if lo[b] <= lo[a] && d_vec[b] <= d_vec[a] {
                (b, a)
            } else {
                return false;
            };
            let x = core::mem::replace(&mut lo[sm], Nat::ZERO);
            let xd = core::mem::replace(&mut d_vec[sm], Nat::ZERO);
            lo[bg] = lo[bg].sub_checked(&x).expect("lo[sm] <= lo[bg]");
            d_vec[bg] = d_vec[bg].sub_checked(&xd).expect("d[sm] <= d[bg]");
            (x, xd)
        };
        for &t in op.target_slice() {
            lo[t as usize].add_assign_ref(&al);
            d_vec[t as usize].add_assign_ref(&ad);
        }
    }
    lo == u && d_vec == delta
}
