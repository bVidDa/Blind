//! Sound backward box-propagation and unbounded backward-ray certificates for `past::age`.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;

use crate::ir::CompactOp;
use crate::past::age::{add_vec, ImageConstraints};

const ALL_GOE_BOX_BUDGET: usize = 32;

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
    let lo = u.to_vec();
    let hi: Vec<Option<Nat>> = u.iter().cloned().map(Some).collect();
    let mut budget = ALL_GOE_BOX_BUDGET;
    walk_box_all_goe(ops, constraints, ops.len() - 1, &lo, &hi, &mut budget)
}

fn walk_box_all_goe(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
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
            constraints.is_lower_bound_guaranteed_goe(ops, x_lo)
        } else {
            walk_box_all_goe(ops, constraints, idx - 1, x_lo, x_hi, b)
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

    let transfer_bounds = |t_lo: &[Nat], t_hi: &[Option<Nat>]| -> Option<(Nat, Option<Nat>)> {
        let mut d_lo = Nat::ZERO;
        let mut d_hi: Option<Nat> = None;
        for &t in op.target_slice() {
            let ti = t as usize;
            d_hi = opt_nat_min(d_hi, &t_hi[ti]);
            if idx > 0 && constraints.must_zero_after[idx - 1][ti] && t_lo[ti] > d_lo {
                d_lo = t_lo[ti].clone();
            }
        }
        if d_hi.as_ref().is_some_and(|h| d_lo > *h) {
            return None;
        }
        Some((d_lo, d_hi))
    };

    let apply_targets =
        |x_lo: &mut [Nat], x_hi: &mut [Option<Nat>], d_lo: &Nat, d_hi: &Option<Nat>| {
            for &t in op.target_slice() {
                let ti = t as usize;
                if idx > 0 && constraints.must_zero_after[idx - 1][ti] {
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

    if !op.is_delta() {
        let s = op.sources[0] as usize;
        if !act_lo[s].is_zero() {
            return true;
        }
        act_hi[s] = Some(Nat::ZERO);
        let Some((d_lo, d_hi)) = transfer_bounds(&act_lo, &act_hi) else {
            return true;
        };
        apply_targets(&mut act_lo, &mut act_hi, &d_lo, &d_hi);
        act_lo[s] = d_lo;
        act_hi[s] = d_hi;
        step_down(&act_lo, &act_hi, budget)
    } else {
        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        for &(sm, bg) in &[(a, b), (b, a)] {
            if !act_lo[sm].is_zero() {
                continue;
            }
            let (mut x_lo, mut x_hi) = (act_lo.clone(), act_hi.clone());
            x_hi[sm] = Some(Nat::ZERO);
            let Some((d_lo, d_hi)) = transfer_bounds(&x_lo, &x_hi) else {
                continue;
            };
            apply_targets(&mut x_lo, &mut x_hi, &d_lo, &d_hi);
            x_lo[sm] = d_lo.clone();
            x_hi[sm] = d_hi.clone();
            x_lo[bg] = x_lo[bg].add_ref(&d_lo);
            x_hi[bg] = opt_nat_add(&x_hi[bg], &d_hi);
            if !step_down(&x_lo, &x_hi, budget) {
                return false;
            }
        }
        true
    }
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
