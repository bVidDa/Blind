use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;

use super::{
    DominantDelta, OctagonDbm, OctagonNeverCert, MAX_OCT_TRANSIENT, MAX_OCT_VARS,
    MAX_SPLIT_BRANCHES,
};
use crate::literal::step_ops_nat;
use crate::proof_cert::valid_proof_ops;

fn step_op_firing(mut dbm: OctagonDbm, op: &CompactOp) -> Vec<OctagonDbm> {
    let srcs = op.src_slice();
    let tgts = op.target_slice();
    if srcs.len() == 1 {
        let s = srcs[0] as usize;
        // Count multiplicities per target (handling target == src cleanly!).
        let mut self_mult = 0i128;
        let mut other: Vec<(usize, i128)> = Vec::new();
        for &t in tgts {
            let ti = t as usize;
            if ti == s {
                self_mult += 1;
            } else if let Some(slot) = other.iter_mut().find(|(v, _)| *v == ti) {
                slot.1 += 1;
            } else {
                other.push((ti, 1));
            }
        }
        for (dst, mult) in other {
            if !dbm.assign_add_scaled(dst, s, mult) {
                return Vec::new();
            }
        }
        if self_mult == 0 {
            dbm.assign_zero(s);
        } else if self_mult >= 2 && !dbm.assign_add_scaled(s, s, self_mult - 1) {
            return Vec::new();
        }
        return vec![dbm];
    }

    // 2-source delta op: exact tropical min(x_a, x_b) case split!
    let a = srcs[0] as usize;
    let b = srcs[1] as usize;
    let mut out = Vec::with_capacity(2);
    for (small, big) in [(a, b), (b, a)] {
        let mut br = dbm.clone();
        br.constrain_diff(small, big, 0); // x_small <= x_big
        if !br.close_strong() {
            continue;
        }
        // d = x_small: first add d to all targets != small, != big; track self-targets.
        let mut add_small = 0i128;
        let mut add_big = 0i128;
        let mut other: Vec<(usize, i128)> = Vec::new();
        for &t in tgts {
            let ti = t as usize;
            if ti == small {
                add_small += 1;
            } else if ti == big {
                add_big += 1;
            } else if let Some(slot) = other.iter_mut().find(|(v, _)| *v == ti) {
                slot.1 += 1;
            } else {
                other.push((ti, 1));
            }
        }
        let mut ok = true;
        for (dst, mult) in other {
            if !br.assign_add_scaled(dst, small, mult) {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        // Update big: x_big' = x_big - x_small + add_big * x_small = x_big + (add_big - 1) * x_small
        if add_big == 0 {
            if !br.assign_sub_ge(big, small) {
                continue;
            }
        } else if add_big >= 2 && !br.assign_add_scaled(big, small, add_big - 1) {
            continue;
        }
        // Update small: x_small' = add_small * x_small
        if add_small == 0 {
            br.assign_zero(small);
        } else if add_small >= 2 && !br.assign_add_scaled(small, small, add_small - 1) {
            continue;
        }
        out.push(br);
    }
    out
}

fn step_op_octagon(dbm: &OctagonDbm, op: &CompactOp) -> Vec<OctagonDbm> {
    let guards = op.guard_slice();
    if guards.is_empty() {
        return step_op_firing(dbm.clone(), op);
    }
    let mut out = Vec::new();
    // Firing branch: all guards >= 1.
    let mut fire = dbm.clone();
    for &g in guards {
        fire.constrain_lower(g as usize, 1);
    }
    if fire.close_strong() {
        out.extend(step_op_firing(fire, op));
    }
    // Non-firing branches: at least one guard == 0.
    for &g in guards {
        let mut nofire = dbm.clone();
        nofire.constrain_upper(g as usize, 0);
        if nofire.close_strong() {
            out.push(nofire);
        }
    }
    out
}

/// Sound one-pass abstract transfer of `ops` over an octagon, returning the exact octagon hull.
#[must_use]
pub fn step_pass_octagon(ops: &[CompactOp], start: &OctagonDbm) -> Option<OctagonDbm> {
    if !valid_proof_ops(ops, start.w) {
        return None;
    }
    let mut branches = vec![start.clone()];
    for op in ops {
        let mut next = Vec::new();
        for b in &branches {
            next.extend(step_op_octagon(b, op));
        }
        if next.is_empty() {
            return None;
        }
        if next.len() > MAX_SPLIT_BRANCHES {
            let mut acc = next[0].clone();
            for b in &next[1..] {
                acc = acc.join(b);
            }
            branches = vec![acc];
        } else {
            branches = next;
        }
    }
    let mut hull = branches[0].clone();
    for b in &branches[1..] {
        hull = hull.join(b);
    }
    Some(hull)
}

/// Exact widening `old ∇ new`: keep only constraints of `old` that are preserved by `new`.
#[must_use]
fn widen_octagon(old: &OctagonDbm, new: &OctagonDbm) -> OctagonDbm {
    let mut m = vec![None; old.dim * old.dim];
    for i in 0..old.dim {
        for j in 0..old.dim {
            let idx = i * old.dim + j;
            if let (Some(co), Some(cn)) = (old.m[idx], new.m[idx]) {
                if cn <= co {
                    m[idx] = Some(co);
                }
            }
        }
    }
    let mut out = OctagonDbm {
        w: old.w,
        dim: old.dim,
        m,
    };
    let _ = out.close_strong();
    out
}

/// Independently verify an `OctagonNeverCert` in exact arbitrary-precision arithmetic.
#[must_use]
pub fn verify_octagon_never_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &OctagonNeverCert,
) -> bool {
    if width == 0 || width > MAX_OCT_VARS || cert.stop_var >= width {
        return false;
    }
    if initial.len() != width
        || !valid_proof_ops(ops, width)
        || cert.transient_steps as usize > MAX_OCT_TRANSIENT
    {
        return false;
    }
    let mut cur = initial.to_vec();
    if cur[cert.stop_var].is_zero() {
        return false;
    }
    for _ in 0..cert.transient_steps {
        step_ops_nat(ops, &mut cur);
        if cur[cert.stop_var].is_zero() {
            return false;
        }
    }
    // Verify `cur` satisfies every serialized bound in exact arbitrary-precision `SignedInt`!
    for b in &cert.invariants {
        if b.lhs_var >= width || b.rhs_var >= width {
            return false;
        }
        let lx = SignedInt::from_nat(&cur[b.lhs_var]);
        let rx = SignedInt::from_nat(&cur[b.rhs_var]);
        let lt = if b.lhs_neg { lx.neg_ref() } else { lx };
        let rt = if b.rhs_neg { rx.neg_ref() } else { rx };
        let sum = lt.add_ref(&rt);
        let rhs = SignedInt::from_i128(b.rhs_const);
        if sum > rhs {
            return false;
        }
    }
    let Some(inv) = OctagonDbm::from_bounds(width, &cert.invariants) else {
        return false;
    };
    if inv.lower(cert.stop_var).is_none_or(|lo| lo < 1) {
        return false;
    }
    let Some(post) = step_pass_octagon(ops, &inv) else {
        return false;
    };
    post.is_subset_of(&inv)
}

/// Attempt to prove `StopResult::Never` via an exact inductive octagon invariant (`<= 3` transient
/// steps + widening to fixed point + independent exact verification).
#[must_use]
pub fn try_prove_never_octagon(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<OctagonNeverCert> {
    if width == 0 || width > MAX_OCT_VARS || stop_var >= width || ops.len() > 36 {
        return None;
    }
    if initial.len() != width || initial[stop_var].is_zero() || !valid_proof_ops(ops, width) {
        return None;
    }
    let mut cur = initial.to_vec();
    for t in 0..=MAX_OCT_TRANSIENT {
        if t > 0 {
            step_ops_nat(ops, &mut cur);
            if cur[stop_var].is_zero() {
                return None;
            }
        }
        let Some(mut inv) = OctagonDbm::from_point(&cur) else {
            continue;
        };
        // Kleene iteration with exact octagon widening (`<= 8` steps).
        for _ in 0..8 {
            let post = step_pass_octagon(ops, &inv)?;
            if post.is_subset_of(&inv) {
                if inv.lower(stop_var).is_some_and(|lo| lo >= 1) {
                    let cert = OctagonNeverCert {
                        stop_var,
                        transient_steps: t as u8,
                        invariants: inv.export_bounds(),
                    };
                    if verify_octagon_never_cert(ops, width, initial, &cert) {
                        return Some(cert);
                    }
                }
                break;
            }
            let joined = inv.join(&post);
            inv = widen_octagon(&inv, &joined);
            if inv.lower(stop_var).is_none_or(|lo| lo < 1) {
                break;
            }
        }
    }
    None
}

/// Detect delta ops whose branch ordering (`x_a <= x_b` or `x_b <= x_a`) is inductively invariant
/// from `initial`, enabling exact dominance simplification on coupled multi-delta cores.
#[must_use]
pub fn find_inductive_dominant_deltas(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
) -> Vec<DominantDelta> {
    if width == 0 || width > MAX_OCT_VARS || initial.len() != width || ops.len() > 36 {
        return Vec::new();
    }
    let Some(mut inv) = OctagonDbm::from_point(initial) else {
        return Vec::new();
    };
    let mut converged = false;
    for _ in 0..8 {
        let Some(post) = step_pass_octagon(ops, &inv) else {
            return Vec::new();
        };
        if post.is_subset_of(&inv) {
            converged = true;
            break;
        }
        let joined = inv.join(&post);
        inv = widen_octagon(&inv, &joined);
    }
    if !converged {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (idx, op) in ops.iter().enumerate() {
        if op.nsrc != 2 {
            continue;
        }
        let a = op.sources[0] as usize;
        let b = op.sources[1] as usize;
        if inv.diff_upper(a, b).is_some_and(|c| c <= 0) {
            out.push(DominantDelta {
                op_index: idx,
                winner_var: a,
                loser_var: b,
            });
        } else if inv.diff_upper(b, a).is_some_and(|c| c <= 0) {
            out.push(DominantDelta {
                op_index: idx,
                winner_var: b,
                loser_var: a,
            });
        }
    }
    out
}
