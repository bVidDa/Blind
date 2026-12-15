//! 1-step & 2-step symbolic pullback candidate generator for Axiom 16 (`PassLinearInvariant`).
//!
//! Seeds `x_v >= 1` for every active coordinate that remains strictly positive across a short
//! prefix trace (`s0..s_k`), then pulls back `c^T * L_b * x >= 1` through every compiled pass
//! branch `b` visited on the trace (projected onto `active`, GCD-normalized, bounded integer
//! coefficients `|c_i| <= 16`, capped at `<= 48` candidates). Zero-float exact `Nat`/`SignedInt`.

use blind_bigint::{Nat, SignedInt};

use crate::l0::pass_polyhedron::CompiledPassBranch;

pub const PULLBACK_TRACE_STEPS: usize = 8;
pub const MAX_PULLBACK_COEFF: i64 = 16;
pub const MAX_PULLBACK_CANDS: usize = 48;

fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref()
    } else {
        x.clone()
    }
    .to_nat()
    .unwrap_or(Nat::ZERO)
}

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

fn dot_sn(w: &[SignedInt], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |acc, (wi, xi)| {
        if wi.is_zero() || xi.is_zero() {
            acc
        } else {
            acc.add_ref(&wi.mul_ref(&SignedInt::from_nat(xi)))
        }
    })
}

fn dot_i64(w: &[i64], x: &[Nat]) -> SignedInt {
    w.iter().zip(x).fold(SignedInt::ZERO, |acc, (&wi, xi)| {
        if wi == 0 || xi.is_zero() {
            acc
        } else {
            acc.add_ref(&SignedInt::from_i64(wi).mul_ref(&SignedInt::from_nat(xi)))
        }
    })
}

/// Compute `w' = proj_active(w^T * map)`, GCD-normalize, enforce `|w'_j| <= MAX_PULLBACK_COEFF`,
/// and verify `w' . s >= 1` at every point in `trace_states`.
fn pullback_one(
    w: &[i64],
    map: &[Vec<SignedInt>],
    is_active: &[bool],
    trace_states: &[Vec<Nat>],
) -> Option<Vec<i64>> {
    let width = w.len();
    let mut raw = vec![SignedInt::ZERO; width];
    for (i, &wi) in w.iter().enumerate() {
        if wi == 0 {
            continue;
        }
        let ws = SignedInt::from_i64(wi);
        for (j, mij) in map[i].iter().enumerate() {
            if is_active[j] && !mij.is_zero() {
                raw[j] = raw[j].add_ref(&ws.mul_ref(mij));
            }
        }
    }

    let g = raw.iter().fold(Nat::ZERO, |acc, x| {
        if x.is_zero() || acc.is_one() {
            acc
        } else {
            gcd_nat(acc, abs_nat(x))
        }
    });
    if g.is_zero() {
        return None;
    }

    let gs = SignedInt::from_nat(&g);
    let mut out = Vec::with_capacity(width);
    let mut has_pos = false;
    for x in &raw {
        let norm = if g.is_one() {
            x.clone()
        } else {
            x.div_floor(&gs)
        };
        let SignedInt::Small(v128) = norm else {
            return None;
        };
        let v = i64::try_from(v128).ok()?;
        if v.abs() > MAX_PULLBACK_COEFF {
            return None;
        }
        has_pos |= v > 0;
        out.push(v);
    }
    if !has_pos {
        return None;
    }
    if trace_states
        .iter()
        .all(|st| dot_i64(&out, st) >= SignedInt::ONE)
    {
        Some(out)
    } else {
        None
    }
}

fn push_unique(
    seen: &mut Vec<Vec<i64>>,
    vec_w: Vec<i64>,
    out_layer: Option<&mut Vec<Vec<i64>>>,
) -> bool {
    if seen.len() >= MAX_PULLBACK_CANDS || seen.contains(&vec_w) {
        return false;
    }
    if let Some(layer) = out_layer {
        layer.push(vec_w.clone());
    }
    seen.push(vec_w);
    true
}

/// Simulate a short bounded trace `[initial, T(initial), ..., T^n(initial)]`, returning `None`
/// immediately if `stop_var` hits `0` along the trace.
pub(crate) fn build_pullback_trace(
    ops: &[blind_ir::CompactOp],
    initial: &[Nat],
    stop_var: usize,
    max_steps: usize,
) -> Option<Vec<Vec<Nat>>> {
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(2048);
    let mut traj = Vec::with_capacity(max_steps + 1);
    let mut cur = initial.to_vec();
    traj.push(cur.clone());
    for _ in 0..max_steps {
        crate::literal::step_ops_nat(ops, &mut cur);
        if cur[stop_var].is_zero() {
            return None;
        }
        traj.push(cur.clone());
        if cur.iter().any(|v| v.bit_len() > bit_cap) {
            break;
        }
    }
    Some(traj)
}

/// Collect 0-, 1-, and 2-step symbolic pullback candidates `w . x >= 1` across branches
/// visited along `trace_states`.
#[must_use]
pub(crate) fn collect_pullback_candidates(
    branches: &[CompiledPassBranch],
    active: &[usize],
    trace_states: &[Vec<Nat>],
    stop_var: usize,
    width: usize,
) -> Vec<(Vec<i64>, SignedInt)> {
    if width == 0 || active.is_empty() || trace_states.is_empty() || branches.is_empty() {
        return Vec::new();
    }

    let mut visited = Vec::new();
    for st in trace_states {
        if let Some(bi) = branches
            .iter()
            .position(|b| b.region.iter().all(|(a, r)| dot_sn(a, st) >= *r))
        {
            if !visited.contains(&bi) {
                visited.push(bi);
            }
        }
    }
    if visited.is_empty() {
        return Vec::new();
    }

    let mut is_active = vec![false; width];
    for &v in active {
        if v < width {
            is_active[v] = true;
        }
    }

    let mut seen: Vec<Vec<i64>> = Vec::with_capacity(MAX_PULLBACK_CANDS);
    let mut seeds: Vec<Vec<i64>> = Vec::new();

    // Prioritize `stop_var` first, then all other active coordinates positive along the trace.
    let ordered_vars =
        core::iter::once(stop_var).chain(active.iter().copied().filter(|&v| v != stop_var));
    for v in ordered_vars {
        if v < width && is_active[v] && trace_states.iter().all(|st| !st[v].is_zero()) {
            let mut e = vec![0i64; width];
            e[v] = 1;
            push_unique(&mut seen, e, Some(&mut seeds));
        }
    }

    // 1-step pullbacks through every visited branch.
    let mut step1: Vec<Vec<i64>> = Vec::new();
    's1: for w in &seeds {
        for &bi in &visited {
            if seen.len() >= MAX_PULLBACK_CANDS {
                break 's1;
            }
            if let Some(pw) = pullback_one(w, &branches[bi].map, &is_active, trace_states) {
                push_unique(&mut seen, pw, Some(&mut step1));
            }
        }
    }

    // 2-step pullbacks through every visited branch.
    's2: for w in &step1 {
        for &bi in &visited {
            if seen.len() >= MAX_PULLBACK_CANDS {
                break 's2;
            }
            if let Some(pw) = pullback_one(w, &branches[bi].map, &is_active, trace_states) {
                push_unique(&mut seen, pw, None);
            }
        }
    }

    seen.into_iter().map(|w| (w, SignedInt::ONE)).collect()
}
