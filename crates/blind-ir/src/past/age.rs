//! Exact Backward Accelerator `P^{-T}(y)` and Exact Age computation for TIPL programs.
//!
//! Exploits **Image-Subspace Spine Pruning** (caterpillar past-trees where almost all
//! 1-step predecessors are immediate Garden-of-Eden leaves) and an exact `O(|ops|)`
//! parametric symbolic leap certifier to jump affine backward spines of length `10^18+`
//! in microseconds with zero unsoundness and zero floating-point arithmetic.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::Serialize;

use crate::ir::{CompactOp, RegionIr};
use crate::past::age_bounds::{all_predecessors_guaranteed_goe, certify_unbounded_backward_ray};
use crate::past::concrete::{inv_prog_concrete, step_ops_nat, InDegreeKind};
use crate::past::hier_past::{inv_region_concrete, MAX_PAST_NESTING_DEPTH};

const SPINE_INV_MAX_PREDS: usize = 128;
const PARAM_ENUM_MAX_D: u64 = 32;

/// Exact classification of the backward age `sup { k >= 0 : exists x, P^k(x) = y }`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum AgeKind {
    GardenOfEden,
    ExactFinite,
    InfiniteCycle,
    InfiniteRay,
    Unknown,
}

/// Result of exact backward age computation for a state `y`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgeResult {
    pub kind: AgeKind,
    pub age: Option<Nat>,
    pub primordial: Option<Vec<Nat>>,
    pub cycle_period: Option<u64>,
    pub accelerated_steps: Nat,
    pub spine_steps: u64,
}

impl AgeResult {
    fn goe(y: &[Nat]) -> Self {
        Self {
            kind: AgeKind::GardenOfEden,
            age: Some(Nat::ZERO),
            primordial: Some(y.to_vec()),
            cycle_period: None,
            accelerated_steps: Nat::ZERO,
            spine_steps: 0,
        }
    }

    fn finite(age: Nat, primordial: Option<Vec<Nat>>, accelerated_steps: Nat, spine_steps: u64) -> Self {
        Self {
            kind: AgeKind::ExactFinite,
            age: Some(age),
            primordial,
            cycle_period: None,
            accelerated_steps,
            spine_steps,
        }
    }

    fn terminal(kind: AgeKind, cycle_period: Option<u64>, accelerated_steps: Nat, spine_steps: u64) -> Self {
        Self {
            kind,
            age: None,
            primordial: None,
            cycle_period,
            accelerated_steps,
            spine_steps,
        }
    }
}

/// Exact structural image invariants of a flat program `ops`:
/// variables guaranteed 0 after each prefix, variables guaranteed 0 in `P(N^W)`,
/// and unguarded delta source pairs `(a, b)` satisfying `y[a] == 0 || y[b] == 0` in `P(N^W)`.
pub(super) struct ImageConstraints {
    pub(super) must_zero_after: Vec<Vec<bool>>,
    must_zero_out: Vec<bool>,
    must_zero_pairs_out: Vec<(usize, usize)>,
}

impl ImageConstraints {
    fn analyze(ops: &[CompactOp], width: usize) -> Self {
        let mut must_zero_after = Vec::with_capacity(ops.len());
        let mut mz = vec![false; width];
        let mut pairs: Vec<(usize, usize)> = Vec::new();

        for op in ops {
            if op.nsrc > 0 {
                let noop = op.guard_slice().iter().any(|&g| mz[g as usize])
                    || op.src_slice().iter().any(|&s| mz[s as usize]);
                if !noop {
                    if op.nguard == 0 && op.nsrc == 1 && !op.target_slice().contains(&op.sources[0]) {
                        mz[op.sources[0] as usize] = true;
                    }
                    for &t in op.target_slice() {
                        let ti = t as usize;
                        mz[ti] = false;
                        pairs.retain(|&(a, b)| a != ti && b != ti);
                    }
                    if op.nguard == 0
                        && op.is_delta()
                        && !op.target_slice().contains(&op.sources[0])
                        && !op.target_slice().contains(&op.sources[1])
                    {
                        pairs.push((op.sources[0] as usize, op.sources[1] as usize));
                    }
                }
            }
            must_zero_after.push(mz.clone());
        }
        let must_zero_out = must_zero_after.last().cloned().unwrap_or_else(|| vec![false; width]);
        Self { must_zero_after, must_zero_out, must_zero_pairs_out: pairs }
    }

    #[inline]
    fn is_interval_guaranteed_goe(&self, ops: &[CompactOp], lo: &[Nat], hi: &[Nat]) -> bool {
        let pos_both = |v: usize| !lo[v].is_zero() && !hi[v].is_zero();
        if self.must_zero_out.iter().enumerate().any(|(v, &z)| z && pos_both(v)) {
            return true;
        }
        if self.must_zero_pairs_out.iter().any(|&(a, b)| pos_both(a) && pos_both(b)) {
            return true;
        }
        ops.last().is_some_and(|last| {
            last.nsrc > 0
                && last.guard_slice().iter().all(|&g| pos_both(g as usize))
                && last.src_slice().iter().all(|&s| pos_both(s as usize))
        })
    }

    #[inline]
    fn is_guaranteed_goe_state(&self, ops: &[CompactOp], st: &[Nat]) -> bool {
        self.is_interval_guaranteed_goe(ops, st, st)
    }

    /// Soundly check whether every state `x` with `x[v] >= lo[v]` for all `v` is Garden of Eden.
    #[inline]
    pub(super) fn is_lower_bound_guaranteed_goe(&self, ops: &[CompactOp], lo: &[Nat]) -> bool {
        let pos = |v: usize| !lo[v].is_zero();
        if self.must_zero_out.iter().enumerate().any(|(v, &z)| z && pos(v)) {
            return true;
        }
        if self.must_zero_pairs_out.iter().any(|&(a, b)| pos(a) && pos(b)) {
            return true;
        }
        ops.last().is_some_and(|last| {
            last.nsrc > 0
                && last.guard_slice().iter().all(|&g| pos(g as usize))
                && last.src_slice().iter().all(|&s| pos(s as usize))
        })
    }
}

fn sub_vec_nonneg(a: &[Nat], b: &[Nat]) -> Option<Vec<Nat>> {
    let mut diff = Vec::with_capacity(a.len());
    let mut any_nz = false;
    for (ai, bi) in a.iter().zip(b.iter()) {
        let d = ai.sub_checked(bi)?;
        any_nz |= !d.is_zero();
        diff.push(d);
    }
    any_nz.then_some(diff)
}

fn sub_scaled_vec(base: &[Nat], delta: &[Nat], t: &Nat) -> Option<Vec<Nat>> {
    let mut out = Vec::with_capacity(base.len());
    for (bv, dv) in base.iter().zip(delta.iter()) {
        out.push(if dv.is_zero() || t.is_zero() {
            bv.clone()
        } else {
            bv.sub_checked(&dv.mul_ref(t))?
        });
    }
    Some(out)
}

pub(super) fn add_vec(a: &[Nat], b: &[Nat]) -> Vec<Nat> {
    a.iter().zip(b.iter()).map(|(x, y)| x.add_ref(y)).collect()
}

/// Compute `min_{delta[i] > 0} floor((u[i] - 1) / delta[i])`, keeping positive support of `u`.
fn max_safe_leap(u: &[Nat], delta: &[Nat]) -> Nat {
    let mut best: Option<Nat> = None;
    for (uv, dv) in u.iter().zip(delta.iter()) {
        if dv.is_zero() {
            continue;
        }
        let Some(num) = uv.sub_checked(&Nat::ONE) else { return Nat::ZERO };
        let (q, _) = num.div_rem(dv);
        best = Some(best.map_or(q.clone(), |prev| prev.min(q)));
    }
    best.unwrap_or(Nat::ZERO)
}

/// Certify forward exactness `P(s(k)) == s(k+1)` for all `k in 0..T` via affine endpoints.
fn certify_forward_interval(ops: &[CompactOp], s0: &[Nat], s_last: &[Nat], s1: &[Nat], u2: &[Nat]) -> bool {
    let (mut lo, mut hi) = (s0.to_vec(), s_last.to_vec());
    for op in ops {
        if op.nsrc == 0 {
            continue;
        }
        let mut guard_zero = false;
        for &g in op.guard_slice() {
            let (lz, hz) = (lo[g as usize].is_zero(), hi[g as usize].is_zero());
            if lz && hz { guard_zero = true; break; }
            if lz != hz { return false; }
        }
        if guard_zero {
            continue;
        }
        let (al, ah) = if !op.is_delta() {
            let s = op.sources[0] as usize;
            (core::mem::replace(&mut lo[s], Nat::ZERO), core::mem::replace(&mut hi[s], Nat::ZERO))
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            if (lo[a].is_zero() && hi[a].is_zero()) || (lo[b].is_zero() && hi[b].is_zero()) {
                continue;
            }
            let (sm, bg) = if lo[a] <= lo[b] && hi[a] <= hi[b] {
                (a, b)
            } else if lo[b] <= lo[a] && hi[b] <= hi[a] {
                (b, a)
            } else {
                return false;
            };
            let x = core::mem::replace(&mut lo[sm], Nat::ZERO);
            let y = core::mem::replace(&mut hi[sm], Nat::ZERO);
            lo[bg] = lo[bg].sub_checked(&x).expect("lo[sm] <= lo[bg]");
            hi[bg] = hi[bg].sub_checked(&y).expect("hi[sm] <= hi[bg]");
            (x, y)
        };
        for &t in op.target_slice() {
            lo[t as usize].add_assign_ref(&al);
            hi[t as usize].add_assign_ref(&ah);
        }
    }
    lo == s1 && hi == u2
}

fn apply_inv_pair(op: &CompactOp, y_lo: &[Nat], y_hi: &[Nat], d_lo: &Nat, d_hi: &Nat) -> Option<(Vec<Nat>, Vec<Nat>)> {
    let (mut x_lo, mut x_hi) = (y_lo.to_vec(), y_hi.to_vec());
    for &s in op.src_slice() {
        x_lo[s as usize].add_assign_ref(d_lo);
        x_hi[s as usize].add_assign_ref(d_hi);
    }
    for &t in op.target_slice() {
        x_lo[t as usize] = x_lo[t as usize].sub_checked(d_lo)?;
        x_hi[t as usize] = x_hi[t as usize].sub_checked(d_hi)?;
    }
    Some((x_lo, x_hi))
}

fn dominant_target(op: &CompactOp, y_lo: &[Nat], y_hi: &[Nat]) -> Option<usize> {
    match op.target_slice() {
        [t0] => Some(*t0 as usize),
        [t0, t1] => {
            let (a, b) = (*t0 as usize, *t1 as usize);
            if y_lo[a] <= y_lo[b] && y_hi[a] <= y_hi[b] { Some(a) }
            else if y_lo[b] <= y_lo[a] && y_hi[b] <= y_hi[a] { Some(b) }
            else { None }
        }
        _ => None,
    }
}

fn is_target_forced_zero_before(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    idx: usize,
    t: usize,
    y_lo: &[Nat],
    y_hi: &[Nat],
    t_dom: Option<usize>,
) -> bool {
    if constraints.must_zero_after[idx - 1][t] {
        return true;
    }
    let prev = &ops[idx - 1];
    if prev.nsrc != 1 || prev.sources[0] as usize != t || prev.target_slice().contains(&prev.sources[0]) {
        return false;
    }
    let cur = &ops[idx];
    prev.guard_slice().iter().all(|&g| {
        let gi = g as usize;
        if cur.target_slice().contains(&g) {
            t_dom.is_some_and(|td| td != gi && y_lo[td] < y_lo[gi] && y_hi[td] < y_hi[gi])
        } else {
            !y_lo[gi].is_zero() && !y_hi[gi].is_zero()
        }
    })
}

/// Generic parametric backward inverter over an affine post-state interval `(y_lo, y_hi)`.
#[allow(clippy::too_many_arguments)]
fn walk_param_inv<F: FnMut(&[Nat], &[Nat]) -> bool>(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    idx: usize,
    y_lo: &[Nat],
    y_hi: &[Nat],
    budget: &mut usize,
    on_leaf: &mut F,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;

    let op = &ops[idx];
    let step_down = |x_lo: &[Nat], x_hi: &[Nat], b: &mut usize, f: &mut F| -> bool {
        if idx == 0 { f(x_lo, x_hi) } else { walk_param_inv(ops, constraints, idx - 1, x_lo, x_hi, b, f) }
    };

    if op.nsrc == 0 {
        return step_down(y_lo, y_hi, budget, on_leaf);
    }
    let mut guard_zero = false;
    for &g in op.guard_slice() {
        let (lz, hz) = (y_lo[g as usize].is_zero(), y_hi[g as usize].is_zero());
        if lz && hz { guard_zero = true; break; }
        if lz != hz { return false; }
    }
    if guard_zero {
        return step_down(y_lo, y_hi, budget, on_leaf);
    }
    if op.src_slice().iter().all(|&s| !y_lo[s as usize].is_zero() && !y_hi[s as usize].is_zero()) {
        return true; // Uniform GoE branch.
    }
    if !op.src_slice().iter().any(|&s| y_lo[s as usize].is_zero() && y_hi[s as usize].is_zero()) {
        return false;
    }

    if idx == 0 {
        if op.src_slice().iter().any(|&s| constraints.must_zero_out[s as usize]) {
            return on_leaf(y_lo, y_hi);
        }
        if op.ntarget > 0 {
            if let Some(&t) = op.target_slice().iter().find(|&&t| constraints.must_zero_out[t as usize]) {
                return apply_forced_target(ops, constraints, idx, op, t, y_lo, y_hi, budget, on_leaf);
            }
        }
    }
    if op.ntarget == 0 {
        return false;
    }

    let t_dom = dominant_target(op, y_lo, y_hi);
    if idx > 0 {
        if let Some(&t) = op
            .target_slice()
            .iter()
            .find(|&&t| is_target_forced_zero_before(ops, constraints, idx, t as usize, y_lo, y_hi, t_dom))
        {
            return apply_forced_target(ops, constraints, idx, op, t, y_lo, y_hi, budget, on_leaf);
        }
    }

    if let Some(td) = t_dom {
        if y_lo[td] == y_hi[td] {
            if let Some(c) = y_lo[td].to_u64().filter(|&v| v <= PARAM_ENUM_MAX_D) {
                for d in 0..=c {
                    let dn = Nat::from_u64(d);
                    let Some((x_lo, x_hi)) = apply_inv_pair(op, y_lo, y_hi, &dn, &dn) else { return false };
                    if !step_down(&x_lo, &x_hi, budget, on_leaf) {
                        return false;
                    }
                }
                return true;
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn apply_forced_target<F: FnMut(&[Nat], &[Nat]) -> bool>(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    idx: usize,
    op: &CompactOp,
    t: u32,
    y_lo: &[Nat],
    y_hi: &[Nat],
    budget: &mut usize,
    on_leaf: &mut F,
) -> bool {
    let ti = t as usize;
    let tgts = op.target_slice();
    if tgts.len() == 2 {
        let other = if tgts[0] == t { tgts[1] } else { tgts[0] } as usize;
        if y_lo[ti] > y_lo[other] && y_hi[ti] > y_hi[other] {
            return true;
        }
        if !(y_lo[ti] <= y_lo[other] && y_hi[ti] <= y_hi[other]) {
            return false;
        }
    }
    let Some((x_lo, x_hi)) = apply_inv_pair(op, y_lo, y_hi, &y_lo[ti], &y_hi[ti]) else {
        return false;
    };
    if idx == 0 {
        on_leaf(&x_lo, &x_hi)
    } else {
        walk_param_inv(ops, constraints, idx - 1, &x_lo, &x_hi, budget, on_leaf)
    }
}

/// Exact `O(|ops|)` symbolic certification of a backward leap `u2 -> u2 - t * delta`.
fn certify_backward_leap(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    u2: &[Nat],
    delta: &[Nat],
    t: &Nat,
) -> bool {
    if t.is_zero() || ops.is_empty() {
        return false;
    }
    let Some(s0) = sub_scaled_vec(u2, delta, t) else { return false };
    let s1 = add_vec(&s0, delta);
    let Some(s_last) = sub_vec_nonneg(u2, delta) else { return false };
    if !certify_forward_interval(ops, &s0, &s_last, &s1, u2) {
        return false;
    }
    let (mut found_spine, mut budget) = (false, 512usize);
    let ok = walk_param_inv(ops, constraints, ops.len() - 1, &s1, u2, &mut budget, &mut |w_lo, w_hi| {
        if constraints.is_interval_guaranteed_goe(ops, w_lo, w_hi) {
            true
        } else if w_lo == s0.as_slice() && w_hi == s_last.as_slice() {
            found_spine = true;
            true
        } else {
            false
        }
    });
    ok && found_spine
}

fn find_certified_leap(
    ops: &[CompactOp],
    constraints: &ImageConstraints,
    u2: &[Nat],
    delta: &[Nat],
    max_t: &Nat,
) -> Option<Nat> {
    if max_t.is_zero() {
        return None;
    }
    if certify_backward_leap(ops, constraints, u2, delta, max_t) {
        return Some(max_t.clone());
    }
    if max_t <= &Nat::ONE {
        return None;
    }
    let (mut lo, mut hi, two) = (Nat::ZERO, max_t.clone(), Nat::from_u64(2));
    for _ in 0..64 {
        let diff = hi.sub_checked(&lo)?;
        if diff <= Nat::ONE {
            break;
        }
        let (half, _) = diff.div_rem(&two);
        let mid = lo.add_ref(&half);
        if certify_backward_leap(ops, constraints, u2, delta, &mid) { lo = mid; } else { hi = mid; }
    }
    (!lo.is_zero()).then_some(lo)
}

enum SpineStep {
    Goe,
    FixedCycle,
    Unknown,
    Primordial(Vec<Nat>),
    Spine(Vec<Vec<Nat>>),
}

fn partition_spine_step(ops: &[CompactOp], width: usize, constraints: &ImageConstraints, u: &[Nat]) -> SpineStep {
    if constraints.is_guaranteed_goe_state(ops, u) {
        return SpineStep::Goe;
    }
    let info = inv_prog_concrete(ops, width, u, SPINE_INV_MAX_PREDS);
    match info.kind {
        InDegreeKind::GardenOfEden => SpineStep::Goe,
        InDegreeKind::InfiniteRay => {
            if step_ops_nat(ops, u) == u || info.predecessors.iter().any(|p| p.as_slice() == u) {
                return SpineStep::FixedCycle;
            }
            if all_predecessors_guaranteed_goe(ops, constraints, u) {
                return info
                    .predecessors
                    .into_iter()
                    .next()
                    .map_or(SpineStep::Unknown, SpineStep::Primordial);
            }
            SpineStep::Unknown
        }
        InDegreeKind::Unknown => SpineStep::Unknown,
        InDegreeKind::Finite => {
            let candidates = if !info.truncated {
                info.predecessors.clone()
            } else {
                let (mut constrained, mut budget) = (Vec::new(), 512usize);
                let ok = walk_param_inv(ops, constraints, ops.len() - 1, u, u, &mut budget, &mut |w_lo, _| {
                    if !constraints.is_guaranteed_goe_state(ops, w_lo)
                        && !constrained.iter().any(|c: &Vec<Nat>| c.as_slice() == w_lo)
                    {
                        constrained.push(w_lo.to_vec());
                    }
                    constrained.len() <= SPINE_INV_MAX_PREDS
                });
                if !ok { return SpineStep::Unknown; }
                constrained
            };

            let mut spine = Vec::new();
            for p in candidates {
                if constraints.is_guaranteed_goe_state(ops, &p) {
                    continue;
                }
                match inv_prog_concrete(ops, width, &p, 1).kind {
                    InDegreeKind::GardenOfEden => {}
                    InDegreeKind::InfiniteRay | InDegreeKind::Finite => spine.push(p),
                    InDegreeKind::Unknown => return SpineStep::Unknown,
                }
            }
            if spine.is_empty() {
                info.predecessors.into_iter().next().map_or(SpineStep::Unknown, SpineStep::Primordial)
            } else {
                SpineStep::Spine(spine)
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn explore_flat_branch(
    ops: &[CompactOp],
    width: usize,
    constraints: &ImageConstraints,
    mut cur: Vec<Nat>,
    mut depth: Nat,
    mut path_depth: u64,
    seen: &mut FxHashMap<Vec<Nat>, u64>,
    steps_budget: &mut usize,
    accel_total: &mut Nat,
    spine_total: &mut u64,
) -> AgeResult {
    let mut last_delta: Option<Vec<Nat>> = None;
    let mut last_grow_delta: Option<Vec<Nat>> = None;
    loop {
        if *steps_budget == 0 {
            return AgeResult::terminal(AgeKind::Unknown, None, accel_total.clone(), *spine_total);
        }
        *steps_budget -= 1;

        match partition_spine_step(ops, width, constraints, &cur) {
            SpineStep::Goe => return AgeResult::finite(depth, Some(cur), accel_total.clone(), *spine_total),
            SpineStep::FixedCycle => return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), accel_total.clone(), *spine_total),
            SpineStep::Unknown => return AgeResult::terminal(AgeKind::Unknown, None, accel_total.clone(), *spine_total),
            SpineStep::Primordial(prim) => {
                *spine_total += 1;
                return AgeResult::finite(depth.add_u64(1), Some(prim), accel_total.clone(), *spine_total);
            }
            SpineStep::Spine(mut preds) if preds.len() == 1 => {
                let u1 = preds.pop().unwrap();
                *spine_total += 1;
                path_depth += 1;
                let next_depth = depth.add_u64(1);
                if let Some(&prev_d) = seen.get(&u1) {
                    let period = path_depth.saturating_sub(prev_d).max(1);
                    return AgeResult::terminal(AgeKind::InfiniteCycle, Some(period), accel_total.clone(), *spine_total);
                }
                seen.insert(u1.clone(), path_depth);

                if let Some(delta) = sub_vec_nonneg(&cur, &u1) {
                    last_grow_delta = None;
                    if last_delta.as_ref().is_some_and(|ld| ld == &delta) {
                        let max_t = max_safe_leap(&u1, &delta);
                        if let Some(t) = find_certified_leap(ops, constraints, &u1, &delta, &max_t) {
                            cur = sub_scaled_vec(&u1, &delta, &t).expect("certified non-negative leap");
                            *accel_total = accel_total.add_ref(&t);
                            depth = next_depth.add_ref(&t);
                            last_delta = None;
                            seen.clear();
                            path_depth = 0;
                            seen.insert(cur.clone(), 0);
                            continue;
                        }
                    }
                    last_delta = Some(delta);
                } else if let Some(grow_delta) = sub_vec_nonneg(&u1, &cur) {
                    last_delta = None;
                    if last_grow_delta.as_ref().is_some_and(|ld| ld == &grow_delta)
                        && certify_unbounded_backward_ray(ops, &cur, &grow_delta)
                    {
                        return AgeResult::terminal(AgeKind::InfiniteRay, None, accel_total.clone(), *spine_total);
                    }
                    last_grow_delta = Some(grow_delta);
                } else {
                    last_delta = None;
                    last_grow_delta = None;
                }
                cur = u1;
                depth = next_depth;
            }
            SpineStep::Spine(preds) => {
                *spine_total += 1;
                let (next_path, next_depth) = (path_depth + 1, depth.add_u64(1));
                let (mut best_age, mut best_prim, mut saw_unknown) = (None::<Nat>, None, false);

                for p in preds {
                    if let Some(&prev_d) = seen.get(&p) {
                        let period = next_path.saturating_sub(prev_d).max(1);
                        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(period), accel_total.clone(), *spine_total);
                    }
                    let mut branch_seen = seen.clone();
                    branch_seen.insert(p.clone(), next_path);
                    let sub = explore_flat_branch(
                        ops, width, constraints, p, next_depth.clone(), next_path,
                        &mut branch_seen, steps_budget, accel_total, spine_total,
                    );
                    match sub.kind {
                        AgeKind::InfiniteCycle | AgeKind::InfiniteRay => return sub,
                        AgeKind::Unknown => saw_unknown = true,
                        AgeKind::GardenOfEden | AgeKind::ExactFinite => {
                            if let Some(a) = sub.age {
                                if best_age.as_ref().is_none_or(|ba| a > *ba) {
                                    best_age = Some(a);
                                    best_prim = sub.primordial;
                                }
                            }
                        }
                    }
                }
                return if saw_unknown {
                    AgeResult::terminal(AgeKind::Unknown, None, accel_total.clone(), *spine_total)
                } else {
                    AgeResult::finite(best_age.unwrap_or(next_depth), best_prim, accel_total.clone(), *spine_total)
                };
            }
        }
    }
}

/// Compute the exact backward age of concrete state `y` under flat TIPL program `ops`.
#[must_use]
pub fn compute_past_age(ops: &[CompactOp], width: usize, y: &[Nat], max_steps: usize) -> AgeResult {
    assert_eq!(y.len(), width, "state length must equal program width");
    if ops.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    let constraints = ImageConstraints::analyze(ops, width);
    if constraints.is_guaranteed_goe_state(ops, y) {
        return AgeResult::goe(y);
    }

    let mut seen: FxHashMap<Vec<Nat>, u64> = FxHashMap::default();
    seen.insert(y.to_vec(), 0);
    let mut budget = max_steps.max(1);
    let (mut accel_total, mut spine_total) = (Nat::ZERO, 0u64);
    explore_flat_branch(
        ops, width, &constraints, y.to_vec(), Nat::ZERO, 0,
        &mut seen, &mut budget, &mut accel_total, &mut spine_total,
    )
}

/// Compute the exact backward age of concrete state `y` under any `RegionIr` (`depth <= 4`).
#[must_use]
pub fn compute_past_age_region(ir: &RegionIr, y: &[Nat], max_steps: usize) -> AgeResult {
    assert_eq!(y.len(), ir.width, "state length must equal region width");
    if let Some(ops) = ir.flat_ops() {
        return compute_past_age(ops, ir.width, y, max_steps);
    }
    if ir.items.is_empty() {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    if ir.depth > MAX_PAST_NESTING_DEPTH {
        return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0);
    }

    let first = inv_region_concrete(ir, y, SPINE_INV_MAX_PREDS);
    match first.kind {
        InDegreeKind::GardenOfEden => return AgeResult::goe(y),
        InDegreeKind::InfiniteRay => {
            if first.predecessors.iter().any(|p| p.as_slice() == y) {
                return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
            }
            return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0);
        }
        InDegreeKind::Unknown => return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0),
        InDegreeKind::Finite if first.truncated => return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, 0),
        InDegreeKind::Finite => {}
    }

    let mut visited: FxHashSet<Vec<Nat>> = FxHashSet::default();
    visited.insert(y.to_vec());
    let mut frontier: Vec<Vec<Nat>> = first.predecessors;
    if frontier.iter().any(|p| p.as_slice() == y) {
        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(1), Nat::ZERO, 1);
    }
    let (mut depth, mut spine_steps, mut budget) = (1u64, 1u64, max_steps.max(1));
    let mut deepest_prim: Option<Vec<Nat>> = frontier.first().cloned();

    while !frontier.is_empty() {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        for u in &frontier {
            if budget == 0 {
                return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps);
            }
            budget -= 1;
            let info = inv_region_concrete(ir, u, SPINE_INV_MAX_PREDS);
            match info.kind {
                InDegreeKind::GardenOfEden => deepest_prim = Some(u.clone()),
                InDegreeKind::InfiniteRay => {
                    if info.predecessors.iter().any(|p| p.as_slice() == u.as_slice() || visited.contains(p)) {
                        return AgeResult::terminal(AgeKind::InfiniteCycle, Some(depth + 1), Nat::ZERO, spine_steps);
                    }
                    return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps);
                }
                InDegreeKind::Unknown => return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps),
                InDegreeKind::Finite if info.truncated => return AgeResult::terminal(AgeKind::Unknown, None, Nat::ZERO, spine_steps),
                InDegreeKind::Finite => {
                    for p in info.predecessors {
                        if !visited.insert(p.clone()) {
                            return AgeResult::terminal(AgeKind::InfiniteCycle, Some(depth + 1), Nat::ZERO, spine_steps);
                        }
                        next_frontier.push(p);
                    }
                }
            }
        }
        if next_frontier.is_empty() {
            return AgeResult::finite(Nat::from_u64(depth), deepest_prim, Nat::ZERO, spine_steps);
        }
        depth += 1;
        spine_steps += 1;
        deepest_prim = next_frontier.first().cloned();
        frontier = next_frontier;
    }
    AgeResult::finite(Nat::from_u64(depth), deepest_prim, Nat::ZERO, spine_steps)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_tree;
    use crate::past::concrete::step_ops_nat;
    use blind_codec::{decode, Limits};
    use std::time::Instant;

    fn nats(xs: &[u64]) -> Vec<Nat> {
        xs.iter().copied().map(Nat::from_u64).collect()
    }

    fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        (ir.flat_ops().unwrap().to_vec(), ir.width)
    }

    #[test]
    fn l0_pid_6399_exact_age_1e18_and_fixed_point() {
        let (ops, w) = decode_l0(6399);
        let r_small = compute_past_age(&ops, w, &nats(&[3, 10, 0]), 64);
        assert_eq!(r_small.kind, AgeKind::ExactFinite);
        assert_eq!(r_small.age, Some(Nat::from_u64(4)));
        assert_eq!(r_small.primordial, Some(nats(&[2, 0, 1])));
        let mut st = nats(&[2, 0, 1]);
        for _ in 0..4 {
            st = step_ops_nat(&ops, &st);
        }
        assert_eq!(st, nats(&[3, 10, 0]));

        let y_big = nats(&[3, 1_000_000_000_000_000_000, 0]);
        let t0 = Instant::now();
        let r_big = compute_past_age(&ops, w, &y_big, 64);
        let elapsed_us = t0.elapsed().as_micros();
        eprintln!(
            "[w70 age 6399 1e18] elapsed={elapsed_us} us, age={:?}, accel={}, spine={}",
            r_big.age.as_ref().map(Nat::to_decimal_string),
            r_big.accelerated_steps.to_decimal_string(),
            r_big.spine_steps
        );
        assert_eq!(r_big.kind, AgeKind::ExactFinite);
        assert_eq!(r_big.age, Some(Nat::from_u64(333_333_333_333_333_334)));
        assert_eq!(r_big.primordial, Some(nats(&[2, 0, 1])));
        assert!(r_big.accelerated_steps >= Nat::from_u64(333_333_333_333_333_330));

        let r_cyc = compute_past_age(&ops, w, &nats(&[3, 0, 0]), 64);
        assert_eq!(r_cyc.kind, AgeKind::InfiniteCycle);
        assert_eq!(r_cyc.cycle_period, Some(1));

        let r_goe = compute_past_age(&ops, w, &nats(&[3, 10, 1]), 64);
        assert_eq!(r_goe.kind, AgeKind::GardenOfEden);
        assert_eq!(r_goe.age, Some(Nat::ZERO));
    }

    #[test]
    fn l0_pids_7303_7627_2402_and_region_age() {
        for &pid in &[6399u64, 7303, 7627, 2402] {
            let (ops, w) = decode_l0(pid);
            let start: Vec<Nat> = (0..w).map(|i| Nat::from_u64((i as u64) + 1)).collect();
            let mut cur = start;
            for _ in 0..20 {
                cur = step_ops_nat(&ops, &cur);
            }
            let res = compute_past_age(&ops, w, &cur, 128);
            match res.kind {
                AgeKind::ExactFinite => {
                    let age = res.age.as_ref().unwrap();
                    assert!(age >= &Nat::from_u64(20), "PID {pid} age < 20");
                    let prim = res.primordial.as_ref().unwrap();
                    assert_eq!(inv_prog_concrete(&ops, w, prim, 1).kind, InDegreeKind::GardenOfEden);
                    if let Some(k) = age.to_u64().filter(|&k| k <= 100) {
                        let mut chk = prim.clone();
                        for _ in 0..k {
                            chk = step_ops_nat(&ops, &chk);
                        }
                        assert_eq!(chk, cur, "PID {pid} forward primordial mismatch");
                    }
                }
                AgeKind::InfiniteCycle | AgeKind::InfiniteRay => {}
                AgeKind::GardenOfEden => panic!("PID {pid} reachable state marked GoE"),
                AgeKind::Unknown => {}
            }
        }

        let (ops_7303, w_7303) = decode_l0(7303);
        let r7303 = compute_past_age(&ops_7303, w_7303, &nats(&[3, 0, 1_000_000_000_000_000_000]), 64);
        assert_eq!(r7303.kind, AgeKind::ExactFinite);
        assert!(r7303.accelerated_steps >= Nat::from_u64(333_333_333_333_333_330));

        let (ops_7627, w_7627) = decode_l0(7627);
        let r7627 = compute_past_age(&ops_7627, w_7627, &nats(&[4, 1_000_000_000_000_000_000, 0]), 64);
        assert_eq!(r7627.kind, AgeKind::ExactFinite);
        assert!(r7627.accelerated_steps >= Nat::from_u64(249_999_999_999_999_990));

        let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
        let r19_zero = compute_past_age_region(&ir19, &nats(&[0, 0]), 32);
        assert_eq!(r19_zero.kind, AgeKind::InfiniteCycle);
        assert_eq!(r19_zero.cycle_period, Some(1));
        assert_eq!(compute_past_age_region(&ir19, &nats(&[1, 0]), 32).kind, AgeKind::GardenOfEden);
        assert_eq!(compute_past_age_region(&ir19, &nats(&[0, 2]), 32).kind, AgeKind::InfiniteCycle);
    }

    #[test]
    fn l0_pid_775_infinite_indegree_finite_age_one() {
        let (ops, w) = decode_l0(775);
        // P(a, b) = (b, 0), P^2(a, b) = (0, 0).
        // (1, 0) has infinitely many parents (a, 1), all of which are GoE -> exact age 1.
        let r = compute_past_age(&ops, w, &nats(&[1, 0]), 64);
        assert_eq!(r.kind, AgeKind::ExactFinite);
        assert_eq!(r.age, Some(Nat::ONE));
        let prim = r.primordial.as_ref().expect("primordial witness");
        assert_eq!(step_ops_nat(&ops, prim), nats(&[1, 0]));
        assert_eq!(inv_prog_concrete(&ops, w, prim, 1).kind, InDegreeKind::GardenOfEden);

        // (0, 0) is a fixed point of PID 775 -> InfiniteCycle(1).
        let r0 = compute_past_age(&ops, w, &nats(&[0, 0]), 64);
        assert_eq!(r0.kind, AgeKind::InfiniteCycle);
        assert_eq!(r0.cycle_period, Some(1));

        // (0, 1) is GoE -> age 0.
        let rg = compute_past_age(&ops, w, &nats(&[0, 1]), 64);
        assert_eq!(rg.kind, AgeKind::GardenOfEden);
        assert_eq!(rg.age, Some(Nat::ZERO));
    }
}
