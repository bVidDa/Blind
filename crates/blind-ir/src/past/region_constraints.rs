//! Exact hierarchical `RegionImageConstraints`, sound backward box GoE certifier
//! (`PID 775` / `PID 131` rule), region backward-ray certifier, and `PreparedL1H1D0Past`.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use std::sync::Arc;

use blind_bigint::Nat;

use crate::ir::{CompactOp, RegionIr, RegionItem};
use crate::mazurkiewicz::build_region_from_items;
use crate::past::age::AgeResult;
use crate::past::concrete::{InDegreeKind, PastCellInfo};
use crate::past::hier_past::{
    inv_region_concrete, region_has_sink_op, region_writes_var, step_region_bounded,
    STEP_REGION_MAX_INNER_STEPS,
};
use crate::past::hier_past_call::certify_flat_ray_linear;
use crate::past::region_age::compute_past_age_region;
use crate::past::wcc_past::{partition_region_static_wccs, WccComponent};

const REGION_BOX_GOE_BUDGET: usize = 64;

/// Exact structural image invariants of a `RegionIr`:
/// - `must_zero_after[i][v]`: `v` is guaranteed `0` after `ir.items[0..=i]`.
/// - `must_zero_out[v]`: `v` is guaranteed `0` in `R(N^W)`.
/// - `must_zero_pairs_out`: rank-2 clauses `(a, b)` with `y[a] == 0 || y[b] == 0` in `R(N^W)`.
///
/// Soundness: NEVER propagates child `must_zero` out of a `CallNode` (`k = 0` skips body).
#[derive(Debug, Clone)]
pub struct RegionImageConstraints {
    pub must_zero_after: Vec<Vec<bool>>,
    pub must_zero_out: Vec<bool>,
    pub must_zero_pairs_out: Vec<(usize, usize)>,
}

#[inline]
fn ordered_pair(a: usize, b: usize) -> (usize, usize) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

fn push_pair_unique(pairs: &mut Vec<(usize, usize)>, a: usize, b: usize) {
    if a == b {
        return;
    }
    let p = ordered_pair(a, b);
    if !pairs.contains(&p) {
        pairs.push(p);
    }
}

impl RegionImageConstraints {
    #[must_use]
    pub fn analyze(ir: &RegionIr) -> Self {
        let width = ir.width;
        let mut must_zero_after = Vec::with_capacity(ir.items.len());
        let mut mz = vec![false; width];
        let mut pairs: Vec<(usize, usize)> = Vec::new();

        for item in &ir.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops {
                        if op.nsrc == 0 {
                            continue;
                        }
                        let noop = op.guard_slice().iter().any(|&g| mz[g as usize])
                            || op.src_slice().iter().any(|&s| mz[s as usize])
                            || pairs.iter().any(|&(a, b)| {
                                let has = |v: usize| {
                                    op.src_slice().contains(&(v as u32))
                                        || op.guard_slice().contains(&(v as u32))
                                };
                                has(a) && has(b)
                            });
                        if noop {
                            continue;
                        }
                        if op.nguard == 0
                            && op.nsrc == 1
                            && !op.target_slice().contains(&op.sources[0])
                        {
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
                            push_pair_unique(
                                &mut pairs,
                                op.sources[0] as usize,
                                op.sources[1] as usize,
                            );
                        } else if op.nguard == 1
                            && op.nsrc == 1
                            && !op.target_slice().contains(&op.sources[0])
                            && !op.target_slice().contains(&op.guards[0])
                        {
                            push_pair_unique(
                                &mut pairs,
                                op.sources[0] as usize,
                                op.guards[0] as usize,
                            );
                        }
                    }
                }
                RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                } => {
                    let ti = *timer as usize;
                    let gi_opt = guard.map(|g| g as usize);
                    let noop = mz[ti]
                        || gi_opt.is_some_and(|gi| mz[gi])
                        || gi_opt.is_some_and(|gi| pairs.contains(&ordered_pair(ti, gi)));
                    if !noop {
                        let child_writes_timer = local_to_parent
                            .iter()
                            .enumerate()
                            .any(|(li, &pv)| pv == *timer && region_writes_var(child, li as u32));
                        if let Some(c) = counter {
                            let ci = *c as usize;
                            mz[ci] = false;
                            pairs.retain(|&(a, b)| a != ci && b != ci);
                        }
                        for (li, &pv) in local_to_parent.iter().enumerate() {
                            if region_writes_var(child, li as u32) {
                                let pi = pv as usize;
                                mz[pi] = false;
                                pairs.retain(|&(a, b)| a != pi && b != pi);
                            }
                        }
                        if !child_writes_timer {
                            match gi_opt {
                                None => mz[ti] = true,
                                Some(gi) => push_pair_unique(&mut pairs, ti, gi),
                            }
                        }
                    }
                }
            }
            must_zero_after.push(mz.clone());
        }

        let must_zero_out = must_zero_after
            .last()
            .cloned()
            .unwrap_or_else(|| vec![false; width]);
        Self {
            must_zero_after,
            must_zero_out,
            must_zero_pairs_out: pairs,
        }
    }

    #[inline]
    #[must_use]
    pub fn is_guaranteed_goe_state(&self, y: &[Nat]) -> bool {
        self.must_zero_out
            .iter()
            .enumerate()
            .any(|(v, &z)| z && !y[v].is_zero())
            || self
                .must_zero_pairs_out
                .iter()
                .any(|&(a, b)| !y[a].is_zero() && !y[b].is_zero())
    }

    #[inline]
    #[must_use]
    pub fn is_guaranteed_goe_u64(&self, y: &[u64]) -> bool {
        self.must_zero_out
            .iter()
            .enumerate()
            .any(|(v, &z)| z && y[v] > 0)
            || self
                .must_zero_pairs_out
                .iter()
                .any(|&(a, b)| y[a] > 0 && y[b] > 0)
    }

    #[inline]
    #[must_use]
    pub fn is_lower_bound_guaranteed_goe(&self, lo: &[Nat]) -> bool {
        self.is_guaranteed_goe_state(lo)
    }
}

/// Sound backward box check proving `R^{-1}(u) ⊆ GoE` (`PID 775` / `PID 131` rule).
pub(crate) fn all_region_predecessors_guaranteed_goe(
    ir: &RegionIr,
    constraints: &RegionImageConstraints,
    u: &[Nat],
) -> bool {
    if ir.items.is_empty() {
        return false;
    }
    let lo = u.to_vec();
    let hi: Vec<Option<Nat>> = u.iter().cloned().map(Some).collect();
    let mut budget = REGION_BOX_GOE_BUDGET;
    walk_region_box_all_goe(ir, constraints, ir.items.len() - 1, &lo, &hi, &mut budget)
}

fn tighten_region_box(
    constraints: &RegionImageConstraints,
    prev_idx: usize,
    lo: &mut [Nat],
    hi: &mut [Option<Nat>],
) -> bool {
    for (v, &z) in constraints.must_zero_after[prev_idx].iter().enumerate() {
        if z {
            if !lo[v].is_zero() {
                return false;
            }
            hi[v] = Some(Nat::ZERO);
        }
    }
    lo.iter()
        .zip(hi.iter())
        .all(|(l, h)| h.as_ref().is_none_or(|hv| hv >= l))
}

fn back_propagate_flat_box(
    ops: &[CompactOp],
    lo: &[Nat],
    hi: &[Option<Nat>],
) -> (Vec<Nat>, Vec<Option<Nat>>) {
    let (mut cur_lo, mut cur_hi) = (lo.to_vec(), hi.to_vec());
    for op in ops.iter().rev() {
        if op.nsrc == 0 {
            continue;
        }
        let (srcs, guards, tgts) = (op.src_slice(), op.guard_slice(), op.target_slice());
        let guard_zero = guards.iter().any(|&g| {
            !srcs.contains(&g)
                && !tgts.contains(&g)
                && cur_hi[g as usize].as_ref().is_some_and(Nat::is_zero)
        });
        if guard_zero {
            continue;
        }
        if op.nsrc == 1 && guards.iter().all(|&g| !cur_lo[g as usize].is_zero()) && tgts.len() == 1
        {
            let (s, t) = (srcs[0] as usize, tgts[0] as usize);
            if s != t && cur_hi[s].as_ref().is_some_and(Nat::is_zero) {
                cur_lo[s] = Nat::ZERO;
                cur_hi[s] = cur_hi[t].clone();
                cur_lo[t] = Nat::ZERO;
                continue;
            }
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
    (cur_lo, cur_hi)
}

fn walk_region_box_all_goe(
    ir: &RegionIr,
    constraints: &RegionImageConstraints,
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
            constraints.is_lower_bound_guaranteed_goe(x_lo)
        } else {
            let (mut n_lo, mut n_hi) = (x_lo.to_vec(), x_hi.to_vec());
            if !tighten_region_box(constraints, idx - 1, &mut n_lo, &mut n_hi) {
                return true;
            }
            walk_region_box_all_goe(ir, constraints, idx - 1, &n_lo, &n_hi, b)
        }
    };

    match &ir.items[idx] {
        RegionItem::FlatBlock(ops) => {
            let (x_lo, x_hi) = back_propagate_flat_box(ops, lo, hi);
            step_down(&x_lo, &x_hi, budget)
        }
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => {
            let ti = *timer as usize;
            let gi_opt = guard.map(|g| g as usize);
            let ci_opt = counter.map(|c| c as usize);

            if lo[ti].is_zero() {
                let mut h0 = hi.to_vec();
                h0[ti] = Some(Nat::ZERO);
                if !step_down(lo, &h0, budget) {
                    return false;
                }
            }
            if let Some(gi) = gi_opt {
                if lo[gi].is_zero() {
                    let mut h0 = hi.to_vec();
                    h0[gi] = Some(Nat::ZERO);
                    if !step_down(lo, &h0, budget) {
                        return false;
                    }
                }
            }

            if ci_opt.is_some_and(|ci| hi[ci].as_ref().is_some_and(Nat::is_zero)) {
                return true;
            }
            if let Some(gi) = gi_opt {
                let g_written = local_to_parent
                    .iter()
                    .enumerate()
                    .any(|(li, &pv)| pv == gi as u32 && region_writes_var(child, li as u32));
                if !g_written && hi[gi].as_ref().is_some_and(Nat::is_zero) {
                    return true;
                }
            }

            let (mut x_lo, mut x_hi) = (lo.to_vec(), hi.to_vec());
            let child_writes_timer = local_to_parent
                .iter()
                .enumerate()
                .any(|(li, &pv)| pv == *timer && region_writes_var(child, li as u32));
            x_lo[ti] = if child_writes_timer {
                Nat::ONE
            } else {
                lo[ti].add_u64(1)
            };
            x_hi[ti] = None;
            if let Some(ci) = ci_opt {
                x_lo[ci] = Nat::ZERO;
                x_hi[ci] = hi[ci].as_ref().and_then(|h| h.sub_checked(&Nat::ONE));
            }
            for (li, &pv) in local_to_parent.iter().enumerate() {
                if region_writes_var(child, li as u32) {
                    let pi = pv as usize;
                    x_lo[pi] = Nat::ZERO;
                    x_hi[pi] = None;
                }
            }
            if let Some(gi) = gi_opt {
                if x_lo[gi].is_zero() {
                    x_lo[gi] = Nat::ONE;
                }
            }
            step_down(&x_lo, &x_hi, budget)
        }
    }
}

/// Certify an unbounded backward ray `y_k = u + k * delta` where `R(u + k*d) == u + (k-1)*d`.
pub(crate) fn try_certify_region_backward_ray(
    ir: &RegionIr,
    u: &[Nat],
    preds: &[Vec<Nat>],
) -> bool {
    for p in preds.iter().take(16) {
        let mut delta = Vec::with_capacity(u.len());
        let (mut any_nz, mut ok) = (false, true);
        for (pi, ui) in p.iter().zip(u.iter()) {
            match pi.sub_checked(ui) {
                Some(d) => {
                    any_nz |= !d.is_zero();
                    delta.push(d);
                }
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && any_nz && certify_region_ray_shift(ir, u, &delta) {
            return true;
        }
    }
    false
}

fn certify_region_ray_shift(ir: &RegionIr, u: &[Nat], delta: &[Nat]) -> bool {
    let mut cur_lo: Vec<Nat> = u.iter().zip(delta).map(|(a, b)| a.add_ref(b)).collect();
    let mut cur_d = delta.to_vec();
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let Some((s, d)) = certify_flat_ray_linear(ops, &cur_lo, &cur_d) else {
                    return false;
                };
                (cur_lo, cur_d) = (s, d);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let ti = *timer as usize;
                let g_zero = guard
                    .is_some_and(|g| cur_lo[g as usize].is_zero() && cur_d[g as usize].is_zero());
                if g_zero || (cur_lo[ti].is_zero() && cur_d[ti].is_zero()) {
                    continue;
                }
                let touches_d = !cur_d[ti].is_zero()
                    || guard.is_some_and(|g| !cur_d[g as usize].is_zero())
                    || counter.is_some_and(|c| !cur_d[c as usize].is_zero())
                    || local_to_parent
                        .iter()
                        .any(|&pv| !cur_d[pv as usize].is_zero());
                if touches_d {
                    return false;
                }
                let mut steps = STEP_REGION_MAX_INNER_STEPS;
                let single = build_region_from_items(
                    ir.width,
                    vec![RegionItem::CallNode {
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        child: Arc::clone(child),
                        local_to_parent: local_to_parent.clone(),
                    }],
                );
                if !step_region_bounded(&single, &mut cur_lo, &mut steps) {
                    return false;
                }
            }
        }
    }
    cur_lo == u && cur_d == delta
}

/// Per-row precomputed past/age cache for hierarchical (`L1H1-D0` / `Canonical`) rows.
#[derive(Debug, Clone)]
pub struct PreparedL1H1D0Past {
    region: Arc<RegionIr>,
    constraints: RegionImageConstraints,
    static_wccs: Vec<WccComponent>,
}

impl PreparedL1H1D0Past {
    #[must_use]
    pub fn new(region: Arc<RegionIr>) -> Self {
        let constraints = RegionImageConstraints::analyze(&region);
        let static_wccs = partition_region_static_wccs(&region);
        Self {
            region,
            constraints,
            static_wccs,
        }
    }

    #[inline]
    #[must_use]
    pub fn constraints(&self) -> &RegionImageConstraints {
        &self.constraints
    }

    #[inline]
    #[must_use]
    pub fn static_wccs(&self) -> &[WccComponent] {
        &self.static_wccs
    }

    #[inline]
    #[must_use]
    pub fn is_state_guaranteed_goe_u64(&self, y: &[u64]) -> bool {
        self.constraints.is_guaranteed_goe_u64(y)
    }

    #[inline]
    #[must_use]
    pub fn is_state_guaranteed_goe_nat(&self, y: &[Nat]) -> bool {
        self.constraints.is_guaranteed_goe_state(y)
    }

    #[inline]
    #[must_use]
    pub fn is_chunk_guaranteed_goe(&self, chunk_base: &[Nat]) -> bool {
        self.constraints.is_lower_bound_guaranteed_goe(chunk_base)
    }

    #[must_use]
    pub fn inv_concrete(&self, y: &[Nat], max_preds: usize) -> PastCellInfo {
        if self.constraints.is_guaranteed_goe_state(y) {
            return PastCellInfo {
                kind: InDegreeKind::GardenOfEden,
                exact_count: Some(0),
                truncated: false,
                predecessors: Vec::new(),
                has_sink_op: region_has_sink_op(&self.region),
            };
        }
        inv_region_concrete(&self.region, y, max_preds)
    }

    #[must_use]
    pub fn compute_age(&self, y: &[Nat], max_steps: usize) -> AgeResult {
        if self.constraints.is_guaranteed_goe_state(y) {
            return AgeResult::goe(y);
        }
        compute_past_age_region(&self.region, y, max_steps)
    }
}
