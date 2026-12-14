use std::sync::Arc;

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{
    decompose_region, region_from_flat_ops, CompactOp, IrHash, L0Topology, RegionDecomposition,
    RegionIr,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::guard_flow::PredicateEvalResult;
use crate::d0::{eval_dormant_d0_persistent_precomputed, MaskKey};
use crate::l0::bounds::try_prove_never_after_horizon;
use crate::l0::dynamic::{try_dynamic_leap_phase, DynamicLeapOutcome};
use crate::l0::pair::try_eval_synchronized_pair;
use crate::l0::parametric_util::try_eval_parametric_l0;
use crate::l0::periodic_block::{try_eval_wave18_l0, try_eval_wave18_with_plan};
use crate::l0::periodic_stride::try_eval_periodic_stride;
use crate::l0::phase::eval_l0_collaborative;
use crate::l0::plan::{
    any_delta_can_fire_ops, deg2_nonneg_horizon, eval_deg2_i128, probe_fast_deg12, DeltaPlan,
    DormantPlan, FastProbe, L0Plan, L0PlanExt, L0PlanKind, PostPass1, Wave18Plan,
};
use crate::l0::positive_regime::try_eval_positive_regime;
use crate::l0::resources::{
    combine_tail_checked, eval_l0_component, eval_nat_matrix, eval_pure_d0, mk_res, stopped_res,
};
use crate::l0::returns::try_eval_finite_returns;
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::evict::{decomp_approx_bytes, CacheEntry, EvictKey};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

/// Bounded in-memory cache of compiled `Arc<L0Plan>` keyed by `IrHash`,
/// governed by `Pool`'s LRU eviction heap and `max_ram_bytes`.
#[derive(Debug, Default)]
pub struct L0PlanCache {
    pub(super) entries: FxHashMap<IrHash, CacheEntry<CachedPlan>>,
    pub hits: u64,
    pub misses: u64,
}

#[derive(Debug)]
pub(super) struct CachedPlan {
    plan: Arc<L0Plan>,
    residual: Option<Arc<Residual>>,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Reduction {
    Reachable(u64),
    PostPass,
}

#[derive(Debug)]
struct Residual {
    key: Reduction,
    body: ResidualBody,
}

#[derive(Debug)]
enum ResidualBody {
    // Flat plans need neither ports nor a second copy of the region metadata.
    Flat(IrHash, Box<[CompactOp]>),
    Split(Box<RegionDecomposition>),
}

impl Residual {
    fn bytes(&self) -> usize {
        size_of::<Self>()
            + 2 * size_of::<usize>()
            + match &self.body {
                ResidualBody::Flat(_, ops) => size_of_val(ops.as_ref()),
                ResidualBody::Split(d) => decomp_approx_bytes(d),
            }
    }

    fn evaluate(
        &self,
        pool: &mut Pool,
        state: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        match &self.body {
            ResidualBody::Flat(hash, ops) => {
                pool.eval_l0_by_hash(*hash, state.len(), ops, state, rem, sv)
            }
            ResidualBody::Split(parts) => {
                let budget = pool.config.bit_budget;
                crate::hierarchy::eval_decomposed::<true>(pool, parts, state, rem, sv, &budget)
            }
        }
    }
}

/// Only total, unit transfers qualify. Once values merge they cannot separate
/// or disappear, so a transient overflow cannot be hidden by a later deletion.
/// Compose its transfers backwards so each input points straight to its destination
/// after one complete pass. The STOP owner already fixed the number of passes.
/// Avoid allocating a dense matrix and support graph for a transient component.
pub(crate) fn route_sibling(
    region: &RegionIr,
    state: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Option<Result<Vec<Nat>, EvalError>> {
    if region.has_deltas || region.has_guards || region.width > 64 {
        return None;
    }
    let one = Nat::ONE;
    let mut edges = [None; 64];
    for (i, dst) in edges.iter_mut().take(region.width).enumerate() {
        *dst = Some((i, &one));
    }
    for op in region.flat_ops()?.iter().rev() {
        edges[op.sources[0] as usize] = match op.target_slice() {
            &[dst] => edges[dst as usize],
            _ => return None,
        };
    }
    Some(crate::d0::matrix::apply_functional_power(
        &edges[..region.width],
        state,
        steps,
        budget,
    ))
}

// Use the original guards here. The plan's precomputed masks may already have
// stripped read-only guards that happen to be zero for this particular input.
fn reachable_ops(plan: &L0Plan, mut reach: u64) -> Option<Vec<CompactOp>> {
    let masks: SmallVec<[(u64, u64); 64]> = plan
        .raw_ops
        .iter()
        .map(|op| {
            let req = op
                .src_slice()
                .iter()
                .chain(op.guard_slice())
                .fold(0u64, |m, &v| m | (1u64 << v));
            let tgt = op.target_slice().iter().fold(0u64, |m, &v| m | (1u64 << v));
            (req, tgt)
        })
        .collect();
    loop {
        let prev = reach;
        for &(req, tgt) in &masks {
            if reach & req == req {
                reach |= tgt;
            }
        }
        if reach == prev {
            break;
        }
    }
    let ops: Vec<_> = plan
        .raw_ops
        .iter()
        .zip(&masks)
        .filter_map(|(&op, &(req, _))| (reach & req == req).then_some(op))
        .collect();
    (ops.len() < plan.raw_ops.len()).then_some(ops)
}

impl L0PlanCache {
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_fast_jump(
    c: &[[i128; 3]],
    w: usize,
    m: u64,
    stride: u64,
    base_steps: u64,
    ks: Option<u128>,
    state: &mut Vec<Nat>,
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<Option<EvalResult>>, EvalError> {
    let vut = ks.map(|k| Nat::from_u128(k).add_u64(1));
    let rem_m = rem.sub_u64_checked(base_steps).unwrap_or(Nat::ZERO);
    let rem_laps = if stride == 1 {
        rem_m
    } else {
        rem_m.div_rem_u64(stride).0
    };
    let max_j = match &vut {
        None => rem_laps,
        Some(v) => match v.sub_u64_checked(m) {
            Some(av) if !av.is_zero() => av.min_ref(&rem_laps).clone(),
            _ => return Ok(None),
        },
    };
    let mut proven_never = false;
    let jump = if let Some(si) = sv {
        let [a0, a1, a2] = c[si];
        if a0 <= 0 {
            return Ok(None);
        }
        match deg2_nonneg_horizon(a0 - 1, a1, a2) {
            Err(()) => return Ok(None),
            Ok(None) => {
                proven_never = vut.is_none();
                max_j
            }
            Ok(Some(h)) => match Nat::from_u128(h).add_u64(1).sub_u64_checked(m) {
                Some(d) if !d.is_zero() => d.min_ref(&max_j).clone(),
                _ => return Ok(None),
            },
        }
    } else {
        max_j
    };
    if jump.is_zero() {
        return Ok(None);
    }
    let tk_laps = jump.add_u64(m);
    let step_delta = if stride == 1 {
        tk_laps.clone()
    } else {
        jump.mul_ref(&Nat::from_u64(stride)).add_u64(base_steps)
    };
    let mut next = Vec::with_capacity(w);
    let tk_u = tk_laps.to_u128();
    for &[a0, a1, a2] in &c[..w] {
        let nat = match tk_u.and_then(|u| eval_deg2_i128(a0, a1, a2, u).filter(|&v| v >= 0)) {
            Some(v) => Nat::from_u128(v as u128),
            None => {
                let d = [
                    SignedInt::from_i128(a0),
                    SignedInt::from_i128(a1),
                    SignedInt::from_i128(a2),
                ];
                let Some(n) = SignedInt::eval_newton(&d, &tk_laps).to_nat() else {
                    return Ok(None);
                };
                n
            }
        };
        budget.check_value_bits(nat.bit_len())?;
        next.push(nat);
    }
    (*state, *done, *rem) = (
        next,
        done.add_ref(&step_delta),
        rem.sub_checked(&step_delta).unwrap(),
    );
    if sv.is_some_and(|i| state[i].is_zero()) {
        return Ok(Some(Some(stopped_res(state.clone(), done.clone()))));
    }
    if sv.is_some() && proven_never && rem.is_zero() {
        return Ok(Some(Some(mk_res(
            state.clone(),
            done.clone(),
            StopResult::Never,
            false,
        ))));
    }
    Ok(Some(None))
}

fn try_eval_param_cascade(
    ops: &[CompactOp],
    w: usize,
    state: &[Nat],
    rem: &Nat,
    sv: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if let Some(tail) = try_eval_positive_regime(ops, w, state, rem, sv, budget)? {
        return Ok(Some(tail));
    }
    if let Some(tail) = try_eval_parametric_l0(ops, w, state, rem, sv, budget)? {
        return Ok(Some(tail));
    }
    try_eval_periodic_stride(ops, w, state, rem, sv, budget)
}

impl Pool {
    /// Returns `(cached_entries, hits, misses)` for `L0PlanCache`.
    #[must_use]
    pub fn l0_plan_cache_stats(&self) -> (usize, u64, u64) {
        let c = &self.evict_heap.l0_plans;
        (c.len(), c.hits, c.misses)
    }

    /// Look up or compile & cache a reusable `Arc<L0Plan>` keyed by `ir_hash`.
    pub fn get_or_compile_l0_plan(
        &mut self,
        ir_hash: IrHash,
        ops: &[CompactOp],
        width: usize,
    ) -> Arc<L0Plan> {
        let now = self.tick();
        if let Some(entry) = self.evict_heap.l0_plans.entries.get_mut(&ir_hash) {
            entry.last_used = now;
            let arc = Arc::clone(&entry.value.plan);
            self.evict_heap.l0_plans.hits += 1;
            self.record_touch(now, EvictKey::L0Plan(ir_hash));
            return arc;
        }
        let plan = Arc::new(L0Plan::compile(ops, width));
        let bytes = plan.approx_bytes() + size_of::<Option<Arc<Residual>>>();
        self.tracked_bytes += bytes;
        self.evict_heap.l0_plans.misses += 1;
        self.evict_heap.l0_plans.entries.insert(
            ir_hash,
            CacheEntry {
                value: CachedPlan {
                    plan: Arc::clone(&plan),
                    residual: None,
                },
                bytes,
                last_used: now,
            },
        );
        self.record_touch(now, EvictKey::L0Plan(ir_hash));
        self.enforce_budget();
        plan
    }

    /// One structural continuation per resident plan. A live evaluation holds
    /// its own Arc in case admission of a component evicts the parent.
    fn residual(
        &mut self,
        owner: IrHash,
        key: Reduction,
        width: usize,
        build: impl FnOnce() -> Option<Vec<CompactOp>>,
    ) -> Option<Arc<Residual>> {
        let parent = self.evict_heap.l0_plans.entries.get_mut(&owner);
        if let Some(hit) = parent
            .as_ref()
            .and_then(|e| e.value.residual.as_ref())
            .filter(|r| r.key == key)
        {
            return Some(Arc::clone(hit));
        }
        let ir = region_from_flat_ops(build()?, width);
        let ops = ir.flat_ops().expect("flat reduction");
        // Even the general D0 matrix path may skip a transient overflow if
        // a sibling deletes a merged value before the requested horizon.
        let split = (width > 4
            && ir.has_deltas
            && matches!(key, Reduction::Reachable(_))
            && ops.iter().all(|op| op.ntarget != 0))
        .then(|| decompose_region(&ir))
        .filter(|parts| parts.parts.len() > 1);
        let body = match split {
            Some(parts) => ResidualBody::Split(Box::new(parts)),
            None => ResidualBody::Flat(ir.ir_hash, ops.into()),
        };
        let next = Arc::new(Residual { key, body });
        if let Some(entry) = parent {
            let old = entry.value.residual.as_ref().map_or(0, |r| r.bytes());
            let bytes = next.bytes();
            entry.value.residual = Some(Arc::clone(&next));
            entry.bytes = entry.bytes - old + bytes;
            self.tracked_bytes = self.tracked_bytes - old + bytes;
            self.enforce_budget();
        }
        Some(next)
    }

    fn reachable_residual(
        &mut self,
        hash: IrHash,
        plan: &L0Plan,
        state: &[Nat],
    ) -> Option<Arc<Residual>> {
        if plan.width > 64 {
            return None;
        }
        let mask = MaskKey::from_state(state).words[0];
        self.residual(hash, Reduction::Reachable(mask), plan.width, || {
            reachable_ops(plan, mask)
        })
    }

    fn eval_dormant_cached(
        &self,
        ops: &[CompactOp],
        dorm: &DormantPlan,
        width: usize,
        state: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<PredicateEvalResult, EvalError> {
        let budget = self.config.bit_budget;
        eval_dormant_d0_persistent_precomputed(
            ops,
            width,
            state,
            rem,
            sv,
            &budget,
            &dorm.delta_cone,
            dorm.triggers.as_ref(),
            any_delta_can_fire_ops,
        )
    }

    /// Evaluate a flat L0 component with `L0PlanCache` acceleration.
    pub fn eval_l0_cached(
        &mut self,
        region: &RegionIr,
        ops: &[CompactOp],
        initial: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        self.eval_l0_by_hash(region.ir_hash, region.width, ops, initial, steps, sv)
    }

    fn eval_l0_by_hash(
        &mut self,
        hash: IrHash,
        w: usize,
        ops: &[CompactOp],
        initial: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let budget = self.config.bit_budget;
        if steps.to_u64().is_some_and(|t| t <= 8) {
            return eval_l0_collaborative(
                ops,
                w,
                initial,
                steps,
                sv,
                &budget,
                self.config.enable_dynamic_induction,
            );
        }
        let plan = self.get_or_compile_l0_plan(hash, ops, w);
        if plan.raw_ops.is_empty() {
            return Ok(EvalResult {
                values: initial.to_vec(),
                steps: steps.clone(),
                first_zero: StopResult::Never,
                terminated: false,
            });
        }
        if !plan.all_ops_reachable(initial) {
            if let Some(sub) = self.reachable_residual(hash, &plan, initial) {
                return sub.evaluate(self, initial, steps, sv);
            }
            let mut next = initial.to_vec();
            step_ops_nat(&plan.raw_ops, &mut next);
            check_state_budget(&next, &budget)?;
            if sv.is_some_and(|i| next[i].is_zero()) {
                return Ok(EvalResult {
                    values: next,
                    steps: Nat::ONE,
                    first_zero: StopResult::Found(Nat::ONE),
                    terminated: true,
                });
            }
            if next == initial {
                return Ok(EvalResult {
                    values: next,
                    steps: steps.clone(),
                    first_zero: StopResult::Never,
                    terminated: false,
                });
            }
            return eval_l0_collaborative(
                &plan.raw_ops,
                w,
                initial,
                steps,
                sv,
                &budget,
                self.config.enable_dynamic_induction,
            );
        }
        match &plan.kind {
            L0PlanKind::Empty => Ok(EvalResult {
                values: initial.to_vec(),
                steps: steps.clone(),
                first_zero: StopResult::Never,
                terminated: false,
            }),
            L0PlanKind::PureD0(h) => {
                self.eval_pure_d0_cached(*h, &plan.pruned_ops, w, initial, steps, sv)
            }
            L0PlanKind::GuardedD0(h) => {
                self.eval_guard_flow(*h, &plan.pruned_ops, w, initial, steps, sv)
            }
            L0PlanKind::LinearPass(mat) => {
                if sv.is_none() {
                    let values = self.eval_matrix_power_cached(mat, initial, steps)?;
                    Ok(EvalResult {
                        values,
                        steps: steps.clone(),
                        first_zero: StopResult::Never,
                        terminated: false,
                    })
                } else {
                    eval_nat_matrix(mat, initial, steps, sv, &budget)
                }
            }
            L0PlanKind::Delta(dp) => {
                let mut res = self.eval_delta_plan(hash, &plan, dp, initial, steps, sv)?;
                if let (false, Some(s), StopResult::UpTo(_)) = (res.terminated, sv, &res.first_zero)
                {
                    if let Some(atlas) = self.get_phase_atlas(&hash, s) {
                        if atlas.classify_state(&res.values).phase.is_never_halt() {
                            res.first_zero = StopResult::Never;
                        }
                    }
                }
                Ok(res)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_wave18_plan(
        ops: &[CompactOp],
        state: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
        budget: &BitBudget,
        dyn_en: bool,
        w18: &Wave18Plan,
    ) -> Result<Option<EvalResult>, EvalError> {
        try_eval_wave18_with_plan(
            ops,
            state,
            rem,
            sv,
            budget,
            dyn_en,
            &w18.periodic,
            w18.grading.as_ref(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_wave18_cached(
        &mut self,
        ir_hash: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        state: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
        dyn_en: bool,
    ) -> Result<Option<EvalResult>, EvalError> {
        let budget = self.config.bit_budget;
        if let L0PlanExt::Wave18(ref w18) = dp.ext {
            return Self::run_wave18_plan(&plan.pruned_ops, state, rem, sv, &budget, dyn_en, w18);
        }
        let cached = if let Some(entry) = self.evict_heap.l0_plans.entries.get_mut(&ir_hash) {
            let old_bytes = entry.value.plan.approx_bytes();
            let _ = Arc::make_mut(&mut entry.value.plan).ensure_wave18_plan();
            let new_bytes = entry.value.plan.approx_bytes();
            entry.bytes = entry.bytes - old_bytes + new_bytes;
            self.tracked_bytes = self.tracked_bytes.saturating_sub(old_bytes) + new_bytes;
            Some(Arc::clone(&entry.value.plan))
        } else {
            None
        };
        if let Some(updated) = cached {
            self.enforce_budget();
            if let L0PlanKind::Delta(DeltaPlan {
                ext: L0PlanExt::Wave18(ref w18),
                ..
            }) = updated.kind
            {
                return Self::run_wave18_plan(
                    &updated.pruned_ops,
                    state,
                    rem,
                    sv,
                    &budget,
                    dyn_en,
                    w18,
                );
            }
        }
        try_eval_wave18_l0(
            &plan.pruned_ops,
            plan.width,
            state,
            rem,
            sv,
            &budget,
            dyn_en,
        )
    }

    fn eval_delta_plan(
        &mut self,
        ir_hash: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        initial: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let (budget, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        let (ops, w) = (&plan.pruned_ops, plan.width);
        let (mut state, mut done, mut rem) = (initial.to_vec(), Nat::ZERO, steps.clone());
        let (mut poly_cooldown, mut fast_tried, mut w18_tried, mut cone_tried) =
            (0usize, false, false, false);
        let (mut param_tried, mut dyn_jumps) = (false, 0usize);

        while !rem.is_zero() {
            // The caller already checked the initial state.
            if !done.is_zero() && !plan.all_ops_reachable(&state) {
                let prev = state.clone();
                step_ops_nat(ops, &mut state);
                check_state_budget(&state, &budget)?;
                done = done.add_u64(1);
                rem = rem.sub_u64_checked(1).unwrap();
                if sv.is_some_and(|i| state[i].is_zero()) {
                    return Ok(stopped_res(state, done));
                }
                if state == prev {
                    return Ok(mk_res(state, done.add_ref(&rem), StopResult::Never, false));
                }
                if rem.is_zero() {
                    break;
                }
                let sub = if rem.to_u64().is_none_or(|t| t > 8) {
                    self.reachable_residual(ir_hash, plan, &state)
                } else {
                    None
                };
                let tail = match sub {
                    Some(sub) => sub.evaluate(self, &state, &rem, sv)?,
                    None => eval_l0_collaborative(ops, w, &state, &rem, sv, &budget, dyn_en)?,
                };
                return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
            }
            if let Some(pp1) = &dp.post_pass1 {
                let prev = state.clone();
                step_ops_nat(ops, &mut state);
                check_state_budget(&state, &budget)?;
                done = done.add_u64(1);
                rem = rem.sub_u64_checked(1).unwrap();
                if sv.is_some_and(|i| state[i].is_zero()) {
                    return Ok(stopped_res(state, done));
                }
                if state == prev {
                    return Ok(mk_res(state, done.add_ref(&rem), StopResult::Never, false));
                }
                if rem.is_zero() {
                    break;
                }
                let tail = match pp1 {
                    PostPass1::LinearAfterOne(mat) => {
                        eval_nat_matrix(mat, &state, &rem, sv, &budget)?
                    }
                    PostPass1::ReducedOps(t_ops) => self
                        .residual(ir_hash, Reduction::PostPass, w, || Some(t_ops.clone()))
                        .expect("post-pass operations are already compiled")
                        .evaluate(self, &state, &rem, sv)?,
                };
                return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
            }
            let entry_mask = MaskKey::from_state(&state);
            if !plan.any_delta_can_fire(&entry_mask) {
                let prev = state.clone();
                step_ops_nat(ops, &mut state);
                check_state_budget(&state, &budget)?;
                done = done.add_u64(1);
                rem = rem.sub_u64_checked(1).unwrap();
                if sv.is_some_and(|i| state[i].is_zero()) {
                    return Ok(stopped_res(state, done));
                }
                if state == prev {
                    return Ok(mk_res(state, done.add_ref(&rem), StopResult::Never, false));
                }
                if rem.is_zero() {
                    break;
                }
                let next_mask = MaskKey::from_state(&state);
                if plan.any_delta_can_fire(&next_mask) {
                    (fast_tried, w18_tried, param_tried, dyn_jumps) = (false, false, false, 0);
                    continue;
                }
                let pred = self.eval_dormant_cached(ops, &dp.dormant, w, &state, &rem, sv)?;
                if pred.eval.terminated || !pred.triggered || pred.eval.steps == rem {
                    return Ok(combine_tail_checked(ops, w, sv, &budget, &done, pred.eval));
                }
                done = done.add_ref(&pred.eval.steps);
                rem = rem.sub_checked(&pred.eval.steps).unwrap();
                state = pred.eval.values;
                (fast_tried, w18_tried, param_tried, dyn_jumps) = (false, false, false, 0);
                continue;
            }
            match &dp.topology {
                L0Topology::PureD0 => {
                    let tail = eval_pure_d0(ops, w, &state, &rem, sv, &budget)?;
                    return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                }
                L0Topology::Nonrenewable
                | L0Topology::FiniteSupply { .. }
                | L0Topology::ResourceLoop { .. } => {
                    for _ in 0..2 {
                        let prev = state.clone();
                        step_ops_nat(ops, &mut state);
                        check_state_budget(&state, &budget)?;
                        done = done.add_u64(1);
                        rem = rem.sub_u64_checked(1).unwrap();
                        if sv.is_some_and(|i| state[i].is_zero()) {
                            return Ok(stopped_res(state, done));
                        }
                        if state == prev {
                            return Ok(mk_res(state, done.add_ref(&rem), StopResult::Never, false));
                        }
                        if rem.is_zero() {
                            break;
                        }
                        if !plan.any_delta_can_fire(&MaskKey::from_state(&state)) {
                            break;
                        }
                    }
                    if rem.is_zero() {
                        break;
                    }
                    if !plan.any_delta_can_fire(&MaskKey::from_state(&state)) {
                        (fast_tried, w18_tried, param_tried, dyn_jumps) = (false, false, false, 0);
                        continue;
                    }
                    let tail = eval_l0_component(ops, w, &state, &rem, sv, &budget, dyn_en)?;
                    return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                }
                L0Topology::GeneralL0 => {
                    if !cone_tried {
                        cone_tried = true;
                        if let Some(tail) = crate::l0::cone_unroll::try_eval_cone_unroll(
                            ops, w, &state, &rem, sv, &budget,
                        )? {
                            return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                        }
                    }
                    if dyn_jumps >= 2 && !param_tried {
                        param_tried = true;
                        if let Some(tail) =
                            try_eval_param_cascade(ops, w, &state, &rem, sv, &budget)?
                        {
                            return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                        }
                    }
                    let try_fast = |st: &mut Vec<Nat>, d: &mut Nat, r: &mut Nat| {
                        let mut c = [[0i128; 3]; 32];
                        match probe_fast_deg12(ops, w, st, d, r, sv, &budget, &mut c)? {
                            FastProbe::Terminated(res) => Ok(Some(Some(res))),
                            FastProbe::Verified {
                                m,
                                stride,
                                base_steps,
                                ks,
                            } => apply_fast_jump(
                                &c, w, m, stride, base_steps, ks, st, d, r, sv, &budget,
                            ),
                            FastProbe::None => Ok(None),
                        }
                    };
                    if dyn_en && poly_cooldown == 0 && !fast_tried {
                        match try_fast(&mut state, &mut done, &mut rem)? {
                            Some(Some(res)) => return Ok(res),
                            Some(None) => {
                                (poly_cooldown, w18_tried) = (0, false);
                                dyn_jumps += 1;
                                continue;
                            }
                            None => fast_tried = true,
                        }
                    }
                    if dp.pair_capable {
                        if let Some(tail) =
                            try_eval_synchronized_pair(ops, w, &state, &rem, sv, &budget, dyn_en)?
                        {
                            return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                        }
                    }
                    if dp.returns_capable {
                        if let Some(tail) =
                            try_eval_finite_returns(ops, w, &state, &rem, sv, &budget)?
                        {
                            return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                        }
                    }
                    let burst = 8u64.min(rem.to_u64().unwrap_or(8));
                    let mut exit_early = false;
                    for _ in 0..burst {
                        let prev = MaskKey::from_state(&state);
                        step_ops_nat(ops, &mut state);
                        check_state_budget(&state, &budget)?;
                        done = done.add_u64(1);
                        rem = rem.sub_u64_checked(1).unwrap();
                        if sv.is_some_and(|i| state[i].is_zero()) {
                            return Ok(stopped_res(state, done));
                        }
                        if rem.is_zero() {
                            break;
                        }
                        let m = MaskKey::from_state(&state);
                        if !plan.any_delta_can_fire(&m)
                            || (prev
                                .words
                                .iter()
                                .zip(&m.words)
                                .any(|(&p, &c)| (p & !c) != 0)
                                && !plan.all_ops_reachable(&state))
                        {
                            exit_early = true;
                            break;
                        }
                    }
                    if rem.is_zero() || exit_early {
                        fast_tried = false;
                        continue;
                    }
                    if dyn_en {
                        if poly_cooldown == 0 {
                            match try_fast(&mut state, &mut done, &mut rem)? {
                                Some(Some(res)) => return Ok(res),
                                Some(None) => {
                                    (poly_cooldown, fast_tried) = (0, false);
                                    dyn_jumps += 1;
                                    continue;
                                }
                                None => {}
                            }
                            match try_dynamic_leap_phase(
                                ops,
                                &mut state,
                                &mut done,
                                &mut rem,
                                sv,
                                &budget,
                                |s| !plan.any_delta_can_fire(&MaskKey::from_state(s)),
                            )? {
                                DynamicLeapOutcome::Terminated(res) => return Ok(res),
                                DynamicLeapOutcome::Jumped => {
                                    (poly_cooldown, fast_tried) = (0, false);
                                    dyn_jumps += 1;
                                }
                                DynamicLeapOutcome::Dormant => {
                                    (poly_cooldown, fast_tried, param_tried, dyn_jumps) =
                                        (0, false, false, 0);
                                }
                                DynamicLeapOutcome::NoFit => {
                                    if !w18_tried {
                                        w18_tried = true;
                                        if let Some(tail) = self.eval_wave18_cached(
                                            ir_hash, plan, dp, &state, &rem, sv, dyn_en,
                                        )? {
                                            return Ok(combine_tail_checked(
                                                ops, w, sv, &budget, &done, tail,
                                            ));
                                        }
                                    }
                                    if !param_tried {
                                        param_tried = true;
                                        if let Some(tail) = try_eval_param_cascade(
                                            ops, w, &state, &rem, sv, &budget,
                                        )? {
                                            return Ok(combine_tail_checked(
                                                ops, w, sv, &budget, &done, tail,
                                            ));
                                        }
                                    }
                                    poly_cooldown = 2;
                                }
                            }
                        } else {
                            poly_cooldown -= 1;
                        }
                    } else {
                        if !w18_tried {
                            w18_tried = true;
                            if let Some(tail) = self
                                .eval_wave18_cached(ir_hash, plan, dp, &state, &rem, sv, dyn_en)?
                            {
                                return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                            }
                        }
                        if !param_tried {
                            param_tried = true;
                            if let Some(tail) =
                                try_eval_param_cascade(ops, w, &state, &rem, sv, &budget)?
                            {
                                return Ok(combine_tail_checked(ops, w, sv, &budget, &done, tail));
                            }
                        }
                    }
                }
            }
        }
        let fz = match sv {
            Some(i) if try_prove_never_after_horizon(ops, w, &state, i, &budget) => {
                StopResult::Never
            }
            Some(_) => StopResult::UpTo(done.clone()),
            None => StopResult::Never,
        };
        Ok(EvalResult {
            values: state,
            steps: done,
            first_zero: fz,
            terminated: false,
        })
    }
}
