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
use crate::l0::pisano_accel::try_eval_pisano_after_initial_check;
use crate::l0::plan::{
    any_delta_can_fire_mask, any_delta_can_fire_ops, deg2_nonneg_horizon, eval_deg2_i128,
    probe_fast_deg12, DeltaPlan, FastProbe, L0Plan, L0PlanExt, L0PlanKind, PostPass1, Wave18Plan,
};
use crate::l0::positive_regime::try_eval_positive_regime;
use crate::l0::resources::{
    combine_tail_checked, eval_classified_component, eval_l0_component, eval_nat_matrix,
    eval_pure_d0, mk_res, stopped_res,
};
use crate::l0::returns::try_eval_finite_returns;
use crate::literal::{check_state_budget, step_ops_nat, try_step_ops_u64};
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
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        match &self.body {
            ResidualBody::Flat(h, ops) => pool.eval_l0_by_hash(*h, st.len(), ops, st, rem, sv),
            ResidualBody::Split(p) => {
                let b = pool.config.bit_budget;
                crate::hierarchy::eval_decomposed::<true>(pool, p, st, rem, sv, &b)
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
    let raw = plan.raw_ops();
    let masks: SmallVec<[(u64, u64); 64]> = raw
        .iter()
        .map(|op| {
            let req = op
                .src_slice()
                .iter()
                .chain(op.guard_slice())
                .fold(0u64, |m, &v| m | (1 << v));
            let tgt = op.target_slice().iter().fold(0u64, |m, &v| m | (1 << v));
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
    let ops: Vec<_> = raw
        .iter()
        .zip(&masks)
        .filter_map(|(&op, &(req, _))| (reach & req == req).then_some(op))
        .collect();
    (ops.len() < raw.len()).then_some(ops)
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
    let (mut next, tk_u) = (Vec::with_capacity(w), tk_laps.to_u128());
    for &[a0, a1, a2] in &c[..w] {
        let nat = match tk_u.and_then(|u| eval_deg2_i128(a0, a1, a2, u).filter(|&v| v >= 0)) {
            Some(v) => Nat::from_u128(v as u128),
            None => {
                let d = [a0, a1, a2].map(SignedInt::from_i128);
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

#[derive(Default)]
struct DeltaLoopState {
    poly_cooldown: usize,
    fast_tried: bool,
    w18_tried: bool,
    cone_tried: bool,
    param_tried: bool,
    pisano_tried: bool,
    stride_tried: bool,
    dyn_jumps: usize,
    nofit_streak: u32,
    w18_attempts: u8,
    param_attempts: u8,
    dormant_resets: u8,
}

impl DeltaLoopState {
    fn on_jump(&mut self, clear_fast: bool) {
        (self.poly_cooldown, self.nofit_streak) = (0, 0);
        if clear_fast {
            self.fast_tried = false;
        }
        self.dyn_jumps += 1;
    }
    fn on_dormant(&mut self, jumped: bool) {
        self.dyn_jumps = 0;
        if jumped && self.dormant_resets < 4 {
            self.dormant_resets += 1;
            (self.fast_tried, self.poly_cooldown, self.nofit_streak) = (false, 0, 0);
        } else if self.nofit_streak < 4 {
            self.fast_tried = false;
        }
        self.w18_tried = self.w18_attempts >= 2;
        self.param_tried = self.param_attempts >= 2;
    }
}

#[inline]
fn can_fire_delta(plan: &L0Plan, st: &[Nat]) -> bool {
    if plan.width <= 64 {
        let m = st
            .iter()
            .enumerate()
            .fold(0u64, |a, (i, v)| a | (u64::from(!v.is_zero()) << i));
        any_delta_can_fire_mask(&plan.pruned_ops, m)
    } else {
        plan.any_delta_can_fire(&MaskKey::from_state(st))
    }
}

#[inline]
fn step_one_checked(
    ops: &[CompactOp],
    st: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let prev = st.to_vec();
    step_ops_nat(ops, st);
    check_state_budget(st, bgt)?;
    (*done, *rem) = (done.add_u64(1), rem.sub_u64_checked(1).unwrap());
    if sv.is_some_and(|i| st[i].is_zero()) {
        return Ok(Some(stopped_res(st.to_vec(), done.clone())));
    }
    Ok((st == prev.as_slice())
        .then(|| mk_res(st.to_vec(), done.add_ref(rem), StopResult::Never, false)))
}

#[allow(clippy::too_many_arguments)]
fn try_u64_burst(
    plan: &L0Plan,
    burst: u64,
    st: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    bgt: &BitBudget,
) -> Result<Option<EvalResult>, bool> {
    let (ops, w) = (&plan.pruned_ops, plan.width);
    if w == 0 || w > 32 || !bgt.max_value_bits.is_none_or(|b| b >= 64) {
        return Err(false);
    }
    let (mut u, mut pm) = ([0u64; 32], 0u64);
    for (i, v) in st.iter().enumerate() {
        let Some(val) = v.to_u64() else {
            return Err(false);
        };
        (u[i], pm) = (val, pm | (u64::from(val != 0) << i));
    }
    let (mut taken, mut exit, mut term) = (0u64, false, None);
    while taken < burst {
        let saved = u;
        if !try_step_ops_u64(ops, &mut u[..w]) {
            u = saved;
            break;
        }
        taken += 1;
        if sv.is_some_and(|i| u[i] == 0) || u[..w] == saved[..w] {
            term = Some(sv.is_some_and(|i| u[i] == 0));
            break;
        }
        let cm = u[..w]
            .iter()
            .enumerate()
            .fold(0u64, |m, (i, &v)| m | (u64::from(v != 0) << i));
        if !any_delta_can_fire_mask(ops, cm)
            || ((pm & !cm) != 0 && !plan.all_ops_reachable_mask(cm))
        {
            exit = true;
            break;
        }
        pm = cm;
    }
    if taken == 0 {
        return Err(false);
    }
    st.iter_mut()
        .zip(&u[..w])
        .for_each(|(d, &v)| *d = Nat::from_u64(v));
    if term == Some(false) {
        return Ok(Some(mk_res(
            st.to_vec(),
            done.add_ref(rem),
            StopResult::Never,
            false,
        )));
    }
    (*done, *rem) = (done.add_u64(taken), rem.sub_u64_checked(taken).unwrap());
    match (term, exit) {
        (Some(true), _) => Ok(Some(stopped_res(st.to_vec(), done.clone()))),
        (_, true) => Err(true),
        _ => Ok(None),
    }
}

#[inline]
fn wave18_has_static_solver(w18: &Wave18Plan) -> bool {
    w18.grading.is_some()
        || w18.periodic.quotient.has_outer_d0
        || w18.periodic.quotient.disjoint_components.len() >= 2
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

    fn update_l0_plan(&mut self, h: IrHash, f: impl FnOnce(&mut L0Plan)) -> Option<Arc<L0Plan>> {
        let e = self.evict_heap.l0_plans.entries.get_mut(&h)?;
        let old = e.value.plan.approx_bytes();
        f(Arc::make_mut(&mut e.value.plan));
        let new = e.value.plan.approx_bytes();
        e.bytes = e.bytes - old + new;
        self.tracked_bytes = self.tracked_bytes.saturating_sub(old) + new;
        let out = Arc::clone(&e.value.plan);
        self.enforce_budget();
        Some(out)
    }

    fn eval_dormant_cached(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<PredicateEvalResult, EvalError> {
        let (ops, w, bgt) = (&plan.pruned_ops, plan.width, self.config.bit_budget);
        let run = |c: &[CompactOp], t: Option<&SmallVec<[u64; 8]>>| {
            eval_dormant_d0_persistent_precomputed(
                ops,
                w,
                st,
                rem,
                sv,
                &bgt,
                c,
                t,
                any_delta_can_fire_ops,
            )
        };
        if let Some(ref d) = dp.dormant {
            return run(&d.delta_cone, d.triggers.as_ref());
        }
        let u = self.update_l0_plan(h, |p| {
            let _ = p.ensure_dormant_plan();
        });
        if let Some(L0PlanKind::Delta(ref udp)) = u.as_ref().map(|p| &p.kind) {
            if let Some(ref d) = udp.dormant {
                return run(&d.delta_cone, d.triggers.as_ref());
            }
        }
        let cone = crate::l0::plan::build_delta_cone(ops, w);
        run(&cone, crate::l0::plan::extract_triggers(&cone, w).as_ref())
    }

    fn eval_cone_unroll_cached(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<Option<EvalResult>, EvalError> {
        let has = |p: &L0Plan| matches!(p.kind, L0PlanKind::Delta(ref d) if matches!(d.cone_plan, Some(Some(_))));
        let ok = match &dp.cone_plan {
            Some(opt) => opt.is_some(),
            None => self
                .update_l0_plan(h, |p| {
                    let _ = p.ensure_cone_plan();
                })
                .is_none_or(|u| has(&u)),
        };
        if !ok {
            return Ok(None);
        }
        let (ops, w, bgt) = (&plan.pruned_ops, plan.width, self.config.bit_budget);
        crate::l0::cone_unroll::try_eval_cone_unroll(ops, w, st, rem, sv, &bgt)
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
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let (bgt, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        if steps.to_u64().is_some_and(|t| t <= 8) {
            return eval_l0_collaborative(ops, w, init, steps, sv, &bgt, dyn_en);
        }
        let plan = self.get_or_compile_l0_plan(hash, ops, w);
        let noop = || mk_res(init.to_vec(), steps.clone(), StopResult::Never, false);
        if plan.raw_ops().is_empty() {
            return Ok(noop());
        }
        if !plan.all_ops_reachable(init) {
            if let Some(sub) = self.reachable_residual(hash, &plan, init) {
                return sub.evaluate(self, init, steps, sv);
            }
            let mut next = init.to_vec();
            step_ops_nat(plan.raw_ops(), &mut next);
            check_state_budget(&next, &bgt)?;
            if sv.is_some_and(|i| next[i].is_zero()) {
                return Ok(stopped_res(next, Nat::ONE));
            }
            if next == init {
                return Ok(mk_res(next, steps.clone(), StopResult::Never, false));
            }
            return eval_l0_collaborative(plan.raw_ops(), w, init, steps, sv, &bgt, dyn_en);
        }
        match &plan.kind {
            L0PlanKind::Empty => Ok(noop()),
            L0PlanKind::PureD0(h) => {
                self.eval_pure_d0_cached(*h, &plan.pruned_ops, w, init, steps, sv)
            }
            L0PlanKind::GuardedD0(h) => {
                self.eval_guard_flow(*h, &plan.pruned_ops, w, init, steps, sv)
            }
            L0PlanKind::LinearPass(m) if sv.is_none() => {
                let v = self.eval_matrix_power_cached(m, init, steps)?;
                Ok(mk_res(v, steps.clone(), StopResult::Never, false))
            }
            L0PlanKind::LinearPass(m) => eval_nat_matrix(m, init, steps, sv, &bgt),
            L0PlanKind::Delta(dp) => {
                let mut res = self.eval_delta_plan(hash, &plan, dp, init, steps, sv)?;
                if let (false, Some(s), StopResult::UpTo(_)) = (res.terminated, sv, &res.first_zero)
                {
                    if self
                        .get_phase_atlas(&hash, s)
                        .is_some_and(|a| a.classify_state(&res.values).phase.is_never_halt())
                    {
                        res.first_zero = StopResult::Never;
                    }
                }
                Ok(res)
            }
        }
    }

    fn eval_wave18_cached(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<Option<EvalResult>, EvalError> {
        let (bgt, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        let run = |ops: &[CompactOp], w18: &Wave18Plan| {
            let (p, g) = (&w18.periodic, w18.grading.as_ref());
            try_eval_wave18_with_plan(ops, st, rem, sv, &bgt, dyn_en, p, g)
        };
        if let L0PlanExt::Wave18(ref w18) = dp.ext {
            return run(&plan.pruned_ops, w18);
        }
        let u = self.update_l0_plan(h, |p| {
            let _ = p.ensure_wave18_plan();
        });
        if let Some(L0PlanKind::Delta(ref udp)) = u.as_ref().map(|p| &p.kind) {
            if let L0PlanExt::Wave18(ref w18) = udp.ext {
                return run(&u.as_ref().unwrap().pruned_ops, w18);
            }
        }
        try_eval_wave18_l0(&plan.pruned_ops, plan.width, st, rem, sv, &bgt, dyn_en)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_general_solvers(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
        run_w18: bool,
        ls: &mut DeltaLoopState,
    ) -> Result<Option<EvalResult>, EvalError> {
        let (ops, w, bgt) = (&plan.pruned_ops, plan.width, self.config.bit_budget);
        if !ls.pisano_tried {
            ls.pisano_tried = true;
            if let Some(t) = try_eval_pisano_after_initial_check(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if !ls.stride_tried {
            ls.stride_tried = true;
            if let Some(t) = try_eval_periodic_stride(ops, w, st, rem, sv, &bgt)? {
                return Ok(Some(t));
            }
        }
        if run_w18 && !ls.w18_tried {
            (ls.w18_tried, ls.w18_attempts) = (true, ls.w18_attempts.saturating_add(1));
            if let Some(t) = self.eval_wave18_cached(h, plan, dp, st, rem, sv)? {
                return Ok(Some(t));
            }
        }
        if !ls.param_tried {
            (ls.param_tried, ls.param_attempts) = (true, ls.param_attempts.saturating_add(1));
            for f in [try_eval_positive_regime, try_eval_parametric_l0] {
                if let Some(t) = f(ops, w, st, rem, sv, &bgt)? {
                    return Ok(Some(t));
                }
            }
        }
        Ok(None)
    }

    fn eval_delta_plan(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        let (bgt, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        let (ops, w) = (&plan.pruned_ops, plan.width);
        let (mut st, mut done, mut rem) = (init.to_vec(), Nat::ZERO, steps.clone());
        let mut ls = DeltaLoopState::default();
        let fin = |t, d: &Nat| Ok(combine_tail_checked(ops, w, sv, &bgt, d, t));

        while !rem.is_zero() {
            if !done.is_zero() && !plan.all_ops_reachable(&st) {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                let sub = rem
                    .to_u64()
                    .is_none_or(|t| t > 8)
                    .then(|| self.reachable_residual(h, plan, &st))
                    .flatten();
                let t = match sub {
                    Some(s) => s.evaluate(self, &st, &rem, sv)?,
                    None => eval_l0_collaborative(ops, w, &st, &rem, sv, &bgt, dyn_en)?,
                };
                return fin(t, &done);
            }
            if let Some(pp1) = &dp.post_pass1 {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                let t = match pp1 {
                    PostPass1::LinearAfterOne(m) => eval_nat_matrix(m, &st, &rem, sv, &bgt)?,
                    PostPass1::ReducedOps(to) => self
                        .residual(h, Reduction::PostPass, w, || Some(to.to_vec()))
                        .expect("post-pass ops")
                        .evaluate(self, &st, &rem, sv)?,
                };
                return fin(t, &done);
            }
            if !can_fire_delta(plan, &st) {
                if let Some(r) = step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)? {
                    return Ok(r);
                }
                if rem.is_zero() {
                    break;
                }
                if can_fire_delta(plan, &st) {
                    ls.on_dormant(false);
                    continue;
                }
                let pred = self.eval_dormant_cached(h, plan, dp, &st, &rem, sv)?;
                if pred.eval.terminated || !pred.triggered || pred.eval.steps == rem {
                    return fin(pred.eval, &done);
                }
                done = done.add_ref(&pred.eval.steps);
                rem = rem.sub_checked(&pred.eval.steps).unwrap();
                st = pred.eval.values;
                ls.on_dormant(true);
                continue;
            }
            match &dp.topology {
                L0Topology::PureD0 => {
                    return fin(eval_pure_d0(ops, w, &st, &rem, sv, &bgt)?, &done)
                }
                L0Topology::Nonrenewable
                | L0Topology::FiniteSupply { .. }
                | L0Topology::ResourceLoop { .. } => {
                    for _ in 0..2 {
                        if let Some(r) =
                            step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)?
                        {
                            return Ok(r);
                        }
                        if rem.is_zero() || !can_fire_delta(plan, &st) {
                            break;
                        }
                    }
                    if rem.is_zero() {
                        break;
                    }
                    if !can_fire_delta(plan, &st) {
                        (ls.fast_tried, ls.w18_tried, ls.param_tried, ls.dyn_jumps) =
                            (false, false, false, 0);
                        continue;
                    }
                    // The two checked steps may have disabled part of the plan.
                    // Reuse its topology only if every op remains reachable.
                    let tail = if plan.all_ops_reachable(&st) {
                        eval_classified_component(
                            ops,
                            w,
                            &st,
                            &rem,
                            sv,
                            &bgt,
                            dyn_en,
                            &dp.topology,
                        )?
                    } else {
                        eval_l0_component(ops, w, &st, &rem, sv, &bgt, dyn_en)?
                    };
                    return fin(tail, &done);
                }
                L0Topology::GeneralL0 => {
                    if !ls.w18_tried && !matches!(dp.cone_plan, Some(Some(_))) {
                        if let L0PlanExt::Wave18(ref w18) = dp.ext {
                            if wave18_has_static_solver(w18) {
                                (ls.w18_tried, ls.w18_attempts) =
                                    (true, ls.w18_attempts.saturating_add(1));
                                let (p, g) = (&w18.periodic, w18.grading.as_ref());
                                if let Some(t) = try_eval_wave18_with_plan(
                                    ops, &st, &rem, sv, &bgt, dyn_en, p, g,
                                )? {
                                    return fin(t, &done);
                                }
                            }
                        }
                    }
                    if !ls.cone_tried {
                        ls.cone_tried = true;
                        if let Some(t) = self.eval_cone_unroll_cached(h, plan, dp, &st, &rem, sv)? {
                            return fin(t, &done);
                        }
                    }
                    if ls.dyn_jumps >= 2 {
                        if let Some(t) =
                            self.try_general_solvers(h, plan, dp, &st, &rem, sv, false, &mut ls)?
                        {
                            return fin(t, &done);
                        }
                    }
                    let try_fast = |s: &mut Vec<Nat>, d: &mut Nat, r: &mut Nat| {
                        let mut c = [[0i128; 3]; 32];
                        match probe_fast_deg12(ops, w, s, d, r, sv, &bgt, &mut c)? {
                            FastProbe::Terminated(res) => Ok(Some(Some(res))),
                            FastProbe::Verified {
                                m,
                                stride: sd,
                                base_steps: bs,
                                ks,
                            } => apply_fast_jump(&c, w, m, sd, bs, ks, s, d, r, sv, &bgt),
                            FastProbe::None => Ok(None),
                        }
                    };
                    if dyn_en && ls.poly_cooldown == 0 && !ls.fast_tried {
                        match try_fast(&mut st, &mut done, &mut rem)? {
                            Some(Some(r)) => return Ok(r),
                            Some(None) => {
                                ls.on_jump(false);
                                ls.w18_tried &= ls.w18_attempts >= 2;
                                continue;
                            }
                            None => ls.fast_tried = true,
                        }
                    }
                    if dp.pair_capable {
                        if let Some(t) =
                            try_eval_synchronized_pair(ops, w, &st, &rem, sv, &bgt, dyn_en)?
                        {
                            return fin(t, &done);
                        }
                    }
                    if dp.returns_capable {
                        if let Some(t) = try_eval_finite_returns(ops, w, &st, &rem, sv, &bgt)? {
                            return fin(t, &done);
                        }
                    }
                    let tgt = if ls.poly_cooldown > 0 {
                        (8 * ls.poly_cooldown as u64).min(256)
                    } else {
                        8
                    };
                    let burst = tgt.min(rem.to_u64().unwrap_or(tgt));
                    let mut exit_early = false;
                    match try_u64_burst(plan, burst, &mut st, &mut done, &mut rem, sv, &bgt) {
                        Ok(Some(r)) => return Ok(r),
                        Err(true) => exit_early = true,
                        Ok(None) => ls.poly_cooldown = 0,
                        Err(false) => {
                            for _ in 0..8u64.min(rem.to_u64().unwrap_or(8)) {
                                let pm = MaskKey::from_state(&st);
                                if let Some(r) =
                                    step_one_checked(ops, &mut st, &mut done, &mut rem, sv, &bgt)?
                                {
                                    return Ok(r);
                                }
                                if rem.is_zero() {
                                    break;
                                }
                                let cm = MaskKey::from_state(&st);
                                let lost =
                                    pm.words.iter().zip(&cm.words).any(|(&p, &c)| (p & !c) != 0);
                                if !plan.any_delta_can_fire(&cm)
                                    || (lost && !plan.all_ops_reachable(&st))
                                {
                                    exit_early = true;
                                    break;
                                }
                            }
                        }
                    }
                    if rem.is_zero() || exit_early {
                        ls.fast_tried &= ls.nofit_streak >= 4;
                        continue;
                    }
                    if dyn_en {
                        if ls.poly_cooldown == 0 {
                            match try_fast(&mut st, &mut done, &mut rem)? {
                                Some(Some(r)) => return Ok(r),
                                Some(None) => {
                                    ls.on_jump(true);
                                    continue;
                                }
                                None => {}
                            }
                            let is_d = |s: &[Nat]| !can_fire_delta(plan, s);
                            match try_dynamic_leap_phase(
                                ops, &mut st, &mut done, &mut rem, sv, &bgt, is_d,
                            )? {
                                DynamicLeapOutcome::Terminated(r) => return Ok(r),
                                DynamicLeapOutcome::Jumped => ls.on_jump(true),
                                DynamicLeapOutcome::Dormant => ls.on_dormant(true),
                                DynamicLeapOutcome::NoFit => {
                                    if let Some(t) = self.try_general_solvers(
                                        h, plan, dp, &st, &rem, sv, true, &mut ls,
                                    )? {
                                        return fin(t, &done);
                                    }
                                    ls.nofit_streak = ls.nofit_streak.saturating_add(1);
                                    ls.poly_cooldown = (1usize << ls.nofit_streak.min(6)).min(64);
                                }
                            }
                        } else {
                            ls.poly_cooldown -= 1;
                        }
                    } else if let Some(t) =
                        self.try_general_solvers(h, plan, dp, &st, &rem, sv, true, &mut ls)?
                    {
                        return fin(t, &done);
                    }
                }
            }
        }
        let fz = match sv {
            Some(i) if try_prove_never_after_horizon(ops, w, &st, i, &bgt) => StopResult::Never,
            Some(_) => StopResult::UpTo(done.clone()),
            None => StopResult::Never,
        };
        Ok(mk_res(st, done, fz, false))
    }
}
