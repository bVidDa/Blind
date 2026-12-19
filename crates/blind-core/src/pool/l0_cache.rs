use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{
    decompose_region, prime_normalize_l0, region_from_flat_ops, CompactOp, IrHash,
    RegionDecomposition, RegionIr,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::guard_flow::PredicateEvalResult;
use crate::d0::{eval_dormant_d0_persistent_precomputed, MaskKey};
use crate::l0::periodic_block::{try_eval_wave18_l0, try_eval_wave18_with_plan};
use crate::l0::phase::eval_l0_collaborative;
use crate::l0::plan::{
    any_delta_can_fire_ops, DeltaPlan, L0Plan, L0PlanExt, L0PlanKind, Wave18Plan,
};
use crate::l0::resources::{eval_nat_matrix, mk_res, stopped_res};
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
    strict_redirect: Option<Arc<StrictRedirect>>,
}

/// Ephemeral strict normal-form redirect (`prime_normalize_l0`) stored solely inside `L0PlanCache`.
/// Never mutates `RegionIr::ir_hash`, `ir_cache`, or `DiskStore v5`.
#[derive(Debug)]
pub(super) struct StrictRedirect {
    reduced_hash: IrHash,
    reduced_ops: Box<[CompactOp]>,
    canonical_to_orig: Box<[u32]>,
}

impl StrictRedirect {
    fn build(ops: &[CompactOp], width: usize) -> Option<Arc<Self>> {
        if !ops.iter().any(CompactOp::is_delta) {
            return None;
        }
        let nf = prime_normalize_l0(ops, width);
        if !nf.is_strictly_reduced() {
            return None;
        }
        let reduced_hash = region_from_flat_ops(nf.ops.clone(), nf.active_width).ir_hash;
        Some(Arc::new(Self {
            reduced_hash,
            reduced_ops: nf.ops.into_boxed_slice(),
            canonical_to_orig: nf.canonical_to_orig.into_boxed_slice(),
        }))
    }

    fn bytes(&self) -> usize {
        size_of::<Self>()
            + size_of_val(self.reduced_ops.as_ref())
            + size_of_val(self.canonical_to_orig.as_ref())
    }

    fn evaluate(
        &self,
        pool: &mut Pool,
        init: &[Nat],
        steps: &Nat,
        sv: Option<usize>,
    ) -> Result<EvalResult, EvalError> {
        if sv.is_some_and(|i| init[i].is_zero()) {
            return Ok(stopped_res(init.to_vec(), Nat::ZERO));
        }
        if self.reduced_ops.is_empty() || self.canonical_to_orig.is_empty() {
            return Ok(mk_res(
                init.to_vec(),
                steps.clone(),
                StopResult::Never,
                false,
            ));
        }
        let sub_init: Vec<Nat> = self
            .canonical_to_orig
            .iter()
            .map(|&orig| init[orig as usize].clone())
            .collect();
        let (sub_sv, sv_untouched) = match sv {
            None => (None, false),
            Some(s) => match self
                .canonical_to_orig
                .iter()
                .position(|&orig| orig as usize == s)
            {
                Some(pos) => (Some(pos), false),
                None => (None, true),
            },
        };
        let rw = self.canonical_to_orig.len();
        let sub_res = if !self.reduced_ops.iter().any(CompactOp::is_delta) {
            if self.reduced_ops.iter().any(|op| op.nguard > 0) {
                pool.eval_guard_flow(
                    self.reduced_hash,
                    &self.reduced_ops,
                    rw,
                    &sub_init,
                    steps,
                    sub_sv,
                )?
            } else {
                pool.eval_pure_d0_cached(
                    self.reduced_hash,
                    &self.reduced_ops,
                    rw,
                    &sub_init,
                    steps,
                    sub_sv,
                )?
            }
        } else {
            pool.eval_l0_by_hash(
                self.reduced_hash,
                rw,
                &self.reduced_ops,
                &sub_init,
                steps,
                sub_sv,
            )?
        };
        let mut out = init.to_vec();
        for (&orig, val) in self.canonical_to_orig.iter().zip(sub_res.values) {
            out[orig as usize] = val;
        }
        check_state_budget(&out, &pool.config.bit_budget)?;
        Ok(EvalResult {
            values: out,
            steps: sub_res.steps,
            first_zero: if sv_untouched {
                StopResult::Never
            } else {
                sub_res.first_zero
            },
            terminated: if sv_untouched {
                false
            } else {
                sub_res.terminated
            },
        })
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) enum Reduction {
    Reachable(u64),
    PostPass,
}

#[derive(Debug)]
pub(super) struct Residual {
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
    pub(super) fn evaluate(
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
        let strict_redirect = StrictRedirect::build(ops, width);
        let sr_bytes = strict_redirect.as_ref().map_or(0, |s| s.bytes());
        let bytes = plan.approx_bytes()
            + size_of::<Option<Arc<Residual>>>()
            + size_of::<Option<Arc<StrictRedirect>>>()
            + sr_bytes;
        self.tracked_bytes += bytes;
        self.evict_heap.l0_plans.misses += 1;
        self.evict_heap.l0_plans.entries.insert(
            ir_hash,
            CacheEntry {
                value: CachedPlan {
                    plan: Arc::clone(&plan),
                    residual: None,
                    strict_redirect,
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
    pub(super) fn residual(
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
        let split = (width >= 2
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

    pub(super) fn reachable_residual(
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

    pub(super) fn eval_dormant_cached(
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

    pub(super) fn eval_cone_unroll_cached(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<Option<EvalResult>, EvalError> {
        let bgt = self.config.bit_budget;
        let (cone_arc, cached_neg) = match &dp.cone_plan {
            Some(opt) => (opt.clone(), opt.is_none()),
            None => {
                let u = self.update_l0_plan(h, |p| {
                    let _ = p.ensure_cone_plan();
                });
                match u.as_ref().map(|p| &p.kind) {
                    Some(L0PlanKind::Delta(udp)) => match &udp.cone_plan {
                        Some(opt) => (opt.clone(), opt.is_none()),
                        None => (None, false),
                    },
                    _ => (None, false),
                }
            }
        };
        if let Some(arc) = cone_arc {
            let guard = arc.lock().unwrap();
            return crate::l0::cone_unroll::try_eval_cone_unroll_with_plan(
                &plan.pruned_ops,
                &guard,
                st,
                rem,
                sv,
                &bgt,
            );
        }
        if cached_neg {
            return crate::l0::cone_unroll::try_eval_cone_unroll_peeled(
                &plan.pruned_ops,
                plan.width,
                st,
                rem,
                sv,
                &bgt,
            );
        }
        crate::l0::cone_unroll::try_eval_cone_unroll(
            &plan.pruned_ops,
            plan.width,
            st,
            rem,
            sv,
            &bgt,
        )
    }

    pub(super) fn eval_wave18_static_cached(
        &mut self,
        h: IrHash,
        plan: &L0Plan,
        dp: &DeltaPlan,
        st: &[Nat],
        rem: &Nat,
        sv: Option<usize>,
    ) -> Result<Option<EvalResult>, EvalError> {
        let (bgt, dyn_en) = (self.config.bit_budget, self.config.enable_dynamic_induction);
        let has_static = |w18: &Wave18Plan| {
            w18.grading.is_some()
                || w18.periodic.quotient.has_outer_d0
                || w18.periodic.quotient.disjoint_components.len() >= 2
        };
        let run = |ops: &[CompactOp], w18: &Wave18Plan| -> Result<Option<EvalResult>, EvalError> {
            if !has_static(w18) {
                return Ok(None);
            }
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
        Ok(None)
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
        if let Some(sr) = self
            .evict_heap
            .l0_plans
            .entries
            .get(&hash)
            .and_then(|e| e.value.strict_redirect.clone())
        {
            return sr.evaluate(self, init, steps, sv);
        }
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

    pub(super) fn eval_wave18_cached(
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
}
