use std::cell::RefCell;
use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{
    classify_l0_topology, find_synchronized_pair, has_finite_prefix_to_covered,
    prune_coexistence_prefix, prune_dead_at_cut, prune_post_pass1, CompactOp, L0Topology,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::l0::cone_unroll::{
    compile_cone_branch_plan, compile_cone_branch_plan_budgeted, ConeBranchPlan, ConeLeafKind,
};
use crate::l0::grading::{compile_grading_plan, GradingPlan, KerFaceKind};
use crate::l0::parametric_util::{
    add_linear_accs, apply_ro_guard_mask, core_matches_masked, core_vec, find_ro_guards,
    WorkBudgetReset,
};
use crate::l0::periodic_block::{analyze_core_outer_quotient, is_outer_d0_quotient_covered};
use crate::l0::resources::{eval_nat_matrix, eval_pure_d0, offset_tail};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_RO_GUARDS: usize = 5;
const PLAN_CACHE_CAP: usize = 32;
const CLOSED_CACHE_CAP: usize = 16384;
const MAX_GEO_LIT_STEPS: usize = 256;
const CENSUS_MAX_CONES: usize = 48;
const CENSUS_BRANCH_BUDGET: u32 = 3_600;

/// Run a leaf cone-unroll check under an isolated, history-independent cone work budget.
fn with_independent_budget<F: FnOnce() -> bool>(cap: u32, f: F) -> bool {
    let _guard = WorkBudgetReset::new(cap);
    f()
}

pub(crate) fn canonicalize_l0_ops(
    ops: &[CompactOp],
    width: usize,
    keep_sinks: bool,
) -> (Vec<CompactOp>, usize) {
    let mut is_core: SmallVec<[bool; 32]> = smallvec::smallvec![false; width];
    let track_w = keep_sinks && ops.len() <= 64;
    let mut writer_mask: SmallVec<[u64; 32]> = if track_w {
        smallvec::smallvec![0u64; width]
    } else {
        SmallVec::new()
    };
    for (i, op) in ops.iter().enumerate() {
        for &v in op.src_slice().iter().chain(op.guard_slice()) {
            is_core[v as usize] = true;
        }
        if track_w {
            for &t in op.target_slice() {
                writer_mask[t as usize] |= 1u64 << i;
            }
        }
    }
    let mut map: SmallVec<[u32; 32]> = smallvec::smallvec![u32::MAX; width];
    let mut next_id = 0u32;
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice().iter().filter(|&&t| is_core[t as usize]))
        {
            if map[v as usize] == u32::MAX {
                map[v as usize] = next_id;
                next_id += 1;
            }
        }
    }
    let mut sink_sigs: SmallVec<[(u64, u32); 8]> = SmallVec::new();
    let mut out = Vec::with_capacity(ops.len());
    for op in ops {
        let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| map[v as usize]).collect();
        let g: SmallVec<[u32; 4]> = op.guard_slice().iter().map(|&v| map[v as usize]).collect();
        let mut t: SmallVec<[u32; 4]> = SmallVec::new();
        for &v in op.target_slice() {
            if is_core[v as usize] {
                t.push(map[v as usize]);
            } else if keep_sinks {
                let nv = if track_w {
                    let sig = writer_mask[v as usize];
                    if let Some(&(_, id)) = sink_sigs.iter().find(|&&(m, _)| m == sig) {
                        id
                    } else {
                        let id = next_id;
                        next_id += 1;
                        sink_sigs.push((sig, id));
                        id
                    }
                } else {
                    if map[v as usize] == u32::MAX {
                        map[v as usize] = next_id;
                        next_id += 1;
                    }
                    map[v as usize]
                };
                if !t.contains(&nv) {
                    t.push(nv);
                }
            }
        }
        out.push(CompactOp::from_slices(&s, &g, &t));
    }
    (out, next_id as usize)
}

enum CoverCheck {
    Covered,
    GradingResidual(GradingPlan),
    Uncovered,
}

fn check_already_covered_l0(ops: &[CompactOp], width: usize, skip_grading: bool) -> CoverCheck {
    if ops.is_empty() || !ops.iter().any(CompactOp::is_delta) {
        return CoverCheck::Covered;
    }
    if !matches!(classify_l0_topology(ops, width), L0Topology::GeneralL0) {
        return CoverCheck::Covered;
    }
    if find_synchronized_pair(ops, width).is_some() {
        return CoverCheck::Covered;
    }
    if let Some(tail) = prune_post_pass1(ops, width) {
        if !matches!(classify_l0_topology(&tail, width), L0Topology::GeneralL0)
            || find_synchronized_pair(&tail, width).is_some()
        {
            return CoverCheck::Covered;
        }
    }
    if let Some((_, tail)) = prune_coexistence_prefix(ops, width) {
        if !matches!(classify_l0_topology(&tail, width), L0Topology::GeneralL0)
            || find_synchronized_pair(&tail, width).is_some()
            || has_finite_prefix_to_covered(&tail, width)
        {
            return CoverCheck::Covered;
        }
    }
    if has_finite_prefix_to_covered(ops, width) {
        return CoverCheck::Covered;
    }
    if is_outer_d0_quotient_covered(ops, width) {
        return CoverCheck::Covered;
    }
    if !skip_grading {
        if let Some(gp) = compile_grading_plan(ops, width) {
            if !matches!(gp.final_kind, KerFaceKind::ReducedDelta) {
                return CoverCheck::Covered;
            }
            return CoverCheck::GradingResidual(gp);
        }
    }
    CoverCheck::Uncovered
}

/// Cache key: `(flags, canonical_ops)` where `flags` packs all inputs to `is_cone_closed_core`:
/// bit 7 = `allow_grading`, bit 6 = `already_prechecked`, bits 3..5 = `ro_budget`, bits 0..2 = `depth`.
type ClosedCacheMap = FxHashMap<(u8, Vec<CompactOp>), bool>;

thread_local! {
    static CONE_CLOSED_CACHE: RefCell<ClosedCacheMap> = RefCell::new(FxHashMap::default());
}

fn is_cone_closed_rec(
    ops: &[CompactOp],
    width: usize,
    ro_budget: usize,
    allow_grading: bool,
    depth: usize,
    prechecked: Option<Option<&[CompactOp]>>,
) -> bool {
    if depth > 4 {
        return false;
    }
    let pruned_buf: Vec<CompactOp>;
    let pruned: &[CompactOp] = if prechecked.is_some() {
        ops
    } else {
        pruned_buf = prune_dead_at_cut(ops, width);
        &pruned_buf
    };
    if pruned.is_empty() || !pruned.iter().any(CompactOp::is_delta) {
        return true;
    }
    if allow_grading {
        if let Some(Some(ker_ops)) = prechecked {
            if ker_ops.len() < pruned.len()
                && is_cone_closed_rec(ker_ops, width, ro_budget, false, depth + 1, None)
            {
                return true;
            }
        }
    }
    let (cops, cwidth) = canonicalize_l0_ops(pruned, width, true);
    let ro_guards = find_ro_guards(&cops, cwidth);
    debug_assert!(ro_budget <= MAX_RO_GUARDS && depth <= 4);
    let flags = (u8::from(allow_grading) << 7)
        | (u8::from(prechecked.is_some()) << 6)
        | ((ro_budget as u8) << 3)
        | (depth as u8);
    let key = (flags, cops);
    if let Some(hit) = CONE_CLOSED_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let res = is_cone_closed_core(
        &key.1,
        cwidth,
        &ro_guards,
        ro_budget,
        allow_grading,
        depth,
        prechecked.is_some(),
    );
    CONE_CLOSED_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() >= CLOSED_CACHE_CAP {
            m.clear();
        }
        m.insert(key, res);
    });
    res
}

fn is_cone_closed_core(
    pruned: &[CompactOp],
    width: usize,
    ro_guards: &[usize],
    ro_budget: usize,
    allow_grading: bool,
    depth: usize,
    already_prechecked: bool,
) -> bool {
    if !already_prechecked {
        match check_already_covered_l0(pruned, width, !allow_grading && ro_guards.is_empty()) {
            CoverCheck::Covered => return true,
            CoverCheck::GradingResidual(gp) => {
                if allow_grading
                    && gp.final_ker_ops.len() < pruned.len()
                    && is_cone_closed_rec(
                        &gp.final_ker_ops,
                        width,
                        ro_budget,
                        false,
                        depth + 1,
                        None,
                    )
                {
                    return true;
                }
            }
            CoverCheck::Uncovered => {}
        }
    }
    if !ro_guards.is_empty() {
        if ro_guards.len() > ro_budget {
            return false;
        }
        let next_budget = ro_budget - ro_guards.len();
        let mut seen: SmallVec<[Vec<CompactOp>; 8]> = SmallVec::new();
        for mask in (0..(1u32 << ro_guards.len())).rev() {
            let branch = prune_dead_at_cut(&apply_ro_guard_mask(pruned, ro_guards, mask), width);
            if seen.iter().any(|prev| prev == &branch) {
                continue;
            }
            if !is_cone_closed_rec(&branch, width, next_budget, allow_grading, depth + 1, None) {
                return false;
            }
            seen.push(branch);
        }
        return true;
    }
    if let Some(tail) = prune_post_pass1(pruned, width) {
        if tail.len() < pruned.len()
            && is_cone_closed_rec(&tail, width, ro_budget, allow_grading, depth + 1, None)
        {
            return true;
        }
    }
    if let Some((_, tail)) = prune_coexistence_prefix(pruned, width) {
        if tail.len() < pruned.len()
            && is_cone_closed_rec(&tail, width, ro_budget, allow_grading, depth + 1, None)
        {
            return true;
        }
    }
    let quot = analyze_core_outer_quotient(pruned, width);
    if quot.disjoint_components.len() >= 2
        && quot.disjoint_components.iter().all(|c| {
            is_cone_closed_rec(
                &c.ops,
                c.orig_vars.len(),
                ro_budget,
                allow_grading,
                depth + 1,
                None,
            )
        })
    {
        return true;
    }
    with_independent_budget(CENSUS_BRANCH_BUDGET, || {
        compile_cone_branch_plan_budgeted(pruned, width, CENSUS_MAX_CONES, false).is_some()
    })
}

/// Fast census entry point when caller has already pruned dead-at-cut ops and run pre-checks + grading.
#[must_use]
pub(crate) fn is_cone_closed_l0_prechecked(
    pruned: &[CompactOp],
    width: usize,
    ker_ops: Option<&[CompactOp]>,
) -> bool {
    if pruned.is_empty() || width == 0 {
        return true;
    }
    is_cone_closed_rec(pruned, width, MAX_RO_GUARDS, true, 0, Some(ker_ops))
}

/// Static exact certifier: returns `true` iff `ops` is closed under read-only guard cofactoring
/// (`<= 5` guards), post-pass1/grading peel, and `1..=3`-pass piecewise-affine cone unrolling.
#[must_use]
pub fn is_cone_closed_l0(ops: &[CompactOp], width: usize) -> bool {
    if ops.is_empty() || width == 0 {
        return true;
    }
    is_cone_closed_rec(ops, width, MAX_RO_GUARDS, true, 0, None)
}

type PlanCacheMap = FxHashMap<(usize, Vec<CompactOp>), Option<Arc<ConeBranchPlan>>>;

thread_local! {
    static CONE_PLAN_CACHE: RefCell<PlanCacheMap> = RefCell::new(FxHashMap::default());
}

fn get_or_compile_plan(ops: &[CompactOp], width: usize) -> Option<Arc<ConeBranchPlan>> {
    CONE_PLAN_CACHE.with(|cell| {
        let mut map = cell.borrow_mut();
        let key = (width, ops.to_vec());
        if let Some(cached) = map.get(&key) {
            return cached.clone();
        }
        let plan = compile_cone_branch_plan(ops, width).map(Arc::new);
        if map.len() >= PLAN_CACHE_CAP {
            map.clear();
        }
        map.insert(key, plan.clone());
        plan
    })
}

struct StepCtx<'a> {
    ops: &'a [CompactOp],
    state: Vec<Nat>,
    done: Nat,
    rem: Nat,
    sv: Option<usize>,
    budget: &'a BitBudget,
}

impl StepCtx<'_> {
    fn step_n(&mut self, n: usize) -> Result<Option<EvalResult>, EvalError> {
        for _ in 0..n {
            if self.rem.is_zero() {
                break;
            }
            step_ops_nat(self.ops, &mut self.state);
            check_state_budget(&self.state, self.budget)?;
            self.done = self.done.add_u64(1);
            self.rem = self.rem.sub_u64_checked(1).unwrap();
            if self.sv.is_some_and(|s| self.state[s].is_zero()) {
                return Ok(Some(EvalResult {
                    values: self.state.clone(),
                    steps: self.done.clone(),
                    first_zero: StopResult::Found(self.done.clone()),
                    terminated: true,
                }));
            }
        }
        Ok(None)
    }

    fn found(self) -> EvalResult {
        EvalResult {
            values: self.state,
            steps: self.done.clone(),
            first_zero: StopResult::Found(self.done),
            terminated: true,
        }
    }

    fn finish(self, never: bool) -> EvalResult {
        let fz = if self.sv.is_none() || never {
            StopResult::Never
        } else {
            StopResult::UpTo(self.done.clone())
        };
        EvalResult {
            values: self.state,
            steps: self.done,
            first_zero: fz,
            terminated: false,
        }
    }
}

/// Evaluate a flat L0 component using a precompiled `ConeBranchPlan` (no TLS lookup/recompile).
/// Assumes `ops` already has read-only guards resolved for `initial`, `initial[sv] > 0`, and `steps > 0`.
pub fn try_eval_cone_unroll_with_plan(
    ops: &[CompactOp],
    plan: &ConeBranchPlan,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || steps.is_zero() {
        return Ok(None);
    }
    let core_x = core_vec(&plan.core_vars, initial);
    let Some(leaf) = plan.leaves.iter().find(|l| l.cone.matches_nat(&core_x)) else {
        return Ok(None);
    };
    eval_leaf_kind(ops, plan, &leaf.kind, initial, steps, stop_variable, budget)
}

fn try_peel_cone_unroll(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    next_depth: usize,
) -> Result<Option<EvalResult>, EvalError> {
    let peel = |k: usize, tail: Vec<CompactOp>| -> Result<Option<EvalResult>, EvalError> {
        let mut ctx = StepCtx {
            ops,
            state: initial.to_vec(),
            done: Nat::ZERO,
            rem: steps.clone(),
            sv: stop_variable,
            budget,
        };
        if let Some(res) = ctx.step_n(k)? {
            return Ok(Some(res));
        }
        if ctx.rem.is_zero() {
            return Ok(Some(ctx.finish(false)));
        }
        let sub = try_eval_cone_unroll_rec(
            &tail,
            width,
            &ctx.state,
            &ctx.rem,
            stop_variable,
            budget,
            next_depth,
        )?;
        Ok(sub.map(|t| offset_tail(&ctx.done, t)))
    };
    if let Some(tail) = prune_post_pass1(ops, width) {
        if tail.len() < ops.len() {
            if let Some(res) = peel(1, tail)? {
                return Ok(Some(res));
            }
        }
    }
    if let Some((k, tail)) = prune_coexistence_prefix(ops, width) {
        if k > 0 && tail.len() < ops.len() {
            if let Some(res) = peel(k, tail)? {
                return Ok(Some(res));
            }
        }
    }
    Ok(None)
}

fn try_eval_cone_unroll_rec(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
    depth: usize,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || steps.is_zero() {
        return Ok(None);
    }
    let mut eff_ops = ops.to_vec();
    loop {
        let ro = find_ro_guards(&eff_ops, width);
        if ro.is_empty() || ro.len() > 32 {
            break;
        }
        let mut mask = 0u32;
        for (i, &g) in ro.iter().enumerate() {
            if !initial[g].is_zero() {
                mask |= 1 << i;
            }
        }
        eff_ops = prune_dead_at_cut(&apply_ro_guard_mask(&eff_ops, &ro, mask), width);
    }
    if eff_ops.is_empty() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }
    if !eff_ops.iter().any(CompactOp::is_delta) && !eff_ops.iter().any(|op| op.nguard > 0) {
        return Ok(Some(eval_pure_d0(
            &eff_ops,
            width,
            initial,
            steps,
            stop_variable,
            budget,
        )?));
    }
    if let Some(plan) = get_or_compile_plan(&eff_ops, width) {
        if let Some(res) =
            try_eval_cone_unroll_with_plan(&eff_ops, &plan, initial, steps, stop_variable, budget)?
        {
            return Ok(Some(res));
        }
    }
    if depth >= 4 {
        return Ok(None);
    }
    try_peel_cone_unroll(
        &eff_ops,
        width,
        initial,
        steps,
        stop_variable,
        budget,
        depth + 1,
    )
}

/// Try only post-pass1 / coexistence peeling into cone unrolling (when direct compile already failed).
pub(crate) fn try_eval_cone_unroll_peeled(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || steps.is_zero() {
        return Ok(None);
    }
    try_peel_cone_unroll(ops, width, initial, steps, stop_variable, budget, 1)
}

/// Evaluate a flat L0 component using symbolic piecewise-affine cone unrolling if certified.
/// Assumes `initial[sv] > 0` (when `sv.is_some()`) and `steps > 0`.
pub fn try_eval_cone_unroll(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    try_eval_cone_unroll_rec(ops, width, initial, steps, stop_variable, budget, 0)
}

fn eval_leaf_kind(
    eff_ops: &[CompactOp],
    plan: &ConeBranchPlan,
    kind: &ConeLeafKind,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let mut ctx = StepCtx {
        ops: eff_ops,
        state: initial.to_vec(),
        done: Nat::ZERO,
        rem: steps.clone(),
        sv: stop_variable,
        budget,
    };
    if let Some(res) = ctx.step_n(kind.transient())? {
        return Ok(Some(res));
    }
    if ctx.rem.is_zero() {
        return Ok(Some(ctx.finish(false)));
    }

    match kind {
        ConeLeafKind::Idempotent { latched_mask, .. } => {
            let snap = ctx.state.clone();
            if let Some(res) = ctx.step_n(1)? {
                return Ok(Some(res));
            }
            if !core_matches_masked(&plan.core_vars, &ctx.state, &snap, *latched_mask) {
                return Ok(None);
            }
            if !ctx.rem.is_zero() {
                add_linear_accs(
                    &plan.core_vars,
                    &plan.sink_vars,
                    *latched_mask,
                    &mut ctx.state,
                    &snap,
                    &ctx.rem,
                    budget,
                )?;
                ctx.done = ctx.done.add_ref(&ctx.rem);
            }
            Ok(Some(ctx.finish(true)))
        }

        ConeLeafKind::Periodic {
            period,
            latched_mask,
            ..
        } => {
            let snap = ctx.state.clone();
            let p = *period;
            if let Some(res) = ctx.step_n(p)? {
                return Ok(Some(res));
            }
            let full = core_matches_masked(&plan.core_vars, &ctx.state, &snap, *latched_mask);
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(full)));
            }
            if !full {
                return Ok(None);
            }
            let (q, r) = ctx.rem.div_rem_u64(p as u64);
            if !q.is_zero() {
                add_linear_accs(
                    &plan.core_vars,
                    &plan.sink_vars,
                    *latched_mask,
                    &mut ctx.state,
                    &snap,
                    &q,
                    budget,
                )?;
                ctx.done = ctx.done.add_ref(&q.mul_ref(&Nat::from_u64(p as u64)));
                ctx.rem = Nat::from_u64(r);
            }
            if let Some(res) = ctx.step_n(r as usize)? {
                return Ok(Some(res));
            }
            Ok(Some(ctx.finish(true)))
        }

        ConeLeafKind::LinearMatrix {
            stride,
            matrix,
            odd_matrix,
            ..
        } => {
            if *stride == 1 {
                let tail = eval_nat_matrix(matrix, &ctx.state, &ctx.rem, stop_variable, budget)?;
                return Ok(Some(offset_tail(&ctx.done, tail)));
            }
            let (q, r) = ctx.rem.div_rem_u64(2);
            if let Some(sv) = stop_variable {
                let Some(odd_m) = odd_matrix.as_ref() else {
                    return Ok(None);
                };
                let even_res = eval_nat_matrix(matrix, &ctx.state, &q, Some(sv), budget)?;
                let mut odd_start = ctx.state.clone();
                step_ops_nat(eff_ops, &mut odd_start);
                check_state_budget(&odd_start, budget)?;
                if odd_start[sv].is_zero() {
                    let s = ctx.done.add_u64(1);
                    return Ok(Some(EvalResult {
                        values: odd_start,
                        steps: s.clone(),
                        first_zero: StopResult::Found(s),
                        terminated: true,
                    }));
                }
                let odd_q = if r == 1 {
                    q.clone()
                } else {
                    q.sub_u64_checked(1).unwrap_or(Nat::ZERO)
                };
                let odd_res = eval_nat_matrix(odd_m, &odd_start, &odd_q, Some(sv), budget)?;
                let best_stop: Option<Nat> = match (&even_res.first_zero, &odd_res.first_zero) {
                    (StopResult::Found(te), StopResult::Found(to)) => {
                        let se = te.mul_ref(&Nat::from_u64(2));
                        let so = to.mul_ref(&Nat::from_u64(2)).add_u64(1);
                        Some(se.min_ref(&so).clone())
                    }
                    (StopResult::Found(te), _) => Some(te.mul_ref(&Nat::from_u64(2))),
                    (_, StopResult::Found(to)) => Some(to.mul_ref(&Nat::from_u64(2)).add_u64(1)),
                    _ => None,
                };
                if let Some(hit) = best_stop {
                    if hit <= ctx.rem {
                        let (hq, hr) = hit.div_rem_u64(2);
                        let mut st = eval_nat_matrix(matrix, &ctx.state, &hq, None, budget)?.values;
                        if hr == 1 {
                            step_ops_nat(eff_ops, &mut st);
                            check_state_budget(&st, budget)?;
                        }
                        let total = ctx.done.add_ref(&hit);
                        return Ok(Some(EvalResult {
                            values: st,
                            steps: total.clone(),
                            first_zero: StopResult::Found(total),
                            terminated: true,
                        }));
                    }
                }
                let both_never = matches!(even_res.first_zero, StopResult::Never)
                    && matches!(odd_res.first_zero, StopResult::Never);
                ctx.state = even_res.values;
                ctx.done = ctx.done.add_ref(&q.mul_ref(&Nat::from_u64(2)));
                ctx.rem = Nat::from_u64(r);
                if let Some(res) = ctx.step_n(r as usize)? {
                    return Ok(Some(res));
                }
                return Ok(Some(ctx.finish(both_never)));
            }
            ctx.state = eval_nat_matrix(matrix, &ctx.state, &q, None, budget)?.values;
            ctx.done = ctx.done.add_ref(&q.mul_ref(&Nat::from_u64(2)));
            if r == 1 {
                step_ops_nat(eff_ops, &mut ctx.state);
                check_state_budget(&ctx.state, budget)?;
                ctx.done = ctx.done.add_u64(1);
            }
            Ok(Some(ctx.finish(true)))
        }

        ConeLeafKind::EuclideanReflect {
            c_local,
            latched_mask,
            modulus,
            alpha,
            acc_vars,
            acc_high_u,
            acc_high_v,
            ..
        } => {
            let cur_core = core_vec(&plan.core_vars, &ctx.state);
            let Some(a_val) = modulus.eval_nat_nonneg(&cur_core) else {
                return Ok(None);
            };
            let step_size = a_val.mul_ref(&Nat::from_u64(*alpha));
            let c_global = plan.core_vars[*c_local];
            if !step_size.is_zero() && ctx.state[c_global] >= step_size {
                let c_val = ctx.state[c_global].clone();
                let (q_full, r_val) = c_val.div_rem(&step_size);
                let q = q_full.min_ref(&ctx.rem).clone();
                if !q.is_zero() {
                    let tri = acc_high_v.iter().any(|&v| v > 0).then(|| {
                        let (half, _) = q.mul_ref(&q.sub_u64_checked(1).unwrap()).div_rem_u64(2);
                        half.mul_ref(&step_size)
                    });
                    for (ai, &av) in acc_vars.iter().enumerate() {
                        let Some(u_val) = acc_high_u[ai].eval_nat_nonneg(&cur_core) else {
                            return Ok(None);
                        };
                        let mut add = q.mul_ref(&u_val);
                        if acc_high_v[ai] > 0 {
                            let lin = q
                                .mul_ref(&c_val)
                                .sub_checked(tri.as_ref().unwrap())
                                .unwrap();
                            add = add.add_ref(&lin.mul_ref(&Nat::from_u128(acc_high_v[ai])));
                        }
                        if !add.is_zero() {
                            ctx.state[av] = ctx.state[av].add_ref(&add);
                            budget.check_value_bits(ctx.state[av].bit_len())?;
                        }
                    }
                    ctx.state[c_global] = if q == q_full {
                        r_val
                    } else {
                        c_val.sub_checked(&q.mul_ref(&step_size)).unwrap()
                    };
                    ctx.done = ctx.done.add_ref(&q);
                    ctx.rem = ctx.rem.sub_checked(&q).unwrap();
                    if stop_variable == Some(c_global) && ctx.state[c_global].is_zero() {
                        return Ok(Some(ctx.found()));
                    }
                }
            }
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(false)));
            }
            let snap0 = ctx.state.clone();
            if let Some(res) = ctx.step_n(1)? {
                return Ok(Some(res));
            }
            let found = if core_matches_masked(&plan.core_vars, &ctx.state, &snap0, *latched_mask) {
                Some((1usize, snap0))
            } else if !ctx.rem.is_zero() {
                let snap1 = ctx.state.clone();
                if let Some(res) = ctx.step_n(1)? {
                    return Ok(Some(res));
                }
                if core_matches_masked(&plan.core_vars, &ctx.state, &snap1, *latched_mask) {
                    Some((1usize, snap1))
                } else if core_matches_masked(&plan.core_vars, &ctx.state, &snap0, *latched_mask) {
                    Some((2usize, snap0))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((p, base_snap)) = found else {
                return Ok(ctx.rem.is_zero().then(|| ctx.finish(false)));
            };
            if !ctx.rem.is_zero() {
                let (q, r) = ctx.rem.div_rem_u64(p as u64);
                if !q.is_zero() {
                    add_linear_accs(
                        &plan.core_vars,
                        &plan.sink_vars,
                        *latched_mask,
                        &mut ctx.state,
                        &base_snap,
                        &q,
                        budget,
                    )?;
                    ctx.done = ctx.done.add_ref(&q.mul_ref(&Nat::from_u64(p as u64)));
                    ctx.rem = Nat::from_u64(r);
                }
                if let Some(res) = ctx.step_n(r as usize)? {
                    return Ok(Some(res));
                }
            }
            Ok(Some(ctx.finish(true)))
        }

        ConeLeafKind::TransientMatrix(tp) => {
            let cur_core = core_vec(&plan.core_vars, &ctx.state);
            let in_cone = (tp.trans_cone.zero_mask & tp.trans_cone.pos_mask) == 0
                && tp.trans_cone.matches_nat(&cur_core);
            if in_cone {
                let (_, g_val) = tp.exit_ineq.eval_nat_sign(&cur_core);
                let Some(h_val) = tp.dec_expr.eval_nat_nonneg(&cur_core) else {
                    return Ok(None);
                };
                if h_val.is_zero() {
                    let snap = ctx.state.clone();
                    if let Some(res) = ctx.step_n(1)? {
                        return Ok(Some(res));
                    }
                    if plan.core_vars.iter().all(|&v| ctx.state[v] == snap[v]) {
                        if !ctx.rem.is_zero() {
                            add_linear_accs(
                                &plan.core_vars,
                                &plan.sink_vars,
                                0,
                                &mut ctx.state,
                                &snap,
                                &ctx.rem,
                                budget,
                            )?;
                            ctx.done = ctx.done.add_ref(&ctx.rem);
                        }
                        return Ok(Some(ctx.finish(true)));
                    }
                    return Ok(None);
                }
                if !tp.geometric {
                    let q_exit = if tp.exit_strict {
                        g_val
                            .sub_u64_checked(1)
                            .unwrap()
                            .div_rem(&h_val)
                            .0
                            .add_u64(1)
                    } else {
                        g_val.div_rem(&h_val).0.add_u64(1)
                    };
                    let mut q = q_exit.min_ref(&ctx.rem).clone();
                    let mut stopped = false;
                    if let Some(sv) = stop_variable {
                        if let Some(ci) = plan.core_vars.iter().position(|&v| v == sv) {
                            let (sd, mag) = tp.lin_core_delta[ci].eval_nat_sign(&cur_core);
                            if sd < 0 && !mag.is_zero() {
                                let (zq, zr) = cur_core[ci].div_rem(&mag);
                                if zr.is_zero() && !zq.is_zero() && zq <= q {
                                    (q, stopped) = (zq, true);
                                }
                            }
                        }
                    }
                    for (ci, &gv) in plan.core_vars.iter().enumerate() {
                        let (sd, mag) = tp.lin_core_delta[ci].eval_nat_sign(&cur_core);
                        if sd > 0 {
                            ctx.state[gv] = cur_core[ci].add_ref(&q.mul_ref(&mag));
                        } else if sd < 0 {
                            let Some(v) = cur_core[ci].sub_checked(&q.mul_ref(&mag)) else {
                                return Ok(None);
                            };
                            ctx.state[gv] = v;
                        }
                        budget.check_value_bits(ctx.state[gv].bit_len())?;
                    }
                    let q_tri = q.mul_ref(&q.sub_u64_checked(1).unwrap()).div_rem_u64(2).0;
                    for (si, &sv) in plan.sink_vars.iter().enumerate() {
                        let Some(u0) = tp.lin_sink_u[si].eval_nat_nonneg(&cur_core) else {
                            return Ok(None);
                        };
                        let (sdu, du_mag) = tp.lin_sink_du[si].eval_nat_sign(&cur_core);
                        let base = q.mul_ref(&u0);
                        let total_add = if sdu > 0 {
                            base.add_ref(&q_tri.mul_ref(&du_mag))
                        } else if sdu < 0 {
                            let Some(v) = base.sub_checked(&q_tri.mul_ref(&du_mag)) else {
                                return Ok(None);
                            };
                            v
                        } else {
                            base
                        };
                        if !total_add.is_zero() {
                            ctx.state[sv] = ctx.state[sv].add_ref(&total_add);
                            budget.check_value_bits(ctx.state[sv].bit_len())?;
                        }
                    }
                    ctx.done = ctx.done.add_ref(&q);
                    ctx.rem = ctx.rem.sub_checked(&q).unwrap();
                    if stopped {
                        return Ok(Some(ctx.found()));
                    }
                } else {
                    let geo_cap = (g_val.bit_len().saturating_sub(h_val.bit_len()) as usize)
                        .saturating_add(4)
                        .clamp(MAX_GEO_LIT_STEPS, 4096);
                    for _ in 0..geo_cap {
                        if ctx.rem.is_zero()
                            || !tp
                                .trans_cone
                                .matches_nat(&core_vec(&plan.core_vars, &ctx.state))
                        {
                            break;
                        }
                        if let Some(res) = ctx.step_n(1)? {
                            return Ok(Some(res));
                        }
                    }
                    if ctx.rem.is_zero() {
                        return Ok(Some(ctx.finish(false)));
                    }
                    if tp
                        .trans_cone
                        .matches_nat(&core_vec(&plan.core_vars, &ctx.state))
                    {
                        return Ok(None);
                    }
                }
            }
            if ctx.rem.is_zero() {
                return Ok(Some(ctx.finish(false)));
            }
            let exit_core = core_vec(&plan.core_vars, &ctx.state);
            let Some(exit_leaf) = tp.exits.iter().find(|e| e.cone.matches_nat(&exit_core)) else {
                return Ok(None);
            };
            let tail = eval_leaf_kind(
                eff_ops,
                plan,
                &exit_leaf.kind,
                &ctx.state,
                &ctx.rem,
                stop_variable,
                budget,
            )?;
            Ok(tail.map(|t| offset_tail(&ctx.done, t)))
        }
    }
}
