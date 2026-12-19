//! Feed-forward multi-stage (`D <= 8`) DAG SCC splitting, Autonomous Source-SCC peeling,
//! monotonic call guards, and exact timer/payment channel peeling for hierarchical `RegionIr`.
//!
//! Zero floats, `wasm32`-clean, preserving exact `ReloadBefore`/`ReloadAfter`, `STOP`, and
//! `BitBudget` semantics.

#[path = "dag_split_graph.rs"]
mod dag_split_graph;
#[path = "dag_split_stop.rs"]
mod dag_split_stop;

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::mazurkiewicz::{build_region_from_items, slide_ops_mazurkiewicz};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use self::dag_split_graph::{
    analyze_dag_plan, AtomicUnit, PlannedStageKind, TimerFeed, UnitInfo, MAX_DAG_WIDTH,
};
use self::dag_split_stop::{resolve_peeled_stop, PeeledClock};
use crate::hierarchy::{eval_call_fast, eval_region_with_pool, DriverBuilder};
use crate::literal::check_state_budget;
use crate::pool::hier_aux::DISPATCH_NO_DAG_SPLIT;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

enum StageKind<'a> {
    Call {
        counter: Option<u32>,
        child: &'a Arc<RegionIr>,
        acc: usize,
    },
    SourceScc {
        region: Arc<RegionIr>,
        init: Vec<Nat>,
    },
}

struct PeeledStage<'a> {
    kind: StageKind<'a>,
    depth: u8,
    need_tm1: bool,
    l2p: Vec<u32>,
    wo: SmallVec<[usize; 4]>,
    feeds: SmallVec<[TimerFeed; 2]>,
    feeders: SmallVec<[(usize, usize, bool); 4]>,
}

impl PeeledStage<'_> {
    fn zeroed_init(&self, initial: &[Nat]) -> Vec<Nat> {
        match &self.kind {
            StageKind::Call { .. } => build_sub_in(&self.l2p, initial, &self.wo, &self.feeds),
            StageKind::SourceScc { init, .. } => init.clone(),
        }
    }
}

#[inline]
fn zero_found(initial: &[Nat]) -> EvalResult {
    EvalResult {
        values: initial.to_vec(),
        steps: Nat::ZERO,
        first_zero: StopResult::Found(Nat::ZERO),
        terminated: true,
    }
}

fn eval_drv(
    pool: &mut Pool,
    drv: &RegionIr,
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    has_shadow: bool,
) -> Result<Option<EvalResult>, EvalError> {
    match eval_region_with_pool(pool, drv, init, steps, sv) {
        Ok(r) => Ok(Some(r)),
        Err(EvalError::Budget(_)) if has_shadow => Ok(None),
        Err(e) => Err(e),
    }
}

fn remap_op_wo(op: &CompactOp, b: &mut DriverBuilder, init: &[Nat], wo: u128) -> CompactOp {
    let mut ms = |sl: &[u32], allow_wo: bool| {
        let mut v: SmallVec<[u32; 2]> = sl
            .iter()
            .map(|&x| b.intern(x, init, allow_wo && ((wo >> x) & 1) != 0))
            .collect();
        if v.len() == 2 && v[0] > v[1] {
            v.swap(0, 1);
        }
        v
    };
    let (s, g, t) = (
        ms(op.src_slice(), false),
        ms(op.guard_slice(), false),
        ms(op.target_slice(), true),
    );
    CompactOp::from_slices(&s, &g, &t)
}

fn push_drv_op(
    has_calls: bool,
    items: &mut Vec<RegionItem>,
    flat: &mut Vec<CompactOp>,
    op: CompactOp,
) {
    if !has_calls {
        flat.push(op);
    } else if let Some(RegionItem::FlatBlock(prev)) = items.last_mut() {
        prev.push(op);
    } else {
        items.push(RegionItem::FlatBlock(vec![op]));
    }
}

fn build_sub_in(l2p: &[u32], initial: &[Nat], wo: &[usize], feeds: &[TimerFeed]) -> Vec<Nat> {
    let mut sub: Vec<Nat> = l2p.iter().map(|&pv| initial[pv as usize].clone()).collect();
    wo.iter().for_each(|&li| sub[li] = Nat::ZERO);
    feeds.iter().for_each(|f| sub[f.lvar] = Nat::ZERO);
    sub
}

fn scatter_child(
    out: &mut [Nat],
    l2p: &[u32],
    wo: &[usize],
    feeds: &[TimerFeed],
    vals: &[Nat],
    add_only: bool,
) {
    for (li, &pv) in l2p.iter().enumerate() {
        if feeds.iter().any(|f| f.lvar == li) {
            continue;
        }
        if wo.contains(&li) {
            out[pv as usize].add_assign_owned(&vals[li]);
        } else if !add_only {
            out[pv as usize] = vals[li].clone();
        }
    }
}

#[inline]
fn all_call_guards_nonzero(region: &RegionIr, initial: &[Nat]) -> bool {
    region.items.iter().all(|it| match it {
        RegionItem::CallNode { guard: Some(g), .. } => !initial[*g as usize].is_zero(),
        _ => true,
    })
}

fn build_source_scc_region(
    reg: &RegionIr,
    units: &[usize],
    infos: &[UnitInfo<'_>],
    initial: &[Nat],
    zero_mask: u128,
) -> Option<(Arc<RegionIr>, Vec<Nat>, Vec<u32>)> {
    let mut b = DriverBuilder::new(reg.width);
    let mut items: Vec<RegionItem> = Vec::new();
    let mut flat: Vec<CompactOp> = Vec::new();
    let has_calls = units
        .iter()
        .any(|&u| matches!(infos[u].unit, AtomicUnit::Call { .. }));
    for &u in units {
        match &infos[u].unit {
            AtomicUnit::Op(op) => {
                let mapped = remap_op_wo(op, &mut b, initial, zero_mask);
                push_drv_op(has_calls, &mut items, &mut flat, mapped);
            }
            AtomicUnit::Call {
                timer,
                guard,
                counter,
                child,
                l2p,
            } => {
                let tv = b.intern(*timer, initial, false);
                let gv = guard.map(|g| b.intern(g, initial, false));
                let cv = counter.map(|c| b.intern(c, initial, ((zero_mask >> c) & 1) != 0));
                let nl2p = l2p
                    .iter()
                    .map(|&pv| b.intern(pv, initial, ((zero_mask >> pv) & 1) != 0))
                    .collect();
                items.push(RegionItem::CallNode {
                    timer: tv,
                    guard: gv,
                    counter: cv,
                    child: Arc::clone(child),
                    local_to_parent: nl2p,
                });
            }
        }
    }
    let c_width = b.slot_to_parent.len();
    if c_width == 0 {
        return None;
    }
    let c_region = if has_calls {
        build_region_from_items(c_width, items)
    } else {
        region_from_flat_ops(flat, c_width)
    };
    if c_region.ir_hash == reg.ir_hash {
        return None;
    }
    let l2p: Vec<u32> = b.slot_to_parent.into_iter().map(Option::unwrap).collect();
    Some((c_region, b.init, l2p))
}

/// Evaluate `region` by Mazurkiewicz pre-sliding, Tarjan SCC decomposition over atomic units,
/// multi-stage (`D <= 8`) feed-forward timer/payment peeling, and Autonomous Source-SCC peeling.
pub fn try_eval_dag_split(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls
        || region.width == 0
        || region.width > MAX_DAG_WIDTH
        || steps.is_zero()
        || initial.len() != region.width
        || pool.has_flat_lower_plan(region.ir_hash)
        || crate::hierarchy::l2_alg_loops::has_l2_alg_plan(region)
        || stop_variable.is_some_and(|sv| sv >= region.width || initial[sv].is_zero())
    {
        return Ok(None);
    }
    let all_guards_nz = all_call_guards_nonzero(region, initial);
    if all_guards_nz && (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_DAG_SPLIT) != 0 {
        return Ok(None);
    }

    let slid = slide_ops_mazurkiewicz(region);
    let reg = slid.as_deref().unwrap_or(region);
    let Some(plan) = analyze_dag_plan(reg, Some(initial)) else {
        if all_guards_nz {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_DAG_SPLIT);
        }
        return Ok(None);
    };

    // For any stage with `depth >= 1`, bail `Ok(None)` if `stop_variable == Some(timer)`.
    for st in &plan.stages {
        if st.depth >= 1 {
            if let PlannedStageKind::Call { unit_idx } = st.kind {
                if let AtomicUnit::Call { timer, .. } = plan.infos[unit_idx].unit {
                    if stop_variable == Some(timer as usize) {
                        return Ok(None);
                    }
                }
            }
        }
    }

    let n = plan.infos.len();
    let global_wo = plan.global_wo;
    let drv_has_calls = (0..n).any(|u| {
        plan.unit_stage[u].is_none()
            && !plan.infos[u].dead
            && matches!(plan.infos[u].unit, AtomicUnit::Call { .. })
    });
    let (mut b, mut drv_items, mut drv_flat) =
        (DriverBuilder::new(reg.width), Vec::new(), Vec::new());
    let mut var_users = vec![0u16; reg.width];
    for info in plan.infos.iter().filter(|i| !i.dead) {
        let mut m = info.full[0] | info.full[2];
        while m != 0 {
            var_users[m.trailing_zeros() as usize] += 1;
            m &= m - 1;
        }
    }

    let mut acc_slots = vec![0usize; n];
    for (u, info) in plan.infos.iter().enumerate() {
        if info.dead {
            continue;
        }
        if let Some(s_idx) = plan.unit_stage[u] {
            match plan.stages[s_idx].kind {
                PlannedStageKind::SourceScc { .. } => continue,
                PlannedStageKind::Call { .. } => {
                    let AtomicUnit::Call { timer, counter, .. } = info.unit else {
                        unreachable!()
                    };
                    let ts = b.intern(timer, initial, false);
                    let mut tgts: SmallVec<[u32; 2]> = SmallVec::new();
                    let acc = if let Some(cv) = counter {
                        if plan.stages[s_idx].depth == 0
                            && var_users[cv as usize] == 1
                            && stop_variable != Some(cv as usize)
                        {
                            let cs = b.intern(cv, initial, true);
                            tgts.push(cs);
                            cs as usize
                        } else {
                            let cs = b.intern(cv, initial, ((global_wo >> cv) & 1) != 0);
                            let sh = b.alloc_shadow();
                            tgts.extend([cs, sh]);
                            sh as usize
                        }
                    } else {
                        let sh = b.alloc_shadow();
                        tgts.push(sh);
                        sh as usize
                    };
                    if tgts.len() == 2 && tgts[0] > tgts[1] {
                        tgts.swap(0, 1);
                    }
                    acc_slots[u] = acc;
                    push_drv_op(
                        drv_has_calls,
                        &mut drv_items,
                        &mut drv_flat,
                        CompactOp::from_slices(&[ts], &[], &tgts),
                    );
                }
            }
        } else {
            match &info.unit {
                AtomicUnit::Op(op) => {
                    let mapped = remap_op_wo(op, &mut b, initial, global_wo);
                    push_drv_op(drv_has_calls, &mut drv_items, &mut drv_flat, mapped);
                }
                AtomicUnit::Call {
                    timer,
                    guard,
                    counter,
                    child,
                    l2p,
                } => {
                    let tv = b.intern(*timer, initial, false);
                    let gv = guard.map(|g| b.intern(g, initial, false));
                    let cv = counter.map(|c| b.intern(c, initial, ((global_wo >> c) & 1) != 0));
                    let nl2p = l2p
                        .iter()
                        .map(|&pv| b.intern(pv, initial, ((global_wo >> pv) & 1) != 0))
                        .collect();
                    drv_items.push(RegionItem::CallNode {
                        timer: tv,
                        guard: gv,
                        counter: cv,
                        child: Arc::clone(child),
                        local_to_parent: nl2p,
                    });
                }
            }
        }
    }

    let drv_width = b.slot_to_parent.len();
    let drv_info = if drv_width > 0 {
        let has_shadow = drv_width > b.slot_to_parent.iter().filter(|s| s.is_some()).count();
        let drv_region = if drv_has_calls {
            build_region_from_items(drv_width, drv_items)
        } else {
            region_from_flat_ops(drv_flat, drv_width)
        };
        if drv_region.ir_hash == region.ir_hash {
            return Ok(None);
        }
        Some((drv_region, b.init, has_shadow))
    } else {
        None
    };

    if drv_info.is_none() && plan.stages.is_empty() {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }

    // Materialize `PeeledStage`s in topological order.
    let mut stages: Vec<PeeledStage<'_>> = Vec::with_capacity(plan.stages.len());
    for ps in &plan.stages {
        match &ps.kind {
            PlannedStageKind::Call { unit_idx } => {
                let AtomicUnit::Call {
                    counter,
                    child,
                    l2p,
                    ..
                } = &plan.infos[*unit_idx].unit
                else {
                    unreachable!()
                };
                stages.push(PeeledStage {
                    kind: StageKind::Call {
                        counter: *counter,
                        child,
                        acc: acc_slots[*unit_idx],
                    },
                    depth: ps.depth,
                    need_tm1: ps.need_tm1,
                    l2p: l2p.to_vec(),
                    wo: SmallVec::new(),
                    feeds: SmallVec::new(),
                    feeders: SmallVec::new(),
                });
            }
            PlannedStageKind::SourceScc {
                units,
                bridge_feeds,
            } => {
                let mut zero_mask = global_wo;
                for &(tv, _, _) in bridge_feeds {
                    zero_mask |= 1u128 << tv;
                }
                let Some((c_region, c_init, l2p)) =
                    build_source_scc_region(reg, units, &plan.infos, initial, zero_mask)
                else {
                    return Ok(None);
                };
                if c_region.ir_hash == region.ir_hash {
                    return Ok(None);
                }
                stages.push(PeeledStage {
                    kind: StageKind::SourceScc {
                        region: c_region,
                        init: c_init,
                    },
                    depth: ps.depth,
                    need_tm1: ps.need_tm1,
                    l2p,
                    wo: SmallVec::new(),
                    feeds: SmallVec::new(),
                    feeders: SmallVec::new(),
                });
            }
        }
    }

    // Wire `feeds`, `feeders`, and `wo` local indices across all stages.
    for (dst_s, ps) in plan.stages.iter().enumerate() {
        for &(src_s, timer, ra) in &ps.feeders {
            let Some(src_lvar) = stages[src_s].l2p.iter().position(|&pv| pv == timer) else {
                return Ok(None);
            };
            stages[src_s].feeds.push(TimerFeed {
                dst_stage: dst_s,
                lvar: src_lvar,
                timer,
                reload_after: ra,
            });
            stages[dst_s].feeders.push((src_s, src_lvar, ra));
        }
    }
    for (si, st) in stages.iter_mut().enumerate() {
        let body_wo = match plan.stages[si].kind {
            PlannedStageKind::Call { unit_idx } => plan.infos[unit_idx].body_wo,
            PlannedStageKind::SourceScc { .. } => 0,
        };
        for (li, &pv) in st.l2p.iter().enumerate() {
            if st.feeds.iter().any(|f| f.lvar == li) {
                continue;
            }
            if (((global_wo | body_wo) >> pv) & 1) != 0 {
                st.wo.push(li);
            }
        }
    }

    let budget: BitBudget = pool.config().bit_budget;
    let (mut actual_steps, mut terminated, mut cached_drv) = (steps.clone(), false, None);
    let mut first_zero =
        stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(steps.clone()));

    if let Some(sv) = stop_variable {
        let sv_bit = 1u128 << sv;
        let find_stage = stages.iter().enumerate().find_map(|(i, s)| {
            s.l2p
                .iter()
                .position(|&pv| pv as usize == sv)
                .map(|l| (i, l))
        });
        if ((plan.all_w & sv_bit) == 0)
            || ((plan.all_c & sv_bit) == 0)
            || ((global_wo & sv_bit) != 0)
        {
            first_zero = StopResult::Never;
        } else if let Some((s_idx, lsv)) = find_stage {
            match &stages[s_idx].kind {
                StageKind::SourceScc {
                    region: c_reg,
                    init: c_init,
                } => {
                    let res = match eval_region_with_pool(pool, c_reg, c_init, steps, Some(lsv)) {
                        Ok(r) => r,
                        Err(EvalError::Budget(_)) => return Ok(None),
                        Err(e) => return Err(e),
                    };
                    (actual_steps, first_zero, terminated) =
                        (res.steps.clone(), res.first_zero.clone(), res.terminated);
                    if actual_steps.is_zero() {
                        return Ok(Some(zero_found(initial)));
                    }
                }
                StageKind::Call { child, .. } => {
                    if let Some((drv_reg, _, _)) = &drv_info {
                        if drv_has_calls
                            && drv_reg.has_guards
                            && steps.to_u64().is_none_or(|t| t > 64)
                        {
                            return Ok(None);
                        }
                    }
                    let st = &stages[s_idx];
                    let sub_in = build_sub_in(&st.l2p, initial, &st.wo, &st.feeds);
                    let clk = PeeledClock {
                        drv: drv_info
                            .as_ref()
                            .map(|(r, i, _)| (r.as_ref(), i.as_slice())),
                        initial,
                        stages: &stages,
                        target: s_idx,
                    };
                    let Some(sr) = resolve_peeled_stop(pool, child, &sub_in, lsv, steps, &clk)?
                    else {
                        return Ok(None);
                    };
                    if let StopResult::Found(ref t) = sr {
                        (actual_steps, terminated) = (t.clone(), true);
                    }
                    first_zero = sr;
                    if actual_steps.is_zero() {
                        return Ok(Some(zero_found(initial)));
                    }
                }
            }
        } else if let Some(dsv) = b.p2l[sv] {
            let Some((drv_reg, drv_init, has_shadow)) = &drv_info else {
                return Ok(None);
            };
            let Some(drv) = eval_drv(
                pool,
                drv_reg,
                drv_init,
                steps,
                Some(dsv as usize),
                *has_shadow,
            )?
            else {
                return Ok(None);
            };
            (actual_steps, first_zero, terminated) =
                (drv.steps.clone(), drv.first_zero.clone(), drv.terminated);
            if actual_steps.is_zero() {
                return Ok(Some(zero_found(initial)));
            }
            cached_drv = Some(drv);
        } else {
            return Ok(None);
        }
    }

    let drv_res = if let Some(r) = cached_drv {
        Some(r)
    } else if let Some((drv_reg, drv_init, has_shadow)) = &drv_info {
        let Some(r) = eval_drv(pool, drv_reg, drv_init, &actual_steps, None, *has_shadow)? else {
            return Ok(None);
        };
        Some(r)
    } else {
        None
    };

    let mut out = initial.to_vec();
    if let Some(ref dr) = drv_res {
        for (slot, &parent_opt) in b.slot_to_parent.iter().enumerate() {
            if let Some(pv) = parent_opt {
                if b.reused_counter_slots[slot] {
                    out[pv as usize].add_assign_owned(&dr.values[slot]);
                } else {
                    out[pv as usize] = dr.values[slot].clone();
                }
            }
        }
    }

    let any_tm1 = stages.iter().any(|s| s.need_tm1);
    let tm1 = actual_steps.sub_u64_checked(1).unwrap_or(Nat::ZERO);
    let drv_tm1 = if any_tm1 && !tm1.is_zero() {
        if let Some((drv_reg, drv_init, has_shadow)) = &drv_info {
            let Some(r) = eval_drv(pool, drv_reg, drv_init, &tm1, None, *has_shadow)? else {
                return Ok(None);
            };
            Some(r.values)
        } else {
            None
        }
    } else {
        None
    };

    // Pass 1 (only when `any_tm1`): evaluate `need_tm1` stages at `T - 1` in topological order.
    let mut mid_vals: Vec<Option<Vec<Nat>>> = vec![None; stages.len()];
    let mut p_tm1_vec: Vec<Nat> = vec![Nat::ZERO; stages.len()];
    if any_tm1 {
        let mut extra_tm1 = vec![Nat::ZERO; stages.len()];
        for (si, st) in stages.iter().enumerate() {
            if !st.need_tm1 {
                continue;
            }
            let mid = if tm1.is_zero() {
                st.zeroed_init(initial)
            } else {
                match &st.kind {
                    StageKind::SourceScc {
                        region: c_reg,
                        init: c_init,
                    } => match eval_region_with_pool(pool, c_reg, c_init, &tm1, None) {
                        Ok(r) => r.values,
                        Err(EvalError::Budget(_)) => return Ok(None),
                        Err(e) => return Err(e),
                    },
                    StageKind::Call { child, acc, .. } => {
                        let mut p = drv_tm1.as_ref().map_or(Nat::ZERO, |v| v[*acc].clone());
                        p.add_assign_owned(&extra_tm1[si]);
                        p_tm1_vec[si] = p.clone();
                        let sub_in = build_sub_in(&st.l2p, initial, &st.wo, &st.feeds);
                        if p.is_zero() {
                            sub_in
                        } else {
                            match eval_call_fast(pool, child, &sub_in, &p, None) {
                                Ok(r) => r.values,
                                Err(EvalError::Budget(_)) => return Ok(None),
                                Err(e) => return Err(e),
                            }
                        }
                    }
                }
            };
            for f in &st.feeds {
                if !f.reload_after {
                    extra_tm1[f.dst_stage].add_assign_owned(&mid[f.lvar]);
                }
            }
            mid_vals[si] = Some(mid);
        }
    }

    // Pass 2: evaluate all stages at `T` in topological order.
    let mut s_extra = vec![Nat::ZERO; stages.len()];
    for (si, st) in stages.iter().enumerate() {
        let is_non_leaf = !st.feeds.is_empty();
        if st.need_tm1 {
            let mid = mid_vals[si].take().unwrap();
            let mut tail_in = mid.clone();
            st.wo.iter().for_each(|&li| tail_in[li] = Nat::ZERO);
            st.feeds.iter().for_each(|f| tail_in[f.lvar] = Nat::ZERO);
            let fin = match &st.kind {
                StageKind::SourceScc { region: c_reg, .. } => {
                    match eval_region_with_pool(pool, c_reg, &tail_in, &Nat::ONE, None) {
                        Ok(r) => r.values,
                        Err(EvalError::Budget(_)) if is_non_leaf => return Ok(None),
                        Err(e) => return Err(e),
                    }
                }
                StageKind::Call {
                    counter,
                    child,
                    acc,
                    ..
                } => {
                    let mut p_tot = drv_res
                        .as_ref()
                        .map_or(Nat::ZERO, |r| r.values[*acc].clone());
                    p_tot.add_assign_owned(&s_extra[si]);
                    if st.depth >= 1 {
                        if let Some(cv) = *counter {
                            out[cv as usize].add_assign_owned(&s_extra[si]);
                        }
                    }
                    let p_tail = p_tot.sub_checked(&p_tm1_vec[si]).unwrap();
                    if p_tail.is_zero() {
                        tail_in
                    } else {
                        match eval_call_fast(pool, child, &tail_in, &p_tail, None) {
                            Ok(r) => r.values,
                            Err(EvalError::Budget(_)) if is_non_leaf => return Ok(None),
                            Err(e) => return Err(e),
                        }
                    }
                }
            };
            for f in &st.feeds {
                s_extra[f.dst_stage].add_assign_owned(&mid[f.lvar]);
                if f.reload_after {
                    out[f.timer as usize].add_assign_owned(&fin[f.lvar]);
                } else {
                    s_extra[f.dst_stage].add_assign_owned(&fin[f.lvar]);
                }
            }
            scatter_child(&mut out, &st.l2p, &st.wo, &st.feeds, &mid, true);
            scatter_child(&mut out, &st.l2p, &st.wo, &st.feeds, &fin, false);
        } else {
            let fin = match &st.kind {
                StageKind::SourceScc {
                    region: c_reg,
                    init: c_init,
                } => match eval_region_with_pool(pool, c_reg, c_init, &actual_steps, None) {
                    Ok(r) => r.values,
                    Err(EvalError::Budget(_)) if is_non_leaf => return Ok(None),
                    Err(e) => return Err(e),
                },
                StageKind::Call {
                    counter,
                    child,
                    acc,
                    ..
                } => {
                    let mut p_tot = drv_res
                        .as_ref()
                        .map_or(Nat::ZERO, |r| r.values[*acc].clone());
                    p_tot.add_assign_owned(&s_extra[si]);
                    if st.depth >= 1 {
                        if let Some(cv) = *counter {
                            out[cv as usize].add_assign_owned(&s_extra[si]);
                        }
                    }
                    if p_tot.is_zero() {
                        continue;
                    }
                    let sub_in = build_sub_in(&st.l2p, initial, &st.wo, &st.feeds);
                    match eval_call_fast(pool, child, &sub_in, &p_tot, None) {
                        Ok(r) => r.values,
                        Err(EvalError::Budget(_)) if is_non_leaf => return Ok(None),
                        Err(e) => return Err(e),
                    }
                }
            };
            for f in &st.feeds {
                s_extra[f.dst_stage].add_assign_owned(&fin[f.lvar]);
            }
            scatter_child(&mut out, &st.l2p, &st.wo, &st.feeds, &fin, false);
        }
    }

    check_state_budget(&out, &budget)?;
    Ok(Some(EvalResult {
        values: out,
        steps: actual_steps,
        first_zero,
        terminated,
    }))
}

/// Strictly static, zero-simulation `O(ops)` predicate checking whether `region` admits
/// multi-stage feed-forward DAG SCC or Autonomous Source-SCC peeling via [`try_eval_dag_split`].
#[must_use]
pub fn is_dag_split_region(ir: &RegionIr) -> bool {
    if !ir.has_calls
        || ir.width == 0
        || ir.width > MAX_DAG_WIDTH
        || crate::hierarchy::l2_alg_loops::has_l2_alg_plan(ir)
    {
        return false;
    }
    let slid = slide_ops_mazurkiewicz(ir);
    let reg = slid.as_deref().unwrap_or(ir);
    analyze_dag_plan(reg, None).is_some()
}
