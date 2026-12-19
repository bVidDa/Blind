use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::{smallvec, SmallVec};

use crate::d0::NatMatrix;
use crate::hierarchy::clocks::{resolve_autonomous_child_stop, ClockQuery};
use crate::hierarchy::lift::{collect_item_vars, compute_written_vars, has_no_duplicates};
use crate::hierarchy::macro_lower::certify_flat_callee_bound;
use crate::hierarchy::{
    eval_call_fast, eval_region_with_pool, region_to_nodes_intern, remap_sorted_op,
    step_region_with_pool, DriverBuilder,
};
use crate::literal::check_state_budget;
use crate::pool::hier_aux::{DISPATCH_NO_FINITE_PREFIX_FAST, DISPATCH_NO_PARTIAL_AUTO};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_IDEM_K: usize = 6;
const MAX_IDEM_D0_WIDTH: usize = 24;
const MAX_PREFIX_STEPS: u64 = 16;

/// Certified Simon idempotent (`f^{k+1} = f^k`) summary for a callee region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdempotentCert {
    pub k: usize,
    pub full: bool,
}

#[inline]
fn res_found(values: Vec<Nat>, steps: Nat) -> EvalResult {
    EvalResult {
        values,
        steps: steps.clone(),
        first_zero: StopResult::Found(steps),
        terminated: true,
    }
}

#[inline]
fn res_never(values: Vec<Nat>, steps: Nat) -> EvalResult {
    EvalResult {
        values,
        steps,
        first_zero: StopResult::Never,
        terminated: false,
    }
}

/// Certify statically whether `child` is Simon-idempotent (`e^2 = e` or eventually idempotent
/// `f^{k+1} = f^k` for `k <= 6`) across all inputs in `N^W`.
#[must_use]
pub fn certify_idempotent_call(
    child: &RegionIr,
    guard_local: Option<usize>,
) -> Option<IdempotentCert> {
    let Some(ops) = child.flat_ops() else {
        let cert = crate::hierarchy::region_summary::certify_tree_idempotent_static(child)?;
        let full = guard_local.is_none_or(|gl| !child.ports.consumes().contains(&(gl as u32)));
        return Some(IdempotentCert { k: cert.k, full });
    };
    if let Some((_, mb)) =
        certify_flat_callee_bound(ops, child.width, guard_local.map(|g| g as u32))
    {
        return Some(IdempotentCert {
            k: mb.passes,
            full: mb.full,
        });
    }
    if child.has_deltas || child.has_guards || child.width == 0 || child.width > MAX_IDEM_D0_WIDTH {
        return None;
    }
    let budget = BitBudget {
        max_value_bits: Some(256),
        ..BitBudget::default()
    };
    let m = NatMatrix::from_d0_ops(ops, child.width);
    if m.is_identity() {
        return Some(IdempotentCert { k: 0, full: true });
    }
    let mut prev = m.clone();
    for k in 1..=MAX_IDEM_K {
        let Ok(next) = prev.mul_mat(&m, &budget) else {
            break;
        };
        if next == prev {
            let full = guard_local
                .is_none_or(|gl| !ops.iter().any(|op| op.src_slice().contains(&(gl as u32))));
            return Some(IdempotentCert { k, full });
        }
        prev = next;
    }
    None
}

/// Evaluate a `CallNode` child in `O(1)` passes whenever statically Simon-idempotent
/// (`f^{k+1} = f^k`).
pub fn try_eval_idempotent_call(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    passes: &Nat,
    guard_local: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if passes.to_u64().is_some_and(|t| t <= 2) {
        return Ok(None);
    }
    let Some(cert) = certify_idempotent_call(child, guard_local) else {
        return Ok(None);
    };
    if guard_local.is_some_and(|gl| sub_in[gl].is_zero()) {
        return Ok(Some(res_found(sub_in.to_vec(), Nat::ZERO)));
    }
    let (budget, mut st) = (pool.config().bit_budget, sub_in.to_vec());
    let limit = cert.k as u64;
    let cap = limit.min(passes.to_u64().unwrap_or(limit));
    for t in 1..=cap {
        step_region_with_pool(pool, child, &mut st)?;
        check_state_budget(&st, &budget)?;
        if guard_local.is_some_and(|gl| st[gl].is_zero()) {
            return Ok(Some(res_found(st, Nat::from_u64(t))));
        }
    }
    Ok(Some(res_never(st, passes.clone())))
}

/// Static predicate: `true` iff every `CallNode` in `region` has a Simon-idempotent callee.
#[must_use]
pub fn is_idempotent_call_region(region: &RegionIr) -> bool {
    let mut found = false;
    for item in &region.items {
        if let RegionItem::CallNode {
            guard,
            child,
            local_to_parent,
            ..
        } = item
        {
            found = true;
            let gl = guard.and_then(|g| local_to_parent.iter().position(|&p| p == g));
            if certify_idempotent_call(child, gl).is_none() {
                return false;
            }
        }
    }
    found
}

fn mark_prod_cons(
    region: &RegionIr,
    map: &dyn Fn(u32) -> u32,
    prod: &mut [bool],
    cons: &mut [bool],
) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    op.src_slice()
                        .iter()
                        .for_each(|&s| cons[map(s) as usize] = true);
                    op.target_slice()
                        .iter()
                        .for_each(|&t| prod[map(t) as usize] = true);
                }
            }
            RegionItem::CallNode {
                timer,
                counter,
                child,
                local_to_parent,
                ..
            } => {
                cons[map(*timer) as usize] = true;
                if let Some(cv) = *counter {
                    prod[map(cv) as usize] = true;
                }
                mark_prod_cons(child, &|lv| map(local_to_parent[lv as usize]), prod, cons);
            }
        }
    }
}

/// Static predicate: `true` iff `region` has at least one `CallNode` extractable by partial
/// autonomous peeling (allowing shared `write_only` sinks and non-consumed guards).
#[must_use]
pub fn is_partial_auto_extractable(region: &RegionIr) -> bool {
    if !region.has_calls {
        return false;
    }
    let (w, n) = (region.width, region.items.len());
    let written = compute_written_vars(region);
    let mut is_wo = vec![false; w];
    region
        .ports
        .write_only()
        .for_each(|v| is_wo[v as usize] = true);
    let (mut prod, mut cons) = (vec![false; w], vec![false; w]);
    mark_prod_cons(region, &|v| v, &mut prod, &mut cons);
    let ivs: Vec<_> = region
        .items
        .iter()
        .map(|it| collect_item_vars(it, w))
        .collect();
    region.items.iter().enumerate().any(|(idx, item)| {
        let RegionItem::CallNode {
            timer,
            guard,
            counter,
            local_to_parent: l2p,
            ..
        } = item
        else {
            return false;
        };
        guard.is_none_or(|g| !cons[g as usize])
            && !l2p.contains(timer)
            && counter.is_none_or(|c| !l2p.contains(&c) && c != *timer)
            && has_no_duplicates(l2p)
            && l2p.iter().all(|&pv| {
                !written[pv as usize]
                    || is_wo[pv as usize]
                    || (0..n).all(|j| j == idx || !ivs[j][pv as usize])
            })
    })
}

#[derive(Clone, Debug)]
struct PeeledMeta {
    item_idx: usize,
    acc: usize,
    additive: SmallVec<[usize; 4]>,
}

#[derive(Clone, Debug)]
struct CompiledPartialAuto {
    drv_ir: Option<Arc<RegionIr>>,
    drv_ord: Option<Vec<u32>>,
    lsv: Option<usize>,
    slot_to_parent: Vec<Option<u32>>,
    reused_counter_slots: Vec<bool>,
    any_sh: bool,
    stop_in: Option<(usize, usize)>,
    peeled: Vec<PeeledMeta>,
}

type PartialAutoKey = (u64, u64, Option<usize>);

/// RAM-only cached static analysis and compiled `PartialAutoPlan` variants per `IrHash`.
#[derive(Clone, Debug)]
pub(crate) struct PartialAutoCacheEntry {
    written: Vec<bool>,
    is_wo: Vec<bool>,
    has_prod: Vec<bool>,
    has_cons: Vec<bool>,
    ivs: Vec<Vec<bool>>,
    has_unrefilled_timer: bool,
    variants: SmallVec<[(PartialAutoKey, Option<CompiledPartialAuto>); 4]>,
}

impl PartialAutoCacheEntry {
    fn build(region: &RegionIr) -> Self {
        let w = region.width;
        let written = compute_written_vars(region);
        let mut is_wo = vec![false; w];
        region
            .ports
            .write_only()
            .for_each(|v| is_wo[v as usize] = true);
        let (mut has_prod, mut has_cons) = (vec![false; w], vec![false; w]);
        mark_prod_cons(region, &|v| v, &mut has_prod, &mut has_cons);
        let ivs = region
            .items
            .iter()
            .map(|it| collect_item_vars(it, w))
            .collect();
        let has_unrefilled_timer = region.items.iter().any(
            |it| matches!(it, RegionItem::CallNode { timer, .. } if !has_prod[*timer as usize]),
        );
        Self {
            written,
            is_wo,
            has_prod,
            has_cons,
            ivs,
            has_unrefilled_timer,
            variants: SmallVec::new(),
        }
    }
}

fn push_drv_op(
    rem_calls: bool,
    tn: &mut Vec<Node>,
    fo: &mut Vec<CompactOp>,
    s: &[u32],
    g: &[u32],
    mut t: SmallVec<[u32; 2]>,
) {
    if rem_calls {
        tn.push(Node::Ordinary(Row::new(s, g, t)));
    } else {
        if t.len() == 2 && t[0] > t[1] {
            t.swap(0, 1);
        }
        fo.push(CompactOp::from_slices(s, g, &t));
    }
}

fn compile_partial_auto_plan(
    region: &RegionIr,
    st: &PartialAutoCacheEntry,
    dead: &[bool],
    g_true: &[bool],
    stop_variable: Option<usize>,
) -> Option<CompiledPartialAuto> {
    let (w, n) = (region.width, region.items.len());
    let zeros = vec![Nat::ZERO; w];
    let mut peel = vec![false; n];
    let excl = |idx: usize, v: u32| (0..n).all(|j| j == idx || dead[j] || !st.ivs[j][v as usize]);
    let (mut any_peel, mut any_dead, mut rem_calls) = (false, false, false);
    let mut stop_in: Option<(usize, usize)> = None;
    for (idx, item) in region.items.iter().enumerate() {
        let RegionItem::CallNode {
            timer,
            guard,
            counter,
            local_to_parent: l2p,
            ..
        } = item
        else {
            continue;
        };
        if dead[idx] {
            any_dead = true;
            continue;
        }
        let svp = stop_variable
            .filter(|&sv| !st.is_wo[sv])
            .and_then(|sv| l2p.iter().position(|&p| p == sv as u32));
        let ok = (guard.is_none() || g_true[idx])
            && !l2p.contains(timer)
            && counter.is_none_or(|c| !l2p.contains(&c) && c != *timer)
            && has_no_duplicates(l2p)
            && l2p
                .iter()
                .all(|&pv| !st.written[pv as usize] || st.is_wo[pv as usize] || excl(idx, pv));
        if ok && (svp.is_none() || stop_in.is_none()) {
            if let Some(csv) = svp {
                stop_in = Some((idx, csv));
            }
            (peel[idx], any_peel) = (true, true);
        } else {
            rem_calls = true;
        }
    }
    if !any_peel && !any_dead {
        return None;
    }
    let (mut b, mut peeled) = (DriverBuilder::new(w), Vec::new());
    let (mut any_sh, mut fops, mut tnodes) = (false, Vec::new(), Vec::new());
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let m = remap_sorted_op(op, &mut b, &zeros);
                    push_drv_op(
                        rem_calls,
                        &mut tnodes,
                        &mut fops,
                        m.src_slice(),
                        m.guard_slice(),
                        m.target_slice().into(),
                    );
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } if !dead[idx] => {
                if peel[idx] {
                    let ts = b.intern(*timer, &zeros, false);
                    let (tgts, acc): (SmallVec<[u32; 2]>, usize) = if let Some(cv) = *counter {
                        if excl(idx, cv) && stop_variable != Some(cv as usize) {
                            let cs = b.intern(cv, &zeros, true);
                            (smallvec![cs], cs as usize)
                        } else {
                            any_sh = true;
                            let (cs, sh) = (b.intern(cv, &zeros, false), b.alloc_shadow());
                            (smallvec![cs, sh], sh as usize)
                        }
                    } else {
                        any_sh = true;
                        let sh = b.alloc_shadow();
                        (smallvec![sh], sh as usize)
                    };
                    push_drv_op(rem_calls, &mut tnodes, &mut fops, &[ts], &[], tgts);
                    if let Some((_, csv)) = stop_in.filter(|&(si, _)| si == idx) {
                        stop_in = Some((peeled.len(), csv));
                    }
                    let additive = l2p
                        .iter()
                        .enumerate()
                        .filter_map(|(li, &pv)| {
                            (st.is_wo[pv as usize] && !excl(idx, pv)).then_some(li)
                        })
                        .collect();
                    peeled.push(PeeledMeta {
                        item_idx: idx,
                        acc,
                        additive,
                    });
                } else {
                    let tv = b.intern(*timer, &zeros, false);
                    let mut oi = |o: Option<u32>| -> SmallVec<[u32; 2]> {
                        o.map(|x| b.intern(x, &zeros, false)).into_iter().collect()
                    };
                    let (gv, cv) = (oi(guard.filter(|_| !g_true[idx])), oi(*counter));
                    let body = region_to_nodes_intern(child, &mut |lv| {
                        b.intern(l2p[lv as usize], &zeros, false)
                    });
                    tnodes.push(Node::Call {
                        header: Row::new(smallvec![tv], gv, cv),
                        body,
                    });
                }
            }
            RegionItem::CallNode { .. } => {}
        }
    }
    if !rem_calls && fops.is_empty() && peeled.is_empty() {
        return Some(CompiledPartialAuto {
            drv_ir: None,
            drv_ord: None,
            lsv: None,
            slot_to_parent: Vec::new(),
            reused_counter_slots: Vec::new(),
            any_sh: false,
            stop_in: None,
            peeled: Vec::new(),
        });
    }
    let sv_non_wo = stop_in
        .is_none()
        .then(|| stop_variable.filter(|&sv| !st.is_wo[sv]))
        .flatten();
    let (drv_ir, lsv, drv_ord) = if rem_calls {
        let ir = lower_tree(&tnodes).ok()?;
        let mut ord = Vec::with_capacity(ir.width);
        crate::hierarchy::stop::collect_node_order(
            &tnodes,
            &Default::default(),
            &mut Default::default(),
            &mut ord,
        );
        if ir.width != b.slot_to_parent.len() || ord.len() != ir.width {
            return None;
        }
        let lsv = sv_non_wo
            .and_then(|sv| b.p2l[sv])
            .and_then(|bs| ord.iter().position(|&x| x == bs));
        (ir, lsv, Some(ord))
    } else {
        let lsv = sv_non_wo.map(|sv| b.intern(sv as u32, &zeros, false) as usize);
        (
            region_from_flat_ops(fops, b.slot_to_parent.len()),
            lsv,
            None,
        )
    };
    Some(CompiledPartialAuto {
        drv_ir: Some(drv_ir),
        drv_ord,
        lsv,
        slot_to_parent: b.slot_to_parent,
        reused_counter_slots: b.reused_counter_slots,
        any_sh,
        stop_in,
        peeled,
    })
}

/// Partial autonomous call extraction: peels autonomous `CallNode`s off mixed feedback components
/// even when sharing pure `write_only` sinks or carrying non-consumed monotonic guards.
pub fn try_eval_partial_autonomous(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls
        || steps.to_u64().is_some_and(|t| t < 8)
        || stop_variable.is_some_and(|sv| initial[sv].is_zero())
        || (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_PARTIAL_AUTO) != 0
    {
        return Ok(None);
    }
    let n = region.items.len();
    let (plan, never_partial) = pool.with_partial_auto_cache(
        region.ir_hash,
        || PartialAutoCacheEntry::build(region),
        |entry| {
            let (mut dead, mut g_true) = (vec![false; n], vec![false; n]);
            let (mut d_mask, mut g_mask) = (0u64, 0u64);
            let mut any_killable = false;
            for (idx, item) in region.items.iter().enumerate() {
                if let RegionItem::CallNode {
                    guard: Some(gv), ..
                } = item
                {
                    if !entry.has_prod[*gv as usize] {
                        any_killable = true;
                    }
                    let d = !entry.has_prod[*gv as usize] && initial[*gv as usize].is_zero();
                    let gt = !entry.has_cons[*gv as usize] && !initial[*gv as usize].is_zero();
                    (dead[idx], g_true[idx]) = (d, gt);
                    if idx < 64 {
                        if d {
                            d_mask |= 1u64 << idx;
                        }
                        if gt {
                            g_mask |= 1u64 << idx;
                        }
                    }
                }
            }
            let plan = if n <= 64 {
                let key = (d_mask, g_mask, stop_variable);
                if let Some((_, hit)) = entry.variants.iter().find(|(k, _)| *k == key) {
                    hit.clone()
                } else {
                    let built =
                        compile_partial_auto_plan(region, entry, &dead, &g_true, stop_variable);
                    if entry.variants.len() < 8 {
                        entry.variants.push((key, built.clone()));
                    }
                    built
                }
            } else {
                compile_partial_auto_plan(region, entry, &dead, &g_true, stop_variable)
            };
            let never = plan.is_none()
                && !any_killable
                && !region.items.iter().enumerate().any(|(idx, it)| {
                    matches!(
                        it,
                        RegionItem::CallNode {
                            timer,
                            guard,
                            counter,
                            local_to_parent: l2p,
                            ..
                        } if guard.is_none_or(|g| !entry.has_cons[g as usize])
                            && !l2p.contains(timer)
                            && counter.is_none_or(|c| !l2p.contains(&c) && c != *timer)
                            && has_no_duplicates(l2p)
                            && l2p.iter().all(|&pv| {
                                !entry.written[pv as usize]
                                    || entry.is_wo[pv as usize]
                                    || (0..n).all(|j| j == idx || !entry.ivs[j][pv as usize])
                            })
                    )
                });
            (plan, never)
        },
    );
    let Some(plan) = plan else {
        if never_partial {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_PARTIAL_AUTO);
        }
        return Ok(None);
    };
    let Some(drv_ir) = plan.drv_ir else {
        return Ok(Some(res_never(initial.to_vec(), steps.clone())));
    };
    let slot_val = |slot: usize| -> Nat {
        match plan.slot_to_parent[slot] {
            Some(pv) if !plan.reused_counter_slots[slot] => initial[pv as usize].clone(),
            _ => Nat::ZERO,
        }
    };
    let drv_init: Vec<Nat> = plan.drv_ord.as_ref().map_or_else(
        || (0..plan.slot_to_parent.len()).map(slot_val).collect(),
        |o| o.iter().map(|&s| slot_val(s as usize)).collect(),
    );
    let s2d = |bs: usize| {
        plan.drv_ord
            .as_ref()
            .map_or(bs, |o| o.iter().position(|&x| x as usize == bs).unwrap())
    };
    let get_call = |pm: &PeeledMeta| match &region.items[pm.item_idx] {
        RegionItem::CallNode {
            child,
            local_to_parent,
            ..
        } => (child.as_ref(), local_to_parent.as_slice()),
        _ => unreachable!(),
    };
    let sub = |pm: &PeeledMeta, l2p: &[u32]| -> Vec<Nat> {
        let mut v: Vec<Nat> = l2p.iter().map(|&pv| initial[pv as usize].clone()).collect();
        pm.additive.iter().for_each(|&li| v[li] = Nat::ZERO);
        v
    };
    let (eff, ov) = if let Some((pi, csv)) = plan.stop_in {
        let pm = &plan.peeled[pi];
        let (child, l2p) = get_call(pm);
        let clk = ClockQuery {
            driver_region: &drv_ir,
            driver_init: &drv_init,
            paid_slot: s2d(pm.acc),
        };
        match resolve_autonomous_child_stop(pool, &clk, child, &sub(pm, l2p), csv, steps)? {
            Some(StopResult::Found(t)) => (t.clone(), Some((StopResult::Found(t), true))),
            Some(StopResult::Never) => (steps.clone(), Some((StopResult::Never, false))),
            Some(StopResult::UpTo(h)) => (steps.clone(), Some((StopResult::UpTo(h), false))),
            None => return Ok(None),
        }
    } else {
        (steps.clone(), None)
    };
    let dr = match eval_region_with_pool(pool, &drv_ir, &drv_init, &eff, plan.lsv) {
        Ok(res) => res,
        Err(EvalError::Budget(_)) if plan.any_sh => return Ok(None),
        Err(e) => return Err(e),
    };
    let (budget, mut out) = (pool.config().bit_budget, initial.to_vec());
    for (di, val) in dr.values.iter().enumerate() {
        let slot = plan.drv_ord.as_ref().map_or(di, |o| o[di] as usize);
        if let Some(pv) = plan.slot_to_parent[slot] {
            if plan.reused_counter_slots[slot] {
                out[pv as usize].add_assign_owned(val);
                budget.check_value_bits(out[pv as usize].bit_len())?;
            } else {
                out[pv as usize] = val.clone();
            }
        }
    }
    for pm in &plan.peeled {
        let pay = &dr.values[s2d(pm.acc)];
        if pay.is_zero() {
            continue;
        }
        let (child, l2p) = get_call(pm);
        let cres = eval_call_fast(pool, child, &sub(pm, l2p), pay, None)?;
        for (li, &pv) in l2p.iter().enumerate() {
            if pm.additive.contains(&li) {
                out[pv as usize].add_assign_owned(&cres.values[li]);
                budget.check_value_bits(out[pv as usize].bit_len())?;
            } else {
                out[pv as usize] = cres.values[li].clone();
            }
        }
        check_state_budget(&out, &budget)?;
    }
    let (first_zero, terminated) = if let Some(x) = ov {
        x
    } else if stop_variable.is_some() && plan.lsv.is_none() {
        (StopResult::Never, false)
    } else if !dr.terminated && matches!(dr.first_zero, StopResult::Found(_)) {
        (StopResult::UpTo(dr.steps.clone()), false)
    } else {
        (dr.first_zero, dr.terminated)
    };
    Ok(Some(EvalResult {
        values: out,
        steps: dr.steps,
        first_zero,
        terminated,
    }))
}

#[inline]
fn op_live(op: &CompactOp, map: &[u32], reach: &[bool]) -> bool {
    op.src_slice()
        .iter()
        .chain(op.guard_slice())
        .all(|&v| reach[map[v as usize] as usize])
}

fn propagate_reach(region: &RegionIr, map: &[u32], reach: &mut [bool]) -> bool {
    let mut chg = false;
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op_live(op, map, reach) {
                        for &t in op.target_slice() {
                            chg |= !core::mem::replace(&mut reach[map[t as usize] as usize], true);
                        }
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } if reach[map[*timer as usize] as usize]
                && guard.is_none_or(|g| reach[map[g as usize] as usize]) =>
            {
                if let Some(c) = *counter {
                    chg |= !core::mem::replace(&mut reach[map[c as usize] as usize], true);
                }
                let sub: Vec<u32> = local_to_parent.iter().map(|&p| map[p as usize]).collect();
                chg |= propagate_reach(child, &sub, reach);
            }
            RegionItem::CallNode { .. } => {}
        }
    }
    chg
}

fn build_live_nodes(
    region: &RegionIr,
    map: &[u32],
    reach: &[bool],
    dropped: &mut usize,
) -> Vec<Node> {
    let mut nodes = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op_live(op, map, reach) {
                        let m = |sl: &[u32]| {
                            sl.iter()
                                .map(|&v| map[v as usize])
                                .collect::<SmallVec<[u32; 2]>>()
                        };
                        nodes.push(Node::Ordinary(Row::new(
                            m(op.src_slice()),
                            m(op.guard_slice()),
                            m(op.target_slice()),
                        )));
                    } else {
                        *dropped += 1;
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
                if !reach[map[*timer as usize] as usize]
                    || guard.is_some_and(|g| !reach[map[g as usize] as usize])
                {
                    *dropped += 1;
                    continue;
                }
                let sub: Vec<u32> = local_to_parent.iter().map(|&p| map[p as usize]).collect();
                let body = build_live_nodes(child, &sub, reach, dropped);
                let ov = |o: Option<u32>| -> SmallVec<[u32; 2]> {
                    o.map(|v| map[v as usize]).into_iter().collect()
                };
                let hdr = Row::new(smallvec![map[*timer as usize]], ov(*guard), ov(*counter));
                if body.is_empty() {
                    *dropped += 1;
                    nodes.push(Node::Ordinary(hdr));
                } else {
                    nodes.push(Node::Call { header: hdr, body });
                }
            }
        }
    }
    nodes
}

fn prune_dead_region_from_state(
    region: &RegionIr,
    state: &[Nat],
) -> Option<(Option<Arc<RegionIr>>, Vec<u32>)> {
    let mut reach: Vec<bool> = state.iter().map(|v| !v.is_zero()).collect();
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    while propagate_reach(region, &id_map, &mut reach) {}
    let mut dropped = 0usize;
    let nodes = build_live_nodes(region, &id_map, &reach, &mut dropped);
    if dropped == 0 {
        return None;
    }
    if nodes.is_empty() {
        return Some((None, Vec::new()));
    }
    let ir = lower_tree(&nodes).ok()?;
    let mut ord = Vec::with_capacity(ir.width);
    crate::hierarchy::stop::collect_node_order(
        &nodes,
        &Default::default(),
        &mut Default::default(),
        &mut ord,
    );
    (ord.len() == ir.width).then_some((Some(ir), ord))
}

fn eval_pruned_tail(
    pool: &mut Pool,
    pruned: Option<Arc<RegionIr>>,
    ord: &[u32],
    st: &[Nat],
    done: &Nat,
    rem: &Nat,
    sv: Option<usize>,
) -> Result<EvalResult, EvalError> {
    let Some(res_ir) = pruned else {
        return Ok(res_never(st.to_vec(), done.add_ref(rem)));
    };
    let sub_in: Vec<Nat> = ord.iter().map(|&pv| st[pv as usize].clone()).collect();
    let lsv = sv.and_then(|s| ord.iter().position(|&pv| pv as usize == s));
    let tail = eval_region_with_pool(pool, &res_ir, &sub_in, rem, lsv)?;
    let mut out = st.to_vec();
    ord.iter()
        .enumerate()
        .for_each(|(li, &pv)| out[pv as usize] = tail.values[li].clone());
    let total = done.add_ref(&tail.steps);
    let fz = if sv.is_some() && lsv.is_none() {
        StopResult::Never
    } else if !tail.terminated && matches!(tail.first_zero, StopResult::Found(_)) {
        StopResult::UpTo(total.clone())
    } else {
        match tail.first_zero {
            StopResult::Found(t) => StopResult::Found(done.add_ref(&t)),
            StopResult::UpTo(t) => StopResult::UpTo(done.add_ref(&t)),
            StopResult::Never => StopResult::Never,
        }
    };
    Ok(EvalResult {
        values: out,
        steps: total,
        first_zero: fz,
        terminated: tail.terminated,
    })
}

/// Static predicate: `true` iff `region` has a `CallNode` whose timer (or consumed guard) has no
/// producer in `region`, guaranteeing finite-prefix exhaustion.
#[must_use]
pub fn is_finite_prefix_controller_region(region: &RegionIr) -> bool {
    if !region.has_calls {
        return false;
    }
    let (mut prod, mut cons) = (vec![false; region.width], vec![false; region.width]);
    mark_prod_cons(region, &|v| v, &mut prod, &mut cons);
    region.items.iter().any(|it| match it {
        RegionItem::CallNode { timer, guard, .. } => {
            !prod[*timer as usize] || guard.is_some_and(|g| cons[g as usize] && !prod[g as usize])
        }
        RegionItem::FlatBlock(_) => false,
    })
}

/// Finite-prefix sibling/controller decoupling: steps `t_0 <= 16` when a controller has an
/// unrefilled timer or small finite budget until exact monotone reachability prunes dead items.
pub fn try_eval_finite_prefix_controller(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || steps.to_u64().is_some_and(|t| t < 8) {
        return Ok(None);
    }
    if initial.iter().any(Nat::is_zero) {
        if let Some((pruned, ord)) = prune_dead_region_from_state(region, initial) {
            return Ok(Some(eval_pruned_tail(
                pool,
                pruned,
                &ord,
                initial,
                &Nat::ZERO,
                steps,
                stop_variable,
            )?));
        }
    }
    if (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_FINITE_PREFIX_FAST) != 0 {
        return Ok(None);
    }
    let (fast_ex, never_fast) = pool.with_partial_auto_cache(
        region.ir_hash,
        || PartialAutoCacheEntry::build(region),
        |entry| {
            let any_drain_var = (0..region.width).any(|v| entry.has_cons[v] && !entry.has_prod[v]);
            let fast = entry.has_unrefilled_timer
                || (any_drain_var
                    && (0..region.width).any(|v| {
                        entry.has_cons[v]
                            && !entry.has_prod[v]
                            && !initial[v].is_zero()
                            && initial[v].to_u64().is_some_and(|x| x <= MAX_PREFIX_STEPS)
                    }));
            (fast, !entry.has_unrefilled_timer && !any_drain_var)
        },
    );
    if !fast_ex {
        if never_fast {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_FINITE_PREFIX_FAST);
        }
        return Ok(None);
    }
    let (budget, mut state) = (pool.config().bit_budget, initial.to_vec());
    let max_p = MAX_PREFIX_STEPS.min(steps.to_u64().unwrap_or(MAX_PREFIX_STEPS));
    for t in 1..=max_p {
        let prev = state.clone();
        step_region_with_pool(pool, region, &mut state)?;
        check_state_budget(&state, &budget)?;
        let done = Nat::from_u64(t);
        if stop_variable.is_some_and(|sv| state[sv].is_zero()) {
            return Ok(Some(res_found(state, done)));
        }
        if &done == steps {
            return Ok(Some(EvalResult {
                values: state,
                steps: done.clone(),
                first_zero: stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(done)),
                terminated: false,
            }));
        }
        if state == prev {
            return Ok(Some(res_never(state, steps.clone())));
        }
        if prev
            .iter()
            .zip(&state)
            .any(|(a, b)| !a.is_zero() && b.is_zero())
        {
            if let Some((pruned, ord)) = prune_dead_region_from_state(region, &state) {
                let rem = steps.sub_checked(&done).unwrap();
                return Ok(Some(eval_pruned_tail(
                    pool,
                    pruned,
                    &ord,
                    &state,
                    &done,
                    &rem,
                    stop_variable,
                )?));
            }
        }
    }
    Ok(None)
}
