use blind_bigint::Nat;
use blind_codec::{Node, Row};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use super::{clocks, eval_call_fast, eval_region_with_pool, stop};
use crate::hierarchy::lift::{collect_item_vars, compute_written_vars, has_no_duplicates};
use crate::literal::check_state_budget;
use crate::pool::hier_aux::DISPATCH_NO_AUTO_CALLS;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

struct StrippedCall<'a>(&'a RegionIr, &'a [u32], usize);

pub(crate) struct DriverBuilder {
    pub(crate) p2l: Vec<Option<u32>>,
    pub(crate) slot_to_parent: Vec<Option<u32>>,
    pub(crate) reused_counter_slots: Vec<bool>,
    pub(crate) init: Vec<Nat>,
}

impl DriverBuilder {
    pub(crate) fn new(width: usize) -> Self {
        Self {
            p2l: vec![None; width],
            slot_to_parent: Vec::new(),
            reused_counter_slots: Vec::new(),
            init: Vec::new(),
        }
    }
    fn push_slot(&mut self, parent: Option<u32>, zero_init: bool, val: Nat) -> u32 {
        let lv = self.slot_to_parent.len() as u32;
        self.slot_to_parent.push(parent);
        self.reused_counter_slots.push(zero_init);
        self.init.push(val);
        lv
    }
    pub(crate) fn intern(&mut self, pv: u32, initial: &[Nat], zero_init: bool) -> u32 {
        if let Some(lv) = self.p2l[pv as usize] {
            return lv;
        }
        let val = if zero_init {
            Nat::ZERO
        } else {
            initial[pv as usize].clone()
        };
        let lv = self.push_slot(Some(pv), zero_init, val);
        self.p2l[pv as usize] = Some(lv);
        lv
    }
    pub(crate) fn alloc_shadow(&mut self) -> u32 {
        self.push_slot(None, false, Nat::ZERO)
    }
}

pub(crate) fn region_to_nodes_intern(
    region: &RegionIr,
    map_var: &mut dyn FnMut(u32) -> u32,
) -> Vec<Node> {
    let mut out = Vec::new();
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let mut m = |sl: &[u32]| {
                    sl.iter()
                        .map(|&v| map_var(v))
                        .collect::<SmallVec<[u32; 2]>>()
                };
                for op in ops {
                    out.push(Node::Ordinary(Row::new(
                        m(op.src_slice()),
                        m(op.guard_slice()),
                        m(op.target_slice()),
                    )));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tv = map_var(*timer);
                let mut ov = |o: Option<u32>| {
                    o.map(&mut *map_var)
                        .into_iter()
                        .collect::<SmallVec<[u32; 2]>>()
                };
                let header = Row::new(smallvec::smallvec![tv], ov(*guard), ov(*counter));
                let body =
                    region_to_nodes_intern(child, &mut |lv| map_var(local_to_parent[lv as usize]));
                out.push(Node::Call { header, body });
            }
        }
    }
    out
}

pub(crate) fn remap_sorted_op(op: &CompactOp, b: &mut DriverBuilder, init: &[Nat]) -> CompactOp {
    let mut ms = |sl: &[u32]| {
        let mut v: SmallVec<[u32; 2]> = sl.iter().map(|&x| b.intern(x, init, false)).collect();
        if v.len() == 2 && v[0] > v[1] {
            v.swap(0, 1);
        }
        v
    };
    let (s, g, t) = (
        ms(op.src_slice()),
        ms(op.guard_slice()),
        ms(op.target_slice()),
    );
    CompactOp::from_slices(&s, &g, &t)
}

fn mark_producers(region: &RegionIr, map: &dyn Fn(u32) -> u32, prod: &mut [bool]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => ops
                .iter()
                .flat_map(|op| op.target_slice())
                .for_each(|&t| prod[map(t) as usize] = true),
            RegionItem::CallNode {
                counter,
                child,
                local_to_parent,
                ..
            } => {
                if let Some(cv) = *counter {
                    prod[map(cv) as usize] = true;
                }
                mark_producers(child, &|lv| map(local_to_parent[lv as usize]), prod);
            }
        }
    }
}

/// Collapse autonomous unguarded `CallNode`s whose body variables are disjoint from the rest
/// of `region` into payment accumulators in a simpler `parent_driver`, then evaluate each
/// stripped child ONCE for its exact `total_payments`.
pub(super) fn try_eval_autonomous_calls(
    pool: &mut Pool,
    region: &RegionIr,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
) -> Result<Option<EvalResult>, EvalError> {
    if !region.has_calls || (pool.hier_dispatch_mask(region.ir_hash) & DISPATCH_NO_AUTO_CALLS) != 0
    {
        return Ok(None);
    }
    let written = compute_written_vars(region);
    let mut has_producer = vec![false; region.width];
    mark_producers(region, &|v| v, &mut has_producer);
    let item_vars: Vec<Vec<bool>> = region
        .items
        .iter()
        .map(|it| collect_item_vars(it, region.width))
        .collect();

    let n_items = region.items.len();
    let (mut is_dead_call, mut guard_always_true, mut is_autonomous) = (
        vec![false; n_items],
        vec![false; n_items],
        vec![false; n_items],
    );
    let (mut any_dead_call, mut any_live_calls, mut any_autonomous, mut remaining_has_calls) =
        (false, false, false, false);
    let mut stop_in_auto: Option<(usize, usize)> = None;

    for (idx, item) in region.items.iter().enumerate() {
        if let RegionItem::CallNode {
            guard: Some(gv), ..
        } = item
        {
            if !has_producer[*gv as usize] && initial[*gv as usize].is_zero() {
                is_dead_call[idx] = true;
                any_dead_call = true;
            } else if !written[*gv as usize] {
                guard_always_true[idx] = true;
            }
        }
    }
    let exclusive = |idx: usize, v: u32| {
        (0..n_items).all(|j| j == idx || is_dead_call[j] || !item_vars[j][v as usize])
    };
    for (idx, item) in region.items.iter().enumerate() {
        let RegionItem::CallNode {
            timer,
            guard,
            counter,
            local_to_parent,
            ..
        } = item
        else {
            continue;
        };
        if is_dead_call[idx] {
            continue;
        }
        any_live_calls = true;
        let sv_pos =
            stop_variable.and_then(|sv| local_to_parent.iter().position(|&p| p == sv as u32));
        let base_ok = (guard.is_none() || guard_always_true[idx])
            && !local_to_parent.contains(timer)
            && counter.is_none_or(|c| !local_to_parent.contains(&c) && c != *timer)
            && has_no_duplicates(local_to_parent)
            && local_to_parent
                .iter()
                .all(|&pv| !written[pv as usize] || exclusive(idx, pv));
        if base_ok && (sv_pos.is_none() || stop_in_auto.is_none()) {
            if let Some(child_sv) = sv_pos {
                stop_in_auto = Some((idx, child_sv));
            }
            is_autonomous[idx] = true;
            any_autonomous = true;
        } else {
            remaining_has_calls = true;
        }
    }

    if any_dead_call && !any_live_calls {
        let mut flat_ops = Vec::new();
        for it in &region.items {
            if let RegionItem::FlatBlock(ops) = it {
                flat_ops.extend_from_slice(ops);
            }
        }
        if flat_ops.is_empty() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: steps.clone(),
                first_zero: StopResult::Never,
                terminated: false,
            }));
        }
        let r = region_from_flat_ops(flat_ops, region.width);
        return Ok(Some(eval_region_with_pool(
            pool,
            &r,
            initial,
            steps,
            stop_variable,
        )?));
    }

    if !any_autonomous && !any_dead_call {
        let any_killable_guard = region.items.iter().any(|it| {
            matches!(
                it,
                RegionItem::CallNode { guard: Some(gv), .. } if !has_producer[*gv as usize]
            )
        });
        if !any_killable_guard {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_AUTO_CALLS);
        }
        return Ok(None);
    }

    let mut builder = DriverBuilder::new(region.width);
    let mut stripped_calls: Vec<StrippedCall<'_>> = Vec::new();
    let (mut any_counter_none_shadow, mut flat_ops, mut tree_nodes) =
        (false, Vec::new(), Vec::new());

    let push_ord = |tn: &mut Vec<Node>,
                    fo: &mut Vec<CompactOp>,
                    s: &[u32],
                    g: &[u32],
                    mut t: SmallVec<[u32; 2]>| {
        if remaining_has_calls {
            tn.push(Node::Ordinary(Row::new(s, g, t)));
        } else {
            if t.len() == 2 && t[0] > t[1] {
                t.swap(0, 1);
            }
            fo.push(CompactOp::from_slices(s, g, &t));
        }
    };

    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let m = remap_sorted_op(op, &mut builder, initial);
                    push_ord(
                        &mut tree_nodes,
                        &mut flat_ops,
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
                local_to_parent,
            } if !is_dead_call[idx] => {
                if is_autonomous[idx] {
                    let t_slot = builder.intern(*timer, initial, false);
                    let mut targets: SmallVec<[u32; 2]> = SmallVec::new();
                    let acc_local = if let Some(cv) = *counter {
                        if exclusive(idx, cv) && stop_variable != Some(cv as usize) {
                            let c_slot = builder.intern(cv, initial, true);
                            targets.push(c_slot);
                            c_slot as usize
                        } else {
                            any_counter_none_shadow = true;
                            let (c_slot, sh) =
                                (builder.intern(cv, initial, false), builder.alloc_shadow());
                            targets.extend([c_slot, sh]);
                            sh as usize
                        }
                    } else {
                        any_counter_none_shadow = true;
                        let sh = builder.alloc_shadow();
                        targets.push(sh);
                        sh as usize
                    };
                    push_ord(&mut tree_nodes, &mut flat_ops, &[t_slot], &[], targets);
                    if let Some((si, csv)) = stop_in_auto {
                        if si == idx {
                            stop_in_auto = Some((stripped_calls.len(), csv));
                        }
                    }
                    stripped_calls.push(StrippedCall(child, local_to_parent, acc_local));
                } else {
                    let tv = builder.intern(*timer, initial, false);
                    let mut oi = |o: Option<u32>| -> SmallVec<[u32; 2]> {
                        o.map(|x| builder.intern(x, initial, false))
                            .into_iter()
                            .collect()
                    };
                    let (gv, cv) = (oi(guard.filter(|_| !guard_always_true[idx])), oi(*counter));
                    let body = region_to_nodes_intern(child, &mut |lv| {
                        builder.intern(local_to_parent[lv as usize], initial, false)
                    });
                    tree_nodes.push(Node::Call {
                        header: Row::new(smallvec::smallvec![tv], gv, cv),
                        body,
                    });
                }
            }
            RegionItem::CallNode { .. } => {}
        }
    }

    let (driver_region, local_sv, driver_order) = if remaining_has_calls {
        let Ok(ir) = lower_tree(&tree_nodes) else {
            return Ok(None);
        };
        if ir.width != builder.slot_to_parent.len() {
            return Ok(None);
        }
        let mut ord = Vec::with_capacity(ir.width);
        stop::collect_node_order(
            &tree_nodes,
            &Default::default(),
            &mut Default::default(),
            &mut ord,
        );
        if ord.len() != ir.width {
            return Ok(None);
        }
        let lsv = if stop_in_auto.is_none() {
            stop_variable
                .and_then(|sv| builder.p2l[sv])
                .and_then(|bs| ord.iter().position(|&x| x == bs))
        } else {
            None
        };
        (ir, lsv, Some(ord))
    } else {
        let lsv = stop_in_auto
            .is_none()
            .then(|| stop_variable.map(|sv| builder.intern(sv as u32, initial, false) as usize))
            .flatten();
        (
            region_from_flat_ops(flat_ops, builder.slot_to_parent.len()),
            lsv,
            None,
        )
    };
    let driver_init: Vec<Nat> = driver_order.as_ref().map_or_else(
        || builder.init.clone(),
        |ord| {
            ord.iter()
                .map(|&s| builder.init[s as usize].clone())
                .collect()
        },
    );
    let slot_to_driver = |bs: usize| {
        driver_order.as_ref().map_or(bs, |ord| {
            ord.iter().position(|&x| x as usize == bs).unwrap()
        })
    };
    let sub_in =
        |l2p: &[u32]| -> Vec<Nat> { l2p.iter().map(|&pv| initial[pv as usize].clone()).collect() };

    let (eff_steps, child_stop_override) = if let Some((sc_idx, child_sv)) = stop_in_auto {
        let StrippedCall(ch, l2p, acc) = stripped_calls[sc_idx];
        let clock = clocks::ClockQuery {
            driver_region: &driver_region,
            driver_init: &driver_init,
            paid_slot: slot_to_driver(acc),
        };
        match clocks::resolve_autonomous_child_stop(
            pool,
            &clock,
            ch,
            &sub_in(l2p),
            child_sv,
            steps,
        )? {
            Some(StopResult::Found(t)) => (t.clone(), Some((StopResult::Found(t), true))),
            Some(StopResult::Never) => (steps.clone(), Some((StopResult::Never, false))),
            Some(StopResult::UpTo(h)) => (steps.clone(), Some((StopResult::UpTo(h), false))),
            None => return Ok(None),
        }
    } else {
        (steps.clone(), None)
    };

    let driver_res =
        match eval_region_with_pool(pool, &driver_region, &driver_init, &eff_steps, local_sv) {
            Ok(res) => res,
            Err(EvalError::Budget(_)) if any_counter_none_shadow => return Ok(None),
            Err(e) => return Err(e),
        };

    let budget = pool.config().bit_budget;
    let mut out = initial.to_vec();
    for (di, val) in driver_res.values.iter().enumerate() {
        let slot = driver_order.as_ref().map_or(di, |ord| ord[di] as usize);
        if let Some(pv) = builder.slot_to_parent[slot] {
            if builder.reused_counter_slots[slot] {
                out[pv as usize].add_assign_owned(val);
                budget.check_value_bits(out[pv as usize].bit_len())?;
            } else {
                out[pv as usize] = val.clone();
            }
        }
    }
    for StrippedCall(ch, l2p, acc) in stripped_calls {
        let total_payments = &driver_res.values[slot_to_driver(acc)];
        if total_payments.is_zero() {
            continue;
        }
        let child_res = eval_call_fast(pool, ch, &sub_in(l2p), total_payments, None)?;
        for (li, &pv) in l2p.iter().enumerate() {
            out[pv as usize] = child_res.values[li].clone();
        }
        check_state_budget(&out, &budget)?;
    }

    let (first_zero, terminated) = if let Some(ov) = child_stop_override {
        ov
    } else if stop_variable.is_some() && local_sv.is_none() {
        (StopResult::Never, false)
    } else {
        (driver_res.first_zero, driver_res.terminated)
    };
    Ok(Some(EvalResult {
        values: out,
        steps: driver_res.steps,
        first_zero,
        terminated,
    }))
}
