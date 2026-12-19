//! Feed-forward DAG SCC splitting and exact timer/payment channel peeling for hierarchical `RegionIr`.
//!
//! Zero floats, `wasm32`-clean, preserving exact `ReloadBefore`/`ReloadAfter`, `STOP`, and `BitBudget`
//! semantics (shadow accumulators never cause spurious `EvalError::Budget`).

#[path = "dag_split_stop.rs"]
mod dag_split_stop;

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::mazurkiewicz::{
    build_region_from_items, item_ports, op_ports, ports_commute, slide_ops_mazurkiewicz, Ports128,
};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use self::dag_split_stop::{resolve_peeled_stop, PeeledClock};
use crate::hierarchy::clock_query::ClockQuery;
use crate::hierarchy::lift::has_no_duplicates;
use crate::hierarchy::{eval_call_fast, eval_region_with_pool, DriverBuilder};
use crate::literal::check_state_budget;
use crate::pool::hier_aux::DISPATCH_NO_DAG_SPLIT;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_DAG_WIDTH: usize = 128;
const MAX_DAG_UNITS: usize = 96;

enum AtomicUnit<'a> {
    Op(CompactOp),
    Call {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        child: &'a Arc<RegionIr>,
        l2p: &'a [u32],
    },
}

struct UnitInfo<'a> {
    unit: AtomicUnit<'a>,
    full: Ports128,
    body: Ports128,
    body_wo: u128,
    peelable: bool,
    dead: bool,
}

#[derive(Clone, Copy)]
pub(super) struct TimerFeed {
    pub(super) s2_idx: usize,
    pub(super) lvar: usize,
    pub(super) timer: u32,
    pub(super) reload_after: bool,
}

pub(super) struct Stage1<'a> {
    pub(super) child: &'a Arc<RegionIr>,
    pub(super) l2p: &'a [u32],
    pub(super) acc: usize,
    pub(super) wo: SmallVec<[usize; 4]>,
    pub(super) feeds: SmallVec<[TimerFeed; 2]>,
}

pub(super) struct Stage2<'a> {
    pub(super) unit_idx: usize,
    pub(super) timer: u32,
    pub(super) counter: Option<u32>,
    pub(super) child: &'a Arc<RegionIr>,
    pub(super) l2p: &'a [u32],
    pub(super) acc: usize,
    pub(super) wo: SmallVec<[usize; 4]>,
    pub(super) feeders: SmallVec<[(usize, usize, bool); 2]>,
}

#[inline]
fn mask_vars(iter: impl Iterator<Item = u32>, map: Option<&[u32]>) -> u128 {
    iter.fold(0u128, |m, v| {
        m | (1u128 << map.map_or(v, |l| l[v as usize]))
    })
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

pub(super) fn eval_drv(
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

fn tarjan_topo_sccs(n: usize, adj: &[u128]) -> Vec<Vec<usize>> {
    struct St<'a> {
        adj: &'a [u128],
        idx: usize,
        ids: Vec<usize>,
        low: Vec<usize>,
        on: Vec<bool>,
        stk: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    fn dfs(v: usize, s: &mut St<'_>) {
        (s.ids[v], s.low[v], s.on[v]) = (s.idx, s.idx, true);
        s.idx += 1;
        s.stk.push(v);
        let mut outs = s.adj[v];
        while outs != 0 {
            let w = outs.trailing_zeros() as usize;
            outs &= outs - 1;
            if s.ids[w] == usize::MAX {
                dfs(w, s);
                s.low[v] = s.low[v].min(s.low[w]);
            } else if s.on[w] {
                s.low[v] = s.low[v].min(s.ids[w]);
            }
        }
        if s.low[v] == s.ids[v] {
            let mut comp = Vec::new();
            while let Some(w) = s.stk.pop() {
                s.on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            s.sccs.push(comp);
        }
    }
    let mut s = St {
        adj,
        idx: 0,
        ids: vec![usize::MAX; n],
        low: vec![0; n],
        on: vec![false; n],
        stk: Vec::with_capacity(n),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if s.ids[v] == usize::MAX {
            dfs(v, &mut s);
        }
    }
    s.sccs.reverse();
    s.sccs
}

fn unpack_units<'a>(
    region: &'a RegionIr,
    initial: &[Nat],
) -> Option<(Vec<UnitInfo<'a>>, u128, u128)> {
    let (mut raw, mut full, mut all_r, mut all_w) = (Vec::new(), Vec::new(), 0u128, 0u128);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    let p = op_ports(&op);
                    (all_r, all_w) = (all_r | p[0], all_w | p[2]);
                    raw.push(AtomicUnit::Op(op));
                    full.push(p);
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                let p = item_ports(item);
                (all_r, all_w) = (all_r | p[0], all_w | p[2]);
                raw.push(AtomicUnit::Call {
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    child,
                    l2p,
                });
                full.push(p);
            }
        }
        if raw.len() > MAX_DAG_UNITS {
            return None;
        }
    }
    if raw.len() < 2 {
        return None;
    }
    let infos = raw
        .into_iter()
        .zip(full)
        .map(|(unit, full)| match &unit {
            AtomicUnit::Op(_) => UnitInfo {
                unit,
                full,
                body: full,
                body_wo: 0,
                peelable: false,
                dead: false,
            },
            AtomicUnit::Call {
                timer,
                guard,
                counter,
                child,
                l2p,
            } => {
                let g_ro = guard.is_none_or(|g| ((all_w >> g) & 1) == 0);
                let dead = g_ro && guard.is_some_and(|g| initial[g as usize].is_zero());
                let ok = !l2p.contains(timer)
                    && counter.is_none_or(|c| !l2p.contains(&c) && c != *timer)
                    && has_no_duplicates(l2p);
                let body = [
                    mask_vars(child.ports.reads(), Some(l2p)),
                    mask_vars(child.ports.consumes(), Some(l2p)),
                    mask_vars(child.ports.writes(), Some(l2p)),
                ];
                let body_wo = mask_vars(child.ports.write_only(), Some(l2p));
                UnitInfo {
                    unit,
                    full,
                    body,
                    body_wo,
                    peelable: g_ro && ok,
                    dead,
                }
            }
        })
        .collect();
    Some((infos, all_r, all_w))
}

fn header_edge(
    src: &UnitInfo<'_>,
    dst: &UnitInfo<'_>,
    all_r: u128,
    consumers: &[u16; MAX_DAG_WIDTH],
) -> (bool, bool) {
    let (
        true,
        AtomicUnit::Call {
            timer: td,
            counter: cd,
            ..
        },
    ) = (dst.peelable, &dst.unit)
    else {
        return (false, false);
    };
    let (tbit, cbit) = (1u128 << *td, cd.map_or(0u128, |c| 1u128 << c));
    if !src.peelable {
        return (((src.full[0] | src.full[2]) & (tbit | cbit)) != 0, false);
    }
    let c_wo = cd.is_none_or(|c| ((all_r >> c) & 1) == 0);
    let (mut dir, mut coupled) = (false, false);
    if (src.body_wo & tbit) != 0 {
        if consumers[*td as usize] == 1 && c_wo {
            dir = true;
        } else {
            coupled = true;
        }
    } else if ((src.body[0] | src.body[2]) & tbit) != 0 {
        coupled = true;
    }
    if cbit != 0 && ((src.body[0] | (src.body[2] & !src.body_wo)) & cbit) != 0 {
        coupled = true;
    }
    if matches!(src.unit, AtomicUnit::Call { counter: Some(cs), .. } if cs == *td) {
        dir = true;
    }
    (dir, coupled)
}

fn build_dep_graph(infos: &[UnitInfo<'_>], all_r: u128) -> Vec<u128> {
    let (n, mut adj, mut consumers) =
        (infos.len(), vec![0u128; infos.len()], [0u16; MAX_DAG_WIDTH]);
    for info in infos.iter().filter(|i| !i.dead) {
        let mut c = info.full[1];
        while c != 0 {
            consumers[c.trailing_zeros() as usize] += 1;
            c &= c - 1;
        }
    }
    for u in 0..n {
        if infos[u].dead {
            continue;
        }
        for v in (u + 1)..n {
            if infos[v].dead || ports_commute(infos[u].full, infos[v].full) {
                continue;
            }
            let pu = if infos[u].peelable {
                infos[u].body
            } else {
                infos[u].full
            };
            let pv = if infos[v].peelable {
                infos[v].body
            } else {
                infos[v].full
            };
            let (uv, c1) = header_edge(&infos[u], &infos[v], all_r, &consumers);
            let (vu, c2) = header_edge(&infos[v], &infos[u], all_r, &consumers);
            if !ports_commute(pu, pv) || c1 || c2 {
                (adj[u], adj[v]) = (adj[u] | (1u128 << v), adj[v] | (1u128 << u));
            } else {
                if uv {
                    adj[u] |= 1u128 << v;
                }
                if vu {
                    adj[v] |= 1u128 << u;
                }
            }
        }
    }
    adj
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

pub(super) fn build_sub_in(
    l2p: &[u32],
    initial: &[Nat],
    wo: &[usize],
    feeds: &[TimerFeed],
) -> Vec<Nat> {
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

/// Evaluate `region` by Mazurkiewicz pre-sliding, Tarjan SCC decomposition over atomic units,
/// and exact feed-forward timer/payment channel peeling (1-stage and 2-stage `CALL_1 -> CALL_2`).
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
    let Some((infos, all_r, all_w)) = unpack_units(reg, initial) else {
        if all_guards_nz {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_DAG_SPLIT);
        }
        return Ok(None);
    };
    let (n, global_wo) = (infos.len(), all_w & !all_r);
    let sccs = tarjan_topo_sccs(n, &build_dep_graph(&infos, all_r));
    if sccs.len() < 2 {
        if all_guards_nz {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_DAG_SPLIT);
        }
        return Ok(None);
    }

    let mut is_peeled = vec![false; n];
    for comp in &sccs {
        if comp.len() == 1 && infos[comp[0]].peelable && !infos[comp[0]].dead {
            is_peeled[comp[0]] = true;
        }
    }
    let mut depth = vec![0u8; n];
    for comp in &sccs {
        if comp.len() == 1 && is_peeled[comp[0]] {
            let u = comp[0];
            if let AtomicUnit::Call { timer, .. } = infos[u].unit {
                let tbit = 1u128 << timer;
                depth[u] = (0..n)
                    .filter(|&p| p != u && is_peeled[p] && (infos[p].body_wo & tbit) != 0)
                    .map(|p| depth[p] + 1)
                    .max()
                    .unwrap_or(0);
            }
        }
    }
    if depth.iter().any(|&d| d >= 2) {
        for u in 0..n {
            if is_peeled[u] {
                if depth[u] == 0 {
                    is_peeled[u] = false;
                } else {
                    depth[u] -= 1;
                    is_peeled[u] = depth[u] < 2;
                }
            }
        }
    }
    if !is_peeled.iter().any(|&b| b) && !infos.iter().any(|i| i.dead) {
        if all_guards_nz {
            pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_DAG_SPLIT);
        }
        return Ok(None);
    }

    let s1_units: Vec<usize> = (0..n).filter(|&u| is_peeled[u] && depth[u] == 0).collect();
    let s2_units: Vec<usize> = (0..n).filter(|&u| is_peeled[u] && depth[u] == 1).collect();
    let mut s2_tmask = 0u128;
    for &u in &s2_units {
        if let AtomicUnit::Call { timer, .. } = infos[u].unit {
            s2_tmask |= 1u128 << timer;
            if stop_variable == Some(timer as usize) {
                return Ok(None);
            }
        }
    }

    let drv_has_calls = (0..n).any(|u| {
        !is_peeled[u] && !infos[u].dead && matches!(infos[u].unit, AtomicUnit::Call { .. })
    });
    let (mut b, mut drv_items, mut drv_flat) =
        (DriverBuilder::new(reg.width), Vec::new(), Vec::new());
    let mut var_users = vec![0u16; reg.width];
    for info in infos.iter().filter(|i| !i.dead) {
        let mut m = info.full[0] | info.full[2];
        while m != 0 {
            var_users[m.trailing_zeros() as usize] += 1;
            m &= m - 1;
        }
    }

    let mut acc_slots = vec![0usize; n];
    for (u, info) in infos.iter().enumerate() {
        if info.dead {
            continue;
        }
        if is_peeled[u] {
            let AtomicUnit::Call { timer, counter, .. } = info.unit else {
                unreachable!()
            };
            let ts = b.intern(timer, initial, false);
            let mut tgts: SmallVec<[u32; 2]> = SmallVec::new();
            let acc = if let Some(cv) = counter {
                if depth[u] == 0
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
    if drv_width == 0 {
        return Ok(Some(EvalResult {
            values: initial.to_vec(),
            steps: steps.clone(),
            first_zero: StopResult::Never,
            terminated: false,
        }));
    }
    let has_shadow = drv_width > b.slot_to_parent.iter().filter(|s| s.is_some()).count();
    let drv_region = if drv_has_calls {
        build_region_from_items(drv_width, drv_items)
    } else {
        region_from_flat_ops(drv_flat, drv_width)
    };
    if drv_region.ir_hash == region.ir_hash {
        return Ok(None);
    }
    let drv_init = b.init;

    let mut stage2: Vec<Stage2<'_>> = s2_units
        .iter()
        .map(|&u| {
            let AtomicUnit::Call {
                timer,
                counter,
                child,
                l2p,
                ..
            } = &infos[u].unit
            else {
                unreachable!()
            };
            Stage2 {
                unit_idx: u,
                timer: *timer,
                counter: *counter,
                child,
                l2p,
                acc: acc_slots[u],
                wo: l2p
                    .iter()
                    .enumerate()
                    .filter_map(|(li, &pv)| (((global_wo >> pv) & 1) != 0).then_some(li))
                    .collect(),
                feeders: SmallVec::new(),
            }
        })
        .collect();

    let mut stage1: Vec<Stage1<'_>> = Vec::with_capacity(s1_units.len());
    for &u in &s1_units {
        let AtomicUnit::Call { child, l2p, .. } = &infos[u].unit else {
            unreachable!()
        };
        let (s1_i, mut feeds, mut wo) = (stage1.len(), SmallVec::new(), SmallVec::new());
        for (li, &pv) in l2p.iter().enumerate() {
            if ((s2_tmask >> pv) & 1) != 0 {
                if let Some((s2_i, s2)) = stage2.iter_mut().enumerate().find(|(_, s)| s.timer == pv)
                {
                    let ra = s2.unit_idx < u;
                    feeds.push(TimerFeed {
                        s2_idx: s2_i,
                        lvar: li,
                        timer: pv,
                        reload_after: ra,
                    });
                    s2.feeders.push((s1_i, li, ra));
                    continue;
                }
            }
            if ((global_wo >> pv) & 1) != 0 {
                wo.push(li);
            }
        }
        stage1.push(Stage1 {
            child,
            l2p,
            acc: acc_slots[u],
            wo,
            feeds,
        });
    }

    let budget: BitBudget = pool.config().bit_budget;
    let (mut actual_steps, mut terminated, mut cached_drv) = (steps.clone(), false, None);
    let mut first_zero =
        stop_variable.map_or(StopResult::Never, |_| StopResult::UpTo(steps.clone()));

    if let Some(sv) = stop_variable {
        let sv_bit = 1u128 << sv;
        let find_s1 = stage1.iter().enumerate().find_map(|(i, s)| {
            s.l2p
                .iter()
                .position(|&pv| pv as usize == sv)
                .map(|l| (i, l))
        });
        let find_s2 = stage2.iter().enumerate().find_map(|(i, s)| {
            s.l2p
                .iter()
                .position(|&pv| pv as usize == sv)
                .map(|l| (i, l))
        });
        if ((all_w & sv_bit) == 0) || ((global_wo & sv_bit) != 0) {
            first_zero = StopResult::Never;
        } else if let Some((idx, lsv)) = find_s1 {
            if drv_has_calls && drv_region.has_guards && steps.to_u64().is_none_or(|t| t > 64) {
                return Ok(None);
            }
            let s1 = &stage1[idx];
            let sub_in = build_sub_in(s1.l2p, initial, &s1.wo, &s1.feeds);
            let clk = PeeledClock::Stage1 {
                clk: ClockQuery {
                    driver_region: &drv_region,
                    driver_init: &drv_init,
                    paid_slot: s1.acc,
                },
                has_shadow,
            };
            let Some(sr) = resolve_peeled_stop(pool, s1.child, &sub_in, lsv, steps, &clk)? else {
                return Ok(None);
            };
            if let StopResult::Found(ref t) = sr {
                (actual_steps, terminated) = (t.clone(), true);
            }
            first_zero = sr;
            if actual_steps.is_zero() {
                return Ok(Some(zero_found(initial)));
            }
        } else if let Some((idx, lsv)) = find_s2 {
            if drv_has_calls && drv_region.has_guards && steps.to_u64().is_none_or(|t| t > 64) {
                return Ok(None);
            }
            let s2 = &stage2[idx];
            let sub_in = build_sub_in(s2.l2p, initial, &s2.wo, &[]);
            let clk = PeeledClock::Stage2 {
                drv: &drv_region,
                drv_init: &drv_init,
                has_shadow,
                initial,
                stage1: &stage1,
                s2,
            };
            let Some(sr) = resolve_peeled_stop(pool, s2.child, &sub_in, lsv, steps, &clk)? else {
                return Ok(None);
            };
            if let StopResult::Found(ref t) = sr {
                (actual_steps, terminated) = (t.clone(), true);
            }
            first_zero = sr;
            if actual_steps.is_zero() {
                return Ok(Some(zero_found(initial)));
            }
        } else if let Some(dsv) = b.p2l[sv] {
            let Some(drv) = eval_drv(
                pool,
                &drv_region,
                &drv_init,
                steps,
                Some(dsv as usize),
                has_shadow,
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
        r
    } else {
        let Some(r) = eval_drv(
            pool,
            &drv_region,
            &drv_init,
            &actual_steps,
            None,
            has_shadow,
        )?
        else {
            return Ok(None);
        };
        r
    };

    let mut out = initial.to_vec();
    for (slot, &parent_opt) in b.slot_to_parent.iter().enumerate() {
        if let Some(pv) = parent_opt {
            if b.reused_counter_slots[slot] {
                out[pv as usize].add_assign_owned(&drv_res.values[slot]);
            } else {
                out[pv as usize] = drv_res.values[slot].clone();
            }
        }
    }

    let any_ra = stage1
        .iter()
        .any(|s| s.feeds.iter().any(|f| f.reload_after));
    let drv_tm1 = if any_ra && actual_steps > Nat::ONE {
        let tm1 = actual_steps.sub_u64_checked(1).unwrap();
        let Some(r) = eval_drv(pool, &drv_region, &drv_init, &tm1, None, has_shadow)? else {
            return Ok(None);
        };
        Some(r.values)
    } else {
        None
    };

    let mut s2_extra = vec![Nat::ZERO; stage2.len()];
    for s1 in &stage1 {
        let p_tot = &drv_res.values[s1.acc];
        if p_tot.is_zero() {
            continue;
        }
        let sub_init = build_sub_in(s1.l2p, initial, &s1.wo, &s1.feeds);
        if s1.feeds.iter().any(|f| f.reload_after) {
            let p_tm1 = drv_tm1.as_ref().map_or(Nat::ZERO, |v| v[s1.acc].clone());
            let p_tail = p_tot.sub_checked(&p_tm1).unwrap();
            let mid = if p_tm1.is_zero() {
                sub_init
            } else {
                match eval_call_fast(pool, s1.child, &sub_init, &p_tm1, None) {
                    Ok(r) => r.values,
                    Err(EvalError::Budget(_)) => return Ok(None),
                    Err(e) => return Err(e),
                }
            };
            let mut tail_in = mid.clone();
            s1.wo.iter().for_each(|&li| tail_in[li] = Nat::ZERO);
            s1.feeds.iter().for_each(|f| tail_in[f.lvar] = Nat::ZERO);
            let fin = if p_tail.is_zero() {
                tail_in
            } else {
                match eval_call_fast(pool, s1.child, &tail_in, &p_tail, None) {
                    Ok(r) => r.values,
                    Err(EvalError::Budget(_)) => return Ok(None),
                    Err(e) => return Err(e),
                }
            };
            for f in &s1.feeds {
                s2_extra[f.s2_idx].add_assign_owned(&mid[f.lvar]);
                if f.reload_after {
                    out[f.timer as usize].add_assign_owned(&fin[f.lvar]);
                } else {
                    s2_extra[f.s2_idx].add_assign_owned(&fin[f.lvar]);
                }
            }
            scatter_child(&mut out, s1.l2p, &s1.wo, &s1.feeds, &mid, true);
            scatter_child(&mut out, s1.l2p, &s1.wo, &s1.feeds, &fin, false);
        } else {
            let fin = match eval_call_fast(pool, s1.child, &sub_init, p_tot, None) {
                Ok(r) => r.values,
                Err(EvalError::Budget(_)) if !s1.feeds.is_empty() => return Ok(None),
                Err(e) => return Err(e),
            };
            for f in &s1.feeds {
                s2_extra[f.s2_idx].add_assign_owned(&fin[f.lvar]);
            }
            scatter_child(&mut out, s1.l2p, &s1.wo, &s1.feeds, &fin, false);
        }
    }

    for (s2_i, s2) in stage2.iter().enumerate() {
        let mut p2 = drv_res.values[s2.acc].clone();
        p2.add_assign_owned(&s2_extra[s2_i]);
        if let Some(cv) = s2.counter {
            out[cv as usize].add_assign_owned(&s2_extra[s2_i]);
        }
        if !p2.is_zero() {
            let sub_in = build_sub_in(s2.l2p, initial, &s2.wo, &[]);
            let fin = eval_call_fast(pool, s2.child, &sub_in, &p2, None)?.values;
            scatter_child(&mut out, s2.l2p, &s2.wo, &[], &fin, false);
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
/// feed-forward DAG SCC peeling via [`try_eval_dag_split`].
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
    let ones: SmallVec<[Nat; 32]> = (0..reg.width).map(|_| Nat::ONE).collect();
    let Some((infos, all_r, _)) = unpack_units(reg, &ones) else {
        return false;
    };
    let n = infos.len();
    let sccs = tarjan_topo_sccs(n, &build_dep_graph(&infos, all_r));
    if sccs.len() < 2 {
        return false;
    }
    let mut is_peeled = vec![false; n];
    for comp in &sccs {
        if comp.len() == 1 && infos[comp[0]].peelable {
            is_peeled[comp[0]] = true;
        }
    }
    let mut depth = vec![0u8; n];
    for comp in &sccs {
        if comp.len() == 1 && is_peeled[comp[0]] {
            let u = comp[0];
            if let AtomicUnit::Call { timer, .. } = infos[u].unit {
                let tbit = 1u128 << timer;
                depth[u] = (0..n)
                    .filter(|&p| p != u && is_peeled[p] && (infos[p].body_wo & tbit) != 0)
                    .map(|p| depth[p] + 1)
                    .max()
                    .unwrap_or(0);
            }
        }
    }
    if depth.iter().any(|&d| d >= 2) {
        for u in 0..n {
            if is_peeled[u] {
                if depth[u] == 0 {
                    is_peeled[u] = false;
                } else {
                    depth[u] -= 1;
                    is_peeled[u] = depth[u] < 2;
                }
            }
        }
    }
    is_peeled.iter().any(|&b| b)
}
