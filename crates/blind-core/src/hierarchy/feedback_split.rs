use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;

use super::feedback_clock::{affine_core, CoreCall, CoreOp, PaidClock};
use super::l2_compose::{poly_sv_check, Z};
use crate::hierarchy::lift::has_no_duplicates;
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::region_summary::{build_support_orbit, get_or_build_region_summary};
use crate::hierarchy::{eval_call_fast, step_region_with_pool};
use crate::l0::dynamic::NewtonPoly;
use crate::literal::check_state_budget;
use crate::pool::hier_aux::{DISPATCH_NO_EARLY_SPLIT, DISPATCH_NO_FEEDBACK_SPLIT};
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

const MAX_CALLS: usize = 8;
const MAX_ROWS: usize = 128;

#[inline]
fn mask_of(sl: &[u32]) -> u128 {
    sl.iter().fold(0u128, |m, &v| m | (1u128 << v))
}

fn footprints(ops: &[CompactOp]) -> (u128, u128, u128) {
    ops.iter().fold((0u128, 0u128, 0u128), |(s, r, t), op| {
        let sm = mask_of(op.src_slice());
        (
            s | sm,
            r | sm | mask_of(op.guard_slice()),
            t | mask_of(op.target_slice()),
        )
    })
}

struct Payload {
    region: Arc<RegionIr>,
    coords: Vec<usize>,
    calls: Vec<usize>,
    sources: u128,
    targets: u128,
    writes: u128,
}

impl Payload {
    fn entry(&self, state: &[Nat]) -> Vec<Nat> {
        self.coords.iter().map(|&v| state[v].clone()).collect()
    }

    fn local_of(&self, pv: usize) -> Option<usize> {
        self.coords.iter().position(|&v| v == pv)
    }

    fn affine_clock(&self, payments: &[(Z, Z)]) -> PaidClock {
        let (first, change) = self.calls.iter().fold((Z::ZERO, Z::ZERO), |(f, c), &i| {
            (f.add_ref(&payments[i].0), c.add_ref(&payments[i].1))
        });
        PaidClock::Affine { first, change }
    }
}

struct SplitPlan {
    core: Vec<CoreOp>,
    reads: Vec<usize>,
    shared: u128,
    payloads: Vec<Payload>,
    clip: Option<(usize, usize)>,
}

fn reg_footprints(reg: &RegionIr, map: &[u32]) -> (u128, u128, u128) {
    let (mut s, mut r, mut t) = (0u128, 0u128, 0u128);
    for item in &reg.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let sm = op
                        .src_slice()
                        .iter()
                        .fold(0u128, |m, &v| m | (1u128 << map[v as usize]));
                    s |= sm;
                    r |= sm
                        | op.guard_slice()
                            .iter()
                            .fold(0u128, |m, &v| m | (1u128 << map[v as usize]));
                    t |= op
                        .target_slice()
                        .iter()
                        .fold(0u128, |m, &v| m | (1u128 << map[v as usize]));
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let tb = 1u128 << map[*timer as usize];
                s |= tb;
                r |= tb | guard.map_or(0, |g| 1u128 << map[g as usize]);
                t |= counter.map_or(0, |c| 1u128 << map[c as usize]);
                let sub: Vec<u32> = local_to_parent.iter().map(|&v| map[v as usize]).collect();
                let (cs, cr, ct) = reg_footprints(child, &sub);
                (s, r, t) = (s | cs, r | cr, t | ct);
            }
        }
    }
    (s, r, t)
}

enum RawBody {
    Flat(Vec<CompactOp>),
    Opaque {
        child: Arc<RegionIr>,
        coords: Vec<usize>,
        ports: (u128, u128, u128),
    },
}

struct RawCall {
    item_idx: usize,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    body: RawBody,
}

impl RawCall {
    fn ports(&self) -> (u128, u128, u128) {
        match &self.body {
            RawBody::Flat(ops) => footprints(ops),
            RawBody::Opaque { ports, .. } => *ports,
        }
    }
}

fn compile_plan(
    region: &RegionIr,
    calls: &[RawCall],
    ord: &[CompactOp],
    clip: Option<u32>,
) -> Option<SplitPlan> {
    let clipped = clip.map_or(0u128, |g| 1u128 << g);
    let (os, or, ot) = footprints(ord);
    let (mut cr, mut cw) = (or & !clipped, os | ot);
    for c in calls {
        cr |= (1u128 << c.timer) | (c.guard.map_or(0, |g| 1u128 << g) & !clipped);
        cw |= (1u128 << c.timer) | c.counter.map_or(0, |x| 1u128 << x);
    }
    let mut tagged: Vec<_> = calls
        .iter()
        .enumerate()
        .flat_map(|(ci, c)| {
            let slice: &[CompactOp] = match &c.body {
                RawBody::Flat(ops) => ops,
                RawBody::Opaque { .. } => &[],
            };
            slice.iter().map(move |&op| {
                let s = mask_of(op.src_slice());
                (
                    ci,
                    op,
                    s | mask_of(op.guard_slice()),
                    s | mask_of(op.target_slice()),
                    false,
                )
            })
        })
        .collect();
    loop {
        let mut chg = false;
        for row in &mut tagged {
            if !row.4 && ((row.2 & cw) != 0 || (row.3 & cr) != 0) {
                (row.4, cr, cw, chg) = (true, cr | row.2, cw | row.3, true);
            }
        }
        if !chg {
            break;
        }
    }
    let has_opaque = calls
        .iter()
        .any(|c| matches!(c.body, RawBody::Opaque { .. }));
    let ret_cnt = tagged.iter().filter(|r| r.4).count();
    if (clipped & (cr | cw)) != 0
        || (ret_cnt == 0 && !has_opaque)
        || (!has_opaque && ret_cnt == tagged.len() && (cw & !cr) == 0)
    {
        return None;
    }
    let (mut cb, mut rb) = (vec![Vec::new(); calls.len()], vec![Vec::new(); calls.len()]);
    for &(ci, op, _, _, ret) in &tagged {
        if ret {
            cb[ci].push(op);
        } else {
            rb[ci].push(op);
        }
    }
    type PayGroup = (Vec<CompactOp>, Vec<usize>);
    let mut groups: Vec<PayGroup> = Vec::new();
    let mut by_key: FxHashMap<Vec<CompactOp>, usize> = FxHashMap::default();
    for (ci, rows) in rb.into_iter().enumerate().filter(|(_, r)| !r.is_empty()) {
        if let Some(&idx) = by_key.get(&rows) {
            groups[idx].1.push(ci);
        } else {
            by_key.insert(rows.clone(), groups.len());
            groups.push((rows, vec![ci]));
        }
    }
    let (mut payloads, mut clip_owner, mut shared, mut ar, mut aw) =
        (Vec::new(), None, 0u128, cr, cw);
    for (rows, indices) in groups {
        let (src, rd, tgt) = footprints(&rows);
        let wr = src | tgt;
        if (ar & wr) != 0 || (aw & rd) != 0 {
            return None;
        }
        (shared, ar, aw) = (shared | (aw & wr), ar | rd, aw | wr);
        if (src & clipped) != 0 {
            if indices.len() != 1 || calls[indices[0]].guard != clip {
                return None;
            }
            clip_owner = Some((clip.unwrap() as usize, payloads.len()));
        }
        let coords: Vec<usize> = (0..region.width)
            .filter(|&v| (((rd | wr) >> v) & 1) != 0)
            .collect();
        let mut p2l = vec![0u32; region.width];
        coords
            .iter()
            .enumerate()
            .for_each(|(li, &pv)| p2l[pv] = li as u32);
        let sub_ir =
            region_from_flat_ops(rows.iter().map(|op| op.remap(&p2l)).collect(), coords.len());
        payloads.push(Payload {
            region: sub_ir,
            coords,
            calls: indices,
            sources: src,
            targets: tgt,
            writes: wr,
        });
    }
    for (ci, c) in calls.iter().enumerate() {
        let RawBody::Opaque {
            child,
            coords,
            ports: (src, rd, tgt),
        } = &c.body
        else {
            continue;
        };
        let wr = src | tgt;
        if (ar & wr) != 0 || (aw & rd) != 0 {
            return None;
        }
        (shared, ar, aw) = (shared | (aw & wr), ar | rd, aw | wr);
        if (src & clipped) != 0 {
            if c.guard != clip {
                return None;
            }
            clip_owner = Some((clip.unwrap() as usize, payloads.len()));
        }
        payloads.push(Payload {
            region: Arc::clone(child),
            coords: coords.clone(),
            calls: vec![ci],
            sources: *src,
            targets: *tgt,
            writes: wr,
        });
    }
    if clip.is_some() && clip_owner.is_none() {
        return None;
    }
    let mut item_to_call = vec![None; region.items.len()];
    calls
        .iter()
        .enumerate()
        .for_each(|(ci, c)| item_to_call[c.item_idx] = Some(ci));
    let mut core = Vec::new();
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => core.extend(ops.iter().copied().map(CoreOp::Flat)),
            RegionItem::CallNode { .. } => {
                let ci = item_to_call[idx].unwrap();
                let (c, body) = (&calls[ci], cb[ci].clone());
                let (s, r, t) = footprints(&body);
                let touched = (0..region.width)
                    .filter(|&v| (((s | r | t) >> v) & 1) != 0)
                    .collect();
                core.push(CoreOp::Call(CoreCall {
                    timer: c.timer as usize,
                    guard: c.guard.map(|g| g as usize),
                    counter: c.counter.map(|x| x as usize),
                    body,
                    touched,
                }));
            }
        }
    }
    let reads = (0..region.width)
        .filter(|&v| (((cr | clipped) >> v) & 1) != 0)
        .collect();
    Some(SplitPlan {
        core,
        reads,
        shared,
        payloads,
        clip: clip_owner,
    })
}

fn profile_split(region: &RegionIr) -> Option<SplitPlan> {
    if !region.has_calls || region.width == 0 || region.width > 128 {
        return None;
    }
    let (mut calls, mut ord, mut rows) = (Vec::new(), Vec::new(), 0usize);
    for (item_idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                rows += ops.len();
                ord.extend_from_slice(ops);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if let Some(ops) = try_macro_lower_child_flat_direct(child) {
                    rows += ops.len();
                    calls.push(RawCall {
                        item_idx,
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        body: RawBody::Flat(
                            ops.iter().map(|op| op.remap(local_to_parent)).collect(),
                        ),
                    });
                } else {
                    if !has_no_duplicates(local_to_parent) {
                        return None;
                    }
                    rows += 1;
                    let ports = reg_footprints(child, local_to_parent);
                    calls.push(RawCall {
                        item_idx,
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        body: RawBody::Opaque {
                            child: Arc::clone(child),
                            coords: local_to_parent.iter().map(|&v| v as usize).collect(),
                            ports,
                        },
                    });
                }
            }
        }
        if calls.len() > MAX_CALLS || rows > MAX_ROWS {
            return None;
        }
    }
    if calls.is_empty() {
        return None;
    }
    let ports: Vec<_> = calls.iter().map(RawCall::ports).collect();
    let guards: Vec<_> = calls
        .iter()
        .enumerate()
        .filter_map(|(i, c)| {
            c.guard
                .filter(|&g| ((ports[i].0 >> g) & 1) != 0)
                .map(|g| (i, g))
        })
        .collect();
    if guards.len() == 1 {
        let ((owner, guard), (os, _, ot)) = (guards[0], footprints(&ord));
        let bit = 1u128 << guard;
        if (bit & (os | ot)) == 0
            && ports
                .iter()
                .enumerate()
                .all(|(i, &(s, _, t))| i == owner || (bit & (s | t)) == 0)
        {
            if let Some(plan) = compile_plan(region, &calls, &ord, Some(guard)) {
                return Some(plan);
            }
        }
    }
    compile_plan(region, &calls, &ord, None)
}

enum CutOutcome {
    NeverCut,
    NoCut,
    Cut(Nat),
    Decline,
}

fn eval_cut(
    pool: &mut Pool,
    plan: &SplitPlan,
    st: &[Nat],
    clocks: &[PaidClock],
    len: &Nat,
) -> Result<CutOutcome, EvalError> {
    let Some((guard, ri)) = plan.clip else {
        return Ok(CutOutcome::NeverCut);
    };
    if st[guard].is_zero() {
        return Ok(CutOutcome::NoCut);
    }
    let limit = clocks[ri].ticks(len);
    let Some(lg) = (!limit.is_zero())
        .then(|| plan.payloads[ri].local_of(guard))
        .flatten()
    else {
        return Ok(CutOutcome::NoCut);
    };
    let entry = plan.payloads[ri].entry(st);
    let res = match eval_call_fast(pool, &plan.payloads[ri].region, &entry, &limit, Some(lg)) {
        Ok(r) => r,
        Err(EvalError::Budget(_)) => return Ok(CutOutcome::Decline),
        Err(e) => return Err(e),
    };
    if !res.terminated {
        return Ok(if matches!(res.first_zero, StopResult::Never) {
            CutOutcome::NeverCut
        } else {
            CutOutcome::NoCut
        });
    }
    Ok(
        match clocks[ri].first(&res.steps, len, &Nat::ZERO, Some(&limit)) {
            Some(c) if !c.is_zero() => CutOutcome::Cut(c),
            _ => CutOutcome::NoCut,
        },
    )
}

/// `(hit_step, unconditional_never, clock_never, cached_eval)`
type PayStopRes = (Option<Nat>, bool, bool, Option<(Nat, Vec<Nat>)>);

fn sample_payload_stop(
    pool: &mut Pool,
    pay: &Payload,
    clk: &PaidClock,
    st: &[Nat],
    prefix: &Nat,
    stop: usize,
    absorbing: bool,
) -> Result<Option<PayStopRes>, EvalError> {
    if prefix.is_zero() {
        return Ok(Some((None, false, false, None)));
    }
    let Some(lsv) = pay.local_of(stop) else {
        return Ok(Some((None, true, true, None)));
    };
    let entry = pay.entry(st);
    if entry[lsv].is_zero() {
        return Ok(Some((
            Some(Nat::ZERO),
            false,
            false,
            Some((Nat::ZERO, entry)),
        )));
    }
    let pay_summary = get_or_build_region_summary(pool, &pay.region);
    let absorbing = absorbing || pay_summary.is_absorbing(lsv);
    if !absorbing && pay.region.width <= 24 {
        if let Some((hit, uncond_never, clk_never)) =
            build_support_orbit(pool, &pay.region, &entry, lsv)
                .and_then(|o| clk.sampled(&o, prefix))
        {
            return Ok(Some((hit, uncond_never, clk_never, None)));
        }
    }
    let limit = clk.ticks(prefix);
    if limit.is_zero() {
        return Ok(Some((None, false, false, Some((Nat::ZERO, entry)))));
    }
    let (mut prior, mut tick, mut cur) = (Nat::ZERO, Nat::ZERO, entry);
    for _ in 0..5 {
        let rem = limit.sub_checked(&tick).unwrap();
        if rem.is_zero() {
            return Ok(Some((None, false, false, Some((tick, cur)))));
        }
        let res = match eval_call_fast(pool, &pay.region, &cur, &rem, Some(lsv)) {
            Ok(r) => r,
            Err(EvalError::Budget(_)) => return Ok(None),
            Err(e) => return Err(e),
        };
        if !res.terminated {
            let uncond = matches!(res.first_zero, StopResult::Never) && tick.is_zero();
            return Ok(Some((None, uncond, uncond, Some((limit, res.values)))));
        }
        let wanted = tick.add_ref(&res.steps);
        let Some(root) = clk.first(&wanted, prefix, &prior, Some(&limit)) else {
            return Ok(Some((None, false, false, None)));
        };
        let actual = clk.ticks(&root);
        if actual == wanted {
            return Ok(Some((Some(root), false, false, Some((actual, res.values)))));
        }
        if absorbing {
            return Ok(Some((Some(root), false, false, None)));
        }
        let dt = actual.sub_checked(&tick).unwrap();
        cur = eval_call_fast(pool, &pay.region, &cur, &dt, None)?.values;
        if cur[lsv].is_zero() {
            return Ok(Some((Some(root), false, false, Some((actual, cur)))));
        }
        if actual == limit {
            return Ok(Some((None, false, false, Some((limit, cur)))));
        }
        (prior, tick) = (root, actual);
    }
    Ok(None)
}

fn finish_split(
    vals: Vec<Nat>,
    total: Nat,
    sv: Option<usize>,
    found: bool,
    proven_never: bool,
) -> EvalResult {
    let first_zero = if found {
        StopResult::Found(total.clone())
    } else if sv.is_none() || proven_never {
        StopResult::Never
    } else {
        StopResult::UpTo(total.clone())
    };
    EvalResult {
        values: vals,
        steps: total,
        first_zero,
        terminated: found,
    }
}

/// Core-vs-payload feedback split with guard-cut clipping.
/// Returns `Ok(Some((res, true)))` on completion or `Ok(Some((dummy, false)))` on partial prefix.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_run_split(
    pool: &mut Pool,
    region: &RegionIr,
    state: &mut [Nat],
    done: &mut Nat,
    rem: &mut Nat,
    sv: Option<usize>,
    budget: &BitBudget,
    require_payloads: bool,
) -> Result<Option<(EvalResult, bool)>, EvalError> {
    if rem.to_u64().is_some_and(|t| t < 8) {
        return Ok(None);
    }
    let dmask = pool.hier_dispatch_mask(region.ir_hash);
    if (dmask & DISPATCH_NO_FEEDBACK_SPLIT) != 0
        || (require_payloads && (dmask & DISPATCH_NO_EARLY_SPLIT) != 0)
    {
        return Ok(None);
    }
    let Some(plan) = profile_split(region) else {
        pool.set_hier_dispatch_flag(
            region.ir_hash,
            DISPATCH_NO_FEEDBACK_SPLIT | DISPATCH_NO_EARLY_SPLIT,
        );
        return Ok(None);
    };
    if require_payloads && plan.payloads.is_empty() {
        pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_EARLY_SPLIT);
        return Ok(None);
    }
    let (mut cur, mut elapsed, mut pieces) = (state.to_vec(), Nat::ZERO, 0usize);
    while pieces < 3 {
        let remaining = rem.sub_checked(&elapsed).unwrap();
        if remaining.is_zero() {
            break;
        }
        let Some((len, first, second, pays, core_forever)) =
            affine_core(&plan.core, &plan.reads, &cur, &remaining)
        else {
            break;
        };
        pieces += 1;
        let clocks: Vec<PaidClock> = plan
            .payloads
            .iter()
            .map(|p| p.affine_clock(&pays))
            .collect();
        let (mut prefix, did_cut, never_cut) = match eval_cut(pool, &plan, &cur, &clocks, &len)? {
            CutOutcome::Decline => break,
            CutOutcome::NeverCut => (len, false, true),
            CutOutcome::NoCut => (len, false, false),
            CutOutcome::Cut(c) => (c.sub_u64_checked(1).unwrap(), true, false),
        };
        let regime_forever = core_forever && !did_cut && never_cut;
        let mut found = false;
        let mut proven_never = false;
        let mut cached_pay: Option<(usize, Nat, Vec<Nat>)> = None;
        if let (Some(stop), false) = (sv, prefix.is_zero()) {
            if let Some(oi) = plan
                .payloads
                .iter()
                .position(|p| ((p.sources >> stop) & 1) != 0)
            {
                let abs = ((plan.payloads[oi].targets >> stop) & 1) == 0;
                let Some((hit, uncond_never, clk_never, eval_cache)) = sample_payload_stop(
                    pool,
                    &plan.payloads[oi],
                    &clocks[oi],
                    &cur,
                    &prefix,
                    stop,
                    abs,
                )?
                else {
                    break;
                };
                if let Some((ct, cv)) = eval_cache {
                    cached_pay = Some((oi, ct, cv));
                }
                if let Some(d) = hit.filter(|d| d <= &prefix) {
                    (prefix, found) = (d, true);
                } else if uncond_never || (clk_never && regime_forever) {
                    proven_never = true;
                }
            } else {
                let poly = NewtonPoly {
                    c: vec![
                        Z::from_nat(&cur[stop]),
                        first[stop].clone(),
                        second[stop].clone(),
                    ],
                };
                match poly_sv_check(&poly, &prefix) {
                    (Some(d), _, _) if d <= prefix => (prefix, found) = (d, true),
                    (None, Some(h), _) if h < prefix => break,
                    (None, None, true) if regime_forever => proven_never = true,
                    _ => {}
                }
            }
        }
        if !prefix.is_zero() {
            let pz = Z::from_nat(&prefix);
            let pairs = Z::from_nat(
                &prefix
                    .mul_ref(&prefix.sub_u64_checked(1).unwrap_or(Nat::ZERO))
                    .div_rem_u64(2)
                    .0,
            );
            let mut out: Vec<Nat> = cur
                .iter()
                .zip(&first)
                .zip(&second)
                .map(|((x, d), c)| {
                    Z::from_nat(x)
                        .add_ref(&d.mul_ref(&pz))
                        .add_ref(&c.mul_ref(&pairs))
                        .to_nat()
                        .expect("nonneg split")
                })
                .collect();
            for (pi, (pay, clk)) in plan.payloads.iter().zip(&clocks).enumerate() {
                let ticks = clk.ticks(&prefix);
                if !ticks.is_zero() {
                    let entry = pay.entry(&cur);
                    let vals = match &cached_pay {
                        Some((ci, ct, cv)) if *ci == pi && ct == &ticks => cv.clone(),
                        _ => eval_call_fast(pool, &pay.region, &entry, &ticks, None)?.values,
                    };
                    for ((&v, val), start) in pay.coords.iter().zip(vals).zip(entry.iter()) {
                        if ((pay.writes >> v) & 1) != 0 {
                            if ((plan.shared >> v) & 1) != 0 {
                                out[v].add_assign_owned(
                                    &val.sub_checked(start).expect("shared sink"),
                                );
                            } else {
                                out[v] = val;
                            }
                        }
                    }
                }
            }
            check_state_budget(&out, budget)?;
            (cur, elapsed) = (out, elapsed.add_ref(&prefix));
        }
        if found || &elapsed == rem {
            state.clone_from_slice(&cur);
            (*done, *rem) = (done.add_ref(&elapsed), rem.sub_checked(&elapsed).unwrap());
            return Ok(Some((
                finish_split(cur, done.clone(), sv, found, proven_never),
                true,
            )));
        }
        if did_cut {
            step_region_with_pool(pool, region, &mut cur)?;
            check_state_budget(&cur, budget)?;
            elapsed = elapsed.add_u64(1);
            let hit = sv.is_some_and(|s| cur[s].is_zero());
            if hit || &elapsed == rem {
                state.clone_from_slice(&cur);
                (*done, *rem) = (done.add_ref(&elapsed), rem.sub_checked(&elapsed).unwrap());
                return Ok(Some((
                    finish_split(cur, done.clone(), sv, hit, false),
                    true,
                )));
            }
        }
    }
    if pieces > 0 && elapsed > Nat::ONE {
        state.clone_from_slice(&cur);
        (*done, *rem) = (done.add_ref(&elapsed), rem.sub_checked(&elapsed).unwrap());
        return Ok(Some((
            finish_split(Vec::new(), Nat::ZERO, None, false, false),
            false,
        )));
    }
    Ok(None)
}
