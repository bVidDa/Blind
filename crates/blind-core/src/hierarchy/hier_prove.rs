//! Hierarchical (`depth >= 1`) non-termination proof discovery & independent micro-verification.
//!
//! Lifts `Blind`'s formal `ProofCertificate` engine to arbitrary nested `CALL` regions
//! (`RegionIr` with `has_calls == true`), supporting 3 sound, zero-float, independently verified
//! proof strategies:
//! 1. `NoReachableConsumer`: exact recursive monotone support closure across `FlatBlock` ops
//!    and `CallNode` headers/bodies proving no reachable op or `CALL` timer consumes `stop_var`.
//! 2. `PeriodicOrbit`: exact finite-lasso / fixed-point witness via bounded literal `RegionIr`
//!    execution (`runSteps (prefix + period) init == runSteps prefix init` with `x[sv] > 0`).
//! 3. `RecurrentGuardLock`: after `1..=16` literal `RegionIr` passes with `x[sv] > 0`, no
//!    reachable op or `CALL` timer consumes `stop_var`.

use blind_bigint::{BitBudget, Nat};
use blind_ir::{RegionIr, RegionItem};
use rustc_hash::FxHashMap;

use crate::hierarchy::compositional_prove::{try_prove_compositional_hier, verify_hier_its_cert};
use crate::hierarchy::hier_slice::{try_prove_hier_sink_sliced, verify_hier_sink_slice_cert};
use crate::hierarchy::multiloc_prove::{try_prove_hier_multiloc, verify_hier_multiloc_cert};
use crate::l0::hier_past_basin::{
    try_prove_never_hier_backward_basin, verify_hier_backward_basin_cert,
};
use crate::l0::periodic_orbit::{PeriodicOrbitCert, MAX_PERIODIC_PERIOD};
use crate::literal::{eval_region_literal, exec_op_nat};
use crate::proof_cert::{
    prove_never_certificate, verify_proof_certificate, ProofAxiom, ProofCertificate, ProofError,
};

const MAX_HIER_DETECT_STEPS: usize = 128;
const MAX_HIER_DETECT_INIT_BITS: u64 = 128;
const DETECT_BIT_HEADROOM: u64 = 512;
const VERIFY_BIT_HEADROOM: u64 = 16_384;
const DETECT_WORK_FUEL: u64 = 65_536;
const VERIFY_WORK_FUEL: u64 = 262_144;
const MAX_HIER_GUARD_LOCK_PREFIX: usize = 16;
const MAX_HIER_PERIODIC_PREFIX: usize = 256;

/// Deterministic structural instruction count of a `RegionIr` (equals `ops.len()` for flat regions).
#[must_use]
pub fn region_ops_count(region: &RegionIr) -> usize {
    if let Some(ops) = region.flat_ops() {
        return ops.len();
    }
    region
        .items
        .iter()
        .map(|item| match item {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + region_ops_count(child),
        })
        .sum()
}

/// Compute the exact monotone Boolean support closure `can_pos[0..region.width]` from `state`:
/// every coordinate `v` with `!can_pos[v]` is provably invariant at `0` across all future sub-steps
/// and nested `CALL` iterations.
#[must_use]
pub fn region_support_closure(region: &RegionIr, state: &[Nat]) -> Vec<bool> {
    let mut can_pos: Vec<bool> = (0..region.width).map(|v| !state[v].is_zero()).collect();
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    loop {
        let mut changed = false;
        propagate_support(region, &id_map, &mut can_pos, &mut changed);
        if !changed {
            break;
        }
    }
    can_pos
}

fn op_active(op: &blind_ir::CompactOp, map: &[u32], can_pos: &[bool]) -> bool {
    op.src_slice()
        .iter()
        .all(|&v| can_pos[map[v as usize] as usize])
        && op
            .guard_slice()
            .iter()
            .all(|&g| can_pos[map[g as usize] as usize])
}

fn propagate_support(region: &RegionIr, map: &[u32], can_pos: &mut [bool], changed: &mut bool) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if !op_active(op, map, can_pos) {
                        continue;
                    }
                    for &t in op.target_slice() {
                        let rt = map[t as usize] as usize;
                        if !can_pos[rt] {
                            can_pos[rt] = true;
                            *changed = true;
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
            } => {
                let tr = map[*timer as usize] as usize;
                if can_pos[tr] && guard.is_none_or(|g| can_pos[map[g as usize] as usize]) {
                    if let Some(cv) = *counter {
                        let cr = map[cv as usize] as usize;
                        if !can_pos[cr] {
                            can_pos[cr] = true;
                            *changed = true;
                        }
                    }
                    let sub_map: Vec<u32> =
                        local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                    propagate_support(child, &sub_map, can_pos, changed);
                }
            }
        }
    }
}

/// Return `true` iff any reachable `FlatBlock` op has `stop_var` as a source OR any reachable
/// `CallNode` has `stop_var` as its `timer` (recursively across all nested `CALL` bodies).
#[must_use]
pub fn region_has_reachable_consumer(region: &RegionIr, can_pos: &[bool], stop_var: usize) -> bool {
    let id_map: Vec<u32> = (0..region.width as u32).collect();
    has_reachable_consumer_rec(region, &id_map, can_pos, stop_var)
}

fn has_reachable_consumer_rec(
    region: &RegionIr,
    map: &[u32],
    can_pos: &[bool],
    stop_var: usize,
) -> bool {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if ops.iter().any(|op| {
                    op_active(op, map, can_pos)
                        && op
                            .src_slice()
                            .iter()
                            .any(|&v| map[v as usize] as usize == stop_var)
                }) {
                    return true;
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                child,
                local_to_parent,
                ..
            } => {
                let tr = map[*timer as usize] as usize;
                if can_pos[tr] && guard.is_none_or(|g| can_pos[map[g as usize] as usize]) {
                    if tr == stop_var {
                        return true;
                    }
                    let sub_map: Vec<u32> =
                        local_to_parent.iter().map(|&pv| map[pv as usize]).collect();
                    if has_reachable_consumer_rec(child, &sub_map, can_pos, stop_var) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Fuel- and bit-bounded exact literal pass of a `RegionIr` (explicit stack, identical semantics
/// to `literal::step_region_literal`, aborting cleanly before hanging on huge `CALL` timers).
pub(crate) fn step_region_bounded(
    root: &RegionIr,
    state: &mut [Nat],
    fuel: &mut u64,
    bit_cap: u64,
) -> Result<(), ()> {
    struct CallInfo {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        budget: Nat,
        done: Nat,
    }
    struct Frame<'a> {
        region: &'a RegionIr,
        idx: usize,
        map: Vec<u32>,
        call: Option<CallInfo>,
    }

    let check_bits = |st: &[Nat]| {
        (!st.iter().any(|v| v.bit_len() > bit_cap))
            .then_some(())
            .ok_or(())
    };
    let mut stack = vec![Frame {
        region: root,
        idx: 0,
        map: (0..root.width as u32).collect(),
        call: None,
    }];

    while let Some(frame) = stack.last_mut() {
        if frame.idx == frame.region.items.len() {
            if let Some(info) = &mut frame.call {
                *fuel = fuel.checked_sub(1).ok_or(())?;
                info.done = info.done.add_u64(1);
                if info.done < info.budget
                    && info.guard.is_none_or(|g| !state[g as usize].is_zero())
                {
                    frame.idx = 0;
                    continue;
                }
                let done = info.done.clone();
                state[info.timer as usize].sub_assign_ref(&done);
                if let Some(c) = info.counter {
                    state[c as usize].add_assign_owned(&done);
                }
                check_bits(state)?;
            }
            stack.pop();
            continue;
        }

        let idx = frame.idx;
        frame.idx += 1;
        match &frame.region.items[idx] {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    *fuel = fuel.checked_sub(1).ok_or(())?;
                    exec_op_nat(&op.remap(&frame.map), state);
                }
                check_bits(state)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let timer_r = frame.map[*timer as usize];
                let guard_r = guard.map(|g| frame.map[g as usize]);
                let counter_r = counter.map(|c| frame.map[c as usize]);
                let budget = state[timer_r as usize].clone();
                if budget.is_zero() || guard_r.is_some_and(|g| state[g as usize].is_zero()) {
                    continue;
                }
                let child_map: Vec<u32> = local_to_parent
                    .iter()
                    .map(|&pv| frame.map[pv as usize])
                    .collect();
                stack.push(Frame {
                    region: child,
                    idx: 0,
                    map: child_map,
                    call: Some(CallInfo {
                        timer: timer_r,
                        guard: guard_r,
                        counter: counter_r,
                        budget,
                        done: Nat::ZERO,
                    }),
                });
            }
        }
    }
    Ok(())
}

/// Step `steps` exact literal passes from `initial`, checking `fuel`, `bit_cap`, `st[sv] > 0`,
/// and exact agreement with `eval_region_literal`.
pub(crate) fn advance_checked(
    region: &RegionIr,
    start: &[Nat],
    steps: usize,
    stop_var: usize,
    fuel: &mut u64,
    bit_cap: u64,
) -> Result<Vec<Nat>, ()> {
    let mut st = start.to_vec();
    let bgt = BitBudget {
        max_value_bits: Some(bit_cap),
        ..BitBudget::unbounded()
    };
    for _ in 0..steps {
        let mut probe = st.clone();
        step_region_bounded(region, &mut probe, fuel, bit_cap)?;
        let lit = eval_region_literal(region, &st, &Nat::ONE, None, &bgt).map_err(|_| ())?;
        if lit.values != probe || probe[stop_var].is_zero() {
            return Err(());
        }
        st = probe;
    }
    Ok(st)
}

fn try_detect_hier_periodic_orbit(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<PeriodicOrbitCert> {
    let init_max_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    if init_max_bits > MAX_HIER_DETECT_INIT_BITS {
        return None;
    }
    let bit_cap = init_max_bits.saturating_add(DETECT_BIT_HEADROOM);
    let (mut fuel, mut st) = (DETECT_WORK_FUEL, initial.to_vec());
    let mut seen: FxHashMap<Vec<Nat>, usize> = FxHashMap::default();
    seen.reserve(32);
    seen.insert(st.clone(), 0);

    for step in 1..=MAX_HIER_DETECT_STEPS {
        step_region_bounded(region, &mut st, &mut fuel, bit_cap).ok()?;
        if st[stop_var].is_zero() {
            return None;
        }
        if let Some(&prefix_steps) = seen.get(&st) {
            return Some(PeriodicOrbitCert {
                stop_var,
                prefix_steps,
                period: step - prefix_steps,
            });
        }
        seen.insert(st.clone(), step);
    }
    None
}

fn try_detect_hier_guard_lock(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<usize> {
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(DETECT_BIT_HEADROOM * 4);
    let (mut fuel, mut st) = (DETECT_WORK_FUEL, initial.to_vec());
    for k in 1..=MAX_HIER_GUARD_LOCK_PREFIX {
        step_region_bounded(region, &mut st, &mut fuel, bit_cap).ok()?;
        if st[stop_var].is_zero() {
            return None;
        }
        let can_pos = region_support_closure(region, &st);
        if !region_has_reachable_consumer(region, &can_pos, stop_var) {
            return Some(k);
        }
    }
    None
}

/// Discover and independently verify a formal `ProofCertificate` proving that `stop_var`
/// never reaches `0` for ANY `RegionIr` (flat L0/D0 OR hierarchical `depth >= 1` `CALL`).
#[must_use]
pub fn prove_never_region_certificate(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    pid: Option<&Nat>,
) -> Option<ProofCertificate> {
    if let Some(ops) = region.flat_ops() {
        return prove_never_certificate(ops, region.width, initial, stop_var, pid);
    }
    if region.width == 0
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }

    let can_pos = region_support_closure(region, initial);
    let axiom = if !region_has_reachable_consumer(region, &can_pos, stop_var) {
        ProofAxiom::NoReachableConsumer
    } else if let Some(po) = try_detect_hier_periodic_orbit(region, initial, stop_var) {
        ProofAxiom::PeriodicOrbit(po)
    } else if let Some(prefix_steps) = try_detect_hier_guard_lock(region, initial, stop_var) {
        ProofAxiom::RecurrentGuardLock { prefix_steps }
    } else if let Some(hier_its) = try_prove_compositional_hier(region, initial, stop_var) {
        ProofAxiom::HierarchicalItsSummary(hier_its)
    } else if let Some(hier_ml) = try_prove_hier_multiloc(region, initial, stop_var) {
        ProofAxiom::HierarchicalMultiLocIts(hier_ml)
    } else if let Some(hbb) = try_prove_never_hier_backward_basin(region, initial, stop_var) {
        ProofAxiom::HierBackwardBasin(hbb)
    } else {
        try_prove_hier_sink_sliced(region, initial, stop_var)?
    };

    let cert = ProofCertificate {
        pid: pid.map(Nat::to_decimal_string),
        width: region.width,
        stop_var,
        initial: initial.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(region),
        axiom,
    };
    verify_proof_region_certificate(region, initial, &cert)
        .ok()
        .map(|()| cert)
}

/// Independent micro-verifier for any `RegionIr` (flat L0/D0 OR hierarchical `depth >= 1` `CALL`).
pub fn verify_proof_region_certificate(
    region: &RegionIr,
    initial: &[Nat],
    cert: &ProofCertificate,
) -> Result<(), ProofError> {
    if let Some(ops) = region.flat_ops() {
        return verify_proof_certificate(ops, region.width, initial, cert);
    }
    if region.width == 0
        || cert.width != region.width
        || cert.ops_count != region_ops_count(region)
        || initial.len() != region.width
        || cert.stop_var >= region.width
    {
        return Err(ProofError::DimensionMismatch);
    }
    let sv = cert.stop_var;
    if initial[sv].is_zero() {
        return Err(ProofError::InitialZero);
    }
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(VERIFY_BIT_HEADROOM);
    let mut fuel = VERIFY_WORK_FUEL;

    match &cert.axiom {
        ProofAxiom::NoReachableConsumer => {
            let can_pos = region_support_closure(region, initial);
            if region_has_reachable_consumer(region, &can_pos, sv) {
                return Err(ProofError::ConsumerReachable);
            }
            Ok(())
        }
        ProofAxiom::RecurrentGuardLock { prefix_steps } => {
            if *prefix_steps > MAX_HIER_GUARD_LOCK_PREFIX {
                return Err(ProofError::InvalidGuardLock);
            }
            let st = advance_checked(region, initial, *prefix_steps, sv, &mut fuel, bit_cap)
                .map_err(|()| ProofError::InvalidGuardLock)?;
            let can_pos = region_support_closure(region, &st);
            if region_has_reachable_consumer(region, &can_pos, sv) {
                return Err(ProofError::InvalidGuardLock);
            }
            Ok(())
        }
        ProofAxiom::PeriodicOrbit(po) => {
            if po.stop_var != sv
                || po.period == 0
                || po.period > MAX_PERIODIC_PERIOD
                || po.prefix_steps > MAX_HIER_PERIODIC_PREFIX
            {
                return Err(ProofError::InvalidPeriodicOrbitCertificate);
            }
            let anchor = advance_checked(region, initial, po.prefix_steps, sv, &mut fuel, bit_cap)
                .map_err(|()| ProofError::InvalidPeriodicOrbitCertificate)?;
            let end = advance_checked(region, &anchor, po.period, sv, &mut fuel, bit_cap)
                .map_err(|()| ProofError::InvalidPeriodicOrbitCertificate)?;
            (end == anchor)
                .then_some(())
                .ok_or(ProofError::InvalidPeriodicOrbitCertificate)
        }
        ProofAxiom::HierarchicalItsSummary(hier_its) => {
            verify_hier_its_cert(region, initial, sv, hier_its)
        }
        ProofAxiom::HierarchicalMultiLocIts(hier_ml) => {
            verify_hier_multiloc_cert(region, initial, sv, hier_ml)
        }
        ProofAxiom::HierSinkProjected { kept_vars, inner } => {
            verify_hier_sink_slice_cert(region, initial, sv, kept_vars, inner)
        }
        ProofAxiom::HierBackwardBasin(hbb) => {
            if hbb.stop_var != sv || !verify_hier_backward_basin_cert(region, initial, hbb) {
                return Err(ProofError::InvalidHierBackwardBasinCertificate);
            }
            Ok(())
        }
        _ => Err(ProofError::DimensionMismatch),
    }
}
