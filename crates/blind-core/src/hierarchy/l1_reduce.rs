//! Exact symbolic `L1 -> L0` reduction and zero-axiom Lean 4.37.0 equivalence certification
//! (Wave 69).
//!
//! NEVER uses `behavioral_hash` as equivalence (which has spurious collisions on `timer == 0` /
//! `guard == 0` states). Provides 4 provably sound symbolic regimes:
//! 1. [`L1ReduceRegime::DeadCallElim`]: 0 extra vars, exact 1-pass equivalence via prefix `must_zero`.
//! 2. [`L1ReduceRegime::IdempotentPreGuard`]: 0 extra vars, exact 1-pass equivalence over all `N^W`.
//! 3. [`L1ReduceRegime::IdempotentGuardRelay`]: +1 relay var `r` (initially/finally `0`), exact 1-pass equivalence.
//! 4. [`L1ReduceRegime::StutteringFlatten`]: +2 vars `(one, active)`, exact `1 L1 == k + 1` L0 passes.
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use serde::{ser::SerializeSeq, Serialize, Serializer};
use smallvec::SmallVec;

use crate::hierarchy::compositional_prove::{
    body_is_noop_under_zeros, compute_body_must_zero, extract_flat_call_ops, ops_write_var,
};
use crate::hierarchy::l1_flatten::flatten_l1_to_l0;

mod lean4;
mod lean4_multi;
mod lean4_peel;
mod lean4_stutter;
pub mod peel;

pub use lean4::{emit_lean4_l1_reduce, emit_lean4_peel_or_level};
pub use lean4_peel::{
    emit_lean4_call_peel, emit_lean4_iter_body_sim_lemmas, emit_lean4_level_reduce,
};
pub use peel::{
    peel_call_pass1, reduce_level_bottom_up, reduce_level_step, reduce_one_pass_l1,
    CallPeelReduction, ExactOnePassKind, LevelReduction, PeeledCallInfo,
};

#[derive(Serialize)]
struct CompactOpJson<'a> {
    sources: &'a [u32],
    guards: &'a [u32],
    targets: &'a [u32],
}

fn serialize_compact_ops<S: Serializer>(ops: &[CompactOp], ser: S) -> Result<S::Ok, S::Error> {
    let mut seq = ser.serialize_seq(Some(ops.len()))?;
    for op in ops {
        seq.serialize_element(&CompactOpJson {
            sources: op.src_slice(),
            guards: op.guard_slice(),
            targets: op.target_slice(),
        })?;
    }
    seq.end()
}

/// Provable exact reduction regime from `L1` (`depth == 1`) to flat `L0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum L1ReduceRegime {
    /// 0 extra vars, exact 1-pass equivalence (dead `CallNode` eliminated).
    DeadCallElim,
    /// 0 extra vars, exact 1-pass equivalence over all `N^W` (idempotent body pre-guarded by `{timer} U guard`).
    IdempotentPreGuard,
    /// +1 temporary relay var `r` (starts and ends at `0` on every pass), exact 1-pass equivalence.
    IdempotentGuardRelay,
    /// +2 phase vars `(one, active)`, exact `1 L1 pass == k + 1` flat `L0` passes.
    StutteringFlatten,
}

/// Exact symbolic `L1 -> L0` reduction witness.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct L1Reduction {
    pub regime: L1ReduceRegime,
    #[serde(serialize_with = "serialize_compact_ops")]
    pub flat_ops: Vec<CompactOp>,
    pub flat_width: usize,
    pub orig_to_flat: Vec<usize>,
    pub extra_vars: usize,
    pub phase_one_var: Option<usize>,
    pub phase_active_var: Option<usize>,
    pub pid_dec: Option<String>,
}

impl L1Reduction {
    /// Returns `true` iff this reduction has exact 1-pass equivalence on all `N^W`
    /// (`DeadCallElim`, `IdempotentPreGuard`, or `IdempotentGuardRelay` with relay var `r = 0`).
    #[must_use]
    pub fn is_exact_one_pass(&self) -> bool {
        matches!(
            self.regime,
            L1ReduceRegime::DeadCallElim
                | L1ReduceRegime::IdempotentPreGuard
                | L1ReduceRegime::IdempotentGuardRelay
        )
    }

    /// Flat coordinate index of the temporary relay variable `r` (initially/finally `0`) when
    /// `self.regime == L1ReduceRegime::IdempotentGuardRelay`.
    #[must_use]
    pub fn relay_var(&self) -> Option<usize> {
        if self.regime != L1ReduceRegime::IdempotentGuardRelay
            || self.flat_width != self.orig_to_flat.len() + 1
        {
            return None;
        }
        (0..self.flat_width).find(|fv| !self.orig_to_flat.contains(fv))
    }

    /// Lift an `L1` state `init[0..orig_width]` into the reduced `L0` state space.
    #[must_use]
    pub fn map_initial(&self, init: &[Nat]) -> Option<Vec<Nat>> {
        if init.len() != self.orig_to_flat.len() {
            return None;
        }
        let mut flat = vec![Nat::ZERO; self.flat_width];
        for (ov, val) in init.iter().enumerate() {
            let fv = *self.orig_to_flat.get(ov)?;
            if fv >= self.flat_width {
                return None;
            }
            flat[fv] = val.clone();
        }
        if let (Some(one), Some(act)) = (self.phase_one_var, self.phase_active_var) {
            if one >= self.flat_width || act >= self.flat_width {
                return None;
            }
            flat[one] = Nat::ONE;
            flat[act] = Nat::ZERO;
        }
        Some(flat)
    }

    /// Project a reduced `L0` state back to original `L1` variable coordinates.
    #[must_use]
    pub fn project_state(&self, flat_state: &[Nat]) -> Option<Vec<Nat>> {
        if flat_state.len() != self.flat_width {
            return None;
        }
        self.orig_to_flat
            .iter()
            .map(|&fv| flat_state.get(fv).cloned())
            .collect()
    }
}

pub(super) fn propagate_must_zero(ops: &[CompactOp], z: &mut [bool]) {
    for op in ops {
        if op.src_slice().iter().any(|&s| z[s as usize])
            || op.guard_slice().iter().any(|&g| z[g as usize])
        {
            continue;
        }
        for &t in op.target_slice() {
            z[t as usize] = false;
        }
        if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
            let s = op.sources[0];
            if !op.target_slice().contains(&s) {
                z[s as usize] = true;
            }
        }
    }
}

pub(super) fn is_valid_tipl_op(op: &CompactOp, width: usize) -> bool {
    if !(1..=2).contains(&op.nsrc) || op.nguard > 2 || op.ntarget > 2 {
        return false;
    }
    let mut seen: SmallVec<[u32; 6]> = SmallVec::new();
    for &v in op
        .src_slice()
        .iter()
        .chain(op.guard_slice())
        .chain(op.target_slice())
    {
        if (v as usize) >= width || seen.contains(&v) {
            return false;
        }
        seen.push(v);
    }
    true
}

fn no_target_feeds_read(ops: &[CompactOp]) -> bool {
    let mut reads: SmallVec<[u32; 16]> = SmallVec::new();
    for op in ops {
        for &v in op.src_slice().iter().chain(op.guard_slice()) {
            if !reads.contains(&v) {
                reads.push(v);
            }
        }
    }
    ops.iter()
        .all(|op| op.target_slice().iter().all(|t| !reads.contains(t)))
}

pub(super) fn sorted_compact_op(srcs: &[u32], guards: &[u32], targets: &[u32]) -> CompactOp {
    let sort2 = |xs: &[u32]| {
        let mut a = [0u32; 2];
        for (i, &v) in xs.iter().enumerate() {
            a[i] = v;
        }
        if xs.len() == 2 && a[0] > a[1] {
            a.swap(0, 1);
        }
        a
    };
    CompactOp {
        sources: sort2(srcs),
        guards: sort2(guards),
        targets: sort2(targets),
        nsrc: srcs.len() as u8,
        nguard: guards.len() as u8,
        ntarget: targets.len() as u8,
    }
}

fn op_to_node(op: &CompactOp) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(op.src_slice()),
        SmallVec::from_slice(op.guard_slice()),
        SmallVec::from_slice(op.target_slice()),
    ))
}

fn finalize_exact_one_pass(
    raw_ops: Vec<CompactOp>,
    orig_w: usize,
    extra_vars: usize,
    regime: L1ReduceRegime,
) -> Option<L1Reduction> {
    let flat_w = orig_w + extra_vars;
    if raw_ops.is_empty() {
        return None;
    }
    let nodes: Vec<Node> = raw_ops.iter().map(op_to_node).collect();
    if let Ok((pid, order)) = encode(&nodes, &Limits::l0()) {
        if order.len() <= flat_w && order.iter().all(|&v| (v as usize) < flat_w) {
            let mut full_order: Vec<u32> = Vec::with_capacity(flat_w);
            let mut seen = vec![false; flat_w];
            for &v in &order {
                if seen[v as usize] {
                    return None;
                }
                seen[v as usize] = true;
                full_order.push(v);
            }
            for (v, &was_seen) in seen.iter().enumerate() {
                if !was_seen {
                    full_order.push(v as u32);
                }
            }
            let mut inv = vec![0u32; flat_w];
            for (fi, &ov) in full_order.iter().enumerate() {
                inv[ov as usize] = fi as u32;
            }
            return Some(L1Reduction {
                regime,
                flat_ops: raw_ops.iter().map(|op| op.remap(&inv)).collect(),
                flat_width: flat_w,
                orig_to_flat: inv[..orig_w].iter().map(|&v| v as usize).collect(),
                extra_vars,
                phase_one_var: None,
                phase_active_var: None,
                pid_dec: Some(pid.to_decimal_string()),
            });
        }
    }
    Some(L1Reduction {
        regime,
        flat_ops: raw_ops,
        flat_width: flat_w,
        orig_to_flat: (0..orig_w).collect(),
        extra_vars,
        phase_one_var: None,
        phase_active_var: None,
        pid_dec: None,
    })
}

pub(super) fn try_dead_call_elim(region: &RegionIr) -> Option<L1Reduction> {
    let mut must_zero = vec![false; region.width];
    let mut raw_ops: Vec<CompactOp> = Vec::new();
    let mut eliminated = 0usize;
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !ops.iter().all(|op| is_valid_tipl_op(op, region.width)) {
                    return None;
                }
                propagate_must_zero(ops, &mut must_zero);
                raw_ops.extend_from_slice(ops);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let body = extract_flat_call_ops(
                    region.width,
                    *timer,
                    *guard,
                    *counter,
                    child,
                    local_to_parent,
                )?;
                if !body.iter().all(|op| is_valid_tipl_op(op, region.width)) {
                    return None;
                }
                let dead =
                    must_zero[*timer as usize] || guard.is_some_and(|g| must_zero[g as usize]);
                if !dead {
                    return None;
                }
                eliminated += 1;
            }
        }
    }
    if eliminated == 0 || raw_ops.is_empty() {
        return None;
    }
    finalize_exact_one_pass(raw_ops, region.width, 0, L1ReduceRegime::DeadCallElim)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum IdempKind {
    MustZero,
    NoTargetFeedsRead,
}

pub(super) fn classify_idempotent_body(body_ops: &[CompactOp], width: usize) -> Option<IdempKind> {
    if body_ops.is_empty() {
        return None;
    }
    if no_target_feeds_read(body_ops) {
        return Some(IdempKind::NoTargetFeedsRead);
    }
    let mz = compute_body_must_zero(body_ops, width);
    body_is_noop_under_zeros(body_ops, &mz).then_some(IdempKind::MustZero)
}

pub(super) struct SingleCallSplit {
    pub(super) pre_ops: Vec<CompactOp>,
    pub(super) timer: u32,
    pub(super) guard: Option<u32>,
    pub(super) counter: Option<u32>,
    pub(super) body_ops: Vec<CompactOp>,
    pub(super) post_ops: Vec<CompactOp>,
}

pub(super) fn split_single_call(region: &RegionIr) -> Option<SingleCallSplit> {
    let (mut pre_ops, mut post_ops, mut found) = (Vec::new(), Vec::new(), None);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !ops.iter().all(|op| is_valid_tipl_op(op, region.width)) {
                    return None;
                }
                if found.is_none() {
                    pre_ops.extend_from_slice(ops);
                } else {
                    post_ops.extend_from_slice(ops);
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if found.is_some() {
                    return None;
                }
                let body = extract_flat_call_ops(
                    region.width,
                    *timer,
                    *guard,
                    *counter,
                    child,
                    local_to_parent,
                )?;
                if body.is_empty() || !body.iter().all(|op| is_valid_tipl_op(op, region.width)) {
                    return None;
                }
                found = Some((*timer, *guard, *counter, body));
            }
        }
    }
    let (timer, guard, counter, body_ops) = found?;
    Some(SingleCallSplit {
        pre_ops,
        timer,
        guard,
        counter,
        body_ops,
        post_ops,
    })
}

fn try_idempotent_pre_guard_multi(region: &RegionIr) -> Option<L1Reduction> {
    let w = region.width;
    let mut must_zero = vec![false; w];
    let mut raw_ops: Vec<CompactOp> = Vec::new();
    let mut idemp_calls = 0usize;

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !ops.iter().all(|op| is_valid_tipl_op(op, w)) {
                    return None;
                }
                propagate_must_zero(ops, &mut must_zero);
                raw_ops.extend_from_slice(ops);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let body =
                    extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)?;
                if body.is_empty() || !body.iter().all(|op| is_valid_tipl_op(op, w)) {
                    return None;
                }
                if must_zero[*timer as usize] || guard.is_some_and(|g| must_zero[g as usize]) {
                    continue;
                }
                if guard.is_some_and(|g| ops_write_var(&body, g as usize)) {
                    return None;
                }
                classify_idempotent_body(&body, w)?;
                let mut seg = Vec::with_capacity(body.len() + 1);
                for op in &body {
                    let mut g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
                    if !g.contains(timer) {
                        if g.len() >= 2 {
                            return None;
                        }
                        g.push(*timer);
                    }
                    if let Some(gv) = *guard {
                        if !g.contains(&gv) {
                            if g.len() >= 2 {
                                return None;
                            }
                            g.push(gv);
                        }
                    }
                    seg.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
                }
                let hdr_g: SmallVec<[u32; 1]> = (*guard).into_iter().collect();
                let hdr_c: SmallVec<[u32; 1]> = (*counter).into_iter().collect();
                seg.push(sorted_compact_op(&[*timer], &hdr_g, &hdr_c));
                propagate_must_zero(&seg, &mut must_zero);
                raw_ops.extend(seg);
                idemp_calls += 1;
            }
        }
    }
    if idemp_calls == 0 || raw_ops.is_empty() {
        return None;
    }
    finalize_exact_one_pass(raw_ops, w, 0, L1ReduceRegime::IdempotentPreGuard)
}

pub(super) fn try_idempotent_pre_guard(region: &RegionIr) -> Option<L1Reduction> {
    let Some(sp) = split_single_call(region) else {
        return try_idempotent_pre_guard_multi(region);
    };
    if sp
        .guard
        .is_some_and(|g| ops_write_var(&sp.body_ops, g as usize))
    {
        return None;
    }
    classify_idempotent_body(&sp.body_ops, region.width)?;

    let mut raw_ops =
        Vec::with_capacity(sp.pre_ops.len() + sp.body_ops.len() + 1 + sp.post_ops.len());
    raw_ops.extend_from_slice(&sp.pre_ops);
    for op in &sp.body_ops {
        let mut g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
        if !g.contains(&sp.timer) {
            if g.len() >= 2 {
                return None;
            }
            g.push(sp.timer);
        }
        if let Some(gv) = sp.guard {
            if !g.contains(&gv) {
                if g.len() >= 2 {
                    return None;
                }
                g.push(gv);
            }
        }
        raw_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
    }
    let hdr_g: SmallVec<[u32; 1]> = sp.guard.into_iter().collect();
    let hdr_c: SmallVec<[u32; 1]> = sp.counter.into_iter().collect();
    raw_ops.push(sorted_compact_op(&[sp.timer], &hdr_g, &hdr_c));
    raw_ops.extend_from_slice(&sp.post_ops);

    finalize_exact_one_pass(raw_ops, region.width, 0, L1ReduceRegime::IdempotentPreGuard)
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RelayPlan {
    pub(super) relay_src: u32,
    pub(super) relay_is_call_guard: bool,
}

pub(super) fn choose_relay_plan(sp: &SingleCallSplit) -> Option<RelayPlan> {
    if sp
        .guard
        .is_some_and(|g| ops_write_var(&sp.body_ops, g as usize))
    {
        return None;
    }
    // Candidate 1: relay a body guard `g1` not written by `body_ops` (`g1 != timer, cg, counter`).
    let mut cands: SmallVec<[u32; 8]> = SmallVec::new();
    for op in &sp.body_ops {
        for &g in op.guard_slice() {
            if g != sp.timer
                && sp.guard != Some(g)
                && sp.counter != Some(g)
                && !ops_write_var(&sp.body_ops, g as usize)
                && !cands.contains(&g)
            {
                cands.push(g);
            }
        }
    }
    cands.sort_unstable();
    for g1 in cands {
        let fits = sp.body_ops.iter().all(|op| {
            if op.guard_slice().contains(&g1) {
                true
            } else {
                let extra =
                    1 + usize::from(sp.guard.is_some_and(|cg| !op.guard_slice().contains(&cg)));
                (op.nguard as usize) + extra <= 2
            }
        });
        if fits {
            return Some(RelayPlan {
                relay_src: g1,
                relay_is_call_guard: false,
            });
        }
    }
    // Candidate 2: relay `call_guard` itself via `((cg,), (timer,), (r,))`.
    if let Some(cg) = sp.guard {
        let fits = sp
            .body_ops
            .iter()
            .all(|op| op.guard_slice().contains(&cg) || op.nguard <= 1);
        if fits {
            return Some(RelayPlan {
                relay_src: cg,
                relay_is_call_guard: true,
            });
        }
    }
    None
}

pub(super) fn try_idempotent_guard_relay(region: &RegionIr) -> Option<L1Reduction> {
    let sp = split_single_call(region)?;
    classify_idempotent_body(&sp.body_ops, region.width)?;
    let plan = choose_relay_plan(&sp)?;
    let r = region.width as u32;

    let mut raw_ops =
        Vec::with_capacity(sp.pre_ops.len() + sp.body_ops.len() + 3 + sp.post_ops.len());
    raw_ops.extend_from_slice(&sp.pre_ops);

    // 1) Relay load: `((relay_src,), (timer, [cg?]), (r,))`.
    let mut load_g: SmallVec<[u32; 2]> = SmallVec::new();
    load_g.push(sp.timer);
    if !plan.relay_is_call_guard {
        if let Some(cg) = sp.guard {
            load_g.push(cg);
        }
    }
    raw_ops.push(sorted_compact_op(&[plan.relay_src], &load_g, &[r]));

    // 2) Body with `r` substituting `relay_src` (or pre-guarding remaining ops).
    for op in &sp.body_ops {
        let mut g: SmallVec<[u32; 2]> = SmallVec::new();
        if op.guard_slice().contains(&plan.relay_src) {
            for &gv in op.guard_slice() {
                g.push(if gv == plan.relay_src { r } else { gv });
            }
        } else if plan.relay_is_call_guard {
            g.extend_from_slice(op.guard_slice());
            g.push(r);
        } else {
            g.extend_from_slice(op.guard_slice());
            g.push(sp.timer);
            if let Some(cg) = sp.guard {
                if !g.contains(&cg) {
                    g.push(cg);
                }
            }
        }
        raw_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
    }

    // 3) Relay restore: `((r,), (), (relay_src,))` (restores `relay_src`, resets `r = 0`).
    raw_ops.push(sorted_compact_op(&[r], &[], &[plan.relay_src]));

    // 4) Header drain: `((timer,), (cg?,), (counter?,))`.
    let hdr_g: SmallVec<[u32; 1]> = sp.guard.into_iter().collect();
    let hdr_c: SmallVec<[u32; 1]> = sp.counter.into_iter().collect();
    raw_ops.push(sorted_compact_op(&[sp.timer], &hdr_g, &hdr_c));

    raw_ops.extend_from_slice(&sp.post_ops);

    finalize_exact_one_pass(
        raw_ops,
        region.width,
        1,
        L1ReduceRegime::IdempotentGuardRelay,
    )
}

/// Reduce a depth-1 `L1` [`RegionIr`] to an exact flat `L0` program via one of 4 provably sound
/// regimes (`DeadCallElim`, `IdempotentPreGuard`, `IdempotentGuardRelay`, or `StutteringFlatten`).
#[must_use]
pub fn reduce_l1_to_l0(region: &RegionIr) -> Option<L1Reduction> {
    if !region.has_calls || region.depth != 1 || region.width == 0 {
        return None;
    }
    if let Some(red) = try_dead_call_elim(region) {
        return Some(red);
    }
    if let Some(red) = try_idempotent_pre_guard(region) {
        return Some(red);
    }
    if let Some(red) = try_idempotent_guard_relay(region) {
        return Some(red);
    }
    let fl = flatten_l1_to_l0(region)?;
    Some(L1Reduction {
        regime: L1ReduceRegime::StutteringFlatten,
        flat_ops: fl.flat_ops,
        flat_width: fl.flat_width,
        orig_to_flat: fl.orig_to_flat,
        extra_vars: 2,
        phase_one_var: Some(fl.phase_one_var),
        phase_active_var: Some(fl.phase_active_var),
        pid_dec: fl.pid_dec,
    })
}
