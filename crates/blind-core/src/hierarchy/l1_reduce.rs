//! Exact symbolic `L1 -> L0` reduction and zero-axiom Lean 4.36.0 equivalence certification
//! (Wave 69).
//!
//! NEVER uses `behavioral_hash` as equivalence (which has spurious collisions on `timer == 0` /
//! `guard == 0` states). Provides 3 provably sound symbolic regimes:
//! 1. [`L1ReduceRegime::DeadCallElim`]: 0 extra vars, exact 1-pass equivalence via prefix `must_zero`.
//! 2. [`L1ReduceRegime::IdempotentPreGuard`]: 0 extra vars, exact 1-pass equivalence over all `N^W`.
//! 3. [`L1ReduceRegime::StutteringFlatten`]: +2 vars `(one, active)`, exact `1 L1 == k + 1` L0 passes.
//!
//! Zero floating-point arithmetic, `wasm32`-clean.

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use serde::{ser::SerializeSeq, Serialize, Serializer};
use smallvec::SmallVec;

use crate::hierarchy::compositional_prove::{
    body_is_noop_under_zeros, compute_body_must_zero, extract_flat_call_ops,
};
use crate::hierarchy::l1_flatten::flatten_l1_to_l0;

mod lean4;
mod lean4_stutter;

pub use lean4::emit_lean4_l1_reduce;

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
    /// Returns `true` iff this reduction has 0 extra vars and exact 1-pass equivalence on all `N^W`.
    #[must_use]
    pub fn is_exact_one_pass(&self) -> bool {
        matches!(
            self.regime,
            L1ReduceRegime::DeadCallElim | L1ReduceRegime::IdempotentPreGuard
        )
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

fn is_valid_tipl_op(op: &CompactOp, width: usize) -> bool {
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

fn ops_mention_var(ops: &[CompactOp], var: u32) -> bool {
    ops.iter().any(|op| {
        op.src_slice().contains(&var)
            || op.guard_slice().contains(&var)
            || op.target_slice().contains(&var)
    })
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

fn sorted_compact_op(srcs: &[u32], guards: &[u32], targets: &[u32]) -> CompactOp {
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

fn finalize_zero_extra(
    raw_ops: Vec<CompactOp>,
    orig_w: usize,
    regime: L1ReduceRegime,
) -> Option<L1Reduction> {
    if raw_ops.is_empty() {
        return None;
    }
    let nodes: Vec<Node> = raw_ops.iter().map(op_to_node).collect();
    if let Ok((pid, order)) = encode(&nodes, &Limits::l0()) {
        if order.len() <= orig_w && order.iter().all(|&v| (v as usize) < orig_w) {
            let mut full_order: Vec<u32> = Vec::with_capacity(orig_w);
            let mut seen = vec![false; orig_w];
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
            let mut inv = vec![0u32; orig_w];
            for (fi, &ov) in full_order.iter().enumerate() {
                inv[ov as usize] = fi as u32;
            }
            return Some(L1Reduction {
                regime,
                flat_ops: raw_ops.iter().map(|op| op.remap(&inv)).collect(),
                flat_width: orig_w,
                orig_to_flat: inv.iter().map(|&v| v as usize).collect(),
                extra_vars: 0,
                phase_one_var: None,
                phase_active_var: None,
                pid_dec: Some(pid.to_decimal_string()),
            });
        }
    }
    Some(L1Reduction {
        regime,
        flat_ops: raw_ops,
        flat_width: orig_w,
        orig_to_flat: (0..orig_w).collect(),
        extra_vars: 0,
        phase_one_var: None,
        phase_active_var: None,
        pid_dec: None,
    })
}

fn try_dead_call_elim(region: &RegionIr) -> Option<L1Reduction> {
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
    finalize_zero_extra(raw_ops, region.width, L1ReduceRegime::DeadCallElim)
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

fn try_idempotent_pre_guard(region: &RegionIr) -> Option<L1Reduction> {
    let sp = split_single_call(region)?;
    if sp.guard.is_some_and(|g| ops_mention_var(&sp.body_ops, g)) {
        return None;
    }
    let extra_g = 1 + usize::from(sp.guard.is_some());
    if sp
        .body_ops
        .iter()
        .any(|op| (op.nguard as usize) + extra_g > 2)
    {
        return None;
    }
    classify_idempotent_body(&sp.body_ops, region.width)?;

    let mut raw_ops =
        Vec::with_capacity(sp.pre_ops.len() + sp.body_ops.len() + 1 + sp.post_ops.len());
    raw_ops.extend_from_slice(&sp.pre_ops);
    for op in &sp.body_ops {
        let mut g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
        g.push(sp.timer);
        if let Some(gv) = sp.guard {
            g.push(gv);
        }
        raw_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
    }
    let hdr_g: SmallVec<[u32; 1]> = sp.guard.into_iter().collect();
    let hdr_c: SmallVec<[u32; 1]> = sp.counter.into_iter().collect();
    raw_ops.push(sorted_compact_op(&[sp.timer], &hdr_g, &hdr_c));
    raw_ops.extend_from_slice(&sp.post_ops);

    finalize_zero_extra(raw_ops, region.width, L1ReduceRegime::IdempotentPreGuard)
}

/// Reduce a depth-1 `L1` [`RegionIr`] to an exact flat `L0` program via one of 3 provably sound
/// regimes (`DeadCallElim`, `IdempotentPreGuard`, or `StutteringFlatten`).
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
