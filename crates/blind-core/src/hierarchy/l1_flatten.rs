//! Hybrid `L1 -> L0` exact stuttering flattening via the `JZDEC` 1-token phase automaton (Wave 54B).
//!
//! Translates any single-`CALL` `L1` (`depth == 1`, `max_body_guards <= 1`, `width <= 10`,
//! clean post-call parent ops) [`RegionIr`] into an exact flat `L0` program over `width + 2`
//! variables `(orig_vars, phase_one, phase_active)` with exact stuttering simulation:
//!
//! > **Stuttering Theorem:** Starting from `one = 1, active = 0`, one `L1` pass whose `CALL`
//! > performs `k` body iterations (`k = timer` when unguarded, or `k <= timer` until `guard == 0`)
//! > equals **exact** `k + 1` flat `L0` passes, ending back at `one = 1, active = 0` with identical
//! > values on every original variable.

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use serde::{ser::SerializeSeq, Serialize, Serializer};
use smallvec::SmallVec;

use crate::hierarchy::compositional_prove::extract_flat_call_ops;

const MAX_FLATTEN_L1_WIDTH: usize = 10;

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

/// Exact flat `L0` stuttering automaton produced by [`flatten_l1_to_l0`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FlattenedL1 {
    #[serde(serialize_with = "serialize_compact_ops")]
    pub flat_ops: Vec<CompactOp>,
    pub flat_width: usize,
    pub orig_to_flat: Vec<usize>,
    pub phase_one_var: usize,
    pub phase_active_var: usize,
    pub pid_dec: Option<String>,
}

impl FlattenedL1 {
    /// Lift an `L1` initial state `init[0..orig_width]` into the flattened `L0` initial state
    /// (`phase_one_var = 1`, `phase_active_var = 0`).
    #[must_use]
    pub fn map_initial(&self, init: &[Nat]) -> Option<Vec<Nat>> {
        if init.len() != self.orig_to_flat.len() {
            return None;
        }
        let mut flat = vec![Nat::ZERO; self.flat_width];
        for (orig_v, val) in init.iter().enumerate() {
            let fv = *self.orig_to_flat.get(orig_v)?;
            if fv >= self.flat_width {
                return None;
            }
            flat[fv] = val.clone();
        }
        if self.phase_one_var >= self.flat_width || self.phase_active_var >= self.flat_width {
            return None;
        }
        flat[self.phase_one_var] = Nat::ONE;
        flat[self.phase_active_var] = Nat::ZERO;
        Some(flat)
    }

    /// Project a flattened `L0` state back to original `L1` variable coordinates.
    #[must_use]
    pub fn project_state(&self, flat_state: &[Nat]) -> Option<Vec<Nat>> {
        if flat_state.len() != self.flat_width {
            return None;
        }
        let mut orig = Vec::with_capacity(self.orig_to_flat.len());
        for &fv in &self.orig_to_flat {
            orig.push(flat_state.get(fv)?.clone());
        }
        Some(orig)
    }
}

/// Validate that a `CompactOp` is a clean Blind instruction with `<= 1` guard and disjoint roles.
fn is_clean_single_guard_op(op: &CompactOp, width: usize) -> bool {
    if !(1..=2).contains(&op.nsrc) || op.nguard > 1 || op.ntarget > 2 {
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

fn sorted_compact_op(srcs: &[u32], guards: &[u32], targets: &[u32]) -> CompactOp {
    let mut s = [0u32; 2];
    let mut g = [0u32; 2];
    let mut t = [0u32; 2];
    for (i, &v) in srcs.iter().enumerate() {
        s[i] = v;
    }
    for (i, &v) in guards.iter().enumerate() {
        g[i] = v;
    }
    for (i, &v) in targets.iter().enumerate() {
        t[i] = v;
    }
    if srcs.len() == 2 && s[0] > s[1] {
        s.swap(0, 1);
    }
    if guards.len() == 2 && g[0] > g[1] {
        g.swap(0, 1);
    }
    if targets.len() == 2 && t[0] > t[1] {
        t.swap(0, 1);
    }
    CompactOp {
        sources: s,
        guards: g,
        targets: t,
        nsrc: srcs.len() as u8,
        nguard: guards.len() as u8,
        ntarget: targets.len() as u8,
    }
}

fn op_to_node(op: &CompactOp) -> Node {
    let srcs: SmallVec<[u32; 2]> = op.src_slice().iter().copied().collect();
    let guards: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
    let targets: SmallVec<[u32; 2]> = op.target_slice().iter().copied().collect();
    Node::Ordinary(Row::new(srcs, guards, targets))
}

/// Flatten a single-`CALL` `L1` [`RegionIr`] into an exact stuttering `L0` program using the
/// 1-token `JZDEC` phase automaton (`delta(timer, one) -> (counter?, active)` + body guarded by
/// `active` + post-ops guarded by `one` + `active -> one`).
///
/// Returns `None` if `region` is not a clean single-`CALL` `L1` region with `depth == 1`,
/// `width <= 10`, no pre-call ops, and `nguard <= 1` on every body and post-call op.
#[must_use]
pub fn flatten_l1_to_l0(region: &RegionIr) -> Option<FlattenedL1> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_FLATTEN_L1_WIDTH
    {
        return None;
    }

    let mut call_idx: Option<usize> = None;
    let mut post_ops: Vec<CompactOp> = Vec::new();
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                if call_idx.is_none() {
                    if !ops.is_empty() {
                        // The 1-token (one, active) automaton executes CALL first and post-ops
                        // on the exit tick; regions with pre-call ops use `lower_l1_to_multiloc_its`.
                        return None;
                    }
                } else {
                    post_ops.extend(ops.iter().copied());
                }
            }
            RegionItem::CallNode { .. } => {
                if call_idx.is_some() {
                    return None;
                }
                call_idx = Some(idx);
            }
        }
    }

    let RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    } = &region.items[call_idx?]
    else {
        return None;
    };

    let body_ops = extract_flat_call_ops(
        region.width,
        *timer,
        *guard,
        *counter,
        child,
        local_to_parent,
    )?;

    if body_ops.is_empty()
        || !body_ops
            .iter()
            .all(|op| is_clean_single_guard_op(op, region.width))
        || !post_ops
            .iter()
            .all(|op| is_clean_single_guard_op(op, region.width))
    {
        return None;
    }

    let orig_w = region.width;
    let raw_one = orig_w as u32;
    let raw_active = (orig_w + 1) as u32;
    let flat_width = orig_w + 2;

    let mut raw_ops: Vec<CompactOp> = Vec::with_capacity(2 + body_ops.len() + post_ops.len());

    // 1. JZDEC phase dispatch: delta(timer, one) | call_guard? -> (counter?, active).
    let jz_guards: SmallVec<[u32; 2]> = guard.iter().copied().collect();
    let mut jz_targets: SmallVec<[u32; 2]> = SmallVec::new();
    if let Some(c) = *counter {
        jz_targets.push(c);
    }
    jz_targets.push(raw_active);
    raw_ops.push(sorted_compact_op(
        &[*timer, raw_one],
        &jz_guards,
        &jz_targets,
    ));

    // 2. Body ops guarded by `active`.
    for op in &body_ops {
        let mut g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
        g.push(raw_active);
        raw_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
    }

    // 3. Post-call parent ops guarded by `one`.
    for op in &post_ops {
        let mut g: SmallVec<[u32; 2]> = op.guard_slice().iter().copied().collect();
        g.push(raw_one);
        raw_ops.push(sorted_compact_op(op.src_slice(), &g, op.target_slice()));
    }

    // 4. Phase token return: active -> one.
    raw_ops.push(sorted_compact_op(&[raw_active], &[], &[raw_one]));

    let nodes: Vec<Node> = raw_ops.iter().map(op_to_node).collect();
    if let Ok((pid, order)) = encode(&nodes, &Limits::l0()) {
        if order.len() == flat_width {
            let mut inv = vec![0u32; flat_width];
            for (flat_idx, &raw_label) in order.iter().enumerate() {
                inv[raw_label as usize] = flat_idx as u32;
            }
            let flat_ops: Vec<CompactOp> = raw_ops.iter().map(|op| op.remap(&inv)).collect();
            let orig_to_flat: Vec<usize> = inv[..orig_w].iter().map(|&v| v as usize).collect();
            return Some(FlattenedL1 {
                flat_ops,
                flat_width,
                orig_to_flat,
                phase_one_var: inv[raw_one as usize] as usize,
                phase_active_var: inv[raw_active as usize] as usize,
                pid_dec: Some(pid.to_decimal_string()),
            });
        }
    }

    Some(FlattenedL1 {
        flat_ops: raw_ops,
        flat_width,
        orig_to_flat: (0..orig_w).collect(),
        phase_one_var: raw_one as usize,
        phase_active_var: raw_active as usize,
        pid_dec: None,
    })
}
