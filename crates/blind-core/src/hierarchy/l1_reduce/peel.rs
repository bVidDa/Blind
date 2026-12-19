//! Pass-1 delta peeling inside `CALL` (`CALL(t, g, c)[B] === step_1(t, g, c, B); CALL(t, g, c)[B_tail]`)
//! and recursive bottom-up `L(d) -> L(d-1)` exact 1-pass lowering.
//!
//! Strictly allows ONLY exact 1-pass reductions (`DeadCallElim`, `IdempotentPreGuard`,
//! `IdempotentGuardRelay`, `Pass1Peel`) inside non-root `CallNode`s — NEVER `StutteringFlatten`.
//! Zero floats, `wasm32`-clean.

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::decompose::post_pass1_mz_inv;
use blind_ir::mazurkiewicz::build_region_from_items;
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::hierarchy::compositional_prove::extract_flat_call_ops;
use crate::hierarchy::lift::has_no_duplicates;
use crate::hierarchy::macro_lower::emit_gated;

use super::{
    is_valid_tipl_op, sorted_compact_op, try_dead_call_elim, try_idempotent_guard_relay,
    try_idempotent_pre_guard, L1ReduceRegime,
};

const MAX_PEEL_WIDTH: usize = 120;
const MAX_LEVEL_WIDTH: usize = 64;

/// Metadata for one Pass-1-peeled `CallNode` inside [`CallPeelReduction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeeledCallInfo {
    pub call_item_idx: usize,
    pub timer: u32,
    pub guard: Option<u32>,
    pub counter: Option<u32>,
    pub body_ops: Vec<CompactOp>,
    pub tail_ops: Vec<CompactOp>,
    pub mz_inv: Vec<bool>,
    pub one_var: u32,
    pub b1_var: u32,
    pub flag_var: u32,
    pub scratch_var: Option<u32>,
}

/// Exact 1-pass Pass-1 delta peeling witness for a `RegionIr`:
/// `CALL(t, g?, c?)[B] === step_1(t, g?, c?, B); CALL(t, g?, c?)[B_tail]`.
#[derive(Clone, Debug)]
pub struct CallPeelReduction {
    pub orig_width: usize,
    pub peeled_region: Arc<RegionIr>,
    pub peeled_width: usize,
    pub orig_to_peeled: Vec<usize>,
    pub one_vars: Vec<usize>,
    pub zero_vars: Vec<usize>,
    pub peeled_calls: Vec<PeeledCallInfo>,
}

impl CallPeelReduction {
    /// Lift an initial state `init[0..orig_width]` into the peeled state space,
    /// returning `None` if `one_vars` requires 1 bit and `budget.check_value_bits(1)` fails.
    #[must_use]
    pub fn map_initial(&self, init: &[Nat], budget: &BitBudget) -> Option<Vec<Nat>> {
        if init.len() != self.orig_width {
            return None;
        }
        if !self.one_vars.is_empty() && budget.check_value_bits(1).is_err() {
            return None;
        }
        let mut out = vec![Nat::ZERO; self.peeled_width];
        for (ov, val) in init.iter().enumerate() {
            out[self.orig_to_peeled[ov]] = val.clone();
        }
        for &ov in &self.one_vars {
            out[ov] = Nat::ONE;
        }
        Some(out)
    }

    /// Project a peeled state back to original coordinates.
    #[must_use]
    pub fn project_state(&self, state: &[Nat]) -> Option<Vec<Nat>> {
        if state.len() != self.peeled_width {
            return None;
        }
        self.orig_to_peeled
            .iter()
            .map(|&pv| state.get(pv).cloned())
            .collect()
    }
}

/// Exact 1-pass reduction kind permitted inside non-root `CallNode`s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExactOnePassKind {
    DeadCallElim,
    IdempotentPreGuard,
    IdempotentGuardRelay,
    Pass1Peel,
    NestedLower,
}

/// Exact 1-pass bottom-up level reduction witness (`L(d) -> L(d')`, `d' <= d`).
#[derive(Clone, Debug)]
pub struct LevelReduction {
    pub orig_depth: usize,
    pub reduced_depth: usize,
    pub orig_width: usize,
    pub reduced_region: Arc<RegionIr>,
    pub orig_to_reduced: Vec<usize>,
    pub one_vars: Vec<usize>,
    pub zero_vars: Vec<usize>,
    pub kind: ExactOnePassKind,
}

impl LevelReduction {
    /// Lift `init[0..orig_width]` into `reduced_region`, returning `None` if `one_vars`
    /// violates `budget.check_value_bits(1)` (e.g. `max_value_bits == Some(0)`).
    #[must_use]
    pub fn map_initial(&self, init: &[Nat], budget: &BitBudget) -> Option<Vec<Nat>> {
        if init.len() != self.orig_width {
            return None;
        }
        if !self.one_vars.is_empty() && budget.check_value_bits(1).is_err() {
            return None;
        }
        let mut out = vec![Nat::ZERO; self.reduced_region.width];
        for (ov, val) in init.iter().enumerate() {
            out[self.orig_to_reduced[ov]] = val.clone();
        }
        for &ov in &self.one_vars {
            out[ov] = Nat::ONE;
        }
        Some(out)
    }

    /// Project a reduced state back onto original coordinates.
    #[must_use]
    pub fn project_state(&self, state: &[Nat]) -> Option<Vec<Nat>> {
        if state.len() != self.reduced_region.width {
            return None;
        }
        self.orig_to_reduced
            .iter()
            .map(|&pv| state.get(pv).cloned())
            .collect()
    }
}

fn push_flat_ops(items: &mut Vec<RegionItem>, ops: Vec<CompactOp>) {
    if ops.is_empty() {
        return;
    }
    if let Some(RegionItem::FlatBlock(prev)) = items.last_mut() {
        prev.extend(ops);
    } else {
        items.push(RegionItem::FlatBlock(ops));
    }
}

fn compact_tail_call(tail_ops: &[CompactOp], parent_w: usize) -> (Arc<RegionIr>, Vec<u32>) {
    let mut used = Vec::new();
    for op in tail_ops {
        used.extend(
            op.src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
                .copied(),
        );
    }
    used.sort_unstable();
    used.dedup();
    let mut inv = vec![0u32; parent_w];
    for (li, &pv) in used.iter().enumerate() {
        inv[pv as usize] = li as u32;
    }
    let remapped: Vec<CompactOp> = tail_ops.iter().map(|op| op.remap(&inv)).collect();
    (region_from_flat_ops(remapped, used.len()), used)
}

/// Apply Pass-1 delta peeling inside any flat-body `CallNode` of `region` whose post-Pass-1
/// inductive zero invariant `post_pass1_mz_inv(B, w)` strictly shrinks `B` (`B_tail.len() < B.len()`).
///
/// Uses the sound 1-unit debit/flag gadget (`one = 1, b1 = 0, flag = 0`, optional `scratch = 0`)
/// so `step_1` remains exact even when `B` zeroes `guard` mid-pass.
#[must_use]
pub fn peel_call_pass1(region: &RegionIr) -> Option<CallPeelReduction> {
    let w = region.width;
    if !region.has_calls || w == 0 || w > MAX_PEEL_WIDTH {
        return None;
    }
    let one = w as u32;
    let b1 = (w + 1) as u32;
    let flag = (w + 2) as u32;
    let scratch = (w + 3) as u32;

    let mut need_scratch = false;
    let mut peeled_calls = Vec::new();
    let mut new_items: Vec<RegionItem> = Vec::with_capacity(region.items.len() + 2);

    for (item_idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !ops.iter().all(|op| is_valid_tipl_op(op, w)) {
                    return None;
                }
                push_flat_ops(&mut new_items, ops.clone());
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let Some(body) =
                    extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)
                        .filter(|b| !b.is_empty() && b.iter().all(|op| is_valid_tipl_op(op, w)))
                else {
                    new_items.push(item.clone());
                    continue;
                };
                let (mz_inv, tail_ops) = post_pass1_mz_inv(&body, w);
                if tail_ops.len() >= body.len() {
                    new_items.push(item.clone());
                    continue;
                }
                let uses_scr = body.iter().any(|op| op.nguard == 2);
                need_scratch |= uses_scr;

                let g_sl: SmallVec<[u32; 1]> = (*guard).into_iter().collect();
                let c_sl: SmallVec<[u32; 1]> = (*counter).into_iter().collect();
                let mut step1 = Vec::with_capacity(body.len() * 3 + 4);
                step1.push(sorted_compact_op(&[*timer, one], &g_sl, &[b1, flag]));
                step1.push(sorted_compact_op(&[b1], &[], &[one]));
                emit_gated(&body, flag, scratch, &mut step1);
                step1.push(sorted_compact_op(&[flag], &[], &c_sl));

                if tail_ops.is_empty() {
                    step1.push(sorted_compact_op(&[*timer], &g_sl, &c_sl));
                    push_flat_ops(&mut new_items, step1);
                } else {
                    push_flat_ops(&mut new_items, step1);
                    let (tail_child, tail_l2p) = compact_tail_call(&tail_ops, w);
                    new_items.push(RegionItem::CallNode {
                        timer: *timer,
                        guard: *guard,
                        counter: *counter,
                        child: tail_child,
                        local_to_parent: tail_l2p,
                    });
                }

                peeled_calls.push(PeeledCallInfo {
                    call_item_idx: item_idx,
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    body_ops: body,
                    tail_ops,
                    mz_inv,
                    one_var: one,
                    b1_var: b1,
                    flag_var: flag,
                    scratch_var: uses_scr.then_some(scratch),
                });
            }
        }
    }

    if peeled_calls.is_empty() {
        return None;
    }
    let peeled_width = w + 3 + usize::from(need_scratch);
    let mut zero_vars = vec![b1 as usize, flag as usize];
    if need_scratch {
        zero_vars.push(scratch as usize);
    }
    let peeled_region = build_region_from_items(peeled_width, new_items);
    Some(CallPeelReduction {
        orig_width: w,
        peeled_region,
        peeled_width,
        orig_to_peeled: (0..w).collect(),
        one_vars: vec![one as usize],
        zero_vars,
        peeled_calls,
    })
}

/// Apply strictly exact 1-pass `L1` reduction (`DeadCallElim`, `IdempotentPreGuard`,
/// `IdempotentGuardRelay`, or `Pass1Peel`). NEVER uses `StutteringFlatten`.
#[must_use]
pub fn reduce_one_pass_l1(region: &RegionIr) -> Option<LevelReduction> {
    if !region.has_calls || region.depth != 1 || region.width == 0 {
        return None;
    }
    if let Some(red) = try_dead_call_elim(region)
        .or_else(|| try_idempotent_pre_guard(region))
        .or_else(|| try_idempotent_guard_relay(region))
    {
        let kind = match red.regime {
            L1ReduceRegime::DeadCallElim => ExactOnePassKind::DeadCallElim,
            L1ReduceRegime::IdempotentPreGuard => ExactOnePassKind::IdempotentPreGuard,
            L1ReduceRegime::IdempotentGuardRelay => ExactOnePassKind::IdempotentGuardRelay,
            L1ReduceRegime::StutteringFlatten => return None,
        };
        let zero_vars = red.relay_var().into_iter().collect();
        let reduced_region = region_from_flat_ops(red.flat_ops, red.flat_width);
        return Some(LevelReduction {
            orig_depth: region.depth,
            reduced_depth: 0,
            orig_width: region.width,
            reduced_region,
            orig_to_reduced: red.orig_to_flat,
            one_vars: Vec::new(),
            zero_vars,
            kind,
        });
    }
    let peel = peel_call_pass1(region)?;
    Some(LevelReduction {
        orig_depth: region.depth,
        reduced_depth: peel.peeled_region.depth,
        orig_width: region.width,
        reduced_region: peel.peeled_region,
        orig_to_reduced: peel.orig_to_peeled,
        one_vars: peel.one_vars,
        zero_vars: peel.zero_vars,
        kind: ExactOnePassKind::Pass1Peel,
    })
}

/// Perform one bottom-up exact 1-pass level reduction step (`L(d) -> L(d-1)` or Pass-1 peel).
/// Inside non-root `CallNode`s, ONLY exact 1-pass reductions are allowed (never `StutteringFlatten`).
#[must_use]
pub fn reduce_level_step(region: &RegionIr) -> Option<LevelReduction> {
    if !region.has_calls || region.width == 0 || region.width > MAX_LEVEL_WIDTH {
        return None;
    }
    if region.depth == 1 {
        return reduce_one_pass_l1(region);
    }
    let mut next_var = region.width;
    let mut one_vars = Vec::new();
    let mut zero_vars = Vec::new();
    let mut new_items = Vec::with_capacity(region.items.len());
    let mut changed = false;

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(_) => new_items.push(item.clone()),
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if let Some(cre) = reduce_level_step(child) {
                    let rw = cre.reduced_region.width;
                    let mut child_to_parent = vec![u32::MAX; rw];
                    for (li, &pv) in local_to_parent.iter().enumerate() {
                        child_to_parent[cre.orig_to_reduced[li]] = pv;
                    }
                    let mut extra_ones = Vec::new();
                    let mut extra_zeros = Vec::new();
                    for &ov in &cre.one_vars {
                        let pv = next_var as u32;
                        next_var += 1;
                        child_to_parent[ov] = pv;
                        extra_ones.push(pv as usize);
                    }
                    for &zv in &cre.zero_vars {
                        let pv = next_var as u32;
                        next_var += 1;
                        child_to_parent[zv] = pv;
                        extra_zeros.push(pv as usize);
                    }
                    if next_var <= MAX_LEVEL_WIDTH
                        && child_to_parent.iter().all(|&p| p != u32::MAX)
                        && has_no_duplicates(&child_to_parent)
                    {
                        one_vars.extend(extra_ones);
                        zero_vars.extend(extra_zeros);
                        new_items.push(RegionItem::CallNode {
                            timer: *timer,
                            guard: *guard,
                            counter: *counter,
                            child: cre.reduced_region,
                            local_to_parent: child_to_parent,
                        });
                        changed = true;
                        continue;
                    }
                }
                new_items.push(item.clone());
            }
        }
    }

    if changed {
        let reduced_region = build_region_from_items(next_var, new_items);
        return Some(LevelReduction {
            orig_depth: region.depth,
            reduced_depth: reduced_region.depth,
            orig_width: region.width,
            reduced_region,
            orig_to_reduced: (0..region.width).collect(),
            one_vars,
            zero_vars,
            kind: ExactOnePassKind::NestedLower,
        });
    }
    let peel = peel_call_pass1(region)?;
    Some(LevelReduction {
        orig_depth: region.depth,
        reduced_depth: peel.peeled_region.depth,
        orig_width: region.width,
        reduced_region: peel.peeled_region,
        orig_to_reduced: peel.orig_to_peeled,
        one_vars: peel.one_vars,
        zero_vars: peel.zero_vars,
        kind: ExactOnePassKind::Pass1Peel,
    })
}

/// Repeatedly apply exact 1-pass bottom-up `L(d) -> L(d-1)` lowering until fixpoint
/// (e.g. `L2 -> L1 -> L0`), composing variable maps and scratch invariants `(one = 1, zero = 0)`.
#[must_use]
pub fn reduce_level_bottom_up(region: &RegionIr) -> Option<LevelReduction> {
    let first = reduce_level_step(region)?;
    let mut acc = first;
    let max_rounds = region.depth.saturating_add(2).min(8);
    for _ in 0..max_rounds {
        if !acc.reduced_region.has_calls || acc.reduced_region.width > MAX_LEVEL_WIDTH {
            break;
        }
        let Some(next) = reduce_level_step(&acc.reduced_region) else {
            break;
        };
        if next.reduced_region.ir_hash == acc.reduced_region.ir_hash {
            break;
        }
        let map = &next.orig_to_reduced;
        let orig_to_reduced: Vec<usize> = acc.orig_to_reduced.iter().map(|&v| map[v]).collect();
        let mut one_vars: Vec<usize> = acc.one_vars.iter().map(|&v| map[v]).collect();
        one_vars.extend(next.one_vars);
        let mut zero_vars: Vec<usize> = acc.zero_vars.iter().map(|&v| map[v]).collect();
        zero_vars.extend(next.zero_vars);
        acc = LevelReduction {
            orig_depth: acc.orig_depth,
            reduced_depth: next.reduced_depth,
            orig_width: acc.orig_width,
            reduced_region: next.reduced_region,
            orig_to_reduced,
            one_vars,
            zero_vars,
            kind: next.kind,
        };
    }
    Some(acc)
}
