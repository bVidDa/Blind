//! Zero-allocation `u64` stack tree decoder and `q`-tail factoring fast path for `run_census`.
//!
//! Guarantees 100.0000% exact parity against `decode(&pid, limits, None).and_then(|n| lower_tree(&n))`
//! for `Limits::d0()` (`A=13`), `Limits::l1h1_d0()` (`A=13` root / `9..10` body),
//! `Limits::default()` (`A=22`), and `Limits::l0()` (`A=18`), including exact ascending-PID sample order.
//!
//! Zero `unsafe`, zero `f32`/`f64`, `wasm32`-clean, overflow-safe through `u64::MAX`.

mod decode;

pub(crate) use decode::FastTreeLimits;

use crate::census::{
    fast_classify_region_with_l0_slot, fast_hierarchy_sub_slot, fast_l1h1_d0_regime_slot,
    EngineClass, WorkerPartial, FAST_HIER_SUB_SLOTS, FAST_L1H1_D0_REGIME_SLOTS,
};
use crate::hierarchy::lift::classify_hierarchy_kind;
use crate::l0::simd_census::classify_flat_l0_raw_with_slot;
use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::lower_tree;
use decode::{
    decode_tree_into, DecodedTreeTail, TreeOp, D0_WIDTH_GROUPS, FIRST_CALL_SPECS, FIRST_TREE_OPS,
    L0_WIDTH_GROUPS, MAX_TREE_DEPTH,
};

const FLAT_CLASSES: [EngineClass; 15] = [
    EngineClass::TrivialNoOp,
    EngineClass::PureD0Unguarded,
    EngineClass::GuardFlowD0,
    EngineClass::NonrenewableL0,
    EngineClass::FiniteSupplyL0,
    EngineClass::ResourceLoopDeltaClosed,
    EngineClass::ResourceLoopAutonomousD0,
    EngineClass::ResourceLoopMixed,
    EngineClass::SynchronizedPairL0,
    EngineClass::PostPass1PrefixL0,
    EngineClass::GradedKerFaceL0,
    EngineClass::OuterD0QuotientL0,
    EngineClass::ConeClosedL0,
    EngineClass::ParametricClosedL0,
    EngineClass::GeneralL0,
];

#[derive(Clone, Copy)]
enum FastSlotResult {
    Flat { cls_idx: u8, l0_slot: u8 },
    Hier { depth: u8, hier_slot: u8, rslot: u8 },
    Fallback,
}

#[inline]
const fn flat_class_index(cls: EngineClass) -> Option<u8> {
    match cls {
        EngineClass::TrivialNoOp => Some(0),
        EngineClass::PureD0Unguarded => Some(1),
        EngineClass::GuardFlowD0 => Some(2),
        EngineClass::NonrenewableL0 => Some(3),
        EngineClass::FiniteSupplyL0 => Some(4),
        EngineClass::ResourceLoopDeltaClosed => Some(5),
        EngineClass::ResourceLoopAutonomousD0 => Some(6),
        EngineClass::ResourceLoopMixed => Some(7),
        EngineClass::SynchronizedPairL0 => Some(8),
        EngineClass::PostPass1PrefixL0 => Some(9),
        EngineClass::GradedKerFaceL0 => Some(10),
        EngineClass::OuterD0QuotientL0 => Some(11),
        EngineClass::ConeClosedL0 => Some(12),
        EngineClass::ParametricClosedL0 => Some(13),
        EngineClass::GeneralL0 => Some(14),
        EngineClass::Hierarchical(_) => None,
    }
}

#[inline]
fn classify_tail_with_op0(tail: &mut DecodedTreeTail, op0: Option<TreeOp>) -> FastSlotResult {
    let any_deltas = tail.has_deltas || op0.is_some_and(|o| o.nsrc == 2);
    if tail.total_calls == 0 {
        let has_guards = tail.has_guards || op0.is_some_and(|o| o.nguard > 0);
        if !any_deltas {
            let cls_idx = if tail.flat_len == 0 || tail.width == 0 {
                0
            } else if has_guards {
                2
            } else {
                1
            };
            return FastSlotResult::Flat {
                cls_idx,
                l0_slot: 255,
            };
        }
        if let Some(o) = op0 {
            tail.flat_ops[0] = o.to_raw();
        }
        let (cls, l0_slot) = classify_flat_l0_raw_with_slot(
            &tail.flat_ops[..tail.flat_len],
            tail.width,
            true,
            has_guards,
        );
        return match flat_class_index(cls) {
            Some(ci) => FastSlotResult::Flat {
                cls_idx: ci,
                l0_slot: l0_slot.map_or(255, |s| s as u8),
            },
            None => FastSlotResult::Fallback,
        };
    }

    let depth = tail.max_depth.max(1);
    if !any_deltas {
        return FastSlotResult::Hier {
            depth,
            hier_slot: 0,
            rslot: tail.l1h1_rslot.unwrap_or(255),
        };
    }

    let (wr, first_flat, root_guards, in_d, non_r) = if let Some(o) = op0 {
        let omask = o.src_mask | o.guard_mask | o.dst_mask;
        let (o_d, o_nr) = if o.nsrc == 2 {
            (o.src_mask, o.dst_mask)
        } else {
            (0, o.src_mask | o.dst_mask)
        };
        (
            tail.writes_mask | o.src_mask | o.dst_mask,
            tail.lead_flat_vars | omask,
            tail.root_flat_guards | o.guard_mask,
            tail.root_in_d | o_d,
            tail.root_non_r | o_nr,
        )
    } else {
        (
            tail.writes_mask,
            tail.lead_flat_vars,
            tail.root_flat_guards,
            tail.root_in_d,
            tail.root_non_r,
        )
    };
    let shared_wr = wr & (tail.rest_multi | (tail.rest_once & first_flat));
    for tc in &tail.top_calls[..tail.n_top_calls] {
        let g_ok = tc.guard == 255 || ((wr >> tc.guard) & 1) == 0;
        if g_ok && (tc.body_vars & shared_wr) == 0 {
            return FastSlotResult::Hier {
                depth,
                hier_slot: 1,
                rslot: 255,
            };
        }
    }

    let rm = in_d & !non_r;
    if rm.count_ones() <= 1 && (root_guards & wr) == 0 {
        let op0_ok = op0.is_none_or(|o| o.nsrc != 2 || (((rm >> o.s0) & 1) != ((rm >> o.s1) & 1)));
        let tail_ok = tail.root_deltas[..tail.n_root_deltas]
            .iter()
            .all(|d| ((rm >> d.s0) & 1) != ((rm >> d.s1) & 1));
        let calls_ok = tail.top_calls[..tail.n_top_calls].iter().all(|tc| {
            (tc.guard == 255 || ((wr >> tc.guard) & 1) == 0)
                && !tc.child_has_deltas
                && !tc.child_has_guards
        });
        if op0_ok && tail_ok && calls_ok {
            return FastSlotResult::Hier {
                depth,
                hier_slot: 2,
                rslot: 255,
            };
        }
    }

    // Canonical BoundedMacroL0 stack fast-path (`hier_slot = 3, rslot = 255`).
    // PARITY GUARD: `any_deltas` is required (and already verified true above),
    // ensuring `!has_deltas && has_guards` programs never skip `L1H1D0` / full classification.
    let root_ops = usize::from(tail.root_ordinary_ops) + usize::from(op0.is_some());
    let calls = tail.n_top_calls;
    let events = root_ops + 3 * calls;
    let emitted = root_ops + 7 * calls;
    if any_deltas
        && tail.width > 0
        && tail.width <= 128
        && tail.max_depth == 1
        && tail.all_calls_single_op
        && calls > 0
        && calls <= 12
        && events <= 256
        && emitted <= 512
    {
        return FastSlotResult::Hier {
            depth,
            hier_slot: 3,
            rslot: 255,
        };
    }

    FastSlotResult::Fallback
}

#[inline]
fn bump(cnt: &mut u64, samples: &mut Vec<String>, cap: usize, pid: u64) {
    *cnt += 1;
    if samples.len() < cap {
        samples.push(pid.to_string());
    }
}

#[derive(Default)]
struct FastChunkAccum {
    flat_counts: [u64; 15],
    flat_samples: [Vec<String>; 15],
    hier_depth_counts: [u64; MAX_TREE_DEPTH + 1],
    hier_depth_samples: [Vec<String>; MAX_TREE_DEPTH + 1],
    deep_hier: std::collections::BTreeMap<usize, (u64, Vec<String>)>,
    hier_counts: [u64; FAST_HIER_SUB_SLOTS],
    hier_samples: [Vec<String>; FAST_HIER_SUB_SLOTS],
    l0_counts: [u64; 7],
    l0_samples: [Vec<String>; 7],
    l1h1_d0_counts: [u64; FAST_L1H1_D0_REGIME_SLOTS],
    l1h1_d0_samples: [Vec<String>; FAST_L1H1_D0_REGIME_SLOTS],
    total_decoded: u64,
    decode_errors: u64,
}

impl FastChunkAccum {
    #[inline]
    fn record_slot(&mut self, pid: u64, res: FastSlotResult, limits: &Limits, cap: usize) {
        match res {
            FastSlotResult::Flat { cls_idx, l0_slot } => {
                let ci = cls_idx as usize;
                self.total_decoded += 1;
                bump(
                    &mut self.flat_counts[ci],
                    &mut self.flat_samples[ci],
                    cap,
                    pid,
                );
                if l0_slot != 255 {
                    let ls = l0_slot as usize;
                    bump(&mut self.l0_counts[ls], &mut self.l0_samples[ls], cap, pid);
                }
            }
            FastSlotResult::Hier {
                depth,
                hier_slot,
                rslot,
            } => {
                let (d, hs) = (depth as usize, hier_slot as usize);
                self.total_decoded += 1;
                bump(
                    &mut self.hier_depth_counts[d],
                    &mut self.hier_depth_samples[d],
                    cap,
                    pid,
                );
                bump(
                    &mut self.hier_counts[hs],
                    &mut self.hier_samples[hs],
                    cap,
                    pid,
                );
                if rslot != 255 {
                    let rs = rslot as usize;
                    bump(
                        &mut self.l1h1_d0_counts[rs],
                        &mut self.l1h1_d0_samples[rs],
                        cap,
                        pid,
                    );
                }
            }
            FastSlotResult::Fallback => self.record_fallback(pid, limits, cap),
        }
    }

    #[cold]
    fn record_fallback(&mut self, pid: u64, limits: &Limits, cap: usize) {
        match decode(&Nat::from_u64(pid), limits, None).and_then(|nodes| lower_tree(&nodes)) {
            Ok(ir) => {
                let (cls, l0_slot) = fast_classify_region_with_l0_slot(&ir);
                self.total_decoded += 1;
                match cls {
                    EngineClass::Hierarchical(d) => {
                        if d <= MAX_TREE_DEPTH {
                            bump(
                                &mut self.hier_depth_counts[d],
                                &mut self.hier_depth_samples[d],
                                cap,
                                pid,
                            );
                        } else {
                            let e = self.deep_hier.entry(d).or_insert_with(|| (0, Vec::new()));
                            bump(&mut e.0, &mut e.1, cap, pid);
                        }
                        let hs = fast_hierarchy_sub_slot(&ir, classify_hierarchy_kind(&ir));
                        bump(
                            &mut self.hier_counts[hs],
                            &mut self.hier_samples[hs],
                            cap,
                            pid,
                        );
                        if let Some(rs) = fast_l1h1_d0_regime_slot(&ir) {
                            bump(
                                &mut self.l1h1_d0_counts[rs],
                                &mut self.l1h1_d0_samples[rs],
                                cap,
                                pid,
                            );
                        }
                    }
                    other => {
                        if let Some(ci) = FLAT_CLASSES.iter().position(|&c| c == other) {
                            bump(
                                &mut self.flat_counts[ci],
                                &mut self.flat_samples[ci],
                                cap,
                                pid,
                            );
                        }
                    }
                }
                if let Some(ls) = l0_slot {
                    bump(&mut self.l0_counts[ls], &mut self.l0_samples[ls], cap, pid);
                }
            }
            Err(_) => self.decode_errors += 1,
        }
    }

    fn into_worker_partial(self) -> WorkerPartial {
        let mut wp = WorkerPartial::default();
        wp.total_decoded = self.total_decoded;
        wp.decode_errors = self.decode_errors;
        wp.hier_counts = self.hier_counts;
        wp.hier_samples = self.hier_samples;
        wp.l0_counts = self.l0_counts;
        wp.l0_samples = self.l0_samples;
        wp.l1h1_d0_counts = self.l1h1_d0_counts;
        wp.l1h1_d0_samples = self.l1h1_d0_samples;
        for (i, (c, s)) in self
            .flat_counts
            .into_iter()
            .zip(self.flat_samples)
            .enumerate()
        {
            if c > 0 {
                wp.counts.insert(FLAT_CLASSES[i], (c, s));
            }
        }
        for (d, (c, s)) in self
            .hier_depth_counts
            .into_iter()
            .zip(self.hier_depth_samples)
            .enumerate()
        {
            if c > 0 {
                wp.counts.insert(EngineClass::Hierarchical(d), (c, s));
            }
        }
        for (d, pair) in self.deep_hier {
            wp.counts.insert(EngineClass::Hierarchical(d), pair);
        }
        wp
    }
}

#[inline]
fn sweep_scalar_u64_incl(
    acc: &mut FastChunkAccum,
    tail: &mut DecodedTreeTail,
    mode: FastTreeLimits,
    limits: &Limits,
    start: u64,
    end_incl: u64,
    sample_cap: usize,
) {
    for pid in start..=end_incl {
        let res = if decode_tree_into(tail, mode, pid, 0, None) {
            classify_tail_with_op0(tail, None)
        } else {
            FastSlotResult::Fallback
        };
        acc.record_slot(pid, res, limits, sample_cap);
    }
}

/// Fast `u64` stack-tree + `q`-tail-factored census chunk runner for `Limits::{l0, d0, l1h1_d0, default}`.
pub(crate) fn run_fast_tree_census_chunk_u64(
    mode: FastTreeLimits,
    mut start_u64: u64,
    mut count: u64,
    sample_cap: usize,
) -> WorkerPartial {
    let mut acc = FastChunkAccum::default();
    if count == 0 {
        return acc.into_worker_partial();
    }
    let limits = mode.to_limits();
    if start_u64 == 0 {
        acc.decode_errors += 1;
        start_u64 = 1;
        count -= 1;
        if count == 0 {
            return acc.into_worker_partial();
        }
    }
    let mut tail = DecodedTreeTail::new();
    let end_incl = start_u64 + (count - 1);
    let alpha = mode.root_alpha();
    let first_q = (start_u64 - 1).div_ceil(alpha);
    let last_q = end_incl / alpha;

    if first_q < last_q {
        let aligned_start = first_q * alpha + 1;
        if aligned_start > start_u64 {
            sweep_scalar_u64_incl(
                &mut acc,
                &mut tail,
                mode,
                &limits,
                start_u64,
                aligned_start - 1,
                sample_cap,
            );
        }
        let groups: &[(u32, &[usize])] = match mode {
            FastTreeLimits::L0 | FastTreeLimits::Default => &L0_WIDTH_GROUPS,
            FastTreeLimits::D0 | FastTreeLimits::L1H1D0 => &D0_WIDTH_GROUPS,
        };
        let d0_ord = matches!(mode, FastTreeLimits::D0 | FastTreeLimits::L1H1D0);
        let has_calls = mode != FastTreeLimits::L0;
        let (call_base, alpha_usize) = ((alpha as usize) - 4, alpha as usize);

        for q in first_q..last_q {
            let base_pid = q * alpha + 1;
            let mut results = [FastSlotResult::Fallback; 22];
            for &(w0, choices) in groups {
                if decode_tree_into(&mut tail, mode, q, w0, None) {
                    for &choice in choices {
                        let sid = if d0_ord { choice * 2 } else { choice };
                        results[choice] =
                            classify_tail_with_op0(&mut tail, Some(FIRST_TREE_OPS[sid]));
                    }
                }
            }
            if has_calls {
                for (ci, &(timer, guard, counter, w0)) in FIRST_CALL_SPECS.iter().enumerate() {
                    if decode_tree_into(&mut tail, mode, q, w0, Some((timer, guard, counter))) {
                        results[call_base + ci] = classify_tail_with_op0(&mut tail, None);
                    }
                }
            }
            for (choice, &res) in results.iter().enumerate().take(alpha_usize) {
                acc.record_slot(base_pid + (choice as u64), res, &limits, sample_cap);
            }
        }
        let aligned_end = last_q * alpha;
        if aligned_end < end_incl {
            sweep_scalar_u64_incl(
                &mut acc,
                &mut tail,
                mode,
                &limits,
                aligned_end + 1,
                end_incl,
                sample_cap,
            );
        }
    } else {
        sweep_scalar_u64_incl(
            &mut acc, &mut tail, mode, &limits, start_u64, end_incl, sample_cap,
        );
    }
    acc.into_worker_partial()
}
