//! Zero-redecode stack-to-`CompactOp` bridge for `simd_census` `GeneralL0` fallthroughs.
//!
//! Converts already-pruned `[StackOp]` slices directly into stack `SmallVec<[CompactOp; 32]>`
//! without allocating `Nat`, re-decoding `pid-tree-v1`, running `lower_tree`, or re-running
//! `classify_l0_topology` / `prune_dead_at_cut`.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_ir::{
    classify_prime_sieve_l0, lower_tree, prime_normalize_l0, region_from_flat_ops, CompactOp,
    PrimeSieveClass, StrictNormalForm,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::census::{classify_region_engine, EngineClass};
use crate::hierarchy::eval_region_with_pool;
use crate::l0::fast_census::{
    classify_decoded_l0_stack_or_pruned, try_classify_l0_u64_fast, StackClassifyOutcome, StackOp,
    MAX_STACK_OPS,
};
use crate::l0::macro_step::{detect_macro_step_budget, MAX_MACRO_PERIOD};
use crate::l0::relay_fusion::{classify_pid_l0_monotonicity, decode_l0_u64_stack};
use crate::l0::simd_census::{
    build_probes_for_width, class_slot, is_frontier_class, HuntWorkerAccum, UnprovenCryptid,
};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::pool::Pool;
use crate::proof_cert::prove_never_certificate;
use crate::types::StopResult;

#[inline]
pub(super) fn stack_op_to_compact(op: StackOp) -> CompactOp {
    let mut sources = [0u32; 2];
    if op.nsrc >= 1 {
        sources[0] = u32::from(op.s0);
    }
    if op.nsrc >= 2 {
        sources[1] = u32::from(op.s1);
    }
    let (mut guards, mut gm, mut gi) = ([0u32; 2], op.guard_mask, 0usize);
    while gm != 0 && gi < 2 {
        guards[gi] = gm.trailing_zeros();
        gm &= gm - 1;
        gi += 1;
    }
    let (mut targets, mut dm, mut di) = ([0u32; 2], op.dst_mask, 0usize);
    while dm != 0 && di < 2 {
        targets[di] = dm.trailing_zeros();
        dm &= dm - 1;
        di += 1;
    }
    CompactOp {
        sources,
        guards,
        targets,
        nsrc: op.nsrc,
        nguard: op.nguard,
        ntarget: op.ndst,
    }
}

/// Exact classification of already-decoded stack ops (`width <= 64`, `ops.len() <= 32`)
/// returning both `EngineClass` and optional `l0_frontier` slot without re-decoding.
#[inline]
pub(super) fn classify_decoded_l0_stack_exact_with_slot(
    ops: &[StackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> (EngineClass, Option<usize>) {
    match classify_decoded_l0_stack_or_pruned(ops, width, has_deltas, has_guards) {
        StackClassifyOutcome::Classified(cls) => (cls, None),
        StackClassifyOutcome::GeneralL0 {
            pruned,
            plen,
            had_dead,
        } => {
            let mut compact: SmallVec<[CompactOp; MAX_STACK_OPS]> = SmallVec::with_capacity(plen);
            for &op in &pruned[..plen] {
                compact.push(stack_op_to_compact(op));
            }
            EngineClass::classify_general_l0_from_pruned_with_slot(&compact, width, had_dead)
        }
    }
}

pub(crate) type RawStackOp = (u64, u64, u64, u8, u8, u8, u8, u8);

/// Bridge for `census_fast_tree` raw stack tuples `(src_mask, guard_mask, dst_mask, s0, s1, nsrc, nguard, ndst)`.
#[inline]
pub(crate) fn classify_flat_l0_raw_with_slot(
    raw_ops: &[RawStackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> (EngineClass, Option<usize>) {
    let mut ops = [StackOp::default(); MAX_STACK_OPS];
    let len = raw_ops.len().min(MAX_STACK_OPS);
    for (dst, &(src_mask, guard_mask, dst_mask, s0, s1, nsrc, nguard, ndst)) in
        ops.iter_mut().zip(raw_ops.iter()).take(len)
    {
        *dst = StackOp {
            src_mask,
            guard_mask,
            dst_mask,
            s0,
            s1,
            nsrc,
            nguard,
            ndst,
        };
    }
    classify_decoded_l0_stack_exact_with_slot(&ops[..len], width, has_deltas, has_guards)
}

/// Exact classification of already-decoded stack ops (`width <= 64`, `ops.len() <= 32`)
/// without re-decoding on `GeneralL0` fallthrough.
#[inline]
pub(super) fn classify_decoded_l0_stack_exact(
    ops: &[StackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> EngineClass {
    classify_decoded_l0_stack_exact_with_slot(ops, width, has_deltas, has_guards).0
}

pub(super) const BRENT_U128_CAP: u64 = 65_536;
pub(super) const MACRO_LITERAL_CAP: usize = 64;
pub(super) const MACRO_JUMP_CAP: usize = 128;
pub(super) const FRONTIER_DEDUP_CAP: usize = 16_384;

/// Exact collision-free deduplication key for Stage 4 of `hunt_frontier_worker`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct FrontierDedupKey {
    pub(super) canon_ops: SmallVec<[CompactOp; 16]>,
    pub(super) canon_stop: u8,
    pub(super) canon_probe: SmallVec<[u64; 16]>,
}

/// Cached outcome for a [`FrontierDedupKey`] under a fixed `max_steps` horizon.
#[derive(Clone, Copy)]
pub(super) enum DedupOutcome {
    Found(u64),
    UpTo { proved_never: Option<bool> },
    Never { proved_never: Option<bool> },
    Errored,
}

/// Result of Stage 2 zero-alloc `u128` Brent fast-stepping (`width <= 16`).
pub(super) enum Stage2Outcome {
    Found(u64),
    UpTo,
    NoConsumerNever,
    CycleNever,
    Resume(u64),
    WideFallback,
}

/// Result of Stage 3 bounded `macro_step` jumping.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Stage3Outcome {
    Found(u64),
    UpTo,
    FixedPointNever,
    Unresolved,
}

/// Stage 2: zero-allocation `u128` Brent cycle-detecting fast stepper (`width <= 16`)
/// up to `max_steps.min(65_536)`. Checks `st[0] == 0` BEFORE cycle equality and writes
/// the resume state into `resume_st` on `u128` overflow or step cap for exact Stage 3 handoff.
pub(super) fn fast_first_zero_brent_u128(
    ops: &[CompactOp],
    width: usize,
    probe: &[u64],
    max_steps: u64,
    resume_st: &mut [u128; 16],
) -> Stage2Outcome {
    if width == 0 || width > 16 {
        return Stage2Outcome::WideFallback;
    }
    if probe[0] == 0 {
        return Stage2Outcome::Found(0);
    }
    if max_steps == 0 {
        return Stage2Outcome::UpTo;
    }
    if !ops.iter().any(|op| op.src_slice().contains(&0)) {
        return Stage2Outcome::NoConsumerNever;
    }
    let mut st = [0u128; 16];
    for (i, &v) in probe.iter().enumerate().take(width) {
        st[i] = u128::from(v);
    }
    let (mut tortoise, mut power, mut lam) = (st, 1u64, 0u64);
    let limit = max_steps.min(BRENT_U128_CAP);
    for step in 1..=limit {
        let prev_st = st;
        for op in ops {
            if !op.guard_slice().iter().all(|&g| st[g as usize] > 0) {
                continue;
            }
            let flow = if op.nsrc == 1 {
                let s = op.sources[0] as usize;
                let v = st[s];
                st[s] = 0;
                v
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let v = st[a].min(st[b]);
                st[a] -= v;
                st[b] -= v;
                v
            };
            if flow > 0 {
                for &t in op.target_slice() {
                    let Some(sum) = st[t as usize].checked_add(flow) else {
                        *resume_st = prev_st;
                        return Stage2Outcome::Resume(step - 1);
                    };
                    st[t as usize] = sum;
                }
            }
        }
        if st[0] == 0 {
            return Stage2Outcome::Found(step);
        }
        if st[..width] == tortoise[..width] {
            return Stage2Outcome::CycleNever;
        }
        lam += 1;
        if lam == power {
            tortoise = st;
            power <<= 1;
            lam = 0;
        }
    }
    if limit == max_steps {
        Stage2Outcome::UpTo
    } else {
        *resume_st = st;
        Stage2Outcome::Resume(limit)
    }
}

/// Stage 3: bounded `macro_step` jumper resuming from `(state, steps_done)` with at most 64
/// literal `Nat` steps, probing `detect_macro_step_budget` at powers of two `0, 8, 16, 32`
/// or immediately after a verified jump `q >= 2`.
pub(super) fn bounded_macro_step_resume(
    ops: &[CompactOp],
    width: usize,
    mut state: Vec<Nat>,
    mut steps_done: u64,
    max_steps: u64,
    budget: &BitBudget,
) -> Stage3Outcome {
    if check_state_budget(&state, budget).is_err() {
        return Stage3Outcome::Unresolved;
    }
    let (mut literal_steps, mut macro_jumps, mut just_jumped) = (0usize, 0usize, false);
    while steps_done < max_steps {
        let rem = max_steps - steps_done;
        if macro_jumps < MACRO_JUMP_CAP && (just_jumped || matches!(literal_steps, 0 | 8 | 16 | 32))
        {
            just_jumped = false;
            let probe_p = ((rem / 2) as usize).min(MAX_MACRO_PERIOD);
            if probe_p >= 1 {
                match detect_macro_step_budget(ops, width, &state, probe_p, budget) {
                    Err(_) => return Stage3Outcome::Unresolved,
                    Ok(Some(accel)) => {
                        let rem_blocks = Nat::from_u64(rem / (accel.period as u64));
                        let q = accel
                            .max_blocks
                            .clone()
                            .min(rem_blocks)
                            .min(accel.max_blocks_keeping_nonzero(0));
                        if q >= Nat::from_u64(2) {
                            match accel.apply_blocks_budget(&state, &q, budget) {
                                Ok(next) => {
                                    let jumped = q.to_u64().unwrap() * (accel.period as u64);
                                    state = next;
                                    steps_done += jumped;
                                    macro_jumps += 1;
                                    just_jumped = true;
                                    if state[0].is_zero() {
                                        return Stage3Outcome::Found(steps_done);
                                    }
                                    continue;
                                }
                                Err(_) => return Stage3Outcome::Unresolved,
                            }
                        }
                    }
                    Ok(None) => {}
                }
            }
        }
        if literal_steps >= MACRO_LITERAL_CAP {
            return Stage3Outcome::Unresolved;
        }
        let prev = state.clone();
        step_ops_nat(ops, &mut state);
        if check_state_budget(&state, budget).is_err() {
            return Stage3Outcome::Unresolved;
        }
        steps_done += 1;
        literal_steps += 1;
        if state[0].is_zero() {
            return Stage3Outcome::Found(steps_done);
        }
        if state == prev {
            return Stage3Outcome::FixedPointNever;
        }
    }
    Stage3Outcome::UpTo
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PreStageOutcome {
    Found(u64),
    NoConsumerNever,
    CycleOrFixedNever,
    UpTo,
    Unresolved,
}

fn eval_stage5_direct(
    pool: &mut Pool,
    ops: &[CompactOp],
    init: &[Nat],
    stop_var: usize,
    max_steps_nat: &Nat,
    is_general: bool,
    pre: PreStageOutcome,
) -> DedupOutcome {
    let width = init.len();
    let proved = if is_general {
        let ok = prove_never_certificate(ops, width, init, stop_var, None).is_some();
        if ok {
            return DedupOutcome::Never {
                proved_never: Some(true),
            };
        }
        Some(false)
    } else {
        None
    };
    match pre {
        PreStageOutcome::CycleOrFixedNever => DedupOutcome::Never {
            proved_never: proved,
        },
        PreStageOutcome::UpTo => DedupOutcome::UpTo {
            proved_never: proved,
        },
        PreStageOutcome::Unresolved => {
            let ir = region_from_flat_ops(ops.to_vec(), width);
            match eval_region_with_pool(pool, &ir, init, max_steps_nat, Some(stop_var)) {
                Ok(res) => match res.first_zero {
                    StopResult::Found(t) => t
                        .to_u64()
                        .map_or(DedupOutcome::Errored, DedupOutcome::Found),
                    StopResult::Never => DedupOutcome::Never {
                        proved_never: proved,
                    },
                    StopResult::UpTo(_) => DedupOutcome::UpTo {
                        proved_never: proved,
                    },
                },
                Err(_) => DedupOutcome::Errored,
            }
        }
        PreStageOutcome::Found(t) => DedupOutcome::Found(t),
        PreStageOutcome::NoConsumerNever => DedupOutcome::Never {
            proved_never: Some(true),
        },
    }
}

/// 5-stage frontier hunter worker: stack decode -> Brent `u128` -> bounded `macro_step`
/// -> collision-free `FrontierDedupKey` cache -> single `prove_never_certificate` + `eval_region_with_pool`.
pub(super) fn hunt_frontier_worker(
    frontier_items: &[(u64, EngineClass)],
    next_idx: &AtomicUsize,
    probe_inputs: &[Vec<u64>],
    max_steps: u64,
    primes_only: bool,
) -> HuntWorkerAccum {
    let mut acc = HuntWorkerAccum::default();
    let (mut pool, lim, max_steps_nat) = (Pool::default(), Limits::l0(), Nat::from_u64(max_steps));
    let budget = pool.config().bit_budget;
    let mut dedup: FxHashMap<FrontierDedupKey, DedupOutcome> = FxHashMap::default();
    let mut ops_buf: SmallVec<[CompactOp; MAX_STACK_OPS]> = SmallVec::new();
    let mut init_buf: SmallVec<[Nat; 16]> = SmallVec::new();

    loop {
        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
        if idx >= frontier_items.len() {
            break;
        }
        let (pid, cls) = frontier_items[idx];
        let is_general = cls == EngineClass::GeneralL0;

        // Stage 1: zero-alloc stack decode + `primes_only` filter BEFORE building `RegionIr`.
        ops_buf.clear();
        let width = if let Some((stack_ops, len, w)) = decode_l0_u64_stack(pid) {
            for &op in &stack_ops[..len] {
                ops_buf.push(stack_op_to_compact(op));
            }
            w
        } else {
            let pid_nat = Nat::from_u64(pid);
            let Ok(nodes) = decode(&pid_nat, &lim, None) else {
                continue;
            };
            let Ok(ir) = lower_tree(&nodes) else {
                continue;
            };
            let Some(ops) = ir.flat_ops() else {
                continue;
            };
            ops_buf.extend_from_slice(ops);
            ir.width
        };
        if width == 0
            || (primes_only
                && classify_prime_sieve_l0(&ops_buf, width).0 != PrimeSieveClass::IrreduciblePrime)
        {
            continue;
        }
        if is_general {
            acc.general_l0_pids.push(pid);
        } else if cls == EngineClass::ParametricClosedL0 {
            acc.parametric_closed_count += 1;
        }

        let probes = build_probes_for_width(probe_inputs, width);
        let mut recorded_cryptid = false;
        let mut norm_opt: Option<StrictNormalForm> = None;

        for (probe_idx, probe_u64) in probes.iter().enumerate() {
            // Stage 2: zero-alloc `u128` Brent fast-stepper (`width <= 16`, up to 65,536 steps).
            let mut resume_st = [0u128; 16];
            let pre = match fast_first_zero_brent_u128(
                &ops_buf,
                width,
                probe_u64,
                max_steps,
                &mut resume_st,
            ) {
                Stage2Outcome::Found(t) => PreStageOutcome::Found(t),
                Stage2Outcome::UpTo => PreStageOutcome::UpTo,
                Stage2Outcome::NoConsumerNever => PreStageOutcome::NoConsumerNever,
                Stage2Outcome::CycleNever => PreStageOutcome::CycleOrFixedNever,
                Stage2Outcome::Resume(step_done) => {
                    // Stage 3: bounded `macro_step` jumper resuming from exact `(resume_st, step_done)`.
                    let nat_st: Vec<Nat> = resume_st[..width]
                        .iter()
                        .copied()
                        .map(Nat::from_u128)
                        .collect();
                    match bounded_macro_step_resume(
                        &ops_buf, width, nat_st, step_done, max_steps, &budget,
                    ) {
                        Stage3Outcome::Found(t) => PreStageOutcome::Found(t),
                        Stage3Outcome::UpTo => PreStageOutcome::UpTo,
                        Stage3Outcome::FixedPointNever => PreStageOutcome::CycleOrFixedNever,
                        Stage3Outcome::Unresolved => PreStageOutcome::Unresolved,
                    }
                }
                Stage2Outcome::WideFallback => {
                    if probe_u64[0] == 0 {
                        PreStageOutcome::Found(0)
                    } else if max_steps == 0 {
                        PreStageOutcome::UpTo
                    } else if !ops_buf.iter().any(|op| op.src_slice().contains(&0)) {
                        PreStageOutcome::NoConsumerNever
                    } else {
                        let nat_st: Vec<Nat> =
                            probe_u64.iter().copied().map(Nat::from_u64).collect();
                        match bounded_macro_step_resume(
                            &ops_buf, width, nat_st, 0, max_steps, &budget,
                        ) {
                            Stage3Outcome::Found(t) => PreStageOutcome::Found(t),
                            Stage3Outcome::UpTo => PreStageOutcome::UpTo,
                            Stage3Outcome::FixedPointNever => PreStageOutcome::CycleOrFixedNever,
                            Stage3Outcome::Unresolved => PreStageOutcome::Unresolved,
                        }
                    }
                }
            };

            match pre {
                PreStageOutcome::Found(t) => {
                    acc.update_beaver(t, pid, probe_idx, probe_u64);
                    continue;
                }
                PreStageOutcome::NoConsumerNever => continue,
                PreStageOutcome::CycleOrFixedNever | PreStageOutcome::UpTo
                    if !is_general || recorded_cryptid =>
                {
                    continue;
                }
                _ => {}
            }

            // Stage 4: exact collision-free per-worker dedup cache via `prime_normalize_l0`.
            let nf = norm_opt.get_or_insert_with(|| prime_normalize_l0(&ops_buf, width));
            let Some(canon_stop) = nf.canonical_to_orig.iter().position(|&v| v == 0) else {
                // `0` absent from `canonical_to_orig` with `probe[0] > 0` => `Never`, `proved_never = true`.
                continue;
            };

            let outcome = if let Ok(canon_stop_u8) = u8::try_from(canon_stop) {
                let canon_probe: SmallVec<[u64; 16]> = nf
                    .canonical_to_orig
                    .iter()
                    .map(|&orig| probe_u64[orig as usize])
                    .collect();
                let key = FrontierDedupKey {
                    canon_ops: SmallVec::from_slice(&nf.ops),
                    canon_stop: canon_stop_u8,
                    canon_probe,
                };
                if let Some(hit) = dedup.get(&key).copied() {
                    match hit {
                        DedupOutcome::UpTo { proved_never: None }
                        | DedupOutcome::Never { proved_never: None }
                            if is_general && !recorded_cryptid =>
                        {
                            init_buf.clear();
                            init_buf.extend(key.canon_probe.iter().copied().map(Nat::from_u64));
                            let ok = prove_never_certificate(
                                &key.canon_ops,
                                key.canon_probe.len(),
                                &init_buf,
                                canon_stop,
                                None,
                            )
                            .is_some();
                            let updated = match hit {
                                DedupOutcome::UpTo { .. } => DedupOutcome::UpTo {
                                    proved_never: Some(ok),
                                },
                                _ => DedupOutcome::Never {
                                    proved_never: Some(ok),
                                },
                            };
                            dedup.insert(key, updated);
                            updated
                        }
                        other => other,
                    }
                } else {
                    // Stage 5: prove_never_certificate ONCE (never before Stage 2+3!),
                    // and on Unresolved fallback call eval_region_with_pool directly.
                    init_buf.clear();
                    init_buf.extend(key.canon_probe.iter().copied().map(Nat::from_u64));
                    let res = eval_stage5_direct(
                        &mut pool,
                        &key.canon_ops,
                        &init_buf,
                        canon_stop,
                        &max_steps_nat,
                        is_general,
                        pre,
                    );
                    if dedup.len() >= FRONTIER_DEDUP_CAP {
                        dedup.clear();
                    }
                    dedup.insert(key, res);
                    res
                }
            } else {
                init_buf.clear();
                init_buf.extend(probe_u64.iter().copied().map(Nat::from_u64));
                eval_stage5_direct(
                    &mut pool,
                    &ops_buf,
                    &init_buf,
                    0,
                    &max_steps_nat,
                    is_general,
                    pre,
                )
            };

            match outcome {
                DedupOutcome::Found(t) => acc.update_beaver(t, pid, probe_idx, probe_u64),
                DedupOutcome::UpTo {
                    proved_never: Some(false),
                }
                | DedupOutcome::Never {
                    proved_never: Some(false),
                } if is_general && !recorded_cryptid => {
                    let kind = match pre {
                        PreStageOutcome::UpTo => "up_to",
                        PreStageOutcome::CycleOrFixedNever => "never",
                        _ if matches!(outcome, DedupOutcome::UpTo { .. }) => "up_to",
                        _ => "never",
                    };
                    acc.unproven_cryptids.push(UnprovenCryptid {
                        pid,
                        width,
                        kind: kind.to_owned(),
                        probe: probe_u64.clone(),
                    });
                    recorded_cryptid = true;
                }
                _ => {}
            }
        }
    }
    acc
}

/// Exact fallback classification for rare PIDs exceeding stack bounds (`ops > 32` or `width > 64`)
/// or unaligned scalar head/tail slices.
pub(super) fn classify_slow_exact(pid: u64) -> EngineClass {
    let lim = Limits::l0();
    let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
        return EngineClass::GeneralL0;
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return EngineClass::GeneralL0;
    };
    classify_region_engine(&ir)
}

/// Inclusive scalar sweep over `[start, end_incl]` handling `pid == u64::MAX` without overflow.
pub(super) fn sweep_scalar_slice_incl(
    start: u64,
    end_incl: u64,
    collect_frontier: bool,
) -> ([u64; 16], u64, Vec<(u64, EngineClass)>) {
    let (mut counts, mut mono_count, mut frontier) = ([0u64; 16], 0u64, Vec::new());
    if start > end_incl {
        return (counts, mono_count, frontier);
    }
    for pid in start..=end_incl {
        if classify_pid_l0_monotonicity(pid).is_monotone() {
            mono_count += 1;
        }
        let cls =
            try_classify_l0_u64_fast(pid, None, None).unwrap_or_else(|| classify_slow_exact(pid));
        counts[class_slot(cls)] += 1;
        if collect_frontier && is_frontier_class(cls) {
            frontier.push((pid, cls));
        }
    }
    (counts, mono_count, frontier)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l0::pass_polyhedron::{
        try_prove_never_pass_linear, verify_pass_linear_cert, PassLinearInvariantCert,
    };
    use crate::l0::simd_census::run_l0_simd_census;
    use std::collections::BTreeMap;

    #[test]
    fn clipped_tail_reports_only_classified_pids() {
        for available in [1, 2, 18, 19, 5001] {
            let start = u64::MAX - (available - 1);
            let clipped = run_l0_simd_census(start, u64::MAX, Some(2), true);
            let exact = run_l0_simd_census(start, available, Some(1), true);
            assert_eq!(clipped.count, available);
            assert_eq!(clipped.class_counts, exact.class_counts);
            assert_eq!(clipped.frontier_pids, exact.frontier_pids);
            assert_eq!(clipped.monotone_count + clipped.zero_test_count, available);
            assert_eq!(
                clipped.class_counts.iter().map(|c| c.1).sum::<u64>(),
                available
            );
        }
        assert_eq!(run_l0_simd_census(u64::MAX, 0, None, false).count, 0);
    }

    fn assert_exact_parity(start: u64, count: u64, label: &str) {
        let simd = run_l0_simd_census(start, count, Some(1), true);
        let (mut scalar_counts, mut scalar_frontier) = (BTreeMap::new(), Vec::new());
        for offset in 0..count {
            let pid = start + offset;
            let cls = classify_slow_exact(pid);
            *scalar_counts.entry(cls.label()).or_insert(0u64) += 1;
            if is_frontier_class(cls) {
                scalar_frontier.push(pid);
            }
        }
        let simd_map: BTreeMap<String, u64> = simd.class_counts.into_iter().collect();
        assert_eq!(simd_map, scalar_counts, "[{label}] class_counts mismatch");
        let mut simd_f = simd.frontier_pids;
        simd_f.sort_unstable();
        scalar_frontier.sort_unstable();
        assert_eq!(simd_f, scalar_frontier, "[{label}] frontier_pids mismatch");
    }

    #[test]
    fn simd_census_exact_parity_low_32b_and_64b_tails() {
        assert_exact_parity(1, 50_000, "1..50k");
        assert_exact_parity(u32::MAX as u64 - 49_999, 50_000, "32b-tail 50k");
        assert_exact_parity(u64::MAX - 49_999, 50_000, "64b-tail 50k");
    }

    #[test]
    fn four_64b_tail_cryptids_and_odd_step_halting_controls() {
        for &pid in &[
            18446744073709306239u64,
            18446744073709309407,
            18446744073709312647,
            18446744073709319199,
        ] {
            let pid_nat = Nat::from_u64(pid);
            let ir = lower_tree(&decode(&pid_nat, &Limits::l0(), None).unwrap()).unwrap();
            let ops = ir.flat_ops().unwrap();
            let mut init = vec![Nat::from_u64(2); ir.width];
            init[0] = Nat::from_u64(3);
            let cert =
                crate::proof_cert::prove_never_certificate(ops, ir.width, &init, 0, Some(&pid_nat))
                    .unwrap_or_else(|| panic!("failed to prove {pid}"));
            crate::proof_cert::verify_proof_certificate(ops, ir.width, &init, &cert).unwrap();
            let lean = crate::lean4_export::export_lean4_theorem(ops, ir.width, &init, &cert);
            assert!(!lean.contains("sorry") && !lean.contains("native_decide"));
            if let Ok(dir) = std::env::var("BLIND_DUMP_LEAN_DIR") {
                let _ = std::fs::create_dir_all(&dir);
                let _ = std::fs::write(
                    format!("{dir}/pid_{pid}.lean"),
                    format!("{lean}\n#print axioms BlindCert.never_zero\n"),
                );
            }
        }
        // Adversarial period-2 halting control: halts on ODD step t = 3 (even steps t=0,2 stay >0).
        let mk = |s: &[u32], g: &[u32], t: &[u32]| CompactOp::from_slices(s, g, t);
        let nats = |xs: &[u64]| xs.iter().copied().map(Nat::from_u64).collect::<Vec<_>>();
        let odd3_ops = vec![
            mk(&[0, 1], &[], &[2]),
            mk(&[0, 4], &[], &[5]),
            mk(&[3], &[], &[0, 1]),
            mk(&[2], &[], &[3]),
            mk(&[5], &[], &[4]),
        ];
        let odd3_init = nats(&[5, 2, 0, 0, 1, 0]);
        let mut st = odd3_init.clone();
        let hit = (1..=10).find(|_| {
            crate::literal::step_ops_nat(&odd3_ops, &mut st);
            st[0].is_zero()
        });
        assert_eq!(hit, Some(3));
        assert!(try_prove_never_pass_linear(&odd3_ops, 6, &odd3_init, 0).is_none());

        // Adversarial forgery check on PassLinearInvariantCert step_period=2 missing mid_safety.
        let p2_ops = vec![
            mk(&[0, 2], &[], &[1, 4]),
            mk(&[1, 3], &[], &[0, 2]),
            mk(&[4], &[], &[1, 3]),
        ];
        let p2_init = nats(&[2, 2, 1, 0, 0]);
        let mut cert: PassLinearInvariantCert =
            try_prove_never_pass_linear(&p2_ops, 5, &p2_init, 0).unwrap();
        verify_pass_linear_cert(&p2_ops, 5, &p2_init, 0, &cert).unwrap();
        cert.step_period = 2;
        assert!(verify_pass_linear_cert(&p2_ops, 5, &p2_init, 0, &cert).is_err());

        // Genuine step_period=2 certificate & Lean 4 export check (convex hull hits x0==x1 halt).
        let alt_ops = vec![
            mk(&[0, 1], &[], &[2]),
            mk(&[0], &[], &[3]),
            mk(&[1], &[], &[0, 4]),
            mk(&[4], &[], &[0, 0]),
            mk(&[3], &[], &[0, 4]),
            mk(&[4], &[], &[1, 1]),
            mk(&[2], &[], &[1]),
        ];
        let alt_init = nats(&[3, 1, 0, 0, 0]);
        let ac = try_prove_never_pass_linear(&alt_ops, 5, &alt_init, 0).unwrap();
        assert_eq!(ac.step_period, 2);
        verify_pass_linear_cert(&alt_ops, 5, &alt_init, 0, &ac).unwrap();
        if let Ok(dir) = std::env::var("BLIND_DUMP_LEAN_DIR") {
            let pc = crate::proof_cert::ProofCertificate {
                pid: None,
                width: 5,
                stop_var: 0,
                initial: alt_init.iter().map(Nat::to_decimal_string).collect(),
                ops_count: alt_ops.len(),
                axiom: crate::proof_cert::ProofAxiom::PassLinearInvariant(ac),
            };
            let lean = crate::lean4_export::export_lean4_theorem(&alt_ops, 5, &alt_init, &pc);
            let _ = std::fs::write(
                format!("{dir}/step2_alt.lean"),
                format!("{lean}\n#print axioms BlindCert.never_zero\n"),
            );
        }
    }

    #[test]
    #[ignore]
    fn bench_64b_tail_1m_and_hunt() {
        let s200 = run_l0_simd_census(u64::MAX - 199_999, 200_000, None, true);
        let start = u64::MAX - 999_999;
        let s_mt = run_l0_simd_census(start, 1_000_000, None, true);
        let s_1t = run_l0_simd_census(start, 1_000_000, Some(1), true);
        let h = crate::l0::simd_census::hunt_frontier_batch(start, 1_000_000, &[], 2000, 0);
        println!(
            "200k MT: {:.1} ms ({:.3}M PID/s) | 1M MT: {:.1} ms ({:.3}M PID/s) | 1M 1T: {:.1} ms ({:.3}M PID/s) | unproven={}",
            s200.elapsed_ms,
            s200.pids_per_sec / 1e6,
            s_mt.elapsed_ms,
            s_mt.pids_per_sec / 1e6,
            s_1t.elapsed_ms,
            s_1t.pids_per_sec / 1e6,
            h.unproven_cryptids.len()
        );
        assert!(h.unproven_cryptids.len() <= 2);
    }
}
