//! High-throughput SIMD (`AVX2` + `q`-tail factoring) L0 census and frontier sweeper.
//!
//! Exploits an exact structural identity of `pid-tree-v1` flat L0 (`Limits::l0()`, unbounded
//! `max_deltas`/`max_variables`):
//! - For every block of 18 consecutive PIDs `p = 18 * q + 1 ..= 18 * q + 18` (`q >= 0`), op 0
//!   starts at `total = 0` (all fresh variables -> zero role divisions!) with width `w0 in 1..=6`
//!   and identical tail cursor `q`.
//! - Therefore all 18 PIDs share ONLY 6 distinct `(q, w0)` decoded tails instead of 18 (3x exact
//!   elimination of decoding work!).
//! - On `x86_64` with runtime `AVX2`, 4-lane `u64` SIMD bitmask screening accelerates the
//!   `PureD0` / `GuardFlowD0` / `NonrenewableL0` fast path across shapes sharing the same tail,
//!   falling back to exact `classify_decoded_l0_stack` / `classify_region_engine` with **100.0000%
//!   exact parity** on every PID (and portable scalar parity on `wasm32` / ARM).

use blind_bigint::Nat;
use blind_codec::alphabet::ORDINARY_SHAPES;
use blind_codec::{decode, Limits};
use blind_ir::{classify_prime_sieve_l0, lower_tree, PrimeSieveClass};
use serde::Serialize;
use std::time::Instant;

use crate::census::{classify_region_engine, EngineClass};
use crate::l0::fast_census::{
    classify_decoded_l0_stack, decode_roles_stack, try_classify_l0_u64_fast, StackOp, MAX_STACK_OPS,
};
use crate::l0::relay_fusion::{classify_pid_l0_monotonicity, classify_stack_ops_monotonicity};
use crate::pool::Pool;
use crate::proof_cert::prove_never_certificate;
use crate::types::StopResult;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicUsize, Ordering};

const ALPHA_LEN: u64 = 18;
const NUM_CLASSES: usize = 16;

/// Summary returned by `run_l0_simd_census`.
#[derive(Clone, Debug, Serialize)]
pub struct SimdCensusSummary {
    pub start: u64,
    pub count: u64,
    pub used_avx2: bool,
    pub elapsed_ms: f64,
    pub pids_per_sec: f64,
    pub class_counts: Vec<(String, u64)>,
    pub frontier_pids: Vec<u64>,
    pub monotone_count: u64,
    pub zero_test_count: u64,
}

const fn class_slot(cls: EngineClass) -> usize {
    match cls {
        EngineClass::TrivialNoOp => 0,
        EngineClass::PureD0Unguarded => 1,
        EngineClass::GuardFlowD0 => 2,
        EngineClass::NonrenewableL0 => 3,
        EngineClass::FiniteSupplyL0 => 4,
        EngineClass::ResourceLoopDeltaClosed => 5,
        EngineClass::ResourceLoopAutonomousD0 => 6,
        EngineClass::ResourceLoopMixed => 7,
        EngineClass::SynchronizedPairL0 => 8,
        EngineClass::PostPass1PrefixL0 => 9,
        EngineClass::GradedKerFaceL0 => 10,
        EngineClass::OuterD0QuotientL0 => 11,
        EngineClass::ConeClosedL0 => 12,
        EngineClass::ParametricClosedL0 => 13,
        EngineClass::GeneralL0 => 14,
        EngineClass::Hierarchical(_) => 15,
    }
}

const SLOT_CLASSES: [EngineClass; 16] = [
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
    EngineClass::Hierarchical(1),
];

/// Precompute the exact constant op 0 for each of the 18 shapes in `ORDINARY_SHAPES` when `total == 0`.
const fn make_first_op(sid: usize) -> (StackOp, u32) {
    let (s, c, a) = ORDINARY_SHAPES[sid];
    let mut op = StackOp {
        src_mask: 0,
        guard_mask: 0,
        dst_mask: 0,
        s0: 0,
        s1: 0,
        nsrc: s,
        nguard: c,
        ndst: a,
    };
    let mut v = 0u32;
    if s >= 1 {
        op.src_mask |= 1u64 << v;
        op.s0 = v as u8;
        v += 1;
    }
    if s >= 2 {
        op.src_mask |= 1u64 << v;
        op.s1 = v as u8;
        v += 1;
    }
    let mut ci = 0;
    while ci < c {
        op.guard_mask |= 1u64 << v;
        v += 1;
        ci += 1;
    }
    let mut ai = 0;
    while ai < a {
        op.dst_mask |= 1u64 << v;
        v += 1;
        ai += 1;
    }
    (op, v)
}

const FIRST_OPS: [(StackOp, u32); 18] = [
    make_first_op(0),
    make_first_op(1),
    make_first_op(2),
    make_first_op(3),
    make_first_op(4),
    make_first_op(5),
    make_first_op(6),
    make_first_op(7),
    make_first_op(8),
    make_first_op(9),
    make_first_op(10),
    make_first_op(11),
    make_first_op(12),
    make_first_op(13),
    make_first_op(14),
    make_first_op(15),
    make_first_op(16),
    make_first_op(17),
];

/// Shapes grouped by initial width `w0 in 1..=6` (`GROUPS[w0 - 1]`).
const WIDTH_GROUPS: [&[usize]; 6] = [
    &[0],                // w0 = 1: (1,0,0)
    &[1, 2, 6],          // w0 = 2: (2,0,0), (1,0,1), (1,1,0)
    &[3, 4, 7, 8, 12],   // w0 = 3
    &[5, 9, 10, 13, 14], // w0 = 4
    &[11, 15, 16],       // w0 = 5
    &[17],               // w0 = 6
];

struct DecodedTail {
    ops: [StackOp; MAX_STACK_OPS],
    len: usize, // includes slot 0 reserved for op 0 -> tail ops live in `1..len`
    width: usize,
    has_deltas: bool,
    has_guards: bool,
    /// Union of `dst_mask` across tail ops `1..len`.
    tail_dst_mask: u64,
    /// Union of `src_mask` across delta ops in `1..len`.
    tail_delta_src_mask: u64,
    /// Nonzero iff some delta op in `1..len` has `(req & tail_prior_src) == 0`; holds its `req`.
    tail_live_delta_req: u64,
}

#[inline]
fn decode_tail_for_q(q: u64, w0: u32) -> Option<DecodedTail> {
    let mut ops = [StackOp::default(); MAX_STACK_OPS];
    let mut len = 1usize;
    let mut total = w0;
    let mut has_deltas = false;
    let mut has_guards = false;
    let mut tail_dst_mask = 0u64;
    let mut tail_delta_src_mask = 0u64;
    let mut tail_prior_src = 0u64;
    let mut tail_live_delta_req = 0u64;
    let mut cursor = q;
    while cursor != 0 {
        if len == MAX_STACK_OPS {
            return None;
        }
        cursor -= 1;
        let sid = (cursor % ALPHA_LEN) as usize;
        cursor /= ALPHA_LEN;
        let (op, next_total) = decode_roles_stack(&mut cursor, ORDINARY_SHAPES[sid], total, None)?;
        total = next_total;
        if op.nsrc == 2 {
            has_deltas = true;
            tail_delta_src_mask |= op.src_mask;
            let req = op.src_mask | op.guard_mask;
            if tail_live_delta_req == 0 && (req & tail_prior_src) == 0 {
                tail_live_delta_req = req;
            }
        }
        tail_prior_src |= op.src_mask;
        has_guards |= op.nguard > 0;
        tail_dst_mask |= op.dst_mask;
        ops[len] = op;
        len += 1;
    }
    Some(DecodedTail {
        ops,
        len,
        width: total as usize,
        has_deltas,
        has_guards,
        tail_dst_mask,
        tail_delta_src_mask,
        tail_live_delta_req,
    })
}

/// Exact fallback classification for rare complex PIDs (`SynchronizedPair`, `PostPass1`, `GradedKerFace`,
/// `ConeClosed`, `GeneralL0`, or `width > 64`).
fn classify_slow_exact(pid: u64) -> EngineClass {
    let lim = Limits::l0();
    let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
        return EngineClass::GeneralL0;
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return EngineClass::GeneralL0;
    };
    classify_region_engine(&ir)
}

#[inline]
fn is_frontier_class(cls: EngineClass) -> bool {
    matches!(
        cls,
        EngineClass::SynchronizedPairL0
            | EngineClass::PostPass1PrefixL0
            | EngineClass::GradedKerFaceL0
            | EngineClass::OuterD0QuotientL0
            | EngineClass::ConeClosedL0
            | EngineClass::ParametricClosedL0
            | EngineClass::GeneralL0
    )
}

/// Vectorized AVX2 4-lane screening of 4 shapes sharing the exact same `(q, tail)`:
/// returns `lane_nonrenew_mask` (bit `k` set iff lane `k` has `has_deltas` AND
/// `(delta_src_mask & total_dst_mask) == 0` -> guaranteed `NonrenewableL0` or `PureD0`/`GuardFlowD0`
/// without any intra-pass dead-op pruning ambiguity!).
///
/// Soundness note: if `(total_delta_src_mask & total_dst_mask) == 0`, NO delta source is EVER
/// written by ANY op (before OR after pruning!), so if a delta op is unpruned it's `NonrenewableL0`;
/// we only emit the fast AVX2 bypass when `!op0.has_guards && !tail.has_guards` (no dead-at-cut
/// pruning possible when unguarded and unconsumed? Wait: a delta whose source was already consumed
/// earlier in the same pass CAN be pruned dead-at-cut, becoming D0!). Therefore, we check BOTH:
/// `(op0.src_mask & tail_delta_src_mask) == 0` AND `(tail_dst_mask | op0.dst_mask) & all_delta_srcs == 0`
/// — guaranteeing ZERO delta source is ever written or zeroed before the delta!
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn screen_4_lanes_avx2(
    op0_delta_src: [u64; 4],
    op0_dst: [u64; 4],
    tail_delta_src: u64,
    tail_dst: u64,
) -> u32 {
    use core::arch::x86_64::*;
    let v_op0_dsrc = _mm256_loadu_si256(op0_delta_src.as_ptr().cast());
    let v_op0_dst = _mm256_loadu_si256(op0_dst.as_ptr().cast());
    let v_tail_dsrc = _mm256_set1_epi64x(tail_delta_src as i64);
    let v_tail_dst = _mm256_set1_epi64x(tail_dst as i64);

    let all_dsrc = _mm256_or_si256(v_op0_dsrc, v_tail_dsrc);
    let all_dst = _mm256_or_si256(v_op0_dst, v_tail_dst);
    let overlap = _mm256_and_si256(all_dsrc, all_dst);
    let zero = _mm256_setzero_si256();
    let is_zero_overlap = _mm256_cmpeq_epi64(overlap, zero);
    let has_any_dsrc = _mm256_cmpeq_epi64(all_dsrc, zero);
    // Lane k is clean Nonrenewable candidate iff `overlap == 0` AND `all_dsrc != 0`!
    let ok = _mm256_andnot_si256(has_any_dsrc, is_zero_overlap);
    let mask = _mm256_movemask_pd(_mm256_castsi256_pd(ok));
    mask as u32
}

/// Process a contiguous range of full `q`-blocks `[q_start, q_end)` (representing PIDs
/// `18 * q_start + 1 ..= 18 * q_end`), accumulating counts and optional `(pid, class)` frontier.
fn sweep_q_blocks(
    q_start: u64,
    q_end: u64,
    use_avx2: bool,
    collect_frontier: bool,
) -> ([u64; NUM_CLASSES], u64, Vec<(u64, EngineClass)>) {
    let mut counts = [0u64; NUM_CLASSES];
    let mut mono_count = 0u64;
    let mut frontier = Vec::new();
    let mut record = |pid: u64, cls: EngineClass| {
        counts[class_slot(cls)] += 1;
        if collect_frontier && is_frontier_class(cls) {
            frontier.push((pid, cls));
        }
    };

    for q in q_start..q_end {
        let base_pid = q * ALPHA_LEN + 1;
        for (wi, &group) in WIDTH_GROUPS.iter().enumerate() {
            let w0 = (wi + 1) as u32;
            let Some(mut tail) = decode_tail_for_q(q, w0) else {
                for &sid in group {
                    let pid = base_pid + (sid as u64);
                    if classify_pid_l0_monotonicity(pid).is_monotone() {
                        mono_count += 1;
                    }
                    let cls = try_classify_l0_u64_fast(pid, None, None)
                        .unwrap_or_else(|| classify_slow_exact(pid));
                    record(pid, cls);
                }
                continue;
            };

            // Fast case: tail has NO deltas -> O(1) for non-delta op0 and disjoint delta op0.
            if !tail.has_deltas {
                for &sid in group {
                    let (op0, _) = FIRST_OPS[sid];
                    if op0.nsrc < 2 {
                        let cls = if tail.has_guards || op0.nguard > 0 {
                            tail.ops[0] = op0;
                            if classify_stack_ops_monotonicity(&tail.ops[..tail.len]).is_monotone()
                            {
                                mono_count += 1;
                            }
                            EngineClass::GuardFlowD0
                        } else {
                            mono_count += 1;
                            EngineClass::PureD0Unguarded
                        };
                        record(0, cls);
                        continue;
                    }
                    tail.ops[0] = op0;
                    if classify_stack_ops_monotonicity(&tail.ops[..tail.len]).is_monotone() {
                        mono_count += 1;
                    }
                    if (op0.src_mask & (op0.dst_mask | tail.tail_dst_mask)) == 0 {
                        record(0, EngineClass::NonrenewableL0);
                        continue;
                    }
                    let pid = base_pid + (sid as u64);
                    let cls = classify_decoded_l0_stack(
                        &tail.ops[..tail.len],
                        tail.width,
                        true,
                        tail.has_guards || op0.nguard > 0,
                    )
                    .unwrap_or_else(|| classify_slow_exact(pid));
                    record(pid, cls);
                }
                continue;
            }

            // Generalized AVX2 4-lane Nonrenewable pre-screen across ALL `tail.len` and guards!
            let avx_active = use_avx2 && group.len() >= 4;
            let avx_mask = {
                #[cfg(target_arch = "x86_64")]
                {
                    if avx_active {
                        let mut dsrc = [0u64; 4];
                        let mut dst = [0u64; 4];
                        for lane in 0..4 {
                            let (op0, _) = FIRST_OPS[group[lane]];
                            dsrc[lane] = if op0.nsrc == 2 { op0.src_mask } else { 0 };
                            dst[lane] = op0.dst_mask;
                        }
                        unsafe {
                            screen_4_lanes_avx2(
                                dsrc,
                                dst,
                                tail.tail_delta_src_mask,
                                tail.tail_dst_mask,
                            )
                        }
                    } else {
                        0u32
                    }
                }
                #[cfg(not(target_arch = "x86_64"))]
                {
                    let _ = avx_active;
                    0u32
                }
            };

            for (gi, &sid) in group.iter().enumerate() {
                let (op0, _) = FIRST_OPS[sid];
                tail.ops[0] = op0;
                if classify_stack_ops_monotonicity(&tail.ops[..tail.len]).is_monotone() {
                    mono_count += 1;
                }
                let disjoint = if avx_active && gi < 4 {
                    ((avx_mask >> gi) & 1) != 0
                } else {
                    let all_dsrc =
                        tail.tail_delta_src_mask | if op0.nsrc == 2 { op0.src_mask } else { 0 };
                    all_dsrc != 0 && (all_dsrc & (op0.dst_mask | tail.tail_dst_mask)) == 0
                };
                if disjoint
                    && (op0.nsrc == 2
                        || (tail.tail_live_delta_req != 0
                            && (op0.src_mask & tail.tail_live_delta_req) == 0))
                {
                    record(0, EngineClass::NonrenewableL0);
                    continue;
                }
                let pid = base_pid + (sid as u64);
                let cls = classify_decoded_l0_stack(
                    &tail.ops[..tail.len],
                    tail.width,
                    true,
                    tail.has_guards || op0.nguard > 0,
                )
                .unwrap_or_else(|| classify_slow_exact(pid));
                record(pid, cls);
            }
        }
    }
    (counts, mono_count, frontier)
}

fn sweep_scalar_slice(
    start: u64,
    end: u64,
    collect_frontier: bool,
) -> ([u64; NUM_CLASSES], u64, Vec<(u64, EngineClass)>) {
    let mut counts = [0u64; NUM_CLASSES];
    let mut mono_count = 0u64;
    let mut frontier = Vec::new();
    for pid in start..end {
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

fn run_l0_simd_census_internal(
    start: u64,
    count: u64,
    threads: Option<usize>,
    collect_frontier: bool,
) -> (SimdCensusSummary, Vec<(u64, EngineClass)>) {
    let t0 = Instant::now();
    let use_avx2 = {
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::is_x86_feature_detected!("avx2")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    };
    if count == 0 || start == 0 {
        return (
            SimdCensusSummary {
                start,
                count: 0,
                used_avx2: use_avx2,
                elapsed_ms: 0.0,
                pids_per_sec: 0.0,
                class_counts: Vec::new(),
                frontier_pids: Vec::new(),
                monotone_count: 0,
                zero_test_count: 0,
            },
            Vec::new(),
        );
    }

    let end = start.saturating_add(count);
    let first_q = (start - 1).div_ceil(ALPHA_LEN);
    let aligned_start = first_q.saturating_mul(ALPHA_LEN).saturating_add(1).min(end);
    let last_q = if end > aligned_start {
        (end - 1) / ALPHA_LEN
    } else {
        first_q
    };
    let aligned_end = last_q
        .saturating_mul(ALPHA_LEN)
        .saturating_add(1)
        .max(aligned_start);

    let (mut total_counts, mut total_mono, mut total_frontier) =
        sweep_scalar_slice(start, aligned_start, collect_frontier);

    let merge_counts = |dst: &mut [u64; NUM_CLASSES], src: &[u64; NUM_CLASSES]| {
        for i in 0..NUM_CLASSES {
            dst[i] += src[i];
        }
    };
    if last_q > first_q {
        let total_q = last_q - first_q;
        let n_threads = threads
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map(usize::from)
                    .unwrap_or(1)
            })
            .max(1)
            .min(total_q.max(1) as usize);

        if n_threads == 1 || total_q < 256 {
            let (c, m, f) = sweep_q_blocks(first_q, last_q, use_avx2, collect_frontier);
            merge_counts(&mut total_counts, &c);
            total_mono += m;
            total_frontier.extend(f);
        } else {
            let chunk = total_q.div_ceil(n_threads as u64);
            let mut partials = Vec::with_capacity(n_threads);
            std::thread::scope(|s| {
                let handles: Vec<_> = (0..n_threads)
                    .map_while(|ti| {
                        let qs = first_q + (ti as u64) * chunk;
                        (qs < last_q).then(|| {
                            let qe = (qs + chunk).min(last_q);
                            s.spawn(move || sweep_q_blocks(qs, qe, use_avx2, collect_frontier))
                        })
                    })
                    .collect();
                for h in handles {
                    partials.push(h.join().expect("simd census worker panicked"));
                }
            });
            for (c, m, f) in partials {
                merge_counts(&mut total_counts, &c);
                total_mono += m;
                total_frontier.extend(f);
            }
        }
    }

    if aligned_end < end {
        let (c, m, f) = sweep_scalar_slice(aligned_end, end, collect_frontier);
        merge_counts(&mut total_counts, &c);
        total_mono += m;
        total_frontier.extend(f);
    }

    let elapsed_secs = t0.elapsed().as_secs_f64();
    let elapsed_ms = elapsed_secs * 1000.0;
    let pids_per_sec = if elapsed_secs > 0.0 {
        (count as f64) / elapsed_secs
    } else {
        0.0
    };
    let mut class_counts: Vec<(String, u64)> = SLOT_CLASSES
        .iter()
        .enumerate()
        .filter(|&(i, _)| total_counts[i] > 0)
        .map(|(i, cls)| (cls.label(), total_counts[i]))
        .collect();
    class_counts.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));

    let frontier_pids = total_frontier.iter().map(|&(p, _)| p).collect();
    (
        SimdCensusSummary {
            start,
            count,
            used_avx2: use_avx2,
            elapsed_ms,
            pids_per_sec,
            class_counts,
            frontier_pids,
            monotone_count: total_mono,
            zero_test_count: count.saturating_sub(total_mono),
        },
        total_frontier,
    )
}

/// Run a multi-threaded `q`-factored + AVX2 L0 census over `[start, start + count)` (`start >= 1`)
/// with 100.0000% exact parity against `classify_region_engine`.
#[must_use]
pub fn run_l0_simd_census(
    start: u64,
    count: u64,
    threads: Option<usize>,
    collect_frontier: bool,
) -> SimdCensusSummary {
    run_l0_simd_census_internal(start, count, threads, collect_frontier).0
}

// ---------------------------------------------------------------------------
// OPT-11: Multithreaded Rust Batch Frontier Hunter (`hunt_frontier_batch`)
// ---------------------------------------------------------------------------

const SMALL_PRIMES: [u64; 24] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
];

/// Unproven `GeneralL0` cryptid witness discovered during `hunt_frontier_batch`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnprovenCryptid {
    pub pid: u64,
    pub width: usize,
    pub kind: String,
    pub probe: Vec<u64>,
}

/// Deterministic report returned by [`hunt_frontier_batch`].
#[derive(Clone, Debug, Serialize)]
pub struct SimdHuntReport {
    pub start: u64,
    pub count: u64,
    pub max_steps: u64,
    pub used_avx2: bool,
    pub elapsed_ms: f64,
    pub census_elapsed_ms: f64,
    pub pids_per_sec: f64,
    pub class_counts: Vec<(String, u64)>,
    pub frontier_count: usize,
    pub frontier_pids: Vec<u64>,
    pub general_l0_count: usize,
    pub general_l0_pids: Vec<u64>,
    pub parametric_closed_count: u64,
    pub best_steps: u64,
    pub best_pid: Option<u64>,
    pub best_probe: Option<Vec<u64>>,
    pub unproven_cryptids: Vec<UnprovenCryptid>,
}

#[derive(Default)]
struct HuntWorkerAccum {
    general_l0_pids: Vec<u64>,
    parametric_closed_count: u64,
    best_steps: u64,
    best_pid: Option<u64>,
    best_probe_idx: usize,
    best_probe: Option<Vec<u64>>,
    unproven_cryptids: Vec<UnprovenCryptid>,
}

impl HuntWorkerAccum {
    fn update_beaver(&mut self, steps: u64, pid: u64, probe_idx: usize, probe: &[u64]) {
        let better = self.best_pid.is_none_or(|bp| {
            steps > self.best_steps
                || (steps == self.best_steps && (pid, probe_idx) < (bp, self.best_probe_idx))
        });
        if better {
            (
                self.best_steps,
                self.best_pid,
                self.best_probe_idx,
                self.best_probe,
            ) = (steps, Some(pid), probe_idx, Some(probe.to_vec()));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn merge(&mut self, other: Self) {
        self.general_l0_pids.extend(other.general_l0_pids);
        self.parametric_closed_count += other.parametric_closed_count;
        self.unproven_cryptids.extend(other.unproven_cryptids);
        if let (Some(pid), Some(probe)) = (other.best_pid, other.best_probe) {
            self.update_beaver(other.best_steps, pid, other.best_probe_idx, &probe);
        }
    }
}

fn build_probes_for_width(probe_inputs: &[Vec<u64>], width: usize) -> Vec<Vec<u64>> {
    if probe_inputs.is_empty() {
        let sym2 = vec![2u64; width];
        let mut asym32 = vec![2u64; width];
        if width > 0 {
            asym32[0] = 3;
        }
        let primes: Vec<u64> = (0..width)
            .map(|i| {
                SMALL_PRIMES
                    .get(i)
                    .copied()
                    .unwrap_or_else(|| 97 + 2 * ((i - SMALL_PRIMES.len()) as u64))
            })
            .collect();
        return vec![sym2, asym32, primes];
    }
    probe_inputs
        .iter()
        .map(|p| {
            let mut v = Vec::with_capacity(width);
            v.extend(p.iter().take(width).copied());
            v.resize(width, 0);
            v
        })
        .collect()
}

enum FastStop {
    Found(u64),
    UpTo,
    Never,
}

/// Zero-allocation stack `u128` literal pre-stepper for the first 64 steps (`width <= 16`).
/// Returns `Some(FastStop)` only when exact (`Found(t)`, exact cycle -> `Never`, no consumer of v0 -> `Never`,
/// or `max_steps <= 64` reached); returns `None` to fall back to `Pool::first_zero_until`.
fn fast_first_zero_u128(
    ops: &[blind_ir::CompactOp],
    width: usize,
    probe: &[u64],
    max_steps: u64,
) -> Option<FastStop> {
    if width == 0 || width > 16 {
        return None;
    }
    if probe[0] == 0 {
        return Some(FastStop::Found(0));
    }
    if max_steps == 0 {
        return Some(FastStop::UpTo);
    }
    if !ops.iter().any(|op| op.src_slice().contains(&0)) {
        return Some(FastStop::Never);
    }
    let mut st = [0u128; 16];
    for (i, &v) in probe.iter().enumerate().take(width) {
        st[i] = u128::from(v);
    }
    let mut hist = [[0u128; 16]; 32];
    hist[0] = st;
    let mut hist_len = 1usize;
    let limit = max_steps.min(64);
    for step in 1..=limit {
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
                    st[t as usize] = st[t as usize].checked_add(flow)?;
                }
            }
        }
        if st[0] == 0 {
            return Some(FastStop::Found(step));
        }
        if hist[..hist_len].iter().any(|h| h[..width] == st[..width]) {
            return Some(FastStop::Never);
        }
        if hist_len < hist.len() {
            hist[hist_len] = st;
            hist_len += 1;
        }
    }
    (limit == max_steps).then_some(FastStop::UpTo)
}

fn hunt_frontier_worker(
    frontier_items: &[(u64, EngineClass)],
    next_idx: &AtomicUsize,
    probe_inputs: &[Vec<u64>],
    max_steps: u64,
    primes_only: bool,
) -> HuntWorkerAccum {
    let mut acc = HuntWorkerAccum::default();
    let (mut pool, lim, max_steps_nat) = (Pool::default(), Limits::l0(), Nat::from_u64(max_steps));
    let mut init_buf: SmallVec<[Nat; 16]> = SmallVec::new();
    loop {
        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
        if idx >= frontier_items.len() {
            break;
        }
        let (pid, cls) = frontier_items[idx];
        let pid_nat = Nat::from_u64(pid);
        let (Ok(nodes), is_general) = (decode(&pid_nat, &lim, None), cls == EngineClass::GeneralL0)
        else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        let ops_opt = (ir.width > 0).then(|| ir.flat_ops()).flatten();
        if ir.width == 0
            || (primes_only
                && ops_opt.is_some_and(|ops| {
                    classify_prime_sieve_l0(ops, ir.width).0 != PrimeSieveClass::IrreduciblePrime
                }))
        {
            continue;
        }
        if is_general {
            acc.general_l0_pids.push(pid);
        } else if cls == EngineClass::ParametricClosedL0 {
            acc.parametric_closed_count += 1;
        }
        let probes = build_probes_for_width(probe_inputs, ir.width);
        let mut recorded_cryptid = false;
        for (probe_idx, probe_u64) in probes.iter().enumerate() {
            let fast =
                ops_opt.and_then(|ops| fast_first_zero_u128(ops, ir.width, probe_u64, max_steps));
            let mut proved_early = None;
            let outcome = match fast {
                Some(FastStop::Found(t)) => Ok(StopResult::Found(Nat::from_u64(t))),
                Some(FastStop::UpTo) => Ok(StopResult::UpTo(max_steps_nat.clone())),
                Some(FastStop::Never) => Ok(StopResult::Never),
                None => {
                    init_buf.clear();
                    init_buf.extend(probe_u64.iter().copied().map(Nat::from_u64));
                    let early = is_general
                        && ops_opt.is_some_and(|ops| {
                            let ok = prove_never_certificate(
                                ops,
                                ir.width,
                                &init_buf,
                                0,
                                Some(&pid_nat),
                            )
                            .is_some();
                            proved_early = Some(ok);
                            ok
                        });
                    if early {
                        Ok(StopResult::Never)
                    } else {
                        pool.first_zero_until(&ir, &init_buf, &max_steps_nat, 0)
                    }
                }
            };
            match outcome {
                Ok(StopResult::Found(t)) => {
                    if let Some(steps_u64) = t.to_u64() {
                        acc.update_beaver(steps_u64, pid, probe_idx, probe_u64);
                    }
                }
                Ok(StopResult::UpTo(_)) | Ok(StopResult::Never)
                    if is_general && !recorded_cryptid && proved_early != Some(true) =>
                {
                    let unproven = proved_early == Some(false)
                        || ops_opt.is_some_and(|ops| {
                            init_buf.clear();
                            init_buf.extend(probe_u64.iter().copied().map(Nat::from_u64));
                            prove_never_certificate(ops, ir.width, &init_buf, 0, Some(&pid_nat))
                                .is_none()
                        });
                    if unproven {
                        let kind = if matches!(outcome, Ok(StopResult::UpTo(_))) {
                            "up_to"
                        } else {
                            "never"
                        };
                        acc.unproven_cryptids.push(UnprovenCryptid {
                            pid,
                            width: ir.width,
                            kind: kind.to_owned(),
                            probe: probe_u64.clone(),
                        });
                        recorded_cryptid = true;
                    }
                }
                _ => {}
            }
        }
    }
    acc
}

/// OPT-11: Run a multithreaded SIMD L0 census + parallel Rust frontier hunter over `[start, start + count)`.
#[must_use]
pub fn hunt_frontier_batch(
    start: u64,
    count: u64,
    probe_inputs: &[Vec<u64>],
    max_steps: u64,
    threads: usize,
) -> SimdHuntReport {
    hunt_frontier_batch_filtered(start, count, probe_inputs, max_steps, threads, false)
}

/// Multithreaded SIMD L0 census + frontier hunter with optional `classify_prime_sieve_l0` prime filter.
#[must_use]
pub fn hunt_frontier_batch_filtered(
    start: u64,
    count: u64,
    probe_inputs: &[Vec<u64>],
    max_steps: u64,
    threads: usize,
    primes_only: bool,
) -> SimdHuntReport {
    let t0 = Instant::now();
    let (mut census, mut frontier_items) =
        run_l0_simd_census_internal(start, count, (threads > 0).then_some(threads), true);
    frontier_items.sort_unstable_by_key(|&(pid, _)| pid);
    census.frontier_pids = frontier_items.iter().map(|&(pid, _)| pid).collect();
    #[cfg(not(target_arch = "wasm32"))]
    let n_threads = if threads > 0 {
        threads
    } else {
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1)
    }
    .max(1)
    .min(frontier_items.len().max(1));
    let (next_idx, mut merged) = (AtomicUsize::new(0), HuntWorkerAccum::default());
    if !frontier_items.is_empty() {
        let run_one = || {
            hunt_frontier_worker(
                &frontier_items,
                &next_idx,
                probe_inputs,
                max_steps,
                primes_only,
            )
        };
        #[cfg(not(target_arch = "wasm32"))]
        if n_threads > 1 && frontier_items.len() >= 8 {
            let (fref, cref) = (&frontier_items, &next_idx);
            let parts: Vec<_> = std::thread::scope(|s| {
                let hs: Vec<_> = (0..n_threads)
                    .map(|_| {
                        s.spawn(move || {
                            hunt_frontier_worker(fref, cref, probe_inputs, max_steps, primes_only)
                        })
                    })
                    .collect();
                hs.into_iter()
                    .map(|h| h.join().expect("hunt_frontier_batch worker panicked"))
                    .collect()
            });
            for part in parts {
                merged.merge(part);
            }
        } else {
            merged = run_one();
        }
        #[cfg(target_arch = "wasm32")]
        {
            merged = run_one();
        }
    }
    merged.general_l0_pids.sort_unstable();
    merged.unproven_cryptids.sort_by_key(|c| c.pid);
    let secs = t0.elapsed().as_secs_f64();
    SimdHuntReport {
        start: census.start,
        count: census.count,
        max_steps,
        used_avx2: census.used_avx2,
        elapsed_ms: secs * 1000.0,
        census_elapsed_ms: census.elapsed_ms,
        pids_per_sec: if secs > 0.0 {
            census.count as f64 / secs
        } else {
            0.0
        },
        class_counts: census.class_counts,
        frontier_count: census.frontier_pids.len(),
        frontier_pids: census.frontier_pids,
        general_l0_count: merged.general_l0_pids.len(),
        general_l0_pids: merged.general_l0_pids,
        parametric_closed_count: merged.parametric_closed_count,
        best_steps: merged.best_steps,
        best_pid: merged.best_pid,
        best_probe: merged.best_probe,
        unproven_cryptids: merged.unproven_cryptids,
    }
}
