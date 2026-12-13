//! `Blind Query` Structured Program Search Engine (Wave 73).
//!
//! Pure-integer, zero-float, `wasm32`-clean structured search over flat L0 `pid-tree-v1`
//! programs using a multi-stage funnel:
//! 1. Zero-heap stack decode (`decode_l0_u64_to_compact`) + `~10 ns/PID` structural filters
//!    (width, ops count, delta/guard presence, monotonicity / zero-test capability).
//! 2. Zero-alloc `classify_prime_sieve_l0` irreducibility filter.
//! 3. Exact `build_phase_atlas` density predicates (`require_phase_mixed`, `require_never_all`).
//! 4. Exact `compute_past_age` boundary-zero tube probe (`require_age_tube`).
//!
//! Native builds parallelize across deterministic indexed chunks via `std::thread::scope`
//! with a sequential fallback on `wasm32`, producing 100% bit-identical output sorted
//! strictly by ascending `pid`.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicUsize, Ordering};

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_ir::past::{compute_past_age, AgeKind, MAX_PAST_VARS};
use blind_ir::{classify_prime_sieve_l0, lower_tree, CompactOp, PrimeSieveClass};
use serde::{Deserialize, Serialize};

use crate::l0::ehrhart::{abs_nat, Rat};
use crate::l0::fast_census::MAX_STACK_OPS;
use crate::l0::phase_atlas::{build_phase_atlas, PhaseAtlas};
use crate::l0::prime_frontier::decode_l0_u64_to_compact;
use crate::l0::relay_fusion::classify_ops_monotonicity;

/// Default maximum number of returned hits in [`BlindQuerySpec::limit`].
pub const DEFAULT_QUERY_LIMIT: usize = 64;
/// Hard upper bound on [`BlindQuerySpec::limit`].
pub const MAX_QUERY_LIMIT: usize = 1024;
const AGE_TUBE_STEP_BUDGET: usize = 32;
const AGE_TUBE_MIN_AGE: u64 = 5;
const AGE_TUBE_MAX_WIDTH: usize = 8;
#[cfg(not(target_arch = "wasm32"))]
const PARALLEL_THRESHOLD: u64 = 2_048;

const EMPTY_COMPACT_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

const fn default_query_limit() -> usize {
    DEFAULT_QUERY_LIMIT
}

/// Structured query specification for [`query_programs_l0`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindQuerySpec {
    pub start: u64,
    pub count: u64,
    #[serde(default)]
    pub prime_only: bool,
    #[serde(default)]
    pub min_width: Option<usize>,
    #[serde(default)]
    pub max_width: Option<usize>,
    #[serde(default)]
    pub min_ops: Option<usize>,
    #[serde(default)]
    pub max_ops: Option<usize>,
    #[serde(default)]
    pub zero_test_only: bool,
    #[serde(default)]
    pub monotone_only: bool,
    #[serde(default)]
    pub require_delta: Option<bool>,
    #[serde(default)]
    pub require_guard: Option<bool>,
    #[serde(default)]
    pub require_phase_mixed: bool,
    #[serde(default)]
    pub require_never_all: bool,
    #[serde(default)]
    pub require_age_tube: bool,
    #[serde(default)]
    pub stop_var: usize,
    #[serde(default = "default_query_limit")]
    pub limit: usize,
}

impl Default for BlindQuerySpec {
    fn default() -> Self {
        Self {
            start: 1,
            count: 0,
            prime_only: false,
            min_width: None,
            max_width: None,
            min_ops: None,
            max_ops: None,
            zero_test_only: false,
            monotone_only: false,
            require_delta: None,
            require_guard: None,
            require_phase_mixed: false,
            require_never_all: false,
            require_age_tube: false,
            stop_var: 0,
            limit: DEFAULT_QUERY_LIMIT,
        }
    }
}

/// Single matching L0 program returned by [`query_programs_l0`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindQueryHit {
    pub pid: u64,
    pub width: usize,
    pub ops_count: usize,
    pub is_prime: bool,
    pub zero_test_capable: bool,
    pub has_delta: bool,
    pub has_guard: bool,
    pub phase_never_num: Option<String>,
    pub phase_never_den: Option<String>,
    pub age_tube_sample_age: Option<String>,
}

/// Summary report returned by [`query_programs_l0`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindQueryReport {
    pub start: u64,
    pub count: u64,
    pub scanned: u64,
    pub matched_total: u64,
    pub hits: Vec<BlindQueryHit>,
    pub elapsed_us: u64,
}

struct ChunkOut {
    scanned: u64,
    matched_total: u64,
    hits: Vec<BlindQueryHit>,
}

/// Exact reduced rational total non-halting density `cycle + diverges + never` of a [`PhaseAtlas`].
#[must_use]
pub fn atlas_total_never_density(atlas: &PhaseAtlas) -> (Nat, Nat) {
    let to_rat = |(n, d): &(Nat, Nat)| Rat::from_parts(SignedInt::from_nat(n), d.clone());
    let sum = to_rat(&atlas.cycle_density)
        .add(&to_rat(&atlas.div_density))
        .add(&to_rat(&atlas.never_density));
    (abs_nat(&sum.num), sum.den)
}

/// Return `true` iff `atlas` assigns strictly positive density to at least two distinct phases
/// among `{Halts, Periodic, Diverges, NeverHalt, Open}`.
#[must_use]
pub fn atlas_is_phase_mixed(atlas: &PhaseAtlas) -> bool {
    let buckets = [
        &atlas.halt_density,
        &atlas.cycle_density,
        &atlas.div_density,
        &atlas.never_density,
        &atlas.open_density,
    ];
    let active = buckets
        .iter()
        .filter(|(n, d)| !d.is_zero() && !n.is_zero())
        .count();
    active >= 2
}

/// Probe boundary-zero vectors (`st[z] = 0`, non-zero entries `3` and `50`) for a non-trivial
/// exact-finite backward age tube (`age >= 5` or `accelerated_steps > 0`).
#[must_use]
pub fn probe_age_tube_l0(ops: &[CompactOp], width: usize) -> Option<Nat> {
    if ops.is_empty() || !(2..=AGE_TUBE_MAX_WIDTH).contains(&width) {
        return None;
    }
    let min_age = Nat::from_u64(AGE_TUBE_MIN_AGE);
    let mut st = vec![Nat::ZERO; width];

    // Pass 1: `[3, 50, 3, ...]` with `st[z] = 0` (hits `[3, 50, 0]`, `[3, 0, 50]`, `[0, 3, 50]`).
    for z in (0..width).rev() {
        fill_tube_probe(&mut st, z, 3, 50);
        if let Some(age) = check_tube_probe(ops, width, &st, &min_age) {
            return Some(age);
        }
    }
    // Pass 2 (for `width >= 3`): `[50, 3, 3, ...]` with `st[z] = 0`.
    if width >= 3 {
        for z in (0..width).rev() {
            fill_tube_probe(&mut st, z, 50, 3);
            if let Some(age) = check_tube_probe(ops, width, &st, &min_age) {
                return Some(age);
            }
        }
    }
    None
}

#[inline]
fn fill_tube_probe(st: &mut [Nat], zero_idx: usize, first_val: u64, second_val: u64) {
    let width = st.len();
    let mut seen_nz = 0usize;
    for (i, slot) in st.iter_mut().enumerate() {
        if i == zero_idx {
            *slot = Nat::ZERO;
        } else {
            let val = if width == 2 {
                50
            } else if seen_nz == 0 {
                first_val
            } else if seen_nz == 1 {
                second_val
            } else {
                3
            };
            *slot = Nat::from_u64(val);
            seen_nz += 1;
        }
    }
}

#[inline]
fn check_tube_probe(ops: &[CompactOp], width: usize, st: &[Nat], min_age: &Nat) -> Option<Nat> {
    let res = compute_past_age(ops, width, st, AGE_TUBE_STEP_BUDGET);
    if res.kind == AgeKind::ExactFinite {
        if let Some(age) = res.age {
            if age >= *min_age || !res.accelerated_steps.is_zero() {
                return Some(age);
            }
        }
    }
    None
}

fn decode_l0_fallback(pid: u64) -> Option<(Vec<CompactOp>, usize)> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).ok()?;
    let ir = lower_tree(&nodes).ok()?;
    Some((ir.flat_ops()?.to_vec(), ir.width))
}

fn spec_is_contradictory(spec: &BlindQuerySpec) -> bool {
    if spec.zero_test_only && spec.monotone_only {
        return true;
    }
    if let (Some(lo), Some(hi)) = (spec.min_width, spec.max_width) {
        if lo > hi {
            return true;
        }
    }
    if let (Some(lo), Some(hi)) = (spec.min_ops, spec.max_ops) {
        if lo > hi {
            return true;
        }
    }
    false
}

fn eval_pid(
    pid: u64,
    ops: &[CompactOp],
    width: usize,
    spec: &BlindQuerySpec,
    need_hit_payload: bool,
) -> Option<Option<BlindQueryHit>> {
    // Stage 1: Cheap O(1)/O(ops) structural predicates (~10 ns/PID).
    if let Some(min_w) = spec.min_width {
        if width < min_w {
            return None;
        }
    }
    if let Some(max_w) = spec.max_width {
        if width > max_w {
            return None;
        }
    }
    let ops_count = ops.len();
    if let Some(min_o) = spec.min_ops {
        if ops_count < min_o {
            return None;
        }
    }
    if let Some(max_o) = spec.max_ops {
        if ops_count > max_o {
            return None;
        }
    }

    let has_delta = ops.iter().any(CompactOp::is_delta);
    if let Some(req_d) = spec.require_delta {
        if has_delta != req_d {
            return None;
        }
    }
    let has_guard = ops.iter().any(|o| o.nguard > 0);
    if let Some(req_g) = spec.require_guard {
        if has_guard != req_g {
            return None;
        }
    }

    // Check monotonicity / zero-test capability when filtering or building hit payload.
    let zero_test_capable = if spec.zero_test_only || spec.monotone_only || need_hit_payload {
        !classify_ops_monotonicity(ops, width).is_monotone()
    } else {
        false
    };
    if spec.zero_test_only && !zero_test_capable {
        return None;
    }
    if spec.monotone_only && zero_test_capable {
        return None;
    }

    // Stage 2: Prime sieve filter.
    let is_prime = if spec.prime_only {
        let (cls, _) = classify_prime_sieve_l0(ops, width);
        if cls != PrimeSieveClass::IrreduciblePrime {
            return None;
        }
        true
    } else if need_hit_payload {
        let (cls, _) = classify_prime_sieve_l0(ops, width);
        cls == PrimeSieveClass::IrreduciblePrime
    } else {
        false
    };

    // Stage 3: Phase atlas predicates (`require_phase_mixed` / `require_never_all`).
    let mut phase_never_num = None;
    let mut phase_never_den = None;
    if spec.require_phase_mixed || spec.require_never_all {
        if width == 0 || width > MAX_PAST_VARS || spec.stop_var >= width {
            return None;
        }
        let atlas = build_phase_atlas(ops, width, spec.stop_var)?;
        let (n_num, n_den) = atlas_total_never_density(&atlas);
        if n_den.is_zero() {
            return None;
        }
        if spec.require_phase_mixed && !atlas_is_phase_mixed(&atlas) {
            return None;
        }
        if spec.require_never_all && n_num != n_den {
            return None;
        }
        if need_hit_payload {
            phase_never_num = Some(n_num.to_decimal_string());
            phase_never_den = Some(n_den.to_decimal_string());
        }
    }

    // Stage 4: Exact backward age-tube probe (`require_age_tube`).
    let mut age_tube_sample_age = None;
    if spec.require_age_tube {
        let sample_age = probe_age_tube_l0(ops, width)?;
        if need_hit_payload {
            age_tube_sample_age = Some(sample_age.to_decimal_string());
        }
    }

    if !need_hit_payload {
        return Some(None);
    }

    Some(Some(BlindQueryHit {
        pid,
        width,
        ops_count,
        is_prime,
        zero_test_capable,
        has_delta,
        has_guard,
        phase_never_num,
        phase_never_den,
        age_tube_sample_age,
    }))
}

fn scan_chunk(
    chunk_start: u64,
    chunk_len: u64,
    spec: &BlindQuerySpec,
    max_hits: usize,
    stack_buf: &mut [CompactOp; MAX_STACK_OPS],
) -> ChunkOut {
    let mut scanned = 0u64;
    let mut matched_total = 0u64;
    let mut hits = Vec::with_capacity(max_hits.min(64));
    let mut fallback_buf: Vec<CompactOp>;

    for offset in 0..chunk_len {
        let pid = chunk_start + offset;
        scanned += 1;

        let (ops_slice, width): (&[CompactOp], usize) =
            if let Some((len, w)) = decode_l0_u64_to_compact(pid, stack_buf) {
                (&stack_buf[..len], w)
            } else if let Some((vec_ops, w)) = decode_l0_fallback(pid) {
                fallback_buf = vec_ops;
                (&fallback_buf, w)
            } else {
                continue;
            };

        let need_hit = hits.len() < max_hits;
        if let Some(hit_opt) = eval_pid(pid, ops_slice, width, spec, need_hit) {
            matched_total += 1;
            if let Some(hit) = hit_opt {
                hits.push(hit);
            }
        }
    }

    ChunkOut {
        scanned,
        matched_total,
        hits,
    }
}

fn scan_sequential(
    start: u64,
    count: u64,
    spec: &BlindQuerySpec,
    max_hits: usize,
) -> Vec<ChunkOut> {
    let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
    vec![scan_chunk(start, count, spec, max_hits, &mut stack_buf)]
}

#[cfg(not(target_arch = "wasm32"))]
fn scan_parallel(
    start: u64,
    count: u64,
    spec: &BlindQuerySpec,
    max_hits: usize,
    n_threads: usize,
) -> Vec<ChunkOut> {
    let num_chunks = (n_threads * 4).min(count as usize).max(1);
    let base = count / (num_chunks as u64);
    let rem = count % (num_chunks as u64);
    let next_chunk = AtomicUsize::new(0);

    let worker_results: Vec<Vec<(usize, ChunkOut)>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let next_ref = &next_chunk;
            handles.push(s.spawn(move || {
                let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
                let mut local = Vec::new();
                loop {
                    let c = next_ref.fetch_add(1, Ordering::Relaxed);
                    if c >= num_chunks {
                        break;
                    }
                    let idx = c as u64;
                    let sub_len = base + u64::from(idx < rem);
                    let off = idx * base + idx.min(rem);
                    let out = scan_chunk(start + off, sub_len, spec, max_hits, &mut stack_buf);
                    local.push((c, out));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("blind_query worker panicked"))
            .collect()
    });

    let mut indexed: Vec<(usize, ChunkOut)> = Vec::with_capacity(num_chunks);
    for w in worker_results {
        indexed.extend(w);
    }
    indexed.sort_by_key(|(c, _)| *c);
    indexed.into_iter().map(|(_, out)| out).collect()
}

/// Execute a structured [`BlindQuerySpec`] with an explicit optional thread count override
/// (used for deterministic 1-thread vs multi-thread parity testing).
#[must_use]
pub fn query_programs_l0_with_threads(
    spec: &BlindQuerySpec,
    #[allow(unused_variables)] threads: Option<usize>,
) -> BlindQueryReport {
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();

    let max_hits = spec.limit.min(MAX_QUERY_LIMIT);
    let actual_count = if spec.count == 0 {
        0
    } else if spec.start == 0 {
        spec.count
    } else {
        spec.count.min((u64::MAX - spec.start).saturating_add(1))
    };

    if actual_count == 0 || spec_is_contradictory(spec) {
        #[cfg(not(target_arch = "wasm32"))]
        let elapsed_us = t0.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
        #[cfg(target_arch = "wasm32")]
        let elapsed_us = 0u64;
        return BlindQueryReport {
            start: spec.start,
            count: spec.count,
            scanned: actual_count,
            matched_total: 0,
            hits: Vec::new(),
            elapsed_us,
        };
    }

    let chunks = {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let n_threads = threads
                .unwrap_or_else(|| {
                    if actual_count >= PARALLEL_THRESHOLD {
                        std::thread::available_parallelism()
                            .map(|n| n.get())
                            .unwrap_or(1)
                    } else {
                        1
                    }
                })
                .max(1)
                .min(actual_count as usize);

            if n_threads > 1 {
                scan_parallel(spec.start, actual_count, spec, max_hits, n_threads)
            } else {
                scan_sequential(spec.start, actual_count, spec, max_hits)
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            scan_sequential(spec.start, actual_count, spec, max_hits)
        }
    };

    let mut scanned = 0u64;
    let mut matched_total = 0u64;
    let mut hits = Vec::with_capacity(max_hits.min(64));

    for ch in chunks {
        scanned += ch.scanned;
        matched_total += ch.matched_total;
        if hits.len() < max_hits {
            let rem = max_hits - hits.len();
            hits.extend(ch.hits.into_iter().take(rem));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_us = t0.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
    #[cfg(target_arch = "wasm32")]
    let elapsed_us = 0u64;

    BlindQueryReport {
        start: spec.start,
        count: spec.count,
        scanned,
        matched_total,
        hits,
        elapsed_us,
    }
}

/// Execute a structured [`BlindQuerySpec`] search over flat L0 programs `[start, start + count)`.
#[must_use]
pub fn query_programs_l0(spec: &BlindQuerySpec) -> BlindQueryReport {
    query_programs_l0_with_threads(spec, None)
}
