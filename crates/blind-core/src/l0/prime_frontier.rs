//! Fast Prime PID Frontier Scanner (Wave 53 / Wave 68 accelerated).
//!
//! Decodes flat L0 PIDs directly via the stack-bitmask decoder (`decode_roles_stack`)
//! and applies zero-alloc `classify_prime_sieve_l0` BEFORE touching `Pool` or
//! `prove_never_certificate`, filtering out strict-reducible, composite, passive-sink,
//! and constant-guard programs in exact integer arithmetic.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicUsize, Ordering};

use blind_bigint::Nat;
use blind_codec::alphabet::ORDINARY_SHAPES;
use blind_codec::{decode, Limits};
use blind_ir::{
    classify_prime_sieve_l0, lower_tree, region_from_flat_ops, CompactOp, PrimeSieveClass,
};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::Serialize;

use crate::l0::fast_census::{decode_roles_stack, StackOp, MAX_STACK_OPS};
use crate::pool::Pool;
use crate::proof_cert::prove_never_certificate;
use crate::types::StopResult;

const ALPHA_LEN: u64 = 18;
const MAX_RECORDED_PRIMES: usize = 512;
const PRIME_PROBE_STEPS: u64 = 64;
#[cfg(not(target_arch = "wasm32"))]
const PARALLEL_THRESHOLD: u64 = 4_096;

const EMPTY_COMPACT_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

/// Summary report returned by [`hunt_prime_frontier`].
#[derive(Clone, Debug, Serialize)]
pub struct PrimeFrontierReport {
    pub start: u64,
    pub count: u64,
    pub scanned: u64,
    pub strict_reducible: u64,
    pub composite: u64,
    pub passive_sink: u64,
    pub const_guard: u64,
    pub irreducible_primes: u64,
    pub distinct_strict_classes: usize,
    pub proved_primes: u64,
    pub open_prime_pids: Vec<u64>,
    pub prime_pids: Vec<u64>,
    pub elapsed_ms: f64,
    pub pids_per_sec: f64,
}

#[derive(Default)]
struct ChunkStats {
    scanned: u64,
    strict_reducible: u64,
    composite: u64,
    passive_sink: u64,
    const_guard: u64,
    irreducible_primes: u64,
    prime_pids: Vec<u64>,
    prime_entries: Vec<(u64, [u8; 16])>,
}

#[inline]
fn unpack_mask2(mut mask: u64) -> ([u32; 2], u8) {
    let (mut out, mut n) = ([0u32; 2], 0u8);
    while mask != 0 && (n as usize) < 2 {
        let v = mask.trailing_zeros();
        mask &= mask - 1;
        out[n as usize] = v;
        n += 1;
    }
    (out, n)
}

#[inline]
fn stack_op_to_compact(sop: StackOp) -> CompactOp {
    let (sources, nsrc) = unpack_mask2(sop.src_mask);
    let (guards, nguard) = unpack_mask2(sop.guard_mask);
    let (targets, ntarget) = unpack_mask2(sop.dst_mask);
    CompactOp {
        sources,
        guards,
        targets,
        nsrc,
        nguard,
        ntarget,
    }
}

/// Zero-heap stack decoder from flat L0 `u64` PID directly into `CompactOp`s (`ops <= 32, width <= 64`).
#[inline]
pub fn decode_l0_u64_to_compact(
    pid: u64,
    out: &mut [CompactOp; MAX_STACK_OPS],
) -> Option<(usize, usize)> {
    if pid == 0 {
        return Some((0, 0));
    }
    let (mut cursor, mut len, mut total) = (pid, 0usize, 0u32);
    while cursor != 0 {
        if len == MAX_STACK_OPS {
            return None;
        }
        cursor -= 1;
        let sid = (cursor % ALPHA_LEN) as usize;
        cursor /= ALPHA_LEN;
        let (sop, next_total) = decode_roles_stack(&mut cursor, ORDINARY_SHAPES[sid], total, None)?;
        total = next_total;
        out[len] = stack_op_to_compact(sop);
        len += 1;
    }
    Some((len, total as usize))
}

fn decode_l0_fallback(pid: u64) -> Option<(Vec<CompactOp>, usize)> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).ok()?;
    let ir = lower_tree(&nodes).ok()?;
    Some((ir.flat_ops()?.to_vec(), ir.width))
}

fn prove_prime_on_probe(pool: &mut Pool, pid: u64, ops: &[CompactOp], width: usize) -> bool {
    if width == 0 {
        return true;
    }
    let ir = region_from_flat_ops(ops.to_vec(), width);
    let probe = vec![Nat::from_u64(2); width];
    let step_cap = Nat::from_u64(PRIME_PROBE_STEPS);
    match pool.first_zero_until(&ir, &probe, &step_cap, 0) {
        Ok(StopResult::Found(_)) => true,
        Ok(StopResult::Never) | Ok(StopResult::UpTo(_)) => {
            prove_never_certificate(ops, width, &probe, 0, Some(&Nat::from_u64(pid))).is_some()
        }
        Err(_) => false,
    }
}

fn prove_prime_pid(pool: &mut Pool, pid: u64, stack_buf: &mut [CompactOp; MAX_STACK_OPS]) -> bool {
    if let Some((len, width)) = decode_l0_u64_to_compact(pid, stack_buf) {
        prove_prime_on_probe(pool, pid, &stack_buf[..len], width)
    } else if let Some((vec_ops, width)) = decode_l0_fallback(pid) {
        prove_prime_on_probe(pool, pid, &vec_ops, width)
    } else {
        false
    }
}

fn scan_chunk(
    chunk_start: u64,
    chunk_len: u64,
    prove_primes: bool,
    distinct: &mut FxHashSet<u128>,
    stack_buf: &mut [CompactOp; MAX_STACK_OPS],
) -> ChunkStats {
    let mut stats = ChunkStats::default();
    let mut fallback_buf: Vec<CompactOp>;

    for offset in 0..chunk_len {
        let pid = chunk_start + offset;
        stats.scanned += 1;

        let (ops_slice, width): (&[CompactOp], usize) =
            if let Some((len, w)) = decode_l0_u64_to_compact(pid, stack_buf) {
                (&stack_buf[..len], w)
            } else if let Some((vec_ops, w)) = decode_l0_fallback(pid) {
                fallback_buf = vec_ops;
                (&fallback_buf, w)
            } else {
                stats.strict_reducible += 1;
                continue;
            };

        let (cls, strict_hash) = classify_prime_sieve_l0(ops_slice, width);
        distinct.insert(u128::from_ne_bytes(strict_hash));

        match cls {
            PrimeSieveClass::StrictReducible => stats.strict_reducible += 1,
            PrimeSieveClass::Composite => stats.composite += 1,
            PrimeSieveClass::PassiveSink => stats.passive_sink += 1,
            PrimeSieveClass::ConstGuard => stats.const_guard += 1,
            PrimeSieveClass::IrreduciblePrime => {
                stats.irreducible_primes += 1;
                if stats.prime_pids.len() < MAX_RECORDED_PRIMES {
                    stats.prime_pids.push(pid);
                }
                if prove_primes {
                    stats.prime_entries.push((pid, strict_hash));
                }
            }
        }
    }
    stats
}

fn scan_sequential(start: u64, count: u64, prove_primes: bool) -> (Vec<ChunkStats>, usize) {
    let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
    let cap = (count as usize).min(65_536);
    let mut distinct = FxHashSet::with_capacity_and_hasher(cap, Default::default());
    let stats = scan_chunk(start, count, prove_primes, &mut distinct, &mut stack_buf);
    (vec![stats], distinct.len())
}

#[cfg(not(target_arch = "wasm32"))]
struct WorkerOut {
    chunks: Vec<(usize, ChunkStats)>,
    distinct: FxHashSet<u128>,
}

#[cfg(not(target_arch = "wasm32"))]
fn scan_parallel(
    start: u64,
    count: u64,
    prove_primes: bool,
    n_threads: usize,
) -> (Vec<ChunkStats>, usize) {
    let num_chunks = (n_threads * 4).min(count as usize).max(1);
    let base = count / (num_chunks as u64);
    let rem = count % (num_chunks as u64);
    let next_chunk = AtomicUsize::new(0);
    let per_thread_cap = ((count as usize) / n_threads).min(65_536);

    let worker_results: Vec<WorkerOut> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let next_ref = &next_chunk;
            handles.push(s.spawn(move || {
                let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];
                let mut distinct =
                    FxHashSet::with_capacity_and_hasher(per_thread_cap, Default::default());
                let mut chunks = Vec::new();
                loop {
                    let c = next_ref.fetch_add(1, Ordering::Relaxed);
                    if c >= num_chunks {
                        break;
                    }
                    let idx = c as u64;
                    let sub_len = base + u64::from(idx < rem);
                    let off = idx * base + idx.min(rem);
                    let stats = scan_chunk(
                        start + off,
                        sub_len,
                        prove_primes,
                        &mut distinct,
                        &mut stack_buf,
                    );
                    chunks.push((c, stats));
                }
                WorkerOut { chunks, distinct }
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("prime frontier worker panicked"))
            .collect()
    });

    let mut indexed_chunks: Vec<(usize, ChunkStats)> = Vec::with_capacity(num_chunks);
    let mut hash_sets: Vec<FxHashSet<u128>> = Vec::with_capacity(worker_results.len());
    for out in worker_results {
        indexed_chunks.extend(out.chunks);
        hash_sets.push(out.distinct);
    }
    indexed_chunks.sort_by_key(|(c, _)| *c);
    let ordered_chunks: Vec<ChunkStats> = indexed_chunks.into_iter().map(|(_, s)| s).collect();

    let distinct_count = if hash_sets.is_empty() {
        0
    } else {
        let max_idx = hash_sets
            .iter()
            .enumerate()
            .max_by_key(|(_, s)| s.len())
            .map(|(i, _)| i)
            .unwrap_or(0);
        let mut merged = hash_sets.swap_remove(max_idx);
        for set in hash_sets {
            merged.extend(set);
        }
        merged.len()
    };

    (ordered_chunks, distinct_count)
}

fn hunt_prime_frontier_with_threads(
    start: u64,
    count: u64,
    prove_primes: bool,
    #[allow(unused_variables)] threads: Option<usize>,
) -> PrimeFrontierReport {
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();

    let actual_count = if count == 0 {
        0
    } else if start == 0 {
        count
    } else {
        count.min((u64::MAX - start).saturating_add(1))
    };

    let (chunks, distinct_strict_classes) = if actual_count == 0 {
        (Vec::new(), 0)
    } else {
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
                scan_parallel(start, actual_count, prove_primes, n_threads)
            } else {
                scan_sequential(start, actual_count, prove_primes)
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            scan_sequential(start, actual_count, prove_primes)
        }
    };

    let mut scanned = 0u64;
    let mut strict_reducible = 0u64;
    let mut composite = 0u64;
    let mut passive_sink = 0u64;
    let mut const_guard = 0u64;
    let mut irreducible_primes = 0u64;
    let mut proved_primes = 0u64;
    let mut open_prime_pids = Vec::new();
    let mut prime_pids = Vec::new();

    let mut prime_proof_cache: FxHashMap<[u8; 16], bool> = FxHashMap::default();
    let mut pool: Option<Pool> = None;
    let mut stack_buf = [EMPTY_COMPACT_OP; MAX_STACK_OPS];

    for chunk in chunks {
        scanned += chunk.scanned;
        strict_reducible += chunk.strict_reducible;
        composite += chunk.composite;
        passive_sink += chunk.passive_sink;
        const_guard += chunk.const_guard;
        irreducible_primes += chunk.irreducible_primes;

        if prime_pids.len() < MAX_RECORDED_PRIMES {
            let rem = MAX_RECORDED_PRIMES - prime_pids.len();
            prime_pids.extend(chunk.prime_pids.into_iter().take(rem));
        }

        if prove_primes {
            for (pid, strict_hash) in chunk.prime_entries {
                let proved = if let Some(&cached) = prime_proof_cache.get(&strict_hash) {
                    cached
                } else {
                    let res = prove_prime_pid(
                        pool.get_or_insert_with(Pool::default),
                        pid,
                        &mut stack_buf,
                    );
                    prime_proof_cache.insert(strict_hash, res);
                    res
                };
                if proved {
                    proved_primes += 1;
                } else if open_prime_pids.len() < MAX_RECORDED_PRIMES {
                    open_prime_pids.push(pid);
                }
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let (elapsed_ms, pids_per_sec) = {
        let secs = t0.elapsed().as_secs_f64();
        let ms = secs * 1000.0;
        let rate = if secs > 0.0 {
            (scanned as f64) / secs
        } else {
            0.0
        };
        (ms, rate)
    };
    #[cfg(target_arch = "wasm32")]
    let (elapsed_ms, pids_per_sec) = (0.0, 0.0);

    PrimeFrontierReport {
        start,
        count,
        scanned,
        strict_reducible,
        composite,
        passive_sink,
        const_guard,
        irreducible_primes,
        distinct_strict_classes,
        proved_primes,
        open_prime_pids,
        prime_pids,
        elapsed_ms,
        pids_per_sec,
    }
}

/// Fast exact L0 prime-frontier scanner over `[start, start + count)`.
///
/// Decodes each PID using `decode_roles_stack` and applies zero-alloc `classify_prime_sieve_l0`
/// across chunked worker threads (deterministic merge, sequential fallback on `wasm32`)
/// BEFORE ever instantiating `Pool` or invoking `prove_never_certificate`.
#[must_use]
pub fn hunt_prime_frontier(start: u64, count: u64, prove_primes: bool) -> PrimeFrontierReport {
    hunt_prime_frontier_with_threads(start, count, prove_primes, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_reports_bit_identical(a: &PrimeFrontierReport, b: &PrimeFrontierReport) {
        assert_eq!(a.start, b.start);
        assert_eq!(a.count, b.count);
        assert_eq!(a.scanned, b.scanned);
        assert_eq!(a.strict_reducible, b.strict_reducible);
        assert_eq!(a.composite, b.composite);
        assert_eq!(a.passive_sink, b.passive_sink);
        assert_eq!(a.const_guard, b.const_guard);
        assert_eq!(a.irreducible_primes, b.irreducible_primes);
        assert_eq!(a.distinct_strict_classes, b.distinct_strict_classes);
        assert_eq!(a.proved_primes, b.proved_primes);
        assert_eq!(a.open_prime_pids, b.open_prime_pids);
        assert_eq!(a.prime_pids, b.prime_pids);
    }

    #[test]
    fn prime_frontier_parallel_bit_identical_to_sequential() {
        // Low PIDs (no prove)
        let seq_low = hunt_prime_frontier_with_threads(1, 8_192, false, Some(1));
        let par_low = hunt_prime_frontier_with_threads(1, 8_192, false, Some(4));
        assert_reports_bit_identical(&seq_low, &par_low);
        assert!(par_low.prime_pids.windows(2).all(|w| w[0] < w[1]));

        // 28-bit PIDs (no prove)
        let seq_28 = hunt_prime_frontier_with_threads(1u64 << 28, 6_000, false, Some(1));
        let par_28 = hunt_prime_frontier_with_threads(1u64 << 28, 6_000, false, Some(8));
        assert_reports_bit_identical(&seq_28, &par_28);
        assert!(par_28.prime_pids.windows(2).all(|w| w[0] < w[1]));

        // 28-bit PIDs with `prove_primes = true` (deduplication + deterministic open/proved order)
        let seq_prove = hunt_prime_frontier_with_threads(1u64 << 28, 1_500, true, Some(1));
        let par_prove = hunt_prime_frontier_with_threads(1u64 << 28, 1_500, true, Some(4));
        assert_reports_bit_identical(&seq_prove, &par_prove);
        assert!(par_prove.open_prime_pids.windows(2).all(|w| w[0] < w[1]));

        // Edge cases: count = 0, start = 0, and u64::MAX boundary clamping.
        let empty = hunt_prime_frontier(10, 0, false);
        assert_eq!(empty.scanned, 0);
        assert_eq!(empty.distinct_strict_classes, 0);

        let zero_seq = hunt_prime_frontier_with_threads(0, 64, false, Some(1));
        let zero_par = hunt_prime_frontier_with_threads(0, 64, false, Some(4));
        assert_reports_bit_identical(&zero_seq, &zero_par);
        assert_eq!(zero_par.scanned, 64);

        let ovf_seq = hunt_prime_frontier_with_threads(u64::MAX - 3, 10, false, Some(1));
        let ovf_par = hunt_prime_frontier_with_threads(u64::MAX - 3, 10, false, Some(2));
        assert_reports_bit_identical(&ovf_seq, &ovf_par);
        assert_eq!(ovf_par.scanned, 4);
    }
}
