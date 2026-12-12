//! Fast Prime PID Frontier Scanner (Wave 53).
//!
//! Decodes flat L0 PIDs directly via the stack-bitmask decoder (`decode_roles_stack`)
//! and applies `prime_factorize_l0` BEFORE touching `Pool` or `prove_never_certificate`,
//! filtering out strict-reducible, composite, passive-sink, and constant-guard programs
//! in exact integer arithmetic.

use blind_bigint::Nat;
use blind_codec::alphabet::ORDINARY_SHAPES;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, prime_factorize_l0, region_from_flat_ops, CompactOp};
use rustc_hash::FxHashMap;
use serde::Serialize;

use crate::l0::fast_census::{decode_roles_stack, StackOp, MAX_STACK_OPS};
use crate::pool::Pool;
use crate::pool::QuotientCache;
use crate::proof_cert::prove_never_certificate;
use crate::types::StopResult;

const ALPHA_LEN: u64 = 18;
const MAX_RECORDED_PRIMES: usize = 512;
const PRIME_PROBE_STEPS: u64 = 64;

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

/// Fast exact L0 prime-frontier scanner over `[start, start + count)`.
///
/// Decodes each PID using `decode_roles_stack` and applies `prime_factorize_l0` BEFORE
/// ever instantiating `Pool` or invoking `prove_never_certificate`.
#[must_use]
pub fn hunt_prime_frontier(start: u64, count: u64, prove_primes: bool) -> PrimeFrontierReport {
    #[cfg(not(target_arch = "wasm32"))]
    let t0 = std::time::Instant::now();

    let mut stack_buf = [CompactOp {
        sources: [0; 2],
        guards: [0; 2],
        targets: [0; 2],
        nsrc: 0,
        nguard: 0,
        ntarget: 0,
    }; MAX_STACK_OPS];
    let mut fallback_buf: Vec<CompactOp>;
    let mut qcache = QuotientCache::new();
    let mut prime_proof_cache: FxHashMap<[u8; 16], bool> = FxHashMap::default();
    let mut pool: Option<Pool> = None;

    let mut scanned = 0u64;
    let mut strict_reducible = 0u64;
    let mut composite = 0u64;
    let mut passive_sink = 0u64;
    let mut const_guard = 0u64;
    let mut irreducible_primes = 0u64;
    let mut proved_primes = 0u64;
    let mut open_prime_pids = Vec::new();
    let mut prime_pids = Vec::new();

    for offset in 0..count {
        let Some(pid) = start.checked_add(offset) else {
            break;
        };
        scanned += 1;

        let (ops_slice, width): (&[CompactOp], usize) =
            if let Some((len, w)) = decode_l0_u64_to_compact(pid, &mut stack_buf) {
                (&stack_buf[..len], w)
            } else if let Some((vec_ops, w)) = decode_l0_fallback(pid) {
                fallback_buf = vec_ops;
                (&fallback_buf, w)
            } else {
                strict_reducible += 1;
                continue;
            };

        let fact = prime_factorize_l0(ops_slice, width);
        let strict_hash = fact.strict.strict_hash;
        let _ = qcache.record_strict_class(strict_hash, pid);

        if fact.strict.ops.is_empty() || fact.strict.is_strictly_reduced() {
            strict_reducible += 1;
        } else if fact.factors.len() > 1 {
            composite += 1;
        } else if !fact.passive_sinks.is_empty() {
            passive_sink += 1;
        } else if !fact.const_guards.is_empty() {
            const_guard += 1;
        } else {
            debug_assert!(fact.is_irreducible_prime);
            irreducible_primes += 1;
            if prime_pids.len() < MAX_RECORDED_PRIMES {
                prime_pids.push(pid);
            }
            if prove_primes {
                let proved = if let Some(&cached) = prime_proof_cache.get(&strict_hash) {
                    cached
                } else {
                    let p = pool.get_or_insert_with(Pool::default);
                    let res = prove_prime_on_probe(p, pid, ops_slice, width);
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
        distinct_strict_classes: qcache.strict_class_count(),
        proved_primes,
        open_prime_pids,
        prime_pids,
        elapsed_ms,
        pids_per_sec,
    }
}
