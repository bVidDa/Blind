//! Wave 68 integration tests: Zero-alloc `classify_prime_sieve_l0` & parallel `hunt_prime_frontier`.

use blind_core::l0::{decode_l0_u64_to_compact, hunt_prime_frontier};
use blind_ir::{classify_prime_sieve_l0, prime_factorize_l0, CompactOp, PrimeSieveClass};

#[test]
fn wave68_prime_frontier_50k_28bit_exact_and_fast() {
    // Exact Wave 53 regression anchor on (1 << 28, 2_000).
    let anchor = hunt_prime_frontier(1u64 << 28, 2_000, false);
    assert_eq!(anchor.scanned, 2_000);
    assert_eq!(anchor.irreducible_primes, 19);
    assert_eq!(anchor.strict_reducible, 747);
    assert_eq!(anchor.composite, 626);
    assert_eq!(anchor.passive_sink, 540);
    assert_eq!(anchor.const_guard, 68);
    assert_eq!(anchor.distinct_strict_classes, 1_728);
    assert_eq!(anchor.prime_pids.len(), 19);
    assert!(anchor.prime_pids.windows(2).all(|w| w[0] < w[1]));

    // 50k @ 28b parallel frontier scan.
    let rep = hunt_prime_frontier(1u64 << 28, 50_000, false);
    assert_eq!(rep.scanned, 50_000);
    assert_eq!(
        rep.strict_reducible
            + rep.composite
            + rep.passive_sink
            + rep.const_guard
            + rep.irreducible_primes,
        rep.scanned
    );
    assert_eq!(rep.proved_primes, 0);
    assert!(rep.open_prime_pids.is_empty());
    assert!(rep.prime_pids.windows(2).all(|w| w[0] < w[1]));
    assert!(rep.prime_pids.len() <= 512);
    assert_eq!(rep.prime_pids[..19], anchor.prime_pids[..]);
    assert!(rep.distinct_strict_classes > 0 && rep.distinct_strict_classes <= 50_000);

    let filtered = rep.scanned - rep.irreducible_primes;
    assert!(filtered * 100 > rep.scanned * 95);

    eprintln!(
        "[w68] 28-bit frontier(2^28, 50000): primes={} ({:.2}% filtered), strict_red={}, comp={}, sink={}, guard={}, distinct_strict={}, {:.2} ms ({:.0} PIDs/s)",
        rep.irreducible_primes,
        (filtered as f64) * 100.0 / (rep.scanned as f64),
        rep.strict_reducible,
        rep.composite,
        rep.passive_sink,
        rep.const_guard,
        rep.distinct_strict_classes,
        rep.elapsed_ms,
        rep.pids_per_sec,
    );
}

#[test]
fn wave68_fast_decoder_and_classify_prime_sieve_differential() {
    let mut buf = [CompactOp::from_slices(&[], &[], &[]); 32];
    for pid in (1u64..=4_096).chain((1u64 << 28)..((1u64 << 28) + 2_048)) {
        let (len, width) = decode_l0_u64_to_compact(pid, &mut buf).expect("stack decode fits");
        let ops = &buf[..len];
        let fact = prime_factorize_l0(ops, width);
        let want_cls = if fact.strict.ops.is_empty() || fact.strict.is_strictly_reduced() {
            PrimeSieveClass::StrictReducible
        } else if fact.factors.len() > 1 {
            PrimeSieveClass::Composite
        } else if !fact.passive_sinks.is_empty() {
            PrimeSieveClass::PassiveSink
        } else if !fact.const_guards.is_empty() {
            PrimeSieveClass::ConstGuard
        } else {
            PrimeSieveClass::IrreduciblePrime
        };
        assert_eq!(
            classify_prime_sieve_l0(ops, width),
            (want_cls, fact.strict.strict_hash),
            "PID {pid}"
        );
    }
}
