//! Wave 67 memory accounting, amortized Pool `shrink_to_fit()`, and stack-first `PathCone` tests.

use std::hint::black_box;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_cone::{Branch, PathCone, PathConstraint};
use blind_core::{Pool, PoolConfig};

use crate::{current_thread_live_bytes, pause_thread_alloc_stats, reset_thread_alloc_stats};

#[test]
fn wave67_pool_50k_unbounded_real_ram_accounting_ratio() {
    reset_thread_alloc_stats();
    let (tracked, live, ir_entries) = {
        let mut pool = Pool::default();
        let l0 = Limits::l0();
        for pid in 1u64..=50_000 {
            let ir = pool.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
            let st = vec![Nat::from_u64(2); ir.width];
            let _ = pool.evaluate(&ir, &st, &Nat::from_u64(20), None);
        }
        let live = current_thread_live_bytes();
        let st = pool.stats();
        (st.tracked_bytes, live, st.ir_entries)
    };
    let _ = pause_thread_alloc_stats();

    assert_eq!(ir_entries, 50_000);
    assert!(live > 0, "expected positive live heap measurement");
    let live_u = live as usize;
    // Actual Rust heap should be within 0.90x..1.25x of reported tracked_bytes (was 1.71x).
    assert!(
        live_u * 100 >= tracked * 85 && live_u * 100 <= tracked * 125,
        "Pool 50k unbounded real heap {live_u} vs tracked {tracked} outside [0.85x, 1.25x]"
    );
    eprintln!(
        "[wave67 Pool 50k unbounded] tracked={} live={} ratio_pct={}%",
        tracked,
        live_u,
        (live_u * 100) / tracked.max(1)
    );
}

#[test]
fn wave67_pool_50k_4mib_cap_auto_compaction_and_shrink_to_fit() {
    let cap = 4 * 1024 * 1024;
    reset_thread_alloc_stats();
    let (tracked_before, live_before, live_after, evictions) = {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: cap,
            ..PoolConfig::default()
        });
        let l0 = Limits::l0();
        for pid in 1u64..=50_000 {
            let ir = pool.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
            let st = vec![Nat::from_u64(2); ir.width];
            let _ = pool.evaluate(&ir, &st, &Nat::from_u64(20), None);
        }
        let live_before = current_thread_live_bytes();
        let st_before = pool.stats();
        assert!(
            st_before.tracked_bytes <= cap,
            "tracked_bytes {} exceeded 4 MiB cap {}",
            st_before.tracked_bytes,
            cap
        );
        assert!(
            st_before.evictions > 100_000,
            "expected heavy eviction burst, got {}",
            st_before.evictions
        );

        // Snapshot live resident IR hashes before explicit shrink_to_fit().
        let resident_hashes: Vec<_> = pool.ir_entries().take(32).map(|(&h, _)| h).collect();
        assert!(!resident_hashes.is_empty());

        pool.shrink_to_fit();
        let live_after = current_thread_live_bytes();
        let st_after = pool.stats();

        // shrink_to_fit() must NEVER drop any live cached entries.
        assert_eq!(st_after.ir_entries, st_before.ir_entries);
        assert_eq!(st_after.matrix_entries, st_before.matrix_entries);
        assert_eq!(st_after.support_entries, st_before.support_entries);
        assert_eq!(st_after.guard_face_entries, st_before.guard_face_entries);
        assert_eq!(st_after.summary_entries, st_before.summary_entries);
        assert_eq!(st_after.tracked_bytes, st_before.tracked_bytes);
        for h in resident_hashes {
            assert!(
                pool.get_ir(&h).is_some(),
                "shrink_to_fit dropped live IR entry"
            );
        }

        (
            st_before.tracked_bytes,
            live_before,
            live_after,
            st_before.evictions,
        )
    };
    let _ = pause_thread_alloc_stats();

    let live_before_u = live_before.max(0) as usize;
    let live_after_u = live_after.max(0) as usize;
    eprintln!(
        "[wave67 Pool 50k 4MiB] tracked={} live_before={} live_after={} evictions={}",
        tracked_before, live_before_u, live_after_u, evictions
    );
    assert!(
        live_before_u <= 6_000_000,
        "Pool 50k 4MiB real Rust heap before manual shrink was {live_before_u} (> 6.0 MB)"
    );
    assert!(
        live_after_u <= 6_000_000,
        "Pool 50k 4MiB real Rust heap after shrink_to_fit was {live_after_u} (> 6.0 MB)"
    );
}

#[test]
fn wave67_path_cone_4d_stack_first_allocs_and_parity() {
    let c4_raw: [([i128; 4], Branch); 4] = [
        ([1, -1, 0, 0], Branch::Gt),
        ([0, 1, -1, 0], Branch::Gt),
        ([0, 0, 1, -1], Branch::Gt),
        ([1, 0, -2, 0], Branch::Lt),
    ];
    let c4: Vec<PathConstraint<'_>> = c4_raw
        .iter()
        .map(|(d, b)| PathConstraint::new(d.as_slice(), *b))
        .collect();
    let cut = [1i128, -2, 1, 0];

    reset_thread_alloc_stats();
    let iters = 1_000u64;
    let t0 = Instant::now();
    for _ in 0..iters {
        let base = PathCone::positive_orthant(4).intersect_path(black_box(&c4));
        let res = base.split_ternary(black_box(&cut));
        black_box(res);
    }
    let dt = t0.elapsed();
    let (allocs, alloc_bytes, live) = pause_thread_alloc_stats();

    let allocs_per_call = allocs / iters;
    let bytes_per_call = alloc_bytes / iters;
    let ns_per_call = dt.as_nanos() / (iters as u128);
    eprintln!(
        "[wave67 PathCone 4D] allocs/call={} bytes/call={} live={} ns/call={}",
        allocs_per_call, bytes_per_call, live, ns_per_call
    );

    // Target: >75% reduction from 42-54 allocs/call (stack-first SoA hits 0 allocs/call).
    assert!(
        allocs_per_call <= 4,
        "expected <= 4 allocs/call for 4D PathCone + split_ternary, got {allocs_per_call}"
    );
    assert!(
        bytes_per_call <= 512,
        "expected <= 512 bytes/call churn for 4D PathCone + split_ternary, got {bytes_per_call}"
    );
    assert_eq!(live, 0, "expected zero leaked heap bytes");

    // Exactness check: split_ternary children match direct intersect and low-max-rays Simplex fallback.
    let base = PathCone::positive_orthant(4).intersect_path(&c4);
    let (lt, eq, gt) = base.split_ternary(&cut);
    let simplex_base = PathCone::positive_orthant_with_max_rays(4, 2).intersect_path(&c4);
    let (slt, seq, sgt) = simplex_base.split_ternary(&cut);
    for probe in [
        [1i128, 0, 0, -2],
        [2, -1, -1, 0],
        [1, -1, 1, -1],
        [3, -2, -1, 1],
    ] {
        assert_eq!(
            lt.query_sign(&probe),
            base.intersect(&cut, Branch::Lt).query_sign(&probe)
        );
        assert_eq!(
            eq.query_sign(&probe),
            base.intersect(&cut, Branch::Eq).query_sign(&probe)
        );
        assert_eq!(
            gt.query_sign(&probe),
            base.intersect(&cut, Branch::Gt).query_sign(&probe)
        );
        assert_eq!(lt.query_sign(&probe), slt.query_sign(&probe));
        assert_eq!(eq.query_sign(&probe), seq.query_sign(&probe));
        assert_eq!(gt.query_sign(&probe), sgt.query_sign(&probe));
    }
}
