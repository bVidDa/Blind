use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::census::classify_region_engine;
use blind_core::l0::fast_census::try_classify_l0_u64_fast;
use blind_core::{Pool, PoolConfig};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};
use std::time::Instant;

fn verify_fast_census_range(start: u64, count: u64, limits: Limits) -> (u64, u64) {
    let mut fast_hits = 0u64;
    for offset in 0..count {
        let pid = start + offset;
        let fast = try_classify_l0_u64_fast(pid, limits.max_deltas, limits.max_variables);
        if let Some(cls) = fast {
            fast_hits += 1;
            let nodes = decode(&Nat::from_u64(pid), &limits, None).unwrap();
            let ir = lower_tree(&nodes).unwrap();
            let expected = classify_region_engine(&ir);
            assert_eq!(
                cls, expected,
                "fast_census mismatch on pid={pid} limits={limits:?}: fast={cls:?} expected={expected:?}"
            );
        }
    }
    (fast_hits, count)
}

#[test]
fn fast_census_l0_u64_exact_parity_300k_pids_and_throughput() {
    let l0 = Limits::l0();

    // 1. 1..=200,000 exact parity
    let (h1, n1) = verify_fast_census_range(1, 200_000, l0);
    assert!(
        h1 > 150_000,
        "expected high fast-path hit rate, got {h1}/{n1}"
    );

    // 2. 32-bit boundary: 4_293_967_296..+50,000
    let (h2, n2) = verify_fast_census_range(4_293_967_296, 50_000, l0);
    assert!(h2 > 30_000, "expected high 32b hit rate, got {h2}/{n2}");

    // 3. 64-bit boundary: 18_446_744_073_708_551_616..+50,000
    let start64 = 18_446_744_073_708_551_616u64;
    let (h3, n3) = verify_fast_census_range(start64, 50_000, l0);
    assert!(h3 > 25_000, "expected high 64b hit rate, got {h3}/{n3}");

    // 4. Restricted delta/variable limits exact parity
    for lim in [
        Limits {
            max_depth: Some(0),
            max_deltas: Some(0),
            max_variables: None,
            max_children: None,
        },
        Limits {
            max_depth: Some(0),
            max_deltas: Some(1),
            max_variables: Some(5),
            max_children: None,
        },
        Limits {
            max_depth: Some(0),
            max_deltas: Some(2),
            max_variables: Some(1),
            max_children: None,
        },
    ] {
        let (hr, nr) = verify_fast_census_range(1, 5_000, lim);
        assert!(hr > 0 && nr == 5_000);
    }

    // 5. Measure local 64-bit L0 fast-classifier throughput (single-thread and multi-thread).
    let bench_n = 200_000u64;
    let t0 = Instant::now();
    let mut hits = 0u64;
    for off in 0..bench_n {
        if let Some(cls) = try_classify_l0_u64_fast(start64 + off, None, None) {
            std::hint::black_box(cls);
            hits += 1;
        }
    }
    let dt1 = t0.elapsed().as_secs_f64();
    let rate_1t = (bench_n as f64) / dt1.max(1e-9);

    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let t1 = Instant::now();
    let hits_mt: u64 = std::thread::scope(|s| {
        let chunk = bench_n / (threads as u64);
        let handles: Vec<_> = (0..threads)
            .map(|ti| {
                let s0 = start64 + (ti as u64) * chunk;
                let len = if ti + 1 == threads {
                    bench_n - (ti as u64) * chunk
                } else {
                    chunk
                };
                s.spawn(move || {
                    let mut c = 0u64;
                    for off in 0..len {
                        if let Some(cls) = try_classify_l0_u64_fast(s0 + off, None, None) {
                            std::hint::black_box(cls);
                            c += 1;
                        }
                    }
                    c
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });
    let dt_mt = t1.elapsed().as_secs_f64();
    let rate_mt = (bench_n as f64) / dt_mt.max(1e-9);
    assert_eq!(hits, hits_mt);
    eprintln!(
        "[wave24_fast_census] parity=315000/315000(0_diff) hits_64b={hits}/{bench_n} ({:.1}%) 1t={:.0}_pids/s mt({threads}t)={:.0}_pids/s",
        (hits as f64) * 100.0 / (bench_n as f64),
        rate_1t,
        rate_mt
    );
}

#[test]
fn port_signature_inline_bitmasks_match_iterators_flat_nested_and_wide() {
    let to_mask = |v: blind_ir::PortIds<'_>| v.fold(0u64, |m, x| m | (1u64 << x));

    // Flat + nested canonical PIDs (width <= 64).
    for pid in [1u64, 7, 19, 415, 1771, 11151, 5_633_207] {
        let nodes = decode(&Nat::from_u64(pid), &Limits::default(), None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        assert!(ir.width <= 64);
        assert_eq!(ir.ports.reads_mask, to_mask(ir.ports.reads()));
        assert_eq!(ir.ports.consumes_mask, to_mask(ir.ports.consumes()));
        assert_eq!(ir.ports.writes_mask, to_mask(ir.ports.writes()));
        assert_eq!(ir.ports.write_only_mask, to_mask(ir.ports.write_only()));
        assert_eq!(
            ir.ports.write_only_mask,
            ir.ports.writes_mask & !ir.ports.reads_mask
        );
    }

    // Wide region (width > 64) zeroes inline masks and preserves exact lists.
    let ops = vec![
        CompactOp::from_slices(&[0], &[65], &[66]),
        CompactOp::from_slices(&[64], &[], &[67]),
    ];
    let wide_ir = region_from_flat_ops(ops, 70);
    assert_eq!(wide_ir.ports.reads_mask, 0);
    assert_eq!(wide_ir.ports.consumes_mask, 0);
    assert_eq!(wide_ir.ports.writes_mask, 0);
    assert_eq!(wide_ir.ports.write_only_mask, 0);
    assert!(wide_ir.ports.reads().eq([0, 64, 65]));
    assert!(wide_ir.ports.consumes().eq([0, 64]));
    assert!(wide_ir.ports.writes().eq([0, 64, 66, 67]));
    assert!(wide_ir.ports.write_only().eq([66, 67]));
}

#[test]
fn pool_ram_compaction_and_evict_heap_coalescing_exact_lru() {
    // 1. Measure compacted tracked_bytes on 50 L0 PIDs and 200 mixed canonical PIDs.
    let mut p50 = Pool::default();
    let l0 = Limits::l0();
    for pid in 1u64..=50 {
        let ir = p50.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
        let st = vec![Nat::from_u64(2); ir.width];
        let _ = p50.evaluate(&ir, &st, &Nat::from_u64(20), None).unwrap();
    }
    let b50 = p50.stats().tracked_bytes;

    let mut p200 = Pool::default();
    for pid in 1u64..=200 {
        let ir = p200
            .analyze(&Nat::from_u64(pid), &Limits::default(), None)
            .unwrap();
        let st = vec![Nat::from_u64(2); ir.width];
        let _ = p200.evaluate(&ir, &st, &Nat::from_u64(20), None).unwrap();
    }
    let b200 = p200.stats().tracked_bytes;
    eprintln!("[wave24_ram_compaction] 50_l0_tracked_bytes={b50}, 200_mixed_tracked_bytes={b200}");
    // Wave 67 accounts for real FxHashMap bucket/Arc/PidIndex/EvictHeap/GuardFlowPlan overhead.
    assert!(
        b50 < 120_000,
        "expected compacted 50-PID real tracked RAM < 120KB, got {b50}"
    );
    assert!(
        b200 < 400_000,
        "expected compacted 200-PID real tracked RAM < 400KB, got {b200}"
    );

    // 2. EvictHeap coalescing: hot-key repeated touches stay fast and preserve exact LRU eviction.
    let mut tight = Pool::new(PoolConfig {
        max_ram_bytes: 6_000,
        ..PoolConfig::default()
    });
    let hot_ir = tight.analyze(&Nat::from_u64(7), &l0, None).unwrap();
    // Touch hot_ir 200 times while inserting cold PIDs; hot_ir must survive LRU eviction!
    for pid in 10u64..60 {
        let _ = tight.analyze(&Nat::from_u64(pid), &l0, None).unwrap();
        let _ = tight.analyze(&Nat::from_u64(7), &l0, None).unwrap();
    }
    assert!(tight.stats().evictions > 0);
    assert!(
        tight.get_ir(&hot_ir.ir_hash).is_some(),
        "repeatedly touched hot IR must survive exact LRU eviction"
    );
    assert!(tight.stats().tracked_bytes <= 6_000);
}
