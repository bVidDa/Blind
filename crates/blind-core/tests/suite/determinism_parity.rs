use std::collections::BTreeMap;

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, run_census_with_options};
use blind_core::l0::cone_unroll::is_cone_closed_l0;
use blind_core::l0::run_l0_simd_census;
use blind_ir::lower_tree;

fn simd_counts(start: u64, count: u64, threads: usize) -> BTreeMap<String, u64> {
    let rep = run_l0_simd_census(start, count, Some(threads), false);
    assert_eq!(rep.count, count);
    rep.class_counts.into_iter().collect()
}

fn std_counts(start: u64, count: u64, threads: usize) -> BTreeMap<String, u64> {
    let lim = Limits::l0();
    let rep = run_census_with_options(&Nat::from_u64(start), count, &lim, 0, Some(threads), false);
    assert_eq!(rep.total_decoded, count);
    assert_eq!(rep.decode_errors, 0);
    rep.classes
        .into_iter()
        .map(|c| (c.class.label(), c.count))
        .collect()
}

fn sum_maps(maps: impl IntoIterator<Item = BTreeMap<String, u64>>) -> BTreeMap<String, u64> {
    let mut total: BTreeMap<String, u64> = BTreeMap::new();
    for m in maps {
        for (k, v) in m {
            *total.entry(k).or_insert(0) += v;
        }
    }
    total
}

fn eval_pids_fresh_thread(pids: Vec<u64>) -> Vec<(u64, String, bool)> {
    std::thread::spawn(move || {
        let lim = Limits::l0();
        pids.into_iter()
            .map(|pid_val| {
                let tree = decode(&Nat::from_u64(pid_val), &lim, None).expect("decode L0");
                let ir = lower_tree(&tree).expect("lower L0");
                let cls = classify_region_engine(&ir).label();
                let closed = ir
                    .flat_ops()
                    .is_some_and(|ops| is_cone_closed_l0(ops, ir.width));
                (pid_val, cls, closed)
            })
            .collect()
    })
    .join()
    .expect("worker thread join")
}

#[test]
fn cone_closed_history_cold_warm_and_reverse_order_invariant() {
    // Representative complex L0 / graded-residual / cone-closed frontier PIDs across 1..10M,
    // plus a dense window around 8,000,000..8,050,000 that exercises RO-guard & grading caches.
    let simd = run_l0_simd_census(8_000_001, 200_000, Some(1), true);
    assert!(!simd.frontier_pids.is_empty());
    let mut sample: Vec<u64> = simd.frontier_pids.into_iter().take(400).collect();
    // Add known tricky graded-residual & coupled PIDs across 1..10M.
    sample.extend_from_slice(&[
        656_899, 660_878, 680_335, 684_206, 691_999, 1_223_239, 1_502_851, 1_741_759, 1_908_943,
        2_070_823, 2_902_855, 2_926_183, 3_182_467, 3_205_795, 3_841_279, 8_039_029, 8_040_319,
        8_085_685, 8_182_539, 8_187_759,
    ]);
    sample.sort_unstable();
    sample.dedup();

    // 1. Ascending order on a brand-new thread (cold cache).
    let asc = eval_pids_fresh_thread(sample.clone());

    // 2. Reverse order on a brand-new thread (cold cache, reversed history).
    let mut rev_in = sample.clone();
    rev_in.reverse();
    let mut rev = eval_pids_fresh_thread(rev_in);
    rev.reverse();
    assert_eq!(
        asc, rev,
        "classification and is_cone_closed_l0 MUST be invariant under reversed evaluation order"
    );

    // 3. Isolated single-PID cold threads for the first 32 PIDs vs warm-cache results.
    for &(pid_val, ref cls, closed) in asc.iter().take(32) {
        let solo = eval_pids_fresh_thread(vec![pid_val]);
        assert_eq!(
            solo[0],
            (pid_val, cls.clone(), closed),
            "PID {pid_val} differed between cold solo thread and warm batch thread"
        );
    }

    // 4. Warm cache after sweeping a 200k range on the same thread must match cold ascending.
    let after_warm = std::thread::spawn(move || {
        let _ = run_l0_simd_census(7_000_001, 200_000, Some(1), false);
        let lim = Limits::l0();
        sample
            .into_iter()
            .map(|pid_val| {
                let tree = decode(&Nat::from_u64(pid_val), &lim, None).expect("decode L0");
                let ir = lower_tree(&tree).expect("lower L0");
                let cls = classify_region_engine(&ir).label();
                let closed = ir
                    .flat_ops()
                    .is_some_and(|ops| is_cone_closed_l0(ops, ir.width));
                (pid_val, cls, closed)
            })
            .collect::<Vec<_>>()
    })
    .join()
    .expect("warm thread join");
    assert_eq!(
        asc, after_warm,
        "warm-cache evaluation after 1M sweep MUST match cold-cache evaluation bit-for-bit"
    );
}

#[test]
fn census_8m_to_10m_bit_identical_across_threads_and_500k_chunks() {
    let start = 8_000_001u64;
    let total = 500_000u64;
    let chunk = 125_000u64;

    let simd_t1 = simd_counts(start, total, 1);
    let simd_t4 = simd_counts(start, total, 4);
    let simd_t8 = simd_counts(start, total, 8);
    let simd_chunks = sum_maps((0..4).map(|i| simd_counts(start + i * chunk, chunk, 1)));

    assert_eq!(simd_t1, simd_t4, "SIMD 8M+500k t=1 vs t=4 mismatch");
    assert_eq!(simd_t1, simd_t8, "SIMD 8M+500k t=1 vs t=8 mismatch");
    assert_eq!(
        simd_t1, simd_chunks,
        "SIMD 8M+500k single 500k call vs 4x125k split chunks mismatch"
    );

    let std_t1 = std_counts(start, total, 1);
    let std_t4 = std_counts(start, total, 4);
    let std_t8 = std_counts(start, total, 8);
    let std_chunks = sum_maps((0..4).map(|i| std_counts(start + i * chunk, chunk, 1)));

    assert_eq!(std_t1, simd_t1, "run_census vs SIMD 8M+500k t=1 mismatch");
    assert_eq!(std_t1, std_t4, "run_census 8M+500k t=1 vs t=4 mismatch");
    assert_eq!(std_t1, std_t8, "run_census 8M+500k t=1 vs t=8 mismatch");
    assert_eq!(
        std_t1, std_chunks,
        "run_census 8M+500k single 500k call vs 4x125k split chunks mismatch"
    );
}

#[test]
#[ignore = "full 10M census audit"]
fn census_1_to_10m_bit_identical_across_threads_and_splits() {
    let start = 1u64;
    let total = 10_000_000u64;
    let chunk = 500_000u64;

    let simd_t1 = simd_counts(start, total, 1);
    let simd_t4 = simd_counts(start, total, 4);
    let simd_t8 = simd_counts(start, total, 8);
    let simd_chunks = sum_maps((0..20).map(|i| simd_counts(start + i * chunk, chunk, 1)));

    assert_eq!(simd_t1, simd_t4, "SIMD 1..10M t=1 vs t=4 mismatch");
    assert_eq!(simd_t1, simd_t8, "SIMD 1..10M t=1 vs t=8 mismatch");
    assert_eq!(
        simd_t1, simd_chunks,
        "SIMD 1..10M single 10M call vs 20x500k split chunks mismatch"
    );

    let std_t1 = std_counts(start, total, 1);
    let std_t4 = std_counts(start, total, 4);
    let std_t8 = std_counts(start, total, 8);
    let std_halves = sum_maps([
        std_counts(1, 5_000_000, 4),
        std_counts(5_000_001, 5_000_000, 4),
    ]);

    assert_eq!(std_t1, simd_t1, "run_census vs SIMD 1..10M t=1 mismatch");
    assert_eq!(std_t1, std_t4, "run_census 1..10M t=1 vs t=4 mismatch");
    assert_eq!(std_t1, std_t8, "run_census 1..10M t=1 vs t=8 mismatch");
    assert_eq!(
        std_t1, std_halves,
        "run_census 1..10M single 10M call vs two 5M halves mismatch"
    );
}
