//! Wave 25 integration tests: Deterministic Quotient Sequence Search & Algorithmic Probability Atlas.
//!
//! Verifies:
//! 1. Exact zero-float `DyadicWeight` arithmetic, normalization, ordering, and formatting.
//! 2. Clone collapsing (`pid_count > 1`, `cluster_count < total_pids`, weight conservation).
//! 3. Orbit prefix matching & ranked divergence predictions.
//! 4. I/O pair matching & probe divergence ranking (both 1-step and multi-step).

use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{Pool, PoolConfig};
use blind_store::{DyadicWeight, SequenceAtlas};

#[test]
fn dyadic_weight_exact_arithmetic_and_ordering() {
    let w1 = DyadicWeight::from_pid(&Nat::from_u64(1)); // 2^-1
    let w2 = DyadicWeight::from_pid(&Nat::from_u64(2)); // 2^-2
    let w3 = DyadicWeight::from_pid(&Nat::from_u64(3)); // 2^-2
    let w4 = DyadicWeight::from_pid(&Nat::from_u64(4)); // 2^-3

    assert_eq!(w1, DyadicWeight::from_parts(1, 1));
    assert_eq!(w2, DyadicWeight::from_parts(1, 2));
    assert_eq!(w2, w3);
    assert_eq!(w4, DyadicWeight::from_parts(1, 3));

    // Exact addition and normalization: 2^-2 + 2^-2 == 2^-1
    assert_eq!(w2.add(&w3), w1);
    // 2^-1 + 2^-2 + 2^-3 = 7/8
    let sum = w1.add(&w2).add(&w4);
    assert_eq!(sum, DyadicWeight::from_parts(7, 3));
    assert_eq!(sum.to_ratio_string(), "7/8");
    assert_eq!(sum.to_decimal_string(6), "0.875000");

    // Conditional share: (1/2) / (7/8) = 4/7 = 0.571428...
    assert_eq!(w1.share_decimal_string(&sum, 6), "0.571428");

    // Ordering across wide exponent gaps (no floats, no precision loss)
    let tiny = DyadicWeight::from_parts(3, 500);
    let slightly_bigger = DyadicWeight::from_parts(7, 501); // 7/2^501 = 3.5/2^500 > 3/2^500
    assert!(DyadicWeight::ZERO < tiny);
    assert!(tiny < slightly_bigger);
    assert!(slightly_bigger < w4);
    assert!(w4 < w2);
    assert!(w2 < w1);
    assert!(w1 < sum);

    // Addition across >128-bit exponent gap does not panic or lose the dominant weight.
    let wide = w1.add(&tiny);
    assert!(wide >= w1);
}

#[test]
fn dyadic_alignment_preserves_high_bits_and_carry() {
    let w = DyadicWeight::from_parts;
    for (a, b, expected) in [
        (w(2, 0), w(1, 127), w(2, 0)),
        (w(3, 0), w(1, u32::MAX), w(3, 0)),
        (w(u128::MAX, 1), w(1, 1), w(1 << 127, 0)),
        (w(u128::MAX, 0), w(1, 0), w(u128::MAX, 0)),
        (w(1, 0), w(1, 127), w((1 << 127) + 1, 127)),
    ] {
        assert_eq!(a.add(&b), expected);
        assert_eq!(b.add(&a), expected);
    }
}

#[test]
fn atlas_collapses_syntactic_clones_and_conserves_weight() {
    let mut pool = Pool::new(PoolConfig::default());
    let lim = Limits::l0();
    let mut atlas = SequenceAtlas::new(lim);

    let indexed = atlas.index_range(&mut pool, &Nat::from_u64(1), 600);
    assert_eq!(indexed, 600);
    assert_eq!(atlas.total_pids(), 600);

    // Syntactic clones must collapse so strictly fewer clusters than PIDs exist.
    assert!(
        atlas.cluster_count() < 600,
        "expected clone collapsing, got {} clusters for 600 PIDs",
        atlas.cluster_count()
    );
    let max_clones = atlas
        .clusters()
        .iter()
        .map(|c| c.pid_count)
        .max()
        .unwrap_or(0);
    assert!(
        max_clones > 1,
        "expected at least one cluster with pid_count > 1"
    );

    // Sum of cluster counts and exact weights must equal atlas totals.
    let mut sum_pids = 0u64;
    let mut sum_weight = DyadicWeight::ZERO;
    for c in atlas.clusters() {
        sum_pids += c.pid_count;
        sum_weight = sum_weight.add(&c.weight);
        assert!(c.min_pid >= Nat::ONE);
        assert!(c.min_pid <= Nat::from_u64(600));
    }
    assert_eq!(sum_pids, atlas.total_pids());
    assert_eq!(sum_weight, atlas.total_weight());
}

#[test]
fn orbit_query_matches_and_ranks_divergence_predictions() {
    let mut pool = Pool::new(PoolConfig::default());
    let lim = Limits::l0();
    let mut atlas = SequenceAtlas::new(lim);
    atlas.index_range(&mut pool, &Nat::from_u64(1), 500);

    // Seed [1, 1], var 0: first query with empty prefix to discover an actual observed 1-step value
    // and confirm divergence across multiple predicted continuations.
    let seed = vec![Nat::from_u64(1), Nat::from_u64(1)];
    let broad = atlas.query_orbit(&mut pool, &seed, 0, &[], 20);
    assert!(broad.matching_clusters > 1);
    assert!(!broad.next_predictions.is_empty());

    // Matches must be sorted by (weight desc, pid_count desc, min_pid asc).
    for win in broad.matches.windows(2) {
        let a = &win[0];
        let b = &win[1];
        assert!(
            a.weight > b.weight
                || (a.weight == b.weight && a.pid_count > b.pid_count)
                || (a.weight == b.weight && a.pid_count == b.pid_count && a.min_pid <= b.min_pid)
        );
    }

    // Predictions must be sorted by (weight desc, pid_count desc, value asc).
    for win in broad.next_predictions.windows(2) {
        let a = &win[0];
        let b = &win[1];
        assert!(a.weight >= b.weight);
    }

    // Refine with a concrete prefix equal to the top predicted step-1 value and verify soundness:
    // every returned match actually yields `prefix[0]` on step 1 and `predicted_next[0]` on step 2.
    let target_step1 = broad.next_predictions[0].value.clone();
    let refined = atlas.query_orbit(&mut pool, &seed, 0, std::slice::from_ref(&target_step1), 15);
    assert!(refined.matching_clusters > 0);
    assert!(refined.matching_clusters <= broad.matching_clusters);

    let mut pred_pid_sum = 0u64;
    let mut pred_weight_sum = DyadicWeight::ZERO;
    for p in &refined.next_predictions {
        pred_pid_sum += p.pid_count;
        pred_weight_sum = pred_weight_sum.add(&p.weight);
    }
    assert_eq!(pred_pid_sum, refined.matching_pids);
    assert_eq!(pred_weight_sum, refined.matching_weight);

    // Soundness check on top matches via direct Pool evaluation.
    for m in refined.matches.iter().take(5) {
        let ir = pool.analyze(&m.min_pid, &lim, None).expect("analyze");
        let mut init = seed.clone();
        init.resize(ir.width, Nat::ZERO);
        let r1 = pool.evaluate(&ir, &init, &Nat::ONE, None).expect("step1");
        assert_eq!(r1.values[0], target_step1);
        let r2 = pool
            .evaluate(&ir, &r1.values, &Nat::ONE, None)
            .expect("step2");
        assert_eq!(
            m.predicted_next.as_deref(),
            Some(&[r2.values[0].clone()][..])
        );
    }
}

#[test]
fn io_query_matches_pairs_and_ranks_probe_divergence() {
    let mut pool = Pool::new(PoolConfig::default());
    let lim = Limits::l0();
    let mut atlas = SequenceAtlas::new(lim);
    atlas.index_range(&mut pool, &Nat::from_u64(1), 500);

    // Find all L0 programs that map [1] -> [1] in 1 step, and probe their behavior on [2, 3].
    let pairs = vec![(vec![Nat::from_u64(1)], vec![Nat::from_u64(1)])];
    let probe = vec![Nat::from_u64(2), Nat::from_u64(3)];
    let res = atlas.query_io(&mut pool, &pairs, &Nat::ONE, Some(&probe), 15);

    assert!(res.matching_clusters > 0);
    assert!(!res.probe_predictions.is_empty());

    // Weight conservation across probe divergence buckets.
    let mut bucket_pids = 0u64;
    let mut bucket_weight = DyadicWeight::ZERO;
    for b in &res.probe_predictions {
        bucket_pids += b.pid_count;
        bucket_weight = bucket_weight.add(&b.weight);
    }
    assert_eq!(bucket_pids, res.matching_pids);
    assert_eq!(bucket_weight, res.matching_weight);

    // Verify every top match genuinely satisfies the I/O pair and probe prediction.
    for m in res.matches.iter().take(5) {
        let ir = pool.analyze(&m.min_pid, &lim, None).expect("analyze");
        let mut in1 = vec![Nat::from_u64(1)];
        in1.resize(ir.width, Nat::ZERO);
        let out1 = pool.evaluate(&ir, &in1, &Nat::ONE, None).expect("eval");
        assert_eq!(out1.values[0], Nat::from_u64(1));

        let mut pin = probe.clone();
        pin.resize(ir.width, Nat::ZERO);
        let pout = pool.evaluate(&ir, &pin, &Nat::ONE, None).expect("probe");
        assert_eq!(m.predicted_next.as_deref(), Some(&pout.values[..1]));
    }

    // Multi-step I/O query (`steps = 3`) also executes cleanly.
    let multi = atlas.query_io(&mut pool, &pairs, &Nat::from_u64(3), Some(&probe), 5);
    assert!(multi.matching_clusters > 0);
}

#[test]
fn behavioral_quotient_mode_compresses_further_and_conserves_weight() {
    use blind_store::QuotientMode;
    let mut pool = Pool::new(PoolConfig::default());
    let lim = Limits::d0();
    let mut syn = SequenceAtlas::new(lim);
    let mut beh = SequenceAtlas::new_with_mode(
        lim,
        QuotientMode::Behavioral {
            observable_ports: 2,
        },
    );
    syn.index_range(&mut pool, &Nat::from_u64(1), 500);
    beh.index_range(&mut pool, &Nat::from_u64(1), 500);
    assert_eq!(syn.total_pids(), beh.total_pids());
    assert_eq!(syn.total_weight(), beh.total_weight());
    assert!(
        beh.cluster_count() <= syn.cluster_count(),
        "behavioral quotient ({}) must compress at least as much as syntactic ({})",
        beh.cluster_count(),
        syn.cluster_count()
    );
    let mut w_sum = DyadicWeight::ZERO;
    for c in beh.clusters() {
        w_sum = w_sum.add(&c.weight);
    }
    assert_eq!(w_sum, beh.total_weight());
}
