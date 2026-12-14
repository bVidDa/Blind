//! Wave 73 integration tests for `Blind Query` structured L0 program search (`blind_query.rs`).

use blind_core::l0::{
    query_programs_l0, query_programs_l0_with_threads, BlindQueryReport, BlindQuerySpec,
    DEFAULT_QUERY_LIMIT, MAX_QUERY_LIMIT,
};

fn assert_reports_bit_identical(a: &BlindQueryReport, b: &BlindQueryReport) {
    assert_eq!(a.start, b.start);
    assert_eq!(a.count, b.count);
    assert_eq!(a.scanned, b.scanned);
    assert_eq!(a.matched_total, b.matched_total);
    assert_eq!(a.hits, b.hits);
}

#[test]
fn wave73_blind_query_finds_age_tube_primes_6399_7303_7627() {
    let spec = BlindQuerySpec {
        start: 1,
        count: 10_000,
        prime_only: true,
        require_age_tube: true,
        limit: 256,
        ..BlindQuerySpec::default()
    };

    let seq = query_programs_l0_with_threads(&spec, Some(1));
    let par = query_programs_l0_with_threads(&spec, Some(4));
    assert_reports_bit_identical(&seq, &par);

    assert_eq!(par.scanned, 10_000);
    assert!(
        par.hits.windows(2).all(|w| w[0].pid < w[1].pid),
        "hits must be strictly sorted by ascending pid"
    );

    let found_pids: Vec<u64> = par.hits.iter().map(|h| h.pid).collect();
    for expected in [6399u64, 7303, 7627] {
        assert!(
            found_pids.contains(&expected),
            "expected prime age-tube PID {expected} in 1..=10_000, got {:?}",
            found_pids
        );
    }

    for hit in &par.hits {
        assert!(hit.is_prime);
        let age_str = hit
            .age_tube_sample_age
            .as_deref()
            .expect("require_age_tube must populate age_tube_sample_age");
        let age_u64: u64 = age_str.parse().expect("valid decimal age");
        assert!(age_u64 >= 5, "PID {} sample age {} < 5", hit.pid, age_u64);
    }
}

#[test]
fn wave73_blind_query_structural_predicates_and_thread_parity() {
    // 1. Prime + width/ops/delta/guard/zero_test predicates over 1..=10_000.
    let spec_zt = BlindQuerySpec {
        start: 1,
        count: 10_000,
        prime_only: true,
        min_width: Some(3),
        max_width: Some(4),
        min_ops: Some(2),
        max_ops: Some(4),
        zero_test_only: true,
        require_delta: Some(true),
        limit: 128,
        ..BlindQuerySpec::default()
    };
    let r1 = query_programs_l0_with_threads(&spec_zt, Some(1));
    let r4 = query_programs_l0_with_threads(&spec_zt, Some(4));
    assert_reports_bit_identical(&r1, &r4);
    assert_eq!(r4.scanned, 10_000);
    assert!(r4.matched_total > 0);
    assert!(r4.hits.windows(2).all(|w| w[0].pid < w[1].pid));
    for h in &r4.hits {
        assert!(h.is_prime);
        assert!((3..=4).contains(&h.width));
        assert!((2..=4).contains(&h.ops_count));
        assert!(h.zero_test_capable);
        assert!(h.has_delta);
    }

    // 2. Monotone + guarded filter.
    let spec_mono = BlindQuerySpec {
        start: 1,
        count: 5_000,
        monotone_only: true,
        require_guard: Some(false),
        require_delta: Some(false),
        limit: 64,
        ..BlindQuerySpec::default()
    };
    let m1 = query_programs_l0_with_threads(&spec_mono, Some(1));
    let m4 = query_programs_l0_with_threads(&spec_mono, Some(4));
    assert_reports_bit_identical(&m1, &m4);
    assert!(m4.matched_total >= m4.hits.len() as u64);
    assert_eq!(m4.hits.len(), 64);
    for h in &m4.hits {
        assert!(!h.zero_test_capable);
        assert!(!h.has_guard);
        assert!(!h.has_delta);
    }

    // 3. Exact 176 L0 primes in 1..=10_000.
    let spec_primes = BlindQuerySpec {
        start: 1,
        count: 10_000,
        prime_only: true,
        limit: 512,
        ..BlindQuerySpec::default()
    };
    let rp = query_programs_l0(&spec_primes);
    assert_eq!(rp.scanned, 10_000);
    assert_eq!(rp.matched_total, 176);
    assert_eq!(rp.hits.len(), 176);
    assert!(rp.hits.windows(2).all(|w| w[0].pid < w[1].pid));
}

#[test]
fn wave73_blind_query_phase_mixed_never_all_serde_and_edges() {
    // 1. Mixed phase primes (>= 2 distinct nonzero phase densities in PhaseAtlas, incl. PID 9226;
    //    note: PID 7622 was closed to cycle_density == 1/1 in v2.7.0 via ArithFilter::LinearDivisibility).
    let spec_mixed = BlindQuerySpec {
        start: 1,
        count: 10_000,
        prime_only: true,
        require_phase_mixed: true,
        stop_var: 0,
        limit: 64,
        ..BlindQuerySpec::default()
    };
    let rm1 = query_programs_l0_with_threads(&spec_mixed, Some(1));
    let rm4 = query_programs_l0_with_threads(&spec_mixed, Some(4));
    assert_reports_bit_identical(&rm1, &rm4);
    assert!(
        rm4.matched_total > 0,
        "expected mixed-phase primes in 1..=10_000"
    );
    for h in &rm4.hits {
        let den: u128 = h.phase_never_den.as_ref().unwrap().parse().unwrap();
        assert!(den > 0, "PID {} invalid phase_never_den", h.pid);
    }
    let q9226 = query_programs_l0(&BlindQuerySpec {
        start: 9226,
        count: 1,
        require_phase_mixed: true,
        ..BlindQuerySpec::default()
    });
    assert_eq!(
        q9226.matched_total, 1,
        "PID 9226 Halts+Periodic+Open atlas must match require_phase_mixed"
    );

    // 2. Never-all primes (`never_num == never_den && never_den > 0`).
    let spec_never = BlindQuerySpec {
        start: 1,
        count: 10_000,
        prime_only: true,
        require_never_all: true,
        stop_var: 0,
        limit: 64,
        ..BlindQuerySpec::default()
    };
    let rn1 = query_programs_l0_with_threads(&spec_never, Some(1));
    let rn4 = query_programs_l0_with_threads(&spec_never, Some(4));
    assert_reports_bit_identical(&rn1, &rn4);
    assert!(
        rn4.matched_total > 0,
        "expected never-all primes in 1..=10_000"
    );
    for h in &rn4.hits {
        let num = h.phase_never_num.as_ref().unwrap();
        let den = h.phase_never_den.as_ref().unwrap();
        assert_eq!(num, den, "PID {} not never-all: {num}/{den}", h.pid);
        assert_ne!(den, "0");
    }

    // 3. Limit clamping <= 1024 and serde trait bounds check.
    let spec_clamp = BlindQuerySpec {
        start: 1,
        count: 3_000,
        limit: 5_000,
        ..BlindQuerySpec::default()
    };
    let rc = query_programs_l0(&spec_clamp);
    assert_eq!(rc.hits.len(), MAX_QUERY_LIMIT);
    assert_eq!(rc.matched_total, 3_000);

    fn assert_serde<T: serde::Serialize + serde::de::DeserializeOwned>(_: &T) {}
    assert_eq!(BlindQuerySpec::default().limit, DEFAULT_QUERY_LIMIT);
    assert_serde(&spec_clamp);
    assert_serde(&rn4);

    // 4. Edge cases: count = 0, contradictory predicates, u64::MAX boundary.
    let empty = query_programs_l0(&BlindQuerySpec {
        start: 10,
        count: 0,
        ..BlindQuerySpec::default()
    });
    assert_eq!(empty.scanned, 0);
    assert_eq!(empty.matched_total, 0);

    let contra = query_programs_l0(&BlindQuerySpec {
        start: 1,
        count: 500,
        zero_test_only: true,
        monotone_only: true,
        ..BlindQuerySpec::default()
    });
    assert_eq!(contra.scanned, 500);
    assert_eq!(contra.matched_total, 0);
    assert!(contra.hits.is_empty());

    let ovf = query_programs_l0(&BlindQuerySpec {
        start: u64::MAX - 3,
        count: 10,
        ..BlindQuerySpec::default()
    });
    assert_eq!(ovf.scanned, 4);
}
