//! Wave 53 integration tests: Prime PID Sieve & Exact Rewrite Algebra.
//!
//! Verifies:
//! 1. Soundness fuzzing across >= 300 colliding pairs in `1..=20_000` and `2^24` on zero-heavy
//!    vectors for BOTH `apply` (`step_ops_nat`) and `Pool::evaluate(..., Some(sv))` (0 mismatches).
//! 2. Exact `PID 16,777,232 -> PID 8` equivalence on `N^7` and `QuotientCache` RAM hook.
//! 3. All 11 historical cryptids, including sink/const-guard core preservation & static
//!    bifurcation (`g = 0` vs `g > 0`) on `12315829`, `13015669`, and `67504929`.
//! 4. Cyclic conjugacy counterexample (`PID 1861` Never vs `PID 2083` Found(1)) proving Level 1 != Level 3.
//! 5. `hunt_prime_frontier(1 << 28, 2000, false)` filters > 95% of 28-bit PIDs cleanly.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::{decode_l0_u64_to_compact, hunt_prime_frontier};
use blind_core::literal::step_ops_nat;
use blind_core::pool::QuotientCache;
use blind_core::{Pool, StopResult};
use blind_ir::{
    asymptotic_conjugacy_l0, lower_tree, prime_factorize_l0, prime_normalize_l0,
    region_from_flat_ops, CompactOp, StrictNormalForm,
};
use rustc_hash::FxHashMap;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

fn zero_heavy_vectors(active_width: usize) -> Vec<Vec<u64>> {
    if active_width == 0 {
        return vec![Vec::new()];
    }
    let mut vecs = vec![vec![0u64; active_width]];
    // Single-hot vectors (one non-zero coordinate, rest 0).
    for i in 0..active_width.min(4) {
        let mut v = vec![0u64; active_width];
        v[i] = (i as u64) + 2;
        vecs.push(v);
    }
    // Alternating zero-heavy patterns & dense asymmetric vector.
    vecs.push(
        (0..active_width)
            .map(|i| if i % 2 == 0 { (i as u64) + 1 } else { 0 })
            .collect(),
    );
    vecs.push(
        (0..active_width)
            .map(|i| if i % 2 == 1 { (i as u64) + 2 } else { 0 })
            .collect(),
    );
    vecs.push(
        (0..active_width)
            .map(|i| ((i as u64 * 3) % 5) + u64::from(i % 3 == 0))
            .collect(),
    );
    vecs.push((0..active_width).map(|i| (i as u64) + 1).collect());
    vecs
}

struct PidSample<'a> {
    pid: u64,
    ops: &'a [CompactOp],
    width: usize,
    nf: &'a StrictNormalForm,
}

fn assert_colliding_pair_exact(pool: &mut Pool, a: &PidSample<'_>, b: &PidSample<'_>) {
    let (pid_a, ops_a, w_a, nf_a) = (a.pid, a.ops, a.width, a.nf);
    let (pid_b, ops_b, w_b, nf_b) = (b.pid, b.ops, b.width, b.nf);
    assert_eq!(nf_a.strict_hash, nf_b.strict_hash);
    assert_eq!(nf_a.active_width, nf_b.active_width);
    assert_eq!(nf_a.ops, nf_b.ops);

    let aw = nf_a.active_width;
    let ir_a = region_from_flat_ops(ops_a.to_vec(), w_a);
    let ir_b = region_from_flat_ops(ops_b.to_vec(), w_b);
    let steps = Nat::from_u64(16);

    let mut is_active_a = vec![false; w_a];
    for &v in &nf_a.canonical_to_orig {
        is_active_a[v as usize] = true;
    }
    let mut is_active_b = vec![false; w_b];
    for &v in &nf_b.canonical_to_orig {
        is_active_b[v as usize] = true;
    }

    for z in zero_heavy_vectors(aw) {
        let mut init_a: Vec<Nat> = (0..w_a).map(|i| Nat::from_u64(7 + i as u64)).collect();
        let mut init_b: Vec<Nat> = (0..w_b).map(|i| Nat::from_u64(13 + i as u64)).collect();
        for c in 0..aw {
            init_a[nf_a.canonical_to_orig[c] as usize] = Nat::from_u64(z[c]);
            init_b[nf_b.canonical_to_orig[c] as usize] = Nat::from_u64(z[c]);
        }

        // 1. Exact single-pass `apply` (`step_ops_nat`) parity.
        let mut st_a = init_a.clone();
        let mut st_b = init_b.clone();
        step_ops_nat(ops_a, &mut st_a);
        step_ops_nat(ops_b, &mut st_b);
        for c in 0..aw {
            let va = nf_a.canonical_to_orig[c] as usize;
            let vb = nf_b.canonical_to_orig[c] as usize;
            assert_eq!(
                st_a[va], st_b[vb],
                "apply mismatch for ({pid_a}, {pid_b}) on z={z:?} coord c={c}"
            );
        }
        for v in 0..w_a {
            if !is_active_a[v] {
                assert_eq!(
                    st_a[v], init_a[v],
                    "untouched var {v} mutated in pid {pid_a}"
                );
            }
        }
        for v in 0..w_b {
            if !is_active_b[v] {
                assert_eq!(
                    st_b[v], init_b[v],
                    "untouched var {v} mutated in pid {pid_b}"
                );
            }
        }

        // 2. Exact multi-step `Pool::evaluate(..., Some(sv))` parity across active STOP vars.
        for c in 0..aw {
            let sv_a = nf_a.canonical_to_orig[c] as usize;
            let sv_b = nf_b.canonical_to_orig[c] as usize;
            let res_a = pool.evaluate(&ir_a, &init_a, &steps, Some(sv_a)).unwrap();
            let res_b = pool.evaluate(&ir_b, &init_b, &steps, Some(sv_b)).unwrap();
            assert_eq!(
                res_a.steps, res_b.steps,
                "evaluate steps mismatch for ({pid_a}, {pid_b}) z={z:?} c={c}"
            );
            assert_eq!(
                res_a.terminated, res_b.terminated,
                "evaluate terminated mismatch for ({pid_a}, {pid_b}) z={z:?} c={c}"
            );
            assert_eq!(
                res_a.first_zero, res_b.first_zero,
                "evaluate first_zero mismatch for ({pid_a}, {pid_b}) z={z:?} c={c}"
            );
            for j in 0..aw {
                let va = nf_a.canonical_to_orig[j] as usize;
                let vb = nf_b.canonical_to_orig[j] as usize;
                assert_eq!(
                    res_a.values[va], res_b.values[vb],
                    "evaluate values mismatch for ({pid_a}, {pid_b}) z={z:?} c={c} j={j}"
                );
            }
        }
    }
}

#[test]
fn wave53_soundness_fuzz_300_plus_colliding_pairs_apply_and_evaluate() {
    let mut pool = Pool::default();
    let mut qcache = QuotientCache::new();
    let mut seen: FxHashMap<[u8; 16], (u64, Vec<CompactOp>, usize, StrictNormalForm)> =
        FxHashMap::default();
    let mut checked_pairs = 0usize;
    let mut checked_low = 0usize;
    let mut checked_24bit = 0usize;

    // Verify fast stack decoder parity against canonical `blind_codec::decode` + `lower_tree`.
    let mut stack_buf = [CompactOp::from_slices(&[], &[], &[]); 32];
    for pid in (1u64..=500).chain((1u64 << 24)..((1u64 << 24) + 100)) {
        let (ops_ref, w_ref) = decode_l0(pid);
        let (len, w_fast) = decode_l0_u64_to_compact(pid, &mut stack_buf).unwrap();
        assert_eq!(w_fast, w_ref, "fast decoder width mismatch on PID {pid}");
        assert_eq!(
            &stack_buf[..len],
            ops_ref.as_slice(),
            "fast decoder ops mismatch on PID {pid}"
        );
    }

    // Collect & fuzz colliding pairs from 1..=20_000 (target >= 220 pairs).
    for pid in 1u64..=20_000 {
        let (ops, w) = decode_l0(pid);
        let nf = prime_normalize_l0(&ops, w);
        let (min_pid, collided) = qcache.record_strict_class(nf.strict_hash, pid);
        if let Some((orig_pid, orig_ops, orig_w, orig_nf)) = seen.get(&nf.strict_hash) {
            assert!(collided);
            assert_eq!(min_pid, *orig_pid);
            if checked_low < 220 {
                let sa = PidSample {
                    pid: *orig_pid,
                    ops: orig_ops,
                    width: *orig_w,
                    nf: orig_nf,
                };
                let sb = PidSample {
                    pid,
                    ops: &ops,
                    width: w,
                    nf: &nf,
                };
                assert_colliding_pair_exact(&mut pool, &sa, &sb);
                checked_low += 1;
                checked_pairs += 1;
            }
        } else {
            assert!(!collided);
            assert_eq!(min_pid, pid);
            // Also verify idempotence of `prime_normalize_l0`.
            let nf2 = prime_normalize_l0(&nf.ops, nf.active_width);
            assert_eq!(nf.ops, nf2.ops, "non-idempotent on PID {pid}");
            assert_eq!(nf.strict_hash, nf2.strict_hash);
            seen.insert(nf.strict_hash, (pid, ops, w, nf));
        }
    }

    // Collect & fuzz colliding pairs around 2^24 (target >= 100 pairs).
    for pid in (1u64 << 24)..((1u64 << 24) + 3_000) {
        let (ops, w) = decode_l0(pid);
        let nf = prime_normalize_l0(&ops, w);
        let _ = qcache.record_strict_class(nf.strict_hash, pid);
        if let Some((orig_pid, orig_ops, orig_w, orig_nf)) = seen.get(&nf.strict_hash) {
            if checked_24bit < 120 {
                let sa = PidSample {
                    pid: *orig_pid,
                    ops: orig_ops,
                    width: *orig_w,
                    nf: orig_nf,
                };
                let sb = PidSample {
                    pid,
                    ops: &ops,
                    width: w,
                    nf: &nf,
                };
                assert_colliding_pair_exact(&mut pool, &sa, &sb);
                checked_24bit += 1;
                checked_pairs += 1;
            }
        } else {
            seen.insert(nf.strict_hash, (pid, ops, w, nf));
        }
        if checked_24bit >= 120 {
            break;
        }
    }

    assert!(
        checked_pairs >= 300,
        "expected >= 300 colliding pairs fuzzed, got {checked_pairs} (low={checked_low}, 24bit={checked_24bit})"
    );
    assert!(checked_low >= 200 && checked_24bit >= 100);
    assert_eq!(qcache.strict_class_count(), seen.len());
}

#[test]
fn wave53_pid_16777232_collapses_exactly_to_pid_8_on_n7() {
    let (ops_big, w_big) = decode_l0(16_777_232);
    let (ops_8, w_8) = decode_l0(8);
    assert_eq!(w_big, 7);
    assert_eq!(w_8, 3);

    let nf_big = prime_normalize_l0(&ops_big, w_big);
    let nf_8 = prime_normalize_l0(&ops_8, w_8);
    assert_eq!(nf_big.strict_hash, nf_8.strict_hash);
    assert_eq!(nf_big.ops, nf_8.ops);
    assert_eq!(nf_big.removed_dead_ops, 2);
    assert_eq!(nf_big.removed_dead_targets, 0);
    assert_eq!(nf_big.canonical_to_orig, vec![0, 1, 2]);
    assert_eq!(nf_8.canonical_to_orig, vec![0, 1, 2]);

    // Check QuotientCache RAM hook records PID 8 as min_pid regardless of insertion order.
    let mut qc = QuotientCache::new();
    let (m1, c1) = qc.record_strict_class(nf_big.strict_hash, 16_777_232);
    assert_eq!((m1, c1), (16_777_232, false));
    let (m2, c2) = qc.record_strict_class(nf_8.strict_hash, 8);
    assert_eq!((m2, c2), (8, true));
    assert_eq!(qc.lookup_strict_min_pid(nf_big.strict_hash), Some(8));
    assert_eq!(qc.strict_class_count(), 1);

    // Verify exact equivalence on N^7 across zero-heavy and dense vectors for apply + evaluate.
    let mut pool = Pool::default();
    let ir_big = region_from_flat_ops(ops_big.clone(), w_big);
    let ir_8 = region_from_flat_ops(ops_8.clone(), w_8);
    let steps = Nat::from_u64(10);

    let test_vecs: &[[u64; 7]] = &[
        [0, 0, 0, 0, 0, 0, 0],
        [5, 0, 1, 9, 8, 7, 6],
        [0, 5, 1, 9, 8, 7, 6],
        [5, 3, 2, 11, 13, 17, 19],
        [3, 5, 0, 0, 4, 0, 9],
        [4, 4, 4, 4, 4, 4, 4],
    ];
    for v in test_vecs {
        let init7 = nats(v);
        let init3 = nats(&v[..3]);

        let mut st7 = init7.clone();
        let mut st3 = init3.clone();
        step_ops_nat(&ops_big, &mut st7);
        step_ops_nat(&ops_8, &mut st3);
        assert_eq!(&st7[..3], &st3[..]);
        assert_eq!(&st7[3..], &init7[3..]);

        for sv in 0..3 {
            let r7 = pool.evaluate(&ir_big, &init7, &steps, Some(sv)).unwrap();
            let r3 = pool.evaluate(&ir_8, &init3, &steps, Some(sv)).unwrap();
            assert_eq!(r7.steps, r3.steps);
            assert_eq!(r7.terminated, r3.terminated);
            assert_eq!(r7.first_zero, r3.first_zero);
            assert_eq!(&r7.values[..3], &r3.values[..]);
            assert_eq!(&r7.values[3..], &init7[3..]);
        }
        for (sv, &val) in v.iter().enumerate().skip(3) {
            let r7 = pool.evaluate(&ir_big, &init7, &steps, Some(sv)).unwrap();
            let expected_zero = if val == 0 {
                StopResult::Found(Nat::ZERO)
            } else {
                StopResult::Never
            };
            assert_eq!(r7.first_zero, expected_zero);
            assert_eq!(&r7.values[3..], &init7[3..]);
        }
    }
}

#[test]
fn wave53_eleven_historical_cryptids_and_const_guard_sink_bifurcation() {
    let pure_primes = [
        1_908_943u64,
        7_354_737,
        7_354_741,
        10_061_672,
        12_160_868,
        34_904_462,
        68_090_162,
    ];
    for pid in pure_primes {
        let (ops, w) = decode_l0(pid);
        let fact = prime_factorize_l0(&ops, w);
        assert!(
            fact.is_irreducible_prime,
            "historical cryptid {pid} must be irreducible prime: {fact:?}"
        );
        assert_eq!(fact.factors.len(), 1);
        assert!(fact.passive_sinks.is_empty());
        assert!(fact.const_guards.is_empty());
        assert_eq!(fact.strict.removed_dead_ops, 0);
        assert_eq!(fact.strict.removed_dead_targets, 0);
    }

    // 20598152: passive sink var 4, 4-var irreducible core.
    let (ops_205, w_205) = decode_l0(20_598_152);
    let f_205 = prime_factorize_l0(&ops_205, w_205);
    assert!(!f_205.is_irreducible_prime);
    assert_eq!(f_205.passive_sinks, vec![4]);
    assert!(f_205.const_guards.is_empty());
    let core_205 = f_205.core_without_sinks.as_ref().unwrap();
    assert_eq!(core_205.active_width, 4);
    assert!(prime_factorize_l0(&core_205.ops, core_205.active_width).is_irreducible_prime);

    // 12315829: passive sink var 4 -> preserves exact 4-var irreducible core on vars 0..4.
    let (ops_123, w_123) = decode_l0(12_315_829);
    let f_123 = prime_factorize_l0(&ops_123, w_123);
    assert!(!f_123.is_irreducible_prime);
    assert_eq!(f_123.passive_sinks, vec![4]);
    assert!(f_123.const_guards.is_empty());
    let core_123 = f_123.core_without_sinks.as_ref().unwrap();
    assert_eq!(core_123.active_width, 4);
    assert!(prime_factorize_l0(&core_123.ops, core_123.active_width).is_irreducible_prime);
    let mut full_123 = nats(&[1, 6, 4, 1, 2]);
    let mut sub_123 = nats(&[1, 6, 4, 1]);
    for _ in 0..8 {
        step_ops_nat(&ops_123, &mut full_123);
        step_ops_nat(&core_123.ops, &mut sub_123);
        assert_eq!(&full_123[..4], &sub_123[..]);
    }

    // 13015669: passive sink var 5 + const guard var 4 -> explicit (g=0 vs g>0) bifurcation;
    // `core_if_pos` matches PID 7354741 exactly!
    let (ops_130, w_130) = decode_l0(13_015_669);
    let f_130 = prime_factorize_l0(&ops_130, w_130);
    assert!(!f_130.is_irreducible_prime);
    assert_eq!(f_130.passive_sinks, vec![5]);
    assert_eq!(f_130.const_guards.len(), 1);
    let br_130 = &f_130.const_guards[0];
    assert_eq!(br_130.guard_var, 4);
    let (ops_735, w_735) = decode_l0(7_354_741);
    let nf_735 = prime_normalize_l0(&ops_735, w_735);
    assert_eq!(br_130.core_if_pos.strict_hash, nf_735.strict_hash);
    assert_ne!(
        br_130.branch_if_zero.strict_hash,
        br_130.branch_if_pos.strict_hash
    );

    // Check g=0 branch exactness on [1, 6, 4, 1, 0, 3] and g>0 branch exactness on [1, 6, 4, 1, 2, 3].
    let mut s130_z = nats(&[1, 6, 4, 1, 0, 3]);
    let mut b130_z = nats(&[1, 6, 4, 1]);
    for _ in 0..6 {
        step_ops_nat(&ops_130, &mut s130_z);
        step_ops_nat(&br_130.branch_if_zero.ops, &mut b130_z);
        for (c, &ov) in br_130.branch_if_zero.canonical_to_orig.iter().enumerate() {
            assert_eq!(s130_z[ov as usize], b130_z[c]);
        }
    }
    let mut s130_p = nats(&[1, 6, 4, 1, 2, 3]);
    let mut b130_p = nats(&[1, 6, 4, 1, 3]);
    for _ in 0..6 {
        step_ops_nat(&ops_130, &mut s130_p);
        step_ops_nat(&br_130.branch_if_pos.ops, &mut b130_p);
        for (c, &ov) in br_130.branch_if_pos.canonical_to_orig.iter().enumerate() {
            assert_eq!(s130_p[ov as usize], b130_p[c]);
        }
    }

    // 67504929: const guard var 4 -> g=0 drops delta (Pure D0), g>0 preserves 4-var irreducible core!
    let (ops_675, w_675) = decode_l0(67_504_929);
    let f_675 = prime_factorize_l0(&ops_675, w_675);
    assert!(!f_675.is_irreducible_prime);
    assert!(f_675.passive_sinks.is_empty());
    assert_eq!(f_675.const_guards.len(), 1);
    let br_675 = &f_675.const_guards[0];
    assert_eq!(br_675.guard_var, 4);
    assert!(!br_675.branch_if_zero.ops.iter().any(CompactOp::is_delta));
    assert!(br_675.branch_if_pos.ops.iter().any(CompactOp::is_delta));
    assert_eq!(br_675.branch_if_pos.active_width, 4);
    assert!(
        prime_factorize_l0(&br_675.branch_if_pos.ops, br_675.branch_if_pos.active_width)
            .is_irreducible_prime
    );

    let mut s675_z = nats(&[2, 3, 5, 1, 0]);
    let mut b675_z = nats(&[2, 3, 5, 1]);
    for _ in 0..6 {
        step_ops_nat(&ops_675, &mut s675_z);
        step_ops_nat(&br_675.branch_if_zero.ops, &mut b675_z);
        for (c, &ov) in br_675.branch_if_zero.canonical_to_orig.iter().enumerate() {
            assert_eq!(s675_z[ov as usize], b675_z[c]);
        }
    }
    let mut s675_p = nats(&[2, 3, 5, 1, 7]);
    let mut b675_p = nats(&[2, 3, 5, 1]);
    for _ in 0..6 {
        step_ops_nat(&ops_675, &mut s675_p);
        step_ops_nat(&br_675.branch_if_pos.ops, &mut b675_p);
        for (c, &ov) in br_675.branch_if_pos.canonical_to_orig.iter().enumerate() {
            assert_eq!(s675_p[ov as usize], b675_p[c]);
        }
    }
}

#[test]
fn wave53_cyclic_conjugacy_counterexample_1861_vs_2083_proves_level1_ne_level3() {
    let (ops_1861, w_1861) = decode_l0(1861);
    let (ops_2083, w_2083) = decode_l0(2083);

    // Level 1 MUST distinguish 1861 and 2083 (not exact N^W equivalent).
    let nf_1861 = prime_normalize_l0(&ops_1861, w_1861);
    let nf_2083 = prime_normalize_l0(&ops_2083, w_2083);
    assert_ne!(nf_1861.strict_hash, nf_2083.strict_hash);

    // Level 3 asymptotic conjugacy DOES merge them (1-op rotation + swap 0 <-> 1).
    let conj_1861 = asymptotic_conjugacy_l0(&ops_1861, w_1861);
    let conj_2083 = asymptotic_conjugacy_l0(&ops_2083, w_2083);
    assert!(conj_1861.asymptotic_min_rotation_hash.is_some());
    assert_eq!(
        conj_1861.asymptotic_min_rotation_hash,
        conj_2083.asymptotic_min_rotation_hash
    );

    // Direct STOP counterexample: under the conjugacy map `0 <-> 1`,
    // PID 1861 on [1, 1, 1] with sv = 0 is `Never`, whereas PID 2083 with sv = 1 is `Found(1)`!
    let mut pool = Pool::default();
    let ir_1861 = region_from_flat_ops(ops_1861.clone(), w_1861);
    let ir_2083 = region_from_flat_ops(ops_2083.clone(), w_2083);
    let init = nats(&[1, 1, 1]);
    let steps = Nat::from_u64(20);

    let r_1861 = pool.evaluate(&ir_1861, &init, &steps, Some(0)).unwrap();
    let r_2083 = pool.evaluate(&ir_2083, &init, &steps, Some(1)).unwrap();
    assert_eq!(r_1861.first_zero, StopResult::Never);
    assert_eq!(r_2083.first_zero, StopResult::Found(Nat::from_u64(1)));

    // Single-pass `apply` also differs directly on [1, 1, 1]: [2, 0, 3] vs [2, 0, 2].
    let mut s1 = init.clone();
    let mut s2 = init;
    step_ops_nat(&ops_1861, &mut s1);
    step_ops_nat(&ops_2083, &mut s2);
    assert_eq!(s1, nats(&[2, 0, 3]));
    assert_eq!(s2, nats(&[2, 0, 2]));
}

#[test]
fn wave53_hunt_prime_frontier_28bit_filters_over_95_percent_and_serializes() {
    let report = hunt_prime_frontier(1u64 << 28, 2_000, false);
    assert_eq!(report.start, 1u64 << 28);
    assert_eq!(report.count, 2_000);
    assert_eq!(report.scanned, 2_000);
    assert_eq!(
        report.strict_reducible
            + report.composite
            + report.passive_sink
            + report.const_guard
            + report.irreducible_primes,
        report.scanned
    );
    assert_eq!(report.proved_primes, 0);
    assert!(report.open_prime_pids.is_empty());
    assert!(report.distinct_strict_classes > 0 && report.distinct_strict_classes <= 2_000);

    // Must filter strictly > 95% of 28-bit PIDs (< 5% irreducible primes).
    let filtered = report.scanned - report.irreducible_primes;
    assert!(
        filtered * 100 > report.scanned * 95,
        "expected > 95% filtered on 28-bit slice, got {filtered}/{} (primes={}, strict_red={}, comp={}, sink={}, guard={})",
        report.scanned,
        report.irreducible_primes,
        report.strict_reducible,
        report.composite,
        report.passive_sink,
        report.const_guard
    );

    // Also smoke-test `prove_primes = true` and `serde::Serialize` bounds across all 3 levels + report.
    fn assert_serialize<T: serde::Serialize>(_: &T) {}
    let proved_rep = hunt_prime_frontier(1u64 << 28, 200, true);
    assert_eq!(proved_rep.scanned, 200);
    assert!(proved_rep.proved_primes <= proved_rep.irreducible_primes);
    assert_serialize(&report);

    // Verify Level 2 composite tensor factorization & canonical sorting on synthetic P = P1 (x) P2.
    let comp_ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[0]),
        CompactOp::from_slices(&[3], &[], &[4]),
        CompactOp::from_slices(&[4], &[], &[3]),
    ];
    let fact = prime_factorize_l0(&comp_ops, 5);
    assert!(!fact.is_irreducible_prime);
    assert_eq!(fact.factors.len(), 2);
    assert_eq!(fact.factors[0].normal_form.active_width, 2);
    assert_eq!(fact.factors[1].normal_form.active_width, 3);
    assert_serialize(&fact);
    assert_serialize(&fact.strict);
    assert_serialize(&asymptotic_conjugacy_l0(&comp_ops, 5));

    // Also exercise arbitrary-width (`width > 64`) forward pass-1, backward wipe, and commutation.
    let wide_ops = vec![
        CompactOp::from_slices(&[70, 71], &[], &[72]),
        CompactOp::from_slices(&[70, 73], &[71], &[74]), // dead: {70,71} <= {70,71,73}
        CompactOp::from_slices(&[72], &[], &[]),         // wipes 72 -> drops target 72 from op 0
        CompactOp::from_slices(&[65], &[], &[66]),       // commutes with (70,71||) and (72||)
    ];
    let nf_wide = prime_normalize_l0(&wide_ops, 80);
    assert_eq!(nf_wide.removed_dead_ops, 1);
    assert_eq!(nf_wide.removed_dead_targets, 1);
    assert_eq!(nf_wide.ops.len(), 3);
    let nf_wide_idem = prime_normalize_l0(&nf_wide.ops, nf_wide.active_width);
    assert_eq!(nf_wide.strict_hash, nf_wide_idem.strict_hash);

    eprintln!(
        "[w53] 28-bit frontier(2^28, 2000): primes={} ({:.2}% filtered), strict_red={}, comp={}, sink={}, guard={}, distinct_strict={}, {:.2} ms ({:.0} PIDs/s)",
        report.irreducible_primes,
        (filtered as f64) * 100.0 / (report.scanned as f64),
        report.strict_reducible,
        report.composite,
        report.passive_sink,
        report.const_guard,
        report.distinct_strict_classes,
        report.elapsed_ms,
        report.pids_per_sec,
    );
}
