use std::time::Instant;

use blind_bigint::{BitBudget, LimitError, Nat};
use blind_core::d0::{check_matrix_power_budget, MatrixPowerCache, NatMatrix};
use blind_core::l0::dynamic::{eval_l0_dynamic, fit_newton_if_exact};
use blind_core::literal::{eval_region_literal, step_ops_nat, try_step_ops_u128, try_step_ops_u64};
use blind_core::types::{EvalError, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp};

fn nv(vals: &[u64]) -> Vec<Nat> {
    vals.iter().copied().map(Nat::from_u64).collect()
}

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn naive_step_ops(ops: &[CompactOp], state: &mut [Nat]) {
    for o in ops {
        if o.guard_slice().iter().any(|&g| state[g as usize].is_zero()) {
            continue;
        }
        let amt = if o.nsrc == 1 {
            let s = o.sources[0] as usize;
            if state[s].is_zero() {
                continue;
            }
            let a = state[s].clone();
            state[s] = Nat::ZERO;
            a
        } else {
            let (s0, s1) = (o.sources[0] as usize, o.sources[1] as usize);
            if state[s0].is_zero() || state[s1].is_zero() {
                continue;
            }
            let a = state[s0].min_ref(&state[s1]).clone();
            state[s0] = state[s0].sub_checked(&a).unwrap();
            if s0 != s1 {
                state[s1] = state[s1].sub_checked(&a).unwrap();
            }
            a
        };
        for &d in o.target_slice() {
            state[d as usize] = state[d as usize].add_ref(&amt);
        }
    }
}

#[test]
fn opt02_fib_tribonacci_pell_padovan_t2p21_fast_budget() {
    let budget = BitBudget::default();
    let t_2p21 = Nat::from_u64(1u64 << 21);
    let t_2p22 = Nat::from_u64(1u64 << 22);

    // PID 299189 Fibonacci 3x3 D0 matrix: (((0,),(),(1,2)), ((1,),(),(0,)), ((2,),(),(1,)))
    let ops_299189 = [
        op(&[0], &[], &[1, 2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
    ];
    let fib_pid = NatMatrix::from_d0_ops(&ops_299189, 3);
    let fib2 = NatMatrix::from_dense(2, 2, nv(&[1, 1, 1, 0]));
    let pell = NatMatrix::from_dense(2, 2, nv(&[2, 1, 1, 0]));
    let trib = NatMatrix::from_dense(3, 3, nv(&[1, 1, 1, 1, 0, 0, 0, 1, 0]));
    let pado = NatMatrix::from_dense(3, 3, nv(&[0, 1, 0, 0, 0, 1, 1, 1, 0]));
    let cyc_dbl = NatMatrix::from_dense(3, 3, nv(&[0, 1, 0, 0, 0, 1, 2, 0, 0]));

    // Padovan (~0.406 bits/step) and 3-cycle doubler (0.333 bits/step) still fit in 1 Mbit at T=2^21;
    // verify zero false positives at T=2^21 and instant pre-check rejection at T=2^22!
    assert!(check_matrix_power_budget(&pado, &nv(&[1, 1, 1]), &t_2p21, &budget).is_ok());
    assert!(check_matrix_power_budget(&cyc_dbl, &nv(&[1, 0, 0]), &t_2p21, &budget).is_ok());

    let cases: [(&str, &NatMatrix, Vec<Nat>, &Nat); 6] = [
        ("pid_299189", &fib_pid, nv(&[1, 1, 0]), &t_2p21),
        ("fib2", &fib2, nv(&[1, 1]), &t_2p21),
        ("pell", &pell, nv(&[1, 2]), &t_2p21),
        ("tribonacci", &trib, nv(&[1, 1, 1]), &t_2p21),
        ("padovan", &pado, nv(&[1, 1, 1]), &t_2p22),
        ("periodic_doubler", &cyc_dbl, nv(&[1, 0, 0]), &t_2p22),
    ];

    let mut cache = MatrixPowerCache::default();
    let mut tracked = 0usize;
    for (name, mat, x0, steps) in cases {
        let t0 = Instant::now();
        let err = cache
            .eval_power(mat, &x0, steps, &budget, 1 << 20, 1, &mut tracked)
            .unwrap_err();
        let elapsed = t0.elapsed();
        assert!(
            matches!(err, EvalError::Budget(LimitError::ValueBitsExceeded { bits, limit }) if bits > limit),
            "{name}: expected ValueBitsExceeded, got {err:?}"
        );
        // Must reject via O(1) pre-check without squaring 1M-bit matrices.
        let ceiling = crate::lean_batch::perf_ceiling_u128(25);
        assert!(
            elapsed.as_millis() < ceiling,
            "{name}: pre-check took {elapsed:?}, expected < {ceiling}ms"
        );
        // Direct apply_power must also reject via the pre-check.
        let direct_err = mat.apply_power(&x0, steps, &budget).unwrap_err();
        assert!(matches!(
            direct_err,
            EvalError::Budget(LimitError::ValueBitsExceeded { .. })
        ));
    }
}

#[test]
fn opt02_kernel_and_bounded_scc_zero_false_positives() {
    let budget = BitBudget::default();
    let t_huge = Nat::from_u64(1u64 << 21);

    // 6x6 block-diagonal:
    //   [0,1]: Fibonacci (exponential)
    //   [2,3]: 2-cycle permutation (bounded)
    //   [4,5]: 2x2 unipotent Jordan (polynomial)
    let mut d = vec![0u64; 36];
    (d[0], d[1], d[6]) = (1, 1, 1); // Fib on 0,1
    (d[2 * 6 + 3], d[3 * 6 + 2]) = (1, 1); // 2-cycle on 2,3
    (d[4 * 6 + 4], d[4 * 6 + 5], d[5 * 6 + 5]) = (1, 1, 1); // Jordan on 4,5
    let mat = NatMatrix::from_dense(6, 6, nv(&d));

    // x is ZERO on exponential SCC [0,1] and positive on bounded/polynomial SCCs [2,3,4,5].
    let x_kernel = nv(&[0, 0, 5, 7, 1, 3]);
    assert!(check_matrix_power_budget(&mat, &x_kernel, &t_huge, &budget).is_ok());
    let mut cache = MatrixPowerCache::default();
    let mut tracked = 0;
    let res = cache
        .eval_power(&mat, &x_kernel, &t_huge, &budget, 1 << 20, 1, &mut tracked)
        .unwrap()
        .0;
    assert!(res[0].is_zero() && res[1].is_zero());
    assert_eq!(res[2], Nat::from_u64(5));
    assert_eq!(res[3], Nat::from_u64(7));
    assert_eq!(res[4], Nat::from_u64(1 + 3 * (1u64 << 21)));
    assert_eq!(res[5], Nat::from_u64(3));

    // Now add edge FROM exponential SCC (0) TO bounded SCC (2): x on [2,3] STILL cannot reach [0,1].
    let mut d_exp_to_bnd = d.clone();
    d_exp_to_bnd[2 * 6] = 1; // M[2, 0] = 1 (flow 0 -> 2)
    let mat_e2b = NatMatrix::from_dense(6, 6, nv(&d_exp_to_bnd));
    assert!(check_matrix_power_budget(&mat_e2b, &x_kernel, &t_huge, &budget).is_ok());
    let res2 = mat_e2b.apply_power(&x_kernel, &t_huge, &budget).unwrap();
    assert_eq!(res2, res);

    // Reverse edge FROM bounded SCC (2) TO exponential SCC (0): x on [2] reaches [0,1] -> MUST reject.
    let mut d_bnd_to_exp = d;
    d_bnd_to_exp[2] = 1; // M[0, 2] = 1 (flow 2 -> 0)
    let mat_b2e = NatMatrix::from_dense(6, 6, nv(&d_bnd_to_exp));
    assert!(matches!(
        check_matrix_power_budget(&mat_b2e, &x_kernel, &t_huge, &budget),
        Err(EvalError::Budget(LimitError::ValueBitsExceeded { .. }))
    ));

    // Zero initial vector on exponential matrix must NEVER raise BudgetError.
    let fib2 = NatMatrix::from_dense(2, 2, nv(&[1, 1, 1, 0]));
    assert!(check_matrix_power_budget(&fib2, &nv(&[0, 0]), &t_huge, &budget).is_ok());
    assert_eq!(
        fib2.apply_power(&nv(&[0, 0]), &t_huge, &budget).unwrap(),
        nv(&[0, 0])
    );
}

#[test]
fn opt02_exact_bit_boundaries_and_non_pow2_bases() {
    let b100 = BitBudget {
        max_value_bits: Some(100),
        ..BitBudget::default()
    };

    // Exact power of 2: [[2]]^T * [1] = [2^T], bit_len = T + 1.
    let m2 = NatMatrix::from_dense(1, 1, nv(&[2]));
    assert!(check_matrix_power_budget(&m2, &nv(&[1]), &Nat::from_u64(99), &b100).is_ok());
    assert_eq!(
        m2.apply_power(&nv(&[1]), &Nat::from_u64(99), &b100)
            .unwrap()[0]
            .bit_len(),
        100
    );
    assert!(matches!(
        check_matrix_power_budget(&m2, &nv(&[1]), &Nat::from_u64(100), &b100),
        Err(EvalError::Budget(LimitError::ValueBitsExceeded {
            bits: 101,
            limit: 100
        }))
    ));

    // With x = [4] (bit_len = 3, init_e = 2): 4 * 2^97 = 2^99 (100 bits OK), 4 * 2^98 = 2^100 (101 bits ERR).
    assert!(check_matrix_power_budget(&m2, &nv(&[4]), &Nat::from_u64(97), &b100).is_ok());
    assert!(matches!(
        check_matrix_power_budget(&m2, &nv(&[4]), &Nat::from_u64(98), &b100),
        Err(EvalError::Budget(LimitError::ValueBitsExceeded {
            bits: 101,
            limit: 100
        }))
    ));

    // Non-power-of-two base [[3]]: 3^63 fits in 100 bits (exact 100 bits), 3^100 exceeds.
    let m3 = NatMatrix::from_dense(1, 1, nv(&[3]));
    assert!(check_matrix_power_budget(&m3, &nv(&[1]), &Nat::from_u64(63), &b100).is_ok());
    assert_eq!(
        m3.apply_power(&nv(&[1]), &Nat::from_u64(63), &b100)
            .unwrap()[0]
            .bit_len(),
        100
    );
    assert!(matches!(
        check_matrix_power_budget(&m3, &nv(&[1]), &Nat::from_u64(100), &b100),
        Err(EvalError::Budget(LimitError::ValueBitsExceeded { .. }))
    ));

    // Fibonacci exact boundary sweep: for every t where exact F_{t+2} fits in 100 bits, ZERO false positives!
    let fib2 = NatMatrix::from_dense(2, 2, nv(&[1, 1, 1, 0]));
    let x11 = nv(&[1, 1]);
    let unbounded = BitBudget::unbounded();
    for t in [17u64, 50, 100, 140, 142] {
        let exact = fib2
            .apply_power(&x11, &Nat::from_u64(t), &unbounded)
            .unwrap();
        let actual_max_bits = exact.iter().map(Nat::bit_len).max().unwrap();
        if actual_max_bits <= 100 {
            assert!(
                check_matrix_power_budget(&fib2, &x11, &Nat::from_u64(t), &b100).is_ok(),
                "false positive on fib at t={t} (actual_max_bits={actual_max_bits})"
            );
        }
    }
    // Unbounded budget never rejects.
    assert!(check_matrix_power_budget(&fib2, &x11, &Nat::from_u64(1u64 << 40), &unbounded).is_ok());
}

#[test]
fn opt03_trispectral_cryptids_u128_and_nat_exact_parity() {
    let budget = BitBudget::default();
    let programs: [(&str, [CompactOp; 3]); 3] = [
        (
            "pid_3342217_phi",
            [
                op(&[0], &[], &[1, 2]),
                op(&[2, 3], &[], &[0]),
                op(&[1], &[], &[0, 3]),
            ],
        ),
        (
            "pid_3343513_2x",
            [
                op(&[0], &[], &[1, 2]),
                op(&[2, 3], &[], &[1]),
                op(&[1], &[], &[0, 3]),
            ],
        ),
        (
            "pid_6686005_silver",
            [
                op(&[0], &[], &[1, 2]),
                op(&[2, 3], &[], &[0, 1]),
                op(&[1], &[], &[0, 3]),
            ],
        ),
    ];

    for (name, ops) in programs {
        let reg = region_from_flat_ops(ops.to_vec(), 4);
        let init = nv(&[1, 1, 1, 1]);
        for t in [1u64, 30, 80, 120, 160, 240] {
            let mut expected = init.clone();
            for _ in 0..t {
                naive_step_ops(&ops, &mut expected);
            }
            let lit = eval_region_literal(&reg, &init, &Nat::from_u64(t), None, &budget).unwrap();
            assert_eq!(lit.values, expected, "{name} literal mismatch at T={t}");

            let dyn_res =
                eval_l0_dynamic(&ops, 4, &init, &Nat::from_u64(t), None, &budget).unwrap();
            assert_eq!(dyn_res.values, expected, "{name} dynamic mismatch at T={t}");

            let mut stepped = init.clone();
            for _ in 0..t {
                step_ops_nat(&ops, &mut stepped);
            }
            assert_eq!(stepped, expected, "{name} step_ops_nat mismatch at T={t}");
        }

        // Direct try_step_ops_u128 verification for 100 steps on phi (fits in u128).
        if name == "pid_3342217_phi" {
            let mut u128_st = [1u128, 1, 1, 1];
            for _ in 0..160 {
                assert!(try_step_ops_u128(&ops, &mut u128_st));
            }
            let lit = eval_region_literal(&reg, &init, &Nat::from_u64(160), None, &budget).unwrap();
            let got: Vec<Nat> = u128_st.into_iter().map(Nat::from_u128).collect();
            assert_eq!(got, lit.values);
        }
    }
}

#[test]
fn opt03_brent_cycle_u64_u128_and_small_budget_exact() {
    let budget = BitBudget::default();
    // 3-cycle: 0->3, 1->0, 2->1, 3->2
    let cyc_ops = [
        op(&[0], &[], &[3]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
        op(&[3], &[], &[2]),
    ];
    let reg = region_from_flat_ops(cyc_ops.to_vec(), 4);
    let huge = Nat::from_u64(1_000_000_000_002); // divisible by 3 -> returns to start

    // Tier 1: u64 Brent cycle detection.
    let r64 = eval_region_literal(&reg, &nv(&[5, 7, 11, 0]), &huge, Some(0), &budget).unwrap();
    assert_eq!(r64.values, nv(&[5, 7, 11, 0]));
    assert_eq!(r64.first_zero, StopResult::Never);
    assert!(!r64.terminated);

    // Tier 2: u128 Brent cycle detection (values > u64::MAX).
    let big_u128 = vec![
        Nat::from_u128((1u128 << 80) + 5),
        Nat::from_u128((1u128 << 80) + 7),
        Nat::from_u128((1u128 << 80) + 11),
        Nat::ZERO,
    ];
    let r128 = eval_region_literal(&reg, &big_u128, &huge, Some(0), &budget).unwrap();
    assert_eq!(r128.values, big_u128);
    assert_eq!(r128.first_zero, StopResult::Never);

    // Tight budget (< 64 bits) must NOT bypass budget enforcement via u64/u128 loop.
    let dbl_ops = [op(&[0], &[], &[1, 1]), op(&[1], &[], &[0])];
    let dbl_reg = region_from_flat_ops(dbl_ops.to_vec(), 2);
    let tiny = BitBudget {
        max_value_bits: Some(20),
        ..budget
    };
    let ok19 =
        eval_region_literal(&dbl_reg, &nv(&[1, 0]), &Nat::from_u64(19), None, &tiny).unwrap();
    assert_eq!(ok19.values[0], Nat::from_u64(1u64 << 19));
    assert!(matches!(
        eval_region_literal(&dbl_reg, &nv(&[1, 0]), &Nat::from_u64(20), None, &tiny),
        Err(EvalError::Budget(LimitError::ValueBitsExceeded {
            bits: 21,
            limit: 20
        }))
    ));

    // Self-delta s0 == s1 safety on u64 / u128 / Nat.
    let self_delta = [op(&[0, 0], &[], &[1])];
    let (mut s64, mut s128, mut snat) = ([7u64, 2], [7u128, 2], nv(&[7, 2]));
    assert!(try_step_ops_u64(&self_delta, &mut s64));
    assert!(try_step_ops_u128(&self_delta, &mut s128));
    step_ops_nat(&self_delta, &mut snat);
    assert_eq!(s64, [0, 9]);
    assert_eq!(s128, [0, 9]);
    assert_eq!(snat, nv(&[0, 9]));
}

#[test]
fn opt03_fit_newton_mod64_prefilter_rejects_mod2p64_alias() {
    // Construct a decoy where y0 + y2 == 2*y1 (mod 2^64) holds, yet exact integer equality fails!
    let two64 = Nat::from_u128(1u128 << 64);
    let decoy = vec![
        vec![Nat::from_u64(10)],
        vec![Nat::from_u64(20)],
        vec![two64.add_u64(30)], // 10 + (2^64 + 30) == 2^64 + 40 == 40 == 2*20 (mod 2^64), NOT exact!
    ];
    assert!(fit_newton_if_exact(&decoy, 1, 1).is_none());

    // Exact BigInt quadratic polynomial: y(k) = 2^70 + 3*k + 5*k*(k-1)/2.
    let base = Nat::from_u128(1u128 << 70);
    let exact_quad: Vec<Vec<Nat>> = (0u64..4)
        .map(|k| vec![base.add_u64(3 * k + 5 * k * k.saturating_sub(1) / 2)])
        .collect();
    let fitted = fit_newton_if_exact(&exact_quad, 1, 2).expect("exact BigInt quadratic must fit");
    assert_eq!(
        fitted[0].eval(&Nat::from_u64(10)).to_nat().unwrap(),
        base.add_u64(30 + 225)
    );
}
