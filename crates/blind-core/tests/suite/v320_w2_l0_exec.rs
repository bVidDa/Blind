use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, EngineClass};
use blind_core::d0::NatMatrix;
use blind_core::l0::{
    compile_periodic_block_plan, try_eval_cone_unroll, try_eval_modular_epoch,
    try_eval_periodic_block, try_eval_periodic_stride, try_prove_never_periodic_stride,
    verify_periodic_stride_cert,
};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, EvalResult, Pool, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_eval_parity(fast: &EvalResult, lit: &EvalResult, steps: &Nat, ctx: &str) {
    assert_eq!(fast.values, lit.values, "{ctx}: values mismatch");
    assert_eq!(fast.steps, lit.steps, "{ctx}: steps mismatch");
    assert_eq!(
        fast.terminated, lit.terminated,
        "{ctx}: terminated mismatch"
    );
    match (&fast.first_zero, &lit.first_zero) {
        (StopResult::Found(a), StopResult::Found(b)) => assert_eq!(a, b, "{ctx}: Found mismatch"),
        (StopResult::Never, StopResult::Never) => {}
        (StopResult::Never, StopResult::UpTo(_)) => {
            assert!(!lit.terminated, "{ctx}: false Never when lit terminated");
        }
        (StopResult::UpTo(a), StopResult::Never) => {
            assert_eq!(a, steps, "{ctx}: UpTo mismatch");
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

#[test]
fn w2_five_slow_pids_exact_parity_and_1m_latency() {
    let pids = [
        (350_030_367u64, false),
        (477_885_056, false),
        (100_010_336, false),
        (1_400_016_559, true),
        (100_002_525, true),
    ];
    let bgt = BitBudget::default();
    let t_1m = Nat::from_u64(1_000_000);

    for (pid, exp_growth) in pids {
        let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
        let ir = lower_tree(&tree).unwrap();
        let orig_hash = ir.ir_hash;
        let seeds: Vec<Vec<Nat>> = vec![
            vec![Nat::from_u64(1); ir.width],
            (1..=ir.width as u64).map(Nat::from_u64).collect(),
            (0..ir.width as u64)
                .map(|i| Nat::from_u64(19 - 2 * i))
                .collect(),
        ];
        let mut pool = Pool::default();

        // Exact literal parity at small/medium horizons across seeds and stop_variables.
        let lit_horizons: &[u64] = if exp_growth {
            &[1, 2, 5, 19, 45]
        } else {
            &[1, 2, 5, 19, 64, 150]
        };
        for (si, init) in seeds.iter().enumerate() {
            for &t in lit_horizons {
                let tn = Nat::from_u64(t);
                for sv in [None, Some(0), Some(ir.width - 1)] {
                    let fast = pool.evaluate(&ir, init, &tn, sv).unwrap();
                    let lit = eval_region_literal(&ir, init, &tn, sv, &bgt).unwrap();
                    assert_eval_parity(
                        &fast,
                        &lit,
                        &tn,
                        &format!("pid={pid} s={si} t={t} sv={sv:?}"),
                    );
                }
            }
        }
        assert_eq!(ir.ir_hash, orig_hash, "RegionIr::ir_hash must never mutate");

        // Cold + warm 1M-step evaluation latency check.
        let init_inc = &seeds[1];
        let tc = Instant::now();
        let _warm = pool.evaluate(&ir, init_inc, &t_1m, None).unwrap();
        let cold_ms = tc.elapsed().as_secs_f64() * 1000.0;
        let t0 = Instant::now();
        let res = pool.evaluate(&ir, init_inc, &t_1m, None).unwrap();
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        println!("  [w2] PID {pid} eval(1M, inc): cold={cold_ms:.3}ms warm={ms:.3}ms");
        assert_eq!(res.steps, t_1m);
        if !exp_growth {
            assert!(
                ms < 15.0,
                "PID {pid} warm eval(1M) too slow: {ms:.3} ms (expected < 1ms nominal)"
            );
        } else {
            assert!(ms < 50.0, "PID {pid} warm eval(1M) too slow: {ms:.3} ms");
        }
    }
}

#[test]
fn w2_core_projected_orbit_and_quadratic_sink_stride() {
    let bgt = BitBudget::default();

    // 1. Core-projected periodic orbit with passive linear sink x2:
    //    x0 <-> x1 swap (period 2) while x2 accumulates x0 each pass.
    let ops_lin = vec![
        op(&[0], &[], &[3]),
        op(&[1], &[], &[0]),
        op(&[3], &[], &[1, 2]),
    ];
    let ir_lin = region_from_flat_ops(ops_lin.clone(), 4);
    let pb_plan = compile_periodic_block_plan(&ops_lin, 4);
    let init_lin = nats(&[3, 7, 5, 0]);
    for t in [1u64, 2, 3, 17, 64, 99] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(2)] {
            let fast = try_eval_periodic_block(&ops_lin, &init_lin, &tn, sv, &bgt, true, &pb_plan)
                .unwrap()
                .expect("periodic_block must solve core-projected orbit");
            let lit = eval_region_literal(&ir_lin, &init_lin, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("core_orbit t={t} sv={sv:?}"));
        }
    }
    // Sink sv == 0 initially must return Found(0), while > 0 returns Never.
    let z_init = nats(&[3, 7, 0, 0]);
    let z_res = try_eval_periodic_block(
        &ops_lin,
        &z_init,
        &Nat::from_u64(100),
        Some(2),
        &bgt,
        true,
        &pb_plan,
    )
    .unwrap()
    .unwrap();
    assert_eq!(z_res.first_zero, StopResult::Found(Nat::ZERO));
    assert!(z_res.terminated);

    // 2. Quadratic sink stride: core x0 grows by +x1 each pass while passive sink x2 += x0.
    //    x0' = x0 + x1 (via delta/copy), x1' = x1, x2' = x2 + x0_old.
    //    delta(0, 1) where x1 <= x0: drains x1 -> 3, x0 -= x1; then 3 -> [0, 0, 1] restores x0+x1 & x1!
    //    Wait: also copy x0 into sink x2 via 0 -> [2, 3]; 3 -> [0]!
    let ops_quad = vec![
        op(&[0], &[], &[2, 3]), // x2 += x0, x3 = x0, x0 = 0
        op(&[3], &[], &[0]),    // x0 = x0_old
        op(&[0, 1], &[], &[3]), // min(x0, x1) -> x3 (since x1 <= x0, x3 = x1, x0 -= x1, x1 = 0)
        op(&[3], &[], &[0, 1]), // restore x0, x1
        op(&[1], &[], &[3]),    // copy x1 -> x3
        op(&[3], &[], &[0, 1]), // x0 += x1, x1 restored!
    ];
    let ir_quad = region_from_flat_ops(ops_quad.clone(), 4);
    let init_quad = nats(&[5, 2, 10, 0]);
    for t in [1u64, 2, 3, 5, 19, 64] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(1), Some(2)] {
            let fast = try_eval_periodic_stride(&ops_quad, 4, &init_quad, &tn, sv, &bgt)
                .unwrap()
                .expect("periodic_stride must solve quadratic sink");
            let lit = eval_region_literal(&ir_quad, &init_quad, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("quad_stride t={t} sv={sv:?}"));
        }
    }
    // Exact analytic check at T = 1,000,000: x0(k) = 5 + 2k, x2(T) = 10 + 5*T + 2*C(T,2) = 10 + 5T + T(T-1).
    let t_1m = Nat::from_u64(1_000_000);
    let r_1m = try_eval_periodic_stride(&ops_quad, 4, &init_quad, &t_1m, Some(2), &bgt)
        .unwrap()
        .unwrap();
    let expected_x2 = 10u128 + 5 * 1_000_000 + 1_000_000u128 * 999_999;
    assert_eq!(r_1m.values[2], Nat::from_u128(expected_x2));
    assert_eq!(r_1m.first_zero, StopResult::Never);

    // Budget enforcement on quadratic sink: 10^12 squared ~ 80 bits > 40-bit cap must error.
    let tight = BitBudget {
        max_value_bits: Some(40),
        ..BitBudget::default()
    };
    let err = try_eval_periodic_stride(
        &ops_quad,
        4,
        &init_quad,
        &Nat::from_u64(1_000_000_000),
        None,
        &tight,
    );
    assert!(matches!(err, Err(EvalError::Budget(_))));

    // Cert API must remain unchanged for du_s == 0 (rejects du_s > 0, accepts linear sink).
    assert!(try_prove_never_periodic_stride(&ops_quad, 4, &init_quad, 0).is_none());
    let cert = try_prove_never_periodic_stride(&ops_lin, 4, &init_lin, 0)
        .expect("linear sink cycle must certify as PeriodicAffineStrideCert");
    assert!(verify_periodic_stride_cert(&ops_lin, 4, &init_lin, 0, &cert).is_ok());
}

#[test]
fn w2_cone_router_eval_and_modular_epoch_and_macro_step() {
    let bgt = BitBudget::default();

    // 1. Period-3 cone cycle evaluated through Pool::evaluate (cone_router_eval).
    let ops_p3 = vec![
        op(&[0, 1], &[], &[3, 4]),
        op(&[3], &[], &[0, 1]),
        op(&[0], &[], &[3]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
        op(&[3], &[], &[2]),
        op(&[4], &[], &[0, 3]),
        op(&[3], &[], &[1, 2]),
    ];
    let ir_p3 = region_from_flat_ops(ops_p3, 5);
    let init_p3 = nats(&[1, 2, 3, 0, 0]);
    let mut pool = Pool::default();
    for t in [1u64, 3, 7, 18, 35] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(2)] {
            let fast = pool.evaluate(&ir_p3, &init_p3, &tn, sv).unwrap();
            let lit = eval_region_literal(&ir_p3, &init_p3, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("cone_router_p3 t={t} sv={sv:?}"));
        }
    }
    let big_p3 = pool
        .evaluate(&ir_p3, &init_p3, &Nat::from_u64(5_000), Some(0))
        .unwrap();
    assert_eq!(big_p3.first_zero, StopResult::Never);
    assert!(!big_p3.terminated);

    // 2. ModularEpochReturn: sv=None must return StopResult::Never (not UpTo), and bounce respects BitBudget.
    let tree = decode(&Nat::from_u64(13_015_669), &Limits::l0(), None).unwrap();
    let ir_ep = lower_tree(&tree).unwrap();
    let ops_ep = ir_ep.flat_ops().unwrap();
    let init_ep = vec![Nat::ONE; ir_ep.width];
    if let Some(res) = try_eval_modular_epoch(
        ops_ep,
        ir_ep.width,
        &init_ep,
        &Nat::from_u64(500),
        None,
        &bgt,
    )
    .unwrap()
    {
        assert_eq!(res.first_zero, StopResult::Never);
        let lit = eval_region_literal(&ir_ep, &init_ep, &Nat::from_u64(500), None, &bgt).unwrap();
        assert_eval_parity(&res, &lit, &Nat::from_u64(500), "modular_epoch sv=None");
    }

    // 3. Macro-step counter-drain via Pool::evaluate (PID 282099293 drains to zero at t=3894).
    let bb_tree = decode(&Nat::from_u64(282_099_293), &Limits::l0(), None).unwrap();
    let bb_ir = lower_tree(&bb_tree).unwrap();
    let bb_init = vec![Nat::ONE; bb_ir.width];
    let t0 = Instant::now();
    let bb_res = pool
        .evaluate(&bb_ir, &bb_init, &Nat::from_u64(50_000), Some(0))
        .unwrap();
    assert!(t0.elapsed().as_secs_f64() < 0.2);
    let bb_lit = eval_region_literal(&bb_ir, &bb_init, &Nat::from_u64(50), Some(0), &bgt).unwrap();
    let bb_fast_50 = pool
        .evaluate(&bb_ir, &bb_init, &Nat::from_u64(50), Some(0))
        .unwrap();
    assert_eval_parity(
        &bb_fast_50,
        &bb_lit,
        &Nat::from_u64(50),
        "bb_282099293 t=50",
    );
    assert!(bb_res.steps <= Nat::from_u64(50_000));
}

#[test]
fn w2_stride2_odd_matrix_and_euclidean_snap1_regressions() {
    let bgt = BitBudget::default();

    // 1. Stride-2 cone program (strictly disjoint src/guard/tgt) where M_even = M_1 M_0 != M_0 M_1 = M_odd:
    //    (x0, x1) swap every pass; on alternating passes x3 is cleared into x4 or replenished by x1.
    let ops_s2 = vec![
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[0, 3]),
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
        op(&[3], &[0], &[4]),
        op(&[1], &[], &[2, 3]),
        op(&[2], &[], &[1]),
    ];
    let ir_s2 = region_from_flat_ops(ops_s2.clone(), 5);
    let mut pool = Pool::default();
    for init in [
        nats(&[3, 0, 0, 5, 1]),
        nats(&[0, 3, 0, 5, 1]),
        nats(&[3, 1, 0, 5, 1]),
    ] {
        for t in [1u64, 2, 3, 4, 11, 24] {
            let tn = Nat::from_u64(t);
            for sv in [None, Some(0), Some(1), Some(3), Some(4)] {
                let fast = pool.evaluate(&ir_s2, &init, &tn, sv).unwrap();
                let lit = eval_region_literal(&ir_s2, &init, &tn, sv, &bgt).unwrap();
                assert_eval_parity(
                    &fast,
                    &lit,
                    &tn,
                    &format!("stride2 init={init:?} t={t} sv={sv:?}"),
                );
                if sv.is_none_or(|s| !init[s].is_zero()) {
                    if let Some(cu) =
                        try_eval_cone_unroll(&ops_s2, 5, &init, &tn, sv, &bgt).unwrap()
                    {
                        assert_eval_parity(&cu, &lit, &tn, &format!("stride2_cu t={t} sv={sv:?}"));
                    }
                }
            }
        }
    }

    // 2. EuclideanReflect 1-step absorption (snap1) with strictly disjoint src/guard/tgt:
    //    op0: delta(0, 1) -> [2, 3]; op1: 3 -> [1]
    //    While x0 >= x1: x0' = x0 - x1, x1' = x1, x2' = x2 + x1;
    //    Once 0 < x0 < x1: x0' = 0 (absorbed in 1 step: snap1 != snap0), x1' = x1, x2' = x2 + x0.
    let ops_euc = vec![op(&[0, 1], &[], &[2, 3]), op(&[3], &[], &[1])];
    let ir_euc = region_from_flat_ops(ops_euc.clone(), 4);
    let init_euc = nats(&[23, 5, 1, 0]);
    for t in [1u64, 4, 5, 6, 7, 25] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(1), Some(2)] {
            let cu = try_eval_cone_unroll(&ops_euc, 4, &init_euc, &tn, sv, &bgt)
                .unwrap()
                .expect(
                    "EuclideanReflect 1-step absorption must be solved by try_eval_cone_unroll",
                );
            let lit = eval_region_literal(&ir_euc, &init_euc, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&cu, &lit, &tn, &format!("euc_snap1 t={t} sv={sv:?}"));
        }
    }
    let t_huge = Nat::from_u64(1_000_000_000_000);
    let cu_huge = try_eval_cone_unroll(&ops_euc, 4, &init_euc, &t_huge, Some(1), &bgt)
        .unwrap()
        .expect("EuclideanReflect 1-step absorption must handle T=10^12");
    assert_eq!(cu_huge.values, nats(&[0, 5, 24, 0]));
    assert_eq!(cu_huge.first_zero, StopResult::Never);
}

#[test]
fn w2_matrix_closed_forms_scc_small_and_budget_precheck() {
    let bgt = BitBudget::default();

    // Test closed forms in apply_power vs apply_binary_power_vec across multiple families:
    let cases: Vec<(&str, usize, Vec<u64>, Vec<u64>)> = vec![
        // x(x - 2)
        ("x(x-2)", 2, vec![2, 0, 1, 0], vec![3, 5]),
        // (x - 1)(x - 2) => 2^k - 1
        ("(x-1)(x-2)", 2, vec![2, 0, 1, 1], vec![3, 7]),
        // (x - 1)(x - 3) => (3^k - 1)/2
        ("(x-1)(x-3)", 2, vec![3, 0, 1, 1], vec![2, 4]),
        // x^2 - x - 1 (uncached fib_pair floor t >= 16)
        ("fib2", 2, vec![1, 1, 1, 0], vec![2, 3]),
        // (x - 1)(x^2 - x - 1) => F_{k+1} - 1
        (
            "(x-1)fib",
            3,
            vec![1, 1, 0, 1, 0, 0, 1, 0, 1],
            vec![2, 3, 5],
        ),
        // (x - 1)^2(x^2 - x - 1) => PID 100002525 core
        (
            "(x-1)^2*fib",
            4,
            vec![1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1],
            vec![1, 2, 3, 4],
        ),
        // Disconnected 4x4 (two 2x2 WCCs) -> triggers scc n >= 2 WCC split
        (
            "wcc_4x4",
            4,
            vec![1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1],
            vec![1, 2, 3, 4],
        ),
        // 3x3 nilpotent DAG -> triggers scc n >= 2 nilpotence
        (
            "nilp_3x3",
            3,
            vec![0, 1, 0, 0, 0, 2, 0, 0, 0],
            vec![5, 7, 9],
        ),
        // 4x4 with unreachable x-component -> triggers scc n >= 2 reachability
        (
            "unreach_4x4",
            4,
            vec![2, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0],
            vec![0, 0, 3, 5],
        ),
    ];

    for (name, n, data, x) in cases {
        let m = NatMatrix::from_dense(n, n, nats(&data));
        let xv = nats(&x);
        for t in [1u64, 8, 16, 17, 32, 65] {
            let tn = Nat::from_u64(t);
            let got = m.apply_power(&xv, &tn, &bgt).unwrap();
            let mut exp = xv.clone();
            for _ in 0..t {
                exp = m.mul_vec(&exp, &bgt).unwrap();
            }
            assert_eq!(got, exp, "matrix closed-form mismatch for {name} at t={t}");
        }
    }

    // Immediate O(1) budget pre-check on 2^T at T = 10^12 with 64-bit budget.
    let m2 = NatMatrix::from_dense(2, 2, nats(&[2, 0, 1, 1]));
    let tight = BitBudget {
        max_value_bits: Some(64),
        ..BitBudget::default()
    };
    let t0 = Instant::now();
    let err = m2.apply_power(&nats(&[1, 1]), &Nat::from_u64(1_000_000_000_000), &tight);
    assert!(matches!(err, Err(EvalError::Budget(_))));
    assert!(t0.elapsed().as_secs_f64() < 0.05);
}

#[test]
fn w2_strict_redirect_wcc_small_and_census_prereduction() {
    let bgt = BitBudget::default();
    let mut pool = Pool::default();

    // 1. StrictRedirect: dead delta op after unary drain reduces to PureD0, leaving var 3 untouched!
    //    op0: 0 -> [1, 2]  (empties 0!)
    //    op1: delta(0, 3) -> [3] (DEAD! 0 is guaranteed zero after op0!)
    //    op2: 1 -> [0, 2]
    let ops_sr = vec![
        op(&[0], &[], &[1, 2]),
        op(&[0, 3], &[], &[3]),
        op(&[1], &[], &[0, 2]),
    ];
    let ir_sr = region_from_flat_ops(ops_sr, 4);
    let orig_hash = ir_sr.ir_hash;
    // Verify census_classify strictly reduces dead-delta GeneralL0 -> PureD0Unguarded!
    assert_eq!(classify_region_engine(&ir_sr), EngineClass::PureD0Unguarded);

    let init_sr = nats(&[2, 1, 3, 7]);
    for t in [1u64, 5, 25, 100] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(2), Some(3)] {
            let fast = pool.evaluate(&ir_sr, &init_sr, &tn, sv).unwrap();
            let lit = eval_region_literal(&ir_sr, &init_sr, &tn, sv, &bgt).unwrap();
            assert_eval_parity(
                &fast,
                &lit,
                &tn,
                &format!("strict_redirect t={t} sv={sv:?}"),
            );
        }
    }
    // Untouched sv=3 with init[3] > 0 must prove Never; with init[3] == 0 must return Found(0).
    let res_never = pool
        .evaluate(&ir_sr, &init_sr, &Nat::from_u64(10_000), Some(3))
        .unwrap();
    assert_eq!(res_never.first_zero, StopResult::Never);
    assert_eq!(res_never.values[3], Nat::from_u64(7));
    let res_zero = pool
        .evaluate(&ir_sr, &nats(&[2, 1, 3, 0]), &Nat::from_u64(100), Some(3))
        .unwrap();
    assert_eq!(res_zero.first_zero, StopResult::Found(Nat::ZERO));
    assert!(res_zero.terminated);
    assert_eq!(ir_sr.ir_hash, orig_hash);

    // 2. Unconditional WCC splitting for width <= 4 with deltas (valid disjoint src/tgt):
    //    Component A: delta(0, 1) -> [] (vars 0, 1)
    //    Component B: 2 -> [3]; 3 -> [2] (vars 2, 3; pure D0)
    let ops_wcc4 = vec![
        op(&[0, 1], &[], &[]),
        op(&[2], &[], &[3]),
        op(&[3], &[], &[2]),
    ];
    let ir_wcc4 = region_from_flat_ops(ops_wcc4, 4);
    let init_wcc4 = nats(&[10, 3, 2, 1]);
    for t in [1u64, 2, 9, 25, 60] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(1), Some(2), Some(3)] {
            let fast = pool.evaluate(&ir_wcc4, &init_wcc4, &tn, sv).unwrap();
            let lit = eval_region_literal(&ir_wcc4, &init_wcc4, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("wcc4 t={t} sv={sv:?}"));
        }
    }
}

#[test]
fn w2_pid350030367_primes_p17_and_p18_exact_parity_and_sub_2ms() {
    let tree = decode(&Nat::from_u64(350_030_367), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&tree).unwrap();
    let bgt = BitBudget::default();
    let t_1m = Nat::from_u64(1_000_000);
    let cases: &[(&str, [u64; 6])] = &[
        ("primes_p17", [2, 3, 5, 7, 11, 13]),
        ("probe_p18", [2, 3, 5, 8, 11, 13]),
    ];
    for &(label, raw) in cases {
        let init = nats(&raw);
        let mut pool = Pool::default();
        for &t in &[1u64, 5, 17, 18, 35, 97, 250] {
            let tn = Nat::from_u64(t);
            for sv in [None, Some(0), Some(5)] {
                let fast = pool.evaluate(&ir, &init, &tn, sv).unwrap();
                let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
                assert_eval_parity(
                    &fast,
                    &lit,
                    &tn,
                    &format!("350030367/{label} t={t} sv={sv:?}"),
                );
            }
        }
        let mut cold_pool = Pool::default();
        let tc = Instant::now();
        let res_cold = cold_pool.evaluate(&ir, &init, &t_1m, None).unwrap();
        let cold_ms = tc.elapsed().as_secs_f64() * 1000.0;
        let tw = Instant::now();
        let res_warm = cold_pool.evaluate(&ir, &init, &t_1m, None).unwrap();
        let warm_ms = tw.elapsed().as_secs_f64() * 1000.0;
        let res_sv = cold_pool.evaluate(&ir, &init, &t_1m, Some(0)).unwrap();
        println!(
            "  [w2] PID 350030367 ({label}) eval(1M): cold={cold_ms:.3}ms warm={warm_ms:.3}ms"
        );
        assert_eq!(res_cold.values, res_warm.values);
        assert_eq!(res_cold.values, res_sv.values);
        assert_eq!(res_sv.first_zero, StopResult::Never);
        assert!(
            warm_ms < 2.0,
            "PID 350030367 ({label}) warm eval(1M) too slow: {warm_ms:.3} ms (cold={cold_ms:.3} ms)"
        );
        assert!(
            cold_ms < 5.0,
            "PID 350030367 ({label}) cold eval(1M) too slow: {cold_ms:.3} ms"
        );
    }
}
