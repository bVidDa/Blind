use blind_bigint::{BitBudget, LimitError, Nat};
use blind_codec::{decode, Limits, Node, Row};
use blind_ir::lower_tree;
use smallvec::SmallVec;

use crate::census::run_census;
use crate::hierarchy::l1h1_d0::{
    classify_l1h1_d0_regime, try_eval_l1h1_d0, try_first_zero_l1h1_d0, L1H1D0Plan,
};
use crate::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use crate::literal::eval_region_literal;
use crate::pool::hier_aux::{DISPATCH_NO_L1H1_D0, DISPATCH_NO_PAYMENT};
use crate::pool::Pool;
use crate::types::{EvalError, PoolConfig, StopResult};

fn r(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    )
}

fn nats(vs: &[u64]) -> Vec<Nat> {
    vs.iter().map(|&v| Nat::from_u64(v)).collect()
}

fn assert_stop_consistent(fast: &StopResult, lit: &StopResult, horizon: &Nat, ctx: &str) {
    match (fast, lit) {
        (StopResult::Found(a), StopResult::Found(b)) => assert_eq!(a, b, "{ctx}: Found mismatch"),
        (StopResult::Never, StopResult::UpTo(t)) if t == horizon => {}
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (StopResult::Never, StopResult::Never) => {}
        _ => panic!("{ctx}: stop mismatch fast={fast:?}, lit={lit:?}"),
    }
}

#[test]
fn l1h1_d0_differential_parity_1_to_5000() {
    let mut pool = Pool::default();
    let limits = Limits::l1h1_d0();
    let steps = Nat::from_u64(12);
    let budget = pool.config().bit_budget;
    let mut matched_calls = 0usize;

    for pid in 1u64..=5_000 {
        let nodes = decode(&Nat::from_u64(pid), &limits, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        if L1H1D0Plan::compile(&ir).is_none() {
            continue;
        }
        matched_calls += 1;
        let init: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64(((pid as usize + i * 3) % 5) as u64 + 1))
            .collect();

        // Unstopped parity (direct try_eval_l1h1_d0 vs literal).
        let lit_none = eval_region_literal(&ir, &init, &steps, None, &budget);
        let fast_none = try_eval_l1h1_d0(&mut pool, &ir, &init, &steps, None);
        match (fast_none, lit_none) {
            (Ok(Some(f)), Ok(l)) => {
                assert_eq!(f.values, l.values, "PID {pid} values (None)");
                assert_eq!(f.steps, l.steps, "PID {pid} steps (None)");
            }
            (Ok(None), _) => {
                // Full pool evaluation must still match literal.
                let full = pool.evaluate(&ir, &init, &steps, None);
                if let (Ok(f), Ok(l)) =
                    (full, eval_region_literal(&ir, &init, &steps, None, &budget))
                {
                    assert_eq!(f.values, l.values, "PID {pid} fallback values");
                }
            }
            (Err(EvalError::Budget(_)), Err(EvalError::Budget(_))) => {}
            (f, l) => panic!("PID {pid} (None) mismatch: fast={f:?}, lit={l:?}"),
        }

        // Stopped parity on stop_var = 0 and last variable.
        let stop_vars = if ir.width > 1 {
            vec![0usize, ir.width - 1]
        } else {
            vec![0usize]
        };
        for sv in stop_vars {
            let lit_sv = eval_region_literal(&ir, &init, &steps, Some(sv), &budget);
            let fast_sv = try_eval_l1h1_d0(&mut pool, &ir, &init, &steps, Some(sv));
            match (fast_sv, lit_sv) {
                (Ok(Some(f)), Ok(l)) => {
                    assert_eq!(f.values, l.values, "PID {pid} sv={sv} values");
                    assert_eq!(f.steps, l.steps, "PID {pid} sv={sv} steps");
                    assert_eq!(f.terminated, l.terminated, "PID {pid} sv={sv} terminated");
                    assert_stop_consistent(
                        &f.first_zero,
                        &l.first_zero,
                        &steps,
                        &format!("PID {pid} sv={sv}"),
                    );
                }
                (Ok(None), _) => {}
                (Err(EvalError::Budget(_)), Err(EvalError::Budget(_))) => {}
                (f, l) => panic!("PID {pid} sv={sv} mismatch: fast={f:?}, lit={l:?}"),
            }

            if let Some(date_sr) = try_first_zero_l1h1_d0(&mut pool, &ir, &init, &steps, sv) {
                if let Ok(l) = eval_region_literal(&ir, &init, &steps, Some(sv), &budget) {
                    assert_stop_consistent(
                        &date_sr,
                        &l.first_zero,
                        &steps,
                        &format!("PID {pid} date-only sv={sv}"),
                    );
                }
            }
        }
    }
    assert!(
        matched_calls > 1_000,
        "expected >1000 L1H1-D0 call PIDs in 1..=5000, got {matched_calls}"
    );
}

#[test]
fn l1h1_d0_landmark_pids_parity_and_tetration_budget_cutoff() {
    let landmarks: [u64; 12] = [
        10,
        128,
        154,
        401,
        2_468,
        6_718,
        806_998,
        1_046_536,
        1_099_147,
        1_130_737,
        377_922_256,
        4_213_046_536,
    ];
    let mut pool = Pool::default();
    let limits = Limits::l1h1_d0();
    let budget = pool.config().bit_budget;

    for pid in landmarks {
        let ir = pool.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
        assert!(
            L1H1D0Plan::compile(&ir).is_some(),
            "landmark PID {pid} must compile as L1H1D0Plan"
        );
        let regime = classify_l1h1_d0_regime(&ir).expect("landmark regime");
        let cert = pool.inspect(&Nat::from_u64(pid), &limits, None).unwrap();
        assert!(
            cert.solver_recipe.contains(&format!("L1H1D0({regime})")),
            "landmark PID {pid} missing L1H1D0({regime}) in recipe: {:?}",
            cert.solver_recipe
        );

        let init = vec![Nat::from_u64(2); ir.width];
        // Short-horizon differential parity vs literal (skip huge-growth pass on tower).
        let short_steps = Nat::from_u64(if pid == 4_213_046_536 { 2 } else { 8 });
        let lit = eval_region_literal(&ir, &init, &short_steps, Some(0), &budget);
        let fast = pool.evaluate(&ir, &init, &short_steps, Some(0));
        match (fast, lit) {
            (Ok(f), Ok(l)) => {
                assert_eq!(f.values, l.values, "landmark PID {pid} values");
                assert_eq!(f.steps, l.steps, "landmark PID {pid} steps");
                assert_stop_consistent(
                    &f.first_zero,
                    &l.first_zero,
                    &short_steps,
                    &format!("landmark {pid}"),
                );
            }
            (Err(EvalError::Budget(_)), Err(EvalError::Budget(_))) => {}
            (f, l) => panic!("landmark PID {pid} mismatch: fast={f:?}, lit={l:?}"),
        }
    }

    // Landmark PID 4,213,046,536: `CALL(0->()){1->[2,3];2->[1];3->[1]}; 1->[0,2]`
    // Tetration tower: MUST hit O(1) BitBudget cutoff in <= 4 passes without huge BigInt allocs,
    // AND MUST resolve pass 1 STOP (`stop_var = 1` -> Found(1)) BEFORE rejecting pass 4!
    let tower_ir = pool
        .analyze(&Nat::from_u64(4_213_046_536), &limits, None)
        .unwrap();
    assert_eq!(classify_l1h1_d0_regime(&tower_ir), Some("R3_Exponential"));
    let tower_init = nats(&[1, 1, 1, 1]);
    let huge = Nat::from_decimal_str("79228162514264337593543950336").unwrap();

    // 1. Exact STOP precedence: var 1 becomes 0 at the end of pass 1, BEFORE pass 4 overflows!
    let stop1 = pool
        .evaluate(&tower_ir, &tower_init, &huge, Some(1))
        .unwrap();
    assert_eq!(stop1.steps, Nat::ONE);
    assert_eq!(stop1.first_zero, StopResult::Found(Nat::ONE));
    assert!(stop1.terminated);
    assert_eq!(stop1.values, nats(&[4, 0, 4, 0]));

    // 2. Unstopped (or stop_var = 0 which never zeroes): O(1) Budget cutoff by pass 4!
    let err = pool
        .evaluate(&tower_ir, &tower_init, &Nat::from_u64(10), None)
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(LimitError::ValueBitsExceeded { .. })),
        "expected ValueBitsExceeded on tetration tower, got {err:?}"
    );
    let err_sv0 = pool
        .evaluate(&tower_ir, &tower_init, &huge, Some(0))
        .unwrap_err();
    assert!(matches!(
        err_sv0,
        EvalError::Budget(LimitError::ValueBitsExceeded { .. })
    ));

    // 3. Date-only STOP on the tetration tower resolves `Never` for var 0 and `Found(1)` for var 1
    //    even under a 1-bit budget!
    let mut tight = Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(1),
            ..BitBudget::default()
        },
        ..Default::default()
    });
    assert_eq!(
        tight
            .first_zero_until(&tower_ir, &tower_init, &huge, 0)
            .unwrap(),
        StopResult::Never
    );
    assert_eq!(
        tight
            .first_zero_until(&tower_ir, &tower_init, &huge, 1)
            .unwrap(),
        StopResult::Found(Nat::ONE)
    );
}

#[test]
fn l1h1_d0_r1_beyond_256_bits_r2_unipotent_and_gt_countdown() {
    let mut pool = Pool::default();

    // R1 Periodic (genuine period-2 swap) beyond 256-bit horizon (`2^300` and `2^300 + 1`):
    // CALL(0 -> 1){ 2 -> [3]; 4 -> [2]; 3 -> [4] }; 1 -> [0] (vars in canonical first-appearance order)
    // Each pass runs body `x0 = 3` (odd) times, swapping 2 <-> 4 (using temp 3) on EVERY outer pass!
    let r1_ir = lower_tree(&[
        Node::Call {
            header: r(&[0], &[], &[1]),
            body: vec![
                Node::Ordinary(r(&[2], &[], &[3])),
                Node::Ordinary(r(&[4], &[], &[2])),
                Node::Ordinary(r(&[3], &[], &[4])),
            ],
        },
        Node::Ordinary(r(&[1], &[], &[0])),
    ])
    .unwrap();
    assert_eq!(classify_l1h1_d0_regime(&r1_ir), Some("R1_Periodic"));
    let t_300 = Nat::from_u64(2)
        .pow_nat_budget(&Nat::from_u64(300), &BitBudget::default())
        .unwrap();
    let t_300_p1 = t_300.add_u64(1);
    let init_r1 = nats(&[3, 0, 5, 0, 7]);
    let res_even = pool.evaluate(&r1_ir, &init_r1, &t_300, Some(2)).unwrap();
    let res_odd = pool.evaluate(&r1_ir, &init_r1, &t_300_p1, Some(2)).unwrap();
    assert_eq!(res_even.values, nats(&[3, 0, 5, 0, 7]));
    assert_eq!(res_even.first_zero, StopResult::Never);
    assert_eq!(res_odd.values, nats(&[3, 0, 7, 0, 5]));
    assert_eq!(res_odd.first_zero, StopResult::Never);

    // L2 CALL invoking an L1H1-D0 child (exercises `eval_call_fast` hook):
    let l2_ir = lower_tree(&[Node::Call {
        header: r(&[0], &[], &[]),
        body: vec![
            Node::Call {
                header: r(&[1], &[], &[2]),
                body: vec![
                    Node::Ordinary(r(&[3], &[], &[4])),
                    Node::Ordinary(r(&[5], &[], &[3])),
                    Node::Ordinary(r(&[4], &[], &[5])),
                ],
            },
            Node::Ordinary(r(&[2], &[], &[1])),
        ],
    }])
    .unwrap();
    let l2_init = nats(&[11, 3, 0, 5, 0, 7]);
    let l2_fast = pool
        .evaluate(&l2_ir, &l2_init, &Nat::from_u64(1), None)
        .unwrap();
    let l2_lit = eval_region_literal(
        &l2_ir,
        &l2_init,
        &Nat::from_u64(1),
        None,
        &BitBudget::default(),
    )
    .unwrap();
    assert_eq!(l2_fast.values, l2_lit.values);
    assert_eq!(l2_fast.values, nats(&[0, 3, 0, 7, 0, 5]));

    // R2 Polynomial (degree 2 unipotent, scalar == 1):
    // CALL(0 -> ()){ 1 -> [2, 3]; 2 -> [1]; 3 -> [4, 5]; 4 -> [3] }
    // Wait: x1 persists (via 2), adds x1 into x3 each step; x3 persists (via 4), adds x3 into x5 each step!
    let r2_ir = lower_tree(&[Node::Call {
        header: r(&[0], &[], &[]),
        body: vec![
            Node::Ordinary(r(&[1], &[], &[2, 3])),
            Node::Ordinary(r(&[2], &[], &[1])),
            Node::Ordinary(r(&[3], &[], &[4, 5])),
            Node::Ordinary(r(&[4], &[], &[3])),
        ],
    }])
    .unwrap();
    assert_eq!(classify_l1h1_d0_regime(&r2_ir), Some("R2_Polynomial"));
    let plan_r2 = L1H1D0Plan::compile(&r2_ir).unwrap();
    let orb = plan_r2.get_or_compile_orbit(0b11111);
    assert_eq!(orb.poly_degree(), Some(2));
    let init_r2 = nats(&[10, 1, 0, 0, 0, 0]);
    let fast_r2 = pool
        .evaluate(&r2_ir, &init_r2, &Nat::from_u64(5), None)
        .unwrap();
    let lit_r2 = eval_region_literal(
        &r2_ir,
        &init_r2,
        &Nat::from_u64(5),
        None,
        &BitBudget::default(),
    )
    .unwrap();
    assert_eq!(fast_r2.values, lit_r2.values);

    // Scalar > 1 matrix (`2I + N`) MUST be classified R3_Exponential, NEVER R2_Polynomial!
    let r3_scaled = lower_tree(&[Node::Call {
        header: r(&[0], &[], &[]),
        body: vec![
            Node::Ordinary(r(&[1], &[], &[2, 3])),
            Node::Ordinary(r(&[2], &[], &[1])),
            Node::Ordinary(r(&[3], &[], &[1])),
        ],
    }])
    .unwrap();
    assert_eq!(classify_l1h1_d0_regime(&r3_scaled), Some("R3_Exponential"));

    // GuardTerminating affine countdown jump for huge timer `10^12`:
    // CALL(0 | 1 -> 2){ 1 -> [] }; 2 -> [1, 3]
    let gt_ir = lower_tree(&[
        Node::Call {
            header: r(&[0], &[1], &[2]),
            body: vec![Node::Ordinary(r(&[1], &[], &[]))],
        },
        Node::Ordinary(r(&[2], &[], &[1, 3])),
    ])
    .unwrap();
    assert_eq!(classify_l1h1_d0_regime(&gt_ir), Some("GuardTerminating"));
    let gt_init = nats(&[1_000_000_000_000, 1, 0, 0]);
    let gt_res = pool
        .evaluate(&gt_ir, &gt_init, &Nat::from_u64(2_000_000_000_000), Some(0))
        .unwrap();
    assert_eq!(gt_res.steps, Nat::from_u64(1_000_000_000_000));
    assert_eq!(
        gt_res.first_zero,
        StopResult::Found(Nat::from_u64(1_000_000_000_000))
    );
    assert_eq!(gt_res.values, nats(&[0, 1, 0, 1_000_000_000_000]));
}

#[test]
fn l1h1_d0_census_breakdown_pure_d0_tree_unchanged_and_negative_caches() {
    let report = run_census(&Nat::from_u64(1), 500, &Limits::l1h1_d0(), 3);
    assert_eq!(report.total_decoded, 500);
    assert_eq!(report.decode_errors, 0);
    assert!(!report.l1h1_d0_breakdown.is_empty());
    let l1h1_sum: u64 = report.l1h1_d0_breakdown.iter().map(|s| s.count).sum();
    let hier_sum: u64 = report.hierarchy_breakdown.iter().map(|h| h.count).sum();
    assert_eq!(l1h1_sum, hier_sum);

    // PureD0Tree classification remains 100% unchanged.
    let pure_tree = lower_tree(&[Node::Call {
        header: r(&[0], &[], &[1]),
        body: vec![Node::Ordinary(r(&[2], &[], &[3]))],
    }])
    .unwrap();
    assert_eq!(
        classify_hierarchy_kind(&pure_tree),
        HierarchyClass::PureD0Tree
    );

    // Negative cache flags: DISPATCH_NO_L1H1_D0 and DISPATCH_NO_PAYMENT.
    let two_calls = lower_tree(&[
        Node::Call {
            header: r(&[0], &[], &[]),
            body: vec![Node::Ordinary(r(&[1], &[], &[2]))],
        },
        Node::Call {
            header: r(&[2], &[], &[]),
            body: vec![Node::Ordinary(r(&[1], &[], &[3]))],
        },
    ])
    .unwrap();
    let mut pool = Pool::default();
    assert!(pool.get_or_compile_l1h1_d0(&two_calls).is_none());
    assert_ne!(
        pool.hier_dispatch_mask(two_calls.ir_hash) & DISPATCH_NO_L1H1_D0,
        0
    );

    assert!(pool
        .get_or_build_payment_shape(two_calls.ir_hash, || None)
        .is_none());
    assert_ne!(
        pool.hier_dispatch_mask(two_calls.ir_hash) & DISPATCH_NO_PAYMENT,
        0
    );
}
