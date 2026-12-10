use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, run_census, EngineClass};
use blind_core::l0::{
    analyze_core_outer_quotient, compile_grading_plan, compile_periodic_block_plan,
    eval_l0_collaborative, find_maximal_rational_grading, is_outer_d0_quotient_covered,
    try_eval_graded, try_eval_periodic_block, verify_grading, KerFaceKind,
};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_eval_parity(
    fast: &blind_core::EvalResult,
    lit: &blind_core::EvalResult,
    steps: &Nat,
    ctx: &str,
) {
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
fn wave18_rational_grading_large_weights_and_kerface_peeling() {
    // Program requiring weights > 8 (beyond bounds.rs 1..=8 CSP):
    // 0 -> 1, 2; 1 -> 2, 3; 2 -> 3, 4; 3 -> 4, 5; delta(0, 5) -> 1, 2
    // Wait: let's build an exact chain where w5 = 1, w4 = 1, w3 = 2, w2 = 3, w1 = 5, w0 = 8,
    // and add one more step w_top = 13:
    //   0 -> 1, 2  (w0 = w1 + w2 = 13)
    //   1 -> 2, 3  (w1 = w2 + w3 = 8)
    //   2 -> 3, 4  (w2 = w3 + w4 = 5)
    //   3 -> 4, 5  (w3 = w4 + w5 = 3)
    //   4 -> 5, 6  (w4 = w5 + w6 = 2)
    //   delta(5, 6) -> 0  Wait: w5 + w6 = 2 < 13 (growing!). Instead delta(0, 6) -> 1, 2 (loss = w6 = 1 > 0!)
    //   and 1, 2 -> 0 (reverse exchange conserving w0 = w1 + w2 = 13!)
    let ops = vec![
        op(&[0], &[], &[1, 2]),
        op(&[1], &[], &[2, 3]),
        op(&[2], &[], &[3, 4]),
        op(&[3], &[], &[4, 5]),
        op(&[4], &[], &[5, 6]),
        op(&[1, 2], &[], &[0]),
        op(&[0, 6], &[], &[]), // strictly draining op!
    ];
    let layer = find_maximal_rational_grading(&ops, 7).expect("must find exact Fibonacci grading");
    assert!(verify_grading(&ops, 7, &layer.weights).is_some());
    assert!(layer.strictly_positive_core);
    assert!(layer.drain_ops.contains(&6));

    let plan = compile_grading_plan(&ops, 7).expect("must compile GradingPlan");
    assert!(plan.is_fully_covered());

    let bgt = BitBudget::default();
    let ir = region_from_flat_ops(ops.clone(), 7);
    let init = nats(&[10, 4, 3, 2, 1, 5, 7]);
    for t in [1u64, 5, 25, 80] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(5), Some(6)] {
            let fast = eval_l0_collaborative(&ops, 7, &init, &tn, sv, &bgt, true).unwrap();
            let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("fib_grade t={t} sv={sv:?}"));
        }
    }

    // Verify `try_eval_graded` direct execution & Never/UpTo soundness on PID 481621: (0||1,2) (1,2||0) (0,1)
    let ops_481 = vec![
        op(&[0], &[], &[1, 2]),
        op(&[1, 2], &[], &[0]),
        op(&[0, 1], &[], &[]),
    ];
    let plan_481 = compile_grading_plan(&ops_481, 3).expect("481621 must grade");
    assert_eq!(plan_481.final_kind, KerFaceKind::CoveredL0);
    let t_huge = Nat::from_u64(2)
        .pow_u64_budget(96, &BitBudget::unbounded())
        .unwrap();
    let res = try_eval_graded(
        &ops_481,
        &nats(&[100, 17, 11]),
        &t_huge,
        Some(0),
        &bgt,
        true,
        &plan_481,
    )
    .unwrap()
    .expect("481621 must resolve in O(1) via kerFace fixed point");
    assert_eq!(res.first_zero, StopResult::Never);
    assert_eq!(res.values, nats(&[105, 0, 0]));
    assert!(!res.terminated);

    // Negative control: when x0 is drained to 0 on pass 1, MUST report Found(1), NEVER Never!
    let res_hit = try_eval_graded(
        &ops_481,
        &nats(&[3, 10, 1]),
        &t_huge,
        Some(0),
        &bgt,
        true,
        &plan_481,
    )
    .unwrap()
    .unwrap();
    assert_eq!(res_hit.first_zero, StopResult::Found(Nat::ONE));
    assert!(res_hit.terminated);
}

#[test]
fn wave18_periodic_block_period5_and_state_cycle_period7() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();

    // 1. Period-5 multi-phase guard-selected L0 block (period > 3, so dynamic.rs alone misses it!):
    // Vars 0..5 form a 5-cycle token ring: 4->5_tmp, 3->4, 2->3, 1->2, 0->1, 5_tmp->0 (wait: 6 vars 0..=5).
    // Every 5 steps when var 0 is positive, guarded delta (6, 7 | 0 -> 8) + (8 -> 7) subtracts x7 from x6!
    // Plus var 9 accumulates x7 every time (8 -> 7, 9)!
    // So every 5 steps: x6 decreases by x7, x9 increases by x7; phase repeats with exact period P = 5!
    let ops_p5 = vec![
        op(&[6, 7], &[0], &[8]),
        op(&[8], &[], &[7, 9]),
        op(&[4], &[], &[5]),
        op(&[3], &[], &[4]),
        op(&[2], &[], &[3]),
        op(&[1], &[], &[2]),
        op(&[0], &[], &[1]),
        op(&[5], &[], &[0]),
    ];
    let ir_p5 = region_from_flat_ops(ops_p5.clone(), 10);
    let init_p5 = nats(&[1, 0, 0, 0, 0, 0, 100, 3, 0, 0]);
    for t in [1u64, 5, 10, 37, 120, 180] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(6), Some(7), Some(9)] {
            let fast = eval_l0_collaborative(&ops_p5, 10, &init_p5, &tn, sv, &bgt, true).unwrap();
            let lit = eval_region_literal(&ir_p5, &init_p5, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("p5 t={t} sv={sv:?}"));
        }
    }

    // Huge T = 2^96 + 17 on period-5 block!
    // Start with x6 = 3 * 10^15, x7 = 3 => x6 hits 0 at step 1 + 5 * (10^15 - 1)!
    let init_p5_big = nats(&[1, 0, 0, 0, 0, 0, 3_000_000_000_000_000, 3, 0, 0]);
    let t_2p96 = Nat::from_u64(2)
        .pow_u64_budget(96, &ub)
        .unwrap()
        .add_u64(17);
    let plan_p5 = compile_periodic_block_plan(&ops_p5, 10);
    let res_stop = try_eval_periodic_block(
        &ops_p5,
        &init_p5_big,
        &t_2p96,
        Some(6),
        &bgt,
        true,
        &plan_p5,
    )
    .unwrap()
    .expect("period-5 block must certify and jump");
    let expected_hit = Nat::from_u64(1 + 5 * (1_000_000_000_000_000 - 1));
    assert!(res_stop.terminated);
    assert_eq!(res_stop.first_zero, StopResult::Found(expected_hit));
    assert_eq!(res_stop.values[6], Nat::ZERO);
    assert_eq!(res_stop.values[9], Nat::from_u64(3_000_000_000_000_000));

    // Also test StopResult::Never on x7 (never zero) at T = 2^96 + 17 with x6 = 2^100!
    let big_x6 = Nat::from_u64(2).pow_u64_budget(100, &ub).unwrap();
    let init_p5_never = vec![
        Nat::ONE,
        Nat::ZERO,
        Nat::ZERO,
        Nat::ZERO,
        Nat::ZERO,
        Nat::ZERO,
        big_x6.clone(),
        Nat::from_u64(3),
        Nat::ZERO,
        Nat::ZERO,
    ];
    let res_never =
        eval_l0_collaborative(&ops_p5, 10, &init_p5_never, &t_2p96, Some(7), &bgt, true).unwrap();
    assert!(!res_never.terminated);
    // In 2^96 + 17 steps: ticks 1, 6, 11, ... => floor((2^96 + 17 - 1) / 5) + 1 = floor((2^96 + 16)/5) + 1 fires!
    let fires = t_2p96
        .sub_u64_checked(1)
        .unwrap()
        .div_rem_u64(5)
        .0
        .add_u64(1);
    assert_eq!(res_never.values[9], fires.mul_ref(&Nat::from_u64(3)));
    assert_eq!(
        res_never.values[6],
        big_x6.sub_checked(&res_never.values[9]).unwrap()
    );

    // 2. Exact state-cycle of period 7 with live delta (conserved exchange):
    // 7-token rotation 0..6 (with tmp 7) + conserved delta (8, 9 | 0 -> 10), (10 -> 8, 9)!
    let ops_c7 = vec![
        op(&[8, 9], &[0], &[10]),
        op(&[10], &[], &[8, 9]),
        op(&[6], &[], &[7]),
        op(&[5], &[], &[6]),
        op(&[4], &[], &[5]),
        op(&[3], &[], &[4]),
        op(&[2], &[], &[3]),
        op(&[1], &[], &[2]),
        op(&[0], &[], &[1]),
        op(&[7], &[], &[0]),
    ];
    let init_c7 = nats(&[1, 0, 0, 0, 0, 0, 0, 0, 5, 9, 0]);
    let res_c7 =
        eval_l0_collaborative(&ops_c7, 11, &init_c7, &t_2p96, Some(8), &bgt, true).unwrap();
    assert!(!res_c7.terminated);
    assert_eq!(res_c7.first_zero, StopResult::Never);
    let pos = t_2p96.div_rem_u64(7).1 as usize;
    assert_eq!(res_c7.values[pos], Nat::ONE);
    assert_eq!(res_c7.values[8], Nat::from_u64(5));
}

#[test]
fn wave18_core_outer_d0_quotient_disjoint_and_downstream() {
    let bgt = BitBudget::default();

    // Coupled delta core {0, 1, 2} sharing read-only constant guard `3` with independent outer D0 {4, 5, 6}!
    // Core: (0, 1 | 3 -> 2), (2 -> 0)  [subtracts min(x0, x1) from x1 while keeping x0]
    // Outer D0: (4 | 3 -> 5), (5 -> 6), (6 -> 4) [3-cycle]
    let ops = vec![
        op(&[0, 1], &[3], &[2]),
        op(&[2], &[], &[0]),
        op(&[4], &[3], &[5]),
        op(&[5], &[], &[6]),
        op(&[6], &[], &[4]),
    ];
    let q = analyze_core_outer_quotient(&ops, 7);
    assert!(q.has_outer_d0);
    assert!(q.outer_d0_independent);
    assert_eq!(q.disjoint_components.len(), 2);
    assert!(is_outer_d0_quotient_covered(&ops, 7));

    let ir = region_from_flat_ops(ops.clone(), 7);
    let init = nats(&[3, 25, 0, 1, 7, 0, 0]);
    for t in [1u64, 5, 9, 10, 40] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(0), Some(1), Some(3), Some(4), Some(5)] {
            let fast = eval_l0_collaborative(&ops, 7, &init, &tn, sv, &bgt, true).unwrap();
            let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("quot_disj t={t} sv={sv:?}"));
        }
    }

    // Guard = 0 -> both components become no-ops -> Never at T = 10^12
    let init_g0 = nats(&[3, 25, 0, 0, 7, 0, 0]);
    let res_g0 = eval_l0_collaborative(
        &ops,
        7,
        &init_g0,
        &Nat::from_u64(1_000_000_000_000),
        Some(1),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(res_g0.first_zero, StopResult::Never);
    assert_eq!(res_g0.values, init_g0);
}

#[test]
fn wave18_real_general_l0_low_32b_64b_parity_and_large_horizon() {
    let mut pool = Pool::default();
    let bgt = BitBudget::default();

    // Representative PIDs from:
    // - 1..1M GradedKerFacePureD0 & CoveredL0 (previously GeneralL0)
    // - The 7 remaining low GeneralL0 PIDs in 1..1M
    // - 32-bit (2^32..) and 64-bit (2^62..) frontier PIDs (including OuterD0QuotientL0)
    let pids: &[u64] = &[
        260_084,
        271_748,
        328_255,
        365_299,
        400_376,
        460_430,
        481_621,
        506_972,
        518_858,
        575_041,
        612_187,
        754_123,
        761_665,
        785_203,
        823_844,
        // Remaining 7 in 1..1M:
        656_899,
        660_878,
        680_335,
        684_206,
        691_999,
        971_935,
        983_156,
        // 32-bit tail:
        4_294_968_667,
        4_294_968_877,
        4_294_969_154,
        4_294_969_483,
        4_294_998_355,
        // 64-bit tail:
        4_611_686_018_427_388_242,
        4_611_686_018_427_388_549,
        4_611_686_018_427_388_620,
        4_611_686_018_427_388_746,
        4_611_686_018_427_389_574,
    ];

    for &pid in pids {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let ops = ir.flat_ops().unwrap();
        let in_a: Vec<Nat> = (0..w).map(|i| Nat::from_u64(7 + 5 * i as u64)).collect();
        let in_b: Vec<Nat> = (0..w)
            .map(|i| Nat::from_u64(if i % 2 == 0 { 41 } else { 9 }))
            .collect();

        for (tag, init) in [("a", &in_a), ("b", &in_b)] {
            for t in [1u64, 2, 7, 19, 55] {
                let tn = Nat::from_u64(t);
                for sv in [None, Some(0), Some(w - 1)] {
                    let fast = eval_l0_collaborative(ops, w, init, &tn, sv, &bgt, true).unwrap();
                    let lit = eval_region_literal(&ir, init, &tn, sv, &bgt).unwrap();
                    assert_eval_parity(
                        &fast,
                        &lit,
                        &tn,
                        &format!("pid={pid} {tag} t={t} sv={sv:?}"),
                    );
                }
            }
        }
    }

    // Verify large-T (10^6 and 2^96) exactness without panic on graded & conserved PIDs
    let t_2p96 = Nat::from_u64(2)
        .pow_u64_budget(96, &BitBudget::unbounded())
        .unwrap();
    for &pid in &[
        460_430u64, 481_621, 506_972, 660_878, 680_335, 754_123, 761_665,
    ] {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let init: Vec<Nat> = (0..w).map(|i| Nat::from_u64(10 + 3 * i as u64)).collect();
        let res = pool.evaluate(&ir, &init, &t_2p96, Some(0)).unwrap();
        assert_eq!(res.values.len(), w);
    }

    // Verify census classification on exact witnesses & L0 frontier reporting
    let ir_481 =
        lower_tree(&decode(&Nat::from_u64(481_621), &Limits::l0(), None).unwrap()).unwrap();
    assert_eq!(
        classify_region_engine(&ir_481),
        EngineClass::GradedKerFaceL0
    );
    let ir_q = lower_tree(
        &decode(
            &Nat::from_u64(4_611_686_018_427_388_746),
            &Limits::l0(),
            None,
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        classify_region_engine(&ir_q),
        EngineClass::OuterD0QuotientL0
    );

    let rep = run_census(&Nat::from_u64(4_294_968_600), 1_000, &Limits::l0(), 4);
    assert_eq!(rep.total_decoded, 1_000);
    let frontier_sum: u64 = rep.l0_frontier.iter().map(|s| s.count).sum();
    let cls_frontier_sum: u64 = rep
        .classes
        .iter()
        .filter(|c| {
            matches!(
                c.class,
                EngineClass::GradedKerFaceL0
                    | EngineClass::OuterD0QuotientL0
                    | EngineClass::GeneralL0
            )
        })
        .map(|c| c.count)
        .sum();
    assert_eq!(frontier_sum, cls_frontier_sum);
    assert!(frontier_sum > 0);
}
