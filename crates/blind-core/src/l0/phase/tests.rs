use super::*;
use crate::literal::eval_region_literal;
use blind_ir::region_from_flat_ops;

fn check_parity(
    ops: &[CompactOp],
    width: usize,
    initial: &[u64],
    steps: u64,
    stop_var: Option<usize>,
) {
    let budget = BitBudget::default();
    let init: Vec<Nat> = initial.iter().map(|&v| Nat::from_u64(v)).collect();
    let region = region_from_flat_ops(ops.to_vec(), width);
    let lit =
        eval_region_literal(&region, &init, &Nat::from_u64(steps), stop_var, &budget).unwrap();
    for enable_dyn in [false, true] {
        let fast = eval_l0_collaborative(
            ops,
            width,
            &init,
            &Nat::from_u64(steps),
            stop_var,
            &budget,
            enable_dyn,
        )
        .unwrap();
        assert_eq!(fast.values, lit.values, "values mismatch dyn={enable_dyn}");
        assert_eq!(fast.steps, lit.steps, "steps mismatch dyn={enable_dyn}");
        assert_eq!(
            fast.terminated, lit.terminated,
            "terminated mismatch dyn={enable_dyn}"
        );
        if lit.terminated {
            assert_eq!(fast.first_zero, lit.first_zero);
        }
    }
}

#[test]
fn dormant_d0_wakes_delta_then_returns_to_d0_cycle() {
    let ops = vec![
        CompactOp::from_slices(&[2, 4], &[], &[5]),
        CompactOp::from_slices(&[2], &[], &[3]),
        CompactOp::from_slices(&[1], &[], &[2]),
        CompactOp::from_slices(&[0], &[], &[1]),
        CompactOp::from_slices(&[6], &[], &[8]),
        CompactOp::from_slices(&[7], &[], &[6]),
        CompactOp::from_slices(&[8], &[], &[7]),
    ];
    check_parity(&ops, 9, &[5, 0, 0, 0, 10, 0, 1, 0, 0], 40, None);
    check_parity(&ops, 9, &[5, 0, 0, 0, 10, 0, 1, 0, 0], 40, Some(6));
    check_parity(&ops, 9, &[5, 0, 0, 0, 10, 0, 1, 0, 0], 40, Some(2));
    let init: Vec<Nat> = [5, 0, 0, 0, 10, 0, 1, 0, 0]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let res = eval_l0_collaborative(
        &ops,
        9,
        &init,
        &Nat::from_u64(10_000_000),
        Some(4),
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert!(!res.terminated && res.first_zero == StopResult::Never);
    assert_eq!(res.values[4], Nat::from_u64(5));
    assert_eq!(res.values[5], Nat::from_u64(5));
}

#[test]
fn intrapass_d0_wakes_delta_immediately() {
    let ops = vec![
        CompactOp::from_slices(&[0], &[], &[1]),
        CompactOp::from_slices(&[1, 2], &[], &[3]),
    ];
    check_parity(&ops, 4, &[5, 0, 12, 0], 5, None);
    check_parity(&ops, 4, &[5, 0, 12, 0], 5, Some(2));
    check_parity(&ops, 4, &[5, 0, 12, 0], 5, Some(0));
}

#[test]
fn general_l0_quadratic_induction_t1e6_and_handoff_to_d0() {
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[5]),
        CompactOp::from_slices(&[5], &[], &[1]),
        CompactOp::from_slices(&[2], &[], &[1, 4]),
        CompactOp::from_slices(&[4], &[], &[2]),
        CompactOp::from_slices(&[6, 7], &[], &[6, 7]),
    ];
    let init: Vec<Nat> = [500_000_500_000u64, 1, 1, 0, 0, 0, 1, 1]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let res = eval_l0_collaborative(
        &ops,
        8,
        &init,
        &Nat::from_u64(1_000_000),
        None,
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert_eq!(
        (&res.values[0], &res.values[1]),
        (&Nat::ZERO, &Nat::from_u64(1_000_001))
    );
}

#[test]
fn active_burst_returns_to_d0_cycle_when_delta_exhausts() {
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[1]),
        CompactOp::from_slices(&[0], &[], &[6]),
        CompactOp::from_slices(&[6], &[], &[0]),
        CompactOp::from_slices(&[1], &[], &[7]),
        CompactOp::from_slices(&[7], &[], &[1]),
        CompactOp::from_slices(&[3], &[], &[5]),
        CompactOp::from_slices(&[4], &[], &[3]),
        CompactOp::from_slices(&[5], &[], &[4]),
    ];
    assert_eq!(classify_l0_topology(&ops, 8), L0Topology::GeneralL0);
    check_parity(&ops, 8, &[20, 1, 0, 9, 0, 0, 0, 0], 100, None);
    check_parity(&ops, 8, &[20, 1, 0, 9, 0, 0, 0, 0], 100, Some(3));
    check_parity(&ops, 8, &[20, 1, 0, 9, 0, 0, 0, 0], 100, Some(0));
    let init: Vec<Nat> = [20u64, 1, 0, 9, 0, 0, 0, 0]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let res = eval_l0_collaborative(
        &ops,
        8,
        &init,
        &Nat::from_u64(10_000_000),
        Some(1),
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert!(!res.terminated && res.first_zero == StopResult::Never);
    assert_eq!(
        (&res.values[0], &res.values[1]),
        (&Nat::ZERO, &Nat::from_u64(1))
    );
}

#[test]
fn dormant_d0_wakes_resource_loop_and_matches_literal() {
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[6]),
        CompactOp::from_slices(&[6], &[], &[1]),
        CompactOp::from_slices(&[2], &[], &[1]),
        CompactOp::from_slices(&[3], &[], &[2]),
        CompactOp::from_slices(&[4], &[], &[3]),
        CompactOp::from_slices(&[5], &[], &[4]),
    ];
    assert!(matches!(
        classify_l0_topology(&ops, 7),
        L0Topology::ResourceLoop { .. }
    ));
    check_parity(&ops, 7, &[50, 0, 0, 0, 0, 3, 0], 40, None);
    check_parity(&ops, 7, &[50, 0, 0, 0, 0, 3, 0], 40, Some(0));
}

#[test]
fn dead_op_pruning_to_empty_proves_never() {
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[3], &[0]),
    ];
    let init = vec![Nat::from_u64(5), Nat::ZERO, Nat::ZERO, Nat::ZERO];
    let res = eval_l0_collaborative(
        &ops,
        4,
        &init,
        &Nat::from_u64(1_000_000_000),
        Some(0),
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert!(
        !res.terminated
            && res.steps == Nat::from_u64(1_000_000_000)
            && res.first_zero == StopResult::Never
    );
    assert_eq!(res.values, init);
}

#[test]
fn l0_corpus_pids_match_literal_oracle() {
    use blind_codec::{decode, Limits};
    use blind_ir::lower_tree;
    let mut pids: Vec<u64> = (1u64..=120).collect();
    pids.extend([1771u64, 1879, 2402, 2420]);
    for pid in pids {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        if let Some(ops) = ir.flat_ops() {
            let init: Vec<u64> = (0..ir.width).map(|i| (i as u64) + 2).collect();
            check_parity(ops, ir.width, &init, 35, None);
            check_parity(ops, ir.width, &init, 35, Some(0));
        }
    }
}

#[test]
fn tiny_horizon_and_period2_general_l0_collaborative() {
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[0]),
    ];
    check_parity(&ops, 3, &[5, 3, 0], 5, None);
    check_parity(&ops, 3, &[5, 3, 0], 5, Some(1));
    check_parity(&ops, 3, &[5, 3, 0], 8, Some(1));
    let p2_ops = vec![
        CompactOp::from_slices(&[0], &[], &[2]),
        CompactOp::from_slices(&[1], &[], &[0]),
        CompactOp::from_slices(&[2], &[], &[1]),
        CompactOp::from_slices(&[3, 0], &[], &[4]),
        CompactOp::from_slices(&[4], &[], &[0]),
        CompactOp::from_slices(&[6], &[], &[1, 7]),
        CompactOp::from_slices(&[7], &[], &[6]),
    ];
    check_parity(&p2_ops, 8, &[1, 10, 0, 200, 0, 0, 1, 0], 40, Some(3));
    let init: Vec<Nat> = [1u64, 2, 0, 500_000, 0, 0, 1, 0]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let res = eval_l0_collaborative(
        &p2_ops,
        8,
        &init,
        &Nat::from_u64(1_000_000),
        Some(3),
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert!(res.terminated && res.values[3].is_zero());
}

#[test]
fn trigger_conjunctions_dnf_matches_any_delta_exhaustive() {
    let ops_ok = vec![
        CompactOp::from_slices(&[0], &[1], &[2]),
        CompactOp::from_slices(&[2, 3], &[], &[4]),
    ];
    let trig = try_extract_trigger_conjunctions(&ops_ok, 5).unwrap();
    assert_eq!(trig.len(), 2);
    for m in 0u64..32 {
        assert_eq!(
            trig.iter().any(|&req| (m & req) == req),
            any_delta_can_fire_in_pass(&ops_ok, 5, &MaskKey::from_u64(m)),
            "mask={m:#b}"
        );
    }
    let ops_poison = vec![
        CompactOp::from_slices(&[0], &[1], &[2]),
        CompactOp::from_slices(&[0, 2], &[], &[3]),
    ];
    assert!(try_extract_trigger_conjunctions(&ops_poison, 4).is_none());
}

#[test]
fn census_general_l0_samples_parity_and_t1e12() {
    use blind_codec::{decode, Limits};
    use blind_ir::lower_tree;
    let (budget, t_huge) = (BitBudget::default(), Nat::from_u64(1_000_000_000_000));
    for pid in [
        154_142u64,
        155_324,
        161_918,
        4_294_868_372,
        18_446_744_073_709_451_623,
    ] {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        let (ops, w) = (ir.flat_ops().unwrap(), ir.width);
        let init_a: Vec<u64> = (0..w).map(|i| (i as u64) + 3).collect();
        let init_b: Vec<u64> = (0..w).map(|i| ((w - i) as u64) * 5 + 1).collect();
        let mut init_c = vec![0u64; w];
        init_c[0] = 17;
        if w > 1 {
            init_c[1] = 9;
        }
        if w > 3 {
            init_c[3] = 4;
        }
        for init in [&init_a, &init_b, &init_c] {
            for steps in [1u64, 2, 8, 9, 15, 30] {
                for sv in [None, Some(0), Some(w - 1)] {
                    check_parity(ops, w, init, steps, sv);
                }
            }
            let init_nat: Vec<Nat> = init.iter().map(|&v| Nat::from_u64(v)).collect();
            for sv in [None, Some(0), Some(w - 1)] {
                for dyn_en in [false, true] {
                    let res =
                        eval_l0_collaborative(ops, w, &init_nat, &t_huge, sv, &budget, dyn_en)
                            .unwrap();
                    assert_eq!(res.values.len(), w);
                    if res.terminated {
                        assert!(res.values[sv.unwrap()].is_zero());
                    }
                }
            }
        }
    }
}
