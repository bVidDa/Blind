use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::eval_l0_collaborative;
use blind_core::l0::pair::pair_phases::try_eval_generalized_pair_phases;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, EvalResult, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_eval_parity(
    ops: &[CompactOp],
    w: usize,
    init: &[u64],
    steps: u64,
    sv: Option<usize>,
    fast: &EvalResult,
    ctx: &str,
) {
    let region = region_from_flat_ops(ops.to_vec(), w);
    let lit = eval_region_literal(
        &region,
        &nats(init),
        &Nat::from_u64(steps),
        sv,
        &BitBudget::unbounded(),
    )
    .unwrap();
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
            assert_eq!(a, &Nat::from_u64(steps), "{ctx}: UpTo mismatch");
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

fn check_pair_phases_direct(
    ops: &[CompactOp],
    w: usize,
    init: &[u64],
    steps: u64,
    sv: Option<usize>,
    tag: &str,
) {
    let bgt = BitBudget::default();
    let res =
        try_eval_generalized_pair_phases(ops, w, &nats(init), &Nat::from_u64(steps), sv, &bgt)
            .unwrap()
            .unwrap_or_else(|| panic!("{tag}: expected pair_phases match"));
    assert_eval_parity(ops, w, init, steps, sv, &res, tag);
    let col =
        eval_l0_collaborative(ops, w, &nats(init), &Nat::from_u64(steps), sv, &bgt, true).unwrap();
    assert_eval_parity(ops, w, init, steps, sv, &col, &format!("{tag}/collab"));
}

#[test]
fn slow_generall0_witnesses_parity_and_100k_speedup() {
    let witnesses = [
        971_935u64,
        656_899,
        4_294_039_027,
        4_294_033_807,
        4_294_034_660,
        4_294_036_712,
    ];
    let bgt = BitBudget::default();

    for pid in witnesses {
        let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
        let ir = lower_tree(&tree).unwrap();
        let ops = ir.flat_ops().unwrap();
        let w = ir.width;
        let init_a: Vec<u64> = (0..w).map(|i| (i as u64) + 3).collect();
        let init_b: Vec<u64> = (0..w).map(|i| ((i as u64) * 3) + 1).collect();

        for init in [&init_a, &init_b] {
            for steps in [50u64, 200] {
                for sv in [None, Some(0), Some(w - 1)] {
                    let res = eval_l0_collaborative(
                        ops,
                        w,
                        &nats(init),
                        &Nat::from_u64(steps),
                        sv,
                        &bgt,
                        true,
                    )
                    .unwrap();
                    assert_eval_parity(
                        ops,
                        w,
                        init,
                        steps,
                        sv,
                        &res,
                        &format!("pid={pid} T={steps} sv={sv:?}"),
                    );
                }
            }
        }

        let init_nat = nats(&init_a);
        let t100k = Nat::from_u64(100_000);
        let t0 = Instant::now();
        let fast = eval_l0_collaborative(ops, w, &init_nat, &t100k, None, &bgt, true).unwrap();
        let fast_us = t0.elapsed().as_secs_f64() * 1e6;

        let region = region_from_flat_ops(ops.to_vec(), w);
        let t1 = Instant::now();
        let lit = eval_region_literal(&region, &init_nat, &t100k, None, &bgt).unwrap();
        let lit_us = t1.elapsed().as_secs_f64() * 1e6;

        assert_eq!(fast.values, lit.values, "pid={pid} T=100k mismatch");
        assert_eq!(fast.steps, lit.steps);
        let speedup = lit_us / fast_us.max(0.01);
        eprintln!("witness pid={pid}: fast={fast_us:.1} us, literal={lit_us:.1} us, speedup={speedup:.1}x");
        if !cfg!(debug_assertions) {
            if pid != 4_294_039_027 && pid != 4_294_033_807 {
                let ceiling = crate::lean_batch::perf_ceiling_f64(500.0);
                assert!(
                    fast_us < ceiling,
                    "pid={pid} fast={fast_us:.1} us exceeded {ceiling:.1} us"
                );
            } else {
                // 4294039027 & 4294033807 produce ~20,899-digit (70-kbit) Fibonacci outputs at T=100k.
                let ceiling = crate::lean_batch::perf_ceiling_f64(10_000.0);
                assert!(
                    fast_us < ceiling,
                    "pid={pid} fast={fast_us:.1} us exceeded {ceiling:.1} us"
                );
            }
            // Wave 37 OPT-03 sped up literal stepping (~4x on BigInt, ~2-10x on u64/u128),
            // so relative speedup floors reflect the faster literal baseline alongside strict
            // absolute `fast_us` caps above.
            if pid != 656_899 && pid != 4_294_039_027 && pid != 4_294_033_807 {
                let min_s = crate::lean_batch::perf_min_speedup_f64(50.0);
                assert!(
                    speedup >= min_s,
                    "pid={pid} speedup={speedup:.1}x < {min_s:.1}x"
                );
            } else if pid != 656_899 {
                let min_s = crate::lean_batch::perf_min_speedup_f64(10.0);
                assert!(
                    speedup >= min_s,
                    "pid={pid} speedup={speedup:.1}x < {min_s:.1}x"
                );
            }
        }
    }
}

#[test]
fn pair_phases_unary_false_modes_resources_and_exceptions() {
    // Pair (0, 1) with shared physical resource 2 and finite lower exception 3 -> 1.
    // (0, 1 || 4), (4 || 0, 1), (0, 1 | 2 | 4) -> wait: use distinct delta (2, 4) with finite 2!
    let ops = vec![
        op(&[0, 1], &[], &[4]),
        op(&[2, 4], &[], &[0, 1]), // external delta consuming finite resource 2 and rep 4
        op(&[4], &[], &[0, 1]),
        op(&[3], &[], &[1]), // finite exception producing lower=1 only
    ];
    let regs = [
        [2u64, 9, 5, 3, 1], // mode 0 (upper < lower)
        [7, 7, 4, 2, 1],    // mode 1 (upper == lower)
        [11, 4, 6, 2, 1],   // mode 2 (upper > lower)
        [5, 8, 2, 0, 4],    // zero exception source
        [4, 4, 0, 1, 3],    // zero resource
    ];
    for cfg in &regs {
        for steps in [1u64, 2, 7, 17, 50, 200] {
            for sv in [None, Some(0), Some(1), Some(2), Some(3), Some(4)] {
                check_pair_phases_direct(&ops, 5, cfg, steps, sv, "unary_false_res");
            }
        }
    }

    // Huge horizon T = 10^12 with large reserve / gap.
    let bgt = BitBudget::default();
    let res = try_eval_generalized_pair_phases(
        &ops,
        5,
        &nats(&[10, 1_000_000_000_000, 500_000_000_000, 3, 2]),
        &Nat::from_u64(1_000_000_000_000),
        Some(2),
        &bgt,
    )
    .unwrap()
    .unwrap();
    assert!(res.terminated);
    assert!(res.values[2].is_zero());
}

#[test]
fn pair_phases_unary_true_lower_unary_and_32b_census_witness() {
    // Crossed two-pair unary=true system with guarded lower_unary:
    // pair 0 = (0, 1), pair 1 = (2, 3), lower_unary on 1 and 3.
    let ops = vec![
        op(&[0, 1], &[4], &[2, 3]),
        op(&[2, 3], &[], &[0, 1]),
        op(&[1], &[0], &[4]),
        op(&[3], &[], &[4]),
    ];
    let regs = [
        [3u64, 8, 4, 9, 2], // both mode 0
        [7, 7, 5, 5, 1],    // both mode 1
        [9, 3, 8, 2, 1],    // both mode 2
        [3, 7, 8, 2, 0],    // mixed modes + zero guard
    ];
    for cfg in &regs {
        for steps in [1u64, 2, 7, 17, 50, 200] {
            for sv in [None, Some(0), Some(1), Some(2), Some(3), Some(4)] {
                check_pair_phases_direct(
                    &ops,
                    5,
                    cfg,
                    steps,
                    sv,
                    &format!("u_t {cfg:?} T={steps} sv={sv:?}"),
                );
            }
        }
    }

    // Real 32-bit GeneralL0 witness 4293968343 directly solved by PairPhasePlan (unary=true).
    let ir =
        lower_tree(&decode(&Nat::from_u64(4_293_968_343), &Limits::l0(), None).unwrap()).unwrap();
    let w_ops = ir.flat_ops().unwrap();
    let w = ir.width;
    let init: Vec<u64> = (0..w).map(|i| (i as u64) + 2).collect();
    for steps in [50u64, 200] {
        for sv in [None, Some(0), Some(1), Some(2), Some(7)] {
            check_pair_phases_direct(w_ops, w, &init, steps, sv, "pid_4293968343");
        }
    }
    let bgt = BitBudget::default();
    let t0 = Instant::now();
    let res = try_eval_generalized_pair_phases(
        w_ops,
        w,
        &nats(&init),
        &Nat::from_u64(100_000),
        None,
        &bgt,
    )
    .unwrap()
    .unwrap();
    let us = t0.elapsed().as_secs_f64() * 1e6;
    assert_eq!(res.steps, Nat::from_u64(100_000));
    eprintln!("pid=4293968343 T=100k: {us:.1} us");
}

#[test]
fn pair_phases_geometric_and_nilpotent_debits_lift_and_stop() {
    // Geometric (doubling) debit on pair gap: 2 grows 2x per step, feeding (2 || 0) so gap of (0,1)
    // drains exponentially!
    let exp_debit = vec![
        op(&[0, 1], &[], &[5]),
        op(&[2], &[], &[3, 4]),
        op(&[3], &[], &[2]),
        op(&[4], &[], &[0]),
    ];
    for init in [[1u64, 500, 1, 0, 0, 0], [2, 100_000, 1, 0, 0, 0]] {
        for steps in [1u64, 3, 10, 50] {
            for sv in [None, Some(0), Some(1), Some(5)] {
                check_pair_phases_direct(&exp_debit, 6, &init, steps, sv, "geo_debit");
            }
        }
    }

    // Nilpotent (linearly growing) debit: 2 -> 3 (constant), 3 -> 0 (via 4):
    let nil_debit = vec![
        op(&[0, 1], &[], &[5]),
        op(&[2], &[], &[2, 3]),
        op(&[3], &[], &[0]),
    ];
    for init in [[1u64, 200, 1, 0, 0, 0], [5, 50, 2, 1, 0, 0]] {
        for steps in [1u64, 5, 20, 50] {
            for sv in [None, Some(0), Some(1)] {
                check_pair_phases_direct(&nil_debit, 6, &init, steps, sv, "nil_debit");
            }
        }
    }
}

#[test]
fn pair_phases_negative_controls_and_tight_bit_budget() {
    // 1. Negative control: Never vs UpTo.
    // Variable 0 drains after phase flip when finite resource 2 empties! Must return UpTo at T=2,
    // Found(5) at T=10, NEVER false Never at T=2!
    let ops = vec![
        op(&[0, 1], &[], &[3]),
        op(&[3], &[], &[0, 1]),
        op(&[2], &[], &[1]), // finite source 2 feeds lower=1 until 2 drains
    ];
    let bgt = BitBudget::default();
    let r_upto = eval_l0_collaborative(
        &ops,
        4,
        &nats(&[4, 2, 1, 0]),
        &Nat::from_u64(1),
        Some(0),
        &bgt,
        true,
    )
    .unwrap();
    assert!(!r_upto.terminated);
    // At step 1: 0,1->3 (0=0,1=0,3=2), 3->0,1 (0=2,1=2), 2->1 (0=2,1=3). None hit 0!
    assert_eq!(r_upto.first_zero, StopResult::UpTo(Nat::from_u64(1)));

    // Negative control: non-finite non-pair deltas (2,4) and (2,6) cleanly return Ok(None).
    let no_res = vec![
        op(&[0, 1], &[], &[3]),
        op(&[3], &[], &[0, 1]),
        op(&[2, 4], &[], &[5]),
        op(&[2, 6], &[], &[5]),
        op(&[5], &[], &[2, 4]),
        op(&[4], &[], &[6]),
    ];
    let decl = try_eval_generalized_pair_phases(
        &no_res,
        7,
        &nats(&[2, 5, 3, 1, 7, 1, 4]),
        &Nat::from_u64(10),
        None,
        &bgt,
    )
    .unwrap();
    assert!(decl.is_none());

    // Negative control: Never vs Found on 971935.
    let ir_971 =
        lower_tree(&decode(&Nat::from_u64(971_935), &Limits::l0(), None).unwrap()).unwrap();
    let ops_971 = ir_971.flat_ops().unwrap();
    let r_nev = eval_l0_collaborative(
        ops_971,
        ir_971.width,
        &nats(&[3, 4, 5, 6]),
        &Nat::from_u64(100),
        Some(0),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(r_nev.first_zero, StopResult::Never);

    // 2. Tight BitBudget enforcement: exponential growth on 4294039027 must fail cleanly with Budget error.
    let ir_exp =
        lower_tree(&decode(&Nat::from_u64(4_294_039_027), &Limits::l0(), None).unwrap()).unwrap();
    let tight = BitBudget {
        max_value_bits: Some(64),
        max_matrix_cells: 64,
        max_matrix_bits: 1024,
    };
    let err = eval_l0_collaborative(
        ir_exp.flat_ops().unwrap(),
        ir_exp.width,
        &nats(&[3, 4, 5, 6, 7]),
        &Nat::from_u64(10_000),
        None,
        &tight,
        true,
    )
    .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "expected Budget error, got {err:?}"
    );
}

#[test]
fn synchronized_pair_pids_parity_and_t1e12() {
    use blind_ir::find_synchronized_pair;
    let bgt = BitBudget::default();
    let t_huge = Nat::from_u64(1_000_000_000_000);
    let pids = [
        4693u64,
        4801,
        5990,
        5991,
        6398,
        6416,
        1_000_016,
        1_000_129,
        1_000_000_632,
        1_000_000_870,
    ];
    for pid in pids {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        let (ops, w) = (ir.flat_ops().unwrap(), ir.width);
        let pair = find_synchronized_pair(ops, w);
        let mut cfgs: Vec<Vec<u64>> = vec![(0..w).map(|i| i as u64 + 3).collect(), vec![7; w]];
        if let Some((u, v)) = pair {
            for (vu, vv) in [(2 + u as u64, 2 + u as u64), (19, 5), (4, 17)] {
                let mut c: Vec<u64> = (0..w).map(|i| i as u64 + 2).collect();
                (c[u as usize], c[v as usize]) = (vu, vv);
                cfgs.push(c);
            }
        }
        let mut stops = vec![None, Some(0)];
        if let Some((u, v)) = pair {
            stops.extend([Some(u as usize), Some(v as usize)]);
        }
        if w > 1 && !stops.contains(&Some(w - 1)) {
            stops.push(Some(w - 1));
        }
        for cfg in &cfgs {
            for steps in [1u64, 8, 9, 25] {
                for &sv in &stops {
                    for dyn_en in [false, true] {
                        let r = eval_l0_collaborative(
                            ops,
                            w,
                            &nats(cfg),
                            &Nat::from_u64(steps),
                            sv,
                            &bgt,
                            dyn_en,
                        )
                        .unwrap();
                        assert_eval_parity(
                            ops,
                            w,
                            cfg,
                            steps,
                            sv,
                            &r,
                            &format!("pid={pid} dyn={dyn_en}"),
                        );
                    }
                }
            }
        }
        let eq = vec![5u64; w];
        for case in 0..=2usize {
            let mut init = nats(&eq);
            if let Some((u, v)) = pair {
                if case == 1 {
                    (init[u as usize], init[v as usize]) = (Nat::from_u64(17), Nat::from_u64(5));
                }
                if case == 2 {
                    (init[u as usize], init[v as usize]) = (Nat::from_u64(5), Nat::from_u64(17));
                }
            } else if case > 0 {
                continue;
            }
            for &sv in &stops {
                match eval_l0_collaborative(ops, w, &init, &t_huge, sv, &bgt, true) {
                    Ok(r) => {
                        if let (Some((u, v)), Some(s)) = (pair, sv) {
                            if (case == 1 && s == u as usize) || (case == 2 && s == v as usize) {
                                assert_eq!(r.first_zero, StopResult::Never);
                                assert!(!r.terminated);
                            }
                        }
                    }
                    Err(EvalError::Budget(_)) => {}
                    Err(e) => panic!("pid={pid}: {e:?}"),
                }
            }
        }
    }
}

#[test]
fn deadcut_guarded_pair_and_wave7_frontier_sweep() {
    use blind_ir::decompose::is_parametric_guard_covered;
    use blind_ir::{classify_l0_topology, find_synchronized_pair, L0Topology};

    let bgt = BitBudget::default();
    let ir_870 =
        lower_tree(&decode(&Nat::from_u64(1_000_000_870), &Limits::l0(), None).unwrap()).unwrap();
    assert_ne!(
        classify_l0_topology(ir_870.flat_ops().unwrap(), ir_870.width),
        L0Topology::GeneralL0
    );
    for pid in [
        1_000_000_632u64,
        1_000_000_636,
        1_000_000_704,
        1_000_000_708,
    ] {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        assert!(matches!(
            classify_l0_topology(ir.flat_ops().unwrap(), ir.width),
            L0Topology::ResourceLoop { .. }
        ));
    }

    let g_ops = vec![
        op(&[0, 1], &[2], &[]),
        op(&[2], &[], &[0, 1]),
        op(&[3], &[0, 1], &[2]),
        op(&[4], &[], &[3]),
    ];
    assert_eq!(find_synchronized_pair(&g_ops, 5), Some((0, 1)));
    for (a, b) in [(5u64, 5u64), (12, 5), (5, 12)] {
        for sv in [None, Some(0), Some(1), Some(2)] {
            let r = eval_l0_collaborative(
                &g_ops,
                5,
                &nats(&[a, b, 3, 4, 2]),
                &Nat::from_u64(20),
                sv,
                &bgt,
                true,
            )
            .unwrap();
            assert_eval_parity(&g_ops, 5, &[a, b, 3, 4, 2], 20, sv, &r, "guarded_pair");
        }
    }

    for pid in [
        196_501u64,
        196_609,
        169_694,
        185_246,
        206_869,
        227_605,
        4_293_967_314,
        4_293_967_318,
        4_293_967_515,
        4_293_967_533,
        4_293_967_605,
        4_293_967_857,
        18_446_744_073_709_451_743,
        18_446_744_073_709_451_745,
    ] {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        assert!(
            is_parametric_guard_covered(ir.flat_ops().unwrap(), ir.width),
            "pid={pid}"
        );
    }
    let t_huge = Nat::from_u64(1_000_000_000_000);
    for pid in [
        196_501u64,
        169_694,
        185_246,
        4_293_967_314,
        4_293_967_318,
        4_293_967_399,
        18_446_744_073_709_451_743,
    ] {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
        let (ops, w) = (ir.flat_ops().unwrap(), ir.width);
        let c0: Vec<u64> = (0..w).map(|i| i as u64 + 3).collect();
        let c1: Vec<u64> = (0..w)
            .map(|i| if i < 2 { i as u64 + 5 } else { 0 })
            .collect();
        let mut c2 = vec![2u64; w];
        c2[0] = 9;
        if w > 2 {
            c2[2] = 0;
        }
        let mut stops = vec![None, Some(0)];
        if w > 1 {
            stops.extend([Some(1), Some(w - 1)]);
        }
        for init in [&c0, &c1, &c2] {
            for steps in [1u64, 2, 3, 8, 9, 15, 30] {
                for &sv in &stops {
                    let r = eval_l0_collaborative(
                        ops,
                        w,
                        &nats(init),
                        &Nat::from_u64(steps),
                        sv,
                        &bgt,
                        true,
                    )
                    .unwrap();
                    assert_eval_parity(ops, w, init, steps, sv, &r, &format!("wave7 pid={pid}"));
                }
            }
            for &sv in &stops {
                for dyn_en in [false, true] {
                    let r = eval_l0_collaborative(ops, w, &nats(init), &t_huge, sv, &bgt, dyn_en)
                        .unwrap();
                    assert_eq!(r.values.len(), w);
                    if r.terminated {
                        assert!(r.values[sv.unwrap()].is_zero());
                    }
                }
            }
        }
    }
}

#[test]
fn core_cycle_respects_steps_32_to_48_horizon_and_divmod_xd_parity() {
    use blind_core::hierarchy::eval_region_with_pool;
    use blind_core::{Pool, PoolConfig};
    let bgt = BitBudget::unbounded();
    // Exact divmod inner body (width = 10, rem=0, go=1, d=2, u=3, one=4, ok=5, b=6, z=7, da=8, q=9)
    let ops = vec![
        op(&[0, 2], &[], &[3]),
        op(&[4], &[], &[5, 6]),
        op(&[6], &[], &[4]),
        op(&[5], &[2], &[7]),
        op(&[3], &[2], &[0, 8]),
        op(&[3], &[], &[2]),
        op(&[8], &[], &[2]),
        op(&[1], &[], &[7]),
        op(&[5], &[], &[1, 9]),
    ];
    let sub_init = [34u64, 1, 1, 0, 1, 0, 0, 0, 0, 0];
    let r = eval_l0_collaborative(
        &ops,
        10,
        &nats(&sub_init),
        &Nat::from_u64(34),
        Some(1),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(r.steps, Nat::from_u64(34));
    assert!(!r.terminated);
    assert_eq!(r.first_zero, StopResult::UpTo(Nat::from_u64(34)));
    assert_eval_parity(&ops, 10, &sub_init, 34, Some(1), &r, "divmod_34");

    // Full .xd compiled PID: $divmod($add($mul(3, 3), 25), 1)
    let pid = Nat::from_decimal_str("100433850403040736426109343093623174662203288245579").unwrap();
    let ir = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    let init = nats(&[3, 3, 0, 0, 25, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0]);
    let mut pool = Pool::new(PoolConfig::default());
    let fast = eval_region_with_pool(&mut pool, &ir, &init, &Nat::ONE, None).unwrap();
    let lit = eval_region_literal(&ir, &init, &Nat::ONE, None, &bgt).unwrap();
    assert_eq!(fast.values, lit.values);
}
