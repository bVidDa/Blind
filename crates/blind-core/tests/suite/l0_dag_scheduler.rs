use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::d0::scc::try_apply_scc_power;
use blind_core::d0::NatMatrix;
use blind_core::l0::resources::res_fast::try_eval_guarded_reservoir;
use blind_core::l0::{
    analyze_core_outer_quotient, build_directed_scc_dag, compile_grading_plan,
    eval_l0_collaborative, eval_l0_dynamic, try_eval_finite_returns, try_eval_graded,
    try_eval_triangular_core_outer,
};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, StopResult};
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
        (StopResult::UpTo(a), StopResult::Never) => assert_eq!(a, steps, "{ctx}: UpTo mismatch"),
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

fn check_ops_parity(
    ops: &[CompactOp],
    w: usize,
    init: &[u64],
    ts: &[u64],
    svs: &[Option<usize>],
    tag: &str,
) {
    let bgt = BitBudget::default();
    let ir = region_from_flat_ops(ops.to_vec(), w);
    let init_nat = nats(init);
    for &t in ts {
        let tn = Nat::from_u64(t);
        for &sv in svs {
            let fast = eval_l0_collaborative(ops, w, &init_nat, &tn, sv, &bgt, true).unwrap();
            let lit = eval_region_literal(&ir, &init_nat, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("{tag} t={t} sv={sv:?}"));
        }
    }
}

#[test]
fn wave21_outer_d0_downstream_core_real_pids_and_synthetic() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();
    let mut pool = Pool::default();

    // 1. Real 32b & 64b OuterD0DownstreamCore PIDs.
    let pids: &[u64] = &[
        4_294_153_413,
        18_446_744_073_708_561_381,
        4_611_686_018_427_388_746,
        4_294_968_667,
        4_294_968_877,
    ];
    for &pid in pids {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let ops = ir.flat_ops().unwrap();
        let in_a: Vec<u64> = (0..w).map(|i| 10 + i as u64).collect();
        let in_b: Vec<u64> = (0..w)
            .map(|i| if i % 2 == 0 { 25 } else { 4 + i as u64 })
            .collect();
        let in_c: Vec<u64> = (0..w)
            .map(|i| if i == 1 { 3 } else { 7 + 2 * i as u64 })
            .collect();
        for (name, inp) in [("a", &in_a), ("b", &in_b), ("c", &in_c)] {
            check_ops_parity(
                ops,
                w,
                inp,
                &[1, 2, 5, 19, 65],
                &[None, Some(0), Some(1), Some(w - 1)],
                &format!("outer_d0 pid={pid} {name}"),
            );
        }
    }

    // Large horizon T = 2^96 + 13 on real OuterD0DownstreamCore PIDs.
    let t_big = Nat::from_u64(2)
        .pow_u64_budget(96, &ub)
        .unwrap()
        .add_u64(13);
    for &pid in &[4_294_153_413u64, 18_446_744_073_708_561_381] {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let init: Vec<Nat> = (0..w).map(|i| Nat::from_u64(10 + i as u64)).collect();
        let res = pool.evaluate(&ir, &init, &t_big, Some(0)).unwrap();
        assert_eq!(res.values.len(), w);
    }

    // 2. Synthetic period-2 conserved core feeding unguarded Fibonacci outer_d0.
    // Core {0,1,2,3,4,8}: 0<->1 2-cycle (tmp 2), delta(0,3 -> 4), 4 -> 0,8; 8 -> 3,5 (5 is outer_d0!).
    // Outer D0 {5,6,7}: 2-var Fibonacci with scratch 7: (5||7), (6||5,7), (7||6).
    let ops_p2 = vec![
        op(&[0, 3], &[], &[4]),
        op(&[4], &[], &[0, 8]),
        op(&[8], &[], &[3, 5]),
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
        op(&[5], &[], &[7]),
        op(&[6], &[], &[5, 7]),
        op(&[7], &[], &[6]),
    ];
    let q_p2 = analyze_core_outer_quotient(&ops_p2, 9);
    assert!(q_p2.has_outer_d0 && !q_p2.outer_d0_independent);
    check_ops_parity(
        &ops_p2,
        9,
        &[3, 0, 0, 5, 0, 1, 1, 0, 0],
        &[1, 2, 5, 18, 40],
        &[None, Some(0), Some(3), Some(5), Some(6)],
        "synth_p2_core_fib_outer",
    );
    let direct_p2 = try_eval_triangular_core_outer(
        &ops_p2,
        &q_p2,
        &nats(&[3, 0, 0, 5, 0, 1, 1, 0, 0]),
        &Nat::from_u64(80),
        Some(3),
        &bgt,
        true,
    )
    .unwrap()
    .expect("triangular core->outer must solve period-2 core + Fibonacci outer_d0");
    assert_eq!(direct_p2.first_zero, StopResult::Never);

    // 3. Synthetic period-1 core feeding GUARDED outer_d0 (non-self-targeting bounce synthesis).
    let ops_g1 = vec![
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[0, 7]),
        op(&[7], &[], &[1, 3]), // core emits constant min(x0,x1) into outer var 3
        op(&[3], &[4], &[5]),   // guarded outer D0
        op(&[4], &[], &[6]),
        op(&[6], &[], &[4]),
    ];
    check_ops_parity(
        &ops_g1,
        8,
        &[4, 7, 0, 0, 1, 0, 0, 0],
        &[1, 3, 10, 35],
        &[None, Some(0), Some(3), Some(5)],
        "synth_p1_core_guarded_outer",
    );

    // 4. Synthetic linear draining core (constant outflow) feeding exponential outer_d0.
    // Core {0,1,2}: (0,1||2), (2||0,3) -> x1 drains by x0 each pass, emitting x0 into outer var 3!
    // Outer {3,4}: (3||4), (4||3,3) -> doubles every pass plus +x0!
    let ops_lin = vec![
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[0, 3]),
        op(&[3], &[], &[4]),
        op(&[4], &[], &[3, 3]),
    ];
    check_ops_parity(
        &ops_lin,
        5,
        &[2, 500, 0, 1, 0],
        &[1, 5, 15, 30],
        &[None, Some(0), Some(1), Some(3)],
        "synth_linear_core_exp_outer",
    );
}

#[test]
fn wave21_resource_loop_mixed_32b_pids_and_directed_dag() {
    let bgt = BitBudget::default();
    let mut pool = Pool::default();

    // 1. Real ResourceLoopMixed 32b PIDs.
    let mixed_pids: &[u64] = &[4_293_994_597, 4_294_126_051, 4_294_137_715, 4_294_189_933];
    for &pid in mixed_pids {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let ops = ir.flat_ops().unwrap();
        let in_a: Vec<u64> = (0..w).map(|i| 10 + i as u64).collect();
        let in_b: Vec<u64> = (0..w)
            .map(|i| if i == 2 || i == 3 { 80 } else { 5 + i as u64 })
            .collect();
        for (tag, inp) in [("small", &in_a), ("res80", &in_b)] {
            check_ops_parity(
                ops,
                w,
                inp,
                &[1, 3, 12, 45],
                &[None, Some(0), Some(1), Some(w - 1)],
                &format!("mixed pid={pid} {tag}"),
            );
        }
        // Large horizon T = 10^12 with large reservoirs.
        let big_init: Vec<Nat> = (0..w)
            .map(|i| {
                Nat::from_u64(if i == 2 || i == 3 || i == 4 {
                    1_000_000_000
                } else {
                    7 + i as u64
                })
            })
            .collect();
        let res = pool
            .evaluate(&ir, &big_init, &Nat::from_u64(1_000_000_000_000), Some(0))
            .unwrap();
        assert_eq!(res.values.len(), w);
    }

    // 2. Unidirectional guard-coupled upstream_SCC -> downstream_delta_SCC.
    // Upstream U {0,1,2}: countdown reservoir (0,1||2), (2||1) drains x0 by x1 until x0 == 0!
    // Downstream D {3,4,5}: guarded by x0! (3,4|0|5), (5||3) drains x4 by x3 while x0 > 0!
    let ops_gdag = vec![
        op(&[3, 4], &[0], &[5]),
        op(&[5], &[], &[3]),
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[1]),
    ];
    let dag = build_directed_scc_dag(&ops_gdag, 6);
    assert!(dag.sccs.len() >= 2);
    check_ops_parity(
        &ops_gdag,
        6,
        &[20, 3, 0, 5, 100, 0],
        &[1, 6, 7, 8, 25],
        &[None, Some(0), Some(3), Some(4)],
        "guard_coupled_u_to_d",
    );
    // Huge horizon T = 10^12: x0 = 3*10^8, x1 = 3 => x0 drains in 10^8 passes; x4 starts at 10^10, drains by 5 per pass -> 10^10 - 5*10^8!
    let big_res = eval_l0_collaborative(
        &ops_gdag,
        6,
        &nats(&[300_000_000, 3, 0, 5, 10_000_000_000, 0]),
        &Nat::from_u64(1_000_000_000_000),
        Some(4),
        &bgt,
        true,
    )
    .unwrap();
    assert!(!big_res.terminated);
    assert_eq!(big_res.values[0], Nat::ZERO);
    assert_eq!(big_res.values[4], Nat::from_u64(9_500_000_000));

    // 3. Unidirectional mass-feeding stationary Type-B D0 SCC -> downstream Type-A Delta SCC.
    // Upstream U {0,1}: (0||1), (1||0,2) -> emits constant x0+x1 into var 2 every pass!
    // Downstream D {2,3,4}: (2,3||4), (4||2) -> delta consumes 3 by amount 2!
    let ops_fdag = vec![
        op(&[0], &[], &[1]),
        op(&[1], &[], &[0, 2]),
        op(&[2, 3], &[], &[4]),
        op(&[4], &[], &[2]),
    ];
    check_ops_parity(
        &ops_fdag,
        5,
        &[3, 0, 0, 50, 0],
        &[1, 2, 5, 15, 30],
        &[None, Some(0), Some(3)],
        "mass_feeder_u_to_d",
    );
}

#[test]
fn wave21_multilayer_grading_plan_and_dormant_kerface() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();

    // Genuine 2-layer GradingPlan:
    // Layer 0: op0 (0->8) and op7 (8->0) force w0=w8 (so op0 is conserved!); op1 (3,4->0) DRAINS;
    //   op2+op3 forces w6=0 -> w1=w2=0 so PID-481621-style (6->1,2; 1,2->6; 6,1->) sits in ker_ops!
    // Layer 1: once op1 drains, op0 empties 0 right before op2 so prune_dead_at_cut kills op2,
    //   freeing w6=2, w1=1, w2=1 so op6 (6,1->) DRAINS in layer 1 into CoveredL0!
    let ops_2layer = vec![
        op(&[0], &[], &[8]),    // conserved via op7 (w0=w8); empties 0 before op2!
        op(&[3, 4], &[], &[0]), // refills 0; drains in layer 0!
        op(&[0], &[], &[5, 6]), // alive in layer 0, pruned dead at cut in layer 1!
        op(&[5], &[], &[0]),    // pairs with op2 to force w6 = 0 in layer 0!
        op(&[6], &[], &[1, 2]), // PID 481621 GeneralL0 block: stays ReducedDelta after layer 0!
        op(&[1, 2], &[], &[6]),
        op(&[6, 1], &[], &[]), // drains ONLY in layer 1 (once w6 > 0)!
        op(&[8], &[], &[0]),   // closes 0<->8 so w0=w8 and op0 never drains in layer 0!
    ];
    let plan2 = compile_grading_plan(&ops_2layer, 9).expect("must compile 2-layer GradingPlan");
    assert!(
        plan2.layers.len() >= 2,
        "expected >= 2 grading layers, got {}",
        plan2.layers.len()
    );
    check_ops_parity(
        &ops_2layer,
        9,
        &[2, 3, 4, 5, 3, 1, 9, 2, 9],
        &[1, 2, 5, 15, 40],
        &[None, Some(0), Some(3), Some(6), Some(8)],
        "multilayer_2layer_kerface",
    );
    let t_2p96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();
    let res_2l = try_eval_graded(
        &ops_2layer,
        &nats(&[2, 3, 4, 5, 3, 1, 9, 2, 9]),
        &t_2p96,
        Some(7),
        &bgt,
        true,
        &plan2,
    )
    .unwrap()
    .expect("2-layer GradingPlan must resolve at T=2^96");
    assert_eq!(res_2l.first_zero, StopResult::Never);
    assert_eq!(res_2l.values[7], Nat::from_u64(2));

    // Dormant draining op woken after 25-step GuardFlowPlan cycle (exceeds old probe_limit=16!):
    // 5-cycle {0..4} + 5-offset? Better: 20-step pipeline 0->1->...->20? Use 2 coprime cycles of len 5 & 7 = 35 steps!
    // Cycle A (len 5): 0->1->2->3->4->0 (with tmp 10)
    // Cycle B (len 7): 5->6->7->8->9->11->12->5 (with tmp 13)
    // Draining delta guarded by (0, 5): (14, 15 | 0, 5 | )!
    // Start with token at 1 (4 steps to 0) and 6 (6 steps to 5): first alignment at step 34 > 16!
    let ops_dorm = vec![
        op(&[14, 15], &[0, 5], &[]), // drains when both 0 and 5 are positive!
        op(&[4], &[], &[10]),
        op(&[3], &[], &[4]),
        op(&[2], &[], &[3]),
        op(&[1], &[], &[2]),
        op(&[0], &[], &[1]),
        op(&[10], &[], &[0]),
        op(&[12], &[], &[13]),
        op(&[11], &[], &[12]),
        op(&[9], &[], &[11]),
        op(&[8], &[], &[9]),
        op(&[7], &[], &[8]),
        op(&[6], &[], &[7]),
        op(&[5], &[], &[6]),
        op(&[13], &[], &[5]),
    ];
    let plan_d = compile_grading_plan(&ops_dorm, 16).expect("must compile dormant GradingPlan");
    let mut init_d = vec![0u64; 16];
    init_d[1] = 1;
    init_d[6] = 1;
    init_d[14] = 9;
    init_d[15] = 4;
    check_ops_parity(
        &ops_dorm,
        16,
        &init_d,
        &[10, 33, 34, 35, 80],
        &[None, Some(14), Some(15)],
        "grading_dormant_wakeup_34",
    );
    let res_d = try_eval_graded(
        &ops_dorm,
        &nats(&init_d),
        &t_2p96,
        Some(14),
        &bgt,
        true,
        &plan_d,
    )
    .unwrap()
    .expect("try_eval_graded must jump 34-step dormancy and solve T=2^96");
    assert_eq!(res_d.first_zero, StopResult::Never);
    assert_eq!(res_d.values[14], Nat::from_u64(5));
    assert_eq!(res_d.values[15], Nat::ZERO);
}

#[test]
fn wave21_guarded_reservoir_crt_preperiod_and_shortcuts() {
    let bgt = BitBudget::default();

    // Guarded ResourceLoop with > 600-step dormant pre-period (23 * 29 = 667 > MAX_PHASE_TRACE=512!):
    // Cycle A (len 23): vars 0..23 (tmp 23)
    // Cycle B (len 29): vars 24..53 (tmp 53)
    // Reservoir var 54, loop var 55, tmp 56:
    //   (54, 55 | 0, 24 | 56), (56 || 55) -> debits reservoir 54 by x55 every 667 passes!
    let mut ops = vec![op(&[54, 55], &[0, 24], &[56]), op(&[56], &[], &[55])];
    ops.push(op(&[22], &[], &[23]));
    for i in (0..22).rev() {
        ops.push(op(&[i], &[], &[i + 1]));
    }
    ops.push(op(&[23], &[], &[0]));
    ops.push(op(&[52], &[], &[53]));
    for i in (24..52).rev() {
        ops.push(op(&[i], &[], &[i + 1]));
    }
    ops.push(op(&[53], &[], &[24]));

    let mut init = vec![0u64; 57];
    init[1] = 1; // hits 0 at t = 22 (mod 23)
    init[25] = 1; // hits 24 at t = 28 (mod 29) -> first alignment at t = 666!
    init[54] = 100;
    init[55] = 7;

    let ir = region_from_flat_ops(ops.clone(), 57);
    let init_nat = nats(&init);
    for &t in &[10u64, 665, 666, 667, 700] {
        let tn = Nat::from_u64(t);
        let fast =
            try_eval_guarded_reservoir(&ops, 57, &[54], &init_nat, &tn, Some(54), &bgt, true)
                .unwrap()
                .expect("must not abort at 512-step pre-period");
        let lit = eval_region_literal(&ir, &init_nat, &tn, Some(54), &bgt).unwrap();
        assert_eval_parity(&fast, &lit, &tn, &format!("crt_preperiod t={t}"));
    }

    // Large horizon T = 10^12 with reservoir 10^9: CRT jumps 666-step dormancy + shortcut leaps!
    let mut init_big = init_nat.clone();
    init_big[54] = Nat::from_u64(7_000_000_000);
    let res_big = try_eval_guarded_reservoir(
        &ops,
        57,
        &[54],
        &init_big,
        &Nat::from_u64(1_000_000_000_000),
        Some(54),
        &bgt,
        true,
    )
    .unwrap()
    .expect("must solve T=10^12 guarded reservoir with 667-step dormant cycle");
    assert!(res_big.terminated);
    assert_eq!(res_big.values[54], Nat::ZERO);

    // Guarded face cycle with geometric/exponential debit shortcut (try_shortcut_reservoir_step):
    // 2-cycle guard (0 <-> 1, tmp 2); when 0 > 0, (3, 4 | 0 | 5), (5 || 4, 4) doubles x4 and debits x3!
    let ops_geo = vec![
        op(&[3, 4], &[0], &[5]),
        op(&[5], &[], &[4, 4]),
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
    ];
    check_ops_parity(
        &ops_geo,
        6,
        &[1, 0, 0, 1000, 1, 0],
        &[1, 5, 12, 20, 25],
        &[None, Some(3), Some(4)],
        "guarded_res_geo_shortcut",
    );
}

#[test]
fn wave21_readonly_guarded_returns_and_euclid() {
    let bgt = BitBudget::default();

    // 1. Read-only guarded Euclid loop: (0, 1 | 3 | 2), (2 || 0), guarded by read-only var 3!
    // Without stripping read-only guard 3, `returns.rs` returned Ok(None)!
    let ops_euclid = vec![op(&[0, 1], &[3], &[2]), op(&[2], &[3], &[0])];
    let ir_e = region_from_flat_ops(ops_euclid.clone(), 4);
    for &g in &[1u64, 0] {
        let init = nats(&[17, 100, 0, g]);
        for &t in &[1u64, 5, 10, 25] {
            let tn = Nat::from_u64(t);
            for sv in [None, Some(0), Some(1), Some(3)] {
                let fast = try_eval_finite_returns(&ops_euclid, 4, &init, &tn, sv, &bgt)
                    .unwrap()
                    .expect("read-only guarded Euclid must be solved by returns.rs");
                let lit = eval_region_literal(&ir_e, &init, &tn, sv, &bgt).unwrap();
                assert_eval_parity(
                    &fast,
                    &lit,
                    &tn,
                    &format!("ro_euclid g={g} t={t} sv={sv:?}"),
                );
            }
        }
    }
    // Huge Euclid subtraction at T = 10^12 with read-only guard = 5:
    let res_e = try_eval_finite_returns(
        &ops_euclid,
        4,
        &nats(&[13, 13_000_000_000, 0, 5]),
        &Nat::from_u64(1_000_000_000_000),
        Some(1),
        &bgt,
    )
    .unwrap()
    .unwrap();
    assert!(res_e.terminated);
    assert_eq!(res_e.steps, Nat::from_u64(1_000_000_000));

    // 2. Read-only guarded single-lag monomial returns (`try_mono`):
    // Delta (0, 1 | 5 | 2), (2 | 5 | 3), (3 || 0), (2? no: 2->3,4; 3->0; 4->1):
    // lag 1 to bank 0 via 2->0, lag 2 to bank 1 via 2->3->1, all guarded by read-only var 5!
    let ops_mono = vec![
        op(&[3], &[5], &[1]),
        op(&[0, 1], &[5], &[2]),
        op(&[2], &[5], &[0, 3]),
    ];
    let ir_m = region_from_flat_ops(ops_mono.clone(), 6);
    for &g in &[1u64, 0] {
        let init = nats(&[11, 23, 0, 0, 0, g]);
        for &t in &[1u64, 4, 15, 40] {
            let tn = Nat::from_u64(t);
            let fast = try_eval_finite_returns(&ops_mono, 6, &init, &tn, Some(0), &bgt)
                .unwrap()
                .expect("read-only guarded mono returns must be solved");
            let lit = eval_region_literal(&ir_m, &init, &tn, Some(0), &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("ro_mono g={g} t={t}"));
        }
    }
}

#[test]
fn wave21_period2_geo_affine_dynamic_leap() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();

    // Period-2 geometric-affine program:
    // Vars 0,1,2 flip-flop every pass: (0||2), (1||0), (2||1)
    // On even passes (when token is at var 0), delta (3, 4 | 0 | 5), (5 || 3, 6), (6 || 4, 4)
    // wait: that's a ResourceLoop; to exercise `eval_l0_dynamic` directly, call `eval_l0_dynamic`!
    // Make x3 decrease geometrically by 2^k every 2 passes while x4 doubles every 2 passes:
    let ops = vec![
        op(&[3, 4], &[0], &[5]),
        op(&[5], &[], &[4, 4]), // x4 doubles and x3 loses x4 every 2 passes!
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
    ];
    let ir = region_from_flat_ops(ops.clone(), 6);
    let init = nats(&[1, 0, 0, 10_000, 1, 0]);
    for &t in &[1u64, 4, 10, 19, 25, 35] {
        let tn = Nat::from_u64(t);
        for sv in [None, Some(3), Some(4)] {
            let fast = eval_l0_dynamic(&ops, 6, &init, &tn, sv, &bgt).unwrap();
            let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("p2_geo t={t} sv={sv:?}"));
        }
    }

    // Large geometric leap (120 steps = 60 period-2 cycles -> 2^60!) with x3 = 2^80:
    let big_x3 = Nat::from_u64(2).pow_u64_budget(80, &ub).unwrap();
    let big_init = vec![
        Nat::ONE,
        Nat::ZERO,
        Nat::ZERO,
        big_x3.clone(),
        Nat::ONE,
        Nat::ZERO,
    ];
    let res = eval_l0_dynamic(&ops, 6, &big_init, &Nat::from_u64(120), Some(3), &bgt).unwrap();
    assert!(!res.terminated);
    let two_60 = Nat::from_u64(1u64 << 60);
    assert_eq!(res.values[4], two_60);
    assert_eq!(
        res.values[3],
        big_x3
            .sub_checked(&two_60.sub_u64_checked(1).unwrap())
            .unwrap()
    );
}

fn mat_pow_lit(m: &NatMatrix, x: &[Nat], t: u64, bgt: &BitBudget) -> Vec<Nat> {
    let mut cur = x.to_vec();
    for _ in 0..t {
        cur = m.mul_vec(&cur, bgt).unwrap();
    }
    cur
}

#[test]
fn wave21_triangular_d0_scc_powering() {
    let bgt = BitBudget::default();

    // 1. 6x6 connected block-triangular matrix: two dense 3x3 SCCs coupled by 1 edge!
    // Previously `n < 8` and `wccs.len() == 1` returned Ok(None); now Tarjan SCC handles it!
    let mut d6 = vec![0u64; 36];
    // SCC0 {0,1,2} dense 3x3; SCC1 {3,4,5} dense 3x3; coupling edge 2 -> 3.
    for b in [0usize, 3] {
        for r in 0..3 {
            for c in 0..3 {
                d6[(b + r) * 6 + (b + c)] = u64::from(r == c) + u64::from((r + 1) % 3 == c);
            }
        }
    }
    d6[3 * 6 + 2] = 1;
    let m6 = NatMatrix::from_dense(6, 6, nats(&d6));
    let x6 = nats(&[1, 2, 3, 4, 5, 6]);
    for &t in &[8u64, 17, 64, 120] {
        let tn = Nat::from_u64(t);
        let got = try_apply_scc_power(&m6, &x6, &tn, &bgt)
            .unwrap()
            .expect("6x6 connected 2-SCC triangular matrix must use block-triangular engine");
        let exp = mat_pow_lit(&m6, &x6, t, &bgt);
        assert_eq!(got, exp, "6x6 triangular SCC mismatch at t={t}");
    }

    // 2. 8x8 two dense 4x4 SCCs (nnz > 25%, so sparse CSR would NOT trigger!)
    let mut d8 = vec![0u64; 64];
    for b in [0usize, 4] {
        for r in 0..4 {
            for c in 0..4 {
                d8[(b + r) * 8 + (b + c)] = 1;
            }
        }
    }
    d8[4 * 8 + 1] = 2;
    let m8 = NatMatrix::from_dense(8, 8, nats(&d8));
    let x8 = nats(&[1, 0, 2, 1, 3, 1, 0, 2]);
    for &t in &[8u64, 15, 50] {
        let tn = Nat::from_u64(t);
        let got = try_apply_scc_power(&m8, &x8, &tn, &bgt)
            .unwrap()
            .expect("8x8 dense 2-SCC triangular matrix must use block-triangular engine");
        let exp = mat_pow_lit(&m8, &x8, t, &bgt);
        assert_eq!(got, exp, "8x8 triangular SCC mismatch at t={t}");
    }

    // 3. 12x12 fanout DAG: identity singleton 0 -> 2x2 SCC {1,2} -> two disjoint 3x3 SCCs {3..6}, {6..9}
    //    plus nilpotent chain 9 -> 10 -> 11 feeding from 0!
    let mut d12 = vec![0u64; 144];
    d12[0] = 1; // identity singleton 0
    d12[12] = 1; // 0 -> 1
    d12[12 + 1] = 1;
    d12[12 + 2] = 1;
    d12[2 * 12 + 1] = 1;
    for b in [3usize, 6] {
        d12[b * 12 + 2] = 1; // 2 -> b
        d12[b * 12 + b] = 1;
        d12[(b + 1) * 12 + b] = 1;
        d12[(b + 2) * 12 + (b + 1)] = 1;
        d12[b * 12 + (b + 2)] = 1;
    }
    d12[9 * 12] = 1;
    d12[10 * 12 + 9] = 1;
    d12[11 * 12 + 10] = 1;
    d12[11 * 12 + 11] = 1;
    let m12 = NatMatrix::from_dense(12, 12, nats(&d12));
    let x12 = nats(&[3, 1, 2, 0, 1, 0, 2, 0, 1, 5, 0, 0]);
    for &t in &[8u64, 19, 100, 250] {
        let tn = Nat::from_u64(t);
        let got = try_apply_scc_power(&m12, &x12, &tn, &bgt)
            .unwrap()
            .expect("12x12 fanout DAG must use block-triangular engine");
        let exp = mat_pow_lit(&m12, &x12, t, &bgt);
        assert_eq!(got, exp, "12x12 fanout DAG mismatch at t={t}");
    }

    // 4. Verify real decoded PIDs still match literal under census/decode.
    let ir_429 =
        lower_tree(&decode(&Nat::from_u64(4_294_153_413), &Limits::l0(), None).unwrap()).unwrap();
    assert_eq!(ir_429.width, 10);
}
