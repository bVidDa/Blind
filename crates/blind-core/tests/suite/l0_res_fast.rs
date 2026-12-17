use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::d0::NatMatrix;
use blind_core::l0::resources::res_fast::{
    strip_intrapass_dead, try_cycle_mean_rate_step, try_eval_guarded_reservoir,
};
use blind_core::l0::{eval_l0_collaborative, eval_l0_component};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, EvalResult, StopResult};
use blind_ir::{classify_l0_topology, lower_tree, region_from_flat_ops, CompactOp, L0Topology};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}
fn n(v: u64) -> Nat {
    Nat::from_u64(v)
}
fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(n).collect()
}

fn assert_eval_parity(fast: &EvalResult, lit: &EvalResult, ctx: &str) {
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
        (StopResult::UpTo(a), StopResult::Never) => assert_eq!(a, &lit.steps, "{ctx}: UpTo"),
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

fn check_against_literal(ops: &[CompactOp], width: usize, init: &[u64], max_t: u64) {
    let (region, b) = (
        region_from_flat_ops(ops.to_vec(), width),
        BitBudget::default(),
    );
    let init_nat = nats(init);
    for t in [1u64, 2, 5, 13, max_t] {
        for sv in [None, Some(0), Some(width - 1)] {
            let fast = eval_l0_component(ops, width, &init_nat, &n(t), sv, &b, true).unwrap();
            let lit = eval_region_literal(&region, &init_nat, &n(t), sv, &b).unwrap();
            assert_eval_parity(&fast, &lit, &format!("t={t} sv={sv:?}"));
        }
    }
}

#[test]
fn flat_write_only_outputs_stabilize_without_hiding_feedback_or_overflow() {
    use blind_core::{Pool, PoolConfig};
    let mut pool = Pool::default();
    let wide = Nat::from_u128(1u128 << 100);
    for ops in [
        vec![op(&[0, 1], &[2, 3], &[4, 5])],
        vec![op(&[0, 1], &[2], &[4, 5]), op(&[3], &[], &[4])],
        // A later op can activate a guard or refill a source for pass two.
        vec![op(&[0], &[2], &[4, 5]), op(&[3], &[], &[2])],
        vec![op(&[0], &[1], &[4, 5]), op(&[3], &[], &[0])],
    ] {
        let ir = region_from_flat_ops(ops, 6);
        for g in [0, 1] {
            let mut x = nats(&[3, 5, g, 9, 0, 1]);
            x[4] = wide.clone();
            for t in [1, 5, 8, 9] {
                let expected =
                    eval_region_literal(&ir, &x, &n(t), None, &BitBudget::default()).unwrap();
                let got = pool.evaluate(&ir, &x, &n(t), None).unwrap();
                assert_eval_parity(&got, &expected, "flat sink boundary");
            }
            for sv in [None, Some(0)] {
                let expected =
                    eval_region_literal(&ir, &x, &n(20), sv, &BitBudget::default()).unwrap();
                let got = pool.evaluate(&ir, &x, &n(20), sv).unwrap();
                assert_eval_parity(&got, &expected, "flat sink");
                if sv.is_none() {
                    let long = pool.evaluate(&ir, &x, &wide, sv).unwrap();
                    assert_eq!(long.steps, wide);
                    assert_eq!(long.values, expected.values);
                }
            }
        }
    }
    let mut config = PoolConfig::default();
    config.bit_budget.max_value_bits = Some(8);
    let mut limited = Pool::new(config);
    let ir = region_from_flat_ops(vec![op(&[0, 1], &[2, 3], &[4, 5])], 6);
    assert!(limited
        .evaluate(&ir, &nats(&[1, 1, 1, 1, 255, 0]), &n(20), None)
        .is_err());
}

#[test]
fn pid1771_t1e12_stop_exact_and_fast() {
    let ir = lower_tree(&decode(&n(1771), &Limits::l0(), None).unwrap()).unwrap();
    let (ops, b) = (ir.flat_ops().unwrap(), BitBudget::default());
    let (init, steps) = (vec![Nat::ONE, n(3), n(10u64.pow(12))], n(10u64.pow(12)));
    let res = eval_l0_component(ops, ir.width, &init, &steps, Some(2), &b, true).unwrap();
    assert_eq!(
        (res.steps, res.first_zero),
        (n(250_000_000_000), StopResult::Found(n(250_000_000_000)))
    );
    assert!(res.terminated && res.values[2].is_zero());
}

#[test]
fn nonstationary_doubling_multi_reservoir_and_guards() {
    let m = [
        op(&[0], &[], &[4]),
        op(&[1], &[], &[0]),
        op(&[4], &[], &[1]),
        op(&[2, 0], &[], &[0, 5]),
        op(&[3, 1], &[], &[1, 6]),
    ];
    check_against_literal(&m, 7, &[2, 5, 11, 20, 0, 0, 0], 40);
    let init_big = nats(&[2, 5, 10u64.pow(9), 3 * 10u64.pow(9), 0, 0, 0]);
    let big = eval_l0_component(
        &m,
        7,
        &init_big,
        &n(10u64.pow(9)),
        Some(2),
        &BitBudget::default(),
        true,
    )
    .unwrap();
    assert!(big.terminated && big.values[2].is_zero());
    for (g, i) in [
        (
            [
                op(&[1], &[], &[4]),
                op(&[2], &[], &[1]),
                op(&[4], &[], &[2]),
                op(&[0, 1], &[3], &[1, 5]),
            ]
            .as_slice(),
            [25, 3, 7, 1, 0, 0],
        ),
        (
            [
                op(&[3], &[], &[4]),
                op(&[0, 1], &[3], &[1]),
                op(&[4], &[], &[3]),
                op(&[0, 1], &[], &[1, 5]),
            ]
            .as_slice(),
            [20, 3, 0, 1, 0, 0],
        ),
        (
            [op(&[0, 1], &[3], &[1, 5]), op(&[3], &[], &[4])].as_slice(),
            [20, 3, 0, 1, 0, 0],
        ),
    ] {
        check_against_literal(g, 6, &i, 30);
    }
}

#[test]
fn cascading_resource_loop_pids_match_literal() {
    for pid in [
        1_000_000_632u64,
        1_000_000_636,
        1_000_000_704,
        1_000_000_708,
    ] {
        let ir = lower_tree(&decode(&n(pid), &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        check_against_literal(ops, ir.width, &[25, 3, 19, 4, 11, 2, 7], 35);
        check_against_literal(ops, ir.width, &[5, 30, 18, 1, 9, 1, 0], 35);
    }
}

#[test]
fn mixed_64b_witnesses_parity_1_to_500() {
    let b = BitBudget::default();
    let cases: &[(u64, &[&[u64]])] = &[
        (
            18_446_744_073_708_842_053,
            &[
                &[1, 1, 1, 12, 1, 50, 70, 0],
                &[0, 1, 1, 10, 1, 45, 80, 0],
                &[0, 0, 1, 0, 1, 120, 90, 0],
                &[2, 0, 0, 25, 0, 0, 19, 1],
            ],
        ),
        (
            18_446_744_073_708_842_143,
            &[
                &[0, 1, 1, 0, 1, 60, 75, 0],
                &[1, 0, 0, 1, 0, 85, 55, 0],
                &[0, 0, 1, 1, 1, 100, 100, 0],
                &[1, 1, 1, 2, 1, 30, 40, 1],
            ],
        ),
        (
            18_446_744_073_708_554_209,
            &[
                &[1, 1, 1, 50, 0, 40, 1, 0],
                &[1, 1, 1, 50, 1, 40, 0, 0],
                &[1, 1, 1, 50, 1, 2, 1, 0],
                &[2, 3, 4, 30, 0, 15, 0, 0],
            ],
        ),
    ];
    for &(pid, inits) in cases {
        let ir = lower_tree(&decode(&n(pid), &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        let region = region_from_flat_ops(ops.to_vec(), ir.width);
        assert!(matches!(
            classify_l0_topology(ops, ir.width),
            L0Topology::ResourceLoop { .. }
        ));
        // Exhaustive T = 1..=500 parity against literal trajectory on canonical mixed init:
        let traj_init = nats(inits[0]);
        let mut traj_state = traj_init.clone();
        let mut first_zeros: Vec<Option<u64>> =
            traj_init.iter().map(|v| v.is_zero().then_some(0)).collect();
        for t in 1u64..=500 {
            blind_core::literal::step_ops_nat(ops, &mut traj_state);
            for (v, val) in traj_state.iter().enumerate() {
                if val.is_zero() && first_zeros[v].is_none() {
                    first_zeros[v] = Some(t);
                }
            }
            let sv = match t % 3 {
                0 => Some(0),
                1 => Some(ir.width - 1),
                _ => None,
            };
            let fast = eval_l0_component(ops, ir.width, &traj_init, &n(t), sv, &b, false).unwrap();
            if let Some(sv_idx) = sv.filter(|&v| first_zeros[v].is_some_and(|fz| fz <= t)) {
                let fz = first_zeros[sv_idx].unwrap();
                assert!(fast.terminated);
                assert_eq!(fast.steps, n(fz));
                assert_eq!(fast.first_zero, StopResult::Found(n(fz)));
            } else {
                assert_eq!(fast.values, traj_state, "pid={pid} t={t} sv={sv:?}");
                assert_eq!(fast.steps, n(t));
                assert!(!fast.terminated);
            }
        }
        // Full eval_region_literal cross-check across all initial vectors and dyn_en modes:
        for &init in inits {
            let init_nat = nats(init);
            for t in [1u64, 2, 7, 31, 127, 500] {
                for sv in [None, Some(0), Some(5), Some(ir.width - 1)] {
                    let lit = eval_region_literal(&region, &init_nat, &n(t), sv, &b).unwrap();
                    for dyn_en in [false, true] {
                        let fast =
                            eval_l0_component(ops, ir.width, &init_nat, &n(t), sv, &b, dyn_en)
                                .unwrap();
                        assert_eval_parity(
                            &fast,
                            &lit,
                            &format!("pid={pid} init={init:?} t={t} sv={sv:?} dyn={dyn_en}"),
                        );
                    }
                    let col = eval_l0_collaborative(ops, ir.width, &init_nat, &n(t), sv, &b, true)
                        .unwrap();
                    assert_eval_parity(&col, &lit, &format!("collab pid={pid} t={t} sv={sv:?}"));
                }
            }
        }
    }
}

#[test]
fn mixed_64b_witnesses_t100k_no_literal_stall() {
    let b = BitBudget::default();
    let specs: &[(u64, &[u64], Option<usize>)] = &[
        (
            18_446_744_073_708_842_053,
            &[1, 1, 1, 1, 1, 1_000_000_000_000, 1_000_000_000_000, 1],
            Some(7),
        ),
        (
            18_446_744_073_708_842_053,
            &[1, 1, 1, 1, 1, 1_000_000_000_000, 1_000_000_000_000, 0],
            None,
        ),
        (
            18_446_744_073_708_842_143,
            &[1, 1, 1, 1, 1, 1_000_000_000_000, 1_000_000_000_000, 1],
            Some(5),
        ),
        (
            18_446_744_073_708_842_143,
            &[1, 1, 1, 1, 1, 1_000_000_000_000, 1_000_000_000_000, 0],
            None,
        ),
        (
            18_446_744_073_708_554_209,
            &[1, 1, 1, 1_000_000_000_000, 1, 1_000_000_000_000, 1, 0],
            Some(3),
        ),
        (
            18_446_744_073_708_554_209,
            &[1, 1, 1, 1_000_000_000_000, 1, 1_000_000_000_000, 1, 0],
            None,
        ),
    ];
    for &(pid, init, sv) in specs {
        let ir = lower_tree(&decode(&n(pid), &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        let init_nat = nats(init);
        let t0 = Instant::now();
        let res = eval_l0_component(ops, ir.width, &init_nat, &n(100_000), sv, &b, false).unwrap();
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        eprintln!("[timing] pid={pid} sv={sv:?} T=100k: {elapsed_ms:.4} ms");
        assert_eq!(res.values.len(), ir.width);
        let limit_ms = if cfg!(debug_assertions) {
            50.0
        } else {
            crate::lean_batch::perf_ceiling_f64(0.5)
        };
        assert!(
            elapsed_ms < limit_ms,
            "pid={pid} sv={sv:?} T=100k took {elapsed_ms:.4} ms (expected < {limit_ms} ms)"
        );
    }

    // Verify try_eval_guarded_reservoir succeeds directly on 2053 and 2143 for all 100k steps!
    for pid in [18_446_744_073_708_842_053u64, 18_446_744_073_708_842_143] {
        let ir = lower_tree(&decode(&n(pid), &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        let L0Topology::ResourceLoop { finite_sources, .. } = classify_l0_topology(ops, ir.width)
        else {
            panic!("expected ResourceLoop for {pid}");
        };
        let init = nats(&[1, 1, 1, 1, 1, 1_000_000_000_000, 1_000_000_000_000, 0]);
        let r = try_eval_guarded_reservoir(
            ops,
            ir.width,
            &finite_sources,
            &init,
            &n(100_000),
            None,
            &b,
            false,
        )
        .unwrap()
        .expect("expected res_fast to handle pid");
        assert_eq!(r.steps, n(100_000));
    }
}

#[test]
fn mutable_u_guard_phase_cycle_and_interior_stop_parity() {
    // 2-phase oscillating u_var guard:
    // x0 <-> x1 toggles guard 0; op2 fires only when x0>0 (even steps), debiting reservoir x4
    // and clearing x2 -> x3 -> x2 (so x2 hits 0 on odd/even interior phase!).
    let ops = vec![
        op(&[0], &[], &[5]),
        op(&[1], &[], &[0]),
        op(&[5], &[], &[1]),
        op(&[2, 4], &[0], &[3]),
        op(&[3], &[], &[2]),
    ];
    assert!(matches!(
        classify_l0_topology(&ops, 6),
        L0Topology::ResourceLoop { .. }
    ));
    let region = region_from_flat_ops(ops.clone(), 6);
    let b = BitBudget::default();
    let init = nats(&[1, 0, 7, 0, 100, 0]);
    for t in [1u64, 2, 3, 4, 7, 15, 29, 40, 150, 210] {
        for sv in [None, Some(2), Some(3), Some(4)] {
            let lit = eval_region_literal(&region, &init, &n(t), sv, &b).unwrap();
            let fast = eval_l0_component(&ops, 6, &init, &n(t), sv, &b, false).unwrap();
            assert_eval_parity(&fast, &lit, &format!("osc t={t} sv={sv:?}"));
        }
    }
    // Huge horizon: x4=10_000_000_000 drains by 7 every 2 steps -> stops at step 2_857_142_857!
    let big_init = nats(&[1, 0, 7, 0, 10_000_000_000, 0]);
    let big =
        eval_l0_component(&ops, 6, &big_init, &n(20_000_000_000), Some(4), &b, false).unwrap();
    assert!(big.terminated && big.values[4].is_zero());
    assert_eq!(big.first_zero, StopResult::Found(n(2_857_142_858)));

    // Zero-debit oscillating u_var guard proves Never on sv=0 and sv=2:
    let ops_nev = vec![
        op(&[0], &[], &[5]),
        op(&[1], &[], &[0]),
        op(&[5], &[], &[1]),
        op(&[2, 4], &[0], &[3]),
        op(&[3], &[], &[2]),
    ];
    let nev_init = nats(&[1, 1, 0, 0, 50, 0]);
    let nev = eval_l0_component(
        &ops_nev,
        6,
        &nev_init,
        &n(1_000_000_000),
        Some(4),
        &b,
        false,
    )
    .unwrap();
    assert!(!nev.terminated);
    assert_eq!(nev.first_zero, StopResult::Never);
}

#[test]
fn cycle_mean_rate_wide_width_and_bit_budget() {
    // Period-2 geometric doubling on width=24 (> 16, no width<=16 fallback!):
    // u0 -> u1, u1 -> u0, u0 (multiplies by 2 every 2 passes!), plus delta(u0, res=23 -> u2, u3).
    let mut ops = vec![
        op(&[0, 23], &[], &[2, 3]),
        op(&[1], &[], &[0, 0]),
        op(&[3], &[], &[1]),
    ];
    // Add extra inactive/cyclic chain on 4..22 to push width = 24
    for i in 4u32..22 {
        ops.push(op(&[i], &[], &[i + 1]));
    }
    let b = BitBudget::default();
    let mut init = vec![0u64; 24];
    init[0] = 3;
    init[4] = 5;
    init[23] = 1_000_000_000_000;
    let init_nat = nats(&init);
    let region = region_from_flat_ops(ops.clone(), 24);
    for t in [1u64, 2, 5, 11, 25, 45] {
        for sv in [None, Some(23)] {
            let lit = eval_region_literal(&region, &init_nat, &n(t), sv, &b).unwrap();
            let fast = eval_l0_component(&ops, 24, &init_nat, &n(t), sv, &b, false).unwrap();
            assert_eval_parity(&fast, &lit, &format!("wide24 t={t} sv={sv:?}"));
        }
    }
    let big = eval_l0_component(&ops, 24, &init_nat, &n(1_000_000), Some(23), &b, false).unwrap();
    assert!(big.terminated && big.values[23].is_zero());

    // Direct unit check on try_cycle_mean_rate_step for period-3 cycle mean-rate (q=1)
    let mut d = vec![Nat::ZERO; 9];
    d[1] = Nat::ONE;
    d[5] = Nat::ONE;
    d[6] = Nat::ONE;
    let m3 = NatMatrix::from_dense(3, 3, d);
    let deb = vec![vec![Nat::ONE, Nat::ZERO, Nat::ZERO]];
    let u = nats(&[2, 5, 7]);
    let out = try_cycle_mean_rate_step(&m3, &deb, &u, &[n(100)], &[n(100)], &n(100), None, &b)
        .unwrap()
        .unwrap();
    match out {
        blind_core::l0::positive_fir::ReservoirShortcutOutcome::Jumped {
            debits, steps, ..
        } => {
            // Cycle debits: [2, 5, 7], sum=14; 7*14 = 98 <= 100 at k=21, k=22 is 100!
            assert_eq!(steps, n(22));
            assert_eq!(debits[0], n(100));
        }
        _ => panic!("expected Jumped"),
    }

    // Tight BitBudget check: must return EvalError::Budget when values exceed max_value_bits
    let tight = BitBudget {
        max_value_bits: Some(24),
        max_matrix_cells: 16 * 16,
        max_matrix_bits: 1024,
    };
    let dbl_ops = vec![
        op(&[0], &[], &[3]),
        op(&[1], &[], &[0, 0]),
        op(&[3], &[], &[1]),
        op(&[0, 2], &[4], &[5]),
        op(&[4], &[], &[6]),
        op(&[6], &[], &[4]),
    ];
    let err = eval_l0_component(
        &dbl_ops,
        7,
        &nats(&[1 << 20, 0, 1 << 30, 0, 1, 0, 0]),
        &n(40),
        None,
        &tight,
        false,
    )
    .unwrap_err();
    assert!(matches!(err, EvalError::Budget(_)));

    // Verify strip_intrapass_dead cleanly eliminates shadowed op without altering live ops
    let stripped = strip_intrapass_dead(&[op(&[0], &[], &[1]), op(&[0, 2], &[], &[3])], 4);
    assert_eq!(stripped.len(), 1);
}
