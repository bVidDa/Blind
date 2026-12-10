use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::{
    parse_leaf_matrix, synthesize_leaf_matrix, synthesize_matrix, ComponentOrbitPlan,
    CrtQueryResult128, GuardFlowPlan, MaskKey, NatMatrix, SupportHash, SupportMatrix,
};
use blind_core::hierarchy::lift::{
    classify_hierarchy_kind, try_eval_l1_resource_loop, HierarchyClass,
};
use blind_core::l0::{
    eval_l0_collaborative, eval_l0_component, eval_l0_dynamic, try_eval_synchronized_pair,
};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, Pool, PoolConfig, StopResult};
use blind_ir::{classify_l0_topology, region_from_flat_ops, CompactOp, L0Topology};
use smallvec::smallvec;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn tight_budget() -> BitBudget {
    BitBudget {
        max_value_bits: Some(24),
        max_matrix_cells: 16 * 16,
        max_matrix_bits: 1024,
    }
}

fn assert_matches_literal(
    pool: &mut Pool,
    ir: &blind_ir::RegionIr,
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    ctx: &str,
) {
    let fast = pool.evaluate(ir, init, steps, sv).unwrap();
    let lit = eval_region_literal(ir, init, steps, sv, &pool.config().bit_budget).unwrap();
    assert_eq!(fast.values, lit.values, "{ctx}: values mismatch");
    assert_eq!(fast.steps, lit.steps, "{ctx}: steps mismatch");
    assert_eq!(
        fast.terminated, lit.terminated,
        "{ctx}: terminated mismatch"
    );
    match (&fast.first_zero, &lit.first_zero) {
        (StopResult::Found(a), StopResult::Found(b)) => {
            assert_eq!(a, b, "{ctx}: Found step mismatch");
        }
        (StopResult::Never, StopResult::Never) => {}
        (StopResult::Never, StopResult::UpTo(_)) => {
            assert!(
                !lit.terminated,
                "{ctx}: fast said Never while lit terminated"
            );
        }
        (StopResult::UpTo(a), StopResult::Never) => {
            assert_eq!(a, steps, "{ctx}: fast UpTo step mismatch vs lit Never");
            assert!(
                !lit.terminated,
                "{ctx}: lit terminated while fast said UpTo"
            );
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => {
            assert_eq!(a, b, "{ctx}: UpTo mismatch");
        }
        (StopResult::Found(a), StopResult::UpTo(b)) => {
            assert!(a > b && !lit.terminated, "{ctx}: Found({a}) vs UpTo({b})");
        }
        other => panic!("{ctx}: unexpected StopResult pair {other:?}"),
    }
}

#[test]
fn strict_bit_budget_across_all_engines() {
    let budget = tight_budget();
    let cfg = PoolConfig {
        bit_budget: budget,
        ..PoolConfig::default()
    };
    let mut pool = Pool::new(cfg);

    // 1a. PureD0 Cayley-Hamilton (width 3): Fibonacci growth (0->2), (1->0,2), (2->1).
    let fib_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[2]),
            CompactOp::from_slices(&[1], &[], &[0, 2]),
            CompactOp::from_slices(&[2], &[], &[1]),
        ],
        3,
    );
    let fib_init = nats(&[1, 1, 0]);
    aml(&mut pool, &fib_ir, &fib_init, 20, Some(0));
    let err = pool
        .evaluate(&fib_ir, &fib_init, &Nat::from_u64(60), Some(0))
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "expected Budget err, got {err:?}"
    );

    // 1b. PureD0 wide matrix (width 6 >= 5 -> binary power / SCC / core peel).
    let wide_fib_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[2]),
            CompactOp::from_slices(&[1], &[], &[0, 2]),
            CompactOp::from_slices(&[2], &[], &[1]),
            CompactOp::from_slices(&[3], &[], &[5]),
            CompactOp::from_slices(&[4], &[], &[3, 5]),
            CompactOp::from_slices(&[5], &[], &[4]),
        ],
        6,
    );
    let wide_init = nats(&[1, 1, 0, 1, 2, 0]);
    aml(&mut pool, &wide_fib_ir, &wide_init, 15, None);
    let err = pool
        .evaluate(&wide_fib_ir, &wide_init, &Nat::from_u64(50), None)
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "expected Budget err, got {err:?}"
    );

    // 1c. Matrix dimension (max_matrix_cells = 16*16 = 256) and max_matrix_bits = 1024 checks.
    let big_mat = NatMatrix::identity(17);
    let err_dim = big_mat.mul_mat(&big_mat, &budget).unwrap_err();
    assert!(
        matches!(err_dim, EvalError::Budget(_)),
        "expected MatrixCellsExceeded, got {err_dim:?}"
    );
    // 8x8 dense-ish matrix whose entries sum to > 1024 bits under repeated squaring.
    let dense_8 = NatMatrix::from_dense(8, 8, vec![Nat::from_u64(15); 64]);
    let err_mbits = dense_8
        .pow(
            &Nat::from_u64(16),
            &BitBudget {
                max_value_bits: Some(128),
                max_matrix_cells: 256,
                max_matrix_bits: 1024,
            },
        )
        .unwrap_err();
    assert!(
        matches!(err_mbits, EvalError::Budget(_)),
        "expected MatrixBitsExceeded, got {err_mbits:?}"
    );

    // 2. GuardFlow: guarded doubling cycle (0->1,2|3), (1->0|3), (2->0|3).
    let gf_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[3], &[1, 2]),
            CompactOp::from_slices(&[1], &[3], &[0]),
            CompactOp::from_slices(&[2], &[3], &[0]),
        ],
        4,
    );
    let gf_init = nats(&[1, 0, 0, 1]);
    assert_matches_literal(
        &mut pool,
        &gf_ir,
        &gf_init,
        &Nat::from_u64(12),
        Some(0),
        "GuardFlow under budget",
    );
    let err = pool
        .evaluate(&gf_ir, &gf_init, &Nat::from_u64(40), Some(0))
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "GuardFlow expected Budget, got {err:?}"
    );

    // 3. FiniteSupply: (0->1), (1,2->3), (3->4,5), (4->6), (5->6) feeding a PureD0 tail (6->7,8), (7->6), (8->6).
    let fs_ops = vec![
        CompactOp::from_slices(&[0], &[], &[1]),
        CompactOp::from_slices(&[1, 2], &[], &[3]),
        CompactOp::from_slices(&[3], &[], &[4, 5]),
        CompactOp::from_slices(&[4], &[], &[6]),
        CompactOp::from_slices(&[5], &[], &[6]),
        CompactOp::from_slices(&[6], &[], &[7, 8]),
        CompactOp::from_slices(&[7], &[], &[6]),
        CompactOp::from_slices(&[8], &[], &[6]),
    ];
    assert!(matches!(
        classify_l0_topology(&fs_ops, 9),
        L0Topology::FiniteSupply { .. }
    ));
    let fs_ir = region_from_flat_ops(fs_ops, 9);
    aml(
        &mut pool,
        &fs_ir,
        &nats(&[5, 0, 7, 0, 0, 0, 0, 0, 0]),
        10,
        Some(0),
    );
    let err = pool
        .evaluate(
            &fs_ir,
            &nats(&[5, 0, 7, 0, 0, 0, 0, 0, 0]),
            &Nat::from_u64(40),
            None,
        )
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "FiniteSupply expected Budget, got {err:?}"
    );

    // 4a. ResourceLoop (doubling): finite reservoir x0 feeds doubling cycle x1 <-> x2.
    let rl_dbl_ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[1, 3]),
        CompactOp::from_slices(&[3], &[], &[1]),
    ];
    assert!(matches!(
        classify_l0_topology(&rl_dbl_ops, 4),
        L0Topology::ResourceLoop { .. }
    ));
    let rl_dbl_ir = region_from_flat_ops(rl_dbl_ops, 4);
    aml(
        &mut pool,
        &rl_dbl_ir,
        &nats(&[100_000, 1, 0, 0]),
        10,
        Some(0),
    );
    let err = pool
        .evaluate(
            &rl_dbl_ir,
            &nats(&[(1 << 24) - 1, 2, 0, 0]),
            &Nat::from_u64(35),
            Some(0),
        )
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "ResourceLoop doubling expected Budget, got {err:?}"
    );

    // 4b. ResourceLoop (stationary): PID 1771 ((0->1), (1,2->0)) + accumulator on x2 boundary.
    let ir_1771 = pool
        .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
        .unwrap();
    aml(&mut pool, &ir_1771, &nats(&[1, 3, 100]), 25, Some(2));
    // Input exceeding 24-bit budget must fail cleanly on budget check.
    let err = pool
        .evaluate(
            &ir_1771,
            &nats(&[1, 3, 1 << 25]),
            &Nat::from_u64(10),
            Some(2),
        )
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "ResourceLoop stationary expected Budget, got {err:?}"
    );

    // 5a. DynamicInductor (quadratic GeneralL0): (0,1->5),(5->1),(2->1,4),(4->2),(6,7->6,7).
    let dyn_quad_ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[5]),
        CompactOp::from_slices(&[5], &[], &[1]),
        CompactOp::from_slices(&[2], &[], &[1, 4]),
        CompactOp::from_slices(&[4], &[], &[2]),
        CompactOp::from_slices(&[6, 7], &[], &[6, 7]),
    ];
    let dyn_quad_ir = region_from_flat_ops(dyn_quad_ops, 8);
    aml(
        &mut pool,
        &dyn_quad_ir,
        &nats(&[1000, 1, 1, 0, 0, 0, 1, 1]),
        20,
        Some(0),
    );
    let err = pool
        .evaluate(
            &dyn_quad_ir,
            &nats(&[1 << 23, 1, 1 << 16, 0, 0, 0, 1, 1]),
            &Nat::from_u64(500),
            None,
        )
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "DynamicInductor quad expected Budget, got {err:?}"
    );

    // 5b. DynamicInductor (affine-geometric): (0,1->2),(2->0,3),(3->1,1).
    let dyn_geo_ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[0, 3]),
        CompactOp::from_slices(&[3], &[], &[1, 1]),
    ];
    let dyn_geo_ir = region_from_flat_ops(dyn_geo_ops, 4);
    aml(&mut pool, &dyn_geo_ir, &nats(&[5000, 1, 0, 0]), 10, Some(0));
    let err = pool
        .evaluate(
            &dyn_geo_ir,
            &nats(&[1 << 23, 1, 0, 0]),
            &Nat::from_u64(50),
            None,
        )
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "DynamicInductor geo expected Budget, got {err:?}"
    );

    // 6. Hierarchical (L1 and L2 inductive): outer call driving inner doubling child.
    let l1_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3, 4])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let (l1_pid, l1_order) = encode(&l1_tree, &Limits::default()).unwrap();
    let l1_ir = pool.analyze(&l1_pid, &Limits::default(), None).unwrap();
    let l1_init_under: Vec<Nat> = l1_order
        .iter()
        .map(|&o| match o {
            0 => Nat::from_u64(3),
            2 => Nat::from_u64(1),
            _ => Nat::ZERO,
        })
        .collect();
    assert_matches_literal(
        &mut pool,
        &l1_ir,
        &l1_init_under,
        &Nat::from_u64(5),
        None,
        "Hierarchical L1 under budget",
    );
    let l1_init_over: Vec<Nat> = l1_order
        .iter()
        .map(|&o| match o {
            0 => Nat::from_u64(10),
            2 => Nat::from_u64(1),
            _ => Nat::ZERO,
        })
        .collect();
    let err = pool
        .evaluate(&l1_ir, &l1_init_over, &Nat::from_u64(10), None)
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "Hierarchical L1 expected Budget, got {err:?}"
    );

    // L2 nested call: outer timer 0 triggers inner call timer 1 which doubles var 3.
    let l2_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![4]),
        body: vec![
            Node::Call {
                header: Row::new(smallvec![1], smallvec![], smallvec![2]),
                body: vec![
                    Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![5, 6])),
                    Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![3])),
                    Node::Ordinary(Row::new(smallvec![6], smallvec![], smallvec![3])),
                ],
            },
            Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1])),
        ],
    }];
    let (l2_pid, l2_order) = encode(&l2_tree, &Limits::default()).unwrap();
    let l2_ir = pool.analyze(&l2_pid, &Limits::default(), None).unwrap();
    let pos3 = l2_order.iter().position(|&o| o == 3).unwrap();
    let l2_init_under: Vec<Nat> = l2_order
        .iter()
        .map(|&o| match o {
            0 | 1 => Nat::from_u64(2),
            3 => Nat::from_u64(1),
            _ => Nat::ZERO,
        })
        .collect();
    assert_matches_literal(
        &mut pool,
        &l2_ir,
        &l2_init_under,
        &Nat::from_u64(3),
        Some(pos3),
        "Hierarchical L2 under budget",
    );
    let l2_init_over: Vec<Nat> = l2_order
        .iter()
        .map(|&o| match o {
            0 => Nat::from_u64(4),
            1 => Nat::from_u64(8),
            3 => Nat::from_u64(1),
            _ => Nat::ZERO,
        })
        .collect();
    let err = pool
        .evaluate(&l2_ir, &l2_init_over, &Nat::from_u64(12), Some(pos3))
        .unwrap_err();
    assert!(
        matches!(err, EvalError::Budget(_)),
        "Hierarchical L2 expected Budget, got {err:?}"
    );
}

#[test]
fn extreme_tiny_ram_budget_evicts_and_recooks_with_parity() {
    for max_ram_bytes in [2048usize, 4096usize] {
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes,
            ..PoolConfig::default()
        });
        let mut corpus = Vec::new();
        // Mix of D0, GuardFlow, L0, and L1 programs (100 diverse programs).
        for p in 1u64..=40 {
            corpus.push((p, Limits::d0()));
        }
        for p in 1u64..=40 {
            corpus.push((p * 7 + 1700, Limits::l0()));
        }
        for p in 1u64..=20 {
            corpus.push((p * 23 + 15, Limits::default()));
        }
        assert_eq!(corpus.len(), 100);

        let mut expected = Vec::with_capacity(corpus.len());
        for &(pid, limits) in &corpus {
            let ir = pool.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
            assert!(
                pool.stats().tracked_bytes <= max_ram_bytes,
                "tracked_bytes {} exceeded {max_ram_bytes} after analyze",
                pool.stats().tracked_bytes
            );
            let init: Vec<Nat> = (0..ir.width)
                .map(|i| Nat::from_u64(((i as u64 + pid) % 4) + 1))
                .collect();
            let steps = Nat::from_u64(14);
            let sv = Some(0);
            assert_matches_literal(
                &mut pool,
                &ir,
                &init,
                &steps,
                sv,
                &format!("tiny_ram={max_ram_bytes} pid={pid}"),
            );
            pool.enforce_budget();
            assert!(
                pool.stats().tracked_bytes <= max_ram_bytes,
                "tracked_bytes {} exceeded {max_ram_bytes} post-eval",
                pool.stats().tracked_bytes
            );
            let res = pool.evaluate(&ir, &init, &steps, sv).unwrap();
            expected.push((pid, limits, init, steps, sv, res));
        }

        let stats = pool.stats();
        assert!(
            stats.evictions > 0,
            "expected evictions under max_ram_bytes={max_ram_bytes}"
        );

        // Re-evaluate early programs that were evicted to prove seamless re-cooking.
        for (pid, limits, init, steps, sv, exp) in expected.iter().take(25) {
            let ir = pool.analyze(&Nat::from_u64(*pid), limits, None).unwrap();
            let got = pool.evaluate(&ir, init, steps, *sv).unwrap();
            assert_eq!(got.values, exp.values, "re-cook values mismatch pid={pid}");
            assert_eq!(got.steps, exp.steps, "re-cook steps mismatch pid={pid}");
            assert_eq!(
                got.terminated, exp.terminated,
                "re-cook terminated mismatch pid={pid}"
            );
            let _ = pool.get_or_decompose(&ir);
            assert!(pool.stats().tracked_bytes <= max_ram_bytes);
        }
    }
}

#[test]
fn boundary_t_all_zero_huge_t_and_stop_edge_cases() {
    let budget = BitBudget::default();
    let mut pool = Pool::default();
    let huge_t = Nat::from_u64(1_000_000_000_000_000_000u64); // 10^18

    // 1. D0 SCC / PureD0: T=0, T=1, all-zero init, sv initially 0, sv hit at step 1, sv hit mid-cycle, Never at 10^18.
    let d0_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[1]),
            CompactOp::from_slices(&[1], &[], &[2]),
            CompactOp::from_slices(&[2], &[], &[0]),
            CompactOp::from_slices(&[3], &[], &[7]),
            CompactOp::from_slices(&[4], &[], &[3]),
            CompactOp::from_slices(&[7], &[], &[4]),
            CompactOp::from_slices(&[5], &[], &[6]),
        ],
        8,
    );
    // T = 0 & T = 1 & all-zero
    for t in [0u64, 1, 7] {
        aml(&mut pool, &d0_ir, &nats(&[0; 8]), t, Some(0));
        aml(
            &mut pool,
            &d0_ir,
            &nats(&[1, 0, 0, 2, 0, 5, 0, 0]),
            t,
            Some(5),
        );
        aml(
            &mut pool,
            &d0_ir,
            &nats(&[1, 0, 0, 2, 0, 5, 0, 0]),
            t,
            Some(1),
        );
    }
    // At T = 10^18 (10^18 % 3 == 1, 10^18 % 2 == 0): sv=3 is Never when x3>0 and x4>0 (both stay positive on 3<->4).
    let res_d0_never = pool
        .evaluate(&d0_ir, &nats(&[1, 1, 1, 2, 3, 5, 0, 0]), &huge_t, Some(3))
        .unwrap();
    assert!(!res_d0_never.terminated);
    assert_eq!(res_d0_never.first_zero, StopResult::Never);
    assert_eq!(res_d0_never.values[3], Nat::from_u64(2));
    assert_eq!(res_d0_never.values[4], Nat::from_u64(3));
    assert_eq!(res_d0_never.values[6], Nat::from_u64(5));

    // 2. GuardFlow: mid-cycle stop & T=10^18 Never.
    // Pass: (0 -> 1 | 2) clears x0, then (2 -> 3 | 0) skips because x0==0, then (1 -> 0 | 2) restores x0.
    let gf_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[2], &[1]),
            CompactOp::from_slices(&[2], &[0], &[3]),
            CompactOp::from_slices(&[1], &[2], &[0]),
        ],
        4,
    );
    for t in [0u64, 1, 2, 5] {
        assert_matches_literal(
            &mut pool,
            &gf_ir,
            &nats(&[5, 0, 1, 0]),
            &Nat::from_u64(t),
            Some(2),
            &format!("gf dormancy t={t}"),
        );
    }
    let gf_huge = pool
        .evaluate(&gf_ir, &nats(&[5, 0, 1, 0]), &huge_t, Some(2))
        .unwrap();
    assert_eq!(gf_huge.steps, huge_t);
    assert_eq!(gf_huge.first_zero, StopResult::Never);

    // 3. l0::phase (dormant D0 waking delta, then pure D0) & boundary stops.
    let phase_ops = vec![
        CompactOp::from_slices(&[2, 4], &[], &[5]),
        CompactOp::from_slices(&[2], &[], &[3]),
        CompactOp::from_slices(&[1], &[], &[2]),
        CompactOp::from_slices(&[0], &[], &[1]),
        CompactOp::from_slices(&[6], &[], &[7]),
        CompactOp::from_slices(&[7], &[], &[6]),
    ];
    let phase_ir = region_from_flat_ops(phase_ops.clone(), 8);
    // Stop on x2: x0=5 shifts 0->1->2 in 2 passes, then delta (2,4->5) empties x2 at pass 3!
    for t in [0u64, 1, 2, 3, 10] {
        assert_matches_literal(
            &mut pool,
            &phase_ir,
            &nats(&[5, 0, 0, 0, 10, 0, 1, 2]),
            &Nat::from_u64(t),
            Some(2),
            &format!("phase dormancy end stop t={t}"),
        );
    }
    let phase_huge = eval_l0_collaborative(
        &phase_ops,
        8,
        &nats(&[5, 0, 0, 0, 10, 0, 1, 2]),
        &huge_t,
        Some(4),
        &budget,
        true,
    )
    .unwrap();
    assert!(!phase_huge.terminated);
    assert_eq!(phase_huge.first_zero, StopResult::Never);
    assert_eq!(phase_huge.values[4], Nat::from_u64(5));

    // 4. l0::resources (PID 1771): end of resource loop at 10^18, T=0, T=1, all-zero.
    let ir_1771 = pool
        .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
        .unwrap();
    for t in [0u64, 1, 4, 25] {
        assert_matches_literal(
            &mut pool,
            &ir_1771,
            &nats(&[0, 0, 0]),
            &Nat::from_u64(t),
            Some(2),
            &format!("1771 zero t={t}"),
        );
        assert_matches_literal(
            &mut pool,
            &ir_1771,
            &nats(&[1, 3, 12]),
            &Nat::from_u64(t),
            Some(2),
            &format!("1771 stop end loop t={t}"),
        );
    }
    let res_1771_huge = eval_l0_component(
        ir_1771.flat_ops().unwrap(),
        ir_1771.width,
        &nats(&[1, 3, 1_000_000_000_000_000_000]),
        &huge_t,
        Some(2),
        &budget,
        true,
    )
    .unwrap();
    assert!(res_1771_huge.terminated);
    assert_eq!(
        res_1771_huge.first_zero,
        StopResult::Found(Nat::from_u64(250_000_000_000_000_000))
    );
    assert_eq!(res_1771_huge.values[2], Nat::ZERO);

    // 5. l0::dynamic: mid-cycle stop & unstopped Never at T=10^18.
    let p2_ops = vec![
        CompactOp::from_slices(&[0], &[], &[2]),
        CompactOp::from_slices(&[1], &[], &[0]),
        CompactOp::from_slices(&[2], &[], &[1]),
        CompactOp::from_slices(&[3, 0], &[], &[4]),
        CompactOp::from_slices(&[4], &[], &[0]),
        CompactOp::from_slices(&[6], &[], &[1, 7]),
        CompactOp::from_slices(&[7], &[], &[6]),
    ];
    let p2_ir = region_from_flat_ops(p2_ops.clone(), 8);
    assert_matches_literal(
        &mut pool,
        &p2_ir,
        &nats(&[1, 10, 0, 200, 0, 0, 1, 0]),
        &Nat::from_u64(19),
        Some(3),
        "l0::dynamic mid-cycle stop",
    );
    let dyn_never = eval_l0_dynamic(
        &[
            CompactOp::from_slices(&[0, 1], &[], &[2, 3]),
            CompactOp::from_slices(&[2], &[], &[0, 1]),
            CompactOp::from_slices(&[3], &[], &[4]),
        ],
        5,
        &nats(&[10, 3, 0, 0, 0]),
        &huge_t,
        Some(0),
        &budget,
    )
    .unwrap();
    assert_eq!(dyn_never.first_zero, StopResult::Never);
    assert!(!dyn_never.terminated);
    assert_eq!(
        dyn_never.values[4],
        Nat::from_u64(3_000_000_000_000_000_000)
    );

    // 6. hierarchy::inductive: T=0, T=1, all-zero, stop at step 1, and T=10^18 Never invariant.
    // Call with body (2 -> 3) adds 1 per pass from timer 0 (constant 1), restored by (1 -> 0).
    let hier_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![2],
                smallvec![],
                smallvec![3],
            ))],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
        Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![4])),
    ];
    let (h_pid, h_order) = encode(&hier_tree, &Limits::default()).unwrap();
    let h_ir = pool.analyze(&h_pid, &Limits::default(), None).unwrap();
    let pos0 = h_order.iter().position(|&o| o == 0).unwrap();
    let pos3 = h_order.iter().position(|&o| o == 3).unwrap();
    let pos5 = h_order.iter().position(|&o| o == 5).unwrap();

    for t in [0u64, 1, 5] {
        aml(
            &mut pool,
            &h_ir,
            &vec![Nat::ZERO; h_ir.width],
            t,
            Some(pos0),
        );
        let mut h_init = vec![Nat::ZERO; h_ir.width];
        (h_init[pos0], h_init[pos5]) = (Nat::from_u64(1), Nat::from_u64(7));
        aml(&mut pool, &h_ir, &h_init, t, Some(pos5));
    }

    // Unstopped Never invariant at T = 10^18 on write-only counter pos3 (starts > 0).
    let mut h_never_init = vec![Nat::ZERO; h_ir.width];
    h_never_init[pos0] = Nat::from_u64(1);
    h_never_init[pos3] = Nat::from_u64(9);
    let h_huge = pool
        .evaluate(&h_ir, &h_never_init, &huge_t, Some(pos3))
        .unwrap();
    assert!(!h_huge.terminated);
    assert_eq!(h_huge.first_zero, StopResult::Never);
    assert_eq!(h_huge.steps, huge_t);

    // Also check literal parity for T=10^18 on cyclic D0 (Brent completes in O(1) steps).
    let cyc_ir = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[1]),
            CompactOp::from_slices(&[1], &[], &[2]),
            CompactOp::from_slices(&[2], &[], &[0]),
        ],
        3,
    );
    assert_matches_literal(
        &mut pool,
        &cyc_ir,
        &nats(&[4, 7, 11]),
        &huge_t,
        Some(0),
        "cyclic D0 10^18 vs literal Brent",
    );
}

fn add_cyc(ops: &mut Vec<CompactOp>, off: u32, len: u32) {
    for i in (0..len).rev() {
        ops.push(CompactOp::from_slices(
            &[off + i],
            &[],
            &[off + (i + 1) % len],
        ));
    }
}

fn aml(p: &mut Pool, ir: &blind_ir::RegionIr, x0: &[Nat], t: u64, sv: Option<usize>) {
    assert_matches_literal(p, ir, x0, &Nat::from_u64(t), sv, "audit");
}

#[test]
fn l0_pair_budget_stop_hi_never_and_cascaded_multipair() {
    let (cop, pair) = (CompactOp::from_slices, try_eval_synchronized_pair);
    let mut b16 = tight_budget();
    b16.max_value_bits = Some(16);
    let g_ops = vec![
        cop(&[0, 1], &[], &[2]),
        cop(&[2], &[], &[0, 1]),
        cop(&[3], &[], &[4, 5]),
        cop(&[4], &[], &[0, 1]),
        cop(&[5], &[], &[3]),
    ];
    let ok_in = nats(&[1, (1 << 16) - 250, 0, 200, 0, 0]);
    let ok = pair(&g_ops, 6, &ok_in, &Nat::ONE, None, &b16, true)
        .unwrap()
        .unwrap();
    assert_eq!(ok.values[1], Nat::from_u64((1 << 16) - 50));
    assert!(matches!(
        pair(&g_ops, 6, &ok_in, &Nat::from_u64(2), None, &b16, true),
        Err(EvalError::Budget(_))
    ));

    let (t_huge, b_def) = (Nat::from_u64(1_000_000_000_000), BitBudget::default());
    let sr = pair(
        &g_ops,
        6,
        &nats(&[1, 9, 0, 0, 0, 0]),
        &t_huge,
        Some(1),
        &b_def,
        true,
    )
    .unwrap()
    .unwrap();
    assert!(
        !sr.terminated && sr.first_zero == StopResult::Never && sr.values[1] == Nat::from_u64(9)
    );

    let c_ops = vec![
        cop(&[0, 1], &[], &[4]),
        cop(&[4], &[], &[0, 1]),
        cop(&[2, 3], &[], &[0, 1]),
    ];
    let c_ir = region_from_flat_ops(c_ops.clone(), 5);
    let mut pool = Pool::default();
    for u in [[5u64, 5, 3, 3, 1], [12, 4, 2, 9, 0], [3, 11, 8, 2, 4]] {
        for sv in [None, Some(0), Some(1), Some(2), Some(3), Some(4)] {
            aml(&mut pool, &c_ir, &nats(&u), 17, sv);
        }
    }
    let big = eval_l0_collaborative(
        &c_ops,
        5,
        &nats(&[3, 11, 8, 2, 4]),
        &t_huge,
        Some(1),
        &b_def,
        true,
    )
    .unwrap();
    assert!(
        !big.terminated
            && big.first_zero == StopResult::Never
            && big.values[1] == Nat::from_u64(17)
    );
}

#[test]
fn d0_crt_huge_dormancy_early_stop_and_impossible() {
    let (budget, t_huge) = (BitBudget::default(), Nat::from_u64(1_000_000_000_000));
    let (mut ops, mut init, mut off, mut trig) = (Vec::new(), vec![Nat::ZERO; 48], 0u32, 0u64);
    for len in [4u32, 6, 8, 12, 14] {
        init[(off + 1) as usize] = Nat::ONE;
        add_cyc(&mut ops, off, len);
        trig |= 1u64 << (off + len - 1);
        off += len;
    }
    let woken = GuardFlowPlan::new(ops.clone(), 48)
        .evaluate_until_conjunctions(&init, &t_huge, None, &budget, &[trig])
        .unwrap();
    assert!(woken.triggered && woken.eval.steps == Nat::from_u64(15_014));

    let mut early_ops = ops;
    early_ops.push(CompactOp::from_slices(&[45], &[], &[46]));
    init[45] = Nat::ONE;
    let st = GuardFlowPlan::new(early_ops, 48)
        .evaluate_until_conjunctions(&init, &t_huge, Some(45), &budget, &[trig])
        .unwrap();
    assert!(!st.triggered && st.eval.terminated);
    assert_eq!(st.eval.first_zero, StopResult::Found(Nat::ONE));

    let (mut cols, mut sm, mut co, mut pt) = (vec![0u64; 39], 0u64, 0usize, 0u64);
    for len in [3usize, 5, 7, 11, 13] {
        sm |= 1u64 << co;
        for i in 0..len {
            cols[co + i] = 1u64 << (co + (i + 1) % len);
        }
        pt |= 1u64 << (co + len - 1);
        co += len;
    }
    let reach = cols.into_iter().map(MaskKey::from_u64).collect();
    let smat = SupportMatrix {
        width: 39,
        cols_reach: reach,
        hash: SupportHash([0; 16]),
    };
    let plan = ComponentOrbitPlan::from_support_u64(&smat, 39, sm).unwrap();
    assert_eq!(
        plan.earliest_any_event_u128(1_000_000_000_000, 1_000_000_050_000, None, 0, &[pt]),
        CrtQueryResult128::HitAt(1_000_000_006_004)
    );

    let mut bops = vec![
        CompactOp::from_slices(&[34, 35], &[], &[36]),
        CompactOp::from_slices(&[37], &[14, 32], &[35]),
    ];
    add_cyc(&mut bops, 0, 15);
    add_cyc(&mut bops, 15, 19);
    let mut bi = vec![Nat::ZERO; 38];
    (bi[0], bi[15], bi[34], bi[37]) = (Nat::ONE, Nat::ONE, Nat::from_u64(9), Nat::ONE);
    let bad = eval_l0_collaborative(&bops, 38, &bi, &t_huge, Some(34), &budget, true).unwrap();
    assert!(
        !bad.terminated
            && bad.first_zero == StopResult::Never
            && bad.values[34] == Nat::from_u64(9)
    );
}

#[test]
fn hierarchy_lift_guarded_stripping_budget_and_tiny_ram() {
    let mut pool = Pool::new(PoolConfig {
        bit_budget: tight_budget(),
        max_ram_bytes: 2048,
        ..PoolConfig::default()
    });
    let r = |s: &[u32], g: &[u32], t: &[u32]| Node::Ordinary(Row::new(s, g, t));
    let c = |t: u32, g: &[u32], cv: &[u32], b: Vec<Node>| Node::Call {
        header: Row::new(&[t][..], g, cv),
        body: b,
    };
    let tree = vec![
        c(2, &[4], &[5], vec![r(&[0], &[], &[1]), r(&[1], &[], &[0])]),
        r(&[6], &[], &[2, 7]),
        r(&[7], &[], &[6]),
        r(&[3, 8], &[], &[9]),
        r(&[9], &[], &[8]),
        c(
            6,
            &[],
            &[],
            vec![r(&[10], &[], &[11]), r(&[11], &[], &[10])],
        ),
    ];
    let (pid, ord) = encode(&tree, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: u32| ord.iter().position(|&x| x == v).unwrap();
    for gv in [0u64, 1] {
        let mut init = vec![Nat::ZERO; ir.width];
        for (v, val) in [(0, 5), (3, 20), (4, gv), (6, 3), (8, 2), (10, 7)] {
            init[pos(v)] = Nat::from_u64(val);
        }
        aml(&mut pool, &ir, &init, 13, Some(pos(3)));
    }
    let l1_tree = vec![
        r(&[2], &[], &[3, 6]),
        r(&[6], &[], &[2]),
        c(3, &[], &[], vec![r(&[0], &[], &[1, 7]), r(&[7], &[], &[1])]),
        r(&[4, 0], &[], &[5]),
        r(&[5], &[], &[0]),
    ];
    let (l1_pid, l1_ord) = encode(&l1_tree, &Limits::default()).unwrap();
    let l1_ir = pool.analyze(&l1_pid, &Limits::default(), None).unwrap();
    assert_eq!(
        classify_hierarchy_kind(&l1_ir),
        HierarchyClass::ConstantTimerLinear
    );
    let p1 = |v: u32| l1_ord.iter().position(|&x| x == v).unwrap();
    let mut l1_init = vec![Nat::ZERO; l1_ir.width];
    for (v, val) in [(0, 5), (1, 2), (2, 3), (4, 20)] {
        l1_init[p1(v)] = Nat::from_u64(val);
    }
    aml(&mut pool, &l1_ir, &l1_init, 15, Some(p1(4)));
    l1_init[p1(4)] = Nat::from_u64(1 << 25);
    let err = try_eval_l1_resource_loop(
        &mut pool,
        &l1_ir,
        &l1_init,
        &Nat::from_u64(100),
        Some(p1(4)),
    );
    assert!(matches!(err, Err(EvalError::Budget(_))));
    pool.enforce_budget();
    assert!(pool.stats().tracked_bytes <= 2048);
}

#[test]
fn synth_leaf_relay_pure_d0_tight_budget_and_tiny_ram() {
    let cfg = PoolConfig {
        bit_budget: tight_budget(),
        max_ram_bytes: 2048,
        ..Default::default()
    };
    let (mut pool, d0, can) = (Pool::new(cfg), Limits::d0(), Limits::default());
    let syn =
        synthesize_matrix(&NatMatrix::from_dense(2, 2, nats(&[1, 1024, 0, 1])), None).unwrap();
    let ir_s = pool.analyze(&syn.pid, &d0, None).unwrap();
    let mut sx = vec![Nat::ZERO; ir_s.width];
    (sx[syn.indexmap[0] as usize], sx[syn.indexmap[1] as usize]) =
        (Nat::from_u64(3), Nat::from_u64(5));
    aml(&mut pool, &ir_s, &sx, 1, None);
    let lm = parse_leaf_matrix("lm(width=2) { if v0 ? [[0,1],[1,1]] : [[1,0],[0,1]] }").unwrap();
    let lsyn = synthesize_leaf_matrix(&lm, None).unwrap();
    let ir_l = pool.analyze(&lsyn.pid, &d0, None).unwrap();
    let mut lx = vec![Nat::ZERO; ir_l.width];
    (lx[lsyn.indexmap[0] as usize], lx[lsyn.indexmap[1] as usize]) =
        (Nat::from_u64(2), Nat::from_u64(3));
    aml(&mut pool, &ir_l, &lx, 5, Some(lsyn.indexmap[0] as usize));
    let mut rops = vec![
        CompactOp::from_slices(&[13], &[2, 11], &[14]),
        CompactOp::from_slices(&[13], &[], &[12]),
        CompactOp::from_slices(&[12], &[1, 5], &[13]),
    ];
    for (o, l) in [(0, 3), (3, 4), (7, 5)] {
        add_cyc(&mut rops, o, l);
    }
    let mut ri = vec![Nat::ZERO; 15];
    (ri[0], ri[3], ri[7], ri[12]) = (Nat::ONE, Nat::ONE, Nat::ONE, Nat::ONE);
    aml(
        &mut pool,
        &region_from_flat_ops(rops, 15),
        &ri,
        20,
        Some(14),
    );
    let e: &[u32] = &[];
    let r = |s: &[u32], t: &[u32]| Node::Ordinary(Row::new(s, e, t));
    let p_tree = vec![Node::Call {
        header: Row::new(&[2][..], e, e),
        body: vec![r(&[0], &[1]), r(&[1], &[0])],
    }];
    let ir_p = pool
        .analyze(&encode(&p_tree, &can).unwrap().0, &can, None)
        .unwrap();
    assert_eq!(classify_hierarchy_kind(&ir_p), HierarchyClass::PureD0Tree);
    aml(&mut pool, &ir_p, &nats(&[3, 5, 2]), 10, Some(0));
    sx[syn.indexmap[1] as usize] = Nat::from_u64(1 << 20);
    assert!(matches!(
        pool.evaluate(&ir_s, &sx, &Nat::from_u64(2), None),
        Err(EvalError::Budget(_))
    ));
    pool.enforce_budget();
    assert!(pool.stats().tracked_bytes <= 2048);
}
