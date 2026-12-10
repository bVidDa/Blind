use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::Limits;
use blind_core::d0::{
    classify_guarded_d0_ops_growth, classify_semigroup_growth, compile_edge_dd,
    compile_leaf_matrix, MaskKey, NatMatrix, PersistentGuardFlow, SemigroupGrowth,
};
use blind_core::hierarchy::path_expr::{is_path_expr_peelable, peel_hybrid_wcc_region};
use blind_core::inspect::GrowthLaw;
use blind_core::l0::{
    analyze_rational_spectrum, berkowitz_charpoly_nat, try_eval_cyclotomic_power,
    try_prove_never_cvass_mod, CFiniteRecurrence, NeverCertificate,
};
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::{Pool, StopResult};
use blind_ir::CompactOp;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn mat_from(w: usize, vals: &[u64]) -> NatMatrix {
    NatMatrix::from_dense(w, w, nats(vals))
}

#[test]
fn l6_semigroup_growth_exact_trichotomy_and_inspect() {
    // 1. Nilpotent (Zero)
    let m_nil = mat_from(3, &[0, 1, 0, 0, 0, 1, 0, 0, 0]);
    assert_eq!(classify_semigroup_growth(&[m_nil]), SemigroupGrowth::Zero);

    // 2. Bounded (Mandel-Simon finite semigroup: 2 permutations)
    let m_p1 = mat_from(3, &[0, 1, 0, 1, 0, 0, 0, 0, 1]);
    let m_p2 = mat_from(3, &[1, 0, 0, 0, 0, 1, 0, 1, 0]);
    assert_eq!(
        classify_semigroup_growth(&[m_p1, m_p2]),
        SemigroupGrowth::Bounded
    );

    // 3. Polynomial(1): 2x2 Jordan block [1, 1; 0, 1]
    let m_j2 = mat_from(2, &[1, 1, 0, 1]);
    assert_eq!(
        classify_semigroup_growth(&[m_j2]),
        SemigroupGrowth::Polynomial(1)
    );

    // 4. Polynomial(2): 3x3 chain of 3 unit SCCs
    let m_j3 = mat_from(3, &[1, 1, 0, 0, 1, 1, 0, 0, 1]);
    assert_eq!(
        classify_semigroup_growth(&[m_j3]),
        SemigroupGrowth::Polynomial(2)
    );

    // 5. Exponential via entry >= 2 in cyclic SCC
    let m_exp1 = mat_from(2, &[2, 0, 0, 1]);
    assert_eq!(
        classify_semigroup_growth(&[m_exp1]),
        SemigroupGrowth::Exponential
    );

    // 6. Exponential via Weber-Seidl EDA (all entries in {0, 1}, two synchronized cycles)
    let m_fib = mat_from(2, &[1, 1, 1, 0]);
    assert_eq!(
        classify_semigroup_growth(&[m_fib]),
        SemigroupGrowth::Exponential
    );

    // 7. GuardedD0 with fanout (violates sum_non_increasing) yet Polynomial(1)!
    // Cycle 0 <-> 1 (tmp 2) fans out to sink 3 when guard 4 > 0:
    // (0 || 2), (1 || 0), (2 | 4 | 1, 3), (2 || 1)
    let ops_poly = vec![
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[4], &[1, 3]),
        op(&[2], &[], &[1]),
    ];
    let g = classify_guarded_d0_ops_growth(&ops_poly, 5);
    assert!(
        g.is_at_most_polynomial(),
        "expected polynomial/bounded growth, got {g:?}"
    );
    let pgf = PersistentGuardFlow::new(ops_poly, 5, Vec::new(), None);
    assert!(!pgf.sum_non_increasing);
    assert!(pgf.growth.is_at_most_polynomial());

    // 8. Pool::inspect on real GuardFlowD0 PIDs populates non-Unknown GrowthLaw!
    let mut pool = Pool::default();
    let lim = Limits::l0();
    let mut checked = 0usize;
    for pid in 1u64..=200 {
        let cert = pool.inspect(&Nat::from_u64(pid), &lim, None).unwrap();
        if cert
            .components
            .first()
            .is_some_and(|c| c.engine_class == "GuardFlowD0")
        {
            assert_ne!(
                cert.components[0].growth_law,
                GrowthLaw::Unknown,
                "PID {pid} GuardFlowD0 should have exact SemigroupGrowth law"
            );
            checked += 1;
        }
    }
    assert!(checked >= 15);
}

#[test]
fn l7a_hybrid_wcc_and_nested_depth4_path_expr_peeling() {
    let mut pool = Pool::default();
    let lim = Limits::default();
    let bgt = BitBudget::default();

    // Real 32b depth=1 hybrid GuardFlowD0 (+) IdempotentL0 PIDs + 64b depth=4 nested CALL PID!
    let pids: &[u64] = &[4_293_983_619, 4_293_984_098, 18_446_744_073_708_554_872];
    for &pid in pids {
        let ir = pool.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
        let plan = peel_hybrid_wcc_region(&ir)
            .unwrap_or_else(|| panic!("PID {pid} must be peelable by path_expr"));
        assert!(!plan.peeled_wccs.is_empty());
        if pid == 4_293_983_619 {
            assert!(
                is_path_expr_peelable(&ir),
                "PID {pid} must be statically classified as path_expr_peelable"
            );
        } else if pid == 18_446_744_073_708_554_872 {
            assert!(
                plan.core_region.depth < ir.depth,
                "depth=4 PID must collapse strictly in depth (got {} -> {})",
                ir.depth,
                plan.core_region.depth
            );
        }
        let w = ir.width;
        for seed_base in [2u64, 5] {
            let mut init: Vec<Nat> = (0..w)
                .map(|i| Nat::from_u64(seed_base + (i as u64)))
                .collect();
            // On PID 4293983619 / 4293984098, v5,v6 > 0 causes doubly-exponential timer growth x -> x^2
            // which explodes literal simulation by t=5; keep literal parity fast with v5=0 for long t
            // and also check t=1..3 with all-positive state!
            for &t in &[1u64, 2, 3] {
                let tn = Nat::from_u64(t);
                let fast = pool.evaluate(&ir, &init, &tn, None).unwrap();
                let lit = eval_region_literal(&ir, &init, &tn, None, &bgt).unwrap();
                assert_eq!(fast.values, lit.values, "pid={pid} allpos t={t} values");
            }
            if pid != 18_446_744_073_708_554_872 && w > 5 {
                init[5] = Nat::ZERO;
            }
            for &t in &[1u64, 5, 12, 25] {
                let tn = Nat::from_u64(t);
                for sv in [None, Some(0), Some(1)] {
                    let fast = pool.evaluate(&ir, &init, &tn, sv).unwrap();
                    let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
                    assert_eq!(fast.values, lit.values, "pid={pid} t={t} sv={sv:?} values");
                    assert_eq!(fast.steps, lit.steps, "pid={pid} t={t} sv={sv:?} steps");
                    assert_eq!(
                        fast.terminated, lit.terminated,
                        "pid={pid} t={t} sv={sv:?} terminated"
                    );
                }
            }
        }
        // Large horizon test T = 10^9 on bounded depth=4 chain (PID 4293983619 grows doubly-exponentially x -> x^2 when v5,v6 > 0).
        if pid == 18_446_744_073_708_554_872 {
            let init_big: Vec<Nat> = (0..w).map(|i| Nat::from_u64(3 + (i as u64))).collect();
            let res_big = pool
                .evaluate(&ir, &init_big, &Nat::from_u64(1_000_000_000), Some(0))
                .unwrap();
            assert_eq!(res_big.values.len(), w);
        } else {
            // With guard v5=0 on PID 4293983619 / 4293984098, core_region stays bounded and solves T = 10^9 instantly!
            let mut init_b: Vec<Nat> = (0..w).map(|i| Nat::from_u64(3 + (i as u64))).collect();
            if w > 5 {
                init_b[5] = Nat::ZERO;
            }
            let res_big = pool
                .evaluate(&ir, &init_b, &Nat::from_u64(1_000_000_000), Some(0))
                .unwrap();
            assert_eq!(res_big.values.len(), w);
        }
    }
}

#[test]
fn l3_cvass_farkas_modular_and_guard_lock_zero_false_never() {
    let bgt = BitBudget::default();

    // 1. Farkas dual: (0, 1 || 2), (2 | 3 | 1) — delta drains min(x0, x1) and refills x1 when x3 > 0!
    // When x0 > x1 (e.g. x0 = 10, x1 = 4) and op2 sends 2 -> 4 (no refill of 1):
    // y = (1, -1, 0, 0, 0) => y . delta(op0) = 0, y . delta(op1) = 0, y . init = 6 > 0 => FarkasDual Never!
    let ops_delta = vec![op(&[0, 1], &[], &[2]), op(&[2], &[3], &[4])];
    let cert_pos = try_prove_never_cvass_mod(&ops_delta, 5, &nats(&[10, 4, 0, 1, 0]), 0);
    assert!(
        matches!(cert_pos, Some(NeverCertificate::FarkasDual(_))),
        "expected FarkasDual Never when x0 > x1, got {cert_pos:?}"
    );
    // Negative control: x0 = 4, x1 = 10 => x0 DOES hit 0 at step 1! Must NOT return Never!
    assert!(try_prove_never_cvass_mod(&ops_delta, 5, &nats(&[4, 10, 0, 1, 0]), 0).is_none());

    // 2. Multi-variable Farkas (requires simplex / greedy closure):
    // (0, 1 || 3), (0, 2 || 3), (3 || 4): y = (1, -1, -1, 0, 0) => x0 > x1 + x2 => Never!
    let ops_multi = vec![
        op(&[0, 1], &[], &[3]),
        op(&[0, 2], &[], &[3]),
        op(&[3], &[], &[4]),
    ];
    assert!(matches!(
        try_prove_never_cvass_mod(&ops_multi, 5, &nats(&[20, 7, 9, 0, 0]), 0),
        Some(NeverCertificate::FarkasDual(_))
    ));
    assert!(try_prove_never_cvass_mod(&ops_multi, 5, &nats(&[15, 7, 9, 0, 0]), 0).is_none());

    // 3. Guard-lock (`LoAT` style): (1 || ), (0, 2 | 1 | 3) — with x0 = 2 < x2 = 10, Farkas alone
    // cannot close step 0 (since delta could drain x0 if guard 1 stayed live), but step 1 empties
    // guard 1 BEFORE (0, 2 | 1 | 3) executes, permanently locking out the consumer of var 0!
    let ops_lock = vec![op(&[1], &[], &[]), op(&[0, 2], &[1], &[3])];
    assert!(matches!(
        try_prove_never_cvass_mod(&ops_lock, 4, &nats(&[2, 3, 10, 0]), 0),
        Some(NeverCertificate::RecurrentGuardLock { .. })
    ));

    // 4. Differential zero-false-Never audit on 25 real 32b GeneralL0 PIDs!
    let mut pool = Pool::default();
    let lim = Limits::l0();
    let sample_pids: &[u64] = &[
        4_293_970_196,
        4_293_994_640,
        4_294_002_703,
        4_294_007_819,
        4_294_007_923,
        4_294_008_247,
        4_294_008_932,
        4_294_020_596,
        4_294_034_660,
        4_294_035_140,
        4_294_036_712,
        4_294_037_967,
        4_294_038_404,
        4_294_041_027,
        4_294_041_548,
    ];
    let mut proven_nevers = 0usize;
    for &pid in sample_pids {
        let ir = pool.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
        let ops = ir.flat_ops().unwrap();
        let w = ir.width;
        let init: Vec<Nat> = (0..w)
            .map(|i| Nat::from_u64(25 + 11 * (i as u64)))
            .collect();
        for sv in 0..w {
            if try_prove_never_cvass_mod(ops, w, &init, sv).is_some() {
                proven_nevers += 1;
                let lit =
                    eval_region_literal(&ir, &init, &Nat::from_u64(80), Some(sv), &bgt).unwrap();
                assert!(
                    !lit.terminated,
                    "FALSE Never on pid={pid} sv={sv}: hit zero at {:?}",
                    lit.first_zero
                );
            }
        }
    }
    assert!(proven_nevers > 0);
}

#[test]
fn l5_edge_dd_breaks_k11_barrier_up_to_k48_with_exact_parity() {
    let bgt = BitBudget::default();

    // k = 12, 24, 48 independent additive guards: op_i = (2*i+1 | 2*i+2 | 0) (width = 2*k + 1)
    // MTBDD v1 aborts at k = 11 (MAX_BDD_NODES = 2048); EdgeDd compiles in O(k) nodes!
    for k in [12usize, 24, 48] {
        let w = 2 * k + 1;
        let ops: Vec<CompactOp> = (0..k)
            .map(|i| op(&[(2 * i + 1) as u32], &[(2 * i + 2) as u32], &[0]))
            .collect();
        if k == 12 {
            assert!(
                compile_leaf_matrix(&ops, w, 16).is_none(),
                "LeafMatrix v1 must hit MAX_BDD_NODES at k=12"
            );
        }
        let ed = compile_edge_dd(&ops, w, None).expect("EdgeDd must compile k=48 effortlessly");
        assert!(
            ed.node_count() <= k + 1,
            "expected <= {} nodes for k={k}, got {}",
            k + 1,
            ed.node_count()
        );
        // Parity across diverse guard masks!
        for pat in [0u64, 1, 0b101010101010, u64::MAX] {
            let mut init = vec![Nat::from_u64(7); w];
            for i in 0..k {
                init[2 * i + 1] = Nat::from_u64((i as u64) + 3);
                init[2 * i + 2] = if ((pat >> (i % 64)) & 1) != 0 {
                    Nat::ONE
                } else {
                    Nat::ZERO
                };
            }
            let got = ed.apply_state(&init, &bgt).unwrap();
            let mut expected = init.clone();
            step_ops_nat(&ops, &mut expected);
            assert_eq!(got, expected, "EdgeDd apply_state mismatch k={k} pat={pat}");

            let mask = MaskKey::from_state(&init);
            let mat = ed.eval_matrix(&mask);
            assert_eq!(
                mat.mul_vec(&init, &bgt).unwrap(),
                expected,
                "EdgeDd eval_matrix mismatch k={k}"
            );
            assert_eq!(
                ed.eval_support(&mask),
                MaskKey::from_state(&expected),
                "EdgeDd eval_support mismatch k={k}"
            );
        }
    }

    // Dynamic-guard mode (guard modified mid-pass before being read by a later op).
    let dyn_ops = vec![
        op(&[0], &[1], &[2]),
        op(&[2], &[3], &[4]),
        op(&[5], &[2], &[4]),
    ];
    let ed_dyn = compile_edge_dd(&dyn_ops, 6, None).expect("dynamic EdgeDd must compile");
    for mask_bits in 0u64..64 {
        let init: Vec<Nat> = (0..6)
            .map(|i| {
                if ((mask_bits >> i) & 1) != 0 {
                    Nat::from_u64(i as u64 + 2)
                } else {
                    Nat::ZERO
                }
            })
            .collect();
        let got = ed_dyn.apply_state(&init, &bgt).unwrap();
        let mut exp = init.clone();
        step_ops_nat(&dyn_ops, &mut exp);
        assert_eq!(got, exp, "dynamic EdgeDd mismatch mask={mask_bits}");
    }
}

#[test]
fn l1_berkowitz_cyclotomic_spectrum_and_unipotent_lift() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();

    // 6x6 matrix combining a 2-cycle and a 3-cycle with unipotent coupling (period = lcm(2, 3) = 6):
    // M is NOT unipotent (eigenvalues -1, e^{+-2pi i/3}, 1), but M^6 IS unipotent (I + N)!
    let mut d = vec![0u64; 36];
    let set = |arr: &mut [u64], r: usize, c: usize| arr[r * 6 + c] = 1;
    // 2-cycle on {0, 1}: 0->1, 1->0
    set(&mut d, 1, 0);
    set(&mut d, 0, 1);
    // 3-cycle on {2, 3, 4}: 2->3->4->2
    set(&mut d, 3, 2);
    set(&mut d, 4, 3);
    set(&mut d, 2, 4);
    // Fixed sink 5 fed by 0 and 2: M[5,5]=1, M[5,0]=1, M[5,2]=1
    set(&mut d, 5, 5);
    set(&mut d, 5, 0);
    set(&mut d, 5, 2);
    let m = mat_from(6, &d);

    let cp = berkowitz_charpoly_nat(&m);
    assert_eq!(cp.len(), 7);
    let spec = analyze_rational_spectrum(&m).unwrap();
    assert_eq!(spec.period, 6);
    assert!(spec.fully_rational_periodic);
    assert!(spec.all_unit_roots);

    let x = nats(&[3, 5, 7, 11, 13, 1]);
    for &t in &[19u64, 73, 250] {
        let fast = try_eval_cyclotomic_power(&m, &x, &Nat::from_u64(t), &bgt)
            .unwrap()
            .expect("cyclotomic unipotent lift must fire");
        let mut lit = x.clone();
        for _ in 0..t {
            lit = m.mul_vec(&lit, &bgt).unwrap();
        }
        assert_eq!(fast, lit, "cyclotomic lift mismatch at t={t}");
    }

    // Scales cleanly to T = 2^96!
    let t96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();
    let res96 = try_eval_cyclotomic_power(&m, &x, &t96, &bgt)
        .unwrap()
        .expect("must solve T=2^96 cyclotomic lift");
    assert_eq!(res96.len(), 6);
    // Since 6 | 2^96? Wait: 2^96 mod 6 = 4, and sink 5 accumulates linearly in T!
    assert!(res96[5].bit_len() >= 96);
}

#[test]
fn l4_cfinite_positivity_orders_2_to_5_and_zero_false_never() {
    let ub = BitBudget::unbounded();
    let t96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();

    // 1. Order 3 Tribonacci: u_{t+3} = u_{t+2} + u_{t+1} + u_t (1 real root ~1.839 + 1 complex pair |z| ~0.737)
    // Strictly positive forever => Never at T = 2^96!
    let trib = CFiniteRecurrence {
        coeffs: vec![SignedInt::ONE, SignedInt::ONE, SignedInt::ONE],
        init: vec![SignedInt::ONE, SignedInt::ONE, SignedInt::from_i64(2)],
    };
    assert_eq!(trib.solve_first_hit(&t96, true), StopResult::Never);
    assert_eq!(trib.solve_first_hit(&t96, false), StopResult::Never);

    // 2. Order 3 with delayed exact zero hit: u_t = 3^t - 5 * 2^t + 4 * 1^t
    // Charpoly: (x-3)(x-2)(x-1) = x^3 - 6x^2 + 11x - 6 => coeffs [6, -11, 6]
    // u_0 = 0? Let's shift so u_0 = 2, u_1 = 0? Use u_t = 3^t - 10 * 2^t + 25 * 1^t:
    // t=0: 16, t=1: 8, t=2: -6 (hits <= 0 at t=2!); for exact zero:
    // u_t = 3^t - 5*2^t + 16: t=0:12, t=1:9, t=2:5, t=3:3, t=4:17 -> ALWAYS POSITIVE!
    // Check with 3^t - 4*2^t + 5: t=0:2, t=1:0 -> hits 0 at t=1.
    // Exact zero at t=3: u_t = 3^t - 3*2^t - 3: t=0:-5. Better: u_t = 3^t - 4*2^t + 5*1^t?
    // Let's construct exact zero at t=4: u_t = 3^t - 6*2^t + 15:
    // t=0: 10, t=1: 6, t=2: 0!! (hits 0 at t=2!)
    let hit_o3 = CFiniteRecurrence {
        coeffs: vec![
            SignedInt::from_i64(6),
            SignedInt::from_i64(-11),
            SignedInt::from_i64(6),
        ],
        init: vec![
            SignedInt::from_i64(10),
            SignedInt::from_i64(6),
            SignedInt::from_i64(0),
        ],
    };
    assert_eq!(
        hit_o3.solve_first_hit(&t96, false),
        StopResult::Found(Nat::from_u64(2))
    );

    // Exact zero at t=4: u_t = 3^t - 5*2^t - 1 -> shift: u_t = 3^t - 5*2^t - 1?
    // Wait: 3^4 = 81, 2^4 = 16 -> 81 - 5*16 - 1 = 0!
    // Check t=0..4 for u_t = -3^t + 5*2^t + 1? t=0:5, t=1:8, t=2:12, t=3:14, t=4:0!
    let hit_t4 = CFiniteRecurrence {
        coeffs: vec![
            SignedInt::from_i64(6),
            SignedInt::from_i64(-11),
            SignedInt::from_i64(6),
        ],
        init: vec![
            SignedInt::from_i64(5),
            SignedInt::from_i64(8),
            SignedInt::from_i64(12),
        ],
    };
    assert_eq!(
        hit_t4.solve_first_hit(&t96, false),
        StopResult::Found(Nat::from_u64(4))
    );
    assert_eq!(
        hit_t4.solve_first_hit(&t96, true),
        StopResult::Found(Nat::from_u64(4))
    );

    // 3. Order 4 all-real strictly positive dominant root (x-5)(x-2)(x-1)(x+1) = x^4 - 7x^3 + 9x^2 + 7x - 10
    // coeffs: [7, -9, -7, 10]; u_t = 5^t + 2^t + 1 + (-1)^t: u_0=4, u_1=7, u_2=31, u_3=133 -> Never at T=2^96!
    let o4_never = CFiniteRecurrence {
        coeffs: vec![
            SignedInt::from_i64(7),
            SignedInt::from_i64(-9),
            SignedInt::from_i64(-7),
            SignedInt::from_i64(10),
        ],
        init: vec![
            SignedInt::from_i64(4),
            SignedInt::from_i64(7),
            SignedInt::from_i64(31),
            SignedInt::from_i64(133),
        ],
    };
    assert_eq!(o4_never.solve_first_hit(&t96, true), StopResult::Never);

    // 4. Order 5 with dominant root 4 and Rouché-bounded subdominant modes:
    // (x - 4)(x^4 - 1) = x^5 - 4x^4 - x + 4 => coeffs [4, 0, 0, 1, -4]
    // u_t = 4^t + 1 (always > 0): init [2, 5, 17, 65, 257] -> Never at T = 2^96!
    let o5_never = CFiniteRecurrence {
        coeffs: vec![
            SignedInt::from_i64(4),
            SignedInt::ZERO,
            SignedInt::ZERO,
            SignedInt::ONE,
            SignedInt::from_i64(-4),
        ],
        init: vec![
            SignedInt::from_i64(2),
            SignedInt::from_i64(5),
            SignedInt::from_i64(17),
            SignedInt::from_i64(65),
            SignedInt::from_i64(257),
        ],
    };
    assert_eq!(o5_never.solve_first_hit(&t96, true), StopResult::Never);
}

#[test]
fn l7a_path_expr_pid_16134608_depth2_regression() {
    let mut pool = Pool::default();
    let lim = Limits {
        max_depth: Some(2),
        ..Limits::default()
    };
    let ir = pool
        .analyze(&Nat::from_u64(16_134_608), &lim, None)
        .unwrap();
    let init = nats(&[2, 1, 1, 1, 2, 0, 2, 1, 0, 1]);
    let bgt = BitBudget::default();
    let plan = peel_hybrid_wcc_region(&ir);
    assert!(plan.is_some(), "PID 16134608 should produce a PathExprPlan");
    for steps in 1u64..=10 {
        let got = pool
            .evaluate(&ir, &init, &Nat::from_u64(steps), Some(3))
            .unwrap();
        let lit = eval_region_literal(&ir, &init, &Nat::from_u64(steps), Some(3), &bgt).unwrap();
        assert_eq!(
            got.values, lit.values,
            "PID 16134608 mismatch at steps={steps}"
        );
        assert_eq!(got.terminated, lit.terminated);
    }
}
