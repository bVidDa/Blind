use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, EngineClass};
use blind_core::l0::{
    eval_l0_collaborative, is_euclidean_component_closed, is_geometric_component_closed,
    is_parametric_closed_l0, run_l0_simd_census, try_eval_parametric_l0, try_prove_never_geometric,
    EuclideanTerminalKind,
};
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate, ProofError,
};
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp, RegionIr};
use std::sync::Arc;

fn decode_l0(pid: u64) -> (Arc<RegionIr>, Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    let w = ir.width;
    (ir, ops, w)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_literal_parity(pid: u64, init: &[Nat], steps: u64, sv: Option<usize>) {
    let (ir, ops, w) = decode_l0(pid);
    let bgt = BitBudget::default();
    let t = Nat::from_u64(steps);
    let lit = eval_region_literal(&ir, init, &t, sv, &bgt).unwrap();
    let col = eval_l0_collaborative(&ops, w, init, &t, sv, &bgt, true).unwrap();
    assert_eq!(
        col.values, lit.values,
        "col values mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
    );
    assert_eq!(
        col.steps, lit.steps,
        "col steps mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
    );
    assert_eq!(
        col.terminated, lit.terminated,
        "col term mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
    );
    if lit.terminated {
        assert_eq!(
            col.first_zero, lit.first_zero,
            "col fz mismatch pid={pid} init={init:?}"
        );
    } else if col.first_zero == blind_core::StopResult::Never {
        // Soundness check: Never MUST NOT hit zero on an extended literal run!
        if let Some(s) = sv {
            let mut st = init.to_vec();
            for k in 0..=(steps.max(120)) {
                assert!(
                    !st[s].is_zero(),
                    "FALSE NEVER on pid={pid} init={init:?} sv={s} hit at k={k}"
                );
                step_ops_nat(&ops, &mut st);
            }
        }
    }
    if let Some(par) = try_eval_parametric_l0(&ops, w, init, &t, sv, &bgt).unwrap() {
        assert_eq!(
            par.values, lit.values,
            "par values mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
        );
        assert_eq!(
            par.steps, lit.steps,
            "par steps mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
        );
        assert_eq!(
            par.terminated, lit.terminated,
            "par term mismatch pid={pid} init={init:?} t={steps} sv={sv:?}"
        );
        if lit.terminated {
            assert_eq!(
                par.first_zero, lit.first_zero,
                "par fz mismatch pid={pid} init={init:?}"
            );
        }
    }
}

#[test]
fn axiom8_pid_1223239_exact_divisibility_and_all_edge_cases() {
    let (ir, ops, w) = decode_l0(1_223_239);
    assert_eq!(w, 3);
    assert_eq!(classify_region_engine(&ir), EngineClass::ParametricClosedL0);
    assert!(is_euclidean_component_closed(&ops, w));
    assert!(is_parametric_closed_l0(&ops, w));

    // Exhaustive divisibility grid: x2 hits 0 iff (a+c) | (b-c) for b >= c > 0.
    let bgt = BitBudget::default();
    let big_t = Nat::from_u64(1_000_000_000_000);
    for a in 0u64..=5 {
        for c in 0u64..=5 {
            for b in 0u64..=18 {
                let init = nats(&[a, b, c]);
                for sv in [None, Some(0), Some(1), Some(2)] {
                    assert_literal_parity(1_223_239, &init, 40, sv);
                }
                if c > 0 && b >= c {
                    let s = a + c;
                    let diff = b - c;
                    let res =
                        eval_l0_collaborative(&ops, w, &init, &big_t, Some(2), &bgt, true).unwrap();
                    if diff % s == 0 {
                        let expected_t = Nat::from_u64(2 + diff / s);
                        assert_eq!(res.first_zero, blind_core::StopResult::Found(expected_t));
                        assert!(res.terminated);
                        assert!(prove_never_certificate(&ops, w, &init, 2, None).is_none());
                    } else {
                        assert_eq!(res.first_zero, blind_core::StopResult::Never);
                        assert!(!res.terminated);
                        let cert = prove_never_certificate(
                            &ops,
                            w,
                            &init,
                            2,
                            Some(&Nat::from_u64(1_223_239)),
                        )
                        .expect("must prove Never when s ∤ (b-c)");
                        verify_proof_certificate(&ops, w, &init, &cert).unwrap();
                    }
                }
            }
        }
    }

    // Specifically check `[1, 3, 2]` sv=2 emits ProofAxiom::EuclideanDivisibility (defeats all 7 prior axioms!).
    let init_132 = nats(&[1, 3, 2]);
    let cert =
        prove_never_certificate(&ops, w, &init_132, 2, Some(&Nat::from_u64(1_223_239))).unwrap();
    assert!(
        matches!(cert.axiom, ProofAxiom::EuclideanDivisibility(_)),
        "got {:?}",
        cert.axiom
    );
    verify_proof_certificate(&ops, w, &init_132, &cert).unwrap();
    let lean = export_lean4_theorem(&ops, w, &init_132, &cert);
    assert!(lean.contains("EuclideanDivisibility"));
}

#[test]
fn axiom8_variants_sinks_ro_guards_guarded_and_sawtooth() {
    // 1) Guarded variant 2449291: x2 [if x1>0] -> x0 freezes at (0,0,s) when r==0!
    let (ir_244, ops_244, w_244) = decode_l0(2_449_291);
    assert_eq!(
        classify_region_engine(&ir_244),
        EngineClass::ParametricClosedL0
    );
    // On [1, 5, 2], s=3, b-c=3 divisible by 3 -> 1223239 hits x2=0 at t=3, whereas 2449291 locks at (0,0,3)!
    let init_div = nats(&[1, 5, 2]);
    assert_literal_parity(2_449_291, &init_div, 25, Some(2));
    let cert_244 = prove_never_certificate(&ops_244, w_244, &init_div, 2, None).unwrap();
    verify_proof_certificate(&ops_244, w_244, &init_div, &cert_244).unwrap();
    // And on non-divisible [1, 4, 2] -> period-2 involution, also Never!
    let init_ndiv = nats(&[1, 4, 2]);
    let cert_244b = prove_never_certificate(&ops_244, w_244, &init_ndiv, 2, None).unwrap();
    verify_proof_certificate(&ops_244, w_244, &init_ndiv, &cert_244b).unwrap();

    // 2) WriteOnlySink extension 1246567 and RO-guard variants 2070823, 2078599, 2350435, 2358211
    for pid in [
        1_246_567u64,
        1_502_851,
        1_526_179,
        2_070_823,
        2_078_599,
        2_094_151,
        2_101_927,
        2_350_435,
        2_358_211,
    ] {
        let (ir, _, w) = decode_l0(pid);
        assert_eq!(
            classify_region_engine(&ir),
            EngineClass::ParametricClosedL0,
            "PID {pid}"
        );
        // Test with RO-guards = 0 AND > 0, sinks = 0 AND > 0
        for g_val in [0u64, 3] {
            let mut init: Vec<Nat> = (0..w)
                .map(|i| Nat::from_u64(if i < 3 { [1, 11, 2][i] } else { g_val }))
                .collect();
            for sv in 0..w {
                assert_literal_parity(pid, &init, 40, Some(sv));
            }
            init[1] = Nat::from_u64(14); // exact multiple / near multiple
            assert_literal_parity(pid, &init, 40, None);
        }
    }

    // 3) Parametric-period sawtooth cycles: PID 1908943 (period 35 on [1,2,100,3], 335 on [1,2,1000,3]) & PID 2945012
    for pid in [1_908_943u64, 2_945_012, 3_294_608, 3_294_998] {
        let (ir, ops, w) = decode_l0(pid);
        assert_eq!(
            classify_region_engine(&ir),
            EngineClass::ParametricClosedL0,
            "PID {pid}"
        );
        let init: Vec<Nat> = [1u64, 2, 100, 3]
            .iter()
            .take(w)
            .copied()
            .map(Nat::from_u64)
            .collect();
        for sv in 0..w {
            assert_literal_parity(pid, &init, 80, Some(sv));
        }
        assert_literal_parity(pid, &init, 80, None);
        if pid == 1_908_943 {
            let c0 = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid))).unwrap();
            let c2 = prove_never_certificate(&ops, w, &init, 2, Some(&Nat::from_u64(pid))).unwrap();
            verify_proof_certificate(&ops, w, &init, &c0).unwrap();
            verify_proof_certificate(&ops, w, &init, &c2).unwrap();
            assert!(
                matches!(c2.axiom, ProofAxiom::EuclideanDivisibility(ref e) if matches!(e.terminal, EuclideanTerminalKind::SawtoothCycle { .. }))
            );
            assert!(prove_never_certificate(&ops, w, &init, 1, None).is_none());
            assert!(prove_never_certificate(&ops, w, &init, 3, None).is_none());
            // Verify t = 10^18 in O(1) matches modular period 35!
            let bgt = BitBudget::default();
            let t18 = Nat::from_u64(1_000_000_000_000_000_000);
            let r18 = eval_l0_collaborative(&ops, w, &init, &t18, Some(2), &bgt, true).unwrap();
            assert_eq!(r18.first_zero, blind_core::StopResult::Never);
            // From t=1 onwards, period is 35: (10^18 - 1) % 35 + 1
            let rem_step = (1_000_000_000_000_000_000u64 - 1) % 35 + 1;
            let r_small =
                eval_region_literal(&ir, &init, &Nat::from_u64(rem_step), None, &bgt).unwrap();
            assert_eq!(
                r18.values, r_small.values,
                "1908943 t=10^18 exact period-35 match"
            );
        }
    }
}

#[test]
fn axiom9_geometric_saturation_1741759_2440309_2292457_and_huge_t() {
    let bgt = BitBudget::default();
    let t18 = Nat::from_u64(1_000_000_000_000_000_000);

    // 1) PID 1741759: x0->x1; (x1,x2)->x0,x3; x3->x0,x2
    let (ir, ops, w) = decode_l0(1_741_759);
    assert_eq!(classify_region_engine(&ir), EngineClass::ParametricClosedL0);
    assert!(is_geometric_component_closed(&ops, w));
    let init = nats(&[1, 1, 100, 1]); // c' = 101, doubles 5->10->20->40->80->160->(202,59,101,0) at t=7, then x1 += 101
    for sv in [None, Some(0), Some(1), Some(2), Some(3)] {
        assert_literal_parity(1_741_759, &init, 30, sv);
    }
    let r18 = eval_l0_collaborative(&ops, w, &init, &t18, Some(0), &bgt, true).unwrap();
    assert_eq!(r18.first_zero, blind_core::StopResult::Never);
    // At t=7: (202, 59, 101, 0). At t=10^18: x1 = 59 + (10^18 - 7) * 101!
    let expected_x1 = Nat::from_u64(59)
        .add_ref(&Nat::from_u64(1_000_000_000_000_000_000 - 7).mul_ref(&Nat::from_u64(101)));
    assert_eq!(
        r18.values,
        vec![
            Nat::from_u64(202),
            expected_x1,
            Nat::from_u64(101),
            Nat::ZERO
        ]
    );
    let cert = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(1_741_759))).unwrap();
    verify_proof_certificate(&ops, w, &init, &cert).unwrap();
    // Direct GeometricSaturation certificate & independent verifier check on [1, 1, 100, 1]
    let gcert = try_prove_never_geometric(&ops, w, &init, 0)
        .expect("must produce GeometricSaturation cert");
    let full_gcert = ProofCertificate {
        pid: Some("1741759".into()),
        width: w,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::GeometricSaturation(gcert),
    };
    verify_proof_certificate(&ops, w, &init, &full_gcert).unwrap();
    let lean = export_lean4_theorem(&ops, w, &init, &full_gcert);
    assert!(lean.contains("GeometricSaturation"));
    // x1 hits 0 at t=1, x3 hits 0 at t=1 -> must NEVER emit Never!
    assert!(prove_never_certificate(&ops, w, &init, 1, None).is_none());
    assert!(prove_never_certificate(&ops, w, &init, 3, None).is_none());

    // 2) Fibonacci-to-saturation 2440309, period-2 affine-drift 2292457, doubling 2778237, 3936416, 4052732, 5158993, 6654901
    for pid in [
        2_440_309u64,
        2_486_965,
        2_292_457,
        2_778_237,
        3_936_416,
        4_052_732,
        5_158_993,
        6_654_901,
    ] {
        let (ir_p, ops_p, w_p) = decode_l0(pid);
        assert_eq!(
            classify_region_engine(&ir_p),
            EngineClass::ParametricClosedL0,
            "PID {pid} must be ParametricClosedL0"
        );
        assert!(
            is_geometric_component_closed(&ops_p, w_p),
            "PID {pid} must be GeometricSaturation"
        );
        for seed in [
            [1u64, 1, 100, 1, 2, 3],
            [1, 2, 3, 100, 0, 5],
            [0, 1, 2, 3, 4, 5],
            [2, 0, 5, 7, 1, 0],
            [1, 100, 2, 3, 7, 11],
        ] {
            let s: Vec<Nat> = seed.iter().take(w_p).copied().map(Nat::from_u64).collect();
            for sv in [None, Some(0), Some(1), Some(2), Some(3)] {
                if sv.is_none_or(|v| v < w_p) {
                    assert_literal_parity(pid, &s, 35, sv);
                }
            }
        }
        // Check t = 10^18 completes cleanly without stall on affine-drift machines!
        {
            let s: Vec<Nat> = [1u64, 1, 100, 1, 2, 3]
                .iter()
                .take(w_p)
                .copied()
                .map(Nat::from_u64)
                .collect();
            let res = eval_l0_collaborative(&ops_p, w_p, &s, &t18, Some(0), &bgt, true).unwrap();
            assert_eq!(res.values.len(), w_p);
            if pid == 2_440_309 || pid == 2_292_457 {
                assert_eq!(res.first_zero, blind_core::StopResult::Never);
                let c =
                    prove_never_certificate(&ops_p, w_p, &s, 0, Some(&Nat::from_u64(pid))).unwrap();
                verify_proof_certificate(&ops_p, w_p, &s, &c).unwrap();
            }
        }
    }
}

#[test]
fn huge_nat_over_2p128_exact_divisibility_and_saturation() {
    let ub = BitBudget::unbounded();
    let pow130 = Nat::from_u64(2).pow_u64_budget(130, &ub).unwrap();
    let a = pow130.add_u64(7);
    let c = pow130.add_u64(11);
    let s = a.add_ref(&c); // 2^131 + 18
    let q = Nat::from_u64(2)
        .pow_u64_budget(129, &ub)
        .unwrap()
        .add_u64(12_345);
    let qs = q.mul_ref(&s);
    let (_, ops_e, w_e) = decode_l0(1_223_239);
    let huge_steps = Nat::from_u64(2).pow_u64_budget(140, &ub).unwrap();

    // Exact multiple: b = c + q*s -> x2 hits 0 at EXACT step 2 + q!
    let init_hit = vec![a.clone(), c.add_ref(&qs), c.clone()];
    let r_hit =
        eval_l0_collaborative(&ops_e, w_e, &init_hit, &huge_steps, Some(2), &ub, true).unwrap();
    assert_eq!(
        r_hit.first_zero,
        blind_core::StopResult::Found(q.add_u64(2))
    );
    assert_eq!(r_hit.values, vec![s.clone(), Nat::ZERO, Nat::ZERO]);
    assert!(prove_never_certificate(&ops_e, w_e, &init_hit, 2, None).is_none());

    // Remainder r = 1 and r = s - 1 -> Never + independently verified certificate in <1ms!
    for rem in [Nat::ONE, s.sub_u64_checked(1).unwrap()] {
        let init_nev = vec![a.clone(), c.add_ref(&qs).add_ref(&rem), c.clone()];
        let r_nev =
            eval_l0_collaborative(&ops_e, w_e, &init_nev, &huge_steps, Some(2), &ub, true).unwrap();
        assert_eq!(r_nev.first_zero, blind_core::StopResult::Never);
        let cert = prove_never_certificate(&ops_e, w_e, &init_nev, 2, None).unwrap();
        assert!(matches!(cert.axiom, ProofAxiom::EuclideanDivisibility(_)));
        verify_proof_certificate(&ops_e, w_e, &init_nev, &cert).unwrap();
    }

    // Huge Nat > 2^128 on PID 1741759: c' = 2^130 + 5, t = 2^135
    let (_, ops_g, w_g) = decode_l0(1_741_759);
    let init_g = vec![Nat::ONE, Nat::ONE, pow130.add_u64(4), Nat::ONE]; // c' = 2^130 + 5
    let t135 = Nat::from_u64(2).pow_u64_budget(135, &ub).unwrap();
    let r_g = eval_l0_collaborative(&ops_g, w_g, &init_g, &t135, Some(0), &ub, true).unwrap();
    assert_eq!(r_g.first_zero, blind_core::StopResult::Never);
    assert_eq!(r_g.values[0], pow130.add_u64(5).mul_ref(&Nat::from_u64(2)));
    assert_eq!(r_g.values[2], pow130.add_u64(5));
    assert!(r_g.values[3].is_zero());
    let cert_g = prove_never_certificate(&ops_g, w_g, &init_g, 0, None).unwrap();
    assert!(matches!(cert_g.axiom, ProofAxiom::GeometricSaturation(_)));
    verify_proof_certificate(&ops_g, w_g, &init_g, &cert_g).unwrap();
}

#[test]
fn proof_certificate_tamper_rejection() {
    // 1) Tamper EuclideanDivisibility cert
    let (_, ops_e, w_e) = decode_l0(1_223_239);
    let init_e = nats(&[1, 3, 2]);
    let cert_e = prove_never_certificate(&ops_e, w_e, &init_e, 2, None).unwrap();
    let mut bad1 = cert_e.clone();
    if let ProofAxiom::EuclideanDivisibility(ref mut ec) = bad1.axiom {
        ec.descent_steps = "999999".into();
    }
    assert_eq!(
        verify_proof_certificate(&ops_e, w_e, &init_e, &bad1),
        Err(ProofError::InvalidEuclideanCertificate)
    );
    // Valid cert for [1,3,2] must FAIL on divisible state [1,5,2]!
    assert_eq!(
        verify_proof_certificate(&ops_e, w_e, &nats(&[1, 5, 2]), &cert_e),
        Err(ProofError::InvalidEuclideanCertificate)
    );
    // Regression 1: forged 0-step SawtoothCycle on halting state [1,2,2] (hits x2=0 at t=2!) MUST fail!
    let mut bad_zero_cycle = cert_e.clone();
    if let ProofAxiom::EuclideanDivisibility(ref mut ec) = bad_zero_cycle.axiom {
        ec.transient_steps = 0;
        ec.descent_steps = "0".into();
        ec.terminal = EuclideanTerminalKind::SawtoothCycle {
            post_steps_1: 0,
            post_steps_2: None,
        };
    }
    assert_eq!(
        verify_proof_certificate(&ops_e, w_e, &nats(&[1, 2, 2]), &bad_zero_cycle),
        Err(ProofError::InvalidEuclideanCertificate)
    );
    // Regression 2: untrusted cert containing i64::MIN must return Err cleanly (no panic)!
    let mut bad_i64_min = cert_e.clone();
    if let ProofAxiom::EuclideanDivisibility(ref mut ec) = bad_i64_min.axiom {
        ec.descent.ineqs = vec![(vec![i64::MIN, 0, 0], false)];
    }
    assert_eq!(
        verify_proof_certificate(&ops_e, w_e, &init_e, &bad_i64_min),
        Err(ProofError::InvalidEuclideanCertificate)
    );

    // 2) Tamper GeometricSaturation cert (direct ProofAxiom::GeometricSaturation)
    let (_, ops_g, w_g) = decode_l0(1_741_759);
    let init_g = nats(&[1, 1, 100, 1]);
    let gcert = try_prove_never_geometric(&ops_g, w_g, &init_g, 0).unwrap();
    let cert_g = ProofCertificate {
        pid: Some("1741759".into()),
        width: w_g,
        stop_var: 0,
        initial: init_g.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_g.len(),
        axiom: ProofAxiom::GeometricSaturation(gcert),
    };
    verify_proof_certificate(&ops_g, w_g, &init_g, &cert_g).unwrap();
    let mut bad2 = cert_g.clone();
    if let ProofAxiom::GeometricSaturation(ref mut gc) = bad2.axiom {
        gc.saturation_steps = 1; // still in doubling phase, NOT saturated!
    }
    assert_eq!(
        verify_proof_certificate(&ops_g, w_g, &init_g, &bad2),
        Err(ProofError::InvalidGeometricCertificate)
    );
    let mut bad3 = cert_g;
    bad3.stop_var = 1; // x1 hits 0 at step 1!
    assert_eq!(
        verify_proof_certificate(&ops_g, w_g, &init_g, &bad3),
        Err(ProofError::InvalidGeometricCertificate)
    );
}

#[test]
fn differential_fuzz_parametric_families() {
    let pids = [
        1_223_239u64,
        1_246_567,
        1_502_851,
        2_070_823,
        2_449_291,
        1_908_943,
        2_945_012,
        3_294_608,
        3_294_998,
        2_902_855,
        4_582_471, // disjoint component variants!
        1_741_759,
        2_440_309,
        2_292_457,
        2_778_237,
        6_654_901,
        3_841_279,
        5_239_669,
    ];
    let mut rng = 0x5EED_CAFE_1234_5678u64;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for &pid in &pids {
        let (ir, ops, w) = decode_l0(pid);
        assert_eq!(
            classify_region_engine(&ir),
            EngineClass::ParametricClosedL0,
            "PID {pid}"
        );
        for case in 0..24 {
            let init: Vec<Nat> = (0..w)
                .map(|_| {
                    let v = match next_u64() % 6 {
                        0 => 0,
                        1 => 1,
                        2 => 2,
                        _ => next_u64() % 35,
                    };
                    Nat::from_u64(v)
                })
                .collect();
            let steps = 5 + (next_u64() % 55);
            let sv = if case % 3 == 0 {
                None
            } else {
                Some((next_u64() as usize) % w)
            };
            assert_literal_parity(pid, &init, steps, sv);
            // Also verify prove_never_certificate never emits a false Never!
            if let Some(s) = sv {
                if !init[s].is_zero() {
                    if let Some(cert) = prove_never_certificate(&ops, w, &init, s, None) {
                        verify_proof_certificate(&ops, w, &init, &cert).unwrap();
                        let mut st = init.clone();
                        for k in 0..=80 {
                            assert!(
                                !st[s].is_zero(),
                                "FALSE CERT pid={pid} init={init:?} sv={s} k={k}"
                            );
                            step_ops_nat(&ops, &mut st);
                        }
                    }
                }
            }
        }
    }
}

#[test]
#[ignore]
fn census_10m_parametric_leap_target() {
    let summary = run_l0_simd_census(1, 10_000_000, Some(1), false);
    println!("1..10M class_counts = {:?}", summary.class_counts);
    let param = summary
        .class_counts
        .iter()
        .find(|(k, _)| k == "ParametricClosedL0")
        .map_or(0, |x| x.1);
    let gen = summary
        .class_counts
        .iter()
        .find(|(k, _)| k == "GeneralL0")
        .map_or(0, |x| x.1);
    let baseline = param + gen;
    let pct = 100.0 * (param as f64) / (baseline as f64);
    println!(
        "ParametricClosedL0={param}, GeneralL0={gen}, baseline={baseline}, reduction={pct:.2}%"
    );
    assert!(
        pct > 70.0,
        "expected >70% reduction, got {pct:.2}% ({param}/{baseline})"
    );
}
