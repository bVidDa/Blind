use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, translate, Limits, Node, Row};
use blind_core::l0::{
    infer_linear_multiplicative_recurrence, synthesize_program_for_sequence,
    try_synthesize_prec_call_loop, SeqSynthMethod,
};
use blind_core::literal::eval_region_literal;
use blind_core::proof_cert::{
    export_lean4_region_theorem, prove_never_region_certificate, verify_proof_region_certificate,
    ProofAxiom, ProofCertificate,
};
use blind_core::{Pool, StopResult};
use blind_ir::lower_tree;
use smallvec::smallvec;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn check_seq_gen(prefix: &[u64], expected_tail: &[u64]) -> (String, SeqSynthMethod) {
    let seq = nats(prefix);
    let prog = synthesize_program_for_sequence(&seq, 5, None)
        .unwrap_or_else(|| panic!("expected synthesis for {prefix:?}"));
    let pid = Nat::from_decimal_str(&prog.pid).unwrap();
    let lim = Limits::d0();
    let tree = decode(&pid, &lim, None).unwrap();
    let ir = lower_tree(&tree).unwrap();
    let init: Vec<Nat> = prog
        .initial_state
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    assert_eq!(init.len(), ir.width);
    assert_eq!(prog.verified_prefix_len, prefix.len());

    // Verify full prefix + blind unseen tail against BOTH literal AND Pool!
    let mut pool = Pool::default();
    let bgt = BitBudget::default();
    let all_expected: Vec<Nat> = prefix
        .iter()
        .chain(expected_tail.iter())
        .copied()
        .map(Nat::from_u64)
        .collect();
    for (step, exp) in all_expected.iter().enumerate() {
        let lit = eval_region_literal(&ir, &init, &Nat::from_u64(step as u64), None, &bgt).unwrap();
        let fast = pool
            .evaluate(&ir, &init, &Nat::from_u64(step as u64), None)
            .unwrap();
        assert_eq!(
            &lit.values[prog.output_var], exp,
            "literal mismatch at step {step} for {prefix:?}"
        );
        assert_eq!(
            &fast.values[prog.output_var], exp,
            "pool mismatch at step {step} for {prefix:?}"
        );
    }
    (prog.pid, prog.method)
}

fn assert_clean_hier_lean4(src: &str) {
    assert!(!src.contains("axiom "), "Lean 4 must be axiom-free:\n{src}");
    assert!(!src.contains("sorry"), "Lean 4 must be sorry-free:\n{src}");
    assert!(
        !src.contains("import Mathlib"),
        "Lean 4 must be zero-Mathlib"
    );
    assert!(
        src.contains("def runCall_0"),
        "expected structural recursion helper runCall_0:\n{src}"
    );
    assert!(
        src.contains("  | 0, "),
        "missing indented match arm:\n{src}"
    );
    assert!(
        src.contains("  if st.x"),
        "missing indented stepCall_0 body:\n{src}"
    );
    assert!(
        src.contains("  induction "),
        "missing indented induction tactic:\n{src}"
    );
    assert!(src.contains("def stepCall_0") && src.contains("def stepPass"));
    assert!(src.contains("theorem never_zero (t : Nat)"));
}

#[test]
fn seq_synth_v2_affine_and_signed_order2() {
    // A000225 Mersenne: a_{n+1} = 2*a_n + 1 -> AffineCompanionDag(order=1).
    let (_, m_mers) = check_seq_gen(&[0, 1, 3, 7, 15, 31, 63, 127], &[255, 511, 1023]);
    assert_eq!(m_mers, SeqSynthMethod::AffineCompanionDag { order: 1 });

    // Short 4-term affine with max_order=1 fallback.
    let short_aff = synthesize_program_for_sequence(&nats(&[0, 1, 3, 7]), 1, None)
        .expect("short order-1 affine must synthesize");
    assert_eq!(
        short_aff.method,
        SeqSynthMethod::AffineCompanionDag { order: 1 }
    );

    // Order-2 affine: a_{n+2} = a_{n+1} + a_n + 1 -> [0, 0, 1, 2, 4, 7, 12, 20] -> [33, 54, 88].
    let (_, m_aff2) = check_seq_gen(&[0, 0, 1, 2, 4, 7, 12, 20], &[33, 54, 88]);
    assert_eq!(m_aff2, SeqSynthMethod::AffineCompanionDag { order: 2 });

    // A001906 EvenFibonacci: a_{n+2} = 3*a_{n+1} - a_n -> SignedOrder2MatrixDag ([[1,1],[1,2]]).
    let (_, m_efib) = check_seq_gen(&[0, 1, 3, 8, 21, 55, 144, 377], &[987, 2584, 6765]);
    assert_eq!(m_efib, SeqSynthMethod::SignedOrder2MatrixDag);

    // Repeated-root order-2: n * 2^n (a_{n+2} = 4*a_{n+1} - 4*a_n -> [[2,1],[0,2]]).
    let (_, m_n2n) = check_seq_gen(&[0, 2, 8, 24, 64, 160, 384], &[896, 2048, 4608]);
    assert_eq!(m_n2n, SeqSynthMethod::SignedOrder2MatrixDag);

    // Catalan & SternDiatomic now synthesize in Wave 44; Primes remain honest non-holonomic None.
    let cat = synthesize_program_for_sequence(&nats(&[1, 1, 2, 5, 14, 42, 132, 429]), 5, None)
        .expect("Catalan must synthesize");
    assert!(matches!(
        cat.method,
        SeqSynthMethod::PRecursiveRationalCall {
            p1: 4,
            p0: 2,
            q1: 1,
            q0: 2
        }
    ));
    let stern = synthesize_program_for_sequence(&nats(&[1, 1, 2, 1, 3, 2, 3, 1, 4, 3]), 5, None)
        .expect("SternDiatomic must synthesize");
    assert_eq!(stern.method, SeqSynthMethod::BinaryDiatomicCall);
    assert!(
        synthesize_program_for_sequence(&nats(&[2, 3, 5, 7, 11, 13, 17, 19]), 5, None).is_none()
    );
}

#[test]
fn seq_synth_v2_prec_call_loop_factorials_and_variants() {
    // A000142 Factorials: a_{t+1} = (t + 1) * a_t -> depth=1 CALL loop!
    let (pid_fac, m_fac) = check_seq_gen(
        &[1, 1, 2, 6, 24, 120, 720, 5040],
        &[40320, 362880, 3628800, 39916800],
    );
    assert_eq!(m_fac, SeqSynthMethod::PRecursiveCallLoop);

    // Verify depth=1, zero deltas, AND lossless translation to canonical space.
    let pid_nat = Nat::from_decimal_str(&pid_fac).unwrap();
    let d0_tree = decode(&pid_nat, &Limits::d0(), None).unwrap();
    let d0_ir = lower_tree(&d0_tree).unwrap();
    assert_eq!(d0_ir.depth, 1);
    assert!(d0_ir.has_calls);
    assert!(!d0_ir.has_deltas);
    let canon_pid = translate(&pid_nat, &Limits::d0(), &Limits::default()).unwrap();
    let back_pid = translate(&canon_pid, &Limits::default(), &Limits::d0()).unwrap();
    assert_eq!(back_pid, pid_nat);
    assert_eq!(
        decode(&canon_pid, &Limits::default(), None).unwrap(),
        d0_tree
    );

    // Odd double factorials (c=2, d=1), even double factorials (c=2, d=2), rising factorials (c=1, d=3).
    let (pid_odd_df, m_odd_df) = check_seq_gen(&[1, 1, 3, 15, 105, 945], &[10395, 135135]);
    assert_eq!(m_odd_df, SeqSynthMethod::PRecursiveCallLoop);
    assert_eq!(
        pid_odd_df, pid_fac,
        "universal CALL PID shared across (c, d)"
    );

    let (pid_even_df, m_even_df) = check_seq_gen(&[1, 2, 8, 48, 384], &[3840, 46080]);
    assert_eq!(m_even_df, SeqSynthMethod::PRecursiveCallLoop);
    assert_eq!(pid_even_df, pid_fac);

    let (pid_rise, m_rise) = check_seq_gen(&[1, 3, 12, 60, 360], &[2520, 20160]);
    assert_eq!(m_rise, SeqSynthMethod::PRecursiveCallLoop);
    assert_eq!(pid_rise, pid_fac);

    // Direct helper checks & max_ops enforcement.
    assert_eq!(
        infer_linear_multiplicative_recurrence(&nats(&[1, 1, 2, 6, 24])),
        Some((Nat::ONE, Nat::ONE))
    );
    assert!(try_synthesize_prec_call_loop(&nats(&[1, 1, 2, 6, 24, 120]), Some(3)).is_none());
}

#[test]
fn hier_prove_never_pid_7900273_and_rejection() {
    let pid = Nat::from_u64(7_900_273);
    let tree = decode(&pid, &Limits::default(), None).unwrap();
    let ir = lower_tree(&tree).unwrap();
    assert!(
        ir.has_calls && ir.depth >= 1,
        "PID 7900273 must be hierarchical"
    );
    let init = nats(&[2, 1, 3, 7]);
    assert_eq!(init.len(), ir.width);

    // sv=2 reaches fixed point at t=2 with x2 > 0 -> proven Never via PeriodicOrbit!
    let cert = prove_never_region_certificate(&ir, &init, 2, Some(&pid))
        .expect("PID 7900273 sv=2 must prove Never");
    assert!(
        matches!(cert.axiom, ProofAxiom::PeriodicOrbit(ref po) if po.period == 1),
        "expected fixed-point PeriodicOrbit, got {:?}",
        cert.axiom
    );
    verify_proof_region_certificate(&ir, &init, &cert).unwrap();
    let lean = export_lean4_region_theorem(&ir, &init, &cert);
    assert_clean_hier_lean4(&lean);
    assert!(lean.contains("theorem anchor_cycle"));
    assert!(lean.contains("\n  by_cases h : t < prefixSteps\n"));
    assert!(lean.contains("\n    rw [ht, runSteps_add, anchor_eq]\n"));
    assert!(lean.contains("\n      | zero => assumption\n"));

    // Confirm Pool agrees: sv=2 is Never, sv=0 halts!
    let mut pool = Pool::default();
    let fz2 = pool
        .first_zero_until(&ir, &init, &Nat::from_u64(100), 2)
        .unwrap();
    assert_eq!(fz2, StopResult::Never);
    let fz0 = pool
        .first_zero_until(&ir, &init, &Nat::from_u64(100), 0)
        .unwrap();
    assert!(
        matches!(fz0, StopResult::Found(_)),
        "sv=0 must halt, got {fz0:?}"
    );

    // sv=0 MUST NOT prove Never, and forged certificates MUST be rejected!
    assert!(prove_never_region_certificate(&ir, &init, 0, Some(&pid)).is_none());
    for forged_axiom in [
        ProofAxiom::NoReachableConsumer,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 2 },
        ProofAxiom::PeriodicOrbit(blind_core::l0::PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 2,
            period: 1,
        }),
        ProofAxiom::FarkasDual {
            y: vec![1, 0, 0, 0],
            initial_dot: "2".into(),
        },
    ] {
        let forged = ProofCertificate {
            pid: Some(pid.to_decimal_string()),
            width: ir.width,
            stop_var: 0,
            initial: init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: cert.ops_count,
            axiom: forged_axiom,
        };
        assert!(verify_proof_region_certificate(&ir, &init, &forged).is_err());
    }
}

#[test]
fn hier_prove_never_no_reachable_consumer_and_guard_lock_and_oscillator() {
    // 1. NoReachableConsumer (depth=2 nested CALL + unreachable dead CALL consuming sv!).
    //    Outer CALL (timer=x0, counter=x1) { inner CALL (timer=x2) { x3 -> x4 } }
    //    Dead CALL (timer=x5, guard=x6) { x4 -> () } where x5=0 so x4 is never consumed!
    let nodes_nrc = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Call {
                header: Row::new(smallvec![2], smallvec![], smallvec![]),
                body: vec![Node::Ordinary(Row::new(
                    smallvec![3],
                    smallvec![],
                    smallvec![4],
                ))],
            }],
        },
        Node::Call {
            header: Row::new(smallvec![5], smallvec![6], smallvec![]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![4],
                smallvec![],
                smallvec![],
            ))],
        },
    ];
    let (pid_nrc, ord_nrc) = encode(&nodes_nrc, &Limits::default()).unwrap();
    let ir_nrc = lower_tree(&decode(&pid_nrc, &Limits::default(), None).unwrap()).unwrap();
    assert_eq!(ir_nrc.depth, 2);
    let orig_nrc = [2u64, 0, 3, 1, 5, 0, 1];
    let init_nrc: Vec<Nat> = ord_nrc
        .iter()
        .map(|&o| Nat::from_u64(orig_nrc[o as usize]))
        .collect();
    let sv4 = ord_nrc.iter().position(|&o| o == 4).unwrap();
    let cert_nrc = prove_never_region_certificate(&ir_nrc, &init_nrc, sv4, Some(&pid_nrc))
        .expect("depth-2 NoReachableConsumer must prove");
    assert_eq!(cert_nrc.axiom, ProofAxiom::NoReachableConsumer);
    verify_proof_region_certificate(&ir_nrc, &init_nrc, &cert_nrc).unwrap();
    let lean_nrc = export_lean4_region_theorem(&ir_nrc, &init_nrc, &cert_nrc);
    assert_clean_hier_lean4(&lean_nrc);
    assert!(lean_nrc.contains("supportInv_runCall_") && lean_nrc.contains("\n  unfold stepOp_"));

    // 2. RecurrentGuardLock on a GROWING (non-periodic!) depth=1 CALL program:
    //    CALL (timer=x0) { x1 -> x2, x3; x3 -> x1 }   -- adds x0*x1 to x2, drains x0 to 0!
    //    x4 [if x0>0] -> ()                            -- consumes sv=x4 ONLY while x0 > 0 (never after pass 1!)
    //    Wait: on pass 1, CALL drains x0 to 0 BEFORE x4 [if x0>0] -> ()? Let's put the consumer BEFORE the drain
    //    using a 2-pass latch x5 -> x0, x0 -> () so x4 is consumed at pass 1 (surviving via delta x4, x6), then locked!
    //    Even cleaner:
    //      CALL (timer=x0, guard=x5) { x4, x6 -> x7 } -- drains 1 from x4 while x0>0 & x5>0 (x0 drained to 0 on pass 1!)
    //      x1 -> x2, x3; x2 -> x1; x3 -> x1           -- doubles x1 every pass (strictly growing, NOT periodic!)
    let nodes_lock = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![5], smallvec![]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![4, 6],
                smallvec![],
                smallvec![7],
            ))],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![2, 3])),
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![1])),
    ];
    let (pid_lock, ord_lock) = encode(&nodes_lock, &Limits::default()).unwrap();
    let ir_lock = lower_tree(&decode(&pid_lock, &Limits::default(), None).unwrap()).unwrap();
    // x0=1 (timer), x1=1 (doubler), x2=0, x3=0, x4=10 (sv), x5=1 (guard), x6=2 (delta partner), x7=0
    let orig_lock = [1u64, 1, 0, 0, 10, 1, 2, 0];
    let init_lock: Vec<Nat> = ord_lock
        .iter()
        .map(|&o| Nat::from_u64(orig_lock[o as usize]))
        .collect();
    let sv_lock = ord_lock.iter().position(|&o| o == 4).unwrap();
    let cert_lock = prove_never_region_certificate(&ir_lock, &init_lock, sv_lock, Some(&pid_lock))
        .expect("growing depth-1 RecurrentGuardLock must prove");
    assert_eq!(
        cert_lock.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 1 }
    );
    verify_proof_region_certificate(&ir_lock, &init_lock, &cert_lock).unwrap();
    let lean_lock = export_lean4_region_theorem(&ir_lock, &init_lock, &cert_lock);
    assert_clean_hier_lean4(&lean_lock);
    assert!(lean_lock.contains("def lockStep : Nat := 1"));
    assert!(
        lean_lock.contains("lockInv_stepCall_0") && lean_lock.contains("\n  unfold stepCall_0\n")
    );
    assert!(
        lean_lock.contains("\n  by_cases h : t < lockStep\n")
            && lean_lock.contains("\n    rw [ht, runSteps_add]\n")
    );

    // 3. Genuine period-2 depth=1 CALL oscillator:
    //    CALL (timer=x0, counter=x1) { x2 -> x3 }; x1 -> x0; x3 -> x2? Wait: make a period-2 swap!
    //    CALL (timer=x0, counter=x1) { x2 -> x3 }; x1 -> x0; x3 -> x4; x4 -> x2? That's period 1.
    //    For period 2: CALL (timer=x0, counter=x1) { x2 -> x3; x4 -> x2; x3 -> x4 } (with timer=1, swaps x2 and x4!)
    //    followed by x1 -> x0! With x0=1, x1=0, x2=5, x3=0, x4=7 -> swaps (5,7) <-> (7,5) with period 2!
    let nodes_osc = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![4])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let (pid_osc, ord_osc) = encode(&nodes_osc, &Limits::default()).unwrap();
    let ir_osc = lower_tree(&decode(&pid_osc, &Limits::default(), None).unwrap()).unwrap();
    let orig_osc = [1u64, 0, 5, 0, 7];
    let init_osc: Vec<Nat> = ord_osc
        .iter()
        .map(|&o| Nat::from_u64(orig_osc[o as usize]))
        .collect();
    let sv_osc = ord_osc.iter().position(|&o| o == 2).unwrap();
    let cert_osc = prove_never_region_certificate(&ir_osc, &init_osc, sv_osc, Some(&pid_osc))
        .expect("period-2 CALL oscillator must prove");
    assert_eq!(
        cert_osc.axiom,
        ProofAxiom::PeriodicOrbit(blind_core::l0::PeriodicOrbitCert {
            stop_var: sv_osc,
            prefix_steps: 0,
            period: 2,
        })
    );
    verify_proof_region_certificate(&ir_osc, &init_osc, &cert_osc).unwrap();
    let lean_osc = export_lean4_region_theorem(&ir_osc, &init_osc, &cert_osc);
    assert_clean_hier_lean4(&lean_osc);
    assert!(lean_osc.contains("def orbitPeriod : Nat := 2"));
}
