use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    try_prove_never_geometric, try_prove_never_octagon, EuclideanTerminalKind, GeometricNeverCert,
    SaturatedTerminalCert,
};
use blind_core::proof_cert::{
    prove_growth_certificate, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = ir.flat_ops().unwrap().to_vec();
    (ops, ir.width)
}

fn decode_l0_pruned(pid: u64) -> (Vec<CompactOp>, usize) {
    let (ops, w) = decode_l0(pid);
    (prune_dead_at_cut(&ops, w), w)
}

/// Pure-Rust strict SMT-LIB2 (`(set-logic LIA)`) structural & s-expression balance validator.
fn validate_smt2_module(src: &str, width: usize, sv: usize, expect_3_vcs: bool, label: &str) {
    assert!(
        src.contains("(set-logic LIA)"),
        "[{label}] missing (set-logic LIA)"
    );
    for v in 0..width {
        assert!(
            src.contains(&format!("(define-fun stepPass_{v} ")),
            "[{label}] missing stepPass_{v}"
        );
    }
    if expect_3_vcs {
        assert!(
            src.contains("(define-fun Inv "),
            "[{label}] missing (define-fun Inv ...)"
        );
        assert_eq!(
            src.matches("(push 1)").count(),
            3,
            "[{label}] expected 3 (push 1)"
        );
        assert_eq!(
            src.matches("(check-sat)").count(),
            3,
            "[{label}] expected 3 (check-sat)"
        );
        assert_eq!(
            src.matches("(pop 1)").count(),
            3,
            "[{label}] expected 3 (pop 1)"
        );
        assert!(
            src.contains(&format!("(<= x{sv} 0)")),
            "[{label}] missing VC3 safety negation (<= x{sv} 0)"
        );
    } else {
        assert_eq!(
            src.matches("(check-sat)").count(),
            1,
            "[{label}] expected 1 check-sat"
        );
    }

    // Strict balanced parentheses and zero-float check outside comments.
    let mut depth = 0i64;
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split(';').next().unwrap_or("");
        let chars: Vec<char> = code.chars().collect();
        for i in 0..chars.len() {
            let c = chars[i];
            if c == '.'
                && i > 0
                && i + 1 < chars.len()
                && chars[i - 1].is_ascii_digit()
                && chars[i + 1].is_ascii_digit()
            {
                panic!("[{label}] float literal on line {}: {raw}", lineno + 1);
            }
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                assert!(depth >= 0, "[{label}] unmatched `)` on line {}", lineno + 1);
            }
        }
    }
    assert_eq!(depth, 0, "[{label}] unbalanced parentheses (depth={depth})");
}

fn check_smt2(
    ops: &[CompactOp],
    width: usize,
    init: &[Nat],
    cert: &ProofCertificate,
    label: &str,
) -> String {
    verify_proof_certificate(ops, width, init, cert)
        .unwrap_or_else(|e| panic!("[{label}] verify_proof_certificate failed: {e}"));
    let smt = export_smt2_theorem(ops, width, init, cert);
    let is_never = !matches!(cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. });
    validate_smt2_module(&smt, width, cert.stop_var, is_never, label);
    smt
}

#[test]
fn smt2_axioms_1_to_4_support_farkas_modular_guardlock() {
    // Axiom 1: NoReachableConsumer (PID 3 guarded dead consumer + PID 7 unconsumed target).
    let (ops3, w3) = decode_l0(3);
    let init3 = nats(&[5, 0]);
    let cert3 = prove_never_certificate(&ops3, w3, &init3, 0, Some(&Nat::from_u64(3))).unwrap();
    assert_eq!(cert3.axiom, ProofAxiom::NoReachableConsumer);
    let smt3 = check_smt2(&ops3, w3, &init3, &cert3, "PID-3");
    assert!(smt3.contains("NoReachableConsumer"));

    let (ops7, w7) = decode_l0(7);
    let init7 = nats(&[5, 3]);
    let cert7 = prove_never_certificate(&ops7, w7, &init7, 1, Some(&Nat::from_u64(7))).unwrap();
    assert_eq!(cert7.axiom, ProofAxiom::NoReachableConsumer);
    let _ = check_smt2(&ops7, w7, &init7, &cert7, "PID-7-sv1");

    // Axiom 2: FarkasDual (PID 2 with x0=10 > x1=4 + coupled delta with dead consumer).
    let (ops2, w2) = decode_l0(2);
    let init2 = nats(&[10, 4]);
    let cert2 = prove_never_certificate(&ops2, w2, &init2, 0, Some(&Nat::from_u64(2))).unwrap();
    assert!(matches!(cert2.axiom, ProofAxiom::FarkasDual { .. }));
    let _ = check_smt2(&ops2, w2, &init2, &cert2, "PID-2");

    let ops_f = vec![op(&[0, 1], &[], &[2]), op(&[0], &[3], &[])];
    let init_f = nats(&[10, 4, 0, 0]);
    let cert_f = prove_never_certificate(&ops_f, 4, &init_f, 0, None).unwrap();
    assert!(matches!(cert_f.axiom, ProofAxiom::FarkasDual { .. }));
    let smt_f = check_smt2(&ops_f, 4, &init_f, &cert_f, "FarkasDual-guarded");
    assert!(smt_f.contains("(= x3 0)") && smt_f.contains("(ite (>= x0 x1)"));

    // Axiom 3: ModularInvariant (mod 2, rem 1).
    let ops_m = vec![op(&[1], &[], &[0, 0]), op(&[0], &[2], &[])];
    let init_m = nats(&[3, 5, 0]);
    let cert_m = ProofCertificate {
        pid: None,
        width: 3,
        stop_var: 0,
        initial: init_m.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_m.len(),
        axiom: ProofAxiom::ModularInvariant {
            modulus: 2,
            residue: 1,
        },
    };
    let smt_m = check_smt2(&ops_m, 3, &init_m, &cert_m, "ModularInvariant");
    assert!(smt_m.contains("(= (mod x0 2) 1)"));

    // Axiom 4: RecurrentGuardLock (PID 389701053447688, 4-step shift register).
    let (ops_g4, w_g4) = decode_l0(389_701_053_447_688);
    let init_g4 = nats(&[10, 2, 1, 0, 1, 1, 1]);
    let cert_g4 = prove_never_certificate(
        &ops_g4,
        w_g4,
        &init_g4,
        0,
        Some(&Nat::from_u64(389_701_053_447_688)),
    )
    .unwrap();
    assert_eq!(
        cert_g4.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 4 }
    );
    let smt_g4 = check_smt2(&ops_g4, w_g4, &init_g4, &cert_g4, "PID-389701053447688");
    assert!(smt_g4.contains("prefix_steps=4") && smt_g4.contains("(> p3_0 0)"));
}

#[test]
fn smt2_axiom_5_octagon_pid_2761_and_i128_2p96() {
    let (ops, w) = decode_l0(2761);
    let p96 = Nat::from_u64(2)
        .pow_u64_budget(96, &BitBudget::unbounded())
        .unwrap();
    for (init, tag) in [
        (nats(&[10, 2, 2]), "PID-2761-small"),
        (vec![p96.clone(), p96.clone(), p96], "PID-2761-2p96"),
    ] {
        let cert = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(2761))).unwrap();
        assert!(matches!(cert.axiom, ProofAxiom::OctagonInvariant(_)));
        let smt = check_smt2(&ops, w, &init, &cert, tag);
        assert!(smt.contains("OctagonInvariant"));
    }

    // Transient > 0 octagon.
    let ops_tr = vec![
        op(&[4], &[], &[1]),
        op(&[0, 1], &[], &[2]),
        op(&[2, 3], &[], &[1]),
    ];
    let init_tr = nats(&[20, 1, 0, 3, 2]);
    let oct_tr = try_prove_never_octagon(&ops_tr, 5, &init_tr, 0).unwrap();
    let cert_tr = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: init_tr.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_tr.len(),
        axiom: ProofAxiom::OctagonInvariant(oct_tr),
    };
    let _ = check_smt2(&ops_tr, 5, &init_tr, &cert_tr, "Octagon-transient");
}

#[test]
fn smt2_axiom_6_euclidean_periodic_sawtooth_and_huge_2p130() {
    // PID 1223239 Periodic (q=0, q=2, and huge q > 2^129).
    let (ops_122, w_122) = decode_l0_pruned(1_223_239);
    for (seed, tag) in [
        ([1u64, 3, 2], "PID-1223239-q0"),
        ([1, 10, 2], "PID-1223239-q2"),
    ] {
        let init = nats(&seed);
        let cert =
            prove_never_certificate(&ops_122, w_122, &init, 2, Some(&Nat::from_u64(1_223_239)))
                .unwrap();
        assert!(matches!(cert.axiom, ProofAxiom::EuclideanDivisibility(_)));
        let smt = check_smt2(&ops_122, w_122, &init, &cert, tag);
        assert!(smt.contains("EuclideanDivisibility"));
    }
    let ub = BitBudget::unbounded();
    let p130 = Nat::from_u64(2).pow_u64_budget(130, &ub).unwrap();
    let (a, c) = (p130.add_u64(7), p130.add_u64(11));
    let q = Nat::from_u64(2)
        .pow_u64_budget(129, &ub)
        .unwrap()
        .add_u64(12_345);
    let b = c.add_ref(&q.mul_ref(&a.add_ref(&c))).add_u64(5);
    let init_huge = vec![a, b, c];
    let cert_huge = prove_never_certificate(
        &ops_122,
        w_122,
        &init_huge,
        2,
        Some(&Nat::from_u64(1_223_239)),
    )
    .unwrap();
    let smt_huge = check_smt2(&ops_122, w_122, &init_huge, &cert_huge, "PID-1223239-2p130");
    assert!(
        smt_huge.len() < 16_000,
        "SMT-LIB2 proof must stay O(1) size for q > 2^129"
    );
    assert!(
        smt_huge.contains("(mod "),
        "expected concrete LIA modulus in ray formula"
    );

    // PID 1908943 SawtoothCycle.
    let (ops_190, w_190) = decode_l0_pruned(1_908_943);
    let init_190 = nats(&[1, 2, 100, 3]);
    let cert_190 = prove_never_certificate(
        &ops_190,
        w_190,
        &init_190,
        2,
        Some(&Nat::from_u64(1_908_943)),
    )
    .unwrap();
    assert!(matches!(
        cert_190.axiom,
        ProofAxiom::EuclideanDivisibility(ref e) if matches!(e.terminal, EuclideanTerminalKind::SawtoothCycle { .. })
    ));
    let _ = check_smt2(
        &ops_190,
        w_190,
        &init_190,
        &cert_190,
        "PID-1908943-sawtooth",
    );
}

#[test]
fn smt2_axiom_7_geometric_saturation_and_growth() {
    for (pid, tag) in [
        (1_741_759u64, "PID-1741759"),
        (2_292_457, "PID-2292457"),
        (2_440_309, "PID-2440309"),
    ] {
        let (ops, w) = decode_l0_pruned(pid);
        let init: Vec<Nat> = [1u64, 1, 100, 1, 2, 3]
            .iter()
            .take(w)
            .copied()
            .map(Nat::from_u64)
            .collect();
        let gcert = try_prove_never_geometric(&ops, w, &init, 0).expect(tag);
        let cert = ProofCertificate {
            pid: Some(pid.to_string()),
            width: w,
            stop_var: 0,
            initial: init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom: ProofAxiom::GeometricSaturation(gcert),
        };
        let smt = check_smt2(&ops, w, &init, &cert, tag);
        assert!(smt.contains("GeometricSaturation"));
    }

    // LinearMatrix geometric saturation with period-2 support cycle and foreign drained variable x5.
    let ops_lm = vec![
        op(&[0, 3], &[], &[0, 1]),
        op(&[1], &[], &[4]),
        op(&[2], &[], &[1]),
        op(&[4], &[], &[2]),
        op(&[5], &[], &[]),
    ];
    let init_lm = nats(&[5, 2, 0, 0, 0, 9]);
    let cert_lm = ProofCertificate {
        pid: None,
        width: 6,
        stop_var: 0,
        initial: init_lm.iter().map(Nat::to_decimal_string).collect(),
        ops_count: 5,
        axiom: ProofAxiom::GeometricSaturation(GeometricNeverCert {
            stop_var: 0,
            saturation_steps: 0,
            terminal: SaturatedTerminalCert::LinearMatrix {
                core_vars: vec![0, 1, 2, 3, 4],
                zero_mask: (1 << 3) | (1 << 4),
                pos_mask: 1,
                ineqs: Vec::new(),
            },
        }),
    };
    let smt_lm = check_smt2(&ops_lm, 6, &init_lm, &cert_lm, "Geo-LinearMatrix");
    assert!(smt_lm.contains("LinearMatrix") && !smt_lm.contains("(> x5 0)"));

    // SemigroupGrowthWitness.
    let ops_d0 = vec![op(&[0], &[], &[1, 2]), op(&[1], &[], &[0])];
    let gcert = prove_growth_certificate(&ops_d0, 3, None).unwrap();
    let _ = check_smt2(&ops_d0, 3, &[], &gcert, "SemigroupGrowthWitness");
}

#[test]
#[ignore]
fn dump_synthetic_axioms_for_z3_audit() {
    let show = |name: &str, smt: &str| println!("===BEGIN {name}===\n{smt}\n===END {name}===");
    // ModularInvariant (mod 2, rem 1)
    let ops_m = vec![op(&[1], &[], &[0, 0]), op(&[0], &[2], &[])];
    let init_m = nats(&[3, 5, 0]);
    let cert_m = ProofCertificate {
        pid: None,
        width: 3,
        stop_var: 0,
        initial: init_m.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_m.len(),
        axiom: ProofAxiom::ModularInvariant {
            modulus: 2,
            residue: 1,
        },
    };
    show(
        "ModularInvariant-mod2",
        &export_smt2_theorem(&ops_m, 3, &init_m, &cert_m),
    );

    // GeometricSaturation::LinearMatrix (period-2 support cycle + foreign drained var)
    let ops_lm = vec![
        op(&[0, 3], &[], &[0, 1]),
        op(&[1], &[], &[4]),
        op(&[2], &[], &[1]),
        op(&[4], &[], &[2]),
        op(&[5], &[], &[]),
    ];
    let init_lm = nats(&[5, 2, 0, 0, 0, 9]);
    let cert_lm = ProofCertificate {
        pid: None,
        width: 6,
        stop_var: 0,
        initial: init_lm.iter().map(Nat::to_decimal_string).collect(),
        ops_count: 5,
        axiom: ProofAxiom::GeometricSaturation(GeometricNeverCert {
            stop_var: 0,
            saturation_steps: 0,
            terminal: SaturatedTerminalCert::LinearMatrix {
                core_vars: vec![0, 1, 2, 3, 4],
                zero_mask: (1 << 3) | (1 << 4),
                pos_mask: 1,
                ineqs: Vec::new(),
            },
        }),
    };
    show(
        "Geo-LinearMatrix-2comp",
        &export_smt2_theorem(&ops_lm, 6, &init_lm, &cert_lm),
    );

    // Octagon transient > 0
    let ops_tr = vec![
        op(&[4], &[], &[1]),
        op(&[0, 1], &[], &[2]),
        op(&[2, 3], &[], &[1]),
    ];
    let init_tr = nats(&[20, 1, 0, 3, 2]);
    let oct_tr = try_prove_never_octagon(&ops_tr, 5, &init_tr, 0).unwrap();
    let cert_tr = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: init_tr.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_tr.len(),
        axiom: ProofAxiom::OctagonInvariant(oct_tr),
    };
    show(
        "Octagon-transient",
        &export_smt2_theorem(&ops_tr, 5, &init_tr, &cert_tr),
    );

    // RecurrentGuardLock depth-16 (19 vars, 18 ops)
    let mut g16_ops = vec![
        op(&[0, 2], &[1], &[3]),
        op(&[3], &[1], &[2]),
        op(&[1], &[], &[]),
        op(&[4], &[], &[1]),
    ];
    for step in 2..16usize {
        g16_ops.push(op(&[(step + 3) as u32], &[], &[(step + 2) as u32]));
    }
    let mut g16_init = vec![Nat::ONE; 19];
    g16_init[0] = Nat::from_u64(34);
    g16_init[2] = Nat::from_u64(2);
    g16_init[3] = Nat::ZERO;
    let cert_g16 = prove_never_certificate(&g16_ops, 19, &g16_init, 0, None).unwrap();
    show(
        "GuardLock-depth16",
        &export_smt2_theorem(&g16_ops, 19, &g16_init, &cert_g16),
    );
}
