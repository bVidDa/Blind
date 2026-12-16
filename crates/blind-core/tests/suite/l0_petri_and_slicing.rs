//! Wave 45 integration tests:
//! 1. General Backward Sink-Slicing (`ProofAxiom::SinkProjected`) on PIDs 12315829 & 13015669.
//! 2. QW4 Per-Phase `SawtoothCycle` (PID 1908943) & `PeriodicOrbit` SMT-LIB2 export.
//! 3. QW3 Native Petri/SBML Lowering (`lower_petri_net_to_tipl`) on MCC Producer-Consumer,
//!    BioModels Enzymatic Dimer (stoichiometry 2), stoichiometry 3, 0-reactant inflow, & 3-guard net.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::euclidean_never::EuclideanTerminalKind;
use blind_core::l0::{lower_petri_net_to_tipl, PetriTransition};
use blind_core::literal::step_ops_nat;
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate, ProofError,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::{lower_tree, CompactOp};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

fn audit_lean4_zero_axiom(src: &str, sv: usize, label: &str) {
    assert!(
        src.contains("namespace BlindCert"),
        "[{label}] missing namespace"
    );
    assert!(
        src.contains("end BlindCert"),
        "[{label}] missing end namespace"
    );
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(src.contains(&sig), "[{label}] missing never_zero signature");
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        assert!(
            !code.contains("axiom "),
            "[{label}] axiom on line {}: {raw}",
            lineno + 1
        );
        assert!(
            !code.contains("sorry"),
            "[{label}] sorry on line {}: {raw}",
            lineno + 1
        );
        assert!(
            !code.contains("admit"),
            "[{label}] admit on line {}: {raw}",
            lineno + 1
        );
    }
}

fn audit_smt2_balanced(src: &str, label: &str) {
    assert!(
        src.contains("(set-logic LIA)"),
        "[{label}] missing (set-logic LIA)"
    );
    assert_eq!(
        src.matches("(set-logic LIA)").count(),
        1,
        "[{label}] duplicate (set-logic LIA)"
    );
    let pushes = src.matches("(push 1)").count();
    let checks = src.matches("(check-sat)").count();
    let pops = src.matches("(pop 1)").count();
    assert!(
        pushes >= 1 && pushes == checks && checks == pops,
        "[{label}] push/check/pop mismatch"
    );
    let mut depth = 0i64;
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split(';').next().unwrap_or("");
        for c in code.chars() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                assert!(depth >= 0, "[{label}] unmatched `)` on line {}", lineno + 1);
            }
        }
    }
    assert_eq!(depth, 0, "[{label}] unbalanced parens (depth={depth})");
}

#[test]
fn sink_slice_seals_12315829_and_13015669_with_exports_and_negative_controls() {
    // 1. PID 12315829 on [1, 6, 4, 1, 2], sv = 0 -> SinkProjected(ModularEpochReturn).
    let (ops12, w12) = decode_l0(12_315_829);
    assert_eq!(w12, 5);
    let init12 = nats(&[1, 6, 4, 1, 2]);
    let cert12 = prove_never_certificate(&ops12, w12, &init12, 0, Some(&Nat::from_u64(12_315_829)))
        .expect("PID 12315829 must prove via SinkProjected");
    match &cert12.axiom {
        ProofAxiom::SinkProjected { kept_vars, inner } => {
            assert_eq!(kept_vars, &[0, 1, 2, 3]);
            assert!(matches!(**inner, ProofAxiom::ModularEpochReturn(_)));
        }
        other => panic!("expected SinkProjected(ModularEpochReturn), got {other:?}"),
    }
    verify_proof_certificate(&ops12, w12, &init12, &cert12).unwrap();
    let lean12 = export_lean4_theorem(&ops12, w12, &init12, &cert12);
    audit_lean4_zero_axiom(&lean12, 0, "12315829");
    assert!(lean12.contains("namespace Sub") && lean12.contains("theorem proj_stepPass"));
    let smt12 = export_smt2_theorem(&ops12, w12, &init12, &cert12);
    audit_smt2_balanced(&smt12, "12315829");
    assert!(smt12.contains("VC_sink_commutation") && smt12.contains("full5_stepPass_0"));

    // 2. PID 13015669 on [1, 6, 4, 1, 2, 0] and [1, 6, 4, 1, 2, 3], sv = 0 -> SinkProjected(ModularEpochReturn).
    let (ops13, w13) = decode_l0(13_015_669);
    assert_eq!(w13, 6);
    for tail in [0u64, 3u64] {
        let init13 = nats(&[1, 6, 4, 1, 2, tail]);
        let cert13 =
            prove_never_certificate(&ops13, w13, &init13, 0, Some(&Nat::from_u64(13_015_669)))
                .expect("PID 13015669 must prove via SinkProjected");
        match &cert13.axiom {
            ProofAxiom::SinkProjected { kept_vars, inner } => {
                assert_eq!(kept_vars, &[0, 1, 2, 3, 4]);
                assert!(matches!(**inner, ProofAxiom::ModularEpochReturn(_)));
            }
            other => panic!("expected SinkProjected(ModularEpochReturn), got {other:?}"),
        }
        verify_proof_certificate(&ops13, w13, &init13, &cert13).unwrap();
        let lean13 = export_lean4_theorem(&ops13, w13, &init13, &cert13);
        audit_lean4_zero_axiom(&lean13, 0, "13015669");
        let smt13 = export_smt2_theorem(&ops13, w13, &init13, &cert13);
        audit_smt2_balanced(&smt13, "13015669");
        assert!(smt13.contains("VC_sink_commutation") && smt13.contains("full6_stepPass_0"));
    }

    // 3. CRITICAL NEGATIVE CONTROLS: halting inputs must return None!
    assert!(prove_never_certificate(&ops12, w12, &nats(&[5, 4, 3, 2, 0]), 0, None).is_none());
    assert!(prove_never_certificate(&ops13, w13, &nats(&[5, 4, 3, 2, 0, 0]), 0, None).is_none());

    // 4. ADVERSARIAL FORGERY CONTROLS: dropping a read guard or source must be rejected!
    let inner_ok = match cert12.axiom {
        ProofAxiom::SinkProjected { inner, .. } => *inner,
        _ => unreachable!(),
    };
    let forge = |ops: &[CompactOp], w: usize, init: &[Nat], kept: Vec<usize>, inner: ProofAxiom| {
        let cert = ProofCertificate {
            pid: None,
            width: w,
            stop_var: 0,
            initial: init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom: ProofAxiom::SinkProjected {
                kept_vars: kept,
                inner: Box::new(inner),
            },
        };
        verify_proof_certificate(ops, w, init, &cert)
    };
    // Drop guard x4 on 13015669!
    assert_eq!(
        forge(
            &ops13,
            w13,
            &nats(&[1, 6, 4, 1, 2, 0]),
            vec![0, 1, 2, 3],
            inner_ok.clone()
        ),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
    // Drop source x3 on 12315829!
    assert_eq!(
        forge(
            &ops12,
            w12,
            &init12,
            vec![0, 1, 2],
            ProofAxiom::NoReachableConsumer
        ),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
    // Unsorted / duplicate / missing stop_var / full width / growth witness inner!
    assert_eq!(
        forge(&ops12, w12, &init12, vec![1, 0, 2, 3], inner_ok.clone()),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
    assert_eq!(
        forge(&ops12, w12, &init12, vec![1, 2, 3], inner_ok.clone()),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
    assert_eq!(
        forge(&ops12, w12, &init12, vec![0, 1, 2, 3, 4], inner_ok),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
    assert_eq!(
        forge(
            &ops12,
            w12,
            &init12,
            vec![0, 1, 2, 3],
            ProofAxiom::SemigroupGrowthWitness {
                growth: "Bounded".into()
            }
        ),
        Err(ProofError::InvalidSinkSliceCertificate)
    );
}

#[test]
fn qw4_sawtooth_and_periodic_orbit_phased_smt2() {
    let (ops190, w190) = decode_l0(1_908_943);
    let init190 = nats(&[1, 2, 100, 3]);
    let cert190 =
        prove_never_certificate(&ops190, w190, &init190, 2, Some(&Nat::from_u64(1_908_943)))
            .unwrap();
    assert!(matches!(
        cert190.axiom,
        ProofAxiom::EuclideanDivisibility(ref e)
            if matches!(e.terminal, EuclideanTerminalKind::SawtoothCycle { .. })
    ));
    let smt190 = export_smt2_theorem(&ops190, w190, &init190, &cert190);
    audit_smt2_balanced(&smt190, "1908943");
    assert!(smt190.contains("(define-fun Phase_0 "));
    assert!(smt190.contains("(define-fun Inv "));
    assert_eq!(smt190.matches("(check-sat)").count(), 3);
    // GCD simplification removes redundant `(* 3 ...)` scaling.
    assert!(smt190.contains("(= (- x3 6) (- 97 x2))"));

    // PeriodicOrbit with period > 4 (PID 7354737, period 9).
    let (ops735, w735) = decode_l0(7_354_737);
    let init735 = nats(&[5, 7, 11, 13]);
    let cert735 =
        prove_never_certificate(&ops735, w735, &init735, 0, Some(&Nat::from_u64(7_354_737)))
            .unwrap();
    assert!(matches!(cert735.axiom, ProofAxiom::PeriodicOrbit(_)));
    let smt735 = export_smt2_theorem(&ops735, w735, &init735, &cert735);
    audit_smt2_balanced(&smt735, "7354737");
    assert!(smt735.contains("(define-fun Phase_0 ") && smt735.contains("(define-fun Phase_8 "));
    assert_eq!(smt735.matches("(check-sat)").count(), 3);
}

fn eval_lowered(
    pid_str: &str,
    initial: &[String],
    steps: usize,
) -> (Vec<CompactOp>, usize, Vec<Nat>) {
    let pid = Nat::from_decimal_str(pid_str).unwrap();
    let nodes = decode(&pid, &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = ir.flat_ops().unwrap().to_vec();
    let mut st: Vec<Nat> = initial
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    for _ in 0..steps {
        step_ops_nat(&ops, &mut st);
    }
    (ops, ir.width, st)
}

#[test]
fn qw3_petri_producer_consumer_and_enzymatic_dimer_and_edge_cases() {
    // 1. MCC Producer-Consumer (read-arcs on ProdReady & ConsReady).
    let pc_places = vec![
        ("ProdReady".into(), Nat::from_u64(100)),
        ("Buffer".into(), Nat::from_u64(5)),
        ("ConsReady".into(), Nat::from_u64(100)),
        ("Done".into(), Nat::from_u64(1)),
    ];
    let pc_tr = vec![
        PetriTransition {
            name: "Produce".into(),
            inputs: vec![("ProdReady".into(), 1)],
            outputs: vec![("Buffer".into(), 1), ("ProdReady".into(), 1)],
        },
        PetriTransition {
            name: "Consume".into(),
            inputs: vec![("Buffer".into(), 1), ("ConsReady".into(), 1)],
            outputs: vec![("Done".into(), 1), ("ConsReady".into(), 1)],
        },
    ];
    let pc = lower_petri_net_to_tipl(&pc_places, &pc_tr).unwrap();
    let (ops_pc, w_pc, st_pc) = eval_lowered(&pc.pid, &pc.initial, 10);
    assert_eq!(st_pc[pc.place_to_var["ProdReady"]], Nat::from_u64(100));
    assert_eq!(st_pc[pc.place_to_var["Buffer"]], Nat::from_u64(5));
    assert_eq!(st_pc[pc.place_to_var["ConsReady"]], Nat::from_u64(100));
    assert_eq!(st_pc[pc.place_to_var["Done"]], Nat::from_u64(11));
    let init_pc: Vec<Nat> = pc
        .initial
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    let sv_done = pc.place_to_var["Done"];
    let cert_pc = prove_never_certificate(&ops_pc, w_pc, &init_pc, sv_done, None).unwrap();
    audit_lean4_zero_axiom(
        &export_lean4_theorem(&ops_pc, w_pc, &init_pc, &cert_pc),
        sv_done,
        "pc",
    );
    audit_smt2_balanced(
        &export_smt2_theorem(&ops_pc, w_pc, &init_pc, &cert_pc),
        "pc",
    );

    // 2. BioModels Enzymatic Dimer (stoichiometry 2 `2*Monomer -> Dimer` + `Dimer -> 2*Monomer` + read-arc).
    let dm_places = vec![
        ("Monomer".into(), Nat::from_u64(12)),
        ("Dimer".into(), Nat::from_u64(4)),
        ("Active".into(), Nat::from_u64(2)),
    ];
    let dm_tr = vec![
        PetriTransition {
            name: "dimerize".into(),
            inputs: vec![("Monomer".into(), 2)],
            outputs: vec![("Dimer".into(), 1)],
        },
        PetriTransition {
            name: "dissociate".into(),
            inputs: vec![("Dimer".into(), 1)],
            outputs: vec![("Monomer".into(), 2)],
        },
        PetriTransition {
            name: "activate".into(),
            inputs: vec![("Dimer".into(), 1)],
            outputs: vec![("Dimer".into(), 1), ("Active".into(), 1)],
        },
    ];
    let dm = lower_petri_net_to_tipl(&dm_places, &dm_tr).unwrap();
    let (ops_dm, w_dm, st_dm) = eval_lowered(&dm.pid, &dm.initial, 15);
    assert_eq!(st_dm[dm.place_to_var["Monomer"]], Nat::from_u64(12));
    assert_eq!(st_dm[dm.place_to_var["Dimer"]], Nat::from_u64(4));
    assert_eq!(st_dm[dm.place_to_var["Active"]], Nat::from_u64(17));
    let init_dm: Vec<Nat> = dm
        .initial
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    for query in ["Active", "Dimer"] {
        let sv = dm.place_to_var[query];
        let cert = prove_never_certificate(&ops_dm, w_dm, &init_dm, sv, None)
            .unwrap_or_else(|| panic!("expected Never proof for {query}"));
        audit_lean4_zero_axiom(
            &export_lean4_theorem(&ops_dm, w_dm, &init_dm, &cert),
            sv,
            query,
        );
        audit_smt2_balanced(&export_smt2_theorem(&ops_dm, w_dm, &init_dm, &cert), query);
    }

    // Boundary: Monomer=1, Dimer=0 must NOT fire 2*Monomer -> Dimer!
    let dm_edge = lower_petri_net_to_tipl(
        &[
            ("Monomer".into(), Nat::from_u64(1)),
            ("Dimer".into(), Nat::ZERO),
            ("Active".into(), Nat::from_u64(2)),
        ],
        &dm_tr,
    )
    .unwrap();
    let (_, _, st_edge) = eval_lowered(&dm_edge.pid, &dm_edge.initial, 5);
    assert_eq!(st_edge[dm_edge.place_to_var["Monomer"]], Nat::from_u64(1));
    assert_eq!(st_edge[dm_edge.place_to_var["Dimer"]], Nat::ZERO);
    assert_eq!(st_edge[dm_edge.place_to_var["Active"]], Nat::from_u64(2));

    // 3. Stoichiometry k=3 (`3*X -> Y`) exact threshold semantics + 0-reactant inflow (`empty -> Out`).
    let tri_tr = vec![PetriTransition {
        name: "trimer".into(),
        inputs: vec![("X".into(), 3)],
        outputs: vec![("Y".into(), 1)],
    }];
    for (x0, exp_x, exp_y) in [
        (0u64, 0u64, 0u64),
        (1, 1, 0),
        (2, 2, 0),
        (3, 0, 1),
        (5, 2, 1),
    ] {
        let lo = lower_petri_net_to_tipl(
            &[("X".into(), Nat::from_u64(x0)), ("Y".into(), Nat::ZERO)],
            &tri_tr,
        )
        .unwrap();
        let (_, _, st) = eval_lowered(&lo.pid, &lo.initial, 1);
        assert_eq!(
            st[lo.place_to_var["X"]],
            Nat::from_u64(exp_x),
            "k=3 X0={x0}"
        );
        assert_eq!(
            st[lo.place_to_var["Y"]],
            Nat::from_u64(exp_y),
            "k=3 X0={x0}"
        );
    }
    let inf = lower_petri_net_to_tipl(
        &[("Out".into(), Nat::from_u64(2))],
        &[PetriTransition {
            name: "inflow".into(),
            inputs: vec![],
            outputs: vec![("Out".into(), 1)],
        }],
    )
    .unwrap();
    let (_, _, st_inf) = eval_lowered(&inf.pid, &inf.initial, 7);
    assert_eq!(st_inf[inf.place_to_var["Out"]], Nat::from_u64(9));

    // 4. Error validation.
    assert!(lower_petri_net_to_tipl(&[], &tri_tr).is_err());
    assert!(lower_petri_net_to_tipl(&pc_places, &[]).is_err());
    assert!(lower_petri_net_to_tipl(
        &[("A".into(), Nat::ONE)],
        &[PetriTransition {
            name: "bad".into(),
            inputs: vec![("Missing".into(), 1)],
            outputs: vec![]
        }]
    )
    .is_err());
}
