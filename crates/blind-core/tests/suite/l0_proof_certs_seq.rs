use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    infer_minimal_cfinite_recurrence, synthesize_program_for_sequence, SeqSynthMethod,
};
use blind_core::literal::eval_region_literal;
use blind_core::proof_cert::{
    export_lean4_theorem, prove_growth_certificate, prove_never_certificate,
    verify_proof_certificate, ProofAxiom,
};
use blind_ir::{lower_tree, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

#[test]
fn wave29_proof_certificates_independent_verifier_and_lean4_export() {
    // 1. FarkasDual certificate on delta program `((0, 1) || 2)` with `x0 = 10 > x1 = 4`.
    let ops_farkas = vec![op(&[0, 1], &[], &[2])];
    let init_f = nats(&[10, 4, 0]);
    let cert_f = prove_never_certificate(&ops_farkas, 3, &init_f, 0, Some(&Nat::from_u64(42)))
        .expect("must prove FarkasDual Never");
    assert!(matches!(cert_f.axiom, ProofAxiom::FarkasDual { .. }));
    assert!(verify_proof_certificate(&ops_farkas, 3, &init_f, &cert_f).is_ok());

    // Tampering with initial_dot or y vector MUST be rejected!
    let mut bad_f = cert_f.clone();
    if let ProofAxiom::FarkasDual { ref mut y, .. } = bad_f.axiom {
        y[0] = -1;
    }
    assert!(verify_proof_certificate(&ops_farkas, 3, &init_f, &bad_f).is_err());

    // Export Lean 4 theorem and check essential structure!
    let lean = export_lean4_theorem(&ops_farkas, 3, &init_f, &cert_f);
    assert!(lean.contains("namespace BlindCert"));
    assert!(lean.contains("theorem dot_pos_all"));
    assert!(lean.contains("def farkasY"));
    assert!(lean.contains("end BlindCert"));

    // 2. RecurrentGuardLock certificate: `(1 || )`, `((0, 2) | 1 | 3)` with `x0 = 2 < x2 = 10`!
    let ops_lock = vec![op(&[1], &[], &[]), op(&[0, 2], &[1], &[3])];
    let init_l = nats(&[2, 3, 10, 0]);
    let cert_l = prove_never_certificate(&ops_lock, 4, &init_l, 0, None)
        .expect("must prove RecurrentGuardLock Never");
    assert!(matches!(
        cert_l.axiom,
        ProofAxiom::RecurrentGuardLock { .. }
    ));
    assert!(verify_proof_certificate(&ops_lock, 4, &init_l, &cert_l).is_ok());
    let lean_l = export_lean4_theorem(&ops_lock, 4, &init_l, &cert_l);
    assert!(lean_l.contains("theorem prefix_pos"));

    // 3. OctagonInvariant certificate on coupled 2-delta core!
    let ops_oct = vec![op(&[0, 1], &[], &[2]), op(&[2, 3], &[], &[1])];
    let init_o = nats(&[10, 2, 0, 3]);
    let cert_o = prove_never_certificate(&ops_oct, 4, &init_o, 0, None)
        .expect("must prove Never on coupled 2-delta core");
    assert!(verify_proof_certificate(&ops_oct, 4, &init_o, &cert_o).is_ok());

    // 4. SemigroupGrowth witness certificate on D0 ops!
    let ops_d0 = vec![op(&[0], &[], &[1, 2]), op(&[1], &[], &[0])];
    let gcert = prove_growth_certificate(&ops_d0, 3, None).expect("growth cert");
    assert!(verify_proof_certificate(&ops_d0, 3, &[], &gcert).is_ok());
    let mut bad_g = gcert.clone();
    bad_g.axiom = ProofAxiom::SemigroupGrowthWitness {
        growth: "Zero".to_string(),
    };
    assert!(verify_proof_certificate(&ops_d0, 3, &[], &bad_g).is_err());
}

#[test]
fn wave29_program_from_sequence_exact_synthesis_and_reproduction() {
    let bgt = BitBudget::default();
    let lim = Limits::d0();

    // Helper: decode synthesized PID and verify extra future terms beyond the input prefix!
    let verify_future = |seq: &[u64], expected_next: u64, expected_kind: &str| {
        let ns = nats(seq);
        let prog = synthesize_program_for_sequence(&ns, 5, None)
            .unwrap_or_else(|| panic!("failed to synthesize sequence {seq:?}"));
        assert_eq!(prog.verified_prefix_len, seq.len());
        match expected_kind {
            "companion" => assert!(matches!(prog.method, SeqSynthMethod::CompanionDag { .. })),
            "pascal" => assert!(matches!(
                prog.method,
                SeqSynthMethod::PolynomialPascalDag { .. }
            )),
            "periodic" => assert!(matches!(
                prog.method,
                SeqSynthMethod::PeriodicCycleDag { .. }
            )),
            _ => {}
        }
        let pid = Nat::from_decimal_str(&prog.pid).unwrap();
        let nodes = decode(&pid, &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let init: Vec<Nat> = prog
            .initial_state
            .iter()
            .map(|s| Nat::from_decimal_str(s).unwrap())
            .collect();
        let res =
            eval_region_literal(&ir, &init, &Nat::from_u64(seq.len() as u64), None, &bgt).unwrap();
        assert_eq!(
            res.values[prog.output_var],
            Nat::from_u64(expected_next),
            "generalization mismatch for {seq:?}: expected next {expected_next}"
        );
    };

    // 1. Fibonacci: 1, 1, 2, 3, 5, 8, 13 -> predicts 21!
    let (ord, coeffs) =
        infer_minimal_cfinite_recurrence(&nats(&[1, 1, 2, 3, 5, 8, 13]), 5).unwrap();
    assert_eq!(ord, 2);
    assert_eq!(coeffs.len(), 3);
    verify_future(&[1, 1, 2, 3, 5, 8, 13], 21, "companion");

    // 2. Lucas: 2, 1, 3, 4, 7, 11, 18 -> predicts 29!
    verify_future(&[2, 1, 3, 4, 7, 11, 18], 29, "companion");

    // 3. Tribonacci: 0, 1, 1, 2, 4, 7, 13, 24 -> predicts 44!
    verify_future(&[0, 1, 1, 2, 4, 7, 13, 24], 44, "companion");

    // 4. Pell: 0, 1, 2, 5, 12, 29, 70 -> predicts 169!
    verify_future(&[0, 1, 2, 5, 12, 29, 70], 169, "companion");

    // 5. Geometric 3^n: 1, 3, 9, 27, 81 -> predicts 243!
    verify_future(&[1, 3, 9, 27, 81], 243, "companion");

    // 6. Squares n^2: 0, 1, 4, 9, 16, 25, 36 -> predicts 49! (Pascal unipotent DAG!)
    verify_future(&[0, 1, 4, 9, 16, 25, 36], 49, "pascal");

    // 7. Cubes n^3: 0, 1, 8, 27, 64, 125, 216 -> predicts 343!
    verify_future(&[0, 1, 8, 27, 64, 125, 216], 343, "pascal");

    // 8. Periodic cycle [3, 7, 11, 3, 7, 11] -> predicts 3!
    verify_future(&[3, 7, 11, 3, 7, 11], 3, "periodic");
}
