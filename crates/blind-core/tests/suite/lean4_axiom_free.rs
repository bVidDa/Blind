use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    try_prove_never_euclidean, try_prove_never_geometric, try_prove_never_octagon,
    EuclideanTerminalKind, SaturatedTerminalCert,
};
use blind_core::proof_cert::{
    export_lean4_theorem, prove_growth_certificate, prove_never_certificate,
    verify_proof_certificate, ProofAxiom, ProofCertificate,
};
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
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    (ops, ir.width)
}

/// Strict structural & Lean 4 core soundness validator for exported proof modules.
fn validate_lean4_core_module(src: &str, sv: usize, require_never_zero: bool, label: &str) {
    for forbidden in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
        "implemented_by",
    ] {
        assert!(
            !src.contains(forbidden),
            "[{label}] forbidden Lean token `{forbidden}` found in:\n{src}"
        );
    }
    assert_eq!(
        src.matches("namespace BlindCert").count(),
        1,
        "[{label}] namespace count"
    );
    assert_eq!(
        src.matches("end BlindCert").count(),
        1,
        "[{label}] end count"
    );
    assert!(
        src.find("namespace BlindCert").unwrap() < src.find("end BlindCert").unwrap(),
        "[{label}] misordered namespace/end"
    );
    for required in [
        "structure State where",
        "def initState : State :=",
        "def stepPass (st : State) : State :=",
        "def runSteps : Nat -> State -> State",
    ] {
        assert!(src.contains(required), "[{label}] missing `{required}`");
    }
    if require_never_zero {
        let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
        assert!(src.contains(&sig), "[{label}] missing `{sig}`");
    }

    let mut stack: Vec<char> = Vec::new();
    let mut prev_empty_by = false;
    for (lineno, raw_line) in src.lines().enumerate() {
        let code = raw_line.split("--").next().unwrap_or("");
        let trimmed = code.trim();
        if prev_empty_by && !trimmed.is_empty() {
            assert!(
                !trimmed.starts_with("theorem ")
                    && !trimmed.starts_with("def ")
                    && !trimmed.starts_with("end "),
                "[{label}] empty `:= by` before line {}: `{raw_line}`",
                lineno + 1
            );
            prev_empty_by = false;
        }
        if trimmed.ends_with(":= by") {
            prev_empty_by = true;
        }
        if let Some(items) = code
            .split("simp only [")
            .nth(1)
            .and_then(|r| r.split(']').next())
        {
            for item in items.split(',') {
                let it = item.trim();
                assert!(
                    !it.is_empty() && !it.contains(' '),
                    "[{label}] invalid `simp only` item `{it}` on line {}",
                    lineno + 1
                );
            }
        }
        if let Some(scrut) = trimmed
            .strip_prefix("match ")
            .and_then(|r| r.split(" with").next())
        {
            for bad in ['-', '%', '+', '*'] {
                assert!(
                    !scrut.contains(bad),
                    "[{label}] compound `match` scrutinee `{scrut}` on line {}",
                    lineno + 1
                );
            }
        }
        let (mut in_str, chars) = (false, code.chars().collect::<Vec<_>>());
        for i in 0..chars.len() {
            let c = chars[i];
            if c == '"' {
                in_str = !in_str;
                continue;
            }
            if in_str {
                continue;
            }
            if c == '.'
                && i > 0
                && i + 1 < chars.len()
                && chars[i - 1].is_ascii_digit()
                && chars[i + 1].is_ascii_digit()
            {
                panic!(
                    "[{label}] float literal on line {}: `{raw_line}`",
                    lineno + 1
                );
            }
            match c {
                '(' | '{' | '[' | '⟨' => stack.push(c),
                ')' => assert_eq!(
                    stack.pop(),
                    Some('('),
                    "[{label}] unmatched `)` line {}",
                    lineno + 1
                ),
                '}' => assert_eq!(
                    stack.pop(),
                    Some('{'),
                    "[{label}] unmatched `}}` line {}",
                    lineno + 1
                ),
                ']' => assert_eq!(
                    stack.pop(),
                    Some('['),
                    "[{label}] unmatched `]` line {}",
                    lineno + 1
                ),
                '⟩' => assert_eq!(
                    stack.pop(),
                    Some('⟨'),
                    "[{label}] unmatched `⟩` line {}",
                    lineno + 1
                ),
                _ => {}
            }
        }
        assert!(!in_str, "[{label}] unclosed string line {}", lineno + 1);
    }
    assert!(stack.is_empty(), "[{label}] unclosed delimiters: {stack:?}");
}

fn check_cert_and_export(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ProofCertificate,
    label: &str,
) -> String {
    verify_proof_certificate(ops, width, initial, cert)
        .unwrap_or_else(|e| panic!("[{label}] verify_proof_certificate failed: {e}"));
    let lean = export_lean4_theorem(ops, width, initial, cert);
    let req_nz = !matches!(cert.axiom, ProofAxiom::SemigroupGrowthWitness { .. });
    validate_lean4_core_module(&lean, cert.stop_var, req_nz, label);
    lean
}

#[test]
fn axiom1_no_reachable_consumer_zero_axiom_lean4() {
    let ops = vec![op(&[0], &[2], &[1]), op(&[1], &[], &[0, 1])];
    let init = nats(&[5, 3, 0]);
    let cert = prove_never_certificate(&ops, 3, &init, 0, None).expect("NoReachableConsumer");
    assert!(matches!(cert.axiom, ProofAxiom::NoReachableConsumer));
    let lean = check_cert_and_export(&ops, 3, &init, &cert, "NoReachableConsumer");
    assert!(lean.contains("def supportInv") && lean.contains("theorem supportInv_runSteps"));
}

#[test]
fn axiom2_farkas_dual_direct_and_guarded_zero_axiom_lean4() {
    // Pure Farkas: ((0, 1) || 2) on [10, 4, 0], sv=0.
    let ops_a = vec![op(&[0, 1], &[], &[2])];
    let init_a = nats(&[10, 4, 0]);
    let cert_a = prove_never_certificate(&ops_a, 3, &init_a, 0, Some(&Nat::from_u64(42)))
        .expect("FarkasDual pure");
    assert!(matches!(cert_a.axiom, ProofAxiom::FarkasDual { .. }));
    let lean_a = check_cert_and_export(&ops_a, 3, &init_a, &cert_a, "FarkasDual-pure");
    assert!(lean_a.contains("def dotY") && lean_a.contains("theorem step_preserves_farkas"));
    assert!(lean_a.contains("theorem dot_pos_all"));

    // Farkas WITH unreachable consumer `(0 | 3 | )` guarded by dead x3 = 0 (requires supportInv).
    let ops_b = vec![op(&[0, 1], &[], &[2]), op(&[0], &[3], &[])];
    let init_b = nats(&[10, 4, 0, 0]);
    let cert_b = prove_never_certificate(&ops_b, 4, &init_b, 0, None).expect("FarkasDual guarded");
    assert!(matches!(cert_b.axiom, ProofAxiom::FarkasDual { .. }));
    let lean_b = check_cert_and_export(&ops_b, 4, &init_b, &cert_b, "FarkasDual-support");
    assert!(lean_b.contains("def supportInv") && lean_b.contains("theorem farkas_inv_runSteps"));
}

#[test]
fn axiom3_modular_invariant_zero_axiom_lean4() {
    // Mod-2 invariant: `(1 || 0, 0)` (+2*x1 to x0) + unreachable `(0 | 2 | )` with x0 = 3 (odd).
    let ops = vec![op(&[1], &[], &[0, 0]), op(&[0], &[2], &[])];
    let init = nats(&[3, 5, 0]);
    let cert = ProofCertificate {
        pid: None,
        width: 3,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::ModularInvariant {
            modulus: 2,
            residue: 1,
        },
    };
    let lean = check_cert_and_export(&ops, 3, &init, &cert, "ModularInvariant-mod2");
    assert!(lean.contains("def modM : Nat := 2") && lean.contains("def modR : Nat := 1"));
    assert!(lean.contains("theorem modInv_runSteps"));
}

#[test]
fn axiom4_recurrent_guard_lock_and_multi_guard_zero_axiom_lean4() {
    let ops = vec![op(&[1], &[], &[]), op(&[0, 2], &[1, 3], &[4])];
    let init = nats(&[2, 3, 10, 5, 0]);
    let cert = prove_never_certificate(&ops, 5, &init, 0, None).expect("RecurrentGuardLock");
    assert!(matches!(cert.axiom, ProofAxiom::RecurrentGuardLock { .. }));
    let lean = check_cert_and_export(&ops, 5, &init, &cert, "RecurrentGuardLock");
    assert!(lean.contains("def lockStep") && lean.contains("theorem prefix_pos"));
    assert!(lean.contains("if st.x1 > 0 then") && lean.contains("if st.x3 > 0 then"));
}

#[test]
fn axiom5_octagon_invariant_zero_axiom_lean4() {
    let ops = vec![op(&[0, 1], &[], &[2]), op(&[2, 3], &[], &[1])];
    let init = nats(&[10, 2, 0, 3]);
    let oct = try_prove_never_octagon(&ops, 4, &init, 0).expect("OctagonNeverCert");
    let cert = ProofCertificate {
        pid: None,
        width: 4,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::OctagonInvariant(oct),
    };
    let lean = check_cert_and_export(&ops, 4, &init, &cert, "OctagonInvariant");
    assert!(lean.contains("def octInv") && lean.contains("theorem octInv_stepPass"));

    // Transient > 0 octagon + real PID 1502851 on [2, 3, 1] sv=0!
    let ops_tr = vec![
        op(&[4], &[], &[1]),
        op(&[0, 1], &[], &[2]),
        op(&[2, 3], &[], &[1]),
    ];
    let init_tr = nats(&[20, 1, 0, 3, 2]);
    let oct_tr = try_prove_never_octagon(&ops_tr, 5, &init_tr, 0).expect("Octagon transient");
    let cert_tr = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: init_tr.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_tr.len(),
        axiom: ProofAxiom::OctagonInvariant(oct_tr),
    };
    let _ = check_cert_and_export(&ops_tr, 5, &init_tr, &cert_tr, "OctagonInvariant-tr");

    let (ops_150, w_150) = decode_l0(1_502_851);
    let init_150 = nats(&[2, 3, 1]);
    let cert_150 = prove_never_certificate(
        &ops_150,
        w_150,
        &init_150,
        0,
        Some(&Nat::from_u64(1_502_851)),
    )
    .expect("PID 1502851 cert");
    let _ = check_cert_and_export(&ops_150, w_150, &init_150, &cert_150, "PID-1502851");
}

#[test]
fn axiom6_euclidean_divisibility_real_pids_and_huge_2p130_zero_axiom_lean4() {
    // PID 1223239 on [1, 3, 2] (q=0) and [1, 10, 2] (q=2) sv=2 (Periodic period-2 involution).
    let (ops_122, w_122) = decode_l0(1_223_239);
    for (seed, tag) in [
        ([1u64, 3, 2], "PID-1223239-132"),
        ([1, 10, 2], "PID-1223239-1102"),
    ] {
        let init_v = nats(&seed);
        let c =
            prove_never_certificate(&ops_122, w_122, &init_v, 2, Some(&Nat::from_u64(1_223_239)))
                .expect(tag);
        assert!(matches!(c.axiom, ProofAxiom::EuclideanDivisibility(_)));
        let lean = check_cert_and_export(&ops_122, w_122, &init_v, &c, tag);
        assert!(lean.contains("theorem ray1_runSteps") && lean.contains("theorem period_iter"));
    }

    // PID 1223239 on HUGE 2^130 input (q1 > 2^129) — O(1)-size zero-axiom Lean 4 proof!
    let ub = BitBudget::unbounded();
    let pow130 = Nat::from_u64(2).pow_u64_budget(130, &ub).unwrap();
    let (a, c) = (pow130.add_u64(7), pow130.add_u64(11));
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
    .expect("PID 1223239 huge");
    let lean_huge =
        check_cert_and_export(&ops_122, w_122, &init_huge, &cert_huge, "PID-1223239-huge");
    assert!(
        lean_huge.len() < 32_000,
        "proof must remain O(1) size for q > 2^129"
    );

    // PID 2449291 fixed-point (period=1) & involution (period=2).
    let (ops_244, w_244) = decode_l0(2_449_291);
    for (seed, tag) in [
        ([1u64, 5, 2], "PID-2449291-fp"),
        ([1, 4, 2], "PID-2449291-p2"),
    ] {
        let init_v = nats(&seed);
        let c =
            prove_never_certificate(&ops_244, w_244, &init_v, 2, Some(&Nat::from_u64(2_449_291)))
                .expect(tag);
        let _ = check_cert_and_export(&ops_244, w_244, &init_v, &c, tag);
    }

    // PID 1908943 SawtoothCycle (parametric period 35!) + PID 2945012.
    let (ops_190, w_190) = decode_l0(1_908_943);
    let init_190 = nats(&[1, 2, 100, 3]);
    let cert_190 = prove_never_certificate(
        &ops_190,
        w_190,
        &init_190,
        2,
        Some(&Nat::from_u64(1_908_943)),
    )
    .expect("PID 1908943 sawtooth");
    assert!(matches!(
        cert_190.axiom,
        ProofAxiom::EuclideanDivisibility(ref e)
            if matches!(e.terminal, EuclideanTerminalKind::SawtoothCycle { .. })
    ));
    let lean_190 = check_cert_and_export(&ops_190, w_190, &init_190, &cert_190, "PID-1908943");
    assert!(lean_190.contains("Lap") && lean_190.contains("cycle_pos"));

    let (ops_294, w_294) = decode_l0(2_945_012);
    let init_294: Vec<Nat> = [1u64, 2, 100, 3]
        .iter()
        .take(w_294)
        .copied()
        .map(Nat::from_u64)
        .collect();
    if let Some(euc) = try_prove_never_euclidean(&ops_294, w_294, &init_294, 2) {
        let cert_294 = ProofCertificate {
            pid: Some("2945012".into()),
            width: w_294,
            stop_var: 2,
            initial: init_294.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops_294.len(),
            axiom: ProofAxiom::EuclideanDivisibility(euc),
        };
        let _ = check_cert_and_export(&ops_294, w_294, &init_294, &cert_294, "PID-2945012");
    }
}

#[test]
fn axiom7_geometric_saturation_and_growth_zero_axiom_lean4() {
    for (pid, tag, expect_p1) in [
        (1_741_759u64, "PID-1741759", true),
        (2_292_457, "PID-2292457", false),
        (2_440_309, "PID-2440309", false),
    ] {
        let (ops, w) = decode_l0(pid);
        let init: Vec<Nat> = [1u64, 1, 100, 1, 2, 3]
            .iter()
            .take(w)
            .copied()
            .map(Nat::from_u64)
            .collect();
        let gcert = try_prove_never_geometric(&ops, w, &init, 0).expect(tag);
        if expect_p1 {
            assert!(matches!(
                gcert.terminal,
                SaturatedTerminalCert::AffineDrift { period: 1, .. }
            ));
        }
        let cert = ProofCertificate {
            pid: Some(pid.to_string()),
            width: w,
            stop_var: 0,
            initial: init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: ops.len(),
            axiom: ProofAxiom::GeometricSaturation(gcert),
        };
        let lean = check_cert_and_export(&ops, w, &init, &cert, tag);
        assert!(lean.contains("def satInv"));
    }

    // LinearMatrix geometric saturation (period-2 support lasso) + foreign draining op `x5 -> 0`!
    let ops_lm = vec![
        op(&[0, 3], &[], &[0, 1]),
        op(&[1], &[], &[4]),
        op(&[2], &[], &[1]),
        op(&[4], &[], &[2]),
        op(&[5], &[], &[]), // foreign component draining x5 from 9 -> 0!
    ];
    let init_lm = nats(&[5, 2, 0, 0, 0, 9]);
    let cert_lm = ProofCertificate {
        pid: None,
        width: 6,
        stop_var: 0,
        initial: init_lm.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_lm.len(),
        axiom: ProofAxiom::GeometricSaturation(blind_core::l0::GeometricNeverCert {
            stop_var: 0,
            saturation_steps: 0,
            terminal: SaturatedTerminalCert::LinearMatrix {
                core_vars: vec![0, 1, 2, 3, 4],
                zero_mask: (1 << 3) | (1 << 4),
                pos_mask: 1 << 0,
                ineqs: Vec::new(),
            },
        }),
    };
    let lean_lm = check_cert_and_export(&ops_lm, 6, &init_lm, &cert_lm, "Geo-LinearMatrix-2comp");
    assert!(lean_lm.contains("def maskInv0") && lean_lm.contains("def maskInv1"));
    assert!(
        !lean_lm.contains("st.x5 > 0") && !lean_lm.contains("s5.x5"),
        "foreign drained variable x5 must never appear in maskInv or tracked chain"
    );

    // SemigroupGrowthWitness on D0 Fibonacci ops.
    let ops_d0 = vec![op(&[0], &[], &[1, 2]), op(&[1], &[], &[0])];
    let gcert = prove_growth_certificate(&ops_d0, 3, None).expect("SemigroupGrowthWitness");
    let lean_g = check_cert_and_export(&ops_d0, 3, &[], &gcert, "SemigroupGrowthWitness");
    assert!(lean_g.contains("def growthLaw") && lean_g.contains("theorem growth_law_eq"));
}

#[test]
#[ignore]
fn dump_all_7_axioms_for_lean4_audit() {
    let show = |name: &str, lean: &str| println!("===== {name} =====\n{lean}");
    let ops1 = vec![op(&[0], &[2], &[1]), op(&[1], &[], &[0, 1])];
    let i1 = nats(&[5, 3, 0]);
    show(
        "1:NoReachableConsumer",
        &export_lean4_theorem(
            &ops1,
            3,
            &i1,
            &prove_never_certificate(&ops1, 3, &i1, 0, None).unwrap(),
        ),
    );
    let ops_lm = vec![
        op(&[0, 3], &[], &[0, 1]),
        op(&[1], &[], &[4]),
        op(&[2], &[], &[1]),
        op(&[4], &[], &[2]),
        op(&[5], &[], &[]),
    ];
    let i_lm = nats(&[5, 2, 0, 0, 0, 9]);
    let c_lm = ProofCertificate {
        pid: None,
        width: 6,
        stop_var: 0,
        initial: i_lm.iter().map(Nat::to_decimal_string).collect(),
        ops_count: 5,
        axiom: ProofAxiom::GeometricSaturation(blind_core::l0::GeometricNeverCert {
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
        "7c:Geo-LinearMatrix-2comp",
        &export_lean4_theorem(&ops_lm, 6, &i_lm, &c_lm),
    );
}
