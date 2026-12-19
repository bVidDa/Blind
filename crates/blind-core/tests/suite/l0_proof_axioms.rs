use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    eval_l0_collaborative, try_eval_positive_regime, try_prove_never_periodic_orbit,
    try_prove_never_positive_regime, verify_pass_modular_cert, PeriodicOrbitCert,
    PositiveRegimeCert,
};
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate, ProofError,
};
use blind_core::StopResult;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp, RegionIr};
use std::sync::Arc;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Arc<RegionIr>, Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    let w = ir.width;
    (ir, ops, w)
}

fn validate_lean4_core_module(src: &str, sv: usize, label: &str) {
    for bad in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
    ] {
        assert!(
            !src.contains(bad),
            "[{label}] forbidden token `{bad}`:\n{src}"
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
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(src.contains(&sig), "[{label}] missing `{sig}`:\n{src}");
    let mut stack = Vec::new();
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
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
                panic!("[{label}] float literal on line {}: `{raw}`", lineno + 1);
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

fn check_cert_and_lean4(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    cert: &ProofCertificate,
    label: &str,
) -> String {
    verify_proof_certificate(ops, w, init, cert)
        .unwrap_or_else(|e| panic!("[{label}] verify failed: {e}"));
    let lean = export_lean4_theorem(ops, w, init, cert);
    validate_lean4_core_module(&lean, cert.stop_var, label);
    lean
}

fn assert_literal_parity(pid: u64, init: &[Nat], steps: u64, sv: Option<usize>) {
    let (ir, ops, w) = decode_l0(pid);
    let bgt = BitBudget::default();
    let t = Nat::from_u64(steps);
    let lit = eval_region_literal(&ir, init, &t, sv, &bgt).unwrap();
    let fast = eval_l0_collaborative(&ops, w, init, &t, sv, &bgt, true).unwrap();
    assert_eq!(
        fast.values, lit.values,
        "values mismatch pid={pid} t={steps} sv={sv:?}"
    );
    assert_eq!(
        fast.steps, lit.steps,
        "steps mismatch pid={pid} t={steps} sv={sv:?}"
    );
    assert_eq!(
        fast.terminated, lit.terminated,
        "term mismatch pid={pid} t={steps} sv={sv:?}"
    );
    if lit.terminated {
        assert_eq!(fast.first_zero, lit.first_zero);
    } else if fast.first_zero == StopResult::Never {
        if let Some(s) = sv {
            let mut st = init.to_vec();
            for k in 0..=steps.max(64) {
                assert!(
                    !st[s].is_zero(),
                    "FALSE NEVER pid={pid} sv={s} hit at k={k}"
                );
                step_ops_nat(&ops, &mut st);
            }
        }
    }
}

#[test]
fn axiom10_periodic_orbit_torus_and_cryptids_zero_axiom_lean4() {
    // 1) PID 7354737 on [5,7,11,13] (period=9) and [5,1,5,1] (period=6)
    let (_, ops, w) = decode_l0(7_354_737);
    for (seed, exp_pfx, exp_per, tag) in [
        ([5u64, 7, 11, 13], 1, 9, "7354737-571113"),
        ([5u64, 1, 5, 1], 1, 6, "7354737-5151"),
    ] {
        let init = nats(&seed);
        let cert = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(7_354_737)))
            .expect("must prove PeriodicOrbit");
        assert_eq!(
            cert.axiom,
            ProofAxiom::PeriodicOrbit(PeriodicOrbitCert {
                stop_var: 0,
                prefix_steps: exp_pfx,
                period: exp_per,
            })
        );
        let lean = check_cert_and_lean4(&ops, w, &init, &cert, tag);
        assert!(lean.contains("theorem anchor_cycle") && lean.contains("Nat.div_add_mod"));
    }
    // Negative control: [2,3,5,7] hits x0 = 0 at t = 2 -> MUST return None!
    assert!(prove_never_certificate(&ops, w, &nats(&[2, 3, 5, 7]), 0, None).is_none());

    // 2) PID 9448010 on [3,2,2,2]: proven by PositiveRegimeLock (period-2 cone!) AND direct PeriodicOrbit (1, 4)
    let (_, ops_944, w_944) = decode_l0(9_448_010);
    let init_944 = nats(&[3, 2, 2, 2]);
    let cert_944 = prove_never_certificate(
        &ops_944,
        w_944,
        &init_944,
        0,
        Some(&Nat::from_u64(9_448_010)),
    )
    .expect("9448010 Never");
    assert!(matches!(
        cert_944.axiom,
        ProofAxiom::PositiveRegimeLock(_) | ProofAxiom::PeriodicOrbit(_)
    ));
    let _ = check_cert_and_lean4(&ops_944, w_944, &init_944, &cert_944, "9448010-3222");
    let po_944 =
        try_prove_never_periodic_orbit(&ops_944, w_944, &init_944, 0).expect("9448010 orbit");
    assert_eq!(
        po_944,
        PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 1,
            period: 4
        }
    );
    let cert_944_po = ProofCertificate {
        pid: Some("9448010".into()),
        width: w_944,
        stop_var: 0,
        initial: init_944.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_944.len(),
        axiom: ProofAxiom::PeriodicOrbit(po_944),
    };
    let _ = check_cert_and_lean4(&ops_944, w_944, &init_944, &cert_944_po, "9448010-orbit");
    assert!(prove_never_certificate(&ops_944, w_944, &nats(&[2, 2, 2, 2]), 0, None).is_none());

    // 3) Zero-prefix periodic orbit (`prefix_steps = 0`) direct cert + Lean 4 export
    let mut anchor = nats(&[5, 7, 11, 13]);
    step_ops_nat(&ops, &mut anchor);
    let po0 = try_prove_never_periodic_orbit(&ops, w, &anchor, 0).expect("prefix=0 orbit");
    assert_eq!(po0.prefix_steps, 0);
    assert_eq!(po0.period, 9);
    let cert0 = ProofCertificate {
        pid: Some("7354737".into()),
        width: w,
        stop_var: 0,
        initial: anchor.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::PeriodicOrbit(po0),
    };
    let lean0 = check_cert_and_lean4(&ops, w, &anchor, &cert0, "7354737-prefix0");
    assert!(!lean0.contains("anchorState"));

    // 4) Tamper rejection
    let init_57 = nats(&[5, 7, 11, 13]);
    let base_cert = prove_never_certificate(&ops, w, &init_57, 0, None).unwrap();
    for bad_po in [
        PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 1,
            period: 0,
        },
        PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 1,
            period: 8,
        },
        PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 1,
            period: 257,
        },
        PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 2049,
            period: 9,
        },
        PeriodicOrbitCert {
            stop_var: 1,
            prefix_steps: 1,
            period: 9,
        },
    ] {
        let mut c = base_cert.clone();
        c.axiom = ProofAxiom::PeriodicOrbit(bad_po);
        assert_eq!(
            verify_proof_certificate(&ops, w, &init_57, &c),
            Err(ProofError::InvalidPeriodicOrbitCertificate)
        );
    }
    assert_eq!(
        verify_proof_certificate(&ops, w, &nats(&[2, 3, 5, 7]), &base_cert),
        Err(ProofError::InvalidPeriodicOrbitCertificate)
    );
}

#[test]
fn axiom11_trispectral_exponentials_eval_parity_and_lean4() {
    let bgt = BitBudget::default();
    for (pid, tag) in [
        (3_342_217u64, "3342217-phi"),
        (3_343_513u64, "3343513-2x"),
        (6_686_005u64, "6686005-silver"),
    ] {
        let (_, ops, w) = decode_l0(pid);
        for seed in [[1u64, 1, 1, 1], [2, 2, 2, 2]] {
            let init = nats(&seed);
            for t in [1u64, 2, 5, 16, 40] {
                for sv in [None, Some(0), Some(1), Some(2), Some(3)] {
                    assert_literal_parity(pid, &init, t, sv);
                }
            }
            // Fast O(log t) evaluation & StopResult::Never on sv = 2 at T = 2000
            let res2 =
                eval_l0_collaborative(&ops, w, &init, &Nat::from_u64(2000), Some(2), &bgt, true)
                    .unwrap();
            assert_eq!(
                res2.first_zero,
                StopResult::Never,
                "{tag} {seed:?} sv=2 must be Never"
            );
            assert!(!res2.terminated);
            // sv = 1 hits 0 at t = 1
            let res1 =
                eval_l0_collaborative(&ops, w, &init, &Nat::from_u64(2000), Some(1), &bgt, true)
                    .unwrap();
            assert_eq!(res1.first_zero, StopResult::Found(Nat::ONE));
            assert!(prove_never_certificate(&ops, w, &init, 1, None).is_none());

            // Proof certificate + zero-axiom Lean 4 for sv = 2 (and all non-zero vars 0, 2, 3)
            for sv in [0usize, 2, 3] {
                let cert = prove_never_certificate(&ops, w, &init, sv, Some(&Nat::from_u64(pid)))
                    .unwrap_or_else(|| panic!("{tag} {seed:?} sv={sv} must prove Never"));
                if sv == 2 {
                    assert!(
                        matches!(cert.axiom, ProofAxiom::PositiveRegimeLock(_)),
                        "{tag} {seed:?} sv=2 expected PositiveRegimeLock, got {:?}",
                        cert.axiom
                    );
                }
                let lean = check_cert_and_lean4(&ops, w, &init, &cert, &format!("{tag}-sv{sv}"));
                if matches!(cert.axiom, ProofAxiom::PositiveRegimeLock(_)) {
                    assert!(lean.contains("def regimeInv") && lean.contains("theorem regime_init"));
                }
            }
        }
    }
}

#[test]
fn axiom11_24b_25b_cryptids_and_tamper_rejection() {
    let bgt = BitBudget::default();
    let t_huge = Nat::from_u64(1_000_000_000_000);
    for (pid, tag) in [
        (9_451_340u64, "9451340"),
        (17_723_714u64, "17723714"),
        (18_011_084u64, "18011084"),
    ] {
        let (_, ops, w) = decode_l0(pid);
        for seed in [[3u64, 2, 2, 2], [2, 3, 5, 7]] {
            let init = nats(&seed);
            for t in [1u64, 2, 5, 17, 36] {
                assert_literal_parity(pid, &init, t, None);
                assert_literal_parity(pid, &init, t, Some(0));
            }
            let r_huge =
                eval_l0_collaborative(&ops, w, &init, &t_huge, Some(0), &bgt, true).unwrap();
            assert_eq!(
                r_huge.first_zero,
                StopResult::Never,
                "{tag} {seed:?} T=1e12 must be Never"
            );
            let cert = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid)))
                .unwrap_or_else(|| panic!("{tag} {seed:?} must prove Never"));
            let _ = check_cert_and_lean4(&ops, w, &init, &cert, &format!("{tag}-{seed:?}"));
        }
        // Halting control: [2,2,2,2] hits x0 = 0 at t = 1 -> MUST return None!
        assert!(prove_never_certificate(&ops, w, &nats(&[2, 2, 2, 2]), 0, None).is_none());
    }

    // Tamper rejection on PositiveRegimeLock
    let (_, ops, w) = decode_l0(3_342_217);
    let init = nats(&[1, 1, 1, 1]);
    let reg =
        try_prove_never_positive_regime(&ops, w, &init, 2).expect("3342217 PositiveRegimeCert");
    let valid = ProofCertificate {
        pid: Some("3342217".into()),
        width: w,
        stop_var: 2,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::PositiveRegimeLock(reg.clone()),
    };
    verify_proof_certificate(&ops, w, &init, &valid).unwrap();

    for bad_reg in [
        PositiveRegimeCert {
            period: 3,
            ..reg.clone()
        },
        PositiveRegimeCert {
            period: 0,
            ..reg.clone()
        },
        PositiveRegimeCert {
            transient_steps: 99,
            ..reg.clone()
        },
        PositiveRegimeCert {
            ineqs: vec![(vec![i64::MIN, 0, 0, 0], false)],
            ..reg.clone()
        },
        PositiveRegimeCert {
            ineqs: vec![],
            pos_mask: 0,
            ..reg.clone()
        },
        PositiveRegimeCert {
            stop_var: 1,
            ..reg.clone()
        },
    ] {
        let mut c = valid.clone();
        c.axiom = ProofAxiom::PositiveRegimeLock(bad_reg);
        assert_eq!(
            verify_proof_certificate(&ops, w, &init, &c),
            Err(ProofError::InvalidPositiveRegimeCertificate)
        );
    }
    // Valid cert for sv=2 must fail on initial state with x2 = 0
    assert_eq!(
        verify_proof_certificate(&ops, w, &nats(&[1, 1, 0, 1]), &valid),
        Err(ProofError::InitialZero)
    );
}

#[test]
fn axiom12_pass_modular_invariant_canonical_tipl_and_lean4() {
    // 1) Canonical TIPL `x0 -> 3*x0` (every op has |d| <= 1, x0 IS consumed, Farkas is UNSAT!)
    let ops_3x = vec![
        op(&[0], &[], &[1, 2]),
        op(&[1], &[], &[0, 3]),
        op(&[2], &[], &[0]),
        op(&[3], &[], &[0]),
    ];
    for (x0, exp_m, exp_r) in [(1u64, 2u64, 1u64), (2, 4, 2), (12, 8, 4)] {
        let init = nats(&[x0, 0, 0, 0]);
        let cert = prove_never_certificate(&ops_3x, 4, &init, 0, None)
            .unwrap_or_else(|| panic!("x0={x0} must prove PassModularInvariant"));
        assert_eq!(
            cert.axiom,
            ProofAxiom::PassModularInvariant {
                modulus: exp_m,
                residue: exp_r,
                support_zero_mask: (1u64 << 1) | (1u64 << 2) | (1u64 << 3),
            }
        );
        let lean = check_cert_and_lean4(&ops_3x, 4, &init, &cert, &format!("passmod-3x-{x0}"));
        assert!(lean.contains("def passModInv") && lean.contains("theorem passModInv_stepPass"));
    }

    // 2) Canonical TIPL with LIVE delta + `+2*(x1 - min(x1,x5))` parity preservation + dead var x4
    let ops_delta_mod = vec![
        op(&[1, 5], &[], &[6]),
        op(&[1], &[], &[0, 2]),
        op(&[2], &[], &[0]),
        op(&[0], &[], &[3]),
        op(&[3], &[], &[0]),
        op(&[0], &[4], &[]), // guarded by dead x4 = 0
    ];
    let init_dm = nats(&[3, 5, 0, 0, 0, 2, 0]);
    let cert_dm = prove_never_certificate(&ops_delta_mod, 7, &init_dm, 0, None)
        .expect("delta pass-mod must prove");
    assert_eq!(
        cert_dm.axiom,
        ProofAxiom::PassModularInvariant {
            modulus: 2,
            residue: 1,
            support_zero_mask: (1u64 << 2) | (1u64 << 3) | (1u64 << 4),
        }
    );
    let lean_dm = check_cert_and_lean4(&ops_delta_mod, 7, &init_dm, &cert_dm, "passmod-delta");
    assert!(lean_dm.contains("st.x4 = 0") && lean_dm.contains("st.x0 % modM = modR"));

    // 3) Negative control: parity-breaking delta on x0 (`(x0, x1) -> x2`) hits 0 -> None
    let ops_hit = vec![op(&[0, 1], &[], &[2]), op(&[2], &[], &[1])];
    assert!(prove_never_certificate(&ops_hit, 3, &nats(&[3, 5, 0]), 0, None).is_none());

    // 4) Tamper rejection
    let valid_zm = (1u64 << 2) | (1u64 << 3) | (1u64 << 4);
    for (m, r, zm) in [
        (1u64, 0u64, valid_zm),
        (2, 0, valid_zm),
        (2, 2, valid_zm),
        (3, 1, valid_zm),          // wrong modulus: +2*x1 != 0 mod 3!
        (2, 1, 0),                 // missing dead x4 -> consumer (0|4|) could fire!
        (2, 1, valid_zm | 1 << 1), // forged zero mask on nonzero x1!
        (2, 1, valid_zm | 1 << 6), // forged zero mask on x6 which becomes nonzero!
        (2, 1, 1 << 7),            // out-of-range bit >= width!
    ] {
        let mut c = cert_dm.clone();
        c.axiom = ProofAxiom::PassModularInvariant {
            modulus: m,
            residue: r,
            support_zero_mask: zm,
        };
        assert_eq!(
            verify_proof_certificate(&ops_delta_mod, 7, &init_dm, &c),
            Err(ProofError::InvalidPassModularInvariant),
            "tampered ({m}, {r}, {zm:#b}) must fail"
        );
    }

    // 5) Critic regressions: (a) self-delta `s0 == s1` halts at t=1 and MUST NOT verify PassMod!
    let self_delta = vec![op(&[0, 0], &[], &[])];
    let init_sd = nats(&[1]);
    assert!(!verify_pass_modular_cert(
        &self_delta,
        1,
        &init_sd,
        0,
        2,
        1,
        0
    ));
    assert!(prove_never_certificate(&self_delta, 1, &init_sd, 0, None).is_none());
    let forged_sd = ProofCertificate {
        pid: None,
        width: 1,
        stop_var: 0,
        initial: vec!["1".into()],
        ops_count: 1,
        axiom: ProofAxiom::PassModularInvariant {
            modulus: 2,
            residue: 1,
            support_zero_mask: 0,
        },
    };
    assert_eq!(
        verify_proof_certificate(&self_delta, 1, &init_sd, &forged_sd),
        Err(ProofError::InvalidPassModularInvariant)
    );

    // (b) Period-2 PositiveRegimeLock MUST NOT apply M_even SupportGraph to odd state `st1`!
    let p2_ops = vec![
        op(&[0], &[], &[1, 2]),
        op(&[2, 3], &[], &[0]),
        op(&[1], &[], &[0, 3]),
        op(&[4], &[5], &[]),
        op(&[6], &[5], &[4]),
        op(&[0], &[7], &[1, 4]),
        op(&[1], &[], &[0]),
        op(&[5], &[2], &[1]),
        op(&[7], &[], &[5]),
        op(&[1], &[], &[7]),
    ];
    let p2_init = nats(&[3, 0, 2, 2, 1, 1, 1, 0]);
    let bgt = BitBudget::default();
    let pr =
        try_eval_positive_regime(&p2_ops, 8, &p2_init, &Nat::from_u64(100), Some(4), &bgt).unwrap();
    assert!(
        pr.is_none()
            || pr
                .as_ref()
                .is_some_and(|r| r.first_zero == StopResult::Found(Nat::from_u64(3)))
    );
    let col = eval_l0_collaborative(
        &p2_ops,
        8,
        &p2_init,
        &Nat::from_u64(100),
        Some(4),
        &bgt,
        true,
    )
    .unwrap();
    assert!(col.terminated && col.first_zero == StopResult::Found(Nat::from_u64(3)));
    assert!(prove_never_certificate(&p2_ops, 8, &p2_init, 4, None).is_none());
}
