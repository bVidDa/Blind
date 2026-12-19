use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{synthesize_program_for_sequence, SeqSynthMethod};
use blind_core::literal::eval_region_literal;
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
};
use blind_ir::{lower_tree, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn pow2(k: u32) -> Nat {
    Nat::from_u64(2)
        .pow_u64_budget(u64::from(k), &BitBudget::unbounded())
        .unwrap()
}

fn assert_clean_lean4(src: &str, sv: usize) {
    assert!(src.contains("namespace BlindCert"));
    assert!(src.contains("end BlindCert"));
    assert!(
        src.contains(&format!(
            "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0"
        )),
        "missing theorem never_zero signature"
    );
    assert!(
        !src.contains("axiom ") && !src.contains("\naxiom"),
        "Lean 4 export must be axiom-free"
    );
    assert!(
        !src.contains("sorry") && !src.contains("admit"),
        "Lean 4 export must be sorry-free"
    );
}

#[test]
fn wave37_opt01_octagon_i128_2p96_and_2p130_exact_certs_and_lean4() {
    let lim = Limits::l0();
    let pid = Nat::from_u64(2761);
    let nodes = decode(&pid, &lim, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = ir.flat_ops().unwrap();

    let p96 = pow2(96);
    let p120 = pow2(120);
    let p130 = pow2(130);

    let cases: [(&str, Vec<Nat>); 3] = [
        ("2^96", vec![p96.clone(), p96.clone(), p96.clone()]),
        (
            "2^96+7,2,2",
            vec![p96.add_u64(7), Nat::from_u64(2), Nat::from_u64(2)],
        ),
        ("2^120", vec![p120.clone(), p120.clone(), p120]),
    ];

    for (label, init) in cases {
        let cert = prove_never_certificate(ops, ir.width, &init, 0, Some(&pid))
            .unwrap_or_else(|| panic!("PID 2761 {label} must prove OctagonInvariant"));
        verify_proof_certificate(ops, ir.width, &init, &cert)
            .unwrap_or_else(|e| panic!("PID 2761 {label} failed verify: {e}"));
        match &cert.axiom {
            ProofAxiom::OctagonInvariant(oct) => {
                assert!(
                    oct.invariants
                        .iter()
                        .any(|b| b.rhs_const.unsigned_abs() > i64::MAX as u128),
                    "PID 2761 {label} should contain >64-bit i128 rhs_const"
                );
            }
            other => panic!("PID 2761 {label}: expected OctagonInvariant, got {other:?}"),
        }
        let lean = export_lean4_theorem(ops, ir.width, &init, &cert);
        assert_clean_lean4(&lean, 0);
        assert!(lean.contains("def octInv"));
    }

    // Above OctagonDbm i128/8 cap (2^130): Octagon must cleanly return None without panicking,
    // while arbitrary-precision Axiom 16 PassLinearInvariant now certifies PID 2761 at 2^130!
    // Must also not steal Axiom 9 GeometricSaturation on PID 1741759 at 2^130.
    let p130_init = vec![p130.clone(), p130.clone(), p130.clone()];
    assert!(blind_core::l0::try_prove_never_octagon(ops, ir.width, &p130_init, 0).is_none());
    let p130_cert = prove_never_certificate(ops, ir.width, &p130_init, 0, Some(&pid))
        .expect("PID 2761 at 2^130 should now be certified by BigInt PassLinearInvariant");
    assert!(matches!(
        p130_cert.axiom,
        ProofAxiom::PassLinearInvariant(_)
    ));
    verify_proof_certificate(ops, ir.width, &p130_init, &p130_cert).unwrap();
    assert_clean_lean4(
        &export_lean4_theorem(ops, ir.width, &p130_init, &p130_cert),
        0,
    );
    let g_pid = Nat::from_u64(1_741_759);
    let g_ir = lower_tree(&decode(&g_pid, &lim, None).unwrap()).unwrap();
    let g_ops = g_ir.flat_ops().unwrap();
    let g_init = vec![Nat::ONE, Nat::ONE, p130.add_u64(4), Nat::ONE];
    let g_cert = prove_never_certificate(g_ops, g_ir.width, &g_init, 0, Some(&g_pid)).unwrap();
    assert!(matches!(g_cert.axiom, ProofAxiom::GeometricSaturation(_)));
    verify_proof_certificate(g_ops, g_ir.width, &g_init, &g_cert).unwrap();
}

/// Build an `n`-step shift-register guard-lock program on `width = n + 3` variables:
///   var 0 = stop_var, var 1 = guard, var 2 = drain partner, var 3 = drain temp,
///   vars 4..4+(n-1) = shift chain feeding guard var 1 (`x_{k+1} -> x_k -> ... -> x_4 -> x_1`).
fn build_n_step_guard_lock(n: usize) -> (Vec<CompactOp>, usize) {
    assert!(n >= 2);
    let mut ops = vec![
        op(&[0, 2], &[1], &[3]),
        op(&[3], &[1], &[2]),
        op(&[1], &[], &[]),
        op(&[4], &[], &[1]),
    ];
    for step in 2..n {
        let prev = (step + 2) as u32;
        let curr = (step + 3) as u32;
        ops.push(op(&[curr], &[], &[prev]));
    }
    (ops, n + 3)
}

#[test]
fn wave37_opt04_recurrent_guard_lock_pid_389701053447688_and_depth_16() {
    // 1. Exact benchmark PID 389701053447688 (`t_g4`, 4-step guard-lock chain).
    let lim = Limits::l0();
    let pid = Nat::from_u64(389_701_053_447_688);
    let nodes = decode(&pid, &lim, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = ir.flat_ops().unwrap();
    let init = nats(&[10, 2, 1, 0, 1, 1, 1]);
    let cert = prove_never_certificate(ops, ir.width, &init, 0, Some(&pid))
        .expect("PID 389701053447688 must prove RecurrentGuardLock");
    assert_eq!(
        cert.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 4 }
    );
    verify_proof_certificate(ops, ir.width, &init, &cert).unwrap();
    let lean = export_lean4_theorem(ops, ir.width, &init, &cert);
    assert_clean_lean4(&lean, 0);
    assert!(lean.contains("def lockStep : Nat := 4"));

    // Negative control: x0 = 6 drains 6 -> 4 -> 2 -> 0 at step 3 before guard dies at step 4!
    let init_hit = nats(&[6, 2, 1, 0, 1, 1, 1]);
    assert!(
        prove_never_certificate(ops, ir.width, &init_hit, 0, Some(&pid)).is_none(),
        "must NOT prove Never when stop_var hits 0 at step 3"
    );

    // 2. Deeper shift-register guard locks at n = 8 and n = 16 (cap boundary).
    for &depth in &[8usize, 16usize] {
        let (chain_ops, width) = build_n_step_guard_lock(depth);
        // x0 = 2*depth + 2 survives `depth` drains of 2/step with x0 = 2 > 0 at lock step!
        let mut init_safe = vec![Nat::ONE; width];
        init_safe[0] = Nat::from_u64((2 * depth + 2) as u64);
        init_safe[2] = Nat::from_u64(2);
        init_safe[3] = Nat::ZERO;

        let c = prove_never_certificate(&chain_ops, width, &init_safe, 0, None)
            .unwrap_or_else(|| panic!("{depth}-step guard lock must prove Never"));
        assert_eq!(
            c.axiom,
            ProofAxiom::RecurrentGuardLock {
                prefix_steps: depth
            }
        );
        verify_proof_certificate(&chain_ops, width, &init_safe, &c).unwrap();
        let lean_d = export_lean4_theorem(&chain_ops, width, &init_safe, &c);
        assert_clean_lean4(&lean_d, 0);
        assert!(lean_d.contains(&format!("def lockStep : Nat := {depth}")));

        // Negative control: x0 = 2*(depth - 1) hits 0 at step `depth - 1` -> MUST return None!
        let mut init_fail = init_safe.clone();
        init_fail[0] = Nat::from_u64((2 * (depth - 1)) as u64);
        assert!(
            prove_never_certificate(&chain_ops, width, &init_fail, 0, None).is_none(),
            "false Never on {depth}-step chain halting at step {}",
            depth - 1
        );
    }

    // 3. Countdown guard-lock regression (`k -> k-1 -> ... -> 0` keeps same support mask until lock!):
    //    `(((0, 4), (1,), (5,)), ((5,), (1,), (4,)), ((1, 2), (), (3,)), ((3,), (), (2,)))`
    //    with `x0 = 2^130` (bypasses OctagonDbm cap), `x1 = countdown in {2, 5}`, `x2 = 1`, `x4 = 1`.
    let cd_ops = vec![
        op(&[0, 4], &[1], &[5]),
        op(&[5], &[1], &[4]),
        op(&[1, 2], &[], &[3]),
        op(&[3], &[], &[2]),
    ];
    let p130 = pow2(130);
    for &cd in &[2usize, 5usize] {
        let init_cd = vec![
            p130.clone(),
            Nat::from_u64(cd as u64),
            Nat::ONE,
            Nat::ZERO,
            Nat::ONE,
            Nat::ZERO,
        ];
        let c = prove_never_certificate(&cd_ops, 6, &init_cd, 0, None)
            .unwrap_or_else(|| panic!("countdown guard lock x1={cd} at 2^130 must prove Never"));
        assert_eq!(c.axiom, ProofAxiom::RecurrentGuardLock { prefix_steps: cd });
        verify_proof_certificate(&cd_ops, 6, &init_cd, &c).unwrap();
        let lean_cd = export_lean4_theorem(&cd_ops, 6, &init_cd, &c);
        assert_clean_lean4(&lean_cd, 0);
        assert!(lean_cd.contains(&format!("def lockStep : Nat := {cd}")));
    }
    // Negative control on countdown: x0 = 4 < x1 = 5 => x0 hits 0 at step 4 -> MUST return None!
    let init_cd_hit = nats(&[4, 5, 1, 0, 1, 0]);
    assert!(prove_never_certificate(&cd_ops, 6, &init_cd_hit, 0, None).is_none());

    // 4. Depth 17 now succeeds under the raised 2048-step cap, while a forged 2049-step cert fails.
    let (ops17, w17) = build_n_step_guard_lock(17);
    let mut init17 = vec![Nat::ONE; w17];
    init17[0] = Nat::from_u64(40);
    init17[2] = Nat::from_u64(2);
    init17[3] = Nat::ZERO;
    let c17 = prove_never_certificate(&ops17, w17, &init17, 0, None)
        .expect("17-step guard lock must prove Never under 2048 cap");
    assert_eq!(
        c17.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 17 }
    );
    verify_proof_certificate(&ops17, w17, &init17, &c17).unwrap();
    let lean17 = export_lean4_theorem(&ops17, w17, &init17, &c17);
    assert_clean_lean4(&lean17, 0);
    assert!(lean17.contains("def lockStep : Nat := 17"));

    let mut forged2049 = c17;
    forged2049.axiom = ProofAxiom::RecurrentGuardLock { prefix_steps: 2049 };
    assert!(
        verify_proof_certificate(&ops17, w17, &init17, &forged2049).is_err(),
        "forged 2049-step RecurrentGuardLock must be rejected"
    );
}

#[test]
fn wave37_opt12_pascal_order_template_cache_and_exact_dispatch() {
    let bgt = BitBudget::default();
    let lim = Limits::d0();

    let check_gen = |seq: &[u64], expected_tail: &[u64]| -> (String, SeqSynthMethod) {
        let ns = nats(seq);
        let prog = synthesize_program_for_sequence(&ns, 5, None)
            .unwrap_or_else(|| panic!("synthesis failed for {seq:?}"));
        assert_eq!(prog.verified_prefix_len, seq.len());
        let pid = Nat::from_decimal_str(&prog.pid).unwrap();
        let nodes = decode(&pid, &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let init: Vec<Nat> = prog
            .initial_state
            .iter()
            .map(|s| Nat::from_decimal_str(s).unwrap())
            .collect();
        for (k, &exp) in expected_tail.iter().enumerate() {
            let step = Nat::from_u64((seq.len() + k) as u64);
            let res = eval_region_literal(&ir, &init, &step, None, &bgt).unwrap();
            assert_eq!(res.values[prog.output_var], Nat::from_u64(exp));
        }
        (prog.pid, prog.method)
    };

    // 1. Constant keeps PeriodicCycleDag(period=1).
    let (_, m_const) = check_gen(&[7, 7, 7, 7, 7, 7], &[7, 7]);
    assert_eq!(m_const, SeqSynthMethod::PeriodicCycleDag { period: 1 });

    // 2. Polynomials (deg 1..=4) hit cached PolynomialPascalDag and share canonical PIDs by degree!
    let (_, m_nat) = check_gen(&[1, 2, 3, 4, 5, 6, 7, 8], &[9, 10]);
    assert_eq!(m_nat, SeqSynthMethod::PolynomialPascalDag { degree: 1 });

    let (pid_tri, m_tri) = check_gen(&[0, 1, 3, 6, 10, 15, 21, 28], &[36, 45]);
    let (pid_sq, m_sq) = check_gen(&[0, 1, 4, 9, 16, 25, 36, 49], &[64, 81]);
    let (pid_pent, m_pent) = check_gen(&[0, 1, 5, 12, 22, 35, 51, 70], &[92, 117]);
    let (pid_hex, m_hex) = check_gen(&[0, 1, 6, 15, 28, 45, 66, 91], &[120, 153]);
    let (pid_obl, m_obl) = check_gen(&[0, 2, 6, 12, 20, 30, 42, 56], &[72, 90]);
    for (m, pid) in [
        (m_tri, &pid_tri),
        (m_sq, &pid_sq),
        (m_pent, &pid_pent),
        (m_hex, &pid_hex),
        (m_obl, &pid_obl),
    ] {
        assert_eq!(m, SeqSynthMethod::PolynomialPascalDag { degree: 2 });
        assert_eq!(pid, &pid_sq, "all degree-2 polynomials share cached PID");
    }

    let (_, m_cube) = check_gen(&[0, 1, 8, 27, 64, 125, 216, 343], &[512, 729]);
    assert_eq!(m_cube, SeqSynthMethod::PolynomialPascalDag { degree: 3 });

    let (_, m_p4) = check_gen(&[0, 1, 16, 81, 256, 625, 1296, 2401, 4096], &[6561, 10000]);
    assert_eq!(m_p4, SeqSynthMethod::PolynomialPascalDag { degree: 4 });

    // 3. Geometric & C-finite recurrences still dispatch to CompanionDag cleanly.
    let (_, m_pow2) = check_gen(&[1, 2, 4, 8, 16, 32, 64, 128], &[256, 512]);
    assert_eq!(m_pow2, SeqSynthMethod::CompanionDag { order: 1 });
    let (_, m_fib) = check_gen(&[1, 1, 2, 3, 5, 8, 13, 21], &[34, 55]);
    assert_eq!(m_fib, SeqSynthMethod::CompanionDag { order: 2 });
    let (_, m_trib) = check_gen(&[0, 0, 1, 1, 2, 4, 7, 13, 24, 44], &[81, 149]);
    assert_eq!(m_trib, SeqSynthMethod::CompanionDag { order: 3 });

    // 4. Catalan now synthesizes via rational P-recursive CALL; Primes remain non-holonomic None.
    let cat_prog = synthesize_program_for_sequence(&nats(&[1, 1, 2, 5, 14, 42, 132, 429]), 5, None)
        .expect("Catalan must synthesize via PRecursiveRationalCall");
    assert_eq!(
        cat_prog.method,
        SeqSynthMethod::PRecursiveRationalCall {
            p1: 4,
            p0: 2,
            q1: 1,
            q0: 2,
        }
    );
    assert!(
        synthesize_program_for_sequence(&nats(&[2, 3, 5, 7, 11, 13, 17, 19]), 5, None).is_none()
    );

    // 5. BigInt quadratic `n^2 + 2^80` verifies bit-for-bit via cached Pascal template.
    let base = pow2(80);
    let big_sq: Vec<Nat> = (0u64..8).map(|n| base.add_u64(n * n)).collect();
    let big_prog = synthesize_program_for_sequence(&big_sq, 5, None)
        .expect("BigInt quadratic must synthesize");
    assert_eq!(
        big_prog.method,
        SeqSynthMethod::PolynomialPascalDag { degree: 2 }
    );
    assert_eq!(big_prog.pid, pid_sq);

    // 6. Tight `max_ops = Some(1)` is still respected (degree-2 Pascal requires > 1 op).
    assert!(
        synthesize_program_for_sequence(&nats(&[0, 1, 4, 9, 16, 25, 36]), 5, Some(1)).is_none()
    );
}
