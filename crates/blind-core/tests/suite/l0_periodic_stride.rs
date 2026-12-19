use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    eval_l0_collaborative, eval_l0_component, try_eval_periodic_stride,
    try_prove_never_periodic_stride, verify_periodic_stride_cert, DeltaBranch,
    PeriodicAffineStrideCert, StrideOpChoice,
};
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate, ProofError,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_core::{EvalError, StopResult};
use blind_ir::{lower_tree, prune_dead_at_cut, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0_pruned(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    (ops, ir.width)
}

/// Exact flat-L0 compiler for `frontier_non_euler_amp4_l0` (`w=10, ops=26`).
fn build_sandpile_non_euler_amp4() -> (Vec<CompactOp>, usize, Vec<Nat>, usize) {
    // 4-node digraph: degrees=(2,2,2,2), adj=((1,2),(2,3),(3,0),(0,0,1)), init=(2,1,1,0)
    // vars: 0..4=nodes, 4=one, 5=a, 6=b, 7=fcnt(sv), 8=f0, 9=f1
    let mut ops = vec![op(&[7], &[], &[])];
    let adj: [&[u32]; 4] = [&[1, 2, 7], &[2, 3, 7], &[3, 0, 7], &[0, 0, 1, 7]];
    for (v, targets) in adj.iter().enumerate() {
        let vu = v as u32;
        ops.push(op(&[vu, 4], &[], &[5]));
        ops.push(op(&[5], &[vu], &[6, 4]));
        ops.push(op(&[5], &[], &[vu, 4]));
        ops.push(op(&[vu, 6], &[], &[8]));
        let (mut cur, mut alt) = (8u32, 9u32);
        let mut rem: Vec<u32> = targets.to_vec();
        while rem.len() > 2 || (rem.len() == 2 && rem[0] == rem[1]) {
            let first = rem.remove(0);
            ops.push(op(&[cur], &[], &[first, alt]));
            core::mem::swap(&mut cur, &mut alt);
        }
        ops.push(op(&[cur], &[], &rem));
    }
    let init = nats(&[2, 1, 1, 0, 1, 0, 0, 1, 0, 0]);
    (ops, 10, init, 7)
}

/// Exact flat-L0 compiler for `frontier_maxplus_schedule_never` (`w=10, ops=32`).
fn build_maxplus_2station() -> (Vec<CompactOp>, usize, Vec<Nat>, usize) {
    // x0' = max(x0 + 2, x1 + 5), x1' = max(x0 + 3, x1 + 1), x2 = 1
    let mut ops = vec![op(&[0], &[], &[3, 5]), op(&[1], &[], &[4, 6])];
    for (dst, cnt) in [(3u32, 2usize), (4, 5), (5, 3), (6, 1)] {
        for _ in 0..cnt {
            ops.push(op(&[2], &[], &[dst, 9]));
            ops.push(op(&[9], &[], &[2]));
        }
    }
    ops.extend([
        op(&[3, 4], &[], &[7]),
        op(&[7], &[], &[0]),
        op(&[3], &[], &[0]),
        op(&[4], &[], &[0]),
        op(&[5, 6], &[], &[8]),
        op(&[8], &[], &[1]),
        op(&[5], &[], &[1]),
        op(&[6], &[], &[1]),
    ]);
    let init = nats(&[1, 1, 1, 0, 0, 0, 0, 0, 0, 0]);
    (ops, 10, init, 0)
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
    assert!(
        src.contains("def strideState (k : Nat) : State"),
        "[{label}] missing strideState"
    );
    assert!(
        src.contains("theorem stride_base"),
        "[{label}] missing stride_base"
    );
    assert!(
        src.contains("theorem stride_step (k : Nat)"),
        "[{label}] missing stride_step"
    );
    assert!(
        src.contains("Nat.div_add_mod"),
        "[{label}] missing Nat.div_add_mod"
    );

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
                panic!("[{label}] float literal line {}: {raw}", lineno + 1);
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

fn validate_smt2_lia(src: &str, width: usize, sv: usize, label: &str) {
    assert!(
        src.contains("(set-logic LIA)"),
        "[{label}] missing LIA logic"
    );
    assert!(src.contains("(define-fun Inv "), "[{label}] missing Inv");
    assert_eq!(
        src.matches("(push 1)").count(),
        3,
        "[{label}] expected 3 VCs"
    );
    assert_eq!(
        src.matches("(check-sat)").count(),
        3,
        "[{label}] expected 3 check-sat"
    );
    assert_eq!(
        src.matches("(pop 1)").count(),
        3,
        "[{label}] expected 3 pop"
    );
    assert!(
        src.contains(&format!("(<= x{sv} 0)")),
        "[{label}] missing VC3 safety check"
    );
    for v in 0..width {
        assert!(
            src.contains(&format!("(define-fun stepPass_{v} ")),
            "[{label}] missing stepPass_{v}"
        );
    }
    let mut depth = 0i64;
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split(';').next().unwrap_or("");
        for c in code.chars() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                assert!(depth >= 0, "[{label}] unmatched `)` line {}", lineno + 1);
            }
        }
    }
    assert_eq!(depth, 0, "[{label}] unbalanced parens");
}

fn assert_eval_parity(ops: &[CompactOp], w: usize, init: &[Nat], sv: usize, label: &str) {
    let bgt = BitBudget::default();
    let region = region_from_flat_ops(ops.to_vec(), w);
    for t in [1u64, 2, 5, 13, 27, 45] {
        let tn = Nat::from_u64(t);
        let lit = eval_region_literal(&region, init, &tn, Some(sv), &bgt).unwrap();
        let stride = try_eval_periodic_stride(ops, w, init, &tn, Some(sv), &bgt)
            .unwrap()
            .unwrap_or_else(|| panic!("[{label}] try_eval_periodic_stride returned None at t={t}"));
        assert_eq!(
            stride.values, lit.values,
            "[{label}] stride values mismatch t={t}"
        );
        assert_eq!(
            stride.steps, lit.steps,
            "[{label}] stride steps mismatch t={t}"
        );
        assert_eq!(
            stride.first_zero,
            StopResult::Never,
            "[{label}] expected Never"
        );
        assert!(!stride.terminated);

        let comp = eval_l0_component(ops, w, init, &tn, Some(sv), &bgt, true).unwrap();
        assert_eq!(
            comp.values, lit.values,
            "[{label}] eval_l0_component mismatch t={t}"
        );
        let collab = eval_l0_collaborative(ops, w, init, &tn, Some(sv), &bgt, true).unwrap();
        assert_eq!(
            collab.values, lit.values,
            "[{label}] eval_l0_collaborative mismatch t={t}"
        );
    }
    // O(1) huge jump T = 10^18
    let t_huge = Nat::from_u64(1_000_000_000_000_000_000);
    let r_huge = try_eval_periodic_stride(ops, w, init, &t_huge, Some(sv), &bgt)
        .unwrap()
        .expect("O(1) T=1e18 jump");
    assert_eq!(r_huge.steps, t_huge);
    assert_eq!(r_huge.first_zero, StopResult::Never);
    assert!(!r_huge.values[sv].is_zero());
}

fn mk_stride_cert(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    sv: usize,
    pid: Option<u64>,
    ps: PeriodicAffineStrideCert,
) -> ProofCertificate {
    ProofCertificate {
        pid: pid.map(|p| p.to_string()),
        width: w,
        stop_var: sv,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::PeriodicAffineStride(ps),
    }
}

#[test]
fn mandatory_cryptid_specimens_prove_verify_eval_lean4_smt2() {
    // 1) PID 10061672 on [2,3,5,7], sv=0 (t0=1, p=1, d=[0,0,0,8]) — Axiom 13 NegativeRegimeLock!
    let (ops1, w1) = decode_l0_pruned(10_061_672);
    let init1 = nats(&[2, 3, 5, 7]);
    let ps1 = try_prove_never_periodic_stride(&ops1, w1, &init1, 0)
        .expect("PID 10061672 must prove PeriodicAffineStride");
    assert_eq!(ps1.prefix_steps, 1);
    assert_eq!(ps1.period, 1);
    assert_eq!(ps1.stride, vec!["0", "0", "0", "8"]);
    assert!(ps1.choices[0]
        .iter()
        .any(|c| matches!(c, StrideOpChoice::GuardZero { .. })));
    verify_periodic_stride_cert(&ops1, w1, &init1, 0, &ps1).unwrap();
    let stride_cert1 = mk_stride_cert(&ops1, w1, &init1, 0, Some(10_061_672), ps1);
    verify_proof_certificate(&ops1, w1, &init1, &stride_cert1).unwrap();
    validate_lean4_core_module(
        &export_lean4_theorem(&ops1, w1, &init1, &stride_cert1),
        0,
        "PID-10061672",
    );
    validate_smt2_lia(
        &export_smt2_theorem(&ops1, w1, &init1, &stride_cert1),
        w1,
        0,
        "PID-10061672",
    );
    let full_cert1 =
        prove_never_certificate(&ops1, w1, &init1, 0, Some(&Nat::from_u64(10_061_672)))
            .expect("PID 10061672 full cert");
    verify_proof_certificate(&ops1, w1, &init1, &full_cert1).unwrap();
    assert_eval_parity(&ops1, w1, &init1, 0, "PID-10061672");

    // 2) PID 20598152 on [1,6,4,1,2], sv=0 (t0=4, p=6, d=[0,0,0,0,10]) — Axiom 14 MultiPhase!
    let (ops2, w2) = decode_l0_pruned(20_598_152);
    let init2 = nats(&[1, 6, 4, 1, 2]);
    let ps2 = try_prove_never_periodic_stride(&ops2, w2, &init2, 0)
        .expect("PID 20598152 must prove PeriodicAffineStride");
    assert!(
        ps2.prefix_steps <= 4,
        "expected prefix <= 4, got {}",
        ps2.prefix_steps
    );
    assert_eq!(ps2.period, 6);
    assert_eq!(ps2.stride, vec!["0", "0", "0", "0", "10"]);
    verify_periodic_stride_cert(&ops2, w2, &init2, 0, &ps2).unwrap();
    let stride_cert2 = mk_stride_cert(&ops2, w2, &init2, 0, Some(20_598_152), ps2);
    verify_proof_certificate(&ops2, w2, &init2, &stride_cert2).unwrap();
    validate_lean4_core_module(
        &export_lean4_theorem(&ops2, w2, &init2, &stride_cert2),
        0,
        "PID-20598152",
    );
    validate_smt2_lia(
        &export_smt2_theorem(&ops2, w2, &init2, &stride_cert2),
        w2,
        0,
        "PID-20598152",
    );
    let cert2 = prove_never_certificate(&ops2, w2, &init2, 0, Some(&Nat::from_u64(20_598_152)))
        .expect("PID 20598152 full cert");
    assert!(
        matches!(&cert2.axiom, ProofAxiom::PeriodicAffineStride(_))
            || matches!(
                &cert2.axiom,
                ProofAxiom::SinkProjected { inner, .. }
                    if matches!(inner.as_ref(), ProofAxiom::PeriodicOrbit(_))
            ),
        "PID 20598152 unexpected axiom: {:?}",
        cert2.axiom
    );
    verify_proof_certificate(&ops2, w2, &init2, &cert2).unwrap();
    assert_eval_parity(&ops2, w2, &init2, 0, "PID-20598152");

    // 3) PID 34904462 on [2,3,5,7,11], sv=0 (t0=1, p=2, d=[19,0,0,0,0]) — Axiom 14 MultiPhase!
    let (ops3, w3) = decode_l0_pruned(34_904_462);
    let init3 = nats(&[2, 3, 5, 7, 11]);
    let ps3 = try_prove_never_periodic_stride(&ops3, w3, &init3, 0)
        .expect("PID 34904462 must prove PeriodicAffineStride");
    assert_eq!(ps3.prefix_steps, 1);
    assert_eq!(ps3.period, 2);
    assert_eq!(ps3.stride, vec!["19", "0", "0", "0", "0"]);
    verify_periodic_stride_cert(&ops3, w3, &init3, 0, &ps3).unwrap();
    let stride_cert3 = mk_stride_cert(&ops3, w3, &init3, 0, Some(34_904_462), ps3);
    verify_proof_certificate(&ops3, w3, &init3, &stride_cert3).unwrap();
    validate_lean4_core_module(
        &export_lean4_theorem(&ops3, w3, &init3, &stride_cert3),
        0,
        "PID-34904462",
    );
    validate_smt2_lia(
        &export_smt2_theorem(&ops3, w3, &init3, &stride_cert3),
        w3,
        0,
        "PID-34904462",
    );
    let full_cert3 =
        prove_never_certificate(&ops3, w3, &init3, 0, Some(&Nat::from_u64(34_904_462)))
            .expect("PID 34904462 full cert");
    verify_proof_certificate(&ops3, w3, &init3, &full_cert3).unwrap();
    assert_eval_parity(&ops3, w3, &init3, 0, "PID-34904462");
}

#[test]
fn mandatory_frontier_sandpile_amp4_and_maxplus_schedule_never() {
    // 4) Width-10 sandpile `frontier_non_euler_amp4_l0`
    let (ops_sp, w_sp, init_sp, sv_sp) = build_sandpile_non_euler_amp4();
    let ps_sp = try_prove_never_periodic_stride(&ops_sp, w_sp, &init_sp, sv_sp)
        .expect("frontier_non_euler_amp4_l0 must prove PeriodicAffineStride");
    assert_eq!(ps_sp.prefix_steps, 1);
    assert_eq!(ps_sp.period, 1);
    assert_eq!(ps_sp.stride[0], "1");
    verify_periodic_stride_cert(&ops_sp, w_sp, &init_sp, sv_sp, &ps_sp).unwrap();
    let stride_cert_sp = mk_stride_cert(&ops_sp, w_sp, &init_sp, sv_sp, None, ps_sp);
    verify_proof_certificate(&ops_sp, w_sp, &init_sp, &stride_cert_sp).unwrap();
    validate_lean4_core_module(
        &export_lean4_theorem(&ops_sp, w_sp, &init_sp, &stride_cert_sp),
        sv_sp,
        "sandpile-amp4-stride",
    );
    validate_smt2_lia(
        &export_smt2_theorem(&ops_sp, w_sp, &init_sp, &stride_cert_sp),
        w_sp,
        sv_sp,
        "sandpile-amp4-stride",
    );
    let cert_sp = prove_never_certificate(&ops_sp, w_sp, &init_sp, sv_sp, None)
        .expect("sandpile amp4 full cert");
    verify_proof_certificate(&ops_sp, w_sp, &init_sp, &cert_sp).unwrap();
    let lean_sp = export_lean4_theorem(&ops_sp, w_sp, &init_sp, &cert_sp);
    assert!(lean_sp.contains(&format!(
        "theorem never_zero (t : Nat) : (runSteps t initState).x{sv_sp} > 0"
    )));
    assert!(!lean_sp.contains("\naxiom ") && !lean_sp.contains("sorry"));
    validate_smt2_lia(
        &export_smt2_theorem(&ops_sp, w_sp, &init_sp, &cert_sp),
        w_sp,
        sv_sp,
        "sandpile-amp4",
    );
    assert_eval_parity(&ops_sp, w_sp, &init_sp, sv_sp, "sandpile-amp4");

    // 5) Width-10 tropical `frontier_maxplus_schedule_never`
    let (ops_mp, w_mp, init_mp, sv_mp) = build_maxplus_2station();
    let ps_mp = try_prove_never_periodic_stride(&ops_mp, w_mp, &init_mp, sv_mp)
        .expect("frontier_maxplus_schedule_never must prove PeriodicAffineStride");
    assert_eq!(ps_mp.period, 2);
    assert_eq!(ps_mp.stride[0], "8");
    assert_eq!(ps_mp.stride[1], "8");
    verify_periodic_stride_cert(&ops_mp, w_mp, &init_mp, sv_mp, &ps_mp).unwrap();
    let stride_cert_mp = mk_stride_cert(&ops_mp, w_mp, &init_mp, sv_mp, None, ps_mp);
    verify_proof_certificate(&ops_mp, w_mp, &init_mp, &stride_cert_mp).unwrap();
    validate_lean4_core_module(
        &export_lean4_theorem(&ops_mp, w_mp, &init_mp, &stride_cert_mp),
        sv_mp,
        "maxplus-2station-stride",
    );
    validate_smt2_lia(
        &export_smt2_theorem(&ops_mp, w_mp, &init_mp, &stride_cert_mp),
        w_mp,
        sv_mp,
        "maxplus-2station-stride",
    );
    let cert_mp =
        prove_never_certificate(&ops_mp, w_mp, &init_mp, sv_mp, None).expect("maxplus full cert");
    verify_proof_certificate(&ops_mp, w_mp, &init_mp, &cert_mp).unwrap();
    let lean_mp = export_lean4_theorem(&ops_mp, w_mp, &init_mp, &cert_mp);
    assert!(lean_mp.contains(&format!(
        "theorem never_zero (t : Nat) : (runSteps t initState).x{sv_mp} > 0"
    )));
    assert!(!lean_mp.contains("\naxiom ") && !lean_mp.contains("sorry"));
    validate_smt2_lia(
        &export_smt2_theorem(&ops_mp, w_mp, &init_mp, &cert_mp),
        w_mp,
        sv_mp,
        "maxplus-2station",
    );
    assert_eval_parity(&ops_mp, w_mp, &init_mp, sv_mp, "maxplus-2station");

    // BitBudget enforcement on O(1) jump: tight 32-bit cap must reject T = 10^18!
    let tight = BitBudget {
        max_value_bits: Some(32),
        ..BitBudget::default()
    };
    let err = try_eval_periodic_stride(
        &ops_mp,
        w_mp,
        &init_mp,
        &Nat::from_u64(1_000_000_000_000),
        Some(sv_mp),
        &tight,
    );
    assert!(matches!(err, Err(EvalError::Budget(_))));
}

#[test]
fn adversarial_guard_flip_and_delta_flip_and_forged_cert_rejection() {
    // Adversarial 1: Guard x1 == 0 at k=0 (`L(s0) == 0`), but `d[1] = 1 > 0` so guard flips at k=1
    // and consumes x0 (sv=0) at t=2!
    // Ops: (0 | 1 | ), (2 -> 1, 3), (3 -> 2)
    // t=0: [5, 0, 1, 0]; t=1: [5, 1, 1, 0]; t=2: [0, 2, 1, 0] -> HALTS!
    let ops_gflip = vec![
        op(&[0], &[1], &[]),
        op(&[2], &[], &[1, 3]),
        op(&[3], &[], &[2]),
    ];
    let init_gf = nats(&[5, 0, 1, 0]);
    assert!(try_prove_never_periodic_stride(&ops_gflip, 4, &init_gf, 0).is_none());
    assert!(prove_never_certificate(&ops_gflip, 4, &init_gf, 0, None).is_none());
    let forged_gf = PeriodicAffineStrideCert {
        stop_var: 0,
        prefix_steps: 0,
        period: 1,
        base_state: vec!["5".into(), "0".into(), "1".into(), "0".into()],
        stride: vec!["0".into(), "1".into(), "0".into(), "0".into()],
        choices: vec![vec![
            StrideOpChoice::GuardZero { guard_idx: 0 },
            StrideOpChoice::FireLinear,
            StrideOpChoice::FireLinear,
        ]],
    };
    assert_eq!(
        verify_periodic_stride_cert(&ops_gflip, 4, &init_gf, 0, &forged_gf),
        Err(ProofError::InvalidPeriodicStrideCertificate)
    );

    // Adversarial 2: Delta `(x1, x2)` has `x1 <= x2` at k=0 and k=1 (`x1 = 0,1,2`, `x2 = 2`),
    // flips at k=2 (`x1 = 3 > x2 = 2`) where `x1 - x2 > 0` fires a guarded consumer killing x0!
    // Ops:
    //   0: (3 -> 1, 4), 1: (4 -> 3)        // x1 += 1 each pass
    //   2: (1, 2 -> 5)                      // min(x1, x2) -> 5; leaves x1 = max(0, x1-x2), x2 = max(0, x2-x1)
    //   3: (0 | 1 | )                       // kills x0 as soon as x1 > x2!
    //   4: (5 -> 1, 2)                      // restores min to both x1 and x2 (Wait: to make x1 grow!)
    // Actually simpler: keep x1 = 1 + k, x2 = 3 (constant):
    //   0: (1 -> 5, 6), 1: (6 -> 1)        // copy x1 -> x5
    //   2: (2 -> 4, 6), 3: (6 -> 2)        // copy x2 -> x4
    //   4: (5, 4 -> )                       // x5 = ReLU(x1 - x2), x4 = ReLU(x2 - x1)
    //   5: (0 | 5 | )                       // kills x0 once x1 > x2 (at k = 3)!
    //   6: (4 -> ), 7: (5 -> )              // clear temps
    //   8: (3 -> 1, 6), 9: (6 -> 3)        // x1 += x3 = 1
    let ops_dflip = vec![
        op(&[1], &[], &[5, 6]),
        op(&[6], &[], &[1]),
        op(&[2], &[], &[4, 6]),
        op(&[6], &[], &[2]),
        op(&[5, 4], &[], &[]),
        op(&[0], &[5], &[]),
        op(&[4], &[], &[]),
        op(&[5], &[], &[]),
        op(&[3], &[], &[1, 6]),
        op(&[6], &[], &[3]),
    ];
    let init_df = nats(&[7, 1, 3, 1, 0, 0, 0]);
    // Check that it really looks affine for t=0,1,2,3 and then kills x0 at t=4!
    let mut st = init_df.clone();
    for t in 1..=3 {
        step_ops_nat(&ops_dflip, &mut st);
        assert_eq!(st[0], Nat::from_u64(7), "alive at t={t}");
        assert_eq!(st[1], Nat::from_u64(1 + t));
    }
    step_ops_nat(&ops_dflip, &mut st);
    assert_eq!(st[0], Nat::ZERO, "must die at t=4 when delta flips");
    assert!(try_prove_never_periodic_stride(&ops_dflip, 7, &init_df, 0).is_none());
    assert!(prove_never_certificate(&ops_dflip, 7, &init_df, 0, None).is_none());

    for branch in [DeltaBranch::LeftLeRight, DeltaBranch::RightLeLeft] {
        let forged_df = PeriodicAffineStrideCert {
            stop_var: 0,
            prefix_steps: 0,
            period: 1,
            base_state: vec![
                "7".into(),
                "1".into(),
                "3".into(),
                "1".into(),
                "0".into(),
                "0".into(),
                "0".into(),
            ],
            stride: vec![
                "0".into(),
                "1".into(),
                "0".into(),
                "0".into(),
                "0".into(),
                "0".into(),
                "0".into(),
            ],
            choices: vec![vec![
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireDelta(branch),
                StrideOpChoice::GuardZero { guard_idx: 0 },
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
                StrideOpChoice::FireLinear,
            ]],
        };
        assert_eq!(
            verify_periodic_stride_cert(&ops_dflip, 7, &init_df, 0, &forged_df),
            Err(ProofError::InvalidPeriodicStrideCertificate)
        );
    }

    // Tamper checks against a valid cert (`PID 10061672`)
    let (ops1, w1) = decode_l0_pruned(10_061_672);
    let init1 = nats(&[2, 3, 5, 7]);
    let valid = try_prove_never_periodic_stride(&ops1, w1, &init1, 0).unwrap();
    for bad in [
        PeriodicAffineStrideCert {
            period: 0,
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            period: 17,
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            prefix_steps: 65,
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            stop_var: 1,
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            stride: vec!["0".into(); 4],
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            stride: vec!["0".into(), "0".into(), "0".into(), "08".into()],
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            stride: vec!["0".into(), "0".into(), "0".into(), "9".into()],
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            base_state: vec!["99".into(), "3".into(), "5".into(), "7".into()],
            ..valid.clone()
        },
        PeriodicAffineStrideCert {
            choices: vec![],
            ..valid.clone()
        },
    ] {
        assert_eq!(
            verify_periodic_stride_cert(&ops1, w1, &init1, 0, &bad),
            Err(ProofError::InvalidPeriodicStrideCertificate)
        );
    }
    assert_eq!(
        verify_periodic_stride_cert(&ops1, w1, &nats(&[0, 3, 5, 7]), 0, &valid),
        Err(ProofError::InitialZero)
    );
}

#[test]
#[ignore]
fn dump_wave41_smt2_for_live_z3_audit() {
    let show = |name: &str, smt: &str| println!("===BEGIN {name}===\n{smt}\n===END {name}===");
    for (pid, seed, tag) in [
        (10_061_672u64, &[2u64, 3, 5, 7][..], "PID-10061672"),
        (20_598_152u64, &[1u64, 6, 4, 1, 2][..], "PID-20598152"),
        (34_904_462u64, &[2u64, 3, 5, 7, 11][..], "PID-34904462"),
    ] {
        let (ops, w) = decode_l0_pruned(pid);
        let init = nats(seed);
        let ps = try_prove_never_periodic_stride(&ops, w, &init, 0).unwrap();
        let cert = mk_stride_cert(&ops, w, &init, 0, Some(pid), ps);
        show(tag, &export_smt2_theorem(&ops, w, &init, &cert));
    }
    let (ops_sp, w_sp, init_sp, sv_sp) = build_sandpile_non_euler_amp4();
    let cert_sp = prove_never_certificate(&ops_sp, w_sp, &init_sp, sv_sp, None).unwrap();
    show(
        "sandpile-amp4",
        &export_smt2_theorem(&ops_sp, w_sp, &init_sp, &cert_sp),
    );

    let (ops_mp, w_mp, init_mp, sv_mp) = build_maxplus_2station();
    let cert_mp = prove_never_certificate(&ops_mp, w_mp, &init_mp, sv_mp, None).unwrap();
    show(
        "maxplus-2station",
        &export_smt2_theorem(&ops_mp, w_mp, &init_mp, &cert_mp),
    );
}
