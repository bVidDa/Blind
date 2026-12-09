use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    analyze_rational_spectrum, build_quasi_pascal_matrix, infer_quasi_polynomial_diffs,
    infer_rational_p_recurrence, infer_stern_diatomic, synthesize_program_for_sequence,
    try_synthesize_prec_rational_call, try_synthesize_quasi_polynomial_pascal,
    try_synthesize_stern_diatomic_call, SeqSynthMethod, SynthesizedSequenceProgram,
};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::lower_tree;
use std::time::Instant;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn limits_for_prog(prog: &SynthesizedSequenceProgram) -> Limits {
    match prog.limits_mode.as_str() {
        "d0" => Limits::d0(),
        "canonical" => Limits::default(),
        other => panic!("unexpected limits_mode: {other}"),
    }
}

fn verify_prefix_and_tail(
    prefix: &[u64],
    expected_tail: &[u64],
    max_order: usize,
) -> (SynthesizedSequenceProgram, blind_ir::RegionIr, Vec<Nat>) {
    let seq = nats(prefix);
    let prog = synthesize_program_for_sequence(&seq, max_order, None)
        .unwrap_or_else(|| panic!("expected synthesis for prefix {prefix:?}"));
    assert_eq!(prog.verified_prefix_len, prefix.len());

    let pid = Nat::from_decimal_str(&prog.pid).unwrap();
    let lim = limits_for_prog(&prog);
    let nodes = decode(&pid, &lim, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    assert_eq!(ir.width, prog.width);
    assert_eq!(ir.depth, prog.depth);

    let init: Vec<Nat> = prog
        .initial_state
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    assert_eq!(init.len(), ir.width);

    let mut pool = Pool::default();
    let bgt = BitBudget::default();
    let all: Vec<Nat> = prefix
        .iter()
        .chain(expected_tail.iter())
        .copied()
        .map(Nat::from_u64)
        .collect();
    for (step, exp) in all.iter().enumerate() {
        let s = Nat::from_u64(step as u64);
        let lit = eval_region_literal(&ir, &init, &s, None, &bgt).unwrap();
        let fast = pool.evaluate(&ir, &init, &s, None).unwrap();
        assert_eq!(
            &lit.values[prog.output_var], exp,
            "literal mismatch at step {step} for method {:?}",
            prog.method
        );
        assert_eq!(
            &fast.values[prog.output_var], exp,
            "pool mismatch at step {step} for method {:?}",
            prog.method
        );
    }
    (prog, (*ir).clone(), init)
}

#[test]
fn wave44_quasi_p2_half_triangle_frontier_and_1e12_exact() {
    // 2D half-integral triangle: a_r = C(floor(r/2) + 2, 2).
    let prefix: Vec<u64> = (0u64..14)
        .map(|r| {
            let k = r / 2;
            (k + 2) * (k + 1) / 2
        })
        .collect();
    assert_eq!(
        prefix,
        vec![1, 1, 3, 3, 6, 6, 10, 10, 15, 15, 21, 21, 28, 28]
    );
    let tail = [36u64, 36, 45, 45];

    let (prog, ir, init) = verify_prefix_and_tail(&prefix, &tail, 6);
    assert_eq!(
        prog.method,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 2,
        }
    );
    assert_eq!(prog.limits_mode, "d0");
    assert_eq!(prog.depth, 0);

    // Verify cyclotomic spectrum of M (6x6, period 2, all_unit_roots = true).
    let mat = build_quasi_pascal_matrix(2, 2);
    let spec = analyze_rational_spectrum(&mat).expect("6x6 matrix must have rational spectrum");
    assert_eq!(spec.period, 2);
    assert!(spec.all_unit_roots);

    // Evaluate at r = 10^12 and r = 10^12 + 1 via Pool (cyclotomic unipotent powering).
    let mut pool = Pool::default();
    let r_big = 1_000_000_000_000u64;
    let k = Nat::from_u64(r_big / 2);
    let expected_big = k.add_u64(2).mul_ref(&k.add_u64(1)).div_rem_u64(2).0;

    // Warm up Pool plan cache, then measure evaluation latency.
    let res_even = pool
        .evaluate(&ir, &init, &Nat::from_u64(r_big), None)
        .unwrap();
    assert_eq!(res_even.values[prog.output_var], expected_big);

    let t0 = Instant::now();
    let res_odd = pool
        .evaluate(&ir, &init, &Nat::from_u64(r_big + 1), None)
        .unwrap();
    let elapsed_us = t0.elapsed().as_micros();
    assert_eq!(res_odd.values[prog.output_var], expected_big);
    assert!(
        elapsed_us < 10_000,
        "expected sub-ms cyclotomic evaluation at r=10^12, got {elapsed_us} us"
    );
}

#[test]
fn wave44_quasi_period3_deg2_and_period2_deg3_and_overfit_guard() {
    // 1. Period-3 degree-2 with distinct residue polynomials:
    //    r=0: k^2 + 1, r=1: k^2 + k + 2, r=2: 2*k^2 + 3.
    let f_p3d2 = |t: u64| -> u64 {
        let k = t / 3;
        match t % 3 {
            0 => k * k + 1,
            1 => k * k + k + 2,
            _ => 2 * k * k + 3,
        }
    };
    let pref_32: Vec<u64> = (0..12).map(f_p3d2).collect();
    let tail_32: Vec<u64> = (12..18).map(f_p3d2).collect();
    let (prog_32, ir_32, init_32) = verify_prefix_and_tail(&pref_32, &tail_32, 5);
    assert_eq!(
        prog_32.method,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 3,
        }
    );
    let mut pool = Pool::default();
    for rem in 0u64..3 {
        let r = 1_000_000_000_000u64 + rem;
        let k = Nat::from_u64(r / 3);
        let k2 = k.mul_ref(&k);
        let exp = match r % 3 {
            0 => k2.add_u64(1),
            1 => k2.add_ref(&k).add_u64(2),
            _ => k2.mul_ref(&Nat::from_u64(2)).add_u64(3),
        };
        let got = pool
            .evaluate(&ir_32, &init_32, &Nat::from_u64(r), None)
            .unwrap();
        assert_eq!(got.values[prog_32.output_var], exp);
    }

    // 2. Period-2 degree-3: r=0: k^3 + k, r=1: k^3 + 2*k^2 + 1.
    let f_p2d3 = |t: u64| -> u64 {
        let k = t / 2;
        if t.is_multiple_of(2) {
            k * k * k + k
        } else {
            k * k * k + 2 * k * k + 1
        }
    };
    let pref_23: Vec<u64> = (0..10).map(f_p2d3).collect();
    let tail_23: Vec<u64> = (10..14).map(f_p2d3).collect();
    let (prog_23, ir_23, init_23) = verify_prefix_and_tail(&pref_23, &tail_23, 5);
    assert_eq!(
        prog_23.method,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 3,
            period: 2,
        }
    );
    let r_big = 1_000_000_000_000u64;
    let k = Nat::from_u64(r_big / 2);
    let k3 = k.mul_ref(&k).mul_ref(&k);
    let got_23 = pool
        .evaluate(&ir_23, &init_23, &Nat::from_u64(r_big), None)
        .unwrap();
    assert_eq!(got_23.values[prog_23.output_var], k3.add_ref(&k));

    // 3. Period-4 degree-2: r=0..3 -> k^2 + r*k + (r + 1).
    let f_p4d2 = |t: u64| -> u64 {
        let k = t / 4;
        let r = t % 4;
        k * k + r * k + r + 1
    };
    let pref_42: Vec<u64> = (0..16).map(f_p4d2).collect();
    let tail_42: Vec<u64> = (16..20).map(f_p4d2).collect();
    let (prog_42, _, _) = verify_prefix_and_tail(&pref_42, &tail_42, 5);
    assert_eq!(
        prog_42.method,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 4,
        }
    );

    // 4. Overfit guards: prefixes shorter than `p * (d + 2)` MUST be rejected.
    assert!(infer_quasi_polynomial_diffs(&nats(&pref_32[..11])).is_none());
    assert!(infer_quasi_polynomial_diffs(&nats(&pref_23[..9])).is_none());
    assert!(try_synthesize_quasi_polynomial_pascal(&nats(&pref_32), Some(2)).is_none());
}

#[test]
fn wave44_rational_prec_call_catalan_and_central_binomials() {
    // 1. A000108 Catalan: (n + 2) * a_{n+1} = (4*n + 2) * a_n.
    let cat_prefix = [1u64, 1, 2, 5, 14, 42, 132, 429];
    let cat_tail = [1430u64, 4862, 16796];
    assert_eq!(
        infer_rational_p_recurrence(&nats(&cat_prefix)),
        Some((
            Nat::from_u64(4),
            Nat::from_u64(2),
            Nat::from_u64(1),
            Nat::from_u64(2),
        ))
    );
    let (prog_cat, _, _) = verify_prefix_and_tail(&cat_prefix, &cat_tail, 5);
    assert_eq!(
        prog_cat.method,
        SeqSynthMethod::PRecursiveRationalCall {
            p1: 4,
            p0: 2,
            q1: 1,
            q0: 2,
        }
    );
    assert_eq!(prog_cat.limits_mode, "canonical");
    assert_eq!(prog_cat.depth, 1);

    // 2. A000984 Central Binomials: (n + 1) * a_{n+1} = (4*n + 2) * a_n.
    let cbin_prefix = [1u64, 2, 6, 20, 70, 252, 924];
    let cbin_tail = [3432u64, 12870];
    let (prog_cbin, _, _) = verify_prefix_and_tail(&cbin_prefix, &cbin_tail, 5);
    assert_eq!(
        prog_cbin.method,
        SeqSynthMethod::PRecursiveRationalCall {
            p1: 4,
            p0: 2,
            q1: 1,
            q0: 1,
        }
    );
    assert_eq!(prog_cbin.limits_mode, "canonical");
    assert_eq!(prog_cbin.depth, 1);
    assert_eq!(
        prog_cbin.pid, prog_cat.pid,
        "universal canonical CALL PID shared across rational P-recursive sequences"
    );

    // 3. A001700 C(2n+1, n): (n + 2) * a_{n+1} = (4*n + 6) * a_n.
    let a1700_prefix = [1u64, 3, 10, 35, 126, 462, 1716];
    let a1700_tail = [6435u64, 24310];
    let (prog_1700, _, _) = verify_prefix_and_tail(&a1700_prefix, &a1700_tail, 5);
    assert_eq!(
        prog_1700.method,
        SeqSynthMethod::PRecursiveRationalCall {
            p1: 4,
            p0: 6,
            q1: 1,
            q0: 2,
        }
    );
    assert_eq!(prog_1700.pid, prog_cat.pid);

    // 4. Short prefix (< 6 terms) and tight `max_ops` rejected.
    assert!(infer_rational_p_recurrence(&nats(&cat_prefix[..5])).is_none());
    assert!(try_synthesize_prec_rational_call(&nats(&cat_prefix), Some(5)).is_none());
}

#[test]
fn wave44_stern_diatomic_call_a002487_and_variants() {
    // 1. Exact OEIS A002487 1-indexed prefix s(1)..s(10) -> unseen s(11)..s(17).
    let stern_1 = [1u64, 1, 2, 1, 3, 2, 3, 1, 4, 3];
    let stern_1_tail = [5u64, 2, 5, 3, 4, 1, 5];
    assert_eq!(infer_stern_diatomic(&nats(&stern_1)), Some((1, Nat::ONE)));
    let (prog_s1, _, _) = verify_prefix_and_tail(&stern_1, &stern_1_tail, 5);
    assert_eq!(prog_s1.method, SeqSynthMethod::BinaryDiatomicCall);
    assert_eq!(prog_s1.limits_mode, "canonical");
    assert_eq!(prog_s1.depth, 1);

    // 2. 0-indexed prefix s(0)..s(9) -> unseen s(10)..s(16), sharing the EXACT same PID!
    let stern_0 = [0u64, 1, 1, 2, 1, 3, 2, 3, 1, 4];
    let stern_0_tail = [3u64, 5, 2, 5, 3, 4, 1];
    assert_eq!(infer_stern_diatomic(&nats(&stern_0)), Some((0, Nat::ONE)));
    let (prog_s0, _, _) = verify_prefix_and_tail(&stern_0, &stern_0_tail, 5);
    assert_eq!(prog_s0.method, SeqSynthMethod::BinaryDiatomicCall);
    assert_eq!(prog_s0.pid, prog_s1.pid);

    // 3. Scaled Stern 3 * s(n) shares the exact same universal canonical PID!
    let stern_3x: Vec<u64> = stern_1.iter().map(|&v| 3 * v).collect();
    let stern_3x_tail: Vec<u64> = stern_1_tail.iter().take(4).map(|&v| 3 * v).collect();
    let (prog_s3, _, _) = verify_prefix_and_tail(&stern_3x, &stern_3x_tail, 5);
    assert_eq!(prog_s3.method, SeqSynthMethod::BinaryDiatomicCall);
    assert_eq!(prog_s3.pid, prog_s1.pid);

    // 4. Short prefix (< 8 terms) and tight `max_ops` rejected.
    assert!(infer_stern_diatomic(&nats(&stern_1[..7])).is_none());
    assert!(try_synthesize_stern_diatomic_call(&nats(&stern_1), Some(5)).is_none());
}

#[test]
fn wave44_negative_controls_zero_false_positives() {
    let negatives: &[&[u64]] = &[
        // A000040 Primes (honest non-holonomic arithmetic sequence)
        &[2, 3, 5, 7, 11, 13, 17, 19],
        // Perturbed Catalan (last term +1)
        &[1, 1, 2, 5, 14, 42, 132, 430],
        // Perturbed Central Binomials (last term -1)
        &[1, 2, 6, 20, 70, 252, 923],
        // Perturbed Stern diatomic (last term +1)
        &[1, 1, 2, 1, 3, 2, 3, 1, 4, 4],
        // Perturbed half-triangle quasi-polynomial (last term +1)
        &[1, 1, 3, 3, 6, 6, 10, 10, 15, 15, 21, 21, 28, 29],
        // Pi digits & pseudo-random noisy sequences
        &[3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7],
        &[7, 13, 2, 19, 4, 29, 8, 37, 11, 53],
    ];
    for seq in negatives {
        assert!(
            synthesize_program_for_sequence(&nats(seq), 6, None).is_none(),
            "negative control MUST NOT false-match: {seq:?}"
        );
    }
}
