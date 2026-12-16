use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    infer_quasi_polynomial_diffs, synthesize_program_for_sequence, SeqSynthMethod,
    SynthesizedSequenceProgram,
};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::lower_tree;
use std::time::Instant;

fn nat_pow(base: &Nat, exp: usize) -> Nat {
    let mut acc = Nat::ONE;
    for _ in 0..exp {
        acc = acc.mul_ref(base);
    }
    acc
}

/// Exact binomial coefficient `C(n, k)` using `Nat` arithmetic (zero floats).
fn binom_nat(n: &Nat, k: usize) -> Nat {
    let mut num = Nat::ONE;
    let mut den = Nat::ONE;
    for i in 0..k {
        let Some(factor) = n.sub_u64_checked(i as u64) else {
            return Nat::ZERO;
        };
        num = num.mul_ref(&factor);
        den = den.mul_ref(&Nat::from_u64((i + 1) as u64));
    }
    let (q, r) = num.div_rem(&den);
    assert!(r.is_zero(), "exact binomial divisibility violated");
    q
}

/// Degree-8 Ehrhart polynomial `H_4(r)` (Birkhoff/MagicSquares-style palindromic `h*`-vector
/// `[1, 16, 66, 156, 200, 156, 66, 16, 1]`): `H_4(r) = sum_{j=0}^8 h*_j * C(r + 8 - j, 8)`.
fn ehrhart_b4_style_deg8(r: &Nat) -> Nat {
    const H_STAR: [u64; 9] = [1, 16, 66, 156, 200, 156, 66, 16, 1];
    let mut acc = Nat::ZERO;
    for (j, &hj) in H_STAR.iter().enumerate() {
        let top = r.add_u64((8 - j) as u64);
        let term = binom_nat(&top, 8).mul_ref(&Nat::from_u64(hj));
        acc = acc.add_ref(&term);
    }
    acc
}

fn decode_prog(prog: &SynthesizedSequenceProgram) -> (blind_ir::RegionIr, Vec<Nat>) {
    let pid = Nat::from_decimal_str(&prog.pid).unwrap();
    let lim = match prog.limits_mode.as_str() {
        "d0" => Limits::d0(),
        "canonical" => Limits::default(),
        other => panic!("unexpected limits_mode: {other}"),
    };
    let nodes = decode(&pid, &lim, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let init: Vec<Nat> = prog
        .initial_state
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    assert_eq!(ir.width, prog.width);
    assert_eq!(init.len(), ir.width);
    ((*ir).clone(), init)
}

fn verify_exact_parity_up_to_100_and_big<F>(
    prefix_len: usize,
    expected_method: SeqSynthMethod,
    formula: F,
    big_horizon: u64,
) where
    F: Fn(&Nat) -> Nat,
{
    let prefix: Vec<Nat> = (0..prefix_len)
        .map(|i| formula(&Nat::from_u64(i as u64)))
        .collect();
    let prog = synthesize_program_for_sequence(&prefix, 5, None)
        .unwrap_or_else(|| panic!("synthesis failed for {expected_method:?}"));
    assert_eq!(prog.method, expected_method);
    assert_eq!(prog.limits_mode, "d0");
    assert_eq!(prog.depth, 0);
    assert_eq!(prog.verified_prefix_len, prefix_len);

    let (ir, init) = decode_prog(&prog);
    let bgt = BitBudget::default();
    let mut pool = Pool::default();

    // Exact bit-for-bit parity against literal evaluator and Pool up to r = 100!
    for r in 0u64..=100 {
        let rn = Nat::from_u64(r);
        let exp = formula(&rn);
        let lit = eval_region_literal(&ir, &init, &rn, None, &bgt).unwrap();
        assert_eq!(
            lit.values[prog.output_var], exp,
            "literal mismatch at r={r} for {expected_method:?}"
        );
        let fast = pool.evaluate(&ir, &init, &rn, None).unwrap();
        assert_eq!(
            fast.values[prog.output_var], exp,
            "pool mismatch at r={r} for {expected_method:?}"
        );
    }

    // Fast O(log T) / unipotent evaluation at huge horizon (r = 10^9 or 10^12).
    let r_big = Nat::from_u64(big_horizon);
    let exp_big = formula(&r_big);
    let t0 = Instant::now();
    let got_big = pool.evaluate(&ir, &init, &r_big, None).unwrap();
    let elapsed_ms = t0.elapsed().as_millis();
    assert_eq!(
        got_big.values[prog.output_var], exp_big,
        "huge horizon r={big_horizon} mismatch for {expected_method:?}"
    );
    assert!(
        elapsed_ms < 2_000,
        "expected fast evaluation at r={big_horizon}, took {elapsed_ms} ms"
    );
}

#[test]
fn wave48_degree_6_7_8_pascal_polynomials_and_ehrhart_b4() {
    // 1. Degree 6: n^6 + 1 (prefix len 9 >= 6 + 3).
    verify_exact_parity_up_to_100_and_big(
        9,
        SeqSynthMethod::PolynomialPascalDag { degree: 6 },
        |n| nat_pow(n, 6).add_u64(1),
        1_000_000_000,
    );

    // 2. Degree 7: C(n + 7, 7) (7-simplex Ehrhart polynomial, prefix len 10 >= 7 + 3).
    verify_exact_parity_up_to_100_and_big(
        10,
        SeqSynthMethod::PolynomialPascalDag { degree: 7 },
        |n| binom_nat(&n.add_u64(7), 7),
        1_000_000_000,
    );

    // 3. Degree 8: Birkhoff B_4 / MagicSquares M_4-style Ehrhart polynomial H_4(r) (prefix len 12 >= 8 + 3).
    verify_exact_parity_up_to_100_and_big(
        12,
        SeqSynthMethod::PolynomialPascalDag { degree: 8 },
        ehrhart_b4_style_deg8,
        1_000_000_000,
    );

    // Also verify H_4(r) exactness at r = 10^12!
    let prefix_b4: Vec<Nat> = (0u64..12)
        .map(|r| ehrhart_b4_style_deg8(&Nat::from_u64(r)))
        .collect();
    let prog_b4 = synthesize_program_for_sequence(&prefix_b4, 5, None).unwrap();
    let (ir_b4, init_b4) = decode_prog(&prog_b4);
    let mut pool = Pool::default();
    let r_1e12 = Nat::from_u64(1_000_000_000_000);
    let got_1e12 = pool.evaluate(&ir_b4, &init_b4, &r_1e12, None).unwrap();
    assert_eq!(
        got_1e12.values[prog_b4.output_var],
        ehrhart_b4_style_deg8(&r_1e12)
    );
}

#[test]
fn wave48_signed_initial_diff_polynomial_shifted_pascal() {
    // p(n) = (n - 2)^2: [4, 1, 0, 1, 4, 9, 16, 25, 36] — dips at n=0,1 before stabilizing at shift=2!
    let seq: Vec<Nat> = (0i64..9)
        .map(|n| Nat::from_u64(((n - 2) * (n - 2)) as u64))
        .collect();
    let prog = synthesize_program_for_sequence(&seq, 5, None)
        .expect("signed initial-diff polynomial (n-2)^2 must synthesize");
    assert_eq!(
        prog.method,
        SeqSynthMethod::PolynomialPascalDag { degree: 2 }
    );
    let (ir, init) = decode_prog(&prog);
    let mut pool = Pool::default();
    for n in 0u64..=50 {
        let diff = n.abs_diff(2);
        let exp = Nat::from_u64(diff * diff);
        let got = pool.evaluate(&ir, &init, &Nat::from_u64(n), None).unwrap();
        assert_eq!(got.values[prog.output_var], exp, "mismatch at n={n}");
    }
}

#[test]
fn wave48_quasi_polynomials_period_3_4_5_6_and_degree_up_to_6() {
    // 1. Period 3, degree 2: q(n) = floor((n + 1)(n + 2) / 6).
    verify_exact_parity_up_to_100_and_big(
        15,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 3,
        },
        |n| n.add_u64(1).mul_ref(&n.add_u64(2)).div_rem_u64(6).0,
        1_000_000_000,
    );

    // 2. Period 3, degree 2: floor(n^2 / 3) + 1.
    verify_exact_parity_up_to_100_and_big(
        15,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 3,
        },
        |n| n.mul_ref(n).div_rem_u64(3).0.add_u64(1),
        1_000_000_000,
    );

    // 3. Period 4, degree 3 rational cone quasi-polynomial.
    verify_exact_parity_up_to_100_and_big(
        20,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 3,
            period: 4,
        },
        |n| {
            let (k, r) = n.div_rem_u64(4);
            let k2 = k.mul_ref(&k);
            binom_nat(&k.add_u64(3), 3)
                .add_ref(&k2.mul_ref(&Nat::from_u64(r)))
                .add_ref(&k.mul_ref(&Nat::from_u64(r + 1)))
                .add_u64(1)
        },
        1_000_000_000,
    );

    // 4. Period 5, degree 2 rational cone quasi-polynomial.
    verify_exact_parity_up_to_100_and_big(
        20,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 2,
            period: 5,
        },
        |n| {
            let (k, r) = n.div_rem_u64(5);
            let k2 = k.mul_ref(&k);
            k2.mul_ref(&Nat::from_u64(r + 1))
                .add_ref(&k.mul_ref(&Nat::from_u64(r)))
                .add_u64(1)
        },
        1_000_000_000,
    );

    // 5. Period 6, degree 4 rational cone Ehrhart quasi-polynomial.
    verify_exact_parity_up_to_100_and_big(
        36,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 4,
            period: 6,
        },
        |n| {
            let (k, r) = n.div_rem_u64(6);
            nat_pow(&k, 4)
                .add_ref(&nat_pow(&k, 2).mul_ref(&Nat::from_u64(r + 1)))
                .add_u64(r + 1)
        },
        1_000_000_000,
    );

    // 6. Period 2, degree 6 quasi-polynomial (validates full degree-6 lift!).
    verify_exact_parity_up_to_100_and_big(
        16,
        SeqSynthMethod::QuasiPolynomialPascal {
            degree: 6,
            period: 2,
        },
        |n| {
            let (k, r) = n.div_rem_u64(2);
            if r == 0 {
                nat_pow(&k, 6).add_u64(1)
            } else {
                nat_pow(&k, 6).add_ref(&nat_pow(&k, 3)).add_u64(2)
            }
        },
        1_000_000_000,
    );
}

#[test]
fn wave48_negative_controls_non_poly_and_non_quasi_rejected() {
    // 1. Perturbed degree-8 Ehrhart polynomial (last term + 1) MUST NOT synthesize!
    let mut bad_b4: Vec<Nat> = (0u64..12)
        .map(|r| ehrhart_b4_style_deg8(&Nat::from_u64(r)))
        .collect();
    bad_b4[11] = bad_b4[11].add_u64(1);
    assert!(
        synthesize_program_for_sequence(&bad_b4, 5, None).is_none(),
        "perturbed degree-8 Ehrhart sequence MUST NOT synthesize"
    );

    // 2. Perturbed period-6 degree-4 quasi-polynomial (last term + 1) MUST NOT synthesize!
    let mut bad_p6: Vec<Nat> = (0u64..36)
        .map(|n| {
            let k = Nat::from_u64(n / 6);
            let r = n % 6;
            nat_pow(&k, 4)
                .add_ref(&nat_pow(&k, 2).mul_ref(&Nat::from_u64(r + 1)))
                .add_u64(r + 1)
        })
        .collect();
    bad_p6[35] = bad_p6[35].add_u64(1);
    assert!(
        infer_quasi_polynomial_diffs(&bad_p6).is_none(),
        "perturbed period-6 quasi-polynomial MUST NOT infer"
    );
    assert!(
        synthesize_program_for_sequence(&bad_p6, 5, None).is_none(),
        "perturbed period-6 quasi-polynomial MUST NOT synthesize"
    );

    // 3. Underdetermined degree-8 prefix (only 10 terms < 8 + 3 = 11) MUST NOT synthesize!
    let short_deg8: Vec<Nat> = (0u64..10)
        .map(|r| ehrhart_b4_style_deg8(&Nat::from_u64(r)))
        .collect();
    assert!(
        synthesize_program_for_sequence(&short_deg8, 5, None).is_none(),
        "underdetermined degree-8 prefix MUST NOT overfit"
    );

    // 4. Non-quasi-polynomial arithmetic sequences (primes, floor(n^(3/2)), n*floor(sqrt(n))).
    let primes: Vec<Nat> = [
        2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89,
    ]
    .iter()
    .copied()
    .map(Nat::from_u64)
    .collect();
    assert!(infer_quasi_polynomial_diffs(&primes).is_none());
    assert!(synthesize_program_for_sequence(&primes, 5, None).is_none());

    let n_isqrt: Vec<Nat> = (0u64..30)
        .map(|n| {
            let mut s = 0u64;
            while (s + 1) * (s + 1) <= n {
                s += 1;
            }
            Nat::from_u64(n * s + 1)
        })
        .collect();
    assert!(infer_quasi_polynomial_diffs(&n_isqrt).is_none());
    assert!(synthesize_program_for_sequence(&n_isqrt, 5, None).is_none());
}
