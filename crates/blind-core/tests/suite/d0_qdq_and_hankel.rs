use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::l0::seq_hankel::{
    add_mod_p, hankel_fast_screen, hankel_fast_screen_nat, inv_mod_p, mul_mod_p, nat_mod_p,
    signed_mod_p, sub_mod_p, HANKEL_MOD_P,
};
use blind_core::l0::{synthesize_program_for_sequence, SeqSynthMethod, SynthesizedSequenceProgram};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::lower_tree;
use std::time::Instant;

fn decode_prog(prog: &SynthesizedSequenceProgram) -> (blind_ir::RegionIr, Vec<Nat>) {
    let pid = Nat::from_decimal_str(&prog.pid).unwrap();
    let nodes = decode(&pid, &Limits::d0(), None).unwrap();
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
    assert!(r.is_zero(), "exact binomial divisibility");
    q
}

fn nat_pow(base: &Nat, exp: usize) -> Nat {
    let mut acc = Nat::ONE;
    for _ in 0..exp {
        acc = acc.mul_ref(base);
    }
    acc
}

/// Exact Birkhoff `B_4` Ehrhart polynomial `H_4(r)` (`OEIS A002817`, degree 9) via its palindromic
/// `h*`-vector `[1, 14, 87, 148, 87, 14, 1]` (normalized volume `352`).
fn birkhoff_b4_ehrhart(r: &Nat) -> Nat {
    const H_STAR: [u64; 7] = [1, 14, 87, 148, 87, 14, 1];
    let mut acc = Nat::ZERO;
    for (j, &hj) in H_STAR.iter().enumerate() {
        let top = r.add_u64((9 - j) as u64);
        let term = binom_nat(&top, 9).mul_ref(&Nat::from_u64(hj));
        acc = acc.add_ref(&term);
    }
    acc
}

// ---------------------------------------------------------------------------
// 1. Hankel F_p Fast-Filter (`seq_hankel.rs`)
// ---------------------------------------------------------------------------

#[test]
fn wave52_hankel_fp_arithmetic_and_fast_screen() {
    // 1. Exact modular arithmetic over P = 2^61 - 1
    assert_eq!(HANKEL_MOD_P, 2_305_843_009_213_693_951);
    let a = HANKEL_MOD_P - 7;
    let b = HANKEL_MOD_P - 13;
    assert_eq!(add_mod_p(a, b), HANKEL_MOD_P - 20);
    assert_eq!(sub_mod_p(5, 12), HANKEL_MOD_P - 7);
    assert_eq!(mul_mod_p(a, b), 91);
    for x in [1u64, 2, 3, 42, 1_000_000_007, HANKEL_MOD_P - 1] {
        assert_eq!(mul_mod_p(x, inv_mod_p(x)), 1, "inv_mod_p failed for {x}");
    }

    // Multi-limb BigInt / Nat modular reduction parity (zero allocations)
    let big_pow = nat_pow(&Nat::from_u64(10), 40).add_u64(12345);
    let (_, rem_exact) = big_pow.div_rem_u64(HANKEL_MOD_P);
    assert_eq!(nat_mod_p(&big_pow), rem_exact);
    let big_neg = SignedInt::from_nat(&big_pow).neg_ref();
    assert_eq!(signed_mod_p(&big_neg), HANKEL_MOD_P - rem_exact);

    // 2. Polynomial degree & Berlekamp-Massey order screening
    let b4_signed: Vec<SignedInt> = [
        1i64, 24, 282, 2008, 10147, 40176, 132724, 381424, 981541, 2309384, 5045326,
    ]
    .into_iter()
    .map(SignedInt::from_i64)
    .collect();
    let scr_b4 = hankel_fast_screen(&b4_signed);
    assert_eq!(scr_b4.poly_degree_mod_p, Some(9));
    assert_eq!(scr_b4.len, 11);

    // Fibonacci: non-polynomial, minimal LRS order == 2
    let fib: Vec<SignedInt> = [0i64, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89]
        .into_iter()
        .map(SignedInt::from_i64)
        .collect();
    let scr_fib = hankel_fast_screen(&fib);
    assert_eq!(scr_fib.poly_degree_mod_p, None);
    assert_eq!(scr_fib.min_lrs_order_mod_p, 2);

    // Tribonacci: non-polynomial, minimal LRS order == 3
    let trib: Vec<SignedInt> = [0i64, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149]
        .into_iter()
        .map(SignedInt::from_i64)
        .collect();
    let scr_trib = hankel_fast_screen(&trib);
    assert_eq!(scr_trib.poly_degree_mod_p, None);
    assert_eq!(scr_trib.min_lrs_order_mod_p, 3);

    // Signed alternating order-2 C-finite: a_n = (-2)^n + 3^n -> a_{n+2} = a_{n+1} + 6 a_n
    let alt: Vec<SignedInt> = (0u32..12)
        .map(|n| SignedInt::from_i64((-2i64).pow(n) + 3i64.pow(n)))
        .collect();
    let scr_alt = hankel_fast_screen(&alt);
    assert_eq!(scr_alt.poly_degree_mod_p, None);
    assert_eq!(scr_alt.min_lrs_order_mod_p, 2);

    // Primes: non-polynomial, high LRS order > 5 (immediately skips C-finite BigInt Hankel!)
    let primes: Vec<Nat> = [
        2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    ]
    .into_iter()
    .map(Nat::from_u64)
    .collect();
    let scr_primes = hankel_fast_screen_nat(&primes);
    assert_eq!(scr_primes.poly_degree_mod_p, None);
    assert!(scr_primes.min_lrs_order_mod_p > 5);

    // Latency check: 10,000 calls average < 1 us in optimized mode (fast-test / release)
    let iters = 10_000u32;
    let t0 = Instant::now();
    let mut checksum = 0usize;
    for _ in 0..iters {
        let s = hankel_fast_screen(&b4_signed);
        checksum = checksum.wrapping_add(s.min_lrs_order_mod_p);
    }
    let elapsed_ns = t0.elapsed().as_nanos();
    let avg_ns = elapsed_ns / (iters as u128);
    assert!(checksum > 0);
    eprintln!("[wave52] hankel_fast_screen avg latency: {avg_ns} ns/call");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(5_000);
        assert!(
            avg_ns < ceiling,
            "hankel_fast_screen expected < {ceiling} ns, got {avg_ns} ns"
        );
    }
}

// ---------------------------------------------------------------------------
// 3. Birkhoff B_4 (OEIS A002817, deg 9) + Degree 10 TIPL Synthesis & H_4(10^12)
// ---------------------------------------------------------------------------

#[test]
fn wave52_birkhoff_b4_deg9_and_deg10_tipl_synthesis() {
    // Exact 11-term prefix of Birkhoff B_4 (OEIS A002817, degree 9): r = 0..=10
    let b4_prefix: Vec<Nat> = [
        1u64, 24, 282, 2008, 10147, 40176, 132724, 381424, 981541, 2309384, 5045326,
    ]
    .into_iter()
    .map(Nat::from_u64)
    .collect();
    for (r, term) in b4_prefix.iter().enumerate() {
        assert_eq!(*term, birkhoff_b4_ehrhart(&Nat::from_u64(r as u64)));
    }

    let prog = synthesize_program_for_sequence(&b4_prefix, 5, None)
        .expect("Birkhoff B_4 (OEIS A002817, deg 9) MUST synthesize to exact D0 TIPL program");
    assert_eq!(
        prog.method,
        SeqSynthMethod::PolynomialPascalDag { degree: 9 }
    );
    assert_eq!(prog.limits_mode, "d0");
    assert_eq!(prog.depth, 0);
    assert_eq!(prog.verified_prefix_len, 11);
    eprintln!(
        "[wave52] Birkhoff B_4 synthesized D0 PID = {} (width={}, ops={})",
        prog.pid, prog.width, prog.ops_count
    );

    let (ir, init) = decode_prog(&prog);
    let bgt = BitBudget::default();
    let mut pool = Pool::default();

    // Blind generalization on r = 11, 12, 15, 20 (exact parity with literal + Pool + formula)
    let blind_expected: [(u64, u64); 4] = [
        (11, 10_356_424),
        (12, 20_158_151),
        (15, 115_479_776),
        (20, 1_173_759_851),
    ];
    for (r, exp_u64) in blind_expected {
        let rn = Nat::from_u64(r);
        let exp = Nat::from_u64(exp_u64);
        assert_eq!(birkhoff_b4_ehrhart(&rn), exp);
        let lit = eval_region_literal(&ir, &init, &rn, None, &bgt).unwrap();
        assert_eq!(
            lit.values[prog.output_var], exp,
            "literal B_4 mismatch at r={r}"
        );
        let fast = pool.evaluate(&ir, &init, &rn, None).unwrap();
        assert_eq!(
            fast.values[prog.output_var], exp,
            "pool B_4 mismatch at r={r}"
        );
    }

    // Evaluate H_4(10^12) in Pool::evaluate and verify exact 105-digit integer in < 1 ms!
    let r_1e12 = Nat::from_u64(1_000_000_000_000);
    let exp_1e12 = birkhoff_b4_ehrhart(&r_1e12);
    assert_eq!(
        exp_1e12.to_decimal_string(),
        "970017636701763668430475837742505075837742506462874779545746208112880973015873021888888888892500000000001"
    );
    // Warm up plan cache once, then measure exact Pool::evaluate latency for H_4(10^12)
    let _warm = pool
        .evaluate(&ir, &init, &Nat::from_u64(1_000), None)
        .unwrap();
    let t0 = Instant::now();
    let got_1e12 = pool.evaluate(&ir, &init, &r_1e12, None).unwrap();
    let eval_us = t0.elapsed().as_micros();
    assert_eq!(got_1e12.values[prog.output_var], exp_1e12);
    eprintln!("[wave52] Pool::evaluate H_4(10^12) exact in {eval_us} us");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(1_000);
        assert!(
            eval_us < ceiling,
            "Pool::evaluate H_4(10^12) must complete in < {ceiling} us, took {eval_us} us"
        );
    }

    // Degree-10 polynomial synthesis: 10-simplex Ehrhart polynomial C(n + 10, 10)
    let deg10_prefix: Vec<Nat> = (0u64..12)
        .map(|n| binom_nat(&Nat::from_u64(n + 10), 10))
        .collect();
    let prog10 = synthesize_program_for_sequence(&deg10_prefix, 5, None)
        .expect("degree-10 C(n+10, 10) must synthesize");
    assert_eq!(
        prog10.method,
        SeqSynthMethod::PolynomialPascalDag { degree: 10 }
    );
    let (ir10, init10) = decode_prog(&prog10);
    for r in [12u64, 15, 25, 1_000_000_000] {
        let rn = Nat::from_u64(r);
        let got = pool.evaluate(&ir10, &init10, &rn, None).unwrap();
        assert_eq!(
            got.values[prog10.output_var],
            binom_nat(&rn.add_u64(10), 10)
        );
    }

    // Negative controls: perturbed B_4 and underdetermined 10-term B_4 MUST NOT synthesize!
    let mut bad_b4 = b4_prefix.clone();
    bad_b4[10] = bad_b4[10].add_u64(1);
    assert!(
        synthesize_program_for_sequence(&bad_b4, 5, None).is_none(),
        "perturbed B_4 MUST NOT synthesize"
    );
    assert!(
        synthesize_program_for_sequence(&b4_prefix[..10], 5, None).is_none(),
        "underdetermined 10-term B_4 MUST NOT overfit"
    );
}
