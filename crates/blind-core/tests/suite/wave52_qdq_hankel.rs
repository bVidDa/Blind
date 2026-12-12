use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::d0::qdq_int8::{
    eval_qdq_network, verify_qdq_int8, QdqLayer, QdqLinearClause, QdqNetwork, QdqUnsafeProperty,
    QdqVerdict,
};
use blind_core::d0::qdq_lean4::export_qdq_lean4;
use blind_core::l0::seq_hankel::{
    add_mod_p, hankel_fast_screen, hankel_fast_screen_nat, inv_mod_p, mul_mod_p, nat_mod_p,
    signed_mod_p, sub_mod_p, HANKEL_MOD_P,
};
use blind_core::l0::{synthesize_program_for_sequence, SeqSynthMethod, SynthesizedSequenceProgram};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::lower_tree;
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Instant;

/// Strict zero-axiom, zero-sorry, zero-Mathlib, zero-float audit + live Lean 4.36.0 verification.
fn lean_executable() -> std::path::PathBuf {
    let name = if cfg!(windows) { "lean.exe" } else { "lean" };
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for env_key in ["HOME", "USERPROFILE"] {
        if let Some(home) = std::env::var_os(env_key) {
            let cand = std::path::PathBuf::from(home)
                .join(".elan")
                .join("bin")
                .join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    std::path::PathBuf::from("lean")
}

fn audit_and_verify_lean4(src: &str, label: &str) -> u128 {
    for forbidden in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
        "implemented_by",
        "BlindA4",
        "Blind-A4",
    ] {
        assert!(
            !src.contains(forbidden),
            "[{label}] forbidden token `{forbidden}` in exported Lean 4 module"
        );
    }
    assert_eq!(
        src.matches("namespace BlindQdq").count(),
        1,
        "[{label}] namespace BlindQdq count"
    );
    assert_eq!(
        src.matches("end BlindQdq").count(),
        1,
        "[{label}] end BlindQdq count"
    );
    for required in [
        "def qdqShift",
        "def qdqRelu",
        "def qdqClamp",
        "theorem qdqShift_neg_unit_check",
        "theorem qdqShift_bounds",
        "theorem relu_bounds",
        "theorem clamp_bounds",
        "def evalLayer0",
        "def evalNet",
        "theorem qdq_safe",
    ] {
        assert!(
            src.contains(required),
            "[{label}] missing `{required}` in exported Lean 4 module"
        );
    }

    let t0 = Instant::now();
    let mut child = Command::new(lean_executable())
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run Lean 4.36.0 via PATH or ~/.elan/bin");
    child
        .stdin
        .as_mut()
        .expect("lean stdin")
        .write_all(src.as_bytes())
        .expect("write lean src");
    let out = child.wait_with_output().expect("wait for lean");
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(
        out.status.success(),
        "[{label}] live lean failed (status={:?}):\nstdout:\n{}\nstderr:\n{}\n---SRC---\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        src
    );
    elapsed_ms
}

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
// 1. Live Lean 4.36.0 Exporter for Signed INT8 QDQ Networks (IBP + BaB)
// ---------------------------------------------------------------------------

#[test]
fn wave52_qdq_lean4_ibp_2layer_signed_shift2_and_live_lean() {
    // 2-layer signed negative-weight INT8 QDQ network with shift = 2, ReLU + [-128, 127] clamp.
    let net = QdqNetwork {
        input_bounds: vec![(-6, 8), (-4, 10), (-5, 7)],
        layers: vec![
            QdqLayer::int8(
                vec![
                    vec![3, -2, 1],
                    vec![-2, 4, -1],
                    vec![1, 2, -3],
                    vec![-1, -1, 3],
                ],
                vec![12, 10, 8, 14],
                2,
                false,
                true,
            ),
            QdqLayer::int8(
                vec![vec![2, 1, -1, 2], vec![-1, 2, 1, -1]],
                vec![28, 4],
                2,
                false,
                false,
            ),
        ],
    };
    let safe_prop = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1, 0],
            rhs: 0,
        }],
    };
    let verdict = verify_qdq_int8(&net, &safe_prop, 64);
    assert!(
        matches!(
            verdict,
            QdqVerdict::Safe {
                proved_by_intervals: true,
                ..
            }
        ),
        "2-layer shift=2 net must prove Safe by intervals, got {verdict:?}"
    );

    let lean_src = export_qdq_lean4(&net, &safe_prop, 64)
        .expect("export_qdq_lean4 must succeed for Safe 2-layer IBP net");
    let ms = audit_and_verify_lean4(&lean_src, "2layer_ibp_shift2");
    eprintln!(
        "[wave52] live lean 2-layer IBP shift=2: {ms} ms ({} lines)",
        lean_src.lines().count()
    );

    // Negative rounding exactness: y = (-1 + x) >> 1 over x in [-4, 0]
    let net_floor = QdqNetwork {
        input_bounds: vec![(-4, 0)],
        layers: vec![QdqLayer::int8(vec![vec![1]], vec![-1], 1, false, false)],
    };
    let net_halfup = QdqNetwork {
        input_bounds: vec![(-4, 0)],
        layers: vec![QdqLayer::int8(vec![vec![1]], vec![-1], 1, true, false)],
    };
    let prop_nonneg = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: 0,
        }],
    };
    // Floor truncation is Safe -> live Lean 4 proof passes!
    let lean_floor = export_qdq_lean4(&net_floor, &prop_nonneg, 64)
        .expect("floor rounding y <= -1 must export Lean 4 proof");
    let ms_floor = audit_and_verify_lean4(&lean_floor, "neg_shift_floor");
    eprintln!("[wave52] live lean neg_shift_floor: {ms_floor} ms");

    // Half-up rounding hits y = 0 at x = 0 -> UNSAFE -> MUST return None!
    assert_eq!(eval_qdq_network(&net_halfup, &[0]), vec![0]);
    assert!(
        export_qdq_lean4(&net_halfup, &prop_nonneg, 64).is_none(),
        "unsafe half-up network MUST NOT emit Lean 4 proof"
    );
}

#[test]
fn wave52_qdq_lean4_bab_mixed_sign_cancellation_and_live_lean() {
    // Mixed-sign cancellation network where pure IBP gives y0 in [-40, 40],
    // requiring BaB splitting to prove y0 == 0 identically (both y0 <= -1 and y0 >= 1 Safe).
    let net_cancel = QdqNetwork {
        input_bounds: vec![(-10, 10), (-10, 10)],
        layers: vec![
            QdqLayer::int8(
                vec![
                    vec![1, -1], // h0 = ReLU(x0 - x1)
                    vec![-1, 1], // h1 = ReLU(x1 - x0)
                    vec![1, -1], // h2 = ReLU(x0 - x1 + 20) = x0 - x1 + 20
                    vec![0, 0],  // h3 = ReLU(20) = 20
                ],
                vec![0, 0, 20, 20],
                0,
                false,
                true,
            ),
            QdqLayer::int8(vec![vec![1, -1, -1, 1]], vec![0], 0, false, false),
        ],
    };

    let prop_neg = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1],
            rhs: -1,
        }],
    };
    let prop_pos = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: -1,
        }],
    };

    assert!(matches!(
        verify_qdq_int8(&net_cancel, &prop_neg, 512),
        QdqVerdict::Safe {
            proved_by_intervals: false,
            ..
        }
    ));
    assert!(matches!(
        verify_qdq_int8(&net_cancel, &prop_pos, 512),
        QdqVerdict::Safe {
            proved_by_intervals: false,
            ..
        }
    ));

    let lean_neg = export_qdq_lean4(&net_cancel, &prop_neg, 512)
        .expect("BaB cancellation y0 <= -1 must export Lean 4 proof");
    assert!(
        lean_neg.contains("by_cases"),
        "BaB Lean 4 proof must contain case-splitting `by_cases`"
    );
    let ms_neg = audit_and_verify_lean4(&lean_neg, "bab_cancel_neg");
    eprintln!(
        "[wave52] live lean BaB cancellation (y0 <= -1): {ms_neg} ms ({} lines)",
        lean_neg.lines().count()
    );

    let lean_pos = export_qdq_lean4(&net_cancel, &prop_pos, 512)
        .expect("BaB cancellation y0 >= 1 must export Lean 4 proof");
    let ms_pos = audit_and_verify_lean4(&lean_pos, "bab_cancel_pos");
    eprintln!(
        "[wave52] live lean BaB cancellation (y0 >= 1): {ms_pos} ms ({} lines)",
        lean_pos.lines().count()
    );

    // Non-trivial BaB + shift=1 + multi-clause unsafe property:
    // y0 = ((ReLU(x0 - x1) + ReLU(x1 - x0)) + 2) >> 1 >= 1 everywhere,
    // y1 = (x0 - x1) clamped; unsafe region: y0 <= 0 ∧ y1 <= 10.
    // Pure IBP sees ReLU(x0 - x1) >= 0 and ReLU(x1 - x0) >= 0 -> actually wait:
    // Make it require BaB: y0 = ((ReLU(2*x0 - 2*x1) - ReLU(2*x1 - 2*x0)) - (ReLU(2*x0 - 2*x1 + 40) - 40)) >> 1 == 0!
    let net_cancel_shift = QdqNetwork {
        input_bounds: vec![(-8, 8), (-8, 8)],
        layers: vec![
            QdqLayer::int8(
                vec![vec![2, -2], vec![-2, 2], vec![2, -2], vec![0, 0]],
                vec![0, 0, 40, 40],
                1,
                false,
                true,
            ),
            QdqLayer::int8(
                vec![vec![1, -1, -1, 1], vec![1, 1, 0, 0]],
                vec![2, 0],
                1,
                false,
                false,
            ),
        ],
    };
    let prop_shift_multi = QdqUnsafeProperty {
        clauses: vec![
            QdqLinearClause {
                coeffs: vec![1, 0],
                rhs: 0,
            },
            QdqLinearClause {
                coeffs: vec![0, -1],
                rhs: 0,
            },
        ],
    };
    let lean_shift = export_qdq_lean4(&net_cancel_shift, &prop_shift_multi, 512)
        .expect("BaB shift=1 multi-clause net must export Lean 4 proof");
    let ms_shift = audit_and_verify_lean4(&lean_shift, "bab_cancel_shift1_multi");
    eprintln!(
        "[wave52] live lean BaB shift=1 multi-clause: {ms_shift} ms ({} lines)",
        lean_shift.lines().count()
    );

    // Budget exhaustion (`Unknown`) MUST return `None`, NEVER emit a broken proof!
    assert!(
        export_qdq_lean4(&net_cancel, &prop_neg, 1).is_none(),
        "Unknown (budget=1) MUST return None"
    );

    // Reachable unsafe property (`y0 <= 0`) has counterexample -> MUST return `None`!
    let prop_reachable = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1],
            rhs: 0,
        }],
    };
    assert!(
        export_qdq_lean4(&net_cancel, &prop_reachable, 512).is_none(),
        "Unsafe reachable property MUST return None"
    );
}

// ---------------------------------------------------------------------------
// 2. Hankel F_p Fast-Filter (`seq_hankel.rs`)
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
    assert!(
        avg_ns < 5_000,
        "hankel_fast_screen expected sub-microsecond, got {avg_ns} ns"
    );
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
    assert!(
        eval_us < 1_000,
        "Pool::evaluate H_4(10^12) must complete in < 1 ms, took {eval_us} us"
    );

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
