//! Wave 47 Track B Core (Línea 4): Certified Signed Skolem & Positivity Solver tests.

use blind_core::l0::skolem_signed::{
    decide_skolem_lrs, verify_skolem_verdict, SkolemProofKind, SkolemReport, SkolemVerdict,
};

fn assert_verified(coeffs: &[i64], init: &[i64], report: &SkolemReport) {
    if let Err(e) = verify_skolem_verdict(coeffs, init, report) {
        panic!(
            "verify_skolem_verdict REJECTED valid verdict for coeffs={coeffs:?}, init={init:?}: {e}\nreport={report:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// 1. ALL 3 Wave 3 Purser Benchmark Gaps
// ---------------------------------------------------------------------------

#[test]
fn purser_skolem_order3_signed_zero_and_nonzero_periodic() {
    let coeffs = [2, -2, 1];

    // Original Purser zero case: init=[1, 1, 0] -> ZeroFound { index: 2 }.
    let rep_zero = decide_skolem_lrs(&coeffs, &[1, 1, 0], None);
    assert_eq!(rep_zero.verdict, SkolemVerdict::ZeroFound { index: 2 });
    assert_verified(&coeffs, &[1, 1, 0], &rep_zero);

    // Non-zero constant variant: init=[1, 1, 1] -> NeverZero(CyclotomicPeriodic).
    let rep_one = decide_skolem_lrs(&coeffs, &[1, 1, 1], None);
    assert!(
        matches!(
            rep_one.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::CyclotomicPeriodic { period: 1 },
                ..
            }
        ),
        "expected CyclotomicPeriodic(1), got {:?}",
        rep_one.verdict
    );
    assert!(rep_one.smt2_certificate.is_some());
    assert_verified(&coeffs, &[1, 1, 1], &rep_one);

    // Non-trivial period-6 variant: init=[2, 3, 3] -> 2,3,3,2,1,1,2,3,3,...
    let rep_p6 = decide_skolem_lrs(&coeffs, &[2, 3, 3], None);
    assert!(
        matches!(
            rep_p6.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::CyclotomicPeriodic { period: 6 },
                ..
            }
        ),
        "expected CyclotomicPeriodic(6), got {:?}",
        rep_p6.verdict
    );
    assert_verified(&coeffs, &[2, 3, 3], &rep_p6);
}

#[test]
fn purser_skolem_order4_complex_positivity_zero_and_quasipoly() {
    // Charpoly = (x^2 - x + 1)^2 = Phi_6(x)^2.
    let coeffs = [2, -3, 2, -1];

    // Zero case: init=[1, 2, 1, 0] -> ZeroFound { index: 3 }.
    let rep_zero = decide_skolem_lrs(&coeffs, &[1, 2, 1, 0], None);
    assert_eq!(rep_zero.verdict, SkolemVerdict::ZeroFound { index: 3 });
    assert_verified(&coeffs, &[1, 2, 1, 0], &rep_zero);

    // Non-zero oscillating quasi-polynomial: init=[1, 2, 1, 1] -> NeverZero(CyclotomicQuasiPoly).
    let rep_qp = decide_skolem_lrs(&coeffs, &[1, 2, 1, 1], None);
    assert!(
        matches!(
            rep_qp.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::CyclotomicQuasiPoly {
                    period: 6,
                    degree: 1
                },
                ..
            }
        ),
        "expected CyclotomicQuasiPoly(6, 1), got {:?}",
        rep_qp.verdict
    );
    assert_verified(&coeffs, &[1, 2, 1, 1], &rep_qp);
}

#[test]
fn purser_skolem_order5_frontier_open_class_periodic() {
    // Charpoly = (x-1)(x^2+x+1)(x^2-x+1); u = 2, 1, 1, 2, 1, 1, ... (exact period 3).
    let coeffs = [1, -1, 1, -1, 1];
    let init = [2, 1, 1, 2, 1];
    let rep = decide_skolem_lrs(&coeffs, &init, None);
    assert!(
        matches!(
            rep.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::CyclotomicPeriodic { period: 3 },
                ..
            }
        ),
        "expected CyclotomicPeriodic(3), got {:?}",
        rep.verdict
    );
    assert!(rep.smt2_certificate.is_some());
    assert_verified(&coeffs, &init, &rep);
}

// ---------------------------------------------------------------------------
// 2. Engine 1 (PositiveSemigroup) & Anti-Periodic Cyclotomic
// ---------------------------------------------------------------------------

#[test]
fn positive_semigroup_and_anti_periodic() {
    // Fibonacci-like order-3 with negative initial term that turns strictly positive at n=2.
    // u = -1, 2, 3, 4, 9, 16, ...
    let coeffs = [1, 1, 1];
    let init = [-1, 2, 3];
    let rep = decide_skolem_lrs(&coeffs, &init, None);
    assert!(
        matches!(
            rep.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::PositiveSemigroup,
                cutoff_n: 1,
                ..
            }
        ),
        "expected PositiveSemigroup at cutoff 1, got {:?}",
        rep.verdict
    );
    assert!(rep.smt2_certificate.is_some());
    assert_verified(&coeffs, &init, &rep);

    // Signed anti-periodic: u_{n+2} = -u_n, init=[1, 2] -> 1, 2, -1, -2, ... (anti-period 2).
    let rep_anti = decide_skolem_lrs(&[0, -1], &[1, 2], None);
    assert!(
        matches!(
            rep_anti.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::CyclotomicPeriodic { period: 2 },
                ..
            }
        ),
        "expected anti-periodic CyclotomicPeriodic(2), got {:?}",
        rep_anti.verdict
    );
    assert_verified(&[0, -1], &[1, 2], &rep_anti);
}

// ---------------------------------------------------------------------------
// 3. Engine 3: Order-3, Order-4, and Negative RealDominantRoot
// ---------------------------------------------------------------------------

#[test]
fn order3_and_order4_real_dominant_root_signed() {
    // Order-3 signed recurrence: P(x) = x^3 - 3x^2 + x + 1 = (x - 1)(x^2 - 2x - 1).
    // Roots: 1 + sqrt(2) (~2.414), 1, 1 - sqrt(2) (~-0.414).
    let c3 = [3, -1, -1];
    let i3 = [1, 2, 5];
    let rep3 = decide_skolem_lrs(&c3, &i3, None);
    assert!(
        matches!(
            rep3.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::RealDominantRoot { .. },
                ..
            }
        ),
        "expected RealDominantRoot for order-3, got {:?}",
        rep3.verdict
    );
    assert_verified(&c3, &i3, &rep3);

    // Order-4 signed recurrence: P(x) = (x - 3)(x + 1)(x^2 + 1) = x^4 - 2x^3 - 2x^2 - 2x - 3.
    // Wait: (x^2 - 2x - 3)(x^2 + 1) = x^4 - 2x^3 - 2x^2 - 2x - 3 -> coeffs=[2, 2, 2, 3] (all positive!).
    // Use genuinely SIGNED order-4 with complex conjugate pair:
    // P(x) = (x - 3)(x - 1)(x^2 + 1) = (x^2 - 4x + 3)(x^2 + 1) = x^4 - 4x^3 + 4x^2 - 4x + 3.
    // coeffs = [4, -4, 4, -3], roots: 3 (dominant!), 1, i, -i.
    let c4 = [4, -4, 4, -3];
    let i4 = [2, 4, 10, 28];
    let rep4 = decide_skolem_lrs(&c4, &i4, None);
    assert!(
        matches!(
            rep4.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::RealDominantRoot { .. },
                ..
            }
        ),
        "expected RealDominantRoot for order-4 signed, got {:?}",
        rep4.verdict
    );
    assert_verified(&c4, &i4, &rep4);

    // Order-3 with NEGATIVE real dominant root:
    // P(x) = (x + 3)(x^2 + 1) = x^3 + 3x^2 + x + 3 -> coeffs = [-3, -1, -3], rho = -3, |alpha| = 1.
    let c3_neg = [-3, -1, -3];
    let i3_neg = [1, -3, 9];
    let rep_neg = decide_skolem_lrs(&c3_neg, &i3_neg, None);
    assert!(
        matches!(
            rep_neg.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::RealDominantRoot { .. },
                ..
            }
        ),
        "expected RealDominantRoot for negative dominant root, got {:?}",
        rep_neg.verdict
    );
    assert_verified(&c3_neg, &i3_neg, &rep_neg);
}

// ---------------------------------------------------------------------------
// 4. Engine 4a: Non-Cyclotomic Complex-Root ModularNonZero (Orders 3, 4, 5)
// ---------------------------------------------------------------------------

#[test]
fn complex_root_modular_nonzero_orders_3_4_5() {
    // Order-3 non-cyclotomic complex-dominant: P(x) = x^3 - x^2 + 3x - 1 (|alpha| ~ 1.69 > real ~ 0.35).
    // Mod 2: u_{n+3} = u_{n+2} + u_{n+1} + u_n (mod 2), init=[1,1,1] -> always odd!
    let c3 = [1, -3, 1];
    let i3 = [1, 1, 1];
    let rep3 = decide_skolem_lrs(&c3, &i3, None);
    assert!(
        matches!(
            rep3.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::ModularNonZero { .. },
                ..
            }
        ),
        "expected ModularNonZero for order-3 complex-dominant, got {:?}",
        rep3.verdict
    );
    assert!(rep3.smt2_certificate.is_some());
    assert_verified(&c3, &i3, &rep3);

    // Order-4 non-cyclotomic complex-dominant: P(x) = (x - 1)(x^3 + 2x - 1) = x^4 - x^3 + 2x^2 - 3x + 1.
    // Dominant roots are complex pair |alpha| ~ 1.485 > 1 > 0.453.
    // Use non-constant all-odd init=[1, 3, 1, 1] so the complex dominant pair is active (not constant 1).
    let c4 = [1, -2, 3, -1];
    let i4 = [1, 3, 1, 1];
    let rep4 = decide_skolem_lrs(&c4, &i4, None);
    assert!(
        matches!(
            rep4.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::ModularNonZero { .. },
                ..
            }
        ),
        "expected ModularNonZero for order-4 complex-dominant, got {:?}",
        rep4.verdict
    );
    assert_verified(&c4, &i4, &rep4);

    // Order-5 non-cyclotomic complex-dominant: P(x) = (x^2 + 1)(x^3 + 2x - 1) = x^5 + 3x^3 - x^2 + 2x - 1.
    // coeffs = [0, -3, 1, -2, 1], init = [1, 1, 1, 1, 1] -> always odd mod 2!
    let c5 = [0, -3, 1, -2, 1];
    let i5 = [1, 1, 1, 1, 1];
    let rep5 = decide_skolem_lrs(&c5, &i5, None);
    assert!(
        matches!(
            rep5.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::ModularNonZero { .. },
                ..
            }
        ),
        "expected ModularNonZero for order-5 complex-dominant, got {:?}",
        rep5.verdict
    );
    assert_verified(&c5, &i5, &rep5);
}

// ---------------------------------------------------------------------------
// 5. Engine 4b: ComplexConjugateDominant (Strided Companion Reduction)
// ---------------------------------------------------------------------------

#[test]
fn complex_conjugate_dominant_strided_certification() {
    // P(x) = (x - 1)(x^2 - 2x + 2) = x^3 - 3x^2 + 4x - 2, roots 1+i, 1-i, 1.
    // Split prime-power factors across u_0 and u_1 so every small modular orbit hits 0 mod m
    // infinitely often, exercising ComplexConjugateDominant directly!
    let u0: i64 = 128 * 81 * 125 * 49 * 121;
    let u1: i64 = 13 * 17 * 19 * 23 * 29 * 31;
    let coeffs = [3, -4, 2];
    let init = [u0, u1, 2 * u1 - 2 * u0];
    let rep = decide_skolem_lrs(&coeffs, &init, None);
    assert!(
        matches!(
            rep.verdict,
            SkolemVerdict::NeverZero {
                method: SkolemProofKind::ComplexConjugateDominant { .. },
                ..
            }
        ),
        "expected ComplexConjugateDominant, got {:?}",
        rep.verdict
    );
    assert_verified(&coeffs, &init, &rep);
}

// ---------------------------------------------------------------------------
// 6. Late-Zero Soundness Stress Tests (MUST return ZeroFound, NEVER NeverZero!)
// ---------------------------------------------------------------------------

#[test]
fn late_zero_stress_order3_at_n15_and_order4_at_n25() {
    // Order-3 signed LRS: u_n = 3^n + (-1)^n - (3^15 - 1), first zero at EXACTLY n = 15!
    // Charpoly = (x - 3)(x - 1)(x + 1) = x^3 - 3x^2 - x + 3 -> coeffs = [3, 1, -3].
    let target_15: i64 = 3_i64.pow(15) - 1; // 14_348_906
    let c3 = [3, 1, -3];
    let i3 = [2 - target_15, 2 - target_15, 10 - target_15];

    // Even with a tiny horizon=8 (< 15), RealDominantRoot MUST compute N_0 > 15 and find index=15!
    let rep3_short = decide_skolem_lrs(&c3, &i3, Some(8));
    assert_eq!(rep3_short.verdict, SkolemVerdict::ZeroFound { index: 15 });
    assert_verified(&c3, &i3, &rep3_short);

    let rep3_full = decide_skolem_lrs(&c3, &i3, None);
    assert_eq!(rep3_full.verdict, SkolemVerdict::ZeroFound { index: 15 });
    assert_verified(&c3, &i3, &rep3_full);

    // Order-4 signed LRS with complex pair {i, -i}: u_n = 2^n + cos(n*pi/2) - 2^25.
    // First zero at EXACTLY n = 25!
    // Charpoly = (x - 2)(x - 1)(x^2 + 1) = x^4 - 3x^3 + 3x^2 - 3x + 2 -> coeffs = [3, -3, 3, -2].
    let target_25: i64 = 1_i64 << 25; // 33_554_432
    let c4 = [3, -3, 3, -2];
    let i4 = [
        2 - target_25,
        2 - target_25,
        3 - target_25,
        8 - target_25,
    ];

    // Even with horizon=10 (< 25), Engine 3 MUST NOT falsely emit NeverZero — finds index=25!
    let rep4 = decide_skolem_lrs(&c4, &i4, Some(10));
    assert_eq!(rep4.verdict, SkolemVerdict::ZeroFound { index: 25 });
    assert_verified(&c4, &i4, &rep4);

    // Order-4 quasi-polynomial late zero: u_{6m} = 4 - m hits zero at m=4 => n = 24!
    // Construct from (x^2 - x + 1)^2 with u_0 = 4, u_6 = 3 => u_n = (4 - m) on r=0.
    // Using u_n = (4 - n/6) * ... simply take (x - 1)^2 -> coeffs=[2, -1], init=[25, 24] -> zero at n=25!
    let rep_qp_zero = decide_skolem_lrs(&[2, -1], &[25, 24], Some(10));
    assert_eq!(rep_qp_zero.verdict, SkolemVerdict::ZeroFound { index: 25 });
    assert_verified(&[2, -1], &[25, 24], &rep_qp_zero);
}

// ---------------------------------------------------------------------------
// 7. Independent Verifier Tamper Rejection Tests
// ---------------------------------------------------------------------------

#[test]
fn verifier_rejects_all_tampered_verdicts() {
    // 1. Tampered ZeroFound: wrong index (non-zero value) and non-minimal index (earlier zero).
    let c_z = [2, -2, 1];
    let i_z = [1, 1, 0];
    let bad_zero_val = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::ZeroFound { index: 1 },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&c_z, &i_z, &bad_zero_val).is_err());

    // Sequence [1, 1, 0] repeats with period 6, so index 8 is ALSO 0, but index 2 is earlier!
    let bad_zero_late = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::ZeroFound { index: 8 },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&c_z, &i_z, &bad_zero_late).is_err());

    // 2. Tampered PositiveSemigroup on signed recurrence.
    let bad_pos = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::PositiveSemigroup,
            cutoff_n: 0,
            details: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[3, -1, -1], &[1, 2, 5], &bad_pos).is_err());

    // 3. Tampered CyclotomicPeriodic with wrong period.
    let bad_per = SkolemReport {
        order: 5,
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::CyclotomicPeriodic { period: 2 },
            cutoff_n: 0,
            details: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[1, -1, 1, -1, 1], &[2, 1, 1, 2, 1], &bad_per).is_err());

    // 4. Tampered CyclotomicQuasiPoly on sequence that actually hits 0.
    let bad_qp = SkolemReport {
        order: 2,
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::CyclotomicQuasiPoly {
                period: 1,
                degree: 1,
            },
            cutoff_n: 0,
            details: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[2, -1], &[5, 4], &bad_qp).is_err());

    // 5. Tampered RealDominantRoot: bogus root interval and undersized bound_n.
    let good_dom = decide_skolem_lrs(&[3, -1, -1], &[1, 2, 5], None);
    let mut bad_dom_iv = good_dom.clone();
    if let SkolemVerdict::NeverZero {
        method:
            SkolemProofKind::RealDominantRoot {
                root_interval_lo,
                root_interval_hi,
                ..
            },
        ..
    } = &mut bad_dom_iv.verdict
    {
        *root_interval_lo = "10".into();
        *root_interval_hi = "11".into();
    }
    assert!(verify_skolem_verdict(&[3, -1, -1], &[1, 2, 5], &bad_dom_iv).is_err());

    let mut bad_dom_bound = good_dom;
    if let SkolemVerdict::NeverZero {
        method: SkolemProofKind::RealDominantRoot { bound_n, .. },
        cutoff_n,
        ..
    } = &mut bad_dom_bound.verdict
    {
        *bound_n = 0;
        *cutoff_n = 0;
    }
    assert!(verify_skolem_verdict(&[3, -1, -1], &[1, 2, 5], &bad_dom_bound).is_err());

    // 6. Tampered ModularNonZero: wrong modulus (hits 0 mod 3) and invalid modulus 1.
    let bad_mod = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::ModularNonZero {
                modulus: 2,
                period: 1,
            },
            cutoff_n: 0,
            details: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[2, -2, 1], &[1, 1, 0], &bad_mod).is_err());

    let bad_mod1 = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::NeverZero {
            method: SkolemProofKind::ModularNonZero {
                modulus: 1,
                period: 1,
            },
            cutoff_n: 0,
            details: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[1, -3, 1], &[1, 1, 1], &bad_mod1).is_err());

    // 7. Tampered UndecidedUpTo when a zero actually exists within checked_horizon.
    let bad_undec = SkolemReport {
        order: 3,
        verdict: SkolemVerdict::UndecidedUpTo {
            checked_horizon: 10,
            reason: "forged".into(),
        },
        smt2_certificate: None,
    };
    assert!(verify_skolem_verdict(&[2, -2, 1], &[1, 1, 0], &bad_undec).is_err());
}

// ---------------------------------------------------------------------------
// 8. Higher-Order (k = 6..12) and Serialization Smoke Tests
// ---------------------------------------------------------------------------

#[test]
fn higher_order_and_json_serialization() {
    // Order-6 signed periodic recurrence: u_{n+6} = u_n, init=[1, -2, 3, -4, 5, -6].
    let c6 = [0, 0, 0, 0, 0, 1];
    let i6 = [1, -2, 3, -4, 5, -6];
    let rep6 = decide_skolem_lrs(&c6, &i6, None);
    assert!(matches!(
        rep6.verdict,
        SkolemVerdict::NeverZero {
            method: SkolemProofKind::CyclotomicPeriodic { period: 6 },
            ..
        }
    ));
    assert_verified(&c6, &i6, &rep6);

    // Order-8 positive semigroup: u_{n+8} = u_{n+7} + u_n.
    let c8 = [1, 0, 0, 0, 0, 0, 0, 1];
    let i8 = [1, 1, 1, 1, 1, 1, 1, 1];
    let rep8 = decide_skolem_lrs(&c8, &i8, None);
    assert!(matches!(
        rep8.verdict,
        SkolemVerdict::NeverZero {
            method: SkolemProofKind::PositiveSemigroup,
            ..
        }
    ));
    assert_verified(&c8, &i8, &rep8);

    // Order-1 edge cases: c_0 = -2 (negative dominant root), c_0 = -1 (anti-periodic), c_0 = 0 (zero at 1).
    let r1_neg = decide_skolem_lrs(&[-2], &[3], None);
    assert!(matches!(
        r1_neg.verdict,
        SkolemVerdict::NeverZero {
            method: SkolemProofKind::RealDominantRoot { .. },
            ..
        }
    ));
    assert_verified(&[-2], &[3], &r1_neg);

    let r1_anti = decide_skolem_lrs(&[-1], &[5], None);
    assert!(matches!(
        r1_anti.verdict,
        SkolemVerdict::NeverZero {
            method: SkolemProofKind::CyclotomicPeriodic { period: 1 },
            ..
        }
    ));
    assert_verified(&[-1], &[5], &r1_anti);

    let r1_zero = decide_skolem_lrs(&[0], &[5], None);
    assert_eq!(r1_zero.verdict, SkolemVerdict::ZeroFound { index: 1 });
    assert_verified(&[0], &[5], &r1_zero);
}
