use blind_bigint::{BitBudget, Nat, SignedInt as Si};
use blind_codec::Limits;
use blind_core::l0::{try_eval_finite_returns, NewtonPoly};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, StopResult};
use blind_ir::CompactOp;

fn assert_eval_parity(
    fast: &blind_core::EvalResult,
    lit: &blind_core::EvalResult,
    steps: &Nat,
    ctx: &str,
) {
    assert_eq!(fast.values, lit.values, "{ctx}: values mismatch");
    assert_eq!(fast.steps, lit.steps, "{ctx}: steps mismatch");
    assert_eq!(
        fast.terminated, lit.terminated,
        "{ctx}: terminated mismatch"
    );
    match (&fast.first_zero, &lit.first_zero) {
        (StopResult::Found(a), StopResult::Found(b)) => assert_eq!(a, b, "{ctx}: Found mismatch"),
        (StopResult::Never, StopResult::Never) => {}
        (StopResult::Never, StopResult::UpTo(_)) => {
            assert!(!lit.terminated, "{ctx}: false Never when lit terminated");
        }
        (StopResult::UpTo(a), StopResult::Never) => {
            assert_eq!(a, steps, "{ctx}: UpTo mismatch");
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

#[test]
fn wave17_euclid_panic_pids_match_literal_oracle() {
    let mut pool = Pool::default();
    let bgt = BitBudget::default();
    let pids = [365_299u64, 376_963, 435_391, 447_055, 785_203];

    for pid in pids {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let w = ir.width;
        let in_near: Vec<Nat> = (0..w)
            .map(|i| Nat::from_u64(100_000 + 37 * i as u64))
            .collect();
        let in_skew: Vec<Nat> = (0..w)
            .map(|i| Nat::from_u64(if i % 2 == 1 { 8 } else { 1_000_000 }))
            .collect();

        for (tag, init) in [("near", &in_near), ("skew", &in_skew)] {
            // Exhaustive T = 1..=200 without and with stop_variable
            for t in 1u64..=200 {
                let tn = Nat::from_u64(t);
                for sv in [None, Some(0), Some(1.min(w - 1))] {
                    let fast = pool.evaluate(&ir, init, &tn, sv).unwrap();
                    let lit = eval_region_literal(&ir, init, &tn, sv, &bgt).unwrap();
                    assert_eval_parity(
                        &fast,
                        &lit,
                        &tn,
                        &format!("pid={pid} {tag} T={t} sv={sv:?}"),
                    );
                }
            }

            // Large horizon T = 15_000 across all stop variables
            let t_big = Nat::from_u64(15_000);
            for sv in core::iter::once(None).chain((0..w).map(Some)) {
                let fast = pool.evaluate(&ir, init, &t_big, sv).unwrap();
                let lit = eval_region_literal(&ir, init, &t_big, sv, &bgt).unwrap();
                assert_eval_parity(
                    &fast,
                    &lit,
                    &t_big,
                    &format!("pid={pid} {tag} T=15000 sv={sv:?}"),
                );
            }
        }
    }
}

#[test]
fn wave17_euclid_qzero_linear_upward_and_downward_stop() {
    // Classic Euclidean loop with accumulator:
    // delta(0, 1) -> 2, 3; 2 -> 0 (or swaps when a >= b); 3 accumulates flow.
    // Let's construct a clean Euclidean loop that exercises try_euclid with len >= 2:
    // op0: (0, 1) -> 2, 3   (delta)
    // op1: (2) -> 0         (keeps smaller in 0 when 0 < 1, subtracts x0 from x1)
    // op2: (3) -> 4         (accumulates linear increasing x4!)
    // Actually when x0 < x1: x0 stays x0, x1 decreases by x0 (linear downward!), x4 increases by x0 (linear upward!).
    let ops = [
        CompactOp::from_slices(&[0, 1], &[], &[2, 3]),
        CompactOp::from_slices(&[2], &[], &[0]),
        CompactOp::from_slices(&[3], &[], &[4]),
    ];
    let ir = blind_ir::region_from_flat_ops(ops.to_vec(), 5);
    let bgt = BitBudget::default();

    // Case 1: x0=7, x1=70 (exact multiple, linear downward hit on sv=1 at t=10), x4=1 (linear upward on sv=4!)
    let init = vec![
        Nat::from_u64(7),
        Nat::from_u64(70),
        Nat::ZERO,
        Nat::ZERO,
        Nat::from_u64(1),
    ];
    for sv in [None, Some(0), Some(1), Some(4)] {
        for t in [1u64, 5, 9, 10, 11, 50] {
            let tn = Nat::from_u64(t);
            let fast = try_eval_finite_returns(&ops, 5, &init, &tn, sv, &bgt)
                .unwrap()
                .expect("try_euclid must handle Euclidean loop");
            let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
            assert_eval_parity(&fast, &lit, &tn, &format!("euclid_lin sv={sv:?} t={t}"));
        }
    }

    // Case 2: a < b < 2a (len == 1) directly triggers the old n2 panic!
    let init_len1 = vec![
        Nat::from_u64(100),
        Nat::from_u64(137),
        Nat::ZERO,
        Nat::ZERO,
        Nat::from_u64(5),
    ];
    for sv in [None, Some(0), Some(1), Some(4)] {
        let tn = Nat::from_u64(50);
        let fast = try_eval_finite_returns(&ops, 5, &init_len1, &tn, sv, &bgt)
            .unwrap()
            .expect("try_euclid must handle len==1 without panic");
        let lit = eval_region_literal(&ir, &init_len1, &tn, sv, &bgt).unwrap();
        assert_eval_parity(&fast, &lit, &tn, &format!("euclid_len1 sv={sv:?}"));
    }
}

fn brute_same_sign_horizon(poly: &NewtonPoly, cap: u64) -> Option<u64> {
    let s0 = sign_i8(&poly.eval(&Nat::ZERO));
    for k in 1..=cap {
        if sign_i8(&poly.eval(&Nat::from_u64(k))) != s0 {
            return Some(k - 1);
        }
    }
    None
}

fn brute_earliest_zero(poly: &NewtonPoly, limit: u64) -> Option<u64> {
    (0..=limit).find(|&k| poly.eval(&Nat::from_u64(k)).is_zero())
}

fn sign_i8(v: &Si) -> i8 {
    i8::from(v.is_positive()) - i8::from(v.is_negative())
}

fn check_poly_against_brute(coeffs: &[i64], cap: u64) {
    let poly = NewtonPoly {
        c: coeffs.iter().copied().map(Si::from_i64).collect(),
    };
    let cap_n = Nat::from_u64(cap);
    let got_h = poly.same_sign_horizon(&cap_n);
    let brute_h = brute_same_sign_horizon(&poly, cap);

    match (&got_h, brute_h) {
        (None, Some(bh)) => {
            panic!("FALSE INFINITE for coeffs={coeffs:?} cap={cap}: brute changed sign after {bh}");
        }
        (None, None) => {
            // Also verify well past cap to ensure truly infinite!
            let s0 = sign_i8(&poly.eval(&Nat::ZERO));
            for probe in [cap + 1, cap + 50, cap + 10_000, 1_000_000] {
                assert_eq!(
                    sign_i8(&poly.eval(&Nat::from_u64(probe))),
                    s0,
                    "FALSE INFINITE at probe={probe} for coeffs={coeffs:?}"
                );
            }
        }
        (Some(h), Some(bh)) => {
            assert_eq!(
                h,
                &Nat::from_u64(bh),
                "same_sign_horizon mismatch for coeffs={coeffs:?} cap={cap}"
            );
        }
        (Some(h), None) => {
            assert_eq!(
                h, &cap_n,
                "same_sign_horizon stopped early before cap for coeffs={coeffs:?} cap={cap}"
            );
        }
    }

    // Check earliest_zero parity whenever poly stays same-sign up to its first zero
    let got_z = poly.earliest_zero(&cap_n);
    let brute_z = brute_earliest_zero(&poly, cap);
    if let Some(z) = brute_z {
        let s0 = sign_i8(&poly.eval(&Nat::ZERO));
        let same_before = (0..z).all(|k| sign_i8(&poly.eval(&Nat::from_u64(k))) == s0);
        if same_before {
            assert_eq!(
                got_z,
                Some(Nat::from_u64(z)),
                "earliest_zero missed zero at {z} for coeffs={coeffs:?} cap={cap}"
            );
        }
    } else {
        assert_eq!(
            got_z, None,
            "earliest_zero false positive for coeffs={coeffs:?} cap={cap}"
        );
    }
}

#[test]
fn wave17_poly_roots_degrees_0_to_4_brute_parity() {
    // Degree 0 (constant, including trailing zeros)
    for c0 in [-5i64, 0, 7] {
        for cap in [0u64, 1, 50] {
            check_poly_against_brute(&[c0, 0, 0, 0], cap);
        }
    }

    // Degree 1 (linear)
    for c0 in [-10i64, -1, 0, 1, 9, 10] {
        for c1 in [-5i64, -3, -1, 1, 3, 5] {
            for cap in [0u64, 1, 2, 3, 20] {
                check_poly_against_brute(&[c0, c1, 0, 0], cap);
            }
        }
    }

    // Degree 2 (quadratic): monotone, non-monotone, D<0, D=0, D>0 with no integer root (5k^2-15k+11)
    let quad_special: &[&[i64]] = &[
        &[11, -10, 10], // 5k^2 - 15k + 11: D=20>0 but >0 for ALL integers!
        &[-11, 10, -10],
        &[25, -9, 2],  // (k - 5)^2: touches 0 at k=5 then rises
        &[26, -9, 2],  // (k - 5)^2 + 1: always >0
        &[24, -9, 2],  // (k - 5)^2 - 1: roots at 4 and 6
        &[0, 0, 3],    // P(0)=0, P(1)=0, P(2)=3
        &[0, -2, 3],   // P(0)=0, P(1)=-2
        &[10, 3, -2],  // rises then falls
        &[10, -3, -2], // falls concavely
    ];
    for &c in quad_special {
        for cap in [0u64, 1, 3, 5, 10, 50] {
            check_poly_against_brute(c, cap);
        }
    }
    for c0 in [-6i64, 0, 1, 6, 15] {
        for c1 in [-7i64, -2, 0, 2, 5] {
            for c2 in [-4i64, -1, 1, 4] {
                check_poly_against_brute(&[c0, c1, c2], 40);
            }
        }
    }

    // Degree 3 & 4 (monotone and multi-turning-point polynomials)
    let high_cases: &[&[i64]] = &[
        &[100, -1, -2, -1],
        &[100, 0, 0, -1],
        &[100, 5, -3, 1],
        &[10, 5, -2, -1],
        &[10, 0, -2, 1],
        &[10, 0, 0, 1, -1],
        &[500, -1, -1, -1, -1],
        &[500, 10, -8, 2, -1],
        &[1000, -50, 15, -2, 1],
        &[0, 0, 0, 4, -1],
        &[-500, 1, 2, 1, 1],
        &[20, -10, 8, -2, 1],
    ];
    for &c in high_cases {
        for cap in [0u64, 1, 5, 20, 80] {
            check_poly_against_brute(c, cap);
        }
    }
}

#[test]
fn wave17_poly_roots_huge_96bit_192bit_exact() {
    let ub = BitBudget::unbounded();
    let pow2 = |e: u64| Nat::from_u64(2).pow_u64_budget(e, &ub).unwrap();
    let cap = pow2(220);

    // 1. Degree 1 with 192-bit root r = 2^192 + 12345
    let r1 = pow2(192).add_u64(12_345);
    let slope = pow2(64).add_u64(7);
    let c0_1 = Si::from_nat(&r1.mul_ref(&slope));
    let c1_1 = Si::from_nat(&slope).neg_ref();
    let p1 = NewtonPoly {
        c: vec![c0_1, c1_1, Si::ZERO, Si::ZERO, Si::ZERO],
    };
    assert_eq!(
        p1.same_sign_horizon(&cap),
        Some(r1.sub_u64_checked(1).unwrap())
    );
    assert_eq!(p1.earliest_zero(&cap), Some(r1.clone()));

    // 2. Degree 2 downward: P(k) = C(r2, 2) - C(k, 2) with 96-bit root r2 = 2^96 + 777
    // P(k) > 0 for k < r2, P(r2) = 0, P(k) < 0 for k > r2!
    let r2 = pow2(96).add_u64(777);
    let c0_2 = Si::eval_newton(&[Si::ZERO, Si::ZERO, Si::ONE], &r2);
    let p2 = NewtonPoly {
        c: vec![c0_2.clone(), Si::ZERO, Si::from_i64(-1)],
    };
    assert_eq!(
        p2.same_sign_horizon(&cap),
        Some(r2.sub_u64_checked(1).unwrap())
    );
    assert_eq!(p2.earliest_zero(&cap), Some(r2.clone()));

    // Degree 2 upward touching 0 at 96-bit vertex: Q(k) = (k - r2)^2 = r2^2 + (1 - 2*r2)*k + 2*C(k,2)
    let r2_s = Si::from_nat(&r2);
    let p2_touch = NewtonPoly {
        c: vec![
            r2_s.mul_ref(&r2_s),
            Si::ONE.sub_ref(&r2_s.mul_ref(&Si::from_i64(2))),
            Si::from_i64(2),
        ],
    };
    assert_eq!(
        p2_touch.same_sign_horizon(&cap),
        Some(r2.sub_u64_checked(1).unwrap())
    );
    assert_eq!(p2_touch.earliest_zero(&cap), Some(r2.clone()));
    // Shift up by +1 -> strictly positive forever!
    let mut p2_pos = p2_touch;
    p2_pos.c[0] = p2_pos.c[0].add_ref(&Si::ONE);
    assert_eq!(p2_pos.same_sign_horizon(&cap), None);
    assert_eq!(p2_pos.earliest_zero(&cap), None);

    // 3. Degree 3 monotone concave with 64-bit root (192-bit c0!): P(k) = C(r3, 3) - C(k, 3)
    let r3 = pow2(64).add_u64(999);
    let c0_3 = Si::eval_newton(&[Si::ZERO, Si::ZERO, Si::ZERO, Si::ONE], &r3);
    let p3 = NewtonPoly {
        c: vec![c0_3, Si::ZERO, Si::ZERO, Si::from_i64(-1)],
    };
    assert_eq!(
        p3.same_sign_horizon(&cap),
        Some(r3.sub_u64_checked(1).unwrap())
    );
    assert_eq!(p3.earliest_zero(&cap), Some(r3.clone()));

    // 4. Degree 4 monotone concave with 48-bit root (192-bit c0!): P(k) = C(r4, 4) - C(k, 4)
    let r4 = pow2(48).add_u64(31_337);
    let c0_4 = Si::eval_newton(&[Si::ZERO, Si::ZERO, Si::ZERO, Si::ZERO, Si::ONE], &r4);
    let p4 = NewtonPoly {
        c: vec![c0_4, Si::ZERO, Si::ZERO, Si::ZERO, Si::from_i64(-1)],
    };
    assert_eq!(
        p4.same_sign_horizon(&cap),
        Some(r4.sub_u64_checked(1).unwrap())
    );
    assert_eq!(p4.earliest_zero(&cap), Some(r4));
}

#[test]
fn wave17_eval_newton_effective_degree_parity() {
    let ub = BitBudget::unbounded();
    let big_k = Nat::from_u64(2)
        .pow_u64_budget(192, &ub)
        .unwrap()
        .add_u64(42);
    // Constant with trailing zeros
    let c0 = Si::from_i64(-999_999);
    assert_eq!(
        Si::eval_newton(
            &[c0.clone(), Si::ZERO, Si::ZERO, Si::ZERO, Si::ZERO],
            &big_k
        ),
        c0
    );
    // Linear with trailing zeros: c0 + c1 * k
    let c1 = Si::from_i64(13);
    assert_eq!(
        Si::eval_newton(
            &[c0.clone(), c1.clone(), Si::ZERO, Si::ZERO, Si::ZERO],
            &big_k
        ),
        c0.add_ref(&c1.mul_ref(&Si::from_nat(&big_k)))
    );
    // k = 0 and k = 1 on degree 4
    let d4 = [
        Si::from_i64(5),
        Si::from_i64(-3),
        Si::from_i64(7),
        Si::from_i64(-11),
        Si::from_i64(17),
    ];
    assert_eq!(Si::eval_newton(&d4, &Nat::ZERO), Si::from_i64(5));
    assert_eq!(Si::eval_newton(&d4, &Nat::ONE), Si::from_i64(2));
    assert_eq!(Si::eval_newton(&d4, &Nat::from_u64(2)), Si::from_i64(6));
}
