use std::time::Instant;

use blind_bigint::{Nat, SignedInt};
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, HPolytope, Rat,
};

fn unit_cube(d: usize) -> HPolytope {
    let mut ineq_a = Vec::with_capacity(2 * d);
    let mut ineq_b = Vec::with_capacity(2 * d);
    for i in 0..d {
        let mut lo = vec![SignedInt::ZERO; d];
        lo[i] = SignedInt::from_i64(-1);
        ineq_a.push(lo);
        ineq_b.push(SignedInt::ZERO);

        let mut hi = vec![SignedInt::ZERO; d];
        hi[i] = SignedInt::ONE;
        ineq_a.push(hi);
        ineq_b.push(SignedInt::ONE);
    }
    HPolytope {
        ambient_dim: d,
        ineq_a,
        ineq_b,
        eq_a: Vec::new(),
        eq_b: Vec::new(),
    }
}

fn standard_simplex(d: usize) -> HPolytope {
    let mut ineq_a = Vec::with_capacity(d + 1);
    let mut ineq_b = Vec::with_capacity(d + 1);
    for i in 0..d {
        let mut row = vec![SignedInt::ZERO; d];
        row[i] = SignedInt::from_i64(-1);
        ineq_a.push(row);
        ineq_b.push(SignedInt::ZERO);
    }
    ineq_a.push(vec![SignedInt::ONE; d]);
    ineq_b.push(SignedInt::ONE);
    HPolytope {
        ambient_dim: d,
        ineq_a,
        ineq_b,
        eq_a: Vec::new(),
        eq_b: Vec::new(),
    }
}

fn cross_polytope(d: usize) -> HPolytope {
    let count = 1usize << d;
    let mut ineq_a = Vec::with_capacity(count);
    let mut ineq_b = Vec::with_capacity(count);
    for mask in 0..count {
        let mut row = Vec::with_capacity(d);
        for bit in 0..d {
            row.push(if (mask & (1 << bit)) != 0 {
                SignedInt::from_i64(-1)
            } else {
                SignedInt::ONE
            });
        }
        ineq_a.push(row);
        ineq_b.push(SignedInt::ONE);
    }
    HPolytope {
        ambient_dim: d,
        ineq_a,
        ineq_b,
        eq_a: Vec::new(),
        eq_b: Vec::new(),
    }
}

fn binom_u64(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut res = 1u64;
    for i in 0..k {
        res = res * (n - i) / (i + 1);
    }
    res
}

#[test]
fn birkhoff_b4_exact_oeis_a002817_under_2s() {
    let t0 = Instant::now();
    let b4 = birkhoff_polytope(4);
    let report = compute_ehrhart_hrep(&b4).expect("Birkhoff B_4 Ehrhart computation failed");
    let elapsed = t0.elapsed();

    assert_eq!(report.ambient_dim, 16);
    assert_eq!(report.intrinsic_dim, 9);
    assert_eq!(report.vertex_count, 24);
    assert_eq!(report.orbit_count, 1, "B_4 must reduce to 1 vertex orbit");
    assert!(report.poly.is_polynomial());
    assert!(report.polar_cancellation_verified);
    assert!(report.reciprocity.verified);

    // Exact volume of B_4 = 11 / 11340 and all 10 exact rational coefficients of H_4(r).
    assert_eq!(report.volume, Rat::from_i64_pair(11, 11340));
    let expected_h4_coeffs = [
        Rat::from_i64(1),
        Rat::from_i64_pair(65, 18),
        Rat::from_i64_pair(379, 63),
        Rat::from_i64_pair(35117, 5670),
        Rat::from_i64_pair(43, 10),
        Rat::from_i64_pair(1109, 540),
        Rat::from_i64_pair(2, 3),
        Rat::from_i64_pair(19, 135),
        Rat::from_i64_pair(11, 630),
        Rat::from_i64_pair(11, 11340),
    ];
    assert_eq!(report.poly.constituents[0], expected_h4_coeffs);

    // All 11 exact terms of OEIS A002817 for r = 0..=10.
    const OEIS_A002817: [u64; 11] = [
        1, 24, 282, 2008, 10147, 40176, 132724, 381424, 981541, 2309384, 5045326,
    ];
    for (r, &expected) in OEIS_A002817.iter().enumerate() {
        let got = eval_ehrhart_at(&report.poly, &Nat::from_u64(r as u64)).unwrap();
        assert_eq!(
            got,
            Nat::from_u64(expected),
            "B_4 mismatch at r={r}: got {}, expected {expected}",
            got.to_decimal_string()
        );
    }

    // Exact Ehrhart-Macdonald reciprocity: H_4(-1) = H_4(-2) = H_4(-3) = 0, H_4(-4) = -1,
    // and H_4(-4 - r) = -H_4(r).
    for r in 1..=3 {
        assert_eq!(
            report.poly.eval_signed(&SignedInt::from_i64(-r)).unwrap(),
            SignedInt::ZERO
        );
    }
    assert_eq!(
        report.poly.eval_signed(&SignedInt::from_i64(-4)).unwrap(),
        SignedInt::from_i64(-1)
    );
    for r in 0i64..=10 {
        let lhs = report
            .poly
            .eval_signed(&SignedInt::from_i64(-4 - r))
            .unwrap();
        let rhs = report
            .poly
            .eval_signed(&SignedInt::from_i64(r))
            .unwrap()
            .neg_ref();
        assert_eq!(lhs, rhs, "B_4 symmetry H_4(-4-r) = -H_4(r) failed at r={r}");
    }

    // Exact closed-form polynomial H_4(r) (Beck & Pixton 2003 / OEIS A002817):
    //   H_4(r) = (11*r^9 + 198*r^8 + 1638*r^7 + 8064*r^6 + 26061*r^5 + 57750*r^4
    //            + 88792*r^3 + 91476*r^2 + 57060*r + 11340) / 11340?
    // Let's print and verify exact coefficients AND exact H_4(10^12) directly!
    let big_r = Nat::from_u64(1_000_000_000_000);
    let h4_1e12 = eval_ehrhart_at(&report.poly, &big_r).unwrap();
    // Cross-check H_4(-4 - 10^12) == -H_4(10^12) as independent exact big-integer check!
    let neg_sym = report
        .poly
        .eval_signed(&SignedInt::from_i128(-1_000_000_000_004))
        .unwrap();
    assert_eq!(neg_sym, SignedInt::from_nat(&h4_1e12).neg_ref());
    // Exact 105-digit value of H_4(10^12):
    let dec = h4_1e12.to_decimal_string();
    assert_eq!(
        dec,
        "970017636701763668430475837742505075837742506462874779545746208112880973015873021888888888892500000000001"
    );

    eprintln!(
        "Birkhoff B_4 computed in {:.3} ms | orbits={} | unimodular_cones/orbit={:?} | coeffs={:?} | H_4(10^12)={dec}",
        elapsed.as_secs_f64() * 1000.0,
        report.orbit_count,
        report.unimodular_cones_per_orbit,
        report.poly.constituents[0]
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
    );
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "Birkhoff B_4 exceeded 2s budget: {:.3}s",
        elapsed.as_secs_f64()
    );
}

#[test]
fn birkhoff_b3_exact() {
    let b3 = birkhoff_polytope(3);
    let report = compute_ehrhart_hrep(&b3).expect("B_3 failed");
    assert_eq!(report.intrinsic_dim, 4);
    assert_eq!(report.vertex_count, 6);
    assert_eq!(report.orbit_count, 1);
    assert_eq!(report.volume, Rat::from_i64_pair(1, 8));
    assert!(report.reciprocity.verified);

    // H_3(r) = (1/8)(r+1)(r+2)(r^2 + 3r + 4) = 1 + 9/4 r + 15/8 r^2 + 3/4 r^3 + 1/8 r^4.
    let expected_coeffs = [
        Rat::from_i64(1),
        Rat::from_i64_pair(9, 4),
        Rat::from_i64_pair(15, 8),
        Rat::from_i64_pair(3, 4),
        Rat::from_i64_pair(1, 8),
    ];
    assert_eq!(report.poly.constituents[0], expected_coeffs);

    for (r, &val) in [1u64, 6, 21, 55, 120, 231].iter().enumerate() {
        assert_eq!(report.poly.eval_u64(r as u64).unwrap(), Nat::from_u64(val));
    }
    assert_eq!(
        report.poly.eval_signed(&SignedInt::from_i64(-1)).unwrap(),
        SignedInt::ZERO
    );
    assert_eq!(
        report.poly.eval_signed(&SignedInt::from_i64(-2)).unwrap(),
        SignedInt::ZERO
    );
    assert_eq!(
        report.poly.eval_signed(&SignedInt::from_i64(-3)).unwrap(),
        SignedInt::ONE
    );
}

#[test]
fn standard_cubes_simplices_and_cross_polytopes() {
    // Unit cubes [0,1]^d for d = 2..=5: E(r) = (r + 1)^d.
    for d in 2usize..=5 {
        let rep = compute_ehrhart_hrep(&unit_cube(d)).expect("unit cube failed");
        assert_eq!(rep.intrinsic_dim, d);
        assert_eq!(rep.volume, Rat::ONE);
        assert!(rep.reciprocity.verified);
        for r in 0u64..=6 {
            let expected = (r + 1).pow(d as u32);
            assert_eq!(rep.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
        }
        for r in 1u64..=5 {
            let expected_int = (r - 1).pow(d as u32) as i64;
            assert_eq!(
                rep.poly.eval_reciprocity(r).unwrap(),
                SignedInt::from_i64(expected_int)
            );
        }
    }

    // Standard simplices Delta_d for d = 2..=5: E(r) = C(r + d, d).
    for d in 2usize..=5 {
        let rep = compute_ehrhart_hrep(&standard_simplex(d)).expect("simplex failed");
        assert_eq!(rep.intrinsic_dim, d);
        let mut fact = 1i64;
        for i in 2..=(d as i64) {
            fact *= i;
        }
        assert_eq!(rep.volume, Rat::from_i64_pair(1, fact));
        assert!(rep.reciprocity.verified);
        for r in 0u64..=8 {
            let expected = binom_u64(r + d as u64, d as u64);
            assert_eq!(rep.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
        }
    }

    // Cross-polytopes in d = 2, 3, 4: E(r) = sum_{k=0}^d 2^k * C(d, k) * C(r, k).
    for d in 2usize..=4 {
        let rep = compute_ehrhart_hrep(&cross_polytope(d)).expect("cross-polytope failed");
        assert_eq!(rep.intrinsic_dim, d);
        assert!(rep.reciprocity.verified);
        for r in 0u64..=6 {
            let mut expected = 0u64;
            for k in 0..=(d as u64) {
                expected += (1u64 << k) * binom_u64(d as u64, k) * binom_u64(r, k);
            }
            assert_eq!(rep.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
        }
    }
}

#[test]
fn non_unimodular_reeve_tetrahedron() {
    // Reeve tetrahedron in 3D with height h = 3:
    // Vertices: (0,0,0), (1,0,0), (0,1,0), (1,1,3).
    // Facets:
    //   z >= 0                    =>  -z <= 0
    //   3x - z >= 0               =>  -3x + z <= 0
    //   3y - z >= 0               =>  -3y + z <= 0
    //   3x + 3y - z <= 3          =>  3x + 3y - z <= 3
    let reeve = HPolytope::from_i64(
        3,
        &[&[0, 0, -1], &[-3, 0, 1], &[0, -3, 1], &[3, 3, -1]],
        &[0, 0, 0, 3],
        &[],
        &[],
    );
    let rep = compute_ehrhart_hrep(&reeve).expect("Reeve tetrahedron failed");
    assert_eq!(rep.intrinsic_dim, 3);
    assert_eq!(rep.vertex_count, 4);
    assert_eq!(rep.volume, Rat::from_i64_pair(1, 2));
    assert!(rep.reciprocity.verified);

    // Known exact Ehrhart polynomial of Reeve(h=3): E(r) = (1/2) r^3 + r^2 + (3/2) r + 1.
    for r in 0u64..=8 {
        let expected = (r * r * r + 2 * r * r + 3 * r + 2) / 2;
        assert_eq!(rep.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
    }
}

#[test]
fn rational_non_integer_polytopes_quasi_polynomials() {
    // 1. Half-interval [0, 1/2]: -x <= 0, 2x <= 1 => E(r) = floor(r / 2) + 1 (period 2).
    let half_seg = HPolytope::from_i64(1, &[&[-1], &[2]], &[0, 1], &[], &[]);
    let rep1 = compute_ehrhart_hrep(&half_seg).expect("half-interval failed");
    assert_eq!(rep1.intrinsic_dim, 1);
    assert_eq!(rep1.poly.period, 2);
    assert!(rep1.reciprocity.verified);
    for r in 0u64..=12 {
        assert_eq!(rep1.poly.eval_u64(r).unwrap(), Nat::from_u64(r / 2 + 1));
    }
    // Reciprocity: (-1)^1 E(-r) = |(0, r/2) cap Z| = (r - 1) / 2 for r >= 1.
    for r in 1u64..=10 {
        let expected_int = ((r - 1) / 2) as i64;
        assert_eq!(
            rep1.poly.eval_reciprocity(r).unwrap(),
            SignedInt::from_i64(expected_int)
        );
    }

    // 2. Half-triangle { x >= 0, y >= 0, 2x + 2y <= 1 } (vertices (0,0), (1/2,0), (0,1/2)):
    //    E(r) = C(floor(r/2) + 2, 2) (period 2).
    let half_tri = HPolytope::from_i64(2, &[&[-1, 0], &[0, -1], &[2, 2]], &[0, 0, 1], &[], &[]);
    let rep2 = compute_ehrhart_hrep(&half_tri).expect("half-triangle failed");
    assert_eq!(rep2.intrinsic_dim, 2);
    assert_eq!(rep2.poly.period, 2);
    assert_eq!(rep2.volume, Rat::from_i64_pair(1, 8));
    assert!(rep2.reciprocity.verified);
    for r in 0u64..=12 {
        let m = r / 2;
        let expected = (m + 2) * (m + 1) / 2;
        assert_eq!(rep2.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
    }
}

#[test]
fn normaliz_in_parser_and_ehrhart() {
    // 1. Official Normaliz inhomogeneous syntax (amb_space 3 = 2D + constant column):
    //    Half-triangle 2x + 2y <= 1, x >= 0, y >= 0.
    let norm_inhom = r#"
        /* Half-triangle in Normaliz inhomogeneous format */
        amb_space 3
        inhom_inequalities 3
        1 0 0    // x >= 0
        0 1 0    // y >= 0
        -2 -2 1  // -2x - 2y + 1 >= 0
        EhrhartSeries
    "#;
    let p_inhom = parse_normaliz(norm_inhom).expect("parse inhom failed");
    let rep_inhom = compute_ehrhart_hrep(&p_inhom).expect("ehrhart inhom failed");
    assert_eq!(rep_inhom.intrinsic_dim, 2);
    assert_eq!(rep_inhom.poly.period, 2);
    for r in 0u64..=8 {
        let m = r / 2;
        assert_eq!(
            rep_inhom.poly.eval_u64(r).unwrap(),
            Nat::from_u64((m + 2) * (m + 1) / 2)
        );
    }

    // 2. Official Normaliz homogeneous + grading syntax for Birkhoff B_3!
    let norm_b3 = r#"
        // Birkhoff polytope B_3 in Normaliz homogeneous + grading format
        amb_space 10
        inequalities 9
        1 0 0 0 0 0 0 0 0 0
        0 1 0 0 0 0 0 0 0 0
        0 0 1 0 0 0 0 0 0 0
        0 0 0 1 0 0 0 0 0 0
        0 0 0 0 1 0 0 0 0 0
        0 0 0 0 0 1 0 0 0 0
        0 0 0 0 0 0 1 0 0 0
        0 0 0 0 0 0 0 1 0 0
        0 0 0 0 0 0 0 0 1 0
        equations 6
        1 1 1 0 0 0 0 0 0 -1
        0 0 0 1 1 1 0 0 0 -1
        0 0 0 0 0 0 1 1 1 -1
        1 0 0 1 0 0 1 0 0 -1
        0 1 0 0 1 0 0 1 0 -1
        0 0 1 0 0 1 0 0 1 -1
        grading
        0 0 0 0 0 0 0 0 0 1
        EhrhartSeries
    "#;
    let p_b3 = HPolytope::from_normaliz_str(norm_b3).expect("parse B_3 .in failed");
    let rep_b3 = compute_ehrhart_hrep(&p_b3).expect("ehrhart B_3 .in failed");
    assert_eq!(rep_b3.intrinsic_dim, 4);
    assert_eq!(rep_b3.volume, Rat::from_i64_pair(1, 8));
    for (r, &expected) in [1u64, 6, 21, 55, 120].iter().enumerate() {
        assert_eq!(
            rep_b3.poly.eval_u64(r as u64).unwrap(),
            Nat::from_u64(expected)
        );
    }

    // 3. Normaliz inhom_inequalities + inhom_equations (unit segment embedded in R^2: x + y = 1, x,y >= 0).
    let norm_eq = r#"
        amb_space 3
        inhom_inequalities 2
        1 0 0
        0 1 0
        inhom_equations 1
        1 1 -1
    "#;
    let p_eq = parse_normaliz(norm_eq).expect("parse inhom_eq failed");
    let rep_eq = compute_ehrhart_hrep(&p_eq).expect("ehrhart inhom_eq failed");
    assert_eq!(rep_eq.intrinsic_dim, 1);
    for r in 0u64..=6 {
        assert_eq!(rep_eq.poly.eval_u64(r).unwrap(), Nat::from_u64(r + 1));
    }
}

#[test]
fn magic_squares_m3_exact_and_reciprocity() {
    // 3x3 magic squares (all 3 rows, 3 cols, AND both diagonals sum to r):
    // Center entry x_{1,1} = r/3 forces period 3; intrinsic dimension d = 2.
    // For r = 3s: M_3(3s) = 2s^2 + 2s + 1 (1, 5, 13, 25, 41, ...); for 3 !| r: 0.
    let m3 = magic_square_polytope(3);
    let rep = compute_ehrhart_hrep(&m3).expect("MagicSquares M_3 failed");
    assert_eq!(rep.ambient_dim, 9);
    assert_eq!(rep.intrinsic_dim, 2);
    assert_eq!(rep.poly.period, 3);
    assert!(rep.reciprocity.verified);

    for r in 0u64..=15 {
        let got = rep.poly.eval_u64(r).unwrap();
        let expected = if r % 3 == 0 {
            let s = r / 3;
            2 * s * s + 2 * s + 1
        } else {
            0
        };
        assert_eq!(got, Nat::from_u64(expected), "M_3 mismatch at r={r}");
    }

    // Reciprocity: strictly positive 3x3 magic squares of sum r:
    // r = 3 -> 1 (all ones), r = 6 -> 5 (1 + nonnegative magic square of sum 3), r = 9 -> 13.
    assert_eq!(rep.poly.eval_reciprocity(1).unwrap(), SignedInt::ZERO);
    assert_eq!(rep.poly.eval_reciprocity(2).unwrap(), SignedInt::ZERO);
    assert_eq!(rep.poly.eval_reciprocity(3).unwrap(), SignedInt::ONE);
    assert_eq!(
        rep.poly.eval_reciprocity(6).unwrap(),
        SignedInt::from_i64(5)
    );
    assert_eq!(
        rep.poly.eval_reciprocity(9).unwrap(),
        SignedInt::from_i64(13)
    );
}

#[test]
fn edge_cases_empty_zero_dim_implicit_eq_high_index_and_unbounded() {
    // 1. Empty polytope: x <= 0 and x >= 1.
    let empty = HPolytope::from_i64(1, &[&[1], &[-1]], &[0, -1], &[], &[]);
    let rep_empty = compute_ehrhart_hrep(&empty).expect("empty polytope failed");
    assert_eq!(rep_empty.vertex_count, 0);
    assert_eq!(rep_empty.poly.eval_u64(0).unwrap(), Nat::ZERO);
    assert_eq!(rep_empty.poly.eval_u64(5).unwrap(), Nat::ZERO);

    // 2. 0D rational point { 2x = 1 }: E(r) = 1 if 2|r else 0.
    let pt_half = HPolytope::from_i64(1, &[], &[], &[&[2]], &[1]);
    let rep_pt = compute_ehrhart_hrep(&pt_half).expect("0D rational point failed");
    assert_eq!(rep_pt.intrinsic_dim, 0);
    assert_eq!(rep_pt.poly.period, 2);
    assert_eq!(rep_pt.poly.eval_u64(0).unwrap(), Nat::ONE);
    assert_eq!(rep_pt.poly.eval_u64(1).unwrap(), Nat::ZERO);
    assert_eq!(rep_pt.poly.eval_u64(2).unwrap(), Nat::ONE);
    assert_eq!(rep_pt.poly.eval_u64(3).unwrap(), Nat::ZERO);

    // 3. Implicit equality hidden in inequalities: x >= 0, y >= 0, x + y <= 1, -x - y <= -1 (segment!).
    //    Plus a redundant inequality x <= 5.
    let implicit_seg = HPolytope::from_i64(
        2,
        &[&[-1, 0], &[0, -1], &[1, 1], &[-1, -1], &[1, 0]],
        &[0, 0, 1, -1, 5],
        &[],
        &[],
    );
    let rep_imp = compute_ehrhart_hrep(&implicit_seg).expect("implicit eq failed");
    assert_eq!(rep_imp.intrinsic_dim, 1);
    assert!(rep_imp.reciprocity.verified);
    for r in 0u64..=6 {
        assert_eq!(rep_imp.poly.eval_u64(r).unwrap(), Nat::from_u64(r + 1));
    }

    // 4. High-index Barvinok cone splitting: Reeve tetrahedron with h = 11 (prime index 11!).
    //    E(r) = (11/6) r^3 + r^2 + (1/6) r + 1.
    let reeve11 = HPolytope::from_i64(
        3,
        &[&[0, 0, -1], &[-11, 0, 1], &[0, -11, 1], &[11, 11, -1]],
        &[0, 0, 0, 11],
        &[],
        &[],
    );
    let rep_r11 = compute_ehrhart_hrep(&reeve11).expect("Reeve(11) failed");
    assert_eq!(rep_r11.volume, Rat::from_i64_pair(11, 6));
    assert!(rep_r11.reciprocity.verified);
    for r in 0u64..=6 {
        let expected = (11 * r * r * r + 6 * r * r + r + 6) / 6;
        assert_eq!(rep_r11.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
    }

    // 5. Unbounded polyhedron returns clean Err.
    let unbounded = HPolytope::from_i64(2, &[&[-1, 0], &[0, -1]], &[0, 0], &[], &[]);
    assert!(compute_ehrhart_hrep(&unbounded).is_err());
}
