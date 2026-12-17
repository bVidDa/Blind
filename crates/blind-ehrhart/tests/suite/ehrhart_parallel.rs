use std::time::Instant;

use blind_bigint::{Nat, SignedInt};
use blind_ehrhart::{
    birkhoff_polytope, compute_ehrhart_hrep_with_options, eval_ehrhart_at, magic_square_polytope,
    parse_normaliz, EhrhartOptions, HPolytope, Rat,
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

fn assert_par_seq_identical(label: &str, poly: &HPolytope) -> blind_ehrhart::EhrhartReport {
    let rep_par = compute_ehrhart_hrep_with_options(poly, EhrhartOptions { parallel: true })
        .unwrap_or_else(|e| panic!("{label} parallel failed: {e}"));
    let rep_seq = compute_ehrhart_hrep_with_options(poly, EhrhartOptions { parallel: false })
        .unwrap_or_else(|e| panic!("{label} sequential failed: {e}"));
    assert_eq!(
        rep_par, rep_seq,
        "{label}: parallel and sequential EhrhartReport MUST be bit-for-bit identical"
    );
    assert!(rep_par.polar_cancellation_verified);
    assert!(rep_par.reciprocity.verified);
    rep_par
}

#[test]
fn determinism_b3_b4_m3_cube3_and_normaliz() {
    // 1. 3-cube [0, 1]^3: E(r) = (r + 1)^3.
    let cube3 = assert_par_seq_identical("3-cube", &unit_cube(3));
    assert_eq!(cube3.intrinsic_dim, 3);
    assert_eq!(cube3.volume, Rat::ONE);
    for r in 0u64..=6 {
        assert_eq!(
            cube3.poly.eval_u64(r).unwrap(),
            Nat::from_u64((r + 1).pow(3))
        );
    }

    // 2. Birkhoff B_3: volume 1/8.
    let b3 = assert_par_seq_identical("Birkhoff B_3", &birkhoff_polytope(3));
    assert_eq!(b3.intrinsic_dim, 4);
    assert_eq!(b3.vertex_count, 6);
    assert_eq!(b3.volume, Rat::from_i64_pair(1, 8));

    // 3. MagicSquares M_3: period-3 quasi-polynomial.
    let m3 = assert_par_seq_identical("MagicSquares M_3", &magic_square_polytope(3));
    assert_eq!(m3.intrinsic_dim, 2);
    assert_eq!(m3.poly.period, 3);
    for r in 0u64..=12 {
        let expected = if r % 3 == 0 {
            let s = r / 3;
            2 * s * s + 2 * s + 1
        } else {
            0
        };
        assert_eq!(m3.poly.eval_u64(r).unwrap(), Nat::from_u64(expected));
    }

    // 4. Birkhoff B_4: volume 11/11340, all 11 OEIS A002817 terms, reciprocity OK.
    let b4 = assert_par_seq_identical("Birkhoff B_4", &birkhoff_polytope(4));
    assert_eq!(b4.intrinsic_dim, 9);
    assert_eq!(b4.vertex_count, 24);
    assert_eq!(b4.orbit_count, 1);
    assert_eq!(b4.volume, Rat::from_i64_pair(11, 11340));
    const OEIS_A002817: [u64; 11] = [
        1, 24, 282, 2008, 10147, 40176, 132724, 381424, 981541, 2309384, 5045326,
    ];
    for (r, &expected) in OEIS_A002817.iter().enumerate() {
        assert_eq!(
            eval_ehrhart_at(&b4.poly, &Nat::from_u64(r as u64)).unwrap(),
            Nat::from_u64(expected)
        );
    }

    // 5. Normaliz .in rational polytope + non-unimodular multi-orbit Reeve(7) tetrahedron.
    let norm_inhom = r#"
        amb_space 3
        inhom_inequalities 3
        1 0 0
        0 1 0
        -2 -2 1
        EhrhartSeries
    "#;
    let p_norm = parse_normaliz(norm_inhom).expect("parse Normaliz .in failed");
    let rep_norm = assert_par_seq_identical("Normaliz half-triangle", &p_norm);
    assert_eq!(rep_norm.poly.period, 2);
    assert_eq!(rep_norm.volume, Rat::from_i64_pair(1, 8));

    let reeve7 = HPolytope::from_i64(
        3,
        &[&[0, 0, -1], &[-7, 0, 1], &[0, -7, 1], &[7, 7, -1]],
        &[0, 0, 0, 7],
        &[],
        &[],
    );
    let rep_r7 = assert_par_seq_identical("Reeve(7)", &reeve7);
    assert_eq!(rep_r7.volume, Rat::from_i64_pair(7, 6));
}

#[test]
fn birkhoff_b4_release_speedup() {
    let b4 = birkhoff_polytope(4);

    // Warm up once, then measure sequential and parallel exact timings in integer microseconds.
    let warm = compute_ehrhart_hrep_with_options(&b4, EhrhartOptions { parallel: true })
        .expect("B_4 warmup failed");
    assert_eq!(warm.volume, Rat::from_i64_pair(11, 11340));

    let t_seq0 = Instant::now();
    let rep_seq = compute_ehrhart_hrep_with_options(&b4, EhrhartOptions { parallel: false })
        .expect("B_4 sequential failed");
    let seq_us = t_seq0.elapsed().as_micros();

    let mut best_par_us = u128::MAX;
    let mut rep_par = rep_seq.clone();
    for _ in 0..3 {
        let t_par0 = Instant::now();
        rep_par = compute_ehrhart_hrep_with_options(&b4, EhrhartOptions { parallel: true })
            .expect("B_4 parallel failed");
        let us = t_par0.elapsed().as_micros();
        if us < best_par_us {
            best_par_us = us;
        }
    }

    assert_eq!(
        rep_par, rep_seq,
        "Birkhoff B_4 parallel and sequential results must match bit-for-bit"
    );
    println!(
        "[w55-ehrhart] Birkhoff B_4: par={}us ({}ms) vs seq={}us ({}ms) | cones={}",
        best_par_us,
        best_par_us / 1000,
        seq_us,
        seq_us / 1000,
        rep_par.total_unimodular_cones,
    );

    #[cfg(not(debug_assertions))]
    {
        let ceiling = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            15_000
        } else {
            1_500_000
        };
        assert!(
            best_par_us < ceiling,
            "Birkhoff B_4 parallel must finish in < {ceiling} us in release, took {best_par_us} us"
        );
    }
}
