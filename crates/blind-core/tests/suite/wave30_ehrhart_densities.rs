use blind_bigint::{Nat, SignedInt};
use blind_core::l0::{
    compute_cone_densities, count_lattice_points_in_box, ehrhart_polynomial_lattice_cone,
    eval_ehrhart_poly, polytope_unit_cube_volume_exact, LinearHalfspace, Rat,
};
use blind_ir::CompactOp;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn rat(n: i64, d: u64) -> Rat {
    Rat::from_parts(SignedInt::from_i64(n), Nat::from_u64(d))
}

#[test]
fn wave30_exact_simplicial_clipping_and_volume_identities_up_to_dim5() {
    // 1. 2D simplex `{ x0 >= x1 }` in `[0,1]^2` has exact volume `1/2`.
    let h2 = vec![LinearHalfspace {
        coeffs: vec![1, -1],
        rhs: 0,
    }];
    assert_eq!(polytope_unit_cube_volume_exact(2, &h2), Some(rat(1, 2)));

    // 2. 3D ordered cone `{ x0 >= x1 >= x2 }` in `[0,1]^3` has exact volume `1/6`.
    let h3 = vec![
        LinearHalfspace {
            coeffs: vec![1, -1, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 1, -1],
            rhs: 0,
        },
    ];
    assert_eq!(polytope_unit_cube_volume_exact(3, &h3), Some(rat(1, 6)));

    // 3. 3D non-trivial hyperplane `{ x0 + x1 >= x2 }` vs complement `{ x2 >= x0 + x1 }`:
    //    `{ x2 >= x0 + x1 }` in `[0,1]^3` is a pyramid with volume `1/6`, so complement is `5/6`!
    let pos3 = vec![LinearHalfspace {
        coeffs: vec![1, 1, -1],
        rhs: 0,
    }];
    let neg3 = vec![LinearHalfspace {
        coeffs: vec![-1, -1, 1],
        rhs: 0,
    }];
    let vpos = polytope_unit_cube_volume_exact(3, &pos3).unwrap();
    let vneg = polytope_unit_cube_volume_exact(3, &neg3).unwrap();
    assert_eq!(vneg, rat(1, 6));
    assert_eq!(vpos, rat(5, 6));
    assert_eq!(vpos.add(&vneg), Rat::one());

    // 4. 4D complementary hyperplane split `{ 2*x0 + x1 >= x2 + 2*x3 }` + complement == `1/1`!
    let a4 = vec![LinearHalfspace {
        coeffs: vec![2, 1, -1, -2],
        rhs: 0,
    }];
    let b4 = vec![LinearHalfspace {
        coeffs: vec![-2, -1, 1, 2],
        rhs: 0,
    }];
    let va4 = polytope_unit_cube_volume_exact(4, &a4).unwrap();
    let vb4 = polytope_unit_cube_volume_exact(4, &b4).unwrap();
    assert_eq!(va4.add(&vb4), Rat::one());
    // By symmetry `(x0,x1) <-> (x3,x2)`, each half must have exact volume `1/2`!
    assert_eq!(va4, rat(1, 2));

    // 5. 5D ordered cone `{ x0 >= x1 >= x2 >= x3 >= x4 }` has exact volume `1/120`!
    let h5 = vec![
        LinearHalfspace {
            coeffs: vec![1, -1, 0, 0, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 1, -1, 0, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 0, 1, -1, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 0, 0, 1, -1],
            rhs: 0,
        },
    ];
    assert_eq!(polytope_unit_cube_volume_exact(5, &h5), Some(rat(1, 120)));
}

#[test]
fn wave30_ehrhart_lattice_polynomial_and_cone_density_report() {
    // 1. Exact Ehrhart polynomial for 3D ordered simplex `{ x0 >= x1 >= x2 }` in `[0, B]^3`:
    //    `E(B) = C(B + 3, 3) = (B+1)(B+2)(B+3)/6`!
    let hs3 = vec![
        (
            LinearHalfspace {
                coeffs: vec![1, -1, 0],
                rhs: 0,
            },
            false,
        ),
        (
            LinearHalfspace {
                coeffs: vec![0, 1, -1],
                rhs: 0,
            },
            false,
        ),
    ];
    let poly = ehrhart_polynomial_lattice_cone(3, &hs3).expect("exact Ehrhart polynomial");
    // Leading coefficient `c_3` must equal the exact asymptotic volume `1/6`!
    assert_eq!(poly[3], rat(1, 6));
    // Verify 100% parity against brute lattice-point counting at B = 5, 10, 15!
    for b in [5u64, 10, 15] {
        let exact_brute = count_lattice_points_in_box(3, &hs3, b).unwrap();
        let formula = (b + 1) * (b + 2) * (b + 3) / 6;
        assert_eq!(exact_brute, formula);
        assert_eq!(
            eval_ehrhart_poly(&poly, b),
            Rat::from_i64(exact_brute as i64)
        );
    }

    // 2. Exact `ConeDensityReport` for a real delta program `((0, 1) || 2)`:
    //    Two full-dimensional symmetric cones (`x0 > x1` and `x1 > x0`) each of density `1/2`,
    //    total density == `1/1`, and `Never` density for `stop_var = 0` == `1/2`!
    let ops = vec![op(&[0, 1], &[], &[2])];
    let rep = compute_cone_densities(&ops, 3, Some(0)).expect("cone density report");
    assert_eq!(rep.total_density.num, "1");
    assert_eq!(rep.total_density.den, "1");
    let nd = rep.never_stop_density.expect("never density");
    assert_eq!((nd.num.as_str(), nd.den.as_str()), ("1", "2"));
}
