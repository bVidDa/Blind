use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::simplex::{query_sign_simplex_big, split_path_for_simplex};
use crate::{
    cone_interior_point_big, path_is_feasible, query_sign_possibilities, resolve_delta_sign,
    Branch, DeltaSign, PathCone, PathConstraint, ResolveOptions, SignPossibilities,
    DEFAULT_MAX_RAYS,
};

fn simplex_oracle(delta: &[i128], path: &[(&[i128], Branch)]) -> SignPossibilities {
    let (eqs, gts) = split_path_for_simplex(path);
    let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
    query_sign_simplex_big(delta.len(), &eqs, &gts, &db)
}

fn check_all_engines(delta: &[i128], path: &[(&[i128], Branch)]) {
    let oracle = simplex_oracle(delta, path);
    let pcs: Vec<PathConstraint<'_>> = path
        .iter()
        .map(|&(d, b)| PathConstraint::new(d, b))
        .collect();

    let strict_opts = ResolveOptions {
        assume_path_feasible: false,
        max_rays: DEFAULT_MAX_RAYS,
    };
    let got_strict = query_sign_possibilities(delta, &pcs, strict_opts);
    assert_eq!(
        got_strict, oracle,
        "strict stateless mismatch for delta={delta:?}, path={path:?}"
    );

    if !oracle.is_empty() {
        let fast_opts = ResolveOptions::default();
        let got_fast = query_sign_possibilities(delta, &pcs, fast_opts);
        assert_eq!(
            got_fast, oracle,
            "fast stateless mismatch for delta={delta:?}, path={path:?}"
        );
    }

    let cone = PathCone::positive_orthant(delta.len()).intersect_path(&pcs);
    let got_cone = cone.query_sign(delta);
    assert_eq!(
        got_cone, oracle,
        "stateful PathCone mismatch for delta={delta:?}, path={path:?}"
    );

    let cone_low = PathCone::positive_orthant_with_max_rays(delta.len(), 2).intersect_path(&pcs);
    assert_eq!(
        cone_low.query_sign(delta),
        oracle,
        "low-max-rays PathCone mismatch for delta={delta:?}, path={path:?}"
    );
}

#[test]
fn dim2_slope_intervals_and_infeasible_boundaries() {
    check_all_engines(&[3, -1], &[(&[1, -1], Branch::Lt), (&[2, -1], Branch::Lt)]);
    let p = [(&[1i128, -1][..], Branch::Gt), (&[1, -1], Branch::Lt)];
    check_all_engines(&[2, -1], &p);
    assert!(!path_is_feasible(
        2,
        &[
            PathConstraint::new(&[1, -1], Branch::Gt),
            PathConstraint::new(&[1, -1], Branch::Lt)
        ],
        DEFAULT_MAX_RAYS
    ));
    check_all_engines(&[3, -5], &[(&[1, -2], Branch::Gt)]);
    assert_eq!(
        resolve_delta_sign(
            &[3, -5],
            &[PathConstraint::new(&[1, -2], Branch::Gt)],
            ResolveOptions::default()
        ),
        DeltaSign::Forced(Branch::Gt)
    );
    check_all_engines(&[3, -6], &[(&[1, -2], Branch::Eq)]);
    assert_eq!(
        resolve_delta_sign(
            &[3, -6],
            &[PathConstraint::new(&[1, -2], Branch::Eq)],
            ResolveOptions::default()
        ),
        DeltaSign::Forced(Branch::Eq)
    );
}

#[test]
fn dim3_polygon_and_eq_reduction() {
    let p = [(&[1i128, -1, 0][..], Branch::Gt), (&[0, 1, -1], Branch::Gt)];
    check_all_engines(&[1, 0, -1], &p);
    assert_eq!(
        resolve_delta_sign(
            &[1, 0, -1],
            &[
                PathConstraint::new(&[1, -1, 0], Branch::Gt),
                PathConstraint::new(&[0, 1, -1], Branch::Gt)
            ],
            ResolveOptions::default()
        ),
        DeltaSign::Forced(Branch::Gt)
    );
    let cyc = [
        (&[1i128, -1, 0][..], Branch::Gt),
        (&[0, 1, -1], Branch::Gt),
        (&[-1, 0, 1], Branch::Gt),
    ];
    check_all_engines(&[1, -2, 1], &cyc);
    let eqp = [
        (&[1i128, -1, -1][..], Branch::Eq),
        (&[0, 1, -2], Branch::Gt),
    ];
    check_all_engines(&[1, 0, -3], &eqp);
    assert_eq!(
        resolve_delta_sign(
            &[1, 0, -3],
            &[
                PathConstraint::new(&[1, -1, -1], Branch::Eq),
                PathConstraint::new(&[0, 1, -2], Branch::Gt)
            ],
            ResolveOptions::default()
        ),
        DeltaSign::Forced(Branch::Gt)
    );
    check_all_engines(&[1, -1, 0], &[(&[1, 1, 1], Branch::Eq)]);
}

#[test]
fn dim4_and_dim5_dd_and_split_ternary() {
    let p4 = [
        (&[1i128, -1, 0, 0][..], Branch::Gt),
        (&[0, 1, -1, 0], Branch::Gt),
        (&[0, 0, 1, -1], Branch::Gt),
        (&[1, 0, -2, 0], Branch::Lt),
    ];
    check_all_engines(&[1, 0, 0, -1], &p4);
    check_all_engines(&[1, 1, -3, 0], &p4);
    check_all_engines(&[1, -2, 1, 0], &p4);

    let pcs: Vec<PathConstraint<'_>> = p4.iter().map(|&(d, b)| PathConstraint::new(d, b)).collect();
    let base = PathCone::positive_orthant(4).intersect_path(&pcs);
    let cut = [1i128, -2, 1, 0];
    let (c_lt, c_eq, c_gt) = base.split_ternary(&cut);
    let probes: &[[i128; 4]] = &[
        [1, 0, 0, -2],
        [2, -1, -1, 0],
        [1, -1, 1, -1],
        [0, 2, -1, -1],
        [3, -2, -1, 1],
    ];
    for probe in probes {
        assert_eq!(
            c_lt.query_sign(probe),
            base.intersect(&cut, Branch::Lt).query_sign(probe)
        );
        assert_eq!(
            c_eq.query_sign(probe),
            base.intersect(&cut, Branch::Eq).query_sign(probe)
        );
        assert_eq!(
            c_gt.query_sign(probe),
            base.intersect(&cut, Branch::Gt).query_sign(probe)
        );
    }

    let p5 = [
        (&[1i128, -1, -1, 0, 0][..], Branch::Eq),
        (&[0, 0, 1, -1, -1], Branch::Eq),
        (&[0, 1, 0, -2, 0], Branch::Gt),
        (&[0, 0, 0, 1, -1], Branch::Gt),
    ];
    check_all_engines(&[1, 0, 0, 0, -4], &p5);
    check_all_engines(&[1, -1, 0, -1, -1], &p5);
}

#[test]
fn disconnected_components_strict_vs_fast() {
    let bad_path = [
        (&[1i128, -1, 0, 0][..], Branch::Gt),
        (&[1, -1, 0, 0], Branch::Lt),
    ];
    check_all_engines(&[0, 0, 1, -1], &bad_path);
    assert_eq!(
        resolve_delta_sign(
            &[0, 0, 1, -1],
            &[
                PathConstraint::new(&[1, -1, 0, 0], Branch::Gt),
                PathConstraint::new(&[1, -1, 0, 0], Branch::Lt)
            ],
            ResolveOptions {
                assume_path_feasible: false,
                max_rays: DEFAULT_MAX_RAYS
            }
        ),
        DeltaSign::InfeasiblePath
    );
}

#[test]
fn large_i128_overflow_promotes_to_bigint_exact() {
    let big: i128 = 1i128 << 70;
    let d1 = [big, -(big + 1), 0, 0];
    let d2 = [0, big + 3, -big, 0];
    let d3 = [0, 0, big, -(big - 5)];
    let q = [big, 0, 0, -big];
    let p = [
        (&d1[..], Branch::Gt),
        (&d2[..], Branch::Gt),
        (&d3[..], Branch::Gt),
    ];
    check_all_engines(&q, &p);
}

#[test]
fn randomized_differential_parity_against_exact_simplex_dims_2_to_6() {
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for dim in 2..=6 {
        let trials = if dim <= 4 { 120 } else { 50 };
        for _ in 0..trials {
            let path_len = (next_u64() as usize % 6) + 1;
            let mut stored: Vec<(Vec<i128>, Branch)> = Vec::with_capacity(path_len);
            for _ in 0..path_len {
                let mut v = vec![0i128; dim];
                for x in &mut v {
                    let r = (next_u64() % 9) as i128 - 4;
                    *x = r;
                }
                let b = match next_u64() % 10 {
                    0 => Branch::Eq,
                    1..=5 => Branch::Gt,
                    _ => Branch::Lt,
                };
                stored.push((v, b));
            }
            let mut delta = vec![0i128; dim];
            for x in &mut delta {
                *x = (next_u64() % 9) as i128 - 4;
            }
            let refs: Vec<(&[i128], Branch)> =
                stored.iter().map(|(v, b)| (v.as_slice(), *b)).collect();
            check_all_engines(&delta, &refs);
        }
    }
}

#[test]
fn mixed_cone_randomized_parity_against_simplex() {
    use crate::mixed::{
        check_mixed_feasible, classify_mixed_sign, is_mixed_feasible_simplex_big, MixedFeas,
        MixedSign,
    };

    let mut seed: u64 = 0xCAFE_BABE_1234_5678;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for dim in 2..=5 {
        for _ in 0..80 {
            let mut zero_mask = 0u64;
            let mut pos_mask = 0u64;
            for i in 0..dim {
                match next_u64() % 6 {
                    0 => zero_mask |= 1 << i,
                    1 | 2 => pos_mask |= 1 << i,
                    _ => {}
                }
            }
            let n_ineqs = (next_u64() as usize % 5) + 1;
            let mut ineqs_owned: Vec<(Vec<i128>, bool)> = Vec::with_capacity(n_ineqs);
            for _ in 0..n_ineqs {
                let v: Vec<i128> = (0..dim).map(|_| (next_u64() % 7) as i128 - 3).collect();
                let strict = (next_u64() % 3) == 0;
                ineqs_owned.push((v, strict));
            }
            let expr: Vec<i128> = (0..dim).map(|_| (next_u64() % 7) as i128 - 3).collect();
            let refs: Vec<(&[i128], bool)> = ineqs_owned
                .iter()
                .map(|(v, st)| (v.as_slice(), *st))
                .collect();

            let mut ge_ref: Vec<Vec<BigInt>> = Vec::new();
            let mut gt_ref: Vec<Vec<BigInt>> = Vec::new();
            for i in 0..dim {
                if (zero_mask >> i) & 1 != 0 {
                    let mut u = vec![BigInt::zero(); dim];
                    u[i] = BigInt::from(-1);
                    ge_ref.push(u);
                } else if (pos_mask >> i) & 1 != 0 {
                    let mut u = vec![BigInt::zero(); dim];
                    u[i] = BigInt::from(1);
                    gt_ref.push(u);
                }
            }
            for (v, st) in &ineqs_owned {
                let bv: Vec<BigInt> = v.iter().map(|&x| BigInt::from(x)).collect();
                if *st {
                    gt_ref.push(bv);
                } else {
                    ge_ref.push(bv);
                }
            }
            let ref_sat = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_ref);
            let got_feas = check_mixed_feasible(dim, zero_mask, pos_mask, &refs, 256);
            assert_eq!(got_feas == MixedFeas::Sat, ref_sat);

            let got_sign = classify_mixed_sign(dim, zero_mask, pos_mask, &refs, &expr, 256);
            if !ref_sat {
                assert_eq!(got_sign, None);
            } else {
                let eb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(x)).collect();
                let neb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(-x)).collect();
                let mut gt_p = gt_ref.clone();
                gt_p.push(eb.clone());
                let can_pos = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_p);
                let mut gt_n = gt_ref.clone();
                gt_n.push(neb.clone());
                let can_neg = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_n);
                let mut ge_z = ge_ref.clone();
                ge_z.push(eb);
                ge_z.push(neb);
                let can_zero = is_mixed_feasible_simplex_big(dim, &ge_z, &gt_ref);
                let expected = match (can_neg, can_zero, can_pos) {
                    (true, _, true) => MixedSign::Unknown,
                    (false, _, false) => MixedSign::Zero,
                    (false, true, true) => MixedSign::NonNeg,
                    (false, false, true) => MixedSign::Pos,
                    (true, true, false) => MixedSign::NonPos,
                    (true, false, false) => MixedSign::Neg,
                };
                assert_eq!(
                    got_sign,
                    Some(expected),
                    "mixed sign mismatch: dim={dim} zm={zero_mask} pm={pos_mask} ineqs={ineqs_owned:?} expr={expr:?}"
                );
            }
        }
    }
}

#[test]
fn router_linear_image_and_hrep_inclusion() {
    use crate::router::rays_satisfy_hrep;
    let c = PathCone::positive_orthant(2).intersect(&[1, -1], Branch::Gt);
    let m0 = [2i128, 1];
    let m1 = [1i128, 1];
    let img = c.linear_image_rays(&[&m0, &m1]).unwrap();
    assert_eq!(img.len(), 2);
    assert!(rays_satisfy_hrep(
        &img,
        &[(&[1, -1], true), (&[-1, 2], false)]
    ));
    assert!(!rays_satisfy_hrep(&img, &[(&[1, -2], true)]));
}

#[test]
fn interior_point_exact_rays_and_simplex_dims_2_to_10() {
    use crate::arith::dot_big;
    for dim in 2..=10usize {
        let mut rows: Vec<Vec<i128>> = Vec::new();
        for i in 0..(dim - 1) {
            let mut r = vec![0i128; dim];
            r[i] = 1;
            r[i + 1] = -1;
            rows.push(r);
        }
        if dim >= 3 {
            let mut r = vec![0i128; dim];
            r[0] = 1;
            r[1] = -2;
            r[dim - 1] = 1;
            rows.push(r);
        }
        let pcs: Vec<PathConstraint<'_>> = rows
            .iter()
            .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
            .collect();
        let wit = cone_interior_point_big(dim, &pcs, DEFAULT_MAX_RAYS)
            .unwrap_or_else(|| panic!("expected interior witness in dim {dim}"));
        assert_eq!(wit.len(), dim);
        assert!(wit.iter().all(Signed::is_positive));
        for r in &rows {
            let rb: Vec<BigInt> = r.iter().map(|&v| BigInt::from(v)).collect();
            assert!(dot_big(&rb, &wit).is_positive());
        }
    }

    let rows5: Vec<Vec<i128>> = vec![
        vec![1, -1, 0, 0, 0],
        vec![0, 1, -1, 0, 0],
        vec![0, 0, 1, -1, 0],
        vec![0, 0, 0, 1, -1],
        vec![1, -2, 0, 0, 1],
    ];
    let pcs5: Vec<PathConstraint<'_>> = rows5
        .iter()
        .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
        .collect();
    let wit_sx = cone_interior_point_big(5, &pcs5, 2).expect("simplex interior witness");
    assert!(wit_sx.iter().all(Signed::is_positive));
    for r in &rows5 {
        let rb: Vec<BigInt> = r.iter().map(|&v| BigInt::from(v)).collect();
        assert!(dot_big(&rb, &wit_sx).is_positive());
    }

    let bad_rows = [vec![1i128, -1, 0], vec![0, 1, -1], vec![-1, 0, 1]];
    let bad_pcs: Vec<PathConstraint<'_>> = bad_rows
        .iter()
        .map(|r| PathConstraint::new(r.as_slice(), Branch::Gt))
        .collect();
    assert!(cone_interior_point_big(3, &bad_pcs, DEFAULT_MAX_RAYS).is_none());
}

fn simplex_mixed_sign_oracle(
    dim: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(Vec<i128>, bool)],
    expr: &[i128],
) -> Option<crate::mixed::MixedSign> {
    use crate::mixed::{is_mixed_feasible_simplex_big, MixedSign};
    if (zero_mask & pos_mask) != 0 {
        return None;
    }
    let mut ge_ref: Vec<Vec<BigInt>> = Vec::new();
    let mut gt_ref: Vec<Vec<BigInt>> = Vec::new();
    for i in 0..dim {
        if (zero_mask >> i) & 1 != 0 {
            let mut u = vec![BigInt::zero(); dim];
            u[i] = BigInt::from(-1);
            ge_ref.push(u);
        } else if (pos_mask >> i) & 1 != 0 {
            let mut u = vec![BigInt::zero(); dim];
            u[i] = BigInt::from(1);
            gt_ref.push(u);
        }
    }
    for (v, st) in ineqs {
        let bv: Vec<BigInt> = v.iter().map(|&x| BigInt::from(x)).collect();
        if *st {
            gt_ref.push(bv);
        } else {
            ge_ref.push(bv);
        }
    }
    if !is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_ref) {
        return None;
    }
    let eb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(x)).collect();
    let neb: Vec<BigInt> = expr.iter().map(|&x| BigInt::from(-x)).collect();
    let mut gt_p = gt_ref.clone();
    gt_p.push(eb.clone());
    let can_pos = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_p);
    let mut gt_n = gt_ref.clone();
    gt_n.push(neb.clone());
    let can_neg = is_mixed_feasible_simplex_big(dim, &ge_ref, &gt_n);
    let mut ge_z = ge_ref.clone();
    ge_z.push(eb);
    ge_z.push(neb);
    let can_zero = is_mixed_feasible_simplex_big(dim, &ge_z, &gt_ref);
    Some(match (can_neg, can_zero, can_pos) {
        (true, _, true) => MixedSign::Unknown,
        (false, _, false) => MixedSign::Zero,
        (false, true, true) => MixedSign::NonNeg,
        (false, false, true) => MixedSign::Pos,
        (true, true, false) => MixedSign::NonPos,
        (true, false, false) => MixedSign::Neg,
    })
}

#[test]
fn mixed_cone_1000_differential_fuzz_against_simplex() {
    use crate::mixed::{check_mixed_feasible, classify_mixed_sign, MixedCone, MixedFeas};

    let mut seed: u64 = 0x517C_C1B7_2722_0A95;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut total = 0usize;
    let dims = [
        (1usize, 80usize),
        (2, 220),
        (3, 240),
        (4, 220),
        (5, 160),
        (6, 100),
    ];
    for (dim, trials) in dims {
        for trial in 0..trials {
            total += 1;
            let mut zero_mask = 0u64;
            let mut pos_mask = 0u64;
            for i in 0..dim {
                match next_u64() % 6 {
                    0 => zero_mask |= 1 << i,
                    1 | 2 => pos_mask |= 1 << i,
                    _ => {}
                }
            }
            let n_ineqs = (next_u64() as usize % 5) + 1;
            let mut ineqs_owned: Vec<(Vec<i128>, bool)> = Vec::with_capacity(n_ineqs + 2);
            for _ in 0..n_ineqs {
                let mut v = vec![0i128; dim];
                for x in &mut v {
                    // Sparse-biased so connected components are exercised too!
                    if (next_u64() % 3) == 0 && dim >= 4 {
                        *x = 0;
                    } else {
                        *x = (next_u64() % 7) as i128 - 3;
                    }
                }
                let strict = (next_u64() % 3) == 0;
                ineqs_owned.push((v, strict));
            }
            // Inject explicit paired equality `h >= 0` & `-h >= 0` on 1/4 of trials.
            if trial % 4 == 0 && dim >= 2 {
                let eq: Vec<i128> = (0..dim).map(|_| (next_u64() % 5) as i128 - 2).collect();
                let neq: Vec<i128> = eq.iter().map(|&c| -c).collect();
                ineqs_owned.push((eq, false));
                ineqs_owned.push((neq, false));
            }
            let expr: Vec<i128> = (0..dim).map(|_| (next_u64() % 7) as i128 - 3).collect();
            let refs: Vec<(&[i128], bool)> = ineqs_owned
                .iter()
                .map(|(v, st)| (v.as_slice(), *st))
                .collect();

            let oracle = simplex_mixed_sign_oracle(dim, zero_mask, pos_mask, &ineqs_owned, &expr);
            let got_feas = check_mixed_feasible(dim, zero_mask, pos_mask, &refs, DEFAULT_MAX_RAYS);
            assert_eq!(
                got_feas == MixedFeas::Sat,
                oracle.is_some(),
                "stateless feas mismatch dim={dim} trial={trial}"
            );
            let got_stateless =
                classify_mixed_sign(dim, zero_mask, pos_mask, &refs, &expr, DEFAULT_MAX_RAYS);
            assert_eq!(
                got_stateless, oracle,
                "stateless sign mismatch dim={dim} trial={trial}"
            );

            // Incremental MixedCone (standard max_rays and low max_rays forcing Simplex fallback)
            for max_r in [DEFAULT_MAX_RAYS, 3usize] {
                let mut mc =
                    MixedCone::nonneg_orthant_with_max_rays(dim, zero_mask, pos_mask, max_r);
                for (v, st) in &ineqs_owned {
                    mc.cut_in_place(v, *st);
                }
                assert_eq!(
                    mc.is_feasible(),
                    oracle.is_some(),
                    "MixedCone(max_r={max_r}) feas mismatch dim={dim} trial={trial}"
                );
                if let Some(exp) = oracle {
                    assert_eq!(
                        mc.classify_sign(&expr),
                        exp,
                        "MixedCone(max_r={max_r}) sign mismatch dim={dim} trial={trial}"
                    );
                }
            }
        }
    }
    assert!(total >= 1_000);
}

#[test]
fn mixed_cone_linear_image_closed_1000_differential_fuzz() {
    use crate::mixed::{MixedCone, MixedSign};

    let mut seed: u64 = 0xD1B5_4A32_D192_ED03;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut checked = 0usize;
    let mut feasible_true = 0usize;
    let mut feasible_false = 0usize;

    for dim in 1..=5usize {
        for trial in 0..220usize {
            let mut zm = 0u64;
            let mut pm = 0u64;
            for i in 0..dim {
                match next_u64() % 6 {
                    0 => zm |= 1 << i,
                    1 | 2 => pm |= 1 << i,
                    _ => {}
                }
            }
            let n_src = (next_u64() as usize % 4) + 1;
            let mut src_ineqs: Vec<(Vec<i128>, bool)> = Vec::with_capacity(n_src);
            let mut mc = MixedCone::nonneg_orthant(dim, zm, pm);
            for _ in 0..n_src {
                let v: Vec<i128> = (0..dim).map(|_| (next_u64() % 5) as i128 - 2).collect();
                let st = (next_u64() % 3) == 0;
                if mc.with_cut(&v, st).is_some() {
                    mc.cut_in_place(&v, st);
                    src_ineqs.push((v, st));
                }
            }
            if !mc.is_feasible() {
                continue;
            }
            checked += 1;

            // Random linear map M (dim x dim), mostly non-negative (like L0 pass maps)
            // with occasional negative entries to stress non-negativity checks.
            let mut mat: Vec<Vec<i128>> = Vec::with_capacity(dim);
            for _ in 0..dim {
                let row: Vec<i128> = (0..dim)
                    .map(|_| {
                        if trial % 8 == 0 {
                            (next_u64() % 5) as i128 - 1
                        } else {
                            (next_u64() % 4) as i128
                        }
                    })
                    .collect();
                mat.push(row);
            }
            let mat_refs: Vec<&[i128]> = mat.iter().map(Vec::as_slice).collect();

            let mut tzm = 0u64;
            let mut tpm = 0u64;
            for i in 0..dim {
                match next_u64() % 6 {
                    0 => tzm |= 1 << i,
                    1 | 2 => tpm |= 1 << i,
                    _ => {}
                }
            }
            let n_tgt = next_u64() as usize % 3;
            let mut tgt_ineqs: Vec<(Vec<i128>, bool)> = Vec::with_capacity(n_tgt);
            for _ in 0..n_tgt {
                let u: Vec<i128> = (0..dim).map(|_| (next_u64() % 5) as i128 - 2).collect();
                let st = (next_u64() % 2) == 0;
                tgt_ineqs.push((u, st));
            }
            let tgt_refs: Vec<(&[i128], bool)> = tgt_ineqs
                .iter()
                .map(|(u, st)| (u.as_slice(), *st))
                .collect();

            let got = mc
                .linear_image_satisfies_hrep_closed(&mat_refs, tzm, tpm, &tgt_refs)
                .expect("V-rep inclusion must succeed for small dim");

            // Exact independent H-rep oracle via Bland Simplex on composed forms u^T M!
            let mut expected = (tzm & tpm) == 0;
            if expected {
                for (t, row) in mat.iter().enumerate() {
                    let sig = simplex_mixed_sign_oracle(dim, zm, pm, &src_ineqs, row).unwrap();
                    if (tzm >> t) & 1 != 0 {
                        if sig != MixedSign::Zero {
                            expected = false;
                            break;
                        }
                    } else if (tpm >> t) & 1 != 0 {
                        if sig != MixedSign::Pos {
                            expected = false;
                            break;
                        }
                    } else if !matches!(sig, MixedSign::Zero | MixedSign::NonNeg | MixedSign::Pos) {
                        expected = false;
                        break;
                    }
                }
            }
            if expected {
                for (u, st) in &tgt_ineqs {
                    let mut composed = vec![0i128; dim];
                    for (t, &ut) in u.iter().enumerate() {
                        for j in 0..dim {
                            composed[j] += ut * mat[t][j];
                        }
                    }
                    let sig =
                        simplex_mixed_sign_oracle(dim, zm, pm, &src_ineqs, &composed).unwrap();
                    let ok = if *st {
                        sig == MixedSign::Pos
                    } else {
                        matches!(sig, MixedSign::Zero | MixedSign::NonNeg | MixedSign::Pos)
                    };
                    if !ok {
                        expected = false;
                        break;
                    }
                }
            }

            assert_eq!(
                got, expected,
                "linear_image_satisfies_hrep_closed mismatch dim={dim} trial={trial}\n\
                 zm={zm} pm={pm} src={src_ineqs:?}\nmat={mat:?}\ntzm={tzm} tpm={tpm} tgt={tgt_ineqs:?}"
            );
            if expected {
                feasible_true += 1;
            } else {
                feasible_false += 1;
            }
        }
    }
    assert!(
        checked >= 1_000,
        "expected >=1000 feasible cones, got {checked}"
    );
    assert!(feasible_true > 0 && feasible_false > 0);
}

#[test]
fn router_canonical_extreme_rays_differential_fuzz() {
    use crate::arith::normalize_big_vec;
    use crate::router::{canonical_extreme_rays_i128, in_conic_hull_big};

    let mut seed: u64 = 0xA5A5_5A5A_F00D_CAFE;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for dim in 2..=6usize {
        for trial in 0..40usize {
            let n = (next_u64() as usize % 10) + 3;
            let allow_neg = trial % 5 == 0;
            let mut raw: Vec<Vec<i128>> = Vec::with_capacity(n);
            for _ in 0..n {
                let r: Vec<i128> = (0..dim)
                    .map(|_| {
                        if allow_neg {
                            (next_u64() % 7) as i128 - 2
                        } else {
                            (next_u64() % 5) as i128
                        }
                    })
                    .collect();
                raw.push(r);
            }
            // Add an explicit conic combination so pruning actually drops redundant rays!
            if raw.len() >= 2 {
                let comb: Vec<i128> = (0..dim).map(|c| raw[0][c] + 2 * raw[1][c]).collect();
                raw.push(comb);
            }

            let fast: Vec<Vec<BigInt>> = canonical_extreme_rays_i128(raw.clone())
                .into_iter()
                .map(|r| r.into_iter().map(BigInt::from).collect())
                .collect();

            // Pure BigInt Simplex reference.
            let mut ref_norm: Vec<Vec<BigInt>> = Vec::new();
            for r in &raw {
                let mut b: Vec<BigInt> = r.iter().map(|&v| BigInt::from(v)).collect();
                if b.iter().all(BigInt::is_zero) {
                    continue;
                }
                normalize_big_vec(&mut b);
                ref_norm.push(b);
            }
            ref_norm.sort();
            ref_norm.dedup();
            let mut idx = 0usize;
            while idx < ref_norm.len() {
                let cand = ref_norm[idx].clone();
                let others: Vec<Vec<BigInt>> = ref_norm
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != idx)
                    .map(|(_, r)| r.clone())
                    .collect();
                if in_conic_hull_big(&others, &cand) {
                    ref_norm.remove(idx);
                } else {
                    idx += 1;
                }
            }
            ref_norm.sort();
            assert_eq!(
                fast, ref_norm,
                "canonical_extreme_rays_i128 mismatch dim={dim} trial={trial}"
            );
        }
    }
}

#[test]
fn wave61_performance_benchmarks() {
    use std::hint::black_box;
    use std::time::Instant;

    use crate::mixed::{classify_mixed_sign_default, MixedCone};

    // 1) dim == 2 mixed slope interval speed (< 20 ns target in release)
    let ineqs2: &[(&[i128], bool)] = &[(&[1, -2], false), (&[-3, 1], false), (&[2, -1], true)];
    let expr2: &[i128] = &[3, -2];
    let n2 = 50_000usize;
    let t0 = Instant::now();
    for _ in 0..n2 {
        let s = classify_mixed_sign_default(2, 0, 0b11, black_box(ineqs2), black_box(expr2));
        black_box(s);
    }
    let dim2_ns = t0.elapsed().as_nanos() as u64 / n2 as u64;

    // 2) PathCone(d=5, ~13 rays) linear_image speed (< 30 us target in release)
    let cuts5: &[[i128; 5]] = &[
        [1, -1, 0, 0, 0],
        [0, 1, -1, 0, 0],
        [0, 0, 1, -1, 0],
        [1, 0, -2, 1, 0],
        [0, 1, 0, -2, 1],
        [1, -2, 1, 0, 1],
    ];
    let mut pc5 = PathCone::positive_orthant(5);
    let mut mc5 = MixedCone::nonneg_orthant(5, 0, 0b11111);
    for c in cuts5 {
        pc5.intersect_in_place(c, Branch::Gt);
        mc5.cut_in_place(c, true);
    }
    let n_rays5 = pc5.num_rays().unwrap();
    let m0 = [1i128, 1, 0, 0, 0];
    let m1 = [0i128, 1, 1, 0, 0];
    let m2 = [0i128, 0, 1, 1, 0];
    let m3 = [0i128, 0, 0, 1, 1];
    let m4 = [1i128, 0, 0, 0, 1];
    let mat5: &[&[i128]] = &[&m0, &m1, &m2, &m3, &m4];

    let n_img = 500usize;
    let t1 = Instant::now();
    for _ in 0..n_img {
        let img = pc5.linear_image_rays(black_box(mat5));
        black_box(img);
    }
    let lin_img_us = t1.elapsed().as_nanos() as u64 / (n_img as u64 * 1000);
    let lin_img_ns = t1.elapsed().as_nanos() as u64 / n_img as u64;

    // 2b) Rank-deficient linear_image on d=5, 13 rays (exercises fraction-free i128 Simplex!)
    let p0 = [1i128, 1, 0, 0, 0];
    let p1 = [0i128, 1, 1, 0, 0];
    let p2 = [0i128, 0, 1, 1, 0];
    let p3 = [1i128, 0, 1, 0, 1];
    let mat_proj: &[&[i128]] = &[&p0, &p1, &p2, &p3];
    let n_proj = 200usize;
    let t1b = Instant::now();
    for _ in 0..n_proj {
        let img = pc5.linear_image_rays(black_box(mat_proj));
        black_box(img);
    }
    let proj_img_us = t1b.elapsed().as_micros() as u64 / n_proj as u64;

    // 3) MixedCone(d=5, ~13 rays).linear_image_satisfies_hrep_closed (< 15 us target)
    let tgt_ineqs: &[(&[i128], bool)] = &[
        (&[1, -1, 0, 0, 0], false),
        (&[0, 1, -1, 0, 0], false),
        (&[1, 0, 0, 0, 0], true),
    ];
    let n_sat = 2_000usize;
    let t2 = Instant::now();
    for _ in 0..n_sat {
        let ok = mc5.linear_image_satisfies_hrep_closed(
            black_box(mat5),
            0,
            0b11111,
            black_box(tgt_ineqs),
        );
        black_box(ok);
    }
    let lin_sat_ns = t2.elapsed().as_nanos() as u64 / n_sat as u64;

    eprintln!(
        "wave61 bench: dim2_mixed={dim2_ns}ns | d5_rays={n_rays5} | linear_image_fullrank={lin_img_ns}ns ({lin_img_us}us) | linear_image_rankdef={proj_img_us}us | linear_image_satisfies_closed={lin_sat_ns}ns"
    );
    if !cfg!(debug_assertions) {
        let s = if std::env::var_os("BLIND_STRICT_PERF").is_some() {
            1
        } else {
            10
        };
        assert!(
            lin_img_us < 30 * s,
            "full-rank linear_image: {lin_img_us} us"
        );
        assert!(
            proj_img_us < 60 * s,
            "rank-def linear_image: {proj_img_us} us"
        );
        assert!(
            lin_sat_ns < 15_000 * s,
            "linear_image_satisfies: {lin_sat_ns} ns"
        );
    }
}

#[test]
fn wave67_path_cone_stack_first_perf_and_promotions() {
    use std::hint::black_box;
    use std::time::Instant;

    let c4_raw: [([i128; 4], Branch); 4] = [
        ([1, -1, 0, 0], Branch::Gt),
        ([0, 1, -1, 0], Branch::Gt),
        ([0, 0, 1, -1], Branch::Gt),
        ([1, 0, -2, 0], Branch::Lt),
    ];
    let c4: Vec<PathConstraint<'_>> = c4_raw
        .iter()
        .map(|(d, b)| PathConstraint::new(d.as_slice(), *b))
        .collect();
    let cut = [1i128, -2, 1, 0];

    let iters = 10_000u64;
    let t0 = Instant::now();
    for _ in 0..iters {
        let base = PathCone::positive_orthant(4).intersect_path(black_box(&c4));
        let res = base.split_ternary(black_box(&cut));
        black_box(res);
    }
    let ns_per_call = t0.elapsed().as_nanos() / (iters as u128);
    eprintln!("[wave67_cone] 4D intersect_path + split_ternary = {ns_per_call} ns/call");

    // 1. Overflow promotion during split_ternary (DdI128 -> DdBig) must match Simplex oracle.
    let big: i128 = 1i128 << 70;
    let d1 = [big, -(big + 1), 0, 0];
    let d2 = [0, big + 3, -big, 0];
    let d3 = [0, 0, big, -(big - 5)];
    let p_ov = [
        PathConstraint::new(&d1, Branch::Gt),
        PathConstraint::new(&d2, Branch::Gt),
        PathConstraint::new(&d3, Branch::Gt),
    ];
    let base_ov = PathCone::positive_orthant(4).intersect_path(&p_ov);
    let split_cut = [big, -big - 7, 3, -2];
    let (ov_lt, ov_eq, ov_gt) = base_ov.split_ternary(&split_cut);
    let probe = [big, 0, 0, -big];
    assert_eq!(
        ov_lt.query_sign(&probe),
        base_ov.intersect(&split_cut, Branch::Lt).query_sign(&probe)
    );
    assert_eq!(
        ov_eq.query_sign(&probe),
        base_ov.intersect(&split_cut, Branch::Eq).query_sign(&probe)
    );
    assert_eq!(
        ov_gt.query_sign(&probe),
        base_ov.intersect(&split_cut, Branch::Gt).query_sign(&probe)
    );

    // 2. RayLimitExceeded promotion to Simplex during intersect_path and split_ternary.
    let low_base = PathCone::positive_orthant_with_max_rays(4, 3).intersect_path(&c4);
    let (l_lt, l_eq, l_gt) = low_base.split_ternary(&cut);
    let hi_base = PathCone::positive_orthant(4).intersect_path(&c4);
    let (h_lt, h_eq, h_gt) = hi_base.split_ternary(&cut);
    for p in [
        [1, 0, 0, -2],
        [2, -1, -1, 0],
        [1, -1, 1, -1],
        [3, -2, -1, 1],
    ] {
        assert_eq!(l_lt.query_sign(&p), h_lt.query_sign(&p));
        assert_eq!(l_eq.query_sign(&p), h_eq.query_sign(&p));
        assert_eq!(l_gt.query_sign(&p), h_gt.query_sign(&p));
    }
    assert!(low_base.interior_point_big().is_some());

    // 3. Multi-word ZeroSet (> 64 hyperplanes) in DdConeI128 must remain 100% exact.
    let mut cone = PathCone::positive_orthant(4);
    for k in 1i128..=70 {
        // x0 + k*x1 - x2 > 0 (weak redundant/tightening cuts that push num_hyperplanes > 64)
        cone.intersect_in_place(&[k + 1, k, -1, 0], Branch::Gt);
    }
    assert!(!cone.is_empty());
    let (w_lt, w_eq, w_gt) = cone.split_ternary(&[1, -1, 0, 0]);
    assert!(!w_lt.is_empty() && !w_eq.is_empty() && !w_gt.is_empty());
    assert!(w_eq.interior_point_big().is_some());
}
