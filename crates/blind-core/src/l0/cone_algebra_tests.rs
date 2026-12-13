use super::*;

fn expr(k: usize, coeffs: &[i64]) -> LinExpr {
    let mut c = [0i64; MAX_CORE_VARS];
    for (i, &v) in coeffs.iter().enumerate().take(k) {
        c[i] = v;
    }
    LinExpr { c }
}

#[test]
fn blind_cone_handles_over_12_ineqs_and_large_i64_coeffs() {
    let k = 4;
    let mut cone = Cone::from_masks(k, 0, 0b1111);
    let big: i64 = 1_000_000_000_000;
    let ineqs: Vec<(Vec<i64>, bool)> = vec![
        (vec![big, -big + 1, 0, 0], true),
        (vec![0, big, -big + 1, 0], true),
        (vec![0, 0, big, -big + 1], true),
        (vec![2, -1, 0, 0], false),
        (vec![0, 2, -1, 0], false),
        (vec![0, 0, 2, -1], false),
        (vec![3, -1, -1, 0], false),
        (vec![0, 3, -1, -1], false),
        (vec![4, -1, -1, -1], false),
        (vec![5, -2, -1, -1], false),
        (vec![6, -1, -2, -1], false),
        (vec![7, -1, -1, -2], false),
        (vec![10, -1, -1, -1], true),
        (vec![1, 1, -1, 0], true),
        (vec![1, 0, 1, -1], true),
        (vec![1, -1, 1, -1], false),
    ];
    for (coeffs, strict) in &ineqs {
        cone.ineqs.push((expr(k, coeffs), *strict));
    }
    assert!(cone.ineqs.len() > 12, "expected >12 stored inequalities");
    assert_eq!(cone.is_feasible(), Feas::Sat);
    assert_eq!(cone.classify_sign(&expr(k, &[1, 1, 1, 1])), Sign::Pos);
    assert_eq!(cone.classify_sign(&expr(k, &[-1, -1, 0, 0])), Sign::Neg);

    let mut unsat = cone.clone();
    unsat.ineqs.push((expr(k, &[-1, 0, 0, 0]), false));
    assert_eq!(unsat.is_feasible(), Feas::Unsat);
}

#[test]
fn blind_cone_exact_zero_face_vs_strict_sign() {
    let k = 2;
    let mut cone = Cone::from_masks(k, 0, 0b11);
    cone.ineqs.push((expr(k, &[1, -1]), false));
    assert_eq!(cone.is_feasible(), Feas::Sat);
    assert_eq!(cone.classify_sign(&expr(k, &[1, -1])), Sign::NonNeg);
    assert_eq!(cone.classify_sign(&expr(k, &[-1, 1])), Sign::NonPos);
    assert_eq!(cone.classify_sign(&expr(k, &[2, -1])), Sign::Pos);

    cone.ineqs.push((expr(k, &[1, -1]), true));
    assert_eq!(cone.classify_sign(&expr(k, &[1, -1])), Sign::Pos);
}
