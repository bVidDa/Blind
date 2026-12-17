use std::time::Instant;

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    compute_cone_densities, order_polytope_linear_extensions, polytope_unit_cube_volume_exact,
    polytope_volume_and_witness_decomp, ExactRatio, LinearHalfspace, Rat,
};
use blind_core::literal::step_ops_nat;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn rat(n: i64, d: u64) -> Rat {
    Rat::from_parts(SignedInt::from_i64(n), Nat::from_u64(d))
}

fn ratio_to_rat(r: &ExactRatio) -> Rat {
    let n = Nat::from_decimal_str(&r.num).unwrap();
    let d = Nat::from_decimal_str(&r.den).unwrap();
    Rat::from_parts(SignedInt::from_nat(&n), d)
}

fn sum_leaf_densities(leaves: &[(String, ExactRatio)]) -> Rat {
    leaves
        .iter()
        .fold(Rat::zero(), |acc, (_, r)| acc.add(&ratio_to_rat(r)))
}

fn ordered_delta_ops(dim: usize) -> (Vec<CompactOp>, usize) {
    let ops = (0..(dim - 1))
        .map(|i| op(&[i as u32, (i + 1) as u32], &[], &[dim as u32]))
        .collect();
    (ops, dim + 1)
}

fn decode_l0_pruned(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    (ops, ir.width)
}

/// Count `(never_within_horizon, total)` over `{1..=bound}^width` via exact literal execution.
fn brute_non_halting_box(
    ops: &[CompactOp],
    width: usize,
    sv: usize,
    bound: u64,
    horizon: usize,
) -> (u64, u64) {
    let mut pt = vec![1u64; width];
    let (mut non_halt, mut total) = (0u64, 0u64);
    loop {
        total += 1;
        let mut st: Vec<Nat> = pt.iter().copied().map(Nat::from_u64).collect();
        let mut hit_zero = false;
        for _ in 0..horizon {
            if st[sv].is_zero() {
                hit_zero = true;
                break;
            }
            step_ops_nat(ops, &mut st);
        }
        if !hit_zero && !st[sv].is_zero() {
            non_halt += 1;
        }
        let mut axis = width;
        while axis > 0 {
            axis -= 1;
            if pt[axis] < bound {
                pt[axis] += 1;
                break;
            }
            pt[axis] = 1;
            if axis == 0 {
                return (non_halt, total);
            }
        }
    }
}

#[test]
fn wave43_cartesian_factorization_and_order_dp_up_to_d12() {
    // 1. Free-coordinate elimination in d=8: only `x2 >= x5`, other 6 vars free -> volume `1/2`.
    let mut c = vec![0i64; 8];
    c[2] = 1;
    c[5] = -1;
    let (vol_free, wit_free) =
        polytope_volume_and_witness_decomp(8, &[LinearHalfspace { coeffs: c, rhs: 0 }], true)
            .expect("d=8 free elimination");
    assert_eq!(vol_free, rat(1, 2));
    let w = wit_free.expect("interior witness");
    assert!(w.iter().all(|r| r.is_pos() && Rat::one().sub(r).is_pos()));
    assert!(w[2].sub(&w[5]).is_pos());

    // 2. Directed cycle in order polytope -> measure 0 (`0/1`).
    assert_eq!(
        order_polytope_linear_extensions(3, &[(0, 1), (1, 2), (2, 0)]),
        Nat::ZERO
    );
    let cyc_hs = vec![
        LinearHalfspace {
            coeffs: vec![1, -1, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 1, -1],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![-1, 0, 1],
            rhs: 0,
        },
    ];
    assert_eq!(
        polytope_unit_cube_volume_exact(3, &cyc_hs),
        Some(Rat::zero())
    );

    // 3. 4D diamond poset: `x0 >= x1, x0 >= x2, x1 >= x3, x2 >= x3` -> e(P)=2, vol = 2/24 = 1/12.
    assert_eq!(
        order_polytope_linear_extensions(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]),
        Nat::from_u64(2)
    );

    // 4. 10D alternating zigzag fence poset: `x0 >= x1 <= x2 >= ... <= x8 >= x9`.
    //    Euler zigzag number `A_10 = 50521` -> exact vol `50521 / 10! = 50521 / 3628800`.
    let mut fence10 = Vec::new();
    for i in 0..9 {
        let mut coeffs = vec![0i64; 10];
        if i % 2 == 0 {
            coeffs[i] = 1;
            coeffs[i + 1] = -1;
        } else {
            coeffs[i] = -1;
            coeffs[i + 1] = 1;
        }
        fence10.push(LinearHalfspace { coeffs, rhs: 0 });
    }
    let t0 = Instant::now();
    let (vol10, wit10) =
        polytope_volume_and_witness_decomp(10, &fence10, true).expect("d=10 fence");
    let dt10 = t0.elapsed();
    assert_eq!(vol10, rat(50_521, 3_628_800));
    let w10 = wit10.expect("d=10 witness");
    for h in &fence10 {
        let val = h.coeffs.iter().zip(&w10).fold(Rat::zero(), |a, (&ci, xi)| {
            if ci == 0 {
                a
            } else {
                a.add(&Rat::from_i64(ci).mul(xi))
            }
        });
        assert!(
            val.is_pos(),
            "witness must strictly satisfy every fence inequality"
        );
    }
    let ceiling10 = crate::lean_batch::perf_ceiling_u128(50);
    assert!(
        dt10.as_millis() < ceiling10,
        "d=10 order DP took too long: {dt10:?} (ceiling {ceiling10} ms)"
    );

    // 5. 10D separable (5 disjoint pairs) -> exact `1/32` in microseconds.
    let sep10: Vec<LinearHalfspace> = (0..5)
        .map(|p| {
            let mut coeffs = vec![0i64; 10];
            coeffs[2 * p] = 1;
            coeffs[2 * p + 1] = -1;
            LinearHalfspace { coeffs, rhs: 0 }
        })
        .collect();
    let t1 = Instant::now();
    assert_eq!(
        polytope_unit_cube_volume_exact(10, &sep10),
        Some(rat(1, 32))
    );
    assert!(t1.elapsed().as_millis() < crate::lean_batch::perf_ceiling_u128(20));

    // 6. 12D pure chain (`1/12!`) and 12D separable (6 pairs -> `1/64`) + non-zero rhs 1D blocks.
    let chain12: Vec<LinearHalfspace> = (0..11)
        .map(|i| {
            let mut coeffs = vec![0i64; 12];
            coeffs[i] = 1;
            coeffs[i + 1] = -1;
            LinearHalfspace { coeffs, rhs: 0 }
        })
        .collect();
    assert_eq!(
        polytope_unit_cube_volume_exact(12, &chain12),
        Some(rat(1, 479_001_600))
    );

    let sep12: Vec<LinearHalfspace> = (0..6)
        .map(|p| {
            let mut coeffs = vec![0i64; 12];
            coeffs[2 * p] = 1;
            coeffs[2 * p + 1] = -1;
            LinearHalfspace { coeffs, rhs: 0 }
        })
        .collect();
    assert_eq!(
        polytope_unit_cube_volume_exact(12, &sep12),
        Some(rat(1, 64))
    );

    // 2D separable affine box: `2*x0 >= 1` (`[1/2, 1]`) and `-3*x1 >= -2` (`[0, 2/3]`) -> `1/3`.
    let aff2 = vec![
        LinearHalfspace {
            coeffs: vec![2, 0],
            rhs: 1,
        },
        LinearHalfspace {
            coeffs: vec![0, -3],
            rhs: -2,
        },
    ];
    assert_eq!(polytope_unit_cube_volume_exact(2, &aff2), Some(rat(1, 3)));
}

#[test]
fn wave43_dim_frontier_d6_d7_separable_and_ordered_deltas() {
    // 1. `dim_frontier_d6_separable`: `(((0,1),(),(6,)), ((2,3),(),(6,)), ((4,5),(),(6,)))`.
    let sep6_ops = vec![
        op(&[0, 1], &[], &[6]),
        op(&[2, 3], &[], &[6]),
        op(&[4, 5], &[], &[6]),
    ];
    let t0 = Instant::now();
    let rep_sep6 = compute_cone_densities(&sep6_ops, 7, Some(0)).expect("d6 separable report");
    let dt_sep6 = t0.elapsed();
    assert_eq!(rep_sep6.dim, 6);
    assert_eq!(rep_sep6.leaf_densities.len(), 8);
    for (_, r) in &rep_sep6.leaf_densities {
        assert_eq!(ratio_to_rat(r), rat(1, 8));
    }
    assert_eq!(sum_leaf_densities(&rep_sep6.leaf_densities), Rat::one());
    assert_eq!(ratio_to_rat(&rep_sep6.total_density), Rat::one());
    assert_eq!(
        ratio_to_rat(rep_sep6.never_stop_density.as_ref().unwrap()),
        rat(1, 2)
    );
    // Release latency target: < 500 us (allow small headroom in debug builds).
    if !cfg!(debug_assertions) {
        let ceiling = crate::lean_batch::perf_ceiling_u128(5_000);
        assert!(
            dt_sep6.as_micros() < ceiling,
            "d6 separable took {dt_sep6:?} (ceiling {ceiling} us)"
        );
    }

    // 2. `dim_frontier_d6_order`: `_ordered_delta_tree(6)` -> 13 Fibonacci leaves summing to `1/1`.
    let (ops6, w6) = ordered_delta_ops(6);
    let rep6 = compute_cone_densities(&ops6, w6, Some(0)).expect("d6 ordered delta report");
    assert_eq!(rep6.dim, 6);
    assert_eq!(rep6.leaf_densities.len(), 13);
    assert!(rep6
        .leaf_densities
        .iter()
        .all(|(_, r)| ratio_to_rat(r).is_pos()));
    assert_eq!(sum_leaf_densities(&rep6.leaf_densities), Rat::one());
    assert_eq!(ratio_to_rat(&rep6.total_density), Rat::one());
    assert_eq!(
        ratio_to_rat(rep6.never_stop_density.as_ref().unwrap()),
        rat(1, 2)
    );

    // 3. `dim_frontier_d7_order`: `_ordered_delta_tree(7)` -> 21 Fibonacci leaves summing to `1/1`.
    let (ops7, w7) = ordered_delta_ops(7);
    let rep7 = compute_cone_densities(&ops7, w7, Some(0)).expect("d7 ordered delta report");
    assert_eq!(rep7.dim, 7);
    assert_eq!(rep7.leaf_densities.len(), 21);
    assert!(rep7
        .leaf_densities
        .iter()
        .all(|(_, r)| ratio_to_rat(r).is_pos()));
    assert_eq!(sum_leaf_densities(&rep7.leaf_densities), Rat::one());
    assert_eq!(ratio_to_rat(&rep7.total_density), Rat::one());
    assert_eq!(
        ratio_to_rat(rep7.never_stop_density.as_ref().unwrap()),
        rat(1, 2)
    );
}

#[test]
fn wave43_pid_1100_transient_step2_refinement_and_covered_regressions() {
    // 1. PID 1100: `(((0, 1), (), ()), ((2,), (), (0,)))`, sv=0 -> exact `5/6`!
    let (ops1100, w1100) = decode_l0_pruned(1100);
    assert_eq!(w1100, 3);
    let rep = compute_cone_densities(&ops1100, w1100, Some(0)).expect("PID 1100 report");
    assert_eq!(rep.dim, 3);
    assert_eq!(sum_leaf_densities(&rep.leaf_densities), Rat::one());
    assert_eq!(ratio_to_rat(&rep.total_density), Rat::one());
    let nev = ratio_to_rat(rep.never_stop_density.as_ref().unwrap());
    assert_eq!(
        nev,
        rat(5, 6),
        "PID 1100 must refine TransientMatrix from 1/2 to exact 5/6"
    );

    // Cross-check against exact brute lattice counting on `{1..12}^3` (`1728` points):
    // Halts iff `x0 + x2 <= x1` -> count = C(13, 3) = 286, Never = 1728 - 286 = 1442!
    let (box_nev, box_tot) = brute_non_halting_box(&ops1100, w1100, 0, 12, 16);
    assert_eq!((box_nev, box_tot), (1442, 1728));
    // Exact box fraction `1442/1728 = 5/6 + 1/(6*144)` strictly brackets `5/6` from above!
    assert_eq!(rat(1442, 1728).sub(&nev), rat(1, 864));

    // 2. Regression audit on all Challenge 9 covered L0 PIDs: total density identically `1/1`.
    for (pid, exp_dim) in [
        (2u64, 2usize),
        (2761, 3),
        (1988, 3),
        (2402, 3),
        (2960, 3),
        (1016, 4),
        (2630, 5),
        (4250, 5),
    ] {
        let (ops, w) = decode_l0_pruned(pid);
        let r = compute_cone_densities(&ops, w, Some(0))
            .unwrap_or_else(|| panic!("expected ConeDensityReport for PID {pid}"));
        assert_eq!(r.dim, exp_dim, "dim mismatch for PID {pid}");
        assert_eq!(
            sum_leaf_densities(&r.leaf_densities),
            Rat::one(),
            "leaf sum for PID {pid}"
        );
        assert_eq!(
            ratio_to_rat(&r.total_density),
            Rat::one(),
            "total density for PID {pid}"
        );
        let nd = ratio_to_rat(r.never_stop_density.as_ref().unwrap());
        assert!(
            !nd.is_neg() && !nd.sub(&Rat::one()).is_pos(),
            "never_stop in [0,1] for PID {pid}"
        );
    }
}

#[test]
fn wave43_cyclic_feedback_fallback_and_soundness_audit() {
    let cyclic_pids: &[(u64, u64)] = &[
        (518_858, 10),
        (1_223_239, 10),
        (1_741_759, 6),
        (2_548_519, 6),
        (7_354_737, 6),
    ];

    for &(pid, bound) in cyclic_pids {
        let (ops, w) = decode_l0_pruned(pid);
        let rep = compute_cone_densities(&ops, w, Some(0))
            .unwrap_or_else(|| panic!("cyclic fallback must cover PID {pid}"));
        assert!(!rep.leaf_densities.is_empty(), "PID {pid} must emit cones");
        assert!(
            rep.leaf_densities
                .iter()
                .all(|(_, r)| ratio_to_rat(r).is_pos()),
            "every cone volume must be strictly positive for PID {pid}"
        );
        assert_eq!(
            sum_leaf_densities(&rep.leaf_densities),
            Rat::one(),
            "leaf sum for PID {pid}"
        );
        assert_eq!(
            ratio_to_rat(&rep.total_density),
            Rat::one(),
            "total density for PID {pid}"
        );

        // Soundness check: certified `never_stop_density` must NEVER exceed the true non-halting
        // fraction observed on exact lattice grid `{1..=bound}^w` (within O(1/bound) boundary slack).
        let cert_never = ratio_to_rat(rep.never_stop_density.as_ref().unwrap());
        assert!(!cert_never.is_neg() && !cert_never.sub(&Rat::one()).is_pos());
        let (emp_n, emp_tot) = brute_non_halting_box(&ops, w, 0, bound, 128);
        let emp_frac = rat(emp_n as i64, emp_tot);
        let slack = rat(1, bound);
        assert!(
            !cert_never.sub(&emp_frac.add(&slack)).is_pos(),
            "UNSOUND never_stop_density over-claim on PID {pid}: certified={cert_never:?}, emp={emp_n}/{emp_tot}"
        );
    }

    // Specific soundness gate on PID 1223239:
    // Half-cone `{x2 > x1}` (vol 1/2) is parametrically `Never`, whereas `{x1 >= x2}` depends on
    // modular divisibility `(x0 + x2) | (x1 - x2)` for `sv = 2` -> MUST NOT falsely claim `1/1`!
    let (ops122, w122) = decode_l0_pruned(1_223_239);
    for sv in [0usize, 2usize] {
        let rep = compute_cone_densities(&ops122, w122, Some(sv)).expect("PID 1223239 fallback");
        assert_eq!(ratio_to_rat(&rep.total_density), Rat::one());
        assert_eq!(
            ratio_to_rat(rep.never_stop_density.as_ref().unwrap()),
            rat(1, 2),
            "PID 1223239 sv={sv} must certify only the homogeneous 1/2 cone (never over-claim modular cone)"
        );
    }

    // PIDs 1741759 and 2548519 (`sv = 0`) are globally `Never` on all positive states (`1/1`);
    // PIDs 518858 and 7354737 (`sv = 0`) report sound `0/1` without over-claim.
    for (pid, exp_num, exp_den) in [
        (518_858u64, 0i64, 1u64),
        (1_741_759, 1, 1),
        (2_548_519, 1, 1),
        (7_354_737, 0, 1),
    ] {
        let (ops, w) = decode_l0_pruned(pid);
        let rep = compute_cone_densities(&ops, w, Some(0)).unwrap();
        assert_eq!(ratio_to_rat(&rep.total_density), Rat::one());
        assert_eq!(
            ratio_to_rat(rep.never_stop_density.as_ref().unwrap()),
            rat(exp_num, exp_den),
            "unexpected never_stop_density for PID {pid}"
        );
    }
}
