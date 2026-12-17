use std::time::Instant;

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::d0::edge_dd::{compile_edge_dd, resynthesize_edge_dd};
use blind_core::d0::{compile_leaf_matrix, verify_leaf_candidate_exact};
use blind_core::l0::{compute_cone_densities, ExactRatio, Rat};
use blind_core::literal::eval_region_literal;
use blind_ir::{lower_tree, CompactOp};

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

fn sum_leaves(leaves: &[(String, ExactRatio)]) -> Rat {
    leaves
        .iter()
        .fold(Rat::zero(), |acc, (_, r)| acc.add(&ratio_to_rat(r)))
}

fn order_chain_ops(dim: usize) -> (Vec<CompactOp>, usize) {
    let ops = (0..(dim - 1))
        .map(|i| op(&[i as u32, (i + 1) as u32], &[], &[dim as u32]))
        .collect();
    (ops, dim + 1)
}

#[test]
fn wave45_qw1_order_chain_d9_d10_d12_exact_fibonacci_densities() {
    for (dim, exp_leaves, max_ms) in [(9usize, 55usize, 10u128), (10, 89, 10), (12, 233, 50)] {
        let (ops, width) = order_chain_ops(dim);
        let t0 = Instant::now();
        let rep = compute_cone_densities(&ops, width, Some(0))
            .unwrap_or_else(|| panic!("expected ConeDensityReport for order_chain d={dim}"));
        let dt = t0.elapsed();
        assert_eq!(rep.dim, dim);
        assert_eq!(rep.leaf_densities.len(), exp_leaves, "d={dim} leaf count");
        assert!(
            rep.leaf_densities
                .iter()
                .all(|(_, r)| ratio_to_rat(r).is_pos()),
            "every leaf density must be > 0 for d={dim}"
        );
        assert_eq!(sum_leaves(&rep.leaf_densities), Rat::one());
        assert_eq!(ratio_to_rat(&rep.total_density), Rat::one());
        assert_eq!(
            ratio_to_rat(rep.never_stop_density.as_ref().unwrap()),
            rat(1, 2),
            "sv=0 never_stop_density must be 1/2 for d={dim}"
        );
        // Sink variable `dim` is never consumed -> never_stop_density == 1/1.
        let rep_sink = compute_cone_densities(&ops, width, Some(dim)).unwrap();
        assert_eq!(
            ratio_to_rat(rep_sink.never_stop_density.as_ref().unwrap()),
            Rat::one()
        );
        // `stop_var = None` still emits exact total_density = 1/1 with never_stop_density = None.
        let rep_none = compute_cone_densities(&ops, width, None).unwrap();
        assert_eq!(rep_none.leaf_densities.len(), exp_leaves);
        assert_eq!(ratio_to_rat(&rep_none.total_density), Rat::one());
        assert!(rep_none.never_stop_density.is_none());

        if !cfg!(debug_assertions) {
            let ceiling = crate::lean_batch::perf_ceiling_u128(max_ms);
            assert!(
                dt.as_millis() < ceiling,
                "d={dim} order chain took {dt:?} (target < {ceiling} ms)"
            );
        }
    }
}

#[test]
fn wave45_qw1_separable_12d_and_boundary_safety() {
    // 12D separable 6-pair delta: 64 leaves each of volume 1/64, total = 1/1, sv=0 never = 1/2.
    let ops12: Vec<CompactOp> = (0..6)
        .map(|p| op(&[(2 * p) as u32, (2 * p + 1) as u32], &[], &[12]))
        .collect();
    let t0 = Instant::now();
    let rep = compute_cone_densities(&ops12, 13, Some(0)).expect("12D separable");
    let dt = t0.elapsed();
    assert_eq!(rep.dim, 12);
    assert_eq!(rep.leaf_densities.len(), 64);
    for (_, r) in &rep.leaf_densities {
        assert_eq!(ratio_to_rat(r), rat(1, 64));
    }
    assert_eq!(sum_leaves(&rep.leaf_densities), Rat::one());
    assert_eq!(ratio_to_rat(&rep.total_density), Rat::one());
    assert_eq!(
        ratio_to_rat(rep.never_stop_density.as_ref().unwrap()),
        rat(1, 2)
    );
    if !cfg!(debug_assertions) {
        let ceiling = crate::lean_batch::perf_ceiling_u128(5);
        assert!(
            dt.as_millis() < ceiling,
            "12D separable took {dt:?} (target < {ceiling} ms)"
        );
    }

    // Order cycle pruning: 10D disjoint 3-cycles / pairwise comparisons must never emit incomplete total != 1.
    let mut cyc_ops = Vec::new();
    for g in 0..3u32 {
        let b = 3 * g;
        cyc_ops.push(op(&[b, b + 1], &[], &[9]));
        cyc_ops.push(op(&[b + 1, b + 2], &[], &[9]));
        cyc_ops.push(op(&[b + 2, b], &[], &[9]));
    }
    if let Some(r) = compute_cone_densities(&cyc_ops, 10, Some(0)) {
        assert_eq!(ratio_to_rat(&r.total_density), Rat::one());
        assert_eq!(sum_leaves(&r.leaf_densities), Rat::one());
    }

    // d = 13 exceeds MAX_DECOMP_DIM = 12 -> must cleanly return None.
    let (ops13, w13) = order_chain_ops(13);
    assert!(compute_cone_densities(&ops13, w13, Some(0)).is_none());
}

#[test]
fn wave45_qw2_edgedd_resynth_k5_to_k8_parity_and_sparse_verify() {
    let budget = BitBudget::default();
    for k in [5usize, 6, 7, 8] {
        let width = 2 * k + 1;
        let ops: Vec<CompactOp> = (0..k)
            .map(|i| op(&[(2 * i) as u32], &[(2 * i + 1) as u32], &[(2 * k) as u32]))
            .collect();
        let lm = compile_leaf_matrix(&ops, width, 8).expect("v1 leaf matrix");
        assert_eq!(lm.nodes.len(), (1usize << (k + 1)) - 1);

        let t0 = Instant::now();
        let ed = compile_edge_dd(&ops, width, None).expect("edge_dd v2");
        let syn = resynthesize_edge_dd(&ed, None).expect("edge_dd resynth");
        let dt = t0.elapsed();

        assert_eq!(ed.node_count(), k + 1);
        assert_eq!(syn.auxiliaries, 0);
        assert_eq!(syn.ops.len(), k);
        assert!(verify_leaf_candidate_exact(&lm, &syn.ops, syn.width));

        let syn_lm = compile_leaf_matrix(&syn.ops, syn.width, 8).expect("resynth v1 leaf matrix");
        assert_eq!(syn_lm.hash, lm.hash);

        // Verify I/O parity across corner & mixed guard activation masks (respecting `syn.indexmap`).
        let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
        for mask in [0u64, 1, (1u64 << k) - 1, 0b1010_1010 & ((1u64 << k) - 1)] {
            let mut state = vec![Nat::ZERO; width];
            for i in 0..k {
                state[2 * i] = Nat::from_u64((i + 2) as u64);
                state[2 * i + 1] = if ((mask >> i) & 1) != 0 {
                    Nat::from_u64(3)
                } else {
                    Nat::ZERO
                };
            }
            state[2 * k] = Nat::from_u64(7);
            let mut bits = vec![false; width];
            for (v, val) in state.iter().enumerate() {
                bits[v] = !val.is_zero();
            }
            let expected = lm.eval_mask(&bits).mul_vec(&state, &budget).unwrap();
            let mut mapped = vec![Nat::ZERO; syn.width];
            for v in 0..width {
                mapped[syn.indexmap[v] as usize] = state[v].clone();
            }
            let got = eval_region_literal(&ir, &mapped, &Nat::ONE, None, &budget)
                .unwrap()
                .values;
            for v in 0..width {
                assert_eq!(
                    got[syn.indexmap[v] as usize], expected[v],
                    "I/O mismatch at k={k} mask={mask} v={v}"
                );
            }
        }

        if !cfg!(debug_assertions) && k == 8 {
            let ceiling = crate::lean_batch::perf_ceiling_u128(500);
            assert!(
                dt.as_micros() < ceiling,
                "k=8 EdgeDd compile+resynth took {dt:?} (ceiling {ceiling} us)"
            );
        }
    }

    // Verify sparse verify_leaf_candidate_exact catches dirty auxiliaries and wrong matrices.
    let ops2 = vec![op(&[0], &[1], &[2])];
    let lm2 = compile_leaf_matrix(&ops2, 3, 8).unwrap();
    // Valid 1-aux clean candidate: clear aux 3, copy via aux 3 if v1 > 0.
    let clean_aux = vec![
        op(&[3], &[], &[]),
        op(&[0], &[1], &[3]),
        op(&[3], &[], &[2]),
    ];
    assert!(verify_leaf_candidate_exact(&lm2, &clean_aux, 4));
    // Dirty aux candidate (leaves aux 3 non-zero) must be rejected.
    let dirty_aux = vec![op(&[3], &[], &[]), op(&[0], &[1], &[2, 3])];
    assert!(!verify_leaf_candidate_exact(&lm2, &dirty_aux, 4));
}
