//! Wave 39 Track B verification suite:
//! - OPT-10: ROBDD guarded-op peeling & compact sub-DAG synthesis (`leaf_ring_5`, `leaf_tri_guard_4`, ...)
//! - OPT-09: Clean `1x1` scalar Euclidean/factorized chain synthesis (`[[65535]]`, `[[12509]]`, BigInt)
//! - OPT-11: Multithreaded Rust batch frontier hunter (`hunt_frontier_batch`) determinism & parity

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::d0::{
    build_scalar_chain_ops, compile_leaf_matrix, parse_leaf_matrix, synthesize_leaf_matrix,
    synthesize_matrix_dag, verify_d0_realization, verify_leaf_candidate_exact, NatMatrix,
};
use blind_core::l0::simd_census::hunt_frontier_batch;
use blind_core::literal::eval_region_literal;
use blind_ir::lower_tree;
use smallvec::SmallVec;

fn row(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn verify_leaf_dirty_aux(tree: &[Node], max_expected_ops: usize, label: &str) {
    let (orig_pid, _) = encode(tree, &Limits::d0()).unwrap();
    let orig_ir = lower_tree(&decode(&orig_pid, &Limits::d0(), None).unwrap()).unwrap();
    let orig_ops = orig_ir.flat_ops().unwrap();
    let lm = compile_leaf_matrix(orig_ops, orig_ir.width, 12).unwrap();
    let syn = synthesize_leaf_matrix(&lm, None).unwrap();

    assert!(
        syn.ops.len() <= max_expected_ops,
        "{label}: expected <= {max_expected_ops} ops, got {} ops ({} aux)",
        syn.ops.len(),
        syn.auxiliaries
    );
    assert!(
        verify_leaf_candidate_exact(&lm, &syn.ops, syn.width),
        "{label}: exact 128-bit LeafMatrixHash verification failed!"
    );

    // Exhaustive mask evaluation with dirty initial aux = 53.
    let syn_ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
    assert_eq!(syn_ir.width, syn.width);
    let n = lm.width;
    let budget = BitBudget::default();
    for mask in 0..(1usize << n) {
        let bits: Vec<bool> = (0..n).map(|k| ((mask >> k) & 1) != 0).collect();
        let x: Vec<Nat> = (0..n)
            .map(|k| {
                if bits[k] {
                    Nat::from_u64(3 + k as u64)
                } else {
                    Nat::ZERO
                }
            })
            .collect();
        let exp = lm.eval_mask(&bits).mul_vec(&x, &budget).unwrap();
        let mut st = vec![Nat::from_u64(53); syn.width];
        for k in 0..n {
            st[syn.indexmap[k] as usize] = x[k].clone();
        }
        let res = eval_region_literal(&syn_ir, &st, &Nat::ONE, None, &budget).unwrap();
        for k in 0..n {
            assert_eq!(
                res.values[syn.indexmap[k] as usize], exp[k],
                "{label}: mask={mask} k={k}"
            );
        }
        for (v, val) in res.values.iter().enumerate() {
            if !syn.indexmap.contains(&(v as u32)) {
                assert!(val.is_zero(), "{label}: dirty aux {v} not cleared");
            }
        }
    }
}

#[test]
fn opt10_leaf_ring_5_and_tri_guard_4_exact_hash_and_compaction() {
    // leaf_ring_5: 4 original ops, 25 ROBDD nodes (was 186 ops / 50 aux -> target <= 32, ideally <= 16)
    let leaf_ring_5 = vec![
        row(&[0], &[1], &[2]),
        row(&[1], &[2], &[3]),
        row(&[2], &[3], &[4]),
        row(&[3], &[4], &[0]),
    ];
    verify_leaf_dirty_aux(&leaf_ring_5, 16, "leaf_ring_5");

    // leaf_tri_guard_4: 3 original ops, 9 ROBDD nodes (was 45 ops / 12 aux -> target <= 15)
    let leaf_tri_guard_4 = vec![
        row(&[0], &[1], &[2]),
        row(&[1], &[2], &[0]),
        row(&[2], &[0, 1], &[3]),
    ];
    verify_leaf_dirty_aux(&leaf_tri_guard_4, 15, "leaf_tri_guard_4");

    // leaf_double_guard_4
    let leaf_double_guard_4 = vec![
        row(&[0], &[1, 2], &[3]),
        row(&[1], &[0], &[2]),
        row(&[2], &[1], &[0, 3]),
    ];
    verify_leaf_dirty_aux(&leaf_double_guard_4, 12, "leaf_double_guard_4");

    // leaf_mux_swap_4 and leaf_branch_3
    let leaf_mux_swap_4 = vec![
        row(&[1], &[0], &[2]),
        row(&[2], &[0], &[1]),
        row(&[3], &[], &[]),
    ];
    verify_leaf_dirty_aux(&leaf_mux_swap_4, 8, "leaf_mux_swap_4");

    let leaf_branch_3 = vec![row(&[0], &[1], &[2]), row(&[2], &[0], &[1])];
    verify_leaf_dirty_aux(&leaf_branch_3, 6, "leaf_branch_3");

    // Non-peelable hand-crafted ROBDD (cswap + doubling)
    let lm_hard = parse_leaf_matrix(
        "lm(width=3) { if v0 ? (if v1 ? [[1,0,0],[0,0,2],[0,1,0]] : [[1,0,0],[0,1,0],[0,0,2]]) : [[1,0,0],[0,1,0],[0,0,1]] }",
    )
    .unwrap();
    let syn_hard = synthesize_leaf_matrix(&lm_hard, None).unwrap();
    let syn_ir = lower_tree(&decode(&syn_hard.pid, &Limits::d0(), None).unwrap()).unwrap();
    let budget = BitBudget::default();
    for mask in 0..8usize {
        let bits = [(mask & 1) != 0, (mask & 2) != 0, (mask & 4) != 0];
        let x: Vec<Nat> = (0..3)
            .map(|k| {
                if bits[k] {
                    Nat::from_u64(2 + k as u64)
                } else {
                    Nat::ZERO
                }
            })
            .collect();
        let exp = lm_hard.eval_mask(&bits).mul_vec(&x, &budget).unwrap();
        let mut st = vec![Nat::from_u64(41); syn_hard.width];
        for k in 0..3 {
            st[syn_hard.indexmap[k] as usize] = x[k].clone();
        }
        let res = eval_region_literal(&syn_ir, &st, &Nat::ONE, None, &budget).unwrap();
        for k in 0..3 {
            assert_eq!(res.values[syn_hard.indexmap[k] as usize], exp[k]);
        }
    }
}

#[test]
fn opt09_scalar_1x1_chains_compact_and_verified() {
    let targets: &[(u64, usize)] = &[
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 3),
        (4, 4),
        (5, 4),
        (6, 5),
        (7, 5),
        (8, 6),
        (15, 8),
        (23, 9),
        (31, 9),
        (47, 10),
        (79, 11),
        (127, 13),
        (191, 13),
        (379, 15),
        (607, 16),
        (1087, 18),
        (1279, 18),
        (2559, 19),
        (4095, 22),
        (12509, 24),
        (25018, 25),
        (65535, 28),
    ];
    let budget = BitBudget::default();
    for &(k, max_ops) in targets {
        let mat = NatMatrix::from_dense(1, 1, vec![Nat::from_u64(k)]);
        let syn = synthesize_matrix_dag(&mat, None).unwrap();
        assert!(
            syn.ops.len() <= max_ops,
            "[[{k}]]: expected <= {max_ops} ops, got {} ops ({} aux)",
            syn.ops.len(),
            syn.auxiliaries
        );
        assert!(verify_d0_realization(&syn.ops, syn.width, &mat));

        let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
        let mut st = vec![Nat::ZERO; syn.width];
        st[syn.indexmap[0] as usize] = Nat::from_u64(7);
        let res = eval_region_literal(&ir, &st, &Nat::ONE, None, &budget).unwrap();
        assert_eq!(res.values[syn.indexmap[0] as usize], Nat::from_u64(7 * k));
        for (v, val) in res.values.iter().enumerate() {
            if v != syn.indexmap[0] as usize {
                assert!(val.is_zero(), "[[{k}]]: aux {v} nonzero");
            }
        }
    }

    // BigInt > u64::MAX scalar check
    let big_k = Nat::from_u128((1u128 << 80) + 12_345);
    let big_mat = NatMatrix::from_dense(1, 1, vec![big_k.clone()]);
    let (big_ops, big_w) = build_scalar_chain_ops(&big_k);
    assert!(verify_d0_realization(&big_ops, big_w, &big_mat));
    let syn_big = synthesize_matrix_dag(&big_mat, None).unwrap();
    assert!(verify_d0_realization(&syn_big.ops, syn_big.width, &big_mat));
}

#[test]
fn opt11_hunt_frontier_batch_deterministic_across_threads() {
    let r1 = hunt_frontier_batch(518_000, 2_000, &[], 500, 1);
    let r4 = hunt_frontier_batch(518_000, 2_000, &[], 500, 4);
    let r8 = hunt_frontier_batch(518_000, 2_000, &[], 500, 8);

    for (tag, other) in [("threads=4", &r4), ("threads=8", &r8)] {
        assert_eq!(r1.start, other.start, "{tag}");
        assert_eq!(r1.count, other.count, "{tag}");
        assert_eq!(r1.class_counts, other.class_counts, "{tag}");
        assert_eq!(r1.frontier_pids, other.frontier_pids, "{tag}");
        assert_eq!(r1.general_l0_pids, other.general_l0_pids, "{tag}");
        assert_eq!(
            r1.parametric_closed_count, other.parametric_closed_count,
            "{tag}"
        );
        assert_eq!(r1.best_steps, other.best_steps, "{tag}");
        assert_eq!(r1.best_pid, other.best_pid, "{tag}");
        assert_eq!(r1.best_probe, other.best_probe, "{tag}");
        assert_eq!(r1.unproven_cryptids, other.unproven_cryptids, "{tag}");
    }
    assert_eq!(r1.count, 2_000);
    assert!(r1.frontier_count > 0);
    assert!(r1.best_pid.is_some());
    assert!(r1.best_steps >= 1);

    // Custom probes (short + long) and count=0 edge case
    let custom = vec![vec![5u64], vec![1, 2, 3, 4, 5, 6, 7, 8]];
    let rc1 = hunt_frontier_batch(518_800, 200, &custom, 300, 1);
    let rc4 = hunt_frontier_batch(518_800, 200, &custom, 300, 4);
    assert_eq!(rc1.frontier_pids, rc4.frontier_pids);
    assert_eq!(rc1.best_steps, rc4.best_steps);
    assert_eq!(rc1.best_pid, rc4.best_pid);
    assert_eq!(rc1.best_probe, rc4.best_probe);
    assert_eq!(rc1.unproven_cryptids, rc4.unproven_cryptids);

    let empty = hunt_frontier_batch(1, 0, &[], 100, 1);
    assert_eq!(empty.count, 0);
    assert!(empty.frontier_pids.is_empty());
    assert!(empty.best_pid.is_none());
}
