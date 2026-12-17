use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::d0::{
    canonical_search_leaf, canonical_search_matrix, canonical_search_signed, parse_leaf_matrix,
    synthesize_matrix, MatrixSynthesis, NatMatrix,
};
use blind_core::literal::eval_region_literal;
use blind_ir::lower_tree;

const BUDGET: usize = 200_000;

fn mat_u64(n: usize, vals: &[u64]) -> NatMatrix {
    NatMatrix::from_dense(n, n, vals.iter().copied().map(Nat::from_u64).collect())
}

fn verify_d0_pid(mat: &NatMatrix, syn: &MatrixSynthesis, inputs: &[&[u64]]) {
    let n = mat.rows;
    assert_eq!(syn.indexmap.len(), n);
    assert_eq!(syn.width, n + syn.auxiliaries);
    let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
    assert_eq!(ir.width, syn.width);
    let budget = BitBudget::default();
    for &inp in inputs {
        let mut st = vec![Nat::ZERO; syn.width];
        for k in 0..n {
            st[syn.indexmap[k] as usize] = Nat::from_u64(inp[k]);
        }
        let res = eval_region_literal(&ir, &st, &Nat::ONE, None, &budget).unwrap();
        let x: Vec<Nat> = inp.iter().copied().map(Nat::from_u64).collect();
        let exp = mat.mul_vec(&x, &budget).unwrap();
        for k in 0..n {
            assert_eq!(res.values[syn.indexmap[k] as usize], exp[k]);
        }
        for (v, val) in res.values.iter().enumerate() {
            if !syn.indexmap.contains(&(v as u32)) {
                assert!(val.is_zero(), "dirty aux slot {v} = {val}");
            }
        }
    }
}

fn verify_signed_pid(n: usize, data: &[i64], syn: &MatrixSynthesis, inputs: &[&[u64]]) {
    assert_eq!(syn.indexmap.len(), n);
    assert_eq!(syn.width, n + syn.auxiliaries);
    let ir = lower_tree(&decode(&syn.pid, &Limits::l0(), None).unwrap()).unwrap();
    assert_eq!(ir.width, syn.width);
    let budget = BitBudget::default();
    for &inp in inputs {
        let mut st = vec![Nat::ZERO; syn.width];
        for k in 0..n {
            st[syn.indexmap[k] as usize] = Nat::from_u64(inp[k]);
        }
        let res = eval_region_literal(&ir, &st, &Nat::ONE, None, &budget).unwrap();
        for r in 0..n {
            let s: i128 = (0..n)
                .map(|c| (data[r * n + c] as i128) * (inp[c] as i128))
                .sum();
            let want = Nat::from_u128(s.max(0) as u128);
            assert_eq!(
                res.values[syn.indexmap[r] as usize], want,
                "signed mismatch at row {r} for input {inp:?}"
            );
        }
        for (v, val) in res.values.iter().enumerate() {
            if !syn.indexmap.contains(&(v as u32)) {
                assert!(val.is_zero(), "dirty signed aux slot {v} = {val}");
            }
        }
    }
}

#[test]
fn canonical_chains_prove_n2_to_n8_and_exact_parity() {
    // Exact ground-truth optimal PIDs from unpruned search on n=2..5 (must match bit-for-bit!)
    let exact_small: &[(u64, u64, usize, usize)] = &[
        (2, 97_270, 3, 2_741),
        (3, 335_901, 3, 11_751),
        (4, 52_401_213, 4, 58_741),
        (5, 104_802_068, 4, 47_270),
    ];
    for &(k, want_pid, want_ops, unpruned_branches) in exact_small {
        let m = mat_u64(1, &[k]);
        let r = canonical_search_matrix(&m, None, BUDGET).unwrap();
        assert!(r.proved, "chain n={k} must be proved");
        assert_eq!(r.synthesis.pid, Nat::from_u64(want_pid));
        assert_eq!(r.synthesis.ops.len(), want_ops);
        assert!(
            r.branches < unpruned_branches / 2,
            "expected >=2x branch reduction on n={k}: {} vs {unpruned_branches}",
            r.branches
        );
        verify_d0_pid(&m, &r.synthesis, &[&[0], &[1], &[7], &[19]]);
    }

    // Previously unproved (200k-capped, 9-11 ops); now all proved optimal in 5 ops!
    for k in [6u64, 7, 8] {
        let m = mat_u64(1, &[k]);
        let t0 = Instant::now();
        let r = canonical_search_matrix(&m, None, BUDGET).unwrap();
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "chain_canonical_{k}: {ms:.2} ms | branches={} | proved={} | ops={} | pid={}",
            r.branches,
            r.proved,
            r.synthesis.ops.len(),
            r.synthesis.pid
        );
        assert!(
            r.proved,
            "chain n={k} should now prove optimal within {BUDGET} branches"
        );
        assert_eq!(
            r.synthesis.ops.len(),
            5,
            "chain n={k} optimal length is 5 ops"
        );
        assert!(r.branches < BUDGET);
        verify_d0_pid(&m, &r.synthesis, &[&[0], &[1], &[5], &[13]]);
    }
}

#[test]
fn canonical_2x2_3x3_optimality_and_exhaustive_binary_parity() {
    type MatCase<'a> = (&'a str, usize, &'a [u64], u64, usize, usize);
    let cases: &[MatCase<'_>] = &[
        ("id_2x2", 2, &[1, 0, 0, 1], 7, 1, 37),
        ("swap_2x2", 2, &[0, 1, 1, 0], 204_377, 3, 12_793),
        ("fib_2x2", 2, &[0, 1, 1, 1], 272_994, 3, 13_926),
        ("fib2_2x2", 2, &[1, 1, 1, 2], 38_272_342, 4, 177_346),
        ("pascal_2x2", 2, &[1, 1, 0, 1], 940, 2, 245),
        (
            "pascal_3x3",
            3,
            &[1, 1, 1, 0, 1, 2, 0, 0, 1],
            113_512_458,
            4,
            178_158,
        ),
        ("zero_2x2", 2, &[0, 0, 0, 0], 14, 2, 3),
        ("add_2x2", 2, &[1, 1, 0, 0], 4, 1, 2),
    ];
    for &(name, n, data, want_pid, want_ops, baseline_b) in cases {
        let m = mat_u64(n, data);
        let r = canonical_search_matrix(&m, None, BUDGET).unwrap();
        assert!(r.proved, "{name} must prove optimal");
        assert_eq!(
            r.synthesis.pid,
            Nat::from_u64(want_pid),
            "{name} PID mismatch"
        );
        assert_eq!(r.synthesis.ops.len(), want_ops, "{name} op count mismatch");
        assert!(
            r.branches <= baseline_b,
            "{name} branches regressed: {} > {baseline_b}",
            r.branches
        );
        if n == 2 {
            verify_d0_pid(&m, &r.synthesis, &[&[0, 0], &[1, 0], &[0, 1], &[3, 5]]);
        } else {
            verify_d0_pid(&m, &r.synthesis, &[&[0, 0, 0], &[1, 2, 3], &[5, 0, 7]]);
        }
    }

    // Exhaustive check over all 16 binary 2x2 matrices
    for mask in 0..16u64 {
        let vals = [mask & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1];
        let m = mat_u64(2, &vals);
        let inc = synthesize_matrix(&m, None).unwrap();
        let r = canonical_search_matrix(&m, None, 25_000).unwrap();
        assert!(r.synthesis.pid <= inc.pid);
        verify_d0_pid(&m, &r.synthesis, &[&[0, 0], &[1, 0], &[0, 1], &[4, 9]]);
    }

    // Guarded LeafMatrix canonical search parity
    let lm = parse_leaf_matrix("lm(width=2) { if v0 ? [[1,0],[0,0]] : [[1,0],[0,1]] }").unwrap();
    let rl = canonical_search_leaf(&lm, None, 50_000).unwrap();
    assert!(rl.proved && rl.synthesis.pid == Nat::from_u64(2) && rl.synthesis.ops.len() == 1);
}

#[test]
fn signed_matrices_exact_parity_and_cyclic_diff_speedup() {
    let probes2: &[&[u64]] = &[
        &[0, 0],
        &[1, 0],
        &[0, 1],
        &[1, 1],
        &[5, 2],
        &[2, 7],
        &[4, 4],
    ];
    let probes3: &[&[u64]] = &[
        &[0, 0, 0],
        &[1, 0, 0],
        &[0, 1, 0],
        &[0, 0, 1],
        &[1, 1, 1],
        &[1, 2, 3],
        &[3, 2, 1],
        &[2, 5, 1],
        &[5, 1, 4],
        &[4, 4, 2],
    ];
    let signed_cases: &[(&str, usize, &[i64])] = &[
        ("signed_abs_diff_2x2", 2, &[1, -1, -1, 1]),
        ("signed_laplacian_2x2", 2, &[2, -1, -1, 2]),
        ("signed_cyclic_diff_3x3", 3, &[1, -1, 0, 0, 1, -1, -1, 0, 1]),
        ("signed_mixed_2x2", 2, &[1, -2, 3, -1]),
        ("signed_laplacian_3x3", 3, &[2, -1, 0, -1, 2, -1, 0, -1, 2]),
        ("signed_stencil_3x3", 3, &[1, -1, 1, -1, 2, -1, 1, -1, 1]),
        ("signed_hadamard_3x3", 3, &[1, 1, 1, 1, -1, 1, 1, 1, -1]),
        ("signed_nonneg_id_2x2", 2, &[1, 0, 0, 1]),
    ];

    for &(name, n, data) in signed_cases {
        let t0 = Instant::now();
        let res = canonical_search_signed(n, data, None, BUDGET).unwrap();
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "{name:24} | {ms:7.2} ms | branches={:7} | proved={:5} | ops={:2} | w={}",
            res.branches,
            res.proved,
            res.synthesis.ops.len(),
            res.synthesis.width
        );
        verify_signed_pid(
            n,
            data,
            &res.synthesis,
            if n == 2 { probes2 } else { probes3 },
        );
        if name == "signed_abs_diff_2x2" {
            assert!(
                res.proved && res.synthesis.pid == Nat::from_u64(2) && res.synthesis.ops.len() == 1
            );
        }
        if name == "signed_cyclic_diff_3x3" {
            #[cfg(not(debug_assertions))]
            {
                let ceiling = crate::lean_batch::perf_ceiling_f64(60.0);
                assert!(
                    ms < ceiling,
                    "signed_cyclic_diff_3x3 regressed: {ms:.2} ms (ceiling {ceiling:.1} ms)"
                );
            }
        }
    }
}
