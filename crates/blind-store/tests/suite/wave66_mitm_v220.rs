use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::Pool;
use blind_ir::{lower_tree, CompactOp};
use blind_store::{
    inverse_search_primes, inverse_search_primes_batch, inverse_search_primes_partial,
    inverse_search_primes_partial_batch, PartialIoPair, PrimeAtlas,
};
use smallvec::{smallvec, SmallVec};

fn eval_pid_1step(pool: &mut Pool, pid: &Nat, input: &[u64]) -> Vec<u64> {
    let ir = pool.analyze(pid, &Limits::l0(), None).unwrap();
    let nat_in: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool.evaluate(&ir, &nat_in, &Nat::ONE, None).unwrap();
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn eval_pid_ksteps(pool: &mut Pool, pid: &Nat, input: &[u64], k: u64) -> Vec<u64> {
    let ir = pool.analyze(pid, &Limits::l0(), None).unwrap();
    let nat_in: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool
        .evaluate(&ir, &nat_in, &Nat::from_u64(k), None)
        .unwrap();
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn decode_ops_l0(pid: u128) -> Vec<CompactOp> {
    let nodes = decode(&Nat::from_u128(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    ir.flat_ops().unwrap().to_vec()
}

fn encode_ops_l0(ops: &[CompactOp]) -> Nat {
    let nodes: Vec<Node> = ops
        .iter()
        .map(|op| {
            Node::Ordinary(Row::new(
                SmallVec::from_slice(op.src_slice()),
                SmallVec::from_slice(op.guard_slice()),
                SmallVec::from_slice(op.target_slice()),
            ))
        })
        .collect();
    let (pid, order) = encode(&nodes, &Limits::l0()).unwrap();
    assert!(order.iter().enumerate().all(|(i, &v)| v as usize == i));
    pid
}

fn verify_partial_pid(pid_str: &str, pairs: &[(Vec<u64>, Vec<Option<u64>>)]) {
    let pid = Nat::from_decimal_str(pid_str).expect("valid decimal PID");
    let mut pool = Pool::default();
    let ir = pool.analyze(&pid, &Limits::l0(), None).unwrap();
    for (inp, exp) in pairs {
        assert!(
            ir.width <= inp.len(),
            "width {} > inp {}",
            ir.width,
            inp.len()
        );
        for (i, &opt) in exp.iter().enumerate().skip(ir.width) {
            if let Some(want) = opt {
                assert_eq!(
                    inp[i], want,
                    "trailing passive coord {i} mismatch on PID {pid_str}"
                );
            }
        }
        let got = eval_pid_1step(&mut pool, &pid, &inp[..ir.width]);
        for (i, (&g, &opt)) in got.iter().zip(exp[..ir.width].iter()).enumerate() {
            if let Some(want) = opt {
                assert_eq!(
                    g, want,
                    "literal eval mismatch on PID {pid_str} coord {i} for inp {inp:?}"
                );
            }
        }
    }
}

fn mask_coord(
    pairs: &[(Vec<u64>, Vec<u64>)],
    hidden_coord: usize,
) -> Vec<(Vec<u64>, Vec<Option<u64>>)> {
    pairs
        .iter()
        .map(|(inp, out)| {
            let masked: Vec<Option<u64>> = out
                .iter()
                .enumerate()
                .map(|(i, &v)| if i == hidden_coord { None } else { Some(v) })
                .collect();
            (inp.clone(), masked)
        })
        .collect()
}

#[test]
fn wave66_build_range_for_inverse_parity_and_speedup() {
    let t_full = Instant::now();
    let full = PrimeAtlas::build_range(1, 10_000, "l0");
    let full_ms = t_full.elapsed().as_millis();

    let t_lite = Instant::now();
    let lite = PrimeAtlas::build_range_for_inverse(1, 10_000, "l0");
    let lite_ms = t_lite.elapsed().as_millis();

    eprintln!(
        "[wave66] PrimeAtlas [1..=10000]: build_range={}ms vs build_range_for_inverse={}ms ({} primes)",
        full_ms,
        lite_ms,
        lite.len()
    );

    assert_eq!(lite.len(), full.len());
    assert_eq!(lite.len(), 176);
    assert_eq!(lite.scanned_pids(), full.scanned_pids());
    assert_eq!(lite.limits_kind(), full.limits_kind());

    for (fe, le) in full.entries().iter().zip(lite.entries().iter()) {
        assert_eq!(le.pid, fe.pid);
        assert_eq!(le.width, fe.width);
        assert_eq!(le.ops_count, fe.ops_count);
        assert_eq!(le.strict_hash, fe.strict_hash);
        assert_eq!(le.behavioral_hash, fe.behavioral_hash);
        assert_eq!(le.is_zero_test_capable, fe.is_zero_test_capable);
        assert_eq!(le.is_conservative, fe.is_conservative);
        assert_eq!(le.io_probes, fe.io_probes);
        assert_eq!(le.goe_permille, 0);
        assert_eq!(le.finite_basin_depth, None);
        assert_eq!(le.engine_class, "InverseLite");
    }

    // BLNDPRAT v2 roundtrip works cleanly on lite atlas as well.
    let lite_bytes = lite.to_bytes();
    let lite_reloaded = PrimeAtlas::from_bytes(&lite_bytes).expect("lite BLNDPRAT v2 roundtrip");
    assert_eq!(lite_reloaded, lite);

    // Exact synthesis parity across Depth 1, 2, 3 and batch!
    let mut pool = Pool::default();
    let ops_1771 = decode_ops_l0(1771);
    let ops_669 = decode_ops_l0(669);

    let pairs_d1: Vec<(Vec<u64>, Vec<u64>)> = [vec![2, 3, 5], vec![7, 2, 4], vec![0, 4, 2]]
        .into_iter()
        .map(|x| {
            let y = eval_pid_1step(&mut pool, &Nat::from_u64(1771), &x);
            (x, y)
        })
        .collect();

    let pairs_d2: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![2, 3, 5],
        vec![7, 2, 4],
        vec![1, 6, 3],
        vec![0, 4, 2],
        vec![5, 0, 8],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &x, 2);
        (x, y)
    })
    .collect();

    let pairs_d3_1771_cubed: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 15],
        vec![2, 2, 18],
        vec![3, 1, 14],
        vec![2, 3, 12],
        vec![2, 3, 7],
        vec![5, 4, 7],
        vec![0, 4, 15],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &x, 3);
        (x, y)
    })
    .collect();

    let mut ops_669_1771_2 = Vec::new();
    ops_669_1771_2.extend_from_slice(&ops_1771);
    ops_669_1771_2.extend_from_slice(&ops_1771);
    ops_669_1771_2.extend_from_slice(&ops_669);
    let pid_669_1771_2 = encode_ops_l0(&ops_669_1771_2);
    let pairs_d3_669_1771_2: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 7],
        vec![2, 2, 5],
        vec![3, 1, 14],
        vec![1, 3, 6],
        vec![2, 3, 8],
        vec![4, 2, 9],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &pid_669_1771_2, &x);
        (x, y)
    })
    .collect();

    let mut ops_1771_669_1771 = Vec::new();
    ops_1771_669_1771.extend_from_slice(&ops_1771);
    ops_1771_669_1771.extend_from_slice(&ops_669);
    ops_1771_669_1771.extend_from_slice(&ops_1771);
    let pid_1771_669_1771 = encode_ops_l0(&ops_1771_669_1771);
    let pairs_d3_1771_669_1771: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![2, 3, 7],
        vec![5, 4, 7],
        vec![6, 3, 4],
        vec![3, 1, 14],
        vec![1, 3, 6],
        vec![4, 2, 9],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &pid_1771_669_1771, &x);
        (x, y)
    })
    .collect();

    let queries = vec![
        pairs_d1,
        pairs_d2,
        pairs_d3_1771_cubed,
        pairs_d3_669_1771_2,
        pairs_d3_1771_669_1771,
    ];
    for (i, q) in queries.iter().enumerate() {
        let r_full = inverse_search_primes(&full, q, 3);
        let r_lite = inverse_search_primes(&lite, q, 3);
        assert!(r_full.found, "query {i} should succeed on full atlas");
        assert_eq!(
            r_lite, r_full,
            "query {i} mismatch between build_range and build_range_for_inverse"
        );
    }

    let b_full = inverse_search_primes_batch(&full, &queries, 3);
    let b_lite = inverse_search_primes_batch(&lite, &queries, 3);
    assert_eq!(b_lite, b_full);
}

#[test]
fn wildcard_search_keeps_intermediate_prefix_widths() {
    let atlas = PrimeAtlas::build_range_for_inverse(2, 1, "l0");
    for width in [3, 5, 65] {
        let mut input = vec![9; width];
        input[..2].copy_from_slice(&[5, 2]);
        let mut out = vec![None; width];
        out[0] = Some(3);
        let query = vec![(input, out)];
        let result = inverse_search_primes_partial(&atlas, &query, 1);
        assert!(result.found, "width={width}: {result:?}");
        verify_partial_pid(result.pid.as_deref().unwrap(), &query);
        if width == 65 {
            // A long hidden suffix must not induce a search over subsets.
            assert_eq!(result.candidates_checked, 1);
        }
    }

    // Both observed entries change, and register 1 is hidden only on row 1.
    let query = vec![
        (vec![5, 2, 8], vec![Some(3), None, None]),
        (vec![2, 5, 7], vec![None, Some(3), Some(7)]),
    ];
    let res = inverse_search_primes_partial(&atlas, &query, 1);
    assert_eq!(res.pid.as_deref(), Some("2"));
    verify_partial_pid("2", &query);
    let impossible = vec![(vec![5, 2, 9], vec![Some(3), None, Some(8)])];
    assert!(!inverse_search_primes_partial(&atlas, &impossible, 1).found);
}

#[test]
fn wildcard_wide_output_is_not_truncated() {
    // (a, b) -> (0, a+b) -> (a+b, 0). Only the hidden coordinate exceeds u64.
    let nodes = [
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let pid = encode(&nodes, &Limits::l0()).unwrap().0;
    let atlas = PrimeAtlas::build_range_for_inverse(pid.to_u128().unwrap(), 1, "l0");
    let hidden = vec![(vec![u64::MAX, 1], vec![None, Some(0)])];
    let observed = vec![(vec![u64::MAX, 1], vec![Some(0), Some(0)])];
    let res = inverse_search_primes_partial(&atlas, &hidden, 1);
    assert_eq!(res.pid, Some(pid.to_decimal_string()));
    assert!(!inverse_search_primes_partial(&atlas, &observed, 1).found);
}

#[test]
fn wave66_partial_wildcard_synthesis_depths_1_2_3_and_batch() {
    let atlas = PrimeAtlas::build_range_for_inverse(1, 10_000, "l0");
    let mut pool = Pool::default();

    // 0. PartialIoPair struct + Identity with wildcards.
    let id_struct = PartialIoPair {
        input: vec![3, 7, 11],
        output: vec![Some(3), None, Some(11)],
    };
    let id_pairs = vec![
        (id_struct.input.clone(), id_struct.output.clone()),
        (vec![0, 5, 9], vec![None, Some(5), None]),
    ];
    let res_id = inverse_search_primes_partial(&atlas, &id_pairs, 3);
    assert!(res_id.found);
    assert_eq!(res_id.kind, "Identity");
    assert_eq!(res_id.pid, None);
    assert_eq!(res_id.verified_pairs, 2);

    // 1. All-Some fast path produces exact parity with `inverse_search_primes`.
    let exact_1771_2: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![2, 3, 5],
        vec![7, 2, 4],
        vec![1, 6, 3],
        vec![0, 4, 2],
        vec![5, 0, 8],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &x, 2);
        (x, y)
    })
    .collect();
    let all_some_1771_2: Vec<(Vec<u64>, Vec<Option<u64>>)> = exact_1771_2
        .iter()
        .map(|(x, y)| (x.clone(), y.iter().copied().map(Some).collect()))
        .collect();
    let r_exact = inverse_search_primes(&atlas, &exact_1771_2, 2);
    let r_fast = inverse_search_primes_partial(&atlas, &all_some_1771_2, 2);
    assert_eq!(r_fast, r_exact);

    // 2. Depth-1 SinglePrime with hidden scratch register `x1 = None` (PID 1771).
    let d1_full: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![2, 3, 5],
        vec![7, 2, 4],
        vec![1, 6, 3],
        vec![0, 4, 2],
        vec![5, 0, 8],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &Nat::from_u64(1771), &x);
        (x, y)
    })
    .collect();
    let d1_partial = mask_coord(&d1_full, 1);
    let res_d1 = inverse_search_primes_partial(&atlas, &d1_partial, 1);
    assert!(
        res_d1.found,
        "Depth-1 partial (hidden x1) failed: {res_d1:?}"
    );
    assert_eq!(res_d1.kind, "SinglePrime");
    assert_eq!(res_d1.verified_pairs, d1_partial.len());
    verify_partial_pid(res_d1.pid.as_deref().unwrap(), &d1_partial);

    // 3. Depth-1 TensorProduct (669 (x) 2) with hidden register `x3 = None` on some pairs.
    let tensor_nodes = vec![
        Node::Ordinary(Row::new(smallvec![0], smallvec![1], smallvec![])),
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![])),
        Node::Ordinary(Row::new(smallvec![2, 3], smallvec![], smallvec![])),
    ];
    let (tensor_pid, _) = encode(&tensor_nodes, &Limits::l0()).unwrap();
    let tensor_full: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![4, 0, 5, 2],
        vec![4, 3, 2, 7],
        vec![7, 0, 9, 9],
        vec![6, 1, 0, 5],
        vec![3, 2, 8, 3],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &tensor_pid, &x);
        (x, y)
    })
    .collect();
    let tensor_partial: Vec<(Vec<u64>, Vec<Option<u64>>)> = tensor_full
        .iter()
        .enumerate()
        .map(|(idx, (x, y))| {
            let mut out: Vec<Option<u64>> = y.iter().copied().map(Some).collect();
            if idx % 2 == 0 {
                out[3] = None;
            }
            (x.clone(), out)
        })
        .collect();
    let res_tp = inverse_search_primes_partial(&atlas, &tensor_partial, 1);
    assert!(res_tp.found, "Partial TensorProduct failed: {res_tp:?}");
    assert_eq!(res_tp.kind, "TensorProduct");
    assert_eq!(res_tp.verified_pairs, tensor_partial.len());
    verify_partial_pid(res_tp.pid.as_deref().unwrap(), &tensor_partial);

    // 4. Depth-2 Composition2 with hidden scratch register `x1 = None` (1771^2).
    let d2_partial = mask_coord(&exact_1771_2, 1);
    let res_d2 = inverse_search_primes_partial(&atlas, &d2_partial, 2);
    assert!(
        res_d2.found,
        "Depth-2 partial (1771^2, hidden x1) failed: {res_d2:?}"
    );
    assert_eq!(res_d2.verified_pairs, d2_partial.len());
    verify_partial_pid(res_d2.pid.as_deref().unwrap(), &d2_partial);

    // 5. Depth-2 Composition2 with wildcard OUTSIDE `pe2.emb = [0, 1]` (669 o 1771, hidden x2).
    let ops_1771 = decode_ops_l0(1771);
    let ops_669 = decode_ops_l0(669);
    let mut ops_669_1771 = ops_1771.clone();
    ops_669_1771.extend_from_slice(&ops_669);
    let pid_669_1771 = encode_ops_l0(&ops_669_1771);
    let d2_sink_full: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![4, 2, 7],
        vec![2, 5, 3],
        vec![8, 3, 1],
        vec![0, 6, 4],
        vec![5, 0, 9],
        vec![3, 3, 6],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &pid_669_1771, &x);
        (x, y)
    })
    .collect();
    let d2_sink_partial = mask_coord(&d2_sink_full, 2);
    let res_d2_sink = inverse_search_primes_partial(&atlas, &d2_sink_partial, 2);
    assert!(
        res_d2_sink.found,
        "Depth-2 partial (669 o 1771, hidden x2) failed: {res_d2_sink:?}"
    );
    assert_eq!(res_d2_sink.verified_pairs, d2_sink_partial.len());
    verify_partial_pid(res_d2_sink.pid.as_deref().unwrap(), &d2_sink_partial);

    // 6. Depth-3 Composition3 with hidden scratch register `x1 = None` (1771^3).
    let d3_full: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 15],
        vec![2, 2, 18],
        vec![3, 1, 14],
        vec![2, 3, 12],
        vec![2, 3, 7],
        vec![5, 4, 7],
        vec![0, 4, 15],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &x, 3);
        (x, y)
    })
    .collect();
    let d3_partial = mask_coord(&d3_full, 1);
    let res_d3_d2 = inverse_search_primes_partial(&atlas, &d3_partial, 2);
    assert!(
        !res_d3_d2.found,
        "1771^3 (hidden x1) should require depth 3, got: {res_d3_d2:?}"
    );
    let t_d3_p = Instant::now();
    let res_d3 = inverse_search_primes_partial(&atlas, &d3_partial, 3);
    let d3_p_ms = t_d3_p.elapsed().as_millis();
    assert!(
        res_d3.found,
        "Depth-3 partial (1771^3, hidden x1) failed: {res_d3:?}"
    );
    assert_eq!(res_d3.kind, "Composition3");
    assert_eq!(res_d3.verified_pairs, d3_partial.len());
    verify_partial_pid(res_d3.pid.as_deref().unwrap(), &d3_partial);

    // With only PID 1771 available, the MITM embeddings must still be able
    // to use a proper prefix of the observed width at either depth.
    let one_prime = PrimeAtlas::build_range_for_inverse(1771, 1, "l0");
    for (depth, mut query) in [(2, d2_partial.clone()), (3, d3_partial.clone())] {
        for (x, y) in &mut query {
            x.push(9);
            y.push(None);
        }
        let res = inverse_search_primes_partial(&one_prime, &query, depth);
        assert!(res.found, "depth={depth}: {res:?}");
        verify_partial_pid(res.pid.as_deref().unwrap(), &query);
    }

    // 7. Depth-3 partial with wildcard outside outer prime embedding (669 o 1771^2, hidden x2).
    let mut ops_669_1771_2 = Vec::new();
    ops_669_1771_2.extend_from_slice(&ops_1771);
    ops_669_1771_2.extend_from_slice(&ops_1771);
    ops_669_1771_2.extend_from_slice(&ops_669);
    let pid_669_1771_2 = encode_ops_l0(&ops_669_1771_2);
    let d3_sink_full: Vec<(Vec<u64>, Vec<u64>)> = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 7],
        vec![2, 2, 5],
        vec![3, 1, 14],
        vec![1, 3, 6],
        vec![2, 3, 8],
        vec![4, 2, 9],
    ]
    .into_iter()
    .map(|x| {
        let y = eval_pid_1step(&mut pool, &pid_669_1771_2, &x);
        (x, y)
    })
    .collect();
    let d3_sink_partial = mask_coord(&d3_sink_full, 2);
    let res_d3_sink = inverse_search_primes_partial(&atlas, &d3_sink_partial, 3);
    assert!(
        res_d3_sink.found,
        "Depth-3 partial (669 o 1771^2, hidden x2) failed: {res_d3_sink:?}"
    );
    assert_eq!(res_d3_sink.verified_pairs, d3_sink_partial.len());
    verify_partial_pid(res_d3_sink.pid.as_deref().unwrap(), &d3_sink_partial);

    // 8. Unsatisfiable partial queries MUST return not_found.
    let zero_viol_partial = vec![
        (vec![0, 0, 0], vec![Some(1), None, None]),
        (vec![2, 3, 4], vec![Some(3), None, Some(4)]),
    ];
    let conflict_partial = vec![
        (vec![2, 3, 4], vec![Some(1), None, Some(4)]),
        (vec![2, 3, 4], vec![Some(2), None, Some(4)]),
    ];
    let batch_queries = vec![
        id_pairs.clone(),
        d1_partial.clone(),
        d2_partial.clone(),
        d3_partial.clone(),
        zero_viol_partial,
        conflict_partial,
    ];
    let batch_res = inverse_search_primes_partial_batch(&atlas, &batch_queries, 3);
    assert_eq!(batch_res.len(), 6);
    assert_eq!(batch_res[0].kind, "Identity");
    assert!(batch_res[1].found);
    verify_partial_pid(batch_res[1].pid.as_deref().unwrap(), &d1_partial);
    assert!(batch_res[2].found);
    verify_partial_pid(batch_res[2].pid.as_deref().unwrap(), &d2_partial);
    assert!(batch_res[3].found);
    verify_partial_pid(batch_res[3].pid.as_deref().unwrap(), &d3_partial);
    assert!(!batch_res[4].found);
    assert!(!batch_res[5].found);

    eprintln!(
        "[wave66] Partial wildcard synthesis OK: D3 1771^3(hidden x1)={}ms (factors={:?})",
        d3_p_ms, res_d3.factor_pids
    );
}

#[test]
fn wave66_mitm_d3_miss_4v_benchmark() {
    let atlas = PrimeAtlas::build_range_for_inverse(1, 10_000, "l0");
    let miss_4v = vec![
        (vec![1, 2, 3, 4], vec![999, 888, 777, 666]),
        (vec![2, 1, 4, 3], vec![555, 444, 333, 222]),
        (vec![0, 3, 2, 5], vec![111, 222, 333, 444]),
    ];
    let t0 = Instant::now();
    let res = inverse_search_primes(&atlas, &miss_4v, 3);
    let us = t0.elapsed().as_micros();
    assert!(!res.found, "impossible 4v growth must return not_found");
    assert_eq!(res.pid, None);
    assert_eq!(res.verified_pairs, 0);
    eprintln!(
        "[wave66] MITM d3 miss-4v: {}us ({}.{:03}ms) | checked={}",
        us,
        us / 1000,
        us % 1000,
        res.candidates_checked
    );
}
