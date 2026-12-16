//! Wave 69 integration tests: Hierarchical `CALL`-Lift Inverse Synthesis (`inverse_search_hier`)
//! covering `PrimeBodyLift`, `K1MitmLift`, `MatrixPowerLift` (1D `2^k*x`, `3^k*x` & 2D Fibonacci/Lucas),
//! `None` wildcards, guarded `CALL` (`div/mod`), and mandatory 100% literal verification.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::Pool;
use blind_ir::lower_tree;
use blind_store::{inverse_search_hier, HierInverseResult, PartialIoPair, PrimeAtlas};
use smallvec::{smallvec, SmallVec};

fn eval_pid_with_order(pool: &mut Pool, pid_str: &str, order: &[u32], input: &[u64]) -> Vec<u64> {
    let pid = Nat::from_decimal_str(pid_str).expect("valid decimal PID");
    let ir = pool
        .analyze(&pid, &Limits::default(), None)
        .expect("analyze");
    assert_eq!(ir.width, order.len());
    let init_nat: Vec<Nat> = order
        .iter()
        .map(|&v| Nat::from_u64(input[v as usize]))
        .collect();
    let res = pool
        .evaluate(&ir, &init_nat, &Nat::ONE, None)
        .expect("evaluate");
    let mut out = input.to_vec();
    for (ci, &raw_v) in order.iter().enumerate() {
        out[raw_v as usize] = res.values[ci].to_u64().expect("fits u64");
    }
    out
}

fn eval_canonical_pid(pool: &mut Pool, pid_u64: u64, input: &[u64]) -> Vec<u64> {
    let pid = Nat::from_u64(pid_u64);
    let ir = pool
        .analyze(&pid, &Limits::default(), None)
        .expect("analyze");
    let init_nat: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool
        .evaluate(&ir, &init_nat, &Nat::ONE, None)
        .expect("evaluate");
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn assert_result_matches(pool: &mut Pool, res: &HierInverseResult, pairs: &[PartialIoPair]) {
    assert!(res.found, "expected synthesis to succeed, got {res:?}");
    let pid = res.pid.as_deref().expect("pid present");
    assert_eq!(res.verified_pairs, pairs.len());
    for pair in pairs {
        let got = eval_pid_with_order(pool, pid, &res.order, &pair.input);
        for (i, &want_opt) in pair.output.iter().enumerate() {
            if let Some(want) = want_opt {
                assert_eq!(
                    got[i], want,
                    "literal mismatch on PID {pid} (order={:?}) coord {i} for input {:?}",
                    res.order, pair.input
                );
            }
        }
    }
}

#[test]
fn wave69_prime_body_lift_mul_sub_divmod_and_wildcards() {
    let atlas = PrimeAtlas::build_range_for_inverse(1, 10_000, "l0");
    let mut pool = Pool::default();

    // 1. Multiplication a * b (PID 260675) from ONLY k >= 2 pairs (NO k = 1!), plus wildcard test.
    let ir_mul = pool
        .analyze(&Nat::from_u64(260_675), &Limits::default(), None)
        .expect("analyze PID 260675");
    assert!(ir_mul.has_calls && ir_mul.depth == 1);
    let mul_inputs: Vec<Vec<u64>> = match ir_mul.width {
        4 => vec![
            vec![2, 3, 0, 0],
            vec![3, 5, 1, 0],
            vec![4, 2, 0, 0],
            vec![5, 4, 2, 0],
        ],
        w => vec![
            (0..w)
                .map(|i| if i == 0 { 2 } else { (i + 2) as u64 })
                .collect(),
            (0..w)
                .map(|i| if i == 0 { 3 } else { (i + 3) as u64 })
                .collect(),
            (0..w)
                .map(|i| if i == 0 { 4 } else { (i + 1) as u64 })
                .collect(),
        ],
    };
    let mul_pairs: Vec<PartialIoPair> = mul_inputs
        .iter()
        .map(|inp| {
            let out = eval_canonical_pid(&mut pool, 260_675, inp);
            let mut opt: Vec<Option<u64>> = out.into_iter().map(Some).collect();
            // Mask the last coordinate as wildcard to test None wildcard handling!
            if opt.len() >= 4 {
                opt[3] = None;
            }
            PartialIoPair {
                input: inp.clone(),
                output: opt,
            }
        })
        .collect();
    let res_mul = inverse_search_hier(&atlas, &mul_pairs, 16, false);
    assert_eq!(res_mul.kind, "PrimeBodyLift");
    assert_result_matches(&mut pool, &res_mul, &mul_pairs);
    // Verify generalization on held-out k = 7!
    let held_mul: Vec<u64> = if ir_mul.width == 4 {
        vec![7, 6, 3, 0]
    } else {
        (0..ir_mul.width)
            .map(|i| if i == 0 { 7 } else { (i + 4) as u64 })
            .collect()
    };
    let exp_held = eval_canonical_pid(&mut pool, 260_675, &held_mul);
    let got_held = eval_pid_with_order(
        &mut pool,
        res_mul.pid.as_deref().unwrap(),
        &res_mul.order,
        &held_mul,
    );
    for i in 0..ir_mul.width.min(3) {
        assert_eq!(
            got_held[i], exp_held[i],
            "PID 260675 generalization coord {i}"
        );
    }

    // 2. Clamped subtraction a - k * b (PID 126013) from ONLY k >= 2 pairs (NO k = 1!).
    let ir_sub = pool
        .analyze(&Nat::from_u64(126_013), &Limits::default(), None)
        .expect("analyze PID 126013");
    assert!(ir_sub.has_calls && ir_sub.depth == 1);
    let sub_inputs: Vec<Vec<u64>> = match ir_sub.width {
        4 => vec![
            vec![2, 10, 3, 0],
            vec![3, 14, 4, 0],
            vec![4, 9, 3, 0],
            vec![2, 5, 4, 0],
        ],
        w => vec![
            (0..w)
                .map(|i| if i == 0 { 2 } else { (10 - i) as u64 })
                .collect(),
            (0..w)
                .map(|i| if i == 0 { 3 } else { (12 - i) as u64 })
                .collect(),
            (0..w)
                .map(|i| if i == 0 { 4 } else { (8 + i) as u64 })
                .collect(),
        ],
    };
    let sub_pairs: Vec<PartialIoPair> = sub_inputs
        .iter()
        .map(|inp| {
            let out = eval_canonical_pid(&mut pool, 126_013, inp);
            PartialIoPair {
                input: inp.clone(),
                output: out.into_iter().map(Some).collect(),
            }
        })
        .collect();
    let res_sub = inverse_search_hier(&atlas, &sub_pairs, 16, false);
    assert_eq!(res_sub.kind, "PrimeBodyLift");
    assert_result_matches(&mut pool, &res_sub, &sub_pairs);

    // 3. Guarded CALL (div/mod): Call(header=((0,), (1,), (2,)), body=[delta(1, 3)->(4,); (4||3)])
    //    Divides v1 by v3 (ceiling quotient in counter v2, timer budget v0, scratch v4).
    let div_node = Node::Call {
        header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
        body: vec![
            Node::Ordinary(Row::new(smallvec![1, 3], smallvec![], smallvec![4])),
            Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![3])),
        ],
    };
    let (div_pid, div_order) = encode(&[div_node], &Limits::default()).expect("encode div");
    let div_pid_s = div_pid.to_decimal_string();
    let div_inputs = [
        vec![10, 9, 0, 3, 0],  // 9 / 3 = 3 ticks -> timer=7, rem=0, q=3
        vec![10, 10, 0, 3, 0], // ceil(10/3) = 4 ticks -> timer=6, rem=0, q=4
        vec![10, 0, 0, 3, 0],  // guard == 0 -> noop!
        vec![2, 10, 0, 3, 0],  // budget-limited: 2 ticks -> timer=0, rem=4, q=2
    ];
    let div_pairs: Vec<PartialIoPair> = div_inputs
        .iter()
        .map(|inp| {
            let out = eval_pid_with_order(&mut pool, &div_pid_s, &div_order, inp);
            let mut opt: Vec<Option<u64>> = out.into_iter().map(Some).collect();
            opt[4] = None; // wildcard scratch
            PartialIoPair {
                input: inp.clone(),
                output: opt,
            }
        })
        .collect();
    let res_div = inverse_search_hier(&atlas, &div_pairs, 16, true);
    assert_eq!(res_div.kind, "PrimeBodyLift");
    assert_eq!(res_div.timer, Some(0));
    assert_eq!(res_div.guard, Some(1));
    assert_eq!(res_div.counter, Some(2));
    assert_result_matches(&mut pool, &res_div, &div_pairs);
    // Generalization check on held-out (10, 15, 0, 4, 0) -> ceil(15/4)=4 ticks!
    let got_div = eval_pid_with_order(
        &mut pool,
        res_div.pid.as_deref().unwrap(),
        &res_div.order,
        &[10, 15, 0, 4, 0],
    );
    assert_eq!(got_div[0], 6);
    assert_eq!(got_div[1], 0);
    assert_eq!(got_div[2], 4);
    assert_eq!(got_div[3], 4);
}

#[test]
fn wave69_k1_mitm_lift_composite_depth2_body() {
    let atlas = PrimeAtlas::build_range_for_inverse(1, 5_000, "l0");
    let mut pool = Pool::default();

    // Build a composite depth-2 L0 body (PID 1771 applied twice) that is NOT a single prime in atlas!
    let nodes_1771 = decode(&Nat::from_u64(1771), &Limits::l0(), None).unwrap();
    let ir_1771 = lower_tree(&nodes_1771).unwrap();
    let ops_1771 = ir_1771.flat_ops().unwrap();
    let mut body_nodes = Vec::new();
    for _ in 0..2 {
        for op in ops_1771 {
            // Shift local vars 0..3 -> 1..4 so var 0 is the CALL timer.
            let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| v + 1).collect();
            let g: SmallVec<[u32; 2]> = op.guard_slice().iter().map(|&v| v + 1).collect();
            let t: SmallVec<[u32; 2]> = op.target_slice().iter().map(|&v| v + 1).collect();
            body_nodes.push(Node::Ordinary(Row::new(s, g, t)));
        }
    }
    let call_node = Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![]),
        body: body_nodes,
    };
    let (true_pid, true_order) = encode(&[call_node], &Limits::default()).unwrap();
    let true_pid_s = true_pid.to_decimal_string();

    // Include k = 1 pairs (for K1MitmLift) AND k = 2, 3 pairs (to verify full CALL lift!).
    let inputs = [
        vec![1, 2, 3, 5],
        vec![1, 7, 2, 4],
        vec![1, 1, 6, 3],
        vec![1, 0, 4, 2],
        vec![1, 5, 0, 8],
        vec![2, 2, 3, 12],
        vec![3, 1, 2, 15],
    ];
    let pairs: Vec<PartialIoPair> = inputs
        .iter()
        .map(|inp| {
            let out = eval_pid_with_order(&mut pool, &true_pid_s, &true_order, inp);
            PartialIoPair {
                input: inp.clone(),
                output: out.into_iter().map(Some).collect(),
            }
        })
        .collect();
    let res = inverse_search_hier(&atlas, &pairs, 10, false);
    assert_eq!(res.kind, "K1MitmLift");
    assert_result_matches(&mut pool, &res, &pairs);

    // Held-out k = 4 generalization check!
    let held = vec![4, 2, 3, 25];
    let exp = eval_pid_with_order(&mut pool, &true_pid_s, &true_order, &held);
    let got = eval_pid_with_order(&mut pool, res.pid.as_deref().unwrap(), &res.order, &held);
    assert_eq!(got, exp);
}

#[test]
fn wave69_matrix_power_lift_exp2_exp3_and_fibonacci_no_k1() {
    // Even an empty/small atlas works for MatrixPowerLift since it synthesizes D0 matrices directly!
    let atlas = PrimeAtlas::build_range_for_inverse(1, 500, "l0");
    let mut pool = Pool::default();

    // 1. 2^k * x from ONLY k = 2, 3, 5 (NO k = 1!), with None wildcards on scratch coords [2, 3].
    let exp2_pairs = vec![
        PartialIoPair {
            input: vec![2, 3, 0, 0],
            output: vec![Some(0), Some(12), None, None],
        },
        PartialIoPair {
            input: vec![3, 5, 0, 0],
            output: vec![Some(0), Some(40), None, None],
        },
        PartialIoPair {
            input: vec![5, 2, 0, 0],
            output: vec![Some(0), Some(64), None, None],
        },
    ];
    let res2 = inverse_search_hier(&atlas, &exp2_pairs, 16, false);
    assert_eq!(res2.kind, "MatrixPowerLift");
    assert_result_matches(&mut pool, &res2, &exp2_pairs);
    // Held-out k = 6 -> 64 * 7 = 448!
    let got2 = eval_pid_with_order(
        &mut pool,
        res2.pid.as_deref().unwrap(),
        &res2.order,
        &[6, 7, 0, 0],
    );
    assert_eq!(got2[0], 0);
    assert_eq!(got2[1], 448);

    // 2. 3^k * x from ONLY k = 2, 3, 4 (NO k = 1!), with None wildcards on scratch coords [2, 3].
    let exp3_pairs = vec![
        PartialIoPair {
            input: vec![2, 2, 0, 0],
            output: vec![Some(0), Some(18), None, None],
        },
        PartialIoPair {
            input: vec![3, 1, 0, 0],
            output: vec![Some(0), Some(27), None, None],
        },
        PartialIoPair {
            input: vec![4, 3, 0, 0],
            output: vec![Some(0), Some(243), None, None],
        },
    ];
    let res3 = inverse_search_hier(&atlas, &exp3_pairs, 16, false);
    assert_eq!(res3.kind, "MatrixPowerLift");
    assert_result_matches(&mut pool, &res3, &exp3_pairs);
    // Held-out k = 5 -> 243 * 2 = 486!
    let got3 = eval_pid_with_order(
        &mut pool,
        res3.pid.as_deref().unwrap(),
        &res3.order,
        &[5, 2, 0, 0],
    );
    assert_eq!(got3[0], 0);
    assert_eq!(got3[1], 486);

    // 3. Fibonacci F_k from ONLY k = 2, 4, 6 (NO k = 1!) with None scratch wildcard at coord 3!
    //    State = [timer=k, a=1, b=0, scratch=0] -> [0, F_{k+1}, F_k, None]
    let fib_pairs = vec![
        PartialIoPair {
            input: vec![2, 1, 0, 0],
            output: vec![Some(0), Some(2), Some(1), None],
        },
        PartialIoPair {
            input: vec![4, 1, 0, 0],
            output: vec![Some(0), Some(5), Some(3), None],
        },
        PartialIoPair {
            input: vec![6, 1, 0, 0],
            output: vec![Some(0), Some(13), Some(8), None],
        },
    ];
    let res_fib = inverse_search_hier(&atlas, &fib_pairs, 16, false);
    assert_eq!(res_fib.kind, "MatrixPowerLift");
    assert_result_matches(&mut pool, &res_fib, &fib_pairs);
    // Held-out Fibonacci k = 10 -> (F_11=89, F_10=55)!
    let got_fib = eval_pid_with_order(
        &mut pool,
        res_fib.pid.as_deref().unwrap(),
        &res_fib.order,
        &[10, 1, 0, 0],
    );
    assert_eq!(got_fib[0], 0);
    assert_eq!(got_fib[1], 89);
    assert_eq!(got_fib[2], 55);
    // And Lucas sequence on the SAME synthesized Fibonacci CALL: [6, L_1=1, L_0=2, 0] -> (L_7=29, L_6=18)!
    let got_luc = eval_pid_with_order(
        &mut pool,
        res_fib.pid.as_deref().unwrap(),
        &res_fib.order,
        &[6, 1, 2, 0],
    );
    assert_eq!(got_luc[0], 0);
    assert_eq!(got_luc[1], 29);
    assert_eq!(got_luc[2], 18);
}

#[test]
fn wave69_hier_soundness_rejects_impossible_and_invalid_inputs() {
    let atlas = PrimeAtlas::build_range_for_inverse(1, 500, "l0");

    // Empty pairs -> not found.
    assert!(!inverse_search_hier(&atlas, &[], 10, true).found);

    // Width 1 -> cannot form CALL (needs timer + body var).
    let w1 = vec![PartialIoPair {
        input: vec![3],
        output: vec![Some(0)],
    }];
    assert!(!inverse_search_hier(&atlas, &w1, 10, true).found);

    // max_timer exceeded -> rejected.
    let too_big = vec![PartialIoPair {
        input: vec![20, 1, 0, 0],
        output: vec![Some(0), Some(20), Some(1), None],
    }];
    assert!(!inverse_search_hier(&atlas, &too_big, 10, false).found);

    // Contradictory outputs for identical input -> rejected.
    let contra = vec![
        PartialIoPair {
            input: vec![2, 3, 0],
            output: vec![Some(0), Some(6), Some(0)],
        },
        PartialIoPair {
            input: vec![2, 3, 0],
            output: vec![Some(0), Some(7), Some(0)],
        },
    ];
    assert!(!inverse_search_hier(&atlas, &contra, 10, true).found);
}
