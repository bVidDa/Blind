use std::sync::Arc;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::census::run_census;
use blind_core::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use blind_core::hierarchy::macro_lower::{certify_flat_callee_bound, is_macro_lowerable};
use blind_core::hierarchy::partial_auto::{
    certify_idempotent_call, is_finite_prefix_controller_region, is_idempotent_call_region,
    is_partial_auto_extractable, try_eval_idempotent_call,
};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, StopResult};
use blind_ir::{lower_tree, RegionIr};

fn r(src: &[u32], g: &[u32], dst: &[u32]) -> Node {
    Node::Ordinary(Row::new(src, g, dst))
}

fn mv(s: u32, d: u32) -> Node {
    r(&[s], &[], &[d])
}

fn cp2(s: u32, d1: u32, d2: u32) -> Node {
    r(&[s], &[], &[d1, d2])
}

fn call(t: u32, g: &[u32], cnt: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new([t].as_slice(), g, cnt),
        body,
    }
}

fn build_ir(nodes: &[Node]) -> (Arc<RegionIr>, Vec<u32>) {
    let (pid, order) = encode(nodes, &Limits::default()).unwrap();
    let ir = Pool::default()
        .analyze(&pid, &Limits::default(), None)
        .unwrap();
    (ir, order)
}

fn remap_nat(orig: &[Nat], order: &[u32]) -> Vec<Nat> {
    order.iter().map(|&o| orig[o as usize].clone()).collect()
}

fn remap_u64(orig: &[u64], order: &[u32]) -> Vec<Nat> {
    order
        .iter()
        .map(|&o| Nat::from_u64(orig[o as usize]))
        .collect()
}

fn pos(order: &[u32], orig_v: u32) -> usize {
    order.iter().position(|&o| o == orig_v).unwrap()
}

fn pow2(bits: u32) -> Nat {
    let mut v = Nat::ONE;
    let two = Nat::from_u64(2);
    for _ in 0..bits {
        v = v.mul_ref(&two);
    }
    v
}

fn assert_parity(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    steps: u64,
    sv: Option<usize>,
) -> EvalResult {
    let s = Nat::from_u64(steps);
    let fast = pool.evaluate(ir, init, &s, sv).unwrap();
    let lit = eval_region_literal(ir, init, &s, sv, &pool.config().bit_budget).unwrap();
    assert_eq!(
        (&fast.values, &fast.steps, fast.terminated),
        (&lit.values, &lit.steps, lit.terminated),
        "parity mismatch steps={steps} sv={sv:?} init={init:?}"
    );
    if lit.terminated {
        assert_eq!(fast.first_zero, lit.first_zero);
    }
    fast
}

fn clipped_guard_cut_nodes() -> Vec<Node> {
    let guard_debit = vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3)];
    let stock_debit = vec![r(&[10, 11], &[], &[12, 13]), mv(12, 11)];
    vec![
        call(0, &[2], &[1], guard_debit),
        mv(1, 8),
        call(8, &[], &[9], stock_debit),
        cp2(5, 2, 0),
        cp2(14, 0, 15),
        mv(15, 14),
    ]
}

fn clipped_entry(n: &Nat, large_interior: bool) -> (Vec<Nat>, Nat) {
    let (z, one) = (Nat::ZERO, Nat::ONE);
    if large_interior {
        let entry = vec![
            n.add_u64(1),
            z.clone(),
            n.clone(),
            one.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            Nat::from_u64(7),
            n.mul_ref(n),
            one.clone(),
            z.clone(),
            Nat::from_u64(3),
            one,
            z,
        ];
        (entry, n.add_u64(17))
    } else {
        let entry = vec![
            n.clone(),
            z.clone(),
            Nat::from_u64(2),
            one.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            z.clone(),
            Nat::from_u64(7),
            n.clone(),
            one.clone(),
            z.clone(),
            Nat::from_u64(3),
            one,
            z,
        ];
        (entry, n.clone())
    }
}

#[test]
fn wave20_feedback_split_guard_cut_and_large_interior_fast_and_exact() {
    let (ir, order) = build_ir(&clipped_guard_cut_nodes());
    let sv10 = pos(&order, 10);
    let n = pow2(96);
    let mut pool = Pool::default();

    for (label, large) in [
        ("fb_guard_cut_returns_partial", false),
        ("fb_large_interior_cut_replenish", true),
    ] {
        // Small literal parity
        for small_n in [12u64, 29] {
            let (orig, steps) = clipped_entry(&Nat::from_u64(small_n), large);
            let init = remap_nat(&orig, &order);
            assert_parity(&mut pool, &ir, &init, steps.to_u64().unwrap(), Some(sv10));
        }
        // Huge 2^96 exactness + warm speed
        let (orig, steps) = clipped_entry(&n, large);
        let init = remap_nat(&orig, &order);
        let res = pool.evaluate(&ir, &init, &steps, Some(sv10)).unwrap();
        assert!(res.terminated);
        assert_eq!(res.values[sv10], Nat::ZERO);
        let expected_steps = if large { n.clone() } else { n.div_rem_u64(2).0 };
        assert_eq!(res.steps, expected_steps);

        let iters = 100u32;
        let t0 = Instant::now();
        for _ in 0..iters {
            let r = pool.evaluate(&ir, &init, &steps, Some(sv10)).unwrap();
            assert!(r.terminated);
        }
        let warm_us = t0.elapsed().as_micros() / u128::from(iters);
        println!("{label}: warm={warm_us} us");
        let ceiling = crate::lean_batch::perf_ceiling_u128(250);
        assert!(
            warm_us < ceiling,
            "{label} too slow: {warm_us} us (ceiling {ceiling} us)"
        );
    }
}

#[test]
fn wave20_macro_lower_multi_op_dead_sinks_and_nested_trees() {
    // 1. Multi-op callee with deltas, guards, intra-pass dead op, and 5 dead write-only sinks.
    // Body width = 11, active width = 4 -> collapses cleanly to flat L0!
    let body = vec![
        r(&[2], &[1, 3], &[4, 5]),
        r(&[2, 1], &[3, 5], &[6]), // dead after op 0 (cond_mz)
        r(&[4], &[6], &[1, 7]),
        r(&[8], &[], &[9, 10]),  // empties 8 -> sinks 9, 10
        r(&[3, 8], &[7], &[11]), // dead after op 3 (8 must_zero)
    ];
    let nodes = vec![
        call(0, &[1], &[12], body),
        cp2(13, 0, 14),
        mv(14, 13),
        mv(12, 15),
    ];
    let (ir, order) = build_ir(&nodes);
    assert!(is_macro_lowerable(&ir));
    let mut pool = Pool::default();
    let orig = [4, 2, 5, 3, 1, 0, 1, 0, 7, 0, 0, 0, 0, 1, 0, 0];
    let init = remap_u64(&orig, &order);
    for &t in &[1u64, 5, 12, 40, 120] {
        for sv in [None, Some(pos(&order, 2)), Some(pos(&order, 8))] {
            assert_parity(&mut pool, &ir, &init, t, sv);
        }
    }
    let huge = pow2(96);
    let r_huge = pool.evaluate(&ir, &init, &huge, None).unwrap();
    assert_eq!(r_huge.values[pos(&order, 9)], Nat::from_u64(7));
    assert_eq!(r_huge.values[pos(&order, 10)], Nat::from_u64(7));

    // 2. Real 32b nested depth-3 PID 4294967312 & 62b 5-op PID 4611686018427387920.
    let limits = Limits::default();
    for pid_str in ["4294967312", "4611686018427387920", "4611686018427387904"] {
        let pid = Nat::from_decimal_str(pid_str).unwrap();
        let ir = lower_tree(&decode(&pid, &limits, None).unwrap()).unwrap();
        assert!(
            is_macro_lowerable(&ir),
            "expected macro-lowerable PID {pid_str}"
        );
        let init_a: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64((i as u64) + 2))
            .collect();
        let init_b: Vec<Nat> = (0..ir.width)
            .map(|i| {
                Nat::from_u64(if i.is_multiple_of(3) {
                    0
                } else {
                    (i as u64) + 1
                })
            })
            .collect();
        for init in [&init_a, &init_b] {
            for &t in &[1u64, 8, 15, 60] {
                for sv in [None, Some(0), Some(ir.width - 1)] {
                    assert_parity(&mut pool, &ir, init, t, sv);
                }
            }
            let r1e6 = pool
                .evaluate(&ir, init, &Nat::from_u64(1_000_000), None)
                .unwrap();
            let r96 = pool.evaluate(&ir, init, &huge, None).unwrap();
            assert_eq!(r1e6.values.len(), ir.width);
            assert_eq!(r96.values.len(), ir.width);
        }
    }
}

#[test]
fn wave20_partial_auto_shared_sink_and_monotonic_guard() {
    // Mixed feedback component:
    // - Flat feedback + Call 0 (feedback core, non-autonomous: shares v[0] via guard=2)
    // - Call 1: autonomous child sharing a pure write_only sink v[9] with FlatBlock,
    //   AND guarded by non-consumed monotonic variable v[8] (incremented each pass, never consumed).
    let core_body = vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3)];
    let auto_body = vec![r(&[6, 7], &[], &[9, 10]), mv(10, 7)];
    let nodes = vec![
        call(0, &[2], &[1], core_body),
        cp2(5, 2, 0),
        cp2(11, 0, 12),
        mv(12, 11),
        cp2(1, 8, 9), // increments monotonic guard v[8] AND shared write_only sink v[9]!
        call(13, &[8], &[14], auto_body),
        cp2(15, 13, 16),
        mv(16, 15),
    ];
    let (ir, order) = build_ir(&nodes);
    assert!(is_partial_auto_extractable(&ir));
    let mut pool = Pool::default();
    let orig = [5, 0, 2, 1, 0, 0, 30, 1, 1, 3, 0, 1, 0, 2, 0, 1, 0];
    let init = remap_u64(&orig, &order);
    for &t in &[1u64, 8, 20, 60] {
        for sv in [None, Some(pos(&order, 6)), Some(pos(&order, 9))] {
            assert_parity(&mut pool, &ir, &init, t, sv);
        }
    }
    let huge = pow2(96);
    let mut orig_big: Vec<Nat> = orig.iter().map(|&x| Nat::from_u64(x)).collect();
    orig_big[6] = huge.clone();
    let init_big = remap_nat(&orig_big, &order);
    let res = pool
        .evaluate(&ir, &init_big, &huge, Some(pos(&order, 6)))
        .unwrap();
    assert!(res.terminated);
    assert_eq!(res.values[pos(&order, 6)], Nat::ZERO);
    // Shared write_only sink v[9] never hits 0:
    let res_sink = pool
        .evaluate(&ir, &init_big, &huge, Some(pos(&order, 9)))
        .unwrap();
    assert!(!res_sink.terminated);
    assert_eq!(res_sink.first_zero, StopResult::Never);
}

#[test]
fn wave20_finite_prefix_sibling_controller_and_simon_idempotent() {
    // 1. Finite-prefix controller: controlling Call 0 has unrefilled timer v[0]=3 and writes v[3]
    //    into Call 1's shared variable v[3], preventing static autonomy. After pass 1, Call 0's
    //    timer v[0] hits 0 permanently, decoupling Call 1!
    let ctrl_body = vec![r(&[2, 3], &[], &[4]), mv(4, 3)];
    let worker_body = vec![cp2(3, 5, 6), mv(6, 3)];
    let nodes_fp = vec![
        call(0, &[], &[], ctrl_body),
        call(1, &[], &[7], worker_body),
        mv(7, 1),
    ];
    let (ir_fp, ord_fp) = build_ir(&nodes_fp);
    assert!(is_finite_prefix_controller_region(&ir_fp));
    let mut pool = Pool::default();
    let init_fp = remap_u64(&[3, 2, 10, 5, 0, 0, 0, 0], &ord_fp);
    for &t in &[1u64, 4, 15, 60] {
        for sv in [None, Some(pos(&ord_fp, 0)), Some(pos(&ord_fp, 2))] {
            assert_parity(&mut pool, &ir_fp, &init_fp, t, sv);
        }
    }
    let huge = pow2(96);
    let r_fp = pool.evaluate(&ir_fp, &init_fp, &huge, None).unwrap();
    assert_eq!(r_fp.values[pos(&ord_fp, 0)], Nat::ZERO);
    assert_eq!(
        r_fp.values[pos(&ord_fp, 5)],
        huge.mul_ref(&Nat::from_u64(10))
    );

    // 2. Simon idempotent calls:
    //    (a) PureD0 projection M^2 == M (0 -> 1, 2 -> 2 via copy/merge: 0 -> 1; 1 -> 2; 2 -> 1? No, 0 -> 1, 1 untouched => M^2 == M!)
    let idem_d0_nodes = vec![mv(0, 1)];
    let (idem_d0, _) = build_ir(&idem_d0_nodes);
    let cert_d0 = certify_idempotent_call(&idem_d0, None).expect("M^2 = M");
    assert_eq!(cert_d0.k, 1);

    //    (b) Eventually idempotent chain k=3 (f^4 = f^3): 2->3, 1->2, 0->1
    let chain3_nodes = vec![mv(2, 3), mv(1, 2), mv(0, 1)];
    let (chain3, ord3) = build_ir(&chain3_nodes);
    let cert3 = certify_idempotent_call(&chain3, None).expect("f^4 = f^3");
    assert_eq!(cert3.k, 3);
    assert!(certify_flat_callee_bound(chain3.flat_ops().unwrap(), chain3.width, None).is_some());
    let init3 = remap_u64(&[5, 7, 11, 13], &ord3);
    let r3 = try_eval_idempotent_call(&mut pool, &chain3, &init3, &huge, None)
        .unwrap()
        .expect("O(1) idempotent eval");
    assert_eq!(r3.steps, huge);
    assert_eq!(r3.values[pos(&ord3, 3)], Nat::from_u64(5 + 7 + 11 + 13));
    assert_eq!(r3.values[pos(&ord3, 0)], Nat::ZERO);

    //    (c) Region containing idempotent calls detected by is_idempotent_call_region
    let wrapped = vec![
        call(0, &[], &[1], vec![mv(4, 5), mv(3, 4), mv(2, 3)]),
        mv(1, 0),
    ];
    let (ir_w, ord_w) = build_ir(&wrapped);
    assert!(is_idempotent_call_region(&ir_w));
    let init_w = remap_u64(&[100, 0, 2, 3, 5, 7], &ord_w);
    assert_parity(&mut pool, &ir_w, &init_w, 25, None);
    let rw_big = pool.evaluate(&ir_w, &init_w, &huge, None).unwrap();
    assert_eq!(rw_big.values[pos(&ord_w, 5)], Nat::from_u64(17));
}

#[test]
fn wave20_real_general_hierarchical_corpus_parity_and_census_reduction() {
    let limits = Limits::default();
    let mut pool = Pool::default();
    let huge = pow2(96);

    // Sample real GeneralHierarchical PIDs from 1..200k, 32b tail, and 62b tail.
    let ranges: [(&str, Nat, u64, usize); 3] = [
        ("1..200k", Nat::ONE, 200_000, 120),
        ("32b+50k", pow2(32), 50_000, 120),
        ("62b+50k", pow2(62), 50_000, 120),
    ];

    let mut total_checked = 0usize;
    for (label, start, count, cap) in ranges {
        let rep = run_census(&start, count, &limits, 10);
        let gen_rem = rep
            .hierarchy_breakdown
            .iter()
            .find(|h| h.label == "GeneralHierarchical")
            .map_or(0, |h| h.count);
        let hier_tot: u64 = rep.hierarchy_breakdown.iter().map(|h| h.count).sum();
        println!("Census {label} (hier={hier_tot}):");
        for hb in &rep.hierarchy_breakdown {
            println!("  {}: {} ({:.2}%)", hb.label, hb.count, hb.percentage);
        }
        // Assert massive Wave 20 GeneralHierarchical reduction!
        match label {
            "1..200k" => assert_eq!(gen_rem, 0, "1..200k GeneralHierarchical must hit 0"),
            "32b+50k" => assert!(
                gen_rem < 50,
                "32b+50k GeneralHierarchical too high: {gen_rem}"
            ),
            "62b+50k" => assert!(
                gen_rem < 400,
                "62b+50k GeneralHierarchical too high: {gen_rem}"
            ),
            _ => {}
        }

        // Differential parity vs literal oracle on real GeneralHierarchical PIDs!
        let mut checked = 0usize;
        let mut p = start.clone();
        for step in 0..count {
            if checked >= cap {
                break;
            }
            if let Ok(ir) = decode(&p, &limits, None).and_then(|n| lower_tree(&n)) {
                if ir.has_calls
                    && classify_hierarchy_kind(&ir) == HierarchyClass::GeneralHierarchical
                {
                    checked += 1;
                    total_checked += 1;
                    let w = ir.width;
                    let init_dense: Vec<Nat> = (0..w)
                        .map(|i| Nat::from_u64(((i as u64 + step) % 4) + 1))
                        .collect();
                    let init_sparse: Vec<Nat> = (0..w)
                        .map(|i| {
                            Nat::from_u64(if (i + step as usize).is_multiple_of(3) {
                                0
                            } else {
                                2
                            })
                        })
                        .collect();
                    for init in [&init_dense, &init_sparse] {
                        for &t in &[1u64, 9, 25] {
                            for sv in [None, Some(0), Some(w - 1)] {
                                assert_parity(&mut pool, &ir, init, t, sv);
                            }
                        }
                    }
                    // Also check large-horizon evaluation survives without panic (Budget err OK).
                    let _ = pool.evaluate(&ir, &init_dense, &Nat::from_u64(1_000_000), None);
                    if checked <= 15 {
                        let _ = pool.evaluate(&ir, &init_dense, &huge, None);
                    }
                }
            }
            p = p.add_u64(1);
        }
        assert!(
            checked >= 50,
            "too few samples checked in {label}: {checked}"
        );
    }
    assert!(total_checked >= 300);
}

#[test]
fn wave20_throughput_corpus_200_pids_t5_parity_and_speed() {
    let limits = Limits::default();
    let mut pool = Pool::default();
    let t5 = Nat::from_u64(5);
    let pids: Vec<Nat> = (1u64..=200).map(Nat::from_u64).collect();
    // Cold analyze + literal parity across all 200 PIDs at T=5
    for p in &pids {
        let ir = pool.analyze(p, &limits, None).unwrap();
        let init = vec![Nat::ONE; ir.width];
        assert_parity(&mut pool, &ir, &init, 5, None);
    }
    // Warm Rust batch timing (200 mixed PIDs analyze + eval T=5)
    let iters = 50u32;
    let t0 = Instant::now();
    for _ in 0..iters {
        for p in &pids {
            let ir = pool.analyze(p, &limits, None).unwrap();
            let init = vec![Nat::ONE; ir.width];
            let res = pool.evaluate(&ir, &init, &t5, None).unwrap();
            assert_eq!(res.values.len(), ir.width);
        }
    }
    let avg_us = t0.elapsed().as_micros() / u128::from(iters);
    println!("rust_200_mixed_pids_analyze_eval_T5: {avg_us} us");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(150);
        assert!(
            avg_us < ceiling,
            "throughput corpus too slow in Rust: {avg_us} us (ceiling {ceiling} us)"
        );
    }
}

#[test]
#[ignore]
fn wave20_full_1m_canonical_censuses() {
    let limits = Limits::default();
    let ranges: [(&str, Nat, u64); 3] = [
        ("1..1M", Nat::ONE, 1_000_000),
        ("32b+100k", pow2(32), 100_000),
        ("62b+100k", pow2(62), 100_000),
    ];
    for (label, start, count) in ranges {
        let rep = run_census(&start, count, &limits, 5);
        println!(
            "=== {label} ({:.1} ms, {:.0} PIDs/s) ===",
            rep.elapsed_ms, rep.pids_per_sec
        );
        for hb in &rep.hierarchy_breakdown {
            println!("  {}: {} ({:.2}%)", hb.label, hb.count, hb.percentage);
        }
    }
}
