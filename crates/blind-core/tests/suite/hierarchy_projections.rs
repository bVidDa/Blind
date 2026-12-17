use std::sync::Arc;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, StopResult};
use blind_ir::RegionIr;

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

fn assert_matches_literal(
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
        fast.values, lit.values,
        "values mismatch for steps={steps} sv={sv:?}"
    );
    assert_eq!(
        fast.steps, lit.steps,
        "steps mismatch for steps={steps} sv={sv:?}"
    );
    assert_eq!(fast.terminated, lit.terminated, "terminated mismatch");
    if matches!(lit.first_zero, StopResult::Found(_)) {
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
    let z = Nat::ZERO;
    let one = Nat::ONE;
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

fn root_nested_nodes() -> Vec<Node> {
    let drift = vec![r(&[2, 3], &[], &[4, 5]), cp2(4, 2, 6), mv(5, 3)];
    let variable = vec![
        call(0, &[], &[], drift),
        mv(6, 0),
        r(&[7], &[9], &[0, 8]),
        mv(8, 7),
        r(&[9, 10], &[], &[11]),
        mv(11, 10),
    ];
    vec![call(16, &[], &[17], variable), mv(17, 18), mv(18, 16)]
}

fn root_nested_entry(n: &Nat) -> (Vec<Nat>, Nat) {
    let z = Nat::ZERO;
    let one = Nat::ONE;
    let stock = n.mul_ref(&Nat::from_u64(2)).sub_u64_checked(1).unwrap();
    let entry = vec![
        Nat::from_u64(5),
        z.clone(),
        Nat::from_u64(7),
        one.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
        one.clone(),
        z.clone(),
        stock,
        one,
        z.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
        z.clone(),
        Nat::from_u64(2),
        z.clone(),
        z,
    ];
    (entry, n.add_u64(21))
}

#[test]
fn fb_guard_cut_returns_partial_small_and_2p96() {
    let (ir, order) = build_ir(&clipped_guard_cut_nodes());
    let sv10 = pos(&order, 10);
    let mut pool = Pool::default();

    for n_u64 in [20u64, 37, 80, 200] {
        let (orig, steps) = clipped_entry(&Nat::from_u64(n_u64), false);
        let init = remap_nat(&orig, &order);
        let st_u64 = steps.to_u64().unwrap();
        assert_matches_literal(&mut pool, &ir, &init, st_u64, Some(sv10));
        assert_matches_literal(&mut pool, &ir, &init, st_u64, None);
    }

    let n = pow2(96);
    let (orig, steps) = clipped_entry(&n, false);
    let init = remap_nat(&orig, &order);
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &init, &steps, Some(sv10)).unwrap();
    let elapsed = t0.elapsed();
    let half_n = n.div_rem_u64(2).0;
    assert!(res.terminated);
    assert_eq!(res.steps, half_n);
    assert_eq!(res.first_zero, StopResult::Found(half_n.clone()));
    assert_eq!(res.values[sv10], Nat::ZERO);
    assert_eq!(res.values[pos(&order, 0)], n.add_ref(&half_n));
    assert_eq!(res.values[pos(&order, 2)], Nat::from_u64(2));
    assert_eq!(res.values[pos(&order, 9)], n.add_u64(7));
    assert_eq!(res.values[pos(&order, 13)], n.add_u64(3));
    let ceiling = crate::lean_batch::perf_ceiling_u128(200);
    assert!(
        elapsed.as_millis() < ceiling,
        "fb_guard_cut_returns_partial too slow: {elapsed:?} (ceiling {ceiling}ms)"
    );
}

#[test]
fn fb_large_interior_cut_replenish_small_and_2p96() {
    let (ir, order) = build_ir(&clipped_guard_cut_nodes());
    let sv10 = pos(&order, 10);
    let mut pool = Pool::default();

    for n_u64 in [10u64, 20, 35, 50] {
        let (orig, steps) = clipped_entry(&Nat::from_u64(n_u64), true);
        let init = remap_nat(&orig, &order);
        let st_u64 = steps.to_u64().unwrap();
        assert_matches_literal(&mut pool, &ir, &init, st_u64, Some(sv10));
        assert_matches_literal(&mut pool, &ir, &init, st_u64, None);
    }

    let n = pow2(96);
    let (orig, steps) = clipped_entry(&n, true);
    let init = remap_nat(&orig, &order);
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &init, &steps, Some(sv10)).unwrap();
    let elapsed = t0.elapsed();
    let n2 = n.mul_ref(&n);
    assert!(res.terminated);
    assert_eq!(res.steps, n);
    assert_eq!(res.first_zero, StopResult::Found(n.clone()));
    assert_eq!(res.values[sv10], Nat::ZERO);
    assert_eq!(res.values[pos(&order, 0)], n.add_ref(&n).add_u64(1));
    assert_eq!(res.values[pos(&order, 2)], n);
    assert_eq!(res.values[pos(&order, 9)], n2.add_u64(7));
    assert_eq!(res.values[pos(&order, 13)], n2.add_u64(3));
    let ceiling = crate::lean_batch::perf_ceiling_u128(200);
    assert!(
        elapsed.as_millis() < ceiling,
        "fb_large_interior_cut_replenish too slow: {elapsed:?} (ceiling {ceiling}ms)"
    );
}

#[test]
fn fb_root_samples_nested_small_and_2p96() {
    let (ir, order) = build_ir(&root_nested_nodes());
    let sv9 = pos(&order, 9);
    let mut pool = Pool::default();

    for n_u64 in [20u64, 50, 100, 180] {
        let (orig, steps) = root_nested_entry(&Nat::from_u64(n_u64));
        let init = remap_nat(&orig, &order);
        let st_u64 = steps.to_u64().unwrap();
        assert_matches_literal(&mut pool, &ir, &init, st_u64, Some(sv9));
        assert_matches_literal(&mut pool, &ir, &init, st_u64, None);
    }

    let n = pow2(96);
    let (orig, steps) = root_nested_entry(&n);
    let init = remap_nat(&orig, &order);
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &init, &steps, Some(sv9)).unwrap();
    let elapsed = t0.elapsed();
    assert!(res.terminated);
    assert_eq!(res.steps, n);
    assert_eq!(res.first_zero, StopResult::Found(n.clone()));
    assert_eq!(res.values[sv9], Nat::ZERO);
    assert_eq!(
        res.values[pos(&order, 0)],
        n.mul_ref(&Nat::from_u64(2)).add_u64(4)
    );
    let ceiling = crate::lean_batch::perf_ceiling_u128(200);
    assert!(
        elapsed.as_millis() < ceiling,
        "fb_root_samples_nested too slow: {elapsed:?} (ceiling {ceiling}ms)"
    );
}

#[test]
fn oneshot_guard_cut_clip_and_post_cut_regime() {
    // Call 0 has BOTH a retained core row (5->6, 6->5 + timer replenish) and an independent
    // guard-debit payload on guard=2 that is NOT replenished in ordinary rows.
    // Once guard=2 hits 0 mid-pass, Call 0 stops firing and the remaining horizon finishes cleanly.
    let body = vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3), cp2(7, 8, 9), mv(9, 7)];
    let nodes = vec![
        call(0, &[2], &[1], body),
        mv(1, 0),
        cp2(8, 0, 10),
        cp2(11, 12, 13),
        mv(13, 11),
    ];
    let (ir, order) = build_ir(&nodes);
    let mut pool = Pool::default();

    for guard_init in [7u64, 15, 25, 42] {
        let mut orig = vec![Nat::ZERO; 14];
        orig[0] = Nat::from_u64(3);
        orig[2] = Nat::from_u64(guard_init);
        orig[3] = Nat::ONE;
        orig[7] = Nat::ONE;
        orig[11] = Nat::ONE;
        let init = remap_nat(&orig, &order);
        assert_matches_literal(&mut pool, &ir, &init, 40, Some(pos(&order, 2)));
        assert_matches_literal(&mut pool, &ir, &init, 40, None);
    }

    // Large guard cut with n = 2^64 (linear timer growth -> quadratic ticks until guard cut).
    let n = pow2(64);
    let mut orig = vec![Nat::ZERO; 14];
    orig[0] = Nat::from_u64(3);
    orig[2] = n.clone();
    orig[3] = Nat::ONE;
    orig[7] = Nat::ONE;
    orig[11] = Nat::ONE;
    let init = remap_nat(&orig, &order);
    let steps = n.add_u64(100);
    let res = pool
        .evaluate(&ir, &init, &steps, Some(pos(&order, 2)))
        .unwrap();
    assert!(res.terminated);
    assert_eq!(res.values[pos(&order, 2)], Nat::ZERO);
    // Ticks per pass k (0-indexed): 3, 6, 12... wait: v8 gets 1 per tick -> timer doubles!
    // Verify with a constant-rate guard cut at 2^96 too:
    let body_const = vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3), cp2(6, 7, 8), mv(8, 6)];
    let nodes_const = vec![
        call(0, &[2], &[1], body_const),
        mv(1, 0),
        mv(7, 9),
        cp2(10, 0, 11),
        mv(11, 10),
    ];
    let (ir2, ord2) = build_ir(&nodes_const);
    for g0 in [10u64, 21, 50] {
        let mut o2 = vec![Nat::ZERO; 12];
        o2[0] = Nat::from_u64(2);
        o2[2] = Nat::from_u64(g0);
        o2[3] = Nat::ONE;
        o2[6] = Nat::ONE;
        o2[10] = Nat::ONE;
        let i2 = remap_nat(&o2, &ord2);
        assert_matches_literal(&mut pool, &ir2, &i2, 30, Some(pos(&ord2, 2)));
        assert_matches_literal(&mut pool, &ir2, &i2, 30, None);
    }
    let big_g = pow2(96);
    let mut o2 = vec![Nat::ZERO; 12];
    o2[0] = Nat::from_u64(2);
    o2[2] = big_g.clone();
    o2[3] = Nat::ONE;
    o2[6] = Nat::ONE;
    o2[10] = Nat::ONE;
    let i2 = remap_nat(&o2, &ord2);
    let res2 = pool
        .evaluate(&ir2, &i2, &big_g, Some(pos(&ord2, 2)))
        .unwrap();
    assert!(res2.terminated);
    assert_eq!(res2.values[pos(&ord2, 2)], Nat::ZERO);
    assert_eq!(res2.values[pos(&ord2, 5)], big_g);

    // Run PAST the guard cut without stopping on guard=2: exercises both pre-cut and post-cut
    // pieces across 2^96 scale (Call 0 becomes dormant after v2 hits 0, while v0 keeps growing).
    let res2_past = pool.evaluate(&ir2, &i2, &big_g.add_u64(500), None).unwrap();
    assert!(!res2_past.terminated);
    assert_eq!(res2_past.values[pos(&ord2, 2)], Nat::ZERO);
    assert_eq!(res2_past.values[pos(&ord2, 5)], big_g);
    assert_eq!(res2_past.values[pos(&ord2, 9)], big_g);
}

#[test]
fn boundary_delta_tie_soundness_driver_only_and_sign_change() {
    // 1. Driver-only region (no stock_debit payload): relies directly on boundary delta tie fix
    //    in inductive.rs / l2_compose.rs!
    let guard_debit = vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3)];
    let driver = vec![
        call(0, &[2], &[1], guard_debit),
        mv(1, 6),
        cp2(5, 2, 0),
        cp2(7, 0, 8),
        mv(8, 7),
    ];
    let (ir, order) = build_ir(&driver);
    let mut pool = Pool::default();
    for (v0, v2) in [(25u64, 2u64), (30, 15)] {
        let mut orig = vec![Nat::ZERO; 9];
        orig[0] = Nat::from_u64(v0);
        orig[2] = Nat::from_u64(v2);
        orig[3] = Nat::ONE;
        orig[7] = Nat::ONE;
        let init = remap_nat(&orig, &order);
        assert_matches_literal(&mut pool, &ir, &init, 40, None);
    }
    let n = pow2(96);
    let mut orig = vec![Nat::ZERO; 9];
    orig[0] = n.add_u64(1);
    orig[2] = n.clone();
    orig[3] = Nat::ONE;
    orig[7] = Nat::ONE;
    let init = remap_nat(&orig, &order);
    let res = pool.evaluate(&ir, &init, &n, None).unwrap();
    assert_eq!(res.values[pos(&order, 6)], n.mul_ref(&n));
    assert_eq!(res.values[pos(&order, 0)], n.add_ref(&n).add_u64(1));

    // 2. Sign-changing delta across outer pass k: v2 decreases by 1 each outer pass while v3=10,
    //    crossing v2 == v3 at k=5 and flipping sign after! Must match literal oracle 100%.
    let sign_flip = vec![
        call(0, &[], &[], vec![r(&[2, 3], &[], &[4, 5]), mv(4, 3)]),
        cp2(5, 2, 0),
        r(&[2, 6], &[], &[7]),
        mv(7, 6),
        cp2(8, 0, 9),
        mv(9, 8),
    ];
    let (ir_sf, ord_sf) = build_ir(&sign_flip);
    let mut orig_sf = vec![Nat::ZERO; 10];
    orig_sf[0] = Nat::from_u64(3);
    orig_sf[2] = Nat::from_u64(15);
    orig_sf[3] = Nat::from_u64(10);
    orig_sf[6] = Nat::ONE;
    orig_sf[8] = Nat::ONE;
    let init_sf = remap_nat(&orig_sf, &ord_sf);
    assert_matches_literal(&mut pool, &ir_sf, &init_sf, 40, Some(pos(&ord_sf, 2)));
    assert_matches_literal(&mut pool, &ir_sf, &init_sf, 40, None);
}
