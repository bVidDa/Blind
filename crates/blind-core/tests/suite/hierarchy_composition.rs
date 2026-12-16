use blind_bigint::{Nat, SignedInt};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::NatMatrix;
use blind_core::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use blind_core::hierarchy::summary::quotient::ProjCycleShape;
use blind_core::hierarchy::summary::{
    alpha_normalize, apply_unipotent_poly_timer, eval_guarded_d0_const_timer,
    eval_pure_d0_tree_const_timer_cached, eval_pure_d0_tree_poly_timer_cached,
    is_unipotent_order_three, quotient_key, step_flat_delta_call_symbolic, QuotientSummary,
};
use blind_core::l0::dynamic::NewtonPoly;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalResult, Pool, PoolConfig, StopResult};
use blind_ir::{CompactOp, IrHash, RegionIr, RegionItem};
use rustc_hash::FxHashSet;
use std::sync::Arc;

fn r(src: &[u32], g: &[u32], dst: &[u32]) -> Node {
    Node::Ordinary(Row::new(src, g, dst))
}
fn e(s: u32, d: u32) -> Node {
    r(&[s], &[], &[d])
}
fn e2(s: u32, d1: u32, d2: u32) -> Node {
    r(&[s], &[], &[d1, d2])
}
fn c(t: &[u32], g: &[u32], cnt: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(t, g, cnt),
        body,
    }
}
fn cyc2(a: u32, b: u32) -> Vec<Node> {
    vec![e(a, b), e(b, a)]
}
fn cyc3(a: u32, b: u32, d: u32) -> Vec<Node> {
    vec![e(a, b), e(b, d), e(d, a)]
}
fn build_ir(nodes: &[Node]) -> (Arc<RegionIr>, Vec<u32>) {
    let (pid, order) = encode(nodes, &Limits::default()).unwrap();
    (
        Pool::default()
            .analyze(&pid, &Limits::default(), None)
            .unwrap(),
        order,
    )
}
fn remap(orig: &[u64], order: &[u32]) -> Vec<Nat> {
    order
        .iter()
        .map(|&o| Nat::from_u64(orig[o as usize]))
        .collect()
}
fn pos(order: &[u32], orig_v: u32) -> usize {
    order.iter().position(|&o| o == orig_v).unwrap()
}
fn np(c: &[i64], deg: usize) -> NewtonPoly {
    let mut v = vec![SignedInt::ZERO; deg + 1];
    for (i, &x) in c.iter().enumerate() {
        v[i] = SignedInt::from_i64(x);
    }
    NewtonPoly { c: v }
}
fn eq_lit(pool: &mut Pool, ir: &RegionIr, init: &[Nat], t: u64, sv: Option<usize>) -> EvalResult {
    let s = Nat::from_u64(t);
    let f = pool.evaluate(ir, init, &s, sv).unwrap();
    let l = eval_region_literal(ir, init, &s, sv, &pool.config().bit_budget).unwrap();
    assert_eq!(
        (&f.values, &f.steps, f.terminated),
        (&l.values, &l.steps, l.terminated)
    );
    if matches!(l.first_zero, StopResult::Found(_)) {
        assert_eq!(f.first_zero, l.first_zero);
    }
    f
}

#[test]
fn child_summary_and_guard_flow_wired_in_step_region() {
    let mut pool = Pool::default();
    let tree = vec![
        c(&[10], &[], &[11], cyc3(0, 1, 2)),
        c(
            &[12],
            &[],
            &[13],
            vec![r(&[3], &[4], &[5]), e(4, 6), e(6, 4)],
        ),
    ];
    let (ir, ord) = build_ir(&tree);
    let init = remap(&[1, 2, 3, 5, 1, 0, 0, 0, 0, 0, 100, 0, 50, 0], &ord);
    let res = eq_lit(&mut pool, &ir, &init, 1, None);
    assert_eq!(
        (&res.values[pos(&ord, 11)], &res.values[pos(&ord, 13)]),
        (&Nat::from_u64(100), &Nat::from_u64(50))
    );
    assert!(pool.stats().summary_misses >= 1 && pool.stats().guard_face_misses >= 1);
    let _ = eq_lit(&mut pool, &ir, &init, 2, None);
    assert!(pool.stats().summary_hits >= 1 && pool.stats().guard_face_hits >= 1);
}

#[test]
fn autonomous_payment_accumulation_and_early_stop() {
    let mut pool = Pool::default();
    let tree = vec![
        c(&[3], &[], &[4], cyc3(0, 1, 2)),
        e2(5, 3, 6),
        e(6, 5),
        r(&[7, 8], &[], &[9]),
        e(9, 8),
    ];
    let (ir, ord) = build_ir(&tree);
    let init = remap(&[10, 20, 30, 5, 2, 1, 0, 12, 1, 0], &ord);
    let r1 = eq_lit(&mut pool, &ir, &init, 50, Some(pos(&ord, 7)));
    assert!(
        r1.terminated
            && r1.steps == Nat::from_u64(12)
            && r1.values[pos(&ord, 4)] == Nat::from_u64(18)
    );

    let r2 = eq_lit(
        &mut pool,
        &ir,
        &remap(&[10, 20, 30, 0, 7, 0, 0, 5, 1, 0], &ord),
        10,
        None,
    );
    assert_eq!(
        (&r2.values[pos(&ord, 4)], &r2.values[pos(&ord, 0)]),
        (&Nat::from_u64(7), &Nat::from_u64(10))
    );

    let big = remap(&[10, 20, 30, 5, 0, 1, 0, 10_000_000, 1, 0], &ord);
    let r3 = pool
        .evaluate(&ir, &big, &Nat::from_u64(1_000_000), None)
        .unwrap();
    assert_eq!(r3.values[pos(&ord, 4)], Nat::from_u64(1_000_004));

    let mix = vec![
        c(&[3], &[], &[], cyc3(0, 1, 2)),
        e2(5, 3, 6),
        e(6, 5),
        c(&[8], &[7], &[9], cyc2(10, 11)),
        e2(12, 8, 13),
        e(13, 12),
        r(&[7, 14], &[], &[15]),
        e(15, 14),
    ];
    let (ir_m, ord_m) = build_ir(&mix);
    let _ = eq_lit(
        &mut pool,
        &ir_m,
        &remap(&[1, 2, 3, 2, 0, 1, 0, 15, 2, 0, 5, 0, 2, 0, 1, 0], &ord_m),
        25,
        Some(pos(&ord_m, 7)),
    );
}

#[test]
fn nested_l1_l2_l3_hierarchy_matches_literal() {
    let mut pool = Pool::default();
    let l1 = vec![
        c(&[1], &[], &[], vec![e2(11, 0, 12), e(12, 11)]),
        e2(2, 1, 3),
        e(3, 2),
    ];
    let l2 = vec![c(&[4], &[], &[], l1), e2(5, 4, 6), e(6, 5)];
    let tree = vec![c(&[7], &[], &[10], l2), e2(8, 7, 9), e(9, 8)];
    let (ir, ord) = build_ir(&tree);
    assert_eq!(ir.depth, 3);
    let init = remap(&[0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0, 1, 0], &ord);
    for t in [1, 4, 15] {
        let _ = eq_lit(&mut pool, &ir, &init, t, None);
    }
    let big = pool
        .evaluate(&ir, &init, &Nat::from_u64(1000), Some(pos(&ord, 11)))
        .unwrap();
    assert!(big.first_zero == StopResult::Never && !big.values[pos(&ord, 0)].is_zero());
}

#[test]
fn guarded_pured0_child_induction_and_never_proof() {
    let mut pool = Pool::default();
    let body = vec![e(0, 10), e(10, 0), e2(1, 2, 4), e(4, 1)];
    let tree = vec![
        c(&[3], &[0], &[9], body),
        e2(5, 3, 6),
        e(6, 5),
        r(&[7, 2], &[], &[8]),
        e(8, 2),
    ];
    let (ir, ord) = build_ir(&tree);
    let init = remap(&[1, 1, 0, 12, 0, 12, 0, 100_000, 0, 0, 0], &ord);
    let (sv0, sv7) = (pos(&ord, 0), pos(&ord, 7));
    let _ = eq_lit(&mut pool, &ir, &init, 30, Some(sv0));
    let _ = eq_lit(&mut pool, &ir, &init, 30, Some(sv7));
    let nev = pool
        .evaluate(&ir, &init, &Nat::from_u64(1_000_000), Some(sv0))
        .unwrap();
    assert_eq!(
        (&nev.first_zero, &nev.values[pos(&ord, 9)]),
        (&StopResult::Never, &Nat::from_u64(12_000_000))
    );

    let early = vec![
        c(&[3], &[0], &[9], vec![e(0, 1), e(1, 2)]),
        e2(5, 3, 6),
        e(6, 5),
        e(7, 0),
    ];
    let (ir_e, ord_e) = build_ir(&early);
    let init_e = remap(&[1, 0, 0, 12, 0, 12, 0, 1, 0, 0], &ord_e);
    for t in [1, 5, 25] {
        let _ = eq_lit(&mut pool, &ir_e, &init_e, t, Some(pos(&ord_e, 2)));
    }
}

#[test]
fn period2_hierarchical_loop_and_brent_observer_cycle() {
    let mut pool = Pool::default();
    let t2 = vec![
        c(&[4], &[0], &[7], cyc2(2, 12)),
        e2(5, 4, 6),
        e(6, 5),
        e(0, 10),
        e(1, 0),
        e(10, 1),
        r(&[8, 9], &[], &[11]),
        e(11, 9),
    ];
    let (ir2, ord2) = build_ir(&t2);
    let mut orig2 = [1, 0, 1, 0, 3, 3, 0, 0, 50, 1, 0, 0, 0];
    let init2 = remap(&orig2, &ord2);
    let (sv8, sv2) = (pos(&ord2, 8), pos(&ord2, 2));
    let _ = eq_lit(&mut pool, &ir2, &init2, 31, None);
    let _ = eq_lit(&mut pool, &ir2, &init2, 100, Some(sv8));
    let r2n = pool
        .evaluate(&ir2, &init2, &Nat::from_u64(1_000_000), Some(sv2))
        .unwrap();
    assert_eq!(
        (&r2n.first_zero, &r2n.values[pos(&ord2, 7)]),
        (&StopResult::Never, &Nat::from_u64(2_999_997))
    );
    orig2[8] = 49;
    let r2o = eq_lit(&mut pool, &ir2, &remap(&orig2, &ord2), 200, Some(sv8));
    assert!(r2o.terminated && r2o.steps == Nat::from_u64(49));

    let t3 = vec![
        c(&[4], &[0], &[7], cyc2(3, 11)),
        e2(5, 4, 6),
        e(6, 5),
        e(0, 10),
        e(1, 0),
        e(2, 1),
        e(10, 2),
    ];
    let (ir3, ord3) = build_ir(&t3);
    let init3 = remap(&[1, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0], &ord3);
    let sv3 = pos(&ord3, 3);
    let _ = eq_lit(&mut pool, &ir3, &init3, 55, Some(sv3));
    let r3 = pool
        .evaluate(&ir3, &init3, &Nat::from_u64(3_000_001), Some(sv3))
        .unwrap();
    assert_eq!(
        (&r3.first_zero, &r3.values[pos(&ord3, 7)]),
        (&StopResult::Never, &Nat::from_u64(6_000_002))
    );
}

#[test]
fn unipotent_order_three_and_poly_timer_composition() {
    let mk =
        |n, v: &[u64]| NatMatrix::from_dense(n, n, v.iter().copied().map(Nat::from_u64).collect());
    assert!(is_unipotent_order_three(&NatMatrix::identity(3)));
    let ord3 = mk(3, &[1, 1, 0, 0, 1, 1, 0, 0, 1]);
    assert!(is_unipotent_order_three(&ord3));
    assert!(!is_unipotent_order_three(&mk(
        4,
        &[1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1]
    )));

    let out = apply_unipotent_poly_timer(
        &ord3,
        &[np(&[0], 3), np(&[1], 3), np(&[1], 3)],
        &np(&[1, 1], 3),
        3,
    )
    .unwrap();
    for k in 0u64..=5 {
        assert_eq!(
            out[0].eval(&Nat::from_u64(k)),
            SignedInt::from_i64(((k + 1) * (k + 2) / 2) as i64)
        );
    }
    let mut pool = Pool::default();
    let body = vec![e2(1, 3, 4), e(3, 0), e(4, 1), e2(2, 1, 5), e(5, 2)];
    let tree = vec![
        c(&[6], &[], &[], body),
        e2(7, 6, 8),
        e(8, 7),
        e2(9, 7, 10),
        e(10, 9),
        r(&[11, 2], &[], &[12]),
        e(12, 2),
    ];
    let (ir, ord) = build_ir(&tree);
    let init = remap(&[0, 1, 1, 0, 0, 0, 1, 2, 0, 1, 0, 20, 0], &ord);
    for t in [1, 5, 12, 25] {
        let _ = eq_lit(&mut pool, &ir, &init, t, Some(pos(&ord, 2)));
    }
    let big = pool
        .evaluate(&ir, &init, &Nat::from_u64(10_000), Some(pos(&ord, 2)))
        .unwrap();
    assert!(big.first_zero == StopResult::Never && !big.values[pos(&ord, 0)].is_zero());
}

#[test]
fn guarded_flat_child_constant_timer_induction() {
    let mut pool = Pool::default();
    let body = vec![
        r(&[1], &[2], &[10]),
        e2(10, 1, 0),
        e(2, 11),
        e(12, 2),
        e(11, 12),
    ];
    let tree = vec![
        c(&[3], &[], &[9], body),
        e2(5, 3, 6),
        e(6, 5),
        r(&[7, 1], &[], &[8]),
        e(8, 1),
    ];
    let (ir, ord) = build_ir(&tree);
    let init = remap(&[0, 1, 1, 20, 0, 20, 0, 50, 0, 0, 0, 0, 0], &ord);
    for t in [1, 5, 25, 60] {
        let _ = eq_lit(&mut pool, &ir, &init, t, Some(pos(&ord, 1)));
    }
    let rb = pool
        .evaluate(&ir, &init, &Nat::from_u64(100_000), Some(pos(&ord, 1)))
        .unwrap();
    assert_eq!(
        (
            &rb.first_zero,
            &rb.values[pos(&ord, 0)],
            &rb.values[pos(&ord, 9)]
        ),
        (
            &StopResult::Never,
            &Nat::from_u64(1_000_000),
            &Nat::from_u64(2_000_000)
        )
    );
}

#[test]
fn hier_cache_and_quotient_descriptors_evict_under_ram_budget() {
    let mut pool = Pool::new(PoolConfig {
        max_ram_bytes: 2500,
        ..Default::default()
    });
    for i in 1u8..=12 {
        let h = IrHash([i; 16]);
        let tree = vec![c(&[10 + i as u32], &[], &[11 + i as u32], cyc2(0, 1))];
        pool.get_or_build_quotient_summary(&build_ir(&tree).0);
        pool.get_or_build_lower_plan(h, 1, || None);
        pool.get_or_build_proj_cycle_shape(h, || {
            Some(ProjCycleShape {
                live_mask: 1,
                exact_mask: 1,
                coords: vec![0; 64],
            })
        });
        pool.insert_proj_cycle_trace(h, 0, smallvec::smallvec![], None);
        assert!(pool.stats().tracked_bytes <= 2500);
    }
    assert!(pool.stats().evictions > 0);
    let (sc, tc, gc, lc, pc) = pool.quotient_cache_counts();
    assert_eq!((tc, gc), (0, 0));
    assert!(sc <= 12 && lc <= 12 && pc <= 12);
}

#[test]
fn quotient_key_collapses_alpha_renaming_and_component_permutation() {
    let t1 = vec![
        c(&[10], &[], &[11], cyc3(0, 1, 2)),
        c(&[12], &[], &[13], cyc2(3, 4)),
    ];
    let t2 = vec![
        c(&[90], &[], &[91], cyc2(7, 8)),
        c(&[80], &[], &[81], cyc3(4, 5, 6)),
    ];
    let t3 = vec![c(&[10], &[], &[11], cyc2(0, 1))];
    let ((ir1, _), (ir2, _), (ir3, _)) = (build_ir(&t1), build_ir(&t2), build_ir(&t3));
    assert_ne!(ir1.ir_hash, ir2.ir_hash);
    assert_eq!(quotient_key(&ir1), quotient_key(&ir2));
    assert_eq!(alpha_normalize(&ir1).canon_to_orig.len(), ir1.width);
    assert_ne!(quotient_key(&ir1), quotient_key(&ir3));

    let mut pool = Pool::default();
    pool.warm_quotient_tree(&ir1);
    let misses = pool.stats().summary_misses;
    let (_, s2) = pool.get_or_build_quotient_summary(&ir2);
    assert!(matches!(s2, QuotientSummary::PureD0Tree { .. }) && pool.stats().summary_hits >= 1);
    assert_eq!(pool.stats().summary_misses, misses);
}

#[test]
fn pure_d0_tree_const_and_poly_timer_caching() {
    let c_b = c(&[15], &[], &[16], vec![e(10, 11)]);
    let f = vec![e2(1, 0, 2), e(2, 1)];
    let (mut t1, mut t2) = (f.clone(), vec![c_b.clone()]);
    t1.push(c_b);
    t2.extend(f);
    let ((ir1, o1), (ir2, o2)) = (build_ir(&t1), build_ir(&t2));
    assert_ne!(ir1.ir_hash, ir2.ir_hash);
    assert_eq!(quotient_key(&ir1), quotient_key(&ir2));

    let mut pool = Pool::default();
    let (mut s1, mut s2) = (vec![np(&[0], 2); ir1.width], vec![np(&[0], 2); ir2.width]);
    s1[pos(&o1, 1)] = np(&[3], 2);
    s2[pos(&o2, 1)] = np(&[3], 2);

    let (mut ks1, mut ks2, cap, b4) = (None, None, Nat::from_u64(100), Nat::from_u64(4));
    let (out1, ex1) =
        eval_pure_d0_tree_const_timer_cached(&mut pool, &ir1, &s1, &b4, None, &mut ks1, &cap, 2)
            .unwrap();
    let misses = pool.stats().summary_misses;
    let (out2, ex2) =
        eval_pure_d0_tree_const_timer_cached(&mut pool, &ir2, &s2, &b4, None, &mut ks2, &cap, 2)
            .unwrap();
    assert_eq!(
        (ex1, ex2, &out1[pos(&o1, 0)]),
        (b4.clone(), b4, &out2[pos(&o2, 0)])
    );
    assert!(pool.stats().summary_hits >= 1 && pool.stats().summary_misses == misses);

    let poly_out = eval_pure_d0_tree_poly_timer_cached(
        &mut pool,
        &ir2,
        &s2,
        &np(&[1, 2], 2),
        None,
        &mut ks2,
        &cap,
        2,
    )
    .unwrap();
    assert_eq!(
        poly_out[pos(&o2, 0)].eval(&Nat::from_u64(3)),
        SignedInt::from_i64(21)
    );
}

#[test]
fn guarded_d0_leaf_matrix_cache_shares_across_pids() {
    let b1 = vec![r(&[0], &[2], &[3]), e(4, 5), e(5, 4), r(&[3], &[], &[0, 2])];
    let b2 = vec![r(&[0], &[2], &[3]), e(4, 5), r(&[3], &[], &[0, 2]), e(5, 4)];
    let (ir1, _) = build_ir(&[c(&[1], &[], &[6], b1)]);
    let (ir2, _) = build_ir(&[c(&[1], &[], &[6], b2)]);
    let child_of = |ir: &RegionIr| match &ir.items[0] {
        RegionItem::CallNode { child, .. } => Arc::clone(child),
        _ => panic!(),
    };
    let (ch1, ch2) = (child_of(&ir1), child_of(&ir2));
    assert_ne!(ch1.ir_hash, ch2.ir_hash);
    let mut pool = Pool::default();
    let sub: Vec<_> = (0..ch1.width).map(|i| np(&[i as i64 + 1], 1)).collect();
    let (mut ks1, mut ks2, cap, b5) = (None, None, Nat::from_u64(50), Nat::from_u64(5));
    let _ =
        eval_guarded_d0_const_timer(&mut pool, &ch1, &sub, &b5, None, &mut ks1, &cap, 1).unwrap();
    let hb = pool.stats().guard_face_hits;
    let res2 =
        eval_guarded_d0_const_timer(&mut pool, &ch2, &sub, &b5, None, &mut ks2, &cap, 1).unwrap();
    assert!(pool.stats().guard_face_hits > hb && res2.1 == b5);
}

#[test]
fn affine_delta_symbolic_generalized_cases() {
    let ops = [CompactOp::from_slices(&[0, 1], &[], &[2, 1])];
    let (cap, mut ks) = (Nat::from_u64(20), None);
    let s_const = [np(&[10, 1], 2), np(&[2], 2), np(&[0], 2)];
    let (out, done) =
        step_flat_delta_call_symbolic(&ops, &s_const, None, &np(&[2, 1], 2), &mut ks, &cap)
            .unwrap();
    assert_eq!(
        (done, out[2].eval(&Nat::from_u64(1))),
        (np(&[2, 1], 2), SignedInt::from_i64(6))
    );

    let s_trans = [np(&[1], 2), np(&[3], 2), np(&[0], 2)];
    let (o_t, _) =
        step_flat_delta_call_symbolic(&ops, &s_trans, None, &np(&[3, 1], 2), &mut ks, &cap)
            .unwrap();
    assert_eq!(o_t[2].eval(&Nat::from_u64(2)), SignedInt::from_i64(1));

    let op1 = [CompactOp::from_slices(&[0], &[], &[1])];
    let (o_ex, done_ex) = step_flat_delta_call_symbolic(
        &op1,
        &[np(&[1], 1), np(&[0], 1)],
        Some(0),
        &np(&[5], 1),
        &mut ks,
        &cap,
    )
    .unwrap();
    assert_eq!((done_ex, &o_ex[0]), (np(&[1], 1), &np(&[0], 1)));

    let s_neg = [np(&[5], 2), np(&[2], 2), np(&[0], 2)];
    assert!(
        step_flat_delta_call_symbolic(&ops, &s_neg, Some(0), &np(&[4], 2), &mut ks, &cap).is_none()
    );
}

fn corpus_tree(fam: u32, tag: u32) -> Vec<Node> {
    let mut v = match fam {
        0 => vec![
            c(
                &[3],
                &[0],
                &[9],
                vec![e(0, 10), e(10, 0), e2(1, 2, 4), e(4, 1)],
            ),
            e2(5, 3, 6),
            e(6, 5),
            r(&[7, 2], &[], &[8]),
            e(8, 2),
        ],
        1 => vec![
            c(
                &[3],
                &[],
                &[9],
                vec![
                    r(&[1], &[2], &[10]),
                    e2(10, 1, 0),
                    e(2, 11),
                    e(11, 12),
                    e(12, 2),
                ],
            ),
            e2(5, 3, 6),
            e(6, 5),
            r(&[7, 1], &[], &[8]),
            e(8, 1),
        ],
        2 => {
            let l2 = vec![
                c(
                    &[4],
                    &[0],
                    &[],
                    vec![e(0, 1), e(1, 0), e2(2, 11, 12), e(12, 2)],
                ),
                e2(5, 4, 6),
                e(6, 5),
            ];
            vec![
                c(&[7], &[], &[10], l2),
                e2(8, 7, 9),
                e(9, 8),
                r(&[13, 11], &[], &[14]),
                e(14, 11),
            ]
        }
        3 => vec![
            c(&[4], &[0], &[7], cyc2(2, 12)),
            e2(5, 4, 6),
            e(6, 5),
            e(0, 10),
            e(1, 0),
            e(10, 1),
            r(&[8, 9], &[], &[11]),
            e(11, 9),
        ],
        _ => vec![
            c(&[3], &[], &[4], cyc3(0, 1, 2)),
            c(&[8], &[7], &[9], cyc2(10, 11)),
            e2(5, 3, 6),
            e(6, 5),
            e2(12, 8, 13),
            e(13, 12),
            r(&[7, 14], &[], &[15]),
            e(15, 14),
            r(&[16, 0], &[], &[17]),
            e(17, 0),
        ],
    };
    for bit in 0..7u32 {
        let x = 20 + bit * 2;
        v.push(e(x, x + 1));
        if (tag >> bit) & 1 == 1 {
            v.push(e(x + 1, x));
        }
    }
    v
}

#[test]
fn corpus_500_general_hierarchical_quotient_reuse_and_literal_parity() {
    let mut pool = Pool::default();
    let (mut pids, mut items) = (FxHashSet::default(), Vec::with_capacity(500));
    for idx in 0u32..500 {
        let (pid, _) = encode(&corpus_tree(idx % 5, idx / 5), &Limits::default()).unwrap();
        assert!(pids.insert(pid.clone()), "dup pid at idx={idx}");
        let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
        assert!(
            ir.has_calls && classify_hierarchy_kind(&ir) == HierarchyClass::GeneralHierarchical
        );
        let init: Vec<_> = (0..ir.width)
            .map(|w| Nat::from_u64(((w as u32 + idx) % 5 + 10) as u64))
            .collect();
        items.push((ir, init));
    }
    let (budget, t) = (pool.config().bit_budget, Nat::from_u64(18));
    for (idx, (ir, init)) in items.iter().enumerate() {
        pool.warm_quotient_tree(ir);
        let fast = pool.evaluate(ir, init, &t, None).unwrap();
        let lit = eval_region_literal(ir, init, &t, None, &budget).unwrap();
        assert_eq!(
            (&fast.values, &fast.steps),
            (&lit.values, &lit.steps),
            "idx={idx} fam={}",
            idx % 5
        );
    }
    let st = pool.stats();
    let total = st.summary_hits + st.summary_misses;
    println!(
        "500-GH: hits={} misses={} total={} rate={:.2}% guard_hits={}",
        st.summary_hits,
        st.summary_misses,
        total,
        (st.summary_hits as f64 * 100.0) / total as f64,
        st.guard_face_hits
    );
    assert!(
        total > 0 && st.summary_hits * 100 >= 60 * total,
        "hits={} misses={}",
        st.summary_hits,
        st.summary_misses
    );
    assert!(
        st.guard_face_hits > 0,
        "expected guard_face_hits > 0, got {}",
        st.guard_face_hits
    );
}
