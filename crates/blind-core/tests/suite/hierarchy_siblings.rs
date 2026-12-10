use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::hierarchy::siblings::try_eval_coupled_siblings;
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use smallvec::SmallVec;
use std::sync::Arc;

fn sv(s: &[u32]) -> SmallVec<[u32; 2]> {
    SmallVec::from_slice(s)
}
fn nd(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(sv(s), sv(g), sv(t)))
}
fn op(s: &[u32], t: &[u32]) -> Node {
    nd(s, &[], t)
}
fn cl(t: u32, g: &[u32], c: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(sv(&[t]), sv(g), sv(c)),
        body,
    }
}
fn nv(vs: &[u64]) -> Vec<Nat> {
    vs.iter().map(|&v| Nat::from_u64(v)).collect()
}

fn compile_with_order(nodes: &[Node], orig_init: &[u64]) -> (Arc<RegionIr>, Vec<Nat>, Vec<usize>) {
    let (pid, order) = encode(nodes, &Limits::default()).unwrap();
    let tree = decode(&pid, &Limits::default(), None).unwrap();
    let ir = lower_tree(&tree).unwrap();
    let init: Vec<Nat> = order
        .iter()
        .map(|&o| Nat::from_u64(orig_init[o as usize]))
        .collect();
    let mut rev = vec![0usize; orig_init.len()];
    for (li, &o) in order.iter().enumerate() {
        rev[o as usize] = li;
    }
    (ir, init, rev)
}

fn assert_parity_range(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    ts: &[u64],
    svs: &[Option<usize>],
) {
    let b = pool.config().bit_budget;
    for &t in ts {
        let tn = Nat::from_u64(t);
        for &sv_opt in svs {
            let fast = pool.evaluate(ir, init, &tn, sv_opt).unwrap();
            let lit = eval_region_literal(ir, init, &tn, sv_opt, &b).unwrap();
            assert_eq!(
                fast.values, lit.values,
                "values mismatch at T={t}, sv={sv_opt:?}"
            );
            assert_eq!(
                fast.steps, lit.steps,
                "steps mismatch at T={t}, sv={sv_opt:?}"
            );
            assert_eq!(
                fast.terminated, lit.terminated,
                "term mismatch at T={t}, sv={sv_opt:?}"
            );
            match (&lit.first_zero, &fast.first_zero) {
                (StopResult::Found(a), StopResult::Found(c)) => assert_eq!(a, c),
                (StopResult::Found(_), _) | (_, StopResult::Found(_)) => {
                    panic!(
                        "Found mismatch at T={t}, sv={sv_opt:?}: fast={:?}, lit={:?}",
                        fast.first_zero, lit.first_zero
                    );
                }
                _ => {}
            }
        }
    }
}

#[test]
fn short_horizon_wide_flat_bypass_and_zero_step_pruning() {
    let mut pool = Pool::default();
    let wide = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0, 1], &[2], &[3]),
            CompactOp::from_slices(&[3], &[], &[1, 4]),
            CompactOp::from_slices(&[5], &[], &[6]),
            CompactOp::from_slices(&[6], &[], &[7]),
        ],
        8,
    );
    let init = nv(&[2, 3, 1, 0, 0, 5, 0, 0]);
    for t in 0u64..=4 {
        for sv_opt in [None, Some(0)] {
            let tn = Nat::from_u64(t);
            let fast = pool.evaluate(&wide, &init, &tn, sv_opt).unwrap();
            let lit =
                eval_region_literal(&wide, &init, &tn, sv_opt, &pool.config().bit_budget).unwrap();
            assert_eq!(
                (fast.values, fast.steps, fast.terminated),
                (lit.values, lit.steps, lit.terminated)
            );
        }
    }
    let two = region_from_flat_ops(
        vec![
            CompactOp::from_slices(&[0], &[], &[1]),
            CompactOp::from_slices(&[2], &[], &[3]),
        ],
        4,
    );
    let r0 = pool
        .evaluate(&two, &nv(&[0, 5, 10, 0]), &Nat::from_u64(10), Some(0))
        .unwrap();
    assert_eq!(
        (r0.steps, r0.terminated, &r0.values[2]),
        (Nat::ZERO, true, &Nat::from_u64(10))
    );
}

#[test]
fn pay_ring_siblings_and_clock_stop_cases() {
    let (two96, mut p) = (Nat::from_u128(1u128 << 96), Pool::default());
    let (h19, sw) = (two96.add_u64(19), |a, b, c| {
        vec![op(&[a], &[b]), op(&[c], &[a]), op(&[b], &[c])]
    });
    let fz = |p: &mut Pool, ir: &RegionIr, i: &[Nat], s: &Nat, v| {
        p.evaluate(ir, i, s, Some(v)).unwrap().first_zero
    };
    let c1 = |body| lower_tree(&[cl(0, &[], &[1], body), op(&[1], &[0])]).unwrap();
    let (even, pref) = (
        c1(sw(2, 3, 4)),
        c1(vec![op(&[2], &[3]), op(&[3], &[4]), op(&[4], &[3])]),
    );
    let b = p.config().bit_budget;
    for (ir, iv) in [(&even, [2u64, 0, 1, 0, 0]), (&pref, [1, 0, 1, 0, 0])] {
        for t in [1u64, 3, 6].map(Nat::from_u64) {
            let (f, l) = (
                p.evaluate(ir, &nv(&iv), &t, Some(2)).unwrap(),
                eval_region_literal(ir, &nv(&iv), &t, Some(2), &b).unwrap(),
            );
            assert_eq!(f.steps, l.steps);
            if matches!(l.first_zero, StopResult::Found(_)) {
                assert_eq!(f.first_zero, l.first_zero);
            }
        }
    }
    let pid404 = Nat::from_u64(404_869_981_285_672_165);
    let ir = p.analyze(&pid404, &Limits::default(), None).unwrap();
    let inp = nv(&[16385, 0, 2, 0, 1, 1, 0]);
    assert_eq!(
        p.evaluate(&ir, &inp, &h19, None).unwrap().values,
        p.evaluate(&ir, &inp, &h19, None).unwrap().values
    );
    let sib = lower_tree(&[
        cl(0, &[], &[1], sw(2, 4, 3)),
        op(&[1], &[0]),
        cl(5, &[7], &[6], vec![op(&[7], &[8, 2])]),
        nd(&[8], &[5], &[7, 9]),
        op(&[6], &[5]),
    ])
    .unwrap();
    let s_in = nv(&[171, 4, 1, 0, 0, 3, 1, 2, 0, 0]);
    let s1 = p.evaluate(&sib, &s_in, &h19, Some(2)).unwrap();
    assert_eq!(s1.first_zero, StopResult::Never);
    assert_eq!(
        s1.values,
        p.evaluate(&sib, &s_in, &h19, Some(2)).unwrap().values
    );
    for (r, i, e) in [
        (&even, [2, 0, 1, 0, 0], StopResult::Never),
        (&even, [2, 0, 0, 0, 1], StopResult::Found(Nat::ZERO)),
        (&even, [1, 0, 1, 0, 0], StopResult::Found(Nat::ONE)),
        (&pref, [1, 0, 1, 0, 0], StopResult::Found(Nat::ONE)),
    ] {
        assert_eq!(fz(&mut p, r, &nv(&i), &two96, 2), e);
    }
    let rec = lower_tree(&[
        op(&[0, 1], &[2, 3]),
        cl(2, &[], &[4], sw(5, 6, 7)),
        op(&[3], &[1]),
    ])
    .unwrap();
    let mut r_in = nv(&[0, 3, 0, 0, 9, 13, 0, 0]);
    r_in[0] = two96.add_ref(&two96).add_u64(1);
    assert_eq!(
        fz(&mut p, &rec, &r_in, &two96, 5),
        StopResult::Found(Nat::ONE)
    );
    r_in[1] = Nat::from_u64(2);
    let h_rec = two96.add_u64(1);
    assert_eq!(fz(&mut p, &rec, &r_in, &h_rec, 5), StopResult::Found(h_rec));
    let mut ev = |pid, d, iv: &[u64], s| {
        let lim = Limits {
            max_depth: Some(d),
            ..Limits::default()
        };
        let r = p.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
        fz(&mut p, &r, &nv(iv), &Nat::from_u64(s), 3)
    };
    assert_eq!(ev(9671, 1, &[2, 0, 2, 2, 1], 73), StopResult::Never);
    assert_eq!(
        ev(11607, 2, &[0, 1, 2, 1, 1], 19),
        StopResult::Found(Nat::ONE)
    );
}

#[test]
fn two_ordered_d0_siblings_shared_coords_t1e6_and_t2p96() {
    let mut pool = Pool::default();
    let (ir, init, rev) = compile_with_order(
        &[
            cl(0, &[2], &[1], vec![op(&[5], &[6]), op(&[7], &[8])]),
            cl(
                3,
                &[1],
                &[4],
                vec![nd(&[6], &[5], &[7, 9]), op(&[8], &[5, 7])],
            ),
            op(&[1], &[0]),
            op(&[4], &[3]),
            op(&[2], &[10]),
            op(&[10], &[2]),
        ],
        &[2, 0, 1, 1, 0, 3, 1, 5, 0, 0, 0],
    );
    let ts = [1, 2, 3, 4, 5, 8, 15, 31, 64];
    assert_parity_range(
        &mut pool,
        &ir,
        &init,
        &ts,
        &[None, Some(rev[5]), Some(rev[6]), Some(rev[0])],
    );

    let t1e6 = Nat::from_u64(1_000_000);
    let t2p96 = Nat::from_u128(1u128 << 96);
    for horizon in [&t1e6, &t2p96] {
        let sib_res = try_eval_coupled_siblings(&mut pool, &ir, &init, horizon, None)
            .unwrap()
            .unwrap();
        let ev_res = pool.evaluate(&ir, &init, horizon, None).unwrap();
        assert_eq!(sib_res, ev_res);
        let stop5 = try_eval_coupled_siblings(&mut pool, &ir, &init, horizon, Some(rev[5]))
            .unwrap()
            .unwrap();
        assert_eq!(stop5.first_zero, StopResult::Never);
        let stop6 = try_eval_coupled_siblings(&mut pool, &ir, &init, horizon, Some(rev[6]))
            .unwrap()
            .unwrap();
        assert_eq!(stop6.first_zero, StopResult::Never);
    }
    let (ir_hit, init_hit, rev_hit) = compile_with_order(
        &[
            cl(0, &[2], &[1], vec![op(&[5], &[6])]),
            cl(3, &[4], &[7], vec![op(&[6], &[5, 8])]),
            op(&[1], &[0]),
            op(&[7], &[3]),
            op(&[2], &[4]),
            op(&[4], &[2]),
        ],
        &[1, 0, 1, 1, 0, 3, 0, 0, 1],
    );
    let stop_hit =
        try_eval_coupled_siblings(&mut pool, &ir_hit, &init_hit, &t2p96, Some(rev_hit[5]))
            .unwrap()
            .unwrap();
    assert_eq!(stop_hit.first_zero, StopResult::Found(Nat::ONE));
    let never_hit =
        try_eval_coupled_siblings(&mut pool, &ir_hit, &init_hit, &t2p96, Some(rev_hit[8]))
            .unwrap()
            .unwrap();
    assert_eq!(never_hit.first_zero, StopResult::Never);
}

#[test]
fn three_ordered_delta_siblings_midcycle_stop_and_t1e6_t2p96() {
    let mut pool = Pool::default();
    let (ir_asym, init_asym, rev) = compile_with_order(
        &[
            cl(
                0,
                &[],
                &[2],
                vec![
                    op(&[4, 5], &[6, 8]),
                    op(&[8], &[5]),
                    op(&[4, 5], &[6, 8]),
                    op(&[8], &[5]),
                ],
            ),
            cl(2, &[], &[7], vec![op(&[9], &[10]), op(&[10], &[9])]),
            cl(1, &[], &[3], vec![op(&[6, 5], &[4, 11]), op(&[11], &[5])]),
            op(&[3], &[0]),
            op(&[7], &[1]),
        ],
        &[1, 0, 0, 0, 4, 1, 0, 0, 0, 5, 0, 0],
    );
    assert!(try_eval_coupled_siblings(
        &mut pool,
        &ir_asym,
        &init_asym,
        &Nat::from_u64(100),
        Some(rev[4])
    )
    .unwrap()
    .is_some());
    assert_parity_range(
        &mut pool,
        &ir_asym,
        &init_asym,
        &[1, 2, 4, 5, 6, 10, 100],
        &[None, Some(rev[4]), Some(rev[9])],
    );

    let mut big_init = init_asym.clone();
    big_init[rev[4]] = Nat::from_u64(100_000_000);
    let t1e6 = Nat::from_u64(1_000_000);
    let t2p96 = Nat::from_u128(1u128 << 96);
    let r_1e6 = try_eval_coupled_siblings(&mut pool, &ir_asym, &big_init, &t1e6, Some(rev[4]))
        .unwrap()
        .unwrap();
    assert_eq!(r_1e6.first_zero, StopResult::UpTo(t1e6.clone()));
    let r_1e6_val = try_eval_coupled_siblings(&mut pool, &ir_asym, &big_init, &t1e6, None)
        .unwrap()
        .unwrap();
    assert_eq!(r_1e6_val.values[rev[4]], Nat::from_u64(99_500_000));
    assert_eq!(r_1e6_val.values[rev[6]], Nat::from_u64(500_000));

    big_init[rev[4]] = Nat::from_u64(1_000_000);
    let r_stop = try_eval_coupled_siblings(&mut pool, &ir_asym, &big_init, &t2p96, Some(rev[4]))
        .unwrap()
        .unwrap();
    assert_eq!(
        r_stop.first_zero,
        StopResult::Found(Nat::from_u64(1_999_997))
    );
    let r_never = try_eval_coupled_siblings(&mut pool, &ir_asym, &big_init, &t2p96, Some(rev[9]))
        .unwrap()
        .unwrap();
    assert_eq!(r_never.first_zero, StopResult::Never);
}

#[test]
fn four_siblings_shared_target_affine_ray_and_nested_calls() {
    let mut pool = Pool::default();
    let mut orig4 = [0u64; 16];
    orig4[0] = 10_000_000;
    orig4[1] = 1;
    orig4[8] = 7;
    orig4[15] = 1;
    let (ir4_ok, init4, rev4) = compile_with_order(
        &[
            op(&[0, 1], &[2, 3]),
            op(&[2], &[12, 13]),
            op(&[12], &[4, 5]),
            op(&[13], &[6, 7]),
            op(&[3], &[1]),
            cl(4, &[], &[], vec![op(&[8], &[9, 14])]),
            cl(5, &[], &[], vec![nd(&[9], &[15], &[10, 14])]),
            cl(6, &[], &[], vec![op(&[10], &[11, 14])]),
            cl(7, &[], &[], vec![op(&[11], &[8, 14])]),
        ],
        &orig4,
    );
    assert!(
        try_eval_coupled_siblings(&mut pool, &ir4_ok, &init4, &Nat::from_u64(1_000_000), None)
            .unwrap()
            .is_some()
    );
    assert_parity_range(
        &mut pool,
        &ir4_ok,
        &init4,
        &[1, 4, 10, 70],
        &[None, Some(rev4[8]), Some(rev4[15])],
    );
    let res4_1e6 = pool
        .evaluate(&ir4_ok, &init4, &Nat::from_u64(1_000_000), None)
        .unwrap();
    assert_eq!(res4_1e6.values[rev4[0]], Nat::from_u64(9_000_000));
    assert_eq!(res4_1e6.values[rev4[8]], Nat::from_u64(7));
    assert_eq!(res4_1e6.values[rev4[14]], Nat::from_u64(28_000_000));

    let (ir_nested, init_n, rev_n) = compile_with_order(
        &[
            cl(
                0,
                &[],
                &[1],
                vec![cl(4, &[], &[7], vec![op(&[5], &[6])]), op(&[7], &[4])],
            ),
            cl(1, &[], &[0], vec![op(&[6], &[5, 8])]),
        ],
        &[1, 0, 0, 0, 1, 3, 0, 0, 0],
    );
    assert!(
        try_eval_coupled_siblings(&mut pool, &ir_nested, &init_n, &Nat::from_u64(100), None)
            .unwrap()
            .is_some()
    );
    assert_parity_range(
        &mut pool,
        &ir_nested,
        &init_n,
        &[1, 2, 4, 10, 80],
        &[None, Some(rev_n[5]), Some(rev_n[8])],
    );
    let res_n_96 = pool
        .evaluate(&ir_nested, &init_n, &Nat::from_u128(1u128 << 96), None)
        .unwrap();
    assert_eq!(res_n_96.values[rev_n[8]], Nat::from_u128((1u128 << 96) * 3));
}

#[test]
fn soundness_guardrails_reject_coupled_controller_or_oversized_cluster() {
    let mut pool = Pool::default();
    let (ctrl_writes_body, init1, rev1) = compile_with_order(
        &[
            op(&[0], &[3]),
            cl(1, &[], &[2], vec![op(&[3], &[4])]),
            cl(2, &[], &[1], vec![op(&[4], &[5])]),
        ],
        &[2, 1, 0, 0, 0, 0],
    );
    assert!(try_eval_coupled_siblings(
        &mut pool,
        &ctrl_writes_body,
        &init1,
        &Nat::from_u64(20),
        None
    )
    .unwrap()
    .is_none());
    assert_parity_range(
        &mut pool,
        &ctrl_writes_body,
        &init1,
        &[1, 5, 20],
        &[None, Some(rev1[4])],
    );

    let (body_writes_guard, init2, rev2) = compile_with_order(
        &[
            cl(0, &[2], &[1], vec![op(&[3], &[4, 2])]),
            cl(1, &[], &[0], vec![op(&[4], &[3])]),
        ],
        &[1, 0, 1, 2, 0],
    );
    assert!(try_eval_coupled_siblings(
        &mut pool,
        &body_writes_guard,
        &init2,
        &Nat::from_u64(20),
        None
    )
    .unwrap()
    .is_none());
    assert_parity_range(
        &mut pool,
        &body_writes_guard,
        &init2,
        &[1, 4, 20],
        &[None, Some(rev2[2])],
    );

    let mut items9 = Vec::new();
    for i in 0u32..9 {
        let next_t = if i + 1 < 9 { i + 1 } else { 0 };
        items9.push(cl(
            i,
            &[],
            &[next_t],
            vec![op(&[9 + i], &[9 + ((i + 1) % 9)])],
        ));
    }
    let mut orig9 = [0u64; 18];
    orig9[0] = 1;
    orig9[9] = 5;
    let (ir9, init9, rev9) = compile_with_order(&items9, &orig9);
    assert!(
        try_eval_coupled_siblings(&mut pool, &ir9, &init9, &Nat::from_u64(30), None)
            .unwrap()
            .is_none()
    );
    assert_parity_range(&mut pool, &ir9, &init9, &[1, 9, 30], &[None, Some(rev9[9])]);
}
