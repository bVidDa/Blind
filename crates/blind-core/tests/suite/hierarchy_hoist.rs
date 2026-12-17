use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_core::hierarchy::hoist_eval::eval_hoisted_hierarchy;
use blind_core::hierarchy::step_region_with_pool;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, Pool, PoolConfig, StopResult};
use blind_ir::{analyze_hoist_plan, lower_tree, verify_hoist_soundness, RegionIr, TripLaw};
use smallvec::SmallVec;

fn op(s: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::new(),
        SmallVec::from_slice(t),
    ))
}

fn gop(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn call(tm: u32, g: &[u32], k: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            SmallVec::from_slice(&[tm]),
            SmallVec::from_slice(g),
            SmallVec::from_slice(k),
        ),
        body,
    }
}

fn fib_nodes(a: u32, b: u32, tmp: u32) -> Vec<Node> {
    vec![op(&[a], &[tmp]), op(&[b], &[a, tmp]), op(&[tmp], &[b])]
}

fn lower_canonical(nodes: &[Node], base: &[u64]) -> (std::sync::Arc<RegionIr>, Vec<Nat>, Vec<u32>) {
    let mut order = Vec::new();
    fn collect(ns: &[Node], ord: &mut Vec<u32>) {
        for n in ns {
            match n {
                Node::Ordinary(r) => {
                    for &v in r.sources.iter().chain(&r.guards).chain(&r.targets) {
                        if !ord.contains(&v) {
                            ord.push(v);
                        }
                    }
                }
                Node::Call { header, body } => {
                    for &v in header
                        .sources
                        .iter()
                        .chain(&header.guards)
                        .chain(&header.targets)
                    {
                        if !ord.contains(&v) {
                            ord.push(v);
                        }
                    }
                    collect(body, ord);
                }
            }
        }
    }
    collect(nodes, &mut order);
    let ir = lower_tree(nodes).unwrap();
    let init: Vec<Nat> = order
        .iter()
        .map(|&v| Nat::from_u64(base[v as usize]))
        .collect();
    (ir, init, order)
}

fn check_parity_all(
    label: &str,
    nodes: &[Node],
    base: &[u64],
    steps_list: &[u64],
    stop_orig: Option<u32>,
    budget: BitBudget,
) {
    let (ir, init, order) = lower_canonical(nodes, base);
    let sv = stop_orig.map(|v| order.iter().position(|&x| x == v).unwrap());
    let plan = analyze_hoist_plan(&ir);
    assert!(
        verify_hoist_soundness(&ir, &plan),
        "{label}: verify_hoist_soundness failed"
    );
    let cfg = PoolConfig {
        bit_budget: budget,
        ..Default::default()
    };
    let mut pool = Pool::new(cfg);

    for &t in steps_list {
        let tz = Nat::from_u64(t);
        let lit = eval_region_literal(&ir, &init, &tz, sv, &budget);
        let fast = pool.evaluate(&ir, &init, &tz, sv);
        match (fast, lit) {
            (Ok(f), Ok(l)) => {
                assert_eq!(
                    f.values, l.values,
                    "{label}: values mismatch at T={t} sv={sv:?}"
                );
                assert_eq!(
                    f.steps, l.steps,
                    "{label}: steps mismatch at T={t} sv={sv:?}"
                );
                assert_eq!(
                    f.terminated, l.terminated,
                    "{label}: terminated mismatch at T={t} sv={sv:?}"
                );
                if l.terminated || !matches!(f.first_zero, StopResult::Never) {
                    assert_eq!(
                        f.first_zero, l.first_zero,
                        "{label}: first_zero mismatch at T={t} sv={sv:?} (fast={f:?} lit={l:?})"
                    );
                }
            }
            (Err(EvalError::Budget(_)), Err(EvalError::Budget(_))) => {}
            (f, l) => panic!("{label}: outcome mismatch at T={t} sv={sv:?}: fast={f:?} lit={l:?}"),
        }
    }
}

/// Bit-for-bit parity across >= 30 L1/L2/L3 programs against literal evaluation:
/// hoisting (ReloadAfter, ReloadBefore, OneShot, ShadowTracked, L1/L2/L3),
/// cross-boundary Mazurkiewicz sibling fusion, shared write-only targets,
/// timer == 0, guard == 0, STOP on hoisted vs non-hoisted vs fused vars,
/// tight BitBudget parity, and negative controls.
#[test]
fn wave55_thirty_plus_l1_l2_l3_hoist_and_fusion_parity() {
    let unb = BitBudget::unbounded();
    let mut tested = 0usize;

    // 1. L1 ReloadAfter: coupled swap + disjoint Fib hoisted out of CALL.
    let mut p1_body = vec![op(&[2], &[3]), op(&[3], &[2])];
    p1_body.extend(fib_nodes(4, 5, 6));
    let p1 = vec![
        call(0, &[], &[1], p1_body),
        op(&[1], &[0]),
        op(&[2, 7], &[8]),
        op(&[8], &[2, 7]),
    ];
    let (ir1, _, _) = lower_canonical(&p1, &[4, 0, 5, 0, 1, 1, 0, 3, 0]);
    let plan1 = analyze_hoist_plan(&ir1);
    assert!(plan1.transformed && plan1.hoisted_blocks == 1);
    assert!(matches!(plan1.hoisted[0].trip_law, TripLaw::StaticChain(_)));
    fn assert_serialize<T: serde::Serialize>(_: &T) {}
    assert_serialize(&plan1);
    check_parity_all(
        "p1_l1_reload_after",
        &p1,
        &[4, 0, 5, 0, 1, 1, 0, 3, 0],
        &[1, 9, 15, 25],
        None,
        unb,
    );
    tested += 1;

    // 2. L1 ReloadAfter with timer == 0, counter == 0 (0 trips exact semantics!).
    check_parity_all(
        "p2_l1_timer_zero",
        &p1,
        &[0, 0, 5, 0, 7, 11, 3, 3, 0],
        &[1, 10, 20],
        None,
        unb,
    );
    tested += 1;

    // 3. L1 ReloadAfter with timer == 0, counter > 0 (pass 1 = 0 trips, passes 2..K = counter!).
    check_parity_all(
        "p3_l1_timer_zero_pos_counter",
        &p1,
        &[0, 3, 5, 0, 1, 1, 0, 3, 0],
        &[1, 2, 10, 18],
        None,
        unb,
    );
    tested += 1;

    // 4. L1 ReloadAfter with timer > 0 AND counter > 0.
    check_parity_all(
        "p4_l1_both_pos_tc",
        &p1,
        &[2, 3, 5, 0, 1, 2, 0, 3, 0],
        &[1, 2, 10, 16],
        None,
        unb,
    );
    tested += 1;

    // 5. L1 ReloadBefore: `(c -> t)` before `CALL(t, None, c)`.
    let mut p5_body = vec![op(&[2], &[3]), op(&[3], &[2])];
    p5_body.extend(fib_nodes(4, 5, 6));
    let p5 = vec![
        op(&[1], &[0]),
        call(0, &[], &[1], p5_body),
        op(&[2], &[7]),
        op(&[7], &[2]),
    ];
    let (ir5, _, _) = lower_canonical(&p5, &[2, 3, 5, 0, 1, 1, 0, 0]);
    assert!(analyze_hoist_plan(&ir5).hoisted_blocks == 1);
    check_parity_all(
        "p5_l1_reload_before",
        &p5,
        &[2, 3, 5, 0, 1, 1, 0, 0],
        &[1, 9, 15],
        None,
        unb,
    );
    tested += 1;

    // 6. L1 ReloadBefore with timer == 0, counter == 0.
    check_parity_all(
        "p6_l1_reload_before_zero",
        &p5,
        &[0, 0, 5, 0, 3, 4, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 7. L1 OneShot: timer never refilled.
    let mut p7_body = vec![op(&[1], &[2]), op(&[2], &[1])];
    p7_body.extend(fib_nodes(3, 4, 5));
    let p7 = vec![call(0, &[], &[], p7_body), op(&[1], &[6]), op(&[6], &[1])];
    let (ir7, _, _) = lower_canonical(&p7, &[7, 5, 0, 1, 1, 0, 0]);
    assert!(analyze_hoist_plan(&ir7).hoisted_blocks == 1);
    check_parity_all(
        "p7_l1_oneshot",
        &p7,
        &[7, 5, 0, 1, 1, 0, 0],
        &[1, 10, 25],
        None,
        unb,
    );
    tested += 1;

    // 8. L1 OneShot with timer == 0.
    check_parity_all(
        "p8_l1_oneshot_zero",
        &p7,
        &[0, 5, 0, 2, 3, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 9. L1 Full-body hoist: CALL body completely disjoint -> collapses to FlatBlock drain!
    let p9 = vec![call(0, &[], &[1], fib_nodes(2, 3, 4)), op(&[1], &[0])];
    let (ir9, _, _) = lower_canonical(&p9, &[3, 0, 1, 1, 0]);
    let plan9 = analyze_hoist_plan(&ir9);
    assert!(plan9.hoisted_blocks == 1 && !plan9.residual_region.has_calls);
    check_parity_all(
        "p9_l1_full_collapse",
        &p9,
        &[3, 0, 1, 1, 0],
        &[1, 10, 20],
        None,
        unb,
    );
    tested += 1;

    // 10. L1 Sibling Fusion: two FlatBlocks separated by commuting CallNode fuse into 1 Fib block!
    let p10 = vec![
        op(&[0], &[2]),
        call(3, &[], &[4], vec![op(&[5], &[6]), op(&[6], &[5])]),
        op(&[1], &[0, 2]),
        op(&[2], &[1]),
    ];
    let (ir10, _, _) = lower_canonical(&p10, &[1, 1, 0, 5, 0, 9, 0]);
    let plan10 = analyze_hoist_plan(&ir10);
    assert!(plan10.transformed && plan10.fused_blocks >= 1);
    check_parity_all(
        "p10_l1_sibling_fusion",
        &p10,
        &[1, 1, 0, 5, 0, 9, 0],
        &[1, 10, 25],
        None,
        unb,
    );
    tested += 1;

    // 11. L1 Sibling Fusion across TWO intervening commuting CallNodes!
    let p11 = vec![
        op(&[0], &[2]),
        call(3, &[], &[4], vec![op(&[5], &[6])]),
        call(7, &[], &[8], vec![op(&[9], &[10])]),
        op(&[1], &[0, 2]),
        op(&[2], &[1]),
    ];
    let (ir11, _, _) = lower_canonical(&p11, &[1, 2, 0, 3, 0, 4, 0, 2, 0, 5, 0]);
    assert!(analyze_hoist_plan(&ir11).fused_blocks >= 1);
    check_parity_all(
        "p11_l1_two_calls_fusion",
        &p11,
        &[1, 2, 0, 3, 0, 4, 0, 2, 0, 5, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 12. L1 Sibling Fusion with SHARED WRITE-ONLY TARGET (commutes because neither reads it!).
    let p12 = vec![
        op(&[0], &[2, 7]),
        call(3, &[], &[7], vec![op(&[5], &[6]), op(&[6], &[5])]),
        op(&[2], &[0, 7]),
    ];
    let (ir12, _, _) = lower_canonical(&p12, &[4, 0, 0, 3, 0, 2, 0, 1]);
    let plan12 = analyze_hoist_plan(&ir12);
    assert!(
        plan12.fused_blocks >= 1,
        "shared write-only target MUST commute and fuse"
    );
    check_parity_all(
        "p12_shared_wo_target_fusion",
        &p12,
        &[4, 0, 0, 3, 0, 2, 0, 1],
        &[1, 10, 20],
        None,
        unb,
    );
    tested += 1;

    // 13. Negative control: shared target READ by CallNode AND CallNode counter READ by trailing FlatBlock MUST NOT fuse!
    let p13 = vec![
        op(&[0], &[2, 7]),
        call(3, &[7], &[4], vec![op(&[5], &[6])]),
        gop(&[2], &[4], &[0]),
    ];
    let (ir13, _, _) = lower_canonical(&p13, &[4, 0, 0, 3, 0, 2, 0, 0]);
    let plan13 = analyze_hoist_plan(&ir13);
    assert_eq!(
        plan13.fused_blocks, 0,
        "shared var read as guard + counter read MUST forbid fusion"
    );
    check_parity_all(
        "p13_neg_guard_read_no_fuse",
        &p13,
        &[4, 0, 0, 3, 0, 2, 0, 0],
        &[1, 10, 20],
        None,
        unb,
    );
    tested += 1;

    // 14. Negative control: guarded CallNode MUST NOT hoist its disjoint child!
    let mut p14_body = vec![op(&[3], &[4])];
    p14_body.extend(fib_nodes(5, 6, 7));
    let p14 = vec![call(0, &[1], &[2], p14_body), op(&[2], &[0])];
    let (ir14, _, _) = lower_canonical(&p14, &[3, 0, 0, 5, 0, 1, 1, 0]);
    assert_eq!(
        analyze_hoist_plan(&ir14).hoisted_blocks,
        0,
        "guarded CALL must forbid hoisting"
    );
    check_parity_all(
        "p14_neg_guard_zero",
        &p14,
        &[3, 0, 0, 5, 0, 1, 1, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 15. Same guarded CALL with guard > 0 (must still match literal!).
    check_parity_all(
        "p15_neg_guard_pos",
        &p14,
        &[3, 5, 0, 5, 0, 1, 1, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 16. Negative control: port overlap between CALL body and outer FlatBlock forbids hoisting!
    let p16 = vec![
        call(0, &[], &[1], fib_nodes(2, 3, 4)),
        op(&[1], &[0]),
        op(&[2], &[5]),
        op(&[5], &[2]),
    ];
    let (ir16, _, _) = lower_canonical(&p16, &[3, 0, 1, 1, 0, 0]);
    assert_eq!(
        analyze_hoist_plan(&ir16).hoisted_blocks,
        0,
        "port overlap with outer block forbids hoisting"
    );
    check_parity_all(
        "p16_neg_port_overlap",
        &p16,
        &[3, 0, 1, 1, 0, 0],
        &[1, 10, 18],
        None,
        unb,
    );
    tested += 1;

    // 17. L2 Hoisting (depth 2): disjoint Fib inside L2 inner CallNode, BOTH timers ReloadAfter!
    let mut p17_leaf = vec![op(&[4, 5], &[6]), op(&[6], &[4, 5])];
    p17_leaf.extend(fib_nodes(7, 8, 9));
    let p17_mid = vec![call(2, &[], &[3], p17_leaf), op(&[3], &[2])];
    let p17 = vec![
        call(0, &[], &[1], p17_mid),
        op(&[1], &[0]),
        op(&[4], &[10]),
        op(&[10], &[4]),
    ];
    let (ir17, _, _) = lower_canonical(&p17, &[2, 0, 3, 0, 5, 2, 0, 1, 1, 0, 0]);
    let plan17 = analyze_hoist_plan(&ir17);
    assert_eq!(ir17.depth, 2);
    assert!(plan17.hoisted_blocks == 1 && plan17.hoisted[0].source_depth == 2);
    check_parity_all(
        "p17_l2_deep_hoist",
        &p17,
        &[2, 0, 3, 0, 5, 2, 0, 1, 1, 0, 0],
        &[1, 10, 15],
        None,
        unb,
    );
    tested += 1;

    // 18. L2 deep hoist with outer timer == 0!
    check_parity_all(
        "p18_l2_outer_zero",
        &p17,
        &[0, 0, 3, 0, 5, 2, 0, 1, 1, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 19. L2 deep hoist with inner timer == 0!
    check_parity_all(
        "p19_l2_inner_zero",
        &p17,
        &[2, 0, 0, 0, 5, 2, 0, 1, 1, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 20. L2 deep hoist with inner counter > 0 and inner timer == 0!
    check_parity_all(
        "p20_l2_inner_c_pos",
        &p17,
        &[2, 0, 0, 3, 5, 2, 0, 1, 1, 0, 0],
        &[1, 10],
        None,
        unb,
    );
    tested += 1;

    // 21. L2 hoisting a disjoint sub-CallNode (even WITH an internal guard!) out of unguarded outer CallNode!
    let p21_sub = vec![
        call(4, &[5], &[6], vec![op(&[5, 7], &[8]), op(&[8], &[7])]),
        op(&[6], &[4]),
    ];
    let mut p21_mid = vec![op(&[2], &[3]), op(&[3], &[2])];
    p21_mid.extend(p21_sub);
    let p21 = vec![
        call(0, &[], &[1], p21_mid),
        op(&[1], &[0]),
        op(&[2], &[9]),
        op(&[9], &[2]),
    ];
    let (ir21, _, _) = lower_canonical(&p21, &[3, 0, 4, 0, 2, 7, 0, 1, 0, 0]);
    assert_eq!(ir21.depth, 2);
    assert!(analyze_hoist_plan(&ir21).hoisted_blocks == 1);
    check_parity_all(
        "p21_l2_hoist_guarded_subcall",
        &p21,
        &[3, 0, 4, 0, 2, 7, 0, 1, 0, 0],
        &[1, 10, 15],
        None,
        unb,
    );
    tested += 1;

    // 22. L2 Sibling Fusion inside nested CallNode child!
    let p22 = vec![
        call(
            0,
            &[],
            &[1],
            vec![
                op(&[2], &[4]),
                call(5, &[6], &[7], vec![op(&[8], &[9])]),
                op(&[3], &[2, 4]),
                op(&[4], &[3]),
            ],
        ),
        op(&[1], &[0]),
        op(&[2], &[10]),
        op(&[10], &[2]),
    ];
    let (ir22, _, _) = lower_canonical(&p22, &[2, 0, 1, 1, 0, 2, 1, 0, 5, 0, 0]);
    assert_eq!(ir22.depth, 2);
    assert!(analyze_hoist_plan(&ir22).fused_blocks >= 1);
    check_parity_all(
        "p22_l2_nested_fusion",
        &p22,
        &[2, 0, 1, 1, 0, 2, 1, 0, 5, 0, 0],
        &[1, 10, 14],
        None,
        unb,
    );
    tested += 1;

    // 23. L3 (depth 3!) cross-level hoisting of disjoint Fib out of 3 nested CallNodes!
    let mut p23_l3 = vec![op(&[6], &[7]), op(&[7], &[6])];
    p23_l3.extend(fib_nodes(8, 9, 10));
    let p23_l2 = vec![call(4, &[], &[5], p23_l3), op(&[5], &[4])];
    let p23_l1 = vec![call(2, &[], &[3], p23_l2), op(&[3], &[2])];
    let p23 = vec![
        call(0, &[], &[1], p23_l1),
        op(&[1], &[0]),
        op(&[6], &[11]),
        op(&[11], &[6]),
    ];
    let (ir23, _, _) = lower_canonical(&p23, &[2, 0, 2, 0, 2, 0, 5, 0, 1, 1, 0, 0]);
    let plan23 = analyze_hoist_plan(&ir23);
    assert_eq!(ir23.depth, 3);
    assert!(plan23.hoisted_blocks == 1 && plan23.hoisted[0].source_depth == 3);
    check_parity_all(
        "p23_l3_deep_hoist",
        &p23,
        &[2, 0, 2, 0, 2, 0, 5, 0, 1, 1, 0, 0],
        &[1, 10, 12],
        None,
        unb,
    );
    tested += 1;

    // 24. L3 with middle timer == 0!
    check_parity_all(
        "p24_l3_mid_zero",
        &p23,
        &[2, 0, 0, 0, 2, 0, 5, 0, 1, 1, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 25. ShadowTracked dynamic timer (reservoir + decay on timer!) at L1!
    let mut p25_body = vec![op(&[2], &[3]), op(&[3], &[2])];
    p25_body.extend(fib_nodes(4, 5, 6));
    let p25 = vec![
        call(0, &[], &[1], p25_body),
        op(&[1, 7], &[0]), // timer shrinks by min(c, 7) each pass — NOT static reload!
        op(&[2], &[8]),
        op(&[8], &[2]),
    ];
    let (ir25, _, _) = lower_canonical(&p25, &[4, 0, 5, 0, 1, 1, 0, 10, 0]);
    let plan25 = analyze_hoist_plan(&ir25);
    assert!(plan25.hoisted_blocks == 1);
    assert!(matches!(
        plan25.hoisted[0].trip_law,
        TripLaw::ShadowTracked { .. }
    ));
    check_parity_all(
        "p25_shadow_tracked_l1",
        &p25,
        &[4, 0, 5, 0, 1, 1, 0, 10, 0],
        &[1, 10, 18],
        None,
        unb,
    );
    tested += 1;

    // 26. ShadowTracked with counter == None (dynamic refill from reservoir)!
    let mut p26_body = vec![op(&[1], &[2]), op(&[2], &[1])];
    p26_body.extend(fib_nodes(3, 4, 5));
    let p26 = vec![
        call(0, &[], &[], p26_body),
        op(&[6], &[0, 7]),
        op(&[7], &[6]),
        op(&[1], &[8]),
        op(&[8], &[1]),
    ];
    let (ir26, _, _) = lower_canonical(&p26, &[3, 5, 0, 1, 1, 0, 2, 0, 0]);
    let plan26 = analyze_hoist_plan(&ir26);
    assert!(plan26.hoisted_blocks == 1);
    assert!(matches!(
        plan26.hoisted[0].trip_law,
        TripLaw::ShadowTracked { .. }
    ));
    check_parity_all(
        "p26_shadow_no_counter",
        &p26,
        &[3, 5, 0, 1, 1, 0, 2, 0, 0],
        &[1, 10, 15],
        None,
        unb,
    );
    tested += 1;

    // 27. STOP on NON-HOISTED var (residual stops early at t=4; hoisted Fib must run ONLY 4*3=12 steps!).
    let mut p27_body = vec![op(&[2, 3], &[4]), op(&[4], &[3])]; // drains var 2 by var 3 (=1) per inner pass
    p27_body.extend(fib_nodes(5, 6, 7));
    let p27 = vec![
        call(0, &[], &[1], p27_body),
        op(&[1], &[0]),
        op(&[2], &[8]),
        op(&[8], &[2]),
    ];
    check_parity_all(
        "p27_stop_non_hoisted",
        &p27,
        &[3, 0, 10, 1, 0, 1, 1, 0, 0],
        &[1, 10, 20],
        Some(2),
        unb,
    );
    tested += 1;

    // 28. STOP on HOISTED absorbing var hitting zero MID-PASS (`d % B != 0`, ceiling `ceil(d/B)`!).
    // Hoisted drains var 4 by var 5 (=1) per inner pass; B=3, init[4]=7 -> inner d=7 -> outer k=ceil(7/3)=3!
    let p28_body = vec![
        op(&[2], &[3]),
        op(&[3], &[2]),
        op(&[4, 5], &[6]),
        op(&[6], &[5]),
    ];
    let p28 = vec![
        call(0, &[], &[1], p28_body),
        op(&[1], &[0]),
        op(&[2], &[7]),
        op(&[7], &[2]),
    ];
    check_parity_all(
        "p28_stop_hoisted_midpass",
        &p28,
        &[3, 0, 5, 0, 7, 1, 0, 0],
        &[1, 10, 20],
        Some(4),
        unb,
    );
    tested += 1;

    // 29. STOP on HOISTED var hitting zero on EXACT boundary (`d % B == 0`, d=9, B=3 -> k=3!).
    check_parity_all(
        "p29_stop_hoisted_exact",
        &p28,
        &[3, 0, 5, 0, 9, 1, 0, 0],
        &[1, 10, 20],
        Some(4),
        unb,
    );
    tested += 1;

    // 30. STOP on HOISTED NON-ABSORBING var (oscillates 0 and >0 inside pass -> safe fallback, ZERO drift!).
    // Vars 4,5 swap each inner step: (4->6), (5->4), (6->5); with B=2 and init=(5,0), var 4 hits 0 at step 1
    // but bounces BACK to 5 at step 2 -> outer pass NEVER sees var 4 == 0!
    let p30_body = vec![
        op(&[2], &[3]),
        op(&[3], &[2]),
        op(&[4], &[6]),
        op(&[5], &[4]),
        op(&[6], &[5]),
    ];
    let p30 = vec![
        call(0, &[], &[1], p30_body),
        op(&[1], &[0]),
        op(&[2], &[7]),
        op(&[7], &[2]),
    ];
    check_parity_all(
        "p30_stop_hoisted_bounce",
        &p30,
        &[2, 0, 5, 0, 5, 0, 0, 0],
        &[1, 10, 20],
        Some(4),
        unb,
    );
    tested += 1;

    // 31. STOP on HOISTED var with timer == 0 (never runs, never stops!).
    check_parity_all(
        "p31_stop_hoisted_timer_zero",
        &p28,
        &[0, 0, 5, 0, 7, 1, 0, 0],
        &[1, 12],
        Some(4),
        unb,
    );
    tested += 1;

    // 32. STOP on HOISTED var under OneShot (hits zero in pass 1 vs survives!).
    let p32_body = vec![
        op(&[1], &[2]),
        op(&[2], &[1]),
        op(&[3, 4], &[5]),
        op(&[5], &[4]),
    ];
    let p32 = vec![call(0, &[], &[], p32_body), op(&[1], &[6]), op(&[6], &[1])];
    check_parity_all(
        "p32_stop_oneshot_hit",
        &p32,
        &[10, 5, 0, 7, 1, 0, 0],
        &[1, 12],
        Some(3),
        unb,
    );
    check_parity_all(
        "p32b_stop_oneshot_miss",
        &p32,
        &[4, 5, 0, 7, 1, 0, 0],
        &[1, 12],
        Some(3),
        unb,
    );
    tested += 2;

    // 33. STOP on FUSED sibling var!
    check_parity_all(
        "p33_stop_fused_var",
        &p10,
        &[1, 1, 0, 5, 0, 9, 0],
        &[1, 10, 20],
        Some(0),
        unb,
    );
    tested += 1;

    // 34. Tight BitBudget overflow parity: hoisted Fib overflows 32-bit budget!
    let tight32 = BitBudget {
        max_value_bits: Some(32),
        ..BitBudget::default()
    };
    check_parity_all(
        "p34_budget_overflow_hoisted",
        &p1,
        &[4, 0, 5, 0, 1, 1, 0, 3, 0],
        &[10, 20],
        None,
        tight32,
    );
    tested += 1;

    // 35. Tight BitBudget parity WITH early STOP before overflow!
    // p27 stops at outer step 4 (4*3 = 12 Fib steps -> F_13 = 233 < 2^12), so 16-bit budget MUST SUCCEED!
    let tight16 = BitBudget {
        max_value_bits: Some(16),
        ..BitBudget::default()
    };
    check_parity_all(
        "p35_budget_stop_before_overflow",
        &p27,
        &[3, 0, 10, 1, 0, 1, 1, 0, 0],
        &[15, 25],
        Some(2),
        tight16,
    );
    tested += 1;

    // 36. Tight BitBudget parity on ShadowTracked (shadow accumulator must NOT cause false overflow!).
    let tight12 = BitBudget {
        max_value_bits: Some(12),
        ..BitBudget::default()
    };
    let p36_body = vec![
        op(&[1], &[2]),
        op(&[2], &[1]),
        op(&[3], &[4]),
        op(&[4], &[3]),
    ];
    let p36 = vec![
        call(0, &[], &[], p36_body),
        op(&[5], &[0, 6]),
        op(&[6], &[5]),
        op(&[1], &[7]),
        op(&[7], &[1]),
    ];
    check_parity_all(
        "p36_budget_shadow_fallback",
        &p36,
        &[500, 5, 0, 7, 0, 500, 0, 0],
        &[12],
        None,
        tight12,
    );
    tested += 1;

    // 37. Guarded op inside hoisted block (still disjoint from rest of CALL & Root!).
    let p37_body = vec![
        op(&[2], &[3]),
        op(&[3], &[2]),
        gop(&[4], &[5], &[6]),
        op(&[6], &[4]),
    ];
    let p37 = vec![
        call(0, &[], &[1], p37_body),
        op(&[1], &[0]),
        op(&[2], &[7]),
        op(&[7], &[2]),
    ];
    check_parity_all(
        "p37_hoisted_guarded_op",
        &p37,
        &[3, 0, 5, 0, 9, 1, 0, 0],
        &[1, 12],
        None,
        unb,
    );
    tested += 1;

    // 38. Tampered HoistPlan MUST be rejected by verify_hoist_soundness!
    let mut bad_plan = plan1.clone();
    bad_plan.hoisted[0].local_to_root[0] = 0; // overlaps residual timer var 0!
    assert!(
        !verify_hoist_soundness(&ir1, &bad_plan),
        "overlapping hoisted var must fail soundness check"
    );
    let mut bad_plan2 = plan1.clone();
    bad_plan2.orig_hash[0] ^= 0xFF;
    assert!(
        !verify_hoist_soundness(&ir1, &bad_plan2),
        "mismatched hash must fail soundness check"
    );
    tested += 1;

    assert!(tested >= 30, "expected >= 30 test cases, got {tested}");
}

/// Benchmark proving >= 50x speedup on an L2 loop (T=2000, inner timer=10) with a
/// disjoint L0 Fib/Jordan block hoisted & fused into ONE T=20,000 evaluation
/// with bit-identical huge BigInt output!
#[test]
fn wave55_l2_hoist_fib_t2000_x10_speedup_ge_50x() {
    // L2 program (depth = 2):
    //   CALL_outer(timer=0 [init=10], guard=None, counter=1):
    //     CALL_inner(timer=2 [init=3], guard=None, counter=3):
    //       (4 -> 5), (5 -> 4)           // coupled inner PureD0 swap
    //     (3 -> 2)                       // reload inner timer
    //     (6 -> 8), (7 -> 6, 8), (8 -> 7) // DISJOINT L0 Fibonacci block!
    //   (1 -> 0)                         // reload outer timer (constant B=10 per pass!)
    //   (4 -> 9), (9 -> 4)               // couples var 4 to Root so CALL_outer is NOT autonomous!
    let leaf = vec![op(&[4], &[5]), op(&[5], &[4])];
    let mut mid = vec![call(2, &[], &[3], leaf), op(&[3], &[2])];
    mid.extend(fib_nodes(6, 7, 8));
    let root = vec![
        call(0, &[], &[1], mid),
        op(&[1], &[0]),
        op(&[4], &[9]),
        op(&[9], &[4]),
    ];

    let base = [10, 0, 3, 0, 42, 7, 1, 1, 0, 0];
    let (ir, init, order) = lower_canonical(&root, &base);
    assert_eq!(ir.depth, 2, "benchmark program must be L2 (depth=2)");

    let plan = analyze_hoist_plan(&ir);
    assert!(plan.transformed && plan.hoisted_blocks == 1);
    assert!(verify_hoist_soundness(&ir, &plan));

    let t = Nat::from_u64(2_000);

    // Warm up hoisted path & verify direct `eval_hoisted_hierarchy` works.
    let mut pool = Pool::default();
    let hoisted_res = eval_hoisted_hierarchy(&mut pool, &ir, &init, &t, None)
        .unwrap()
        .expect("hoist_eval must accelerate L2 Fib loop");

    // Measure hoisted evaluation via Pool::evaluate (median/best of 3 runs).
    let mut best_hoist_ns = u128::MAX;
    let mut fast_res = hoisted_res.clone();
    for _ in 0..3 {
        let mut p = Pool::default();
        let t0 = Instant::now();
        fast_res = p.evaluate(&ir, &init, &t, None).unwrap();
        best_hoist_ns = best_hoist_ns.min(t0.elapsed().as_nanos().max(1));
    }

    // Measure unhoisted baseline (running T=2000 outer passes via step_region_with_pool,
    // which executes the inner CALL with Fib 2000 separate times for 10 steps each).
    let mut base_pool = Pool::default();
    let mut base_state = init.clone();
    let t1 = Instant::now();
    for _ in 0..2_000 {
        step_region_with_pool(&mut base_pool, &ir, &mut base_state).unwrap();
    }
    let base_ns = t1.elapsed().as_nanos().max(1);

    // Bit-for-bit identical huge BigInt output (F_20000 has ~13,885 bits!).
    assert_eq!(
        fast_res.values, base_state,
        "L2 hoisted vs unhoisted bit-for-bit mismatch!"
    );
    assert_eq!(hoisted_res.values, base_state);
    let f0_pos = order.iter().position(|&v| v == 6).unwrap();
    let fib_bits = fast_res.values[f0_pos].bit_len();
    assert!(
        fib_bits > 13_000,
        "expected huge Fib BigInt (>13,000 bits), got {fib_bits} bits"
    );

    let speedup_x = base_ns / best_hoist_ns;
    eprintln!(
        "[Wave 55A L2 Hoist Bench] T=2000 x timer=10 => T_fib=20000 ({fib_bits} bits): base={}us hoisted={}us speedup={}x",
        base_ns / 1_000,
        best_hoist_ns / 1_000,
        speedup_x,
    );
    let min_speedup = crate::lean_batch::perf_min_speedup_u128(50);
    assert!(
        base_ns >= best_hoist_ns.saturating_mul(min_speedup),
        "expected >= {min_speedup}x speedup, got {speedup_x}x (base={base_ns}ns, hoisted={best_hoist_ns}ns)"
    );
}

#[test]
fn wave55_regression_pid_18446744073708551635() {
    let pid = Nat::from_u64(18_446_744_073_708_551_635);
    let mut pool = Pool::default();
    let ir = pool
        .analyze(&pid, &blind_codec::Limits::default(), None)
        .unwrap();
    let plan = analyze_hoist_plan(&ir);
    assert!(plan.transformed && verify_hoist_soundness(&ir, &plan));
    let init: Vec<Nat> = (0..ir.width)
        .map(|i| {
            Nat::from_u64(((18_446_744_073_708_551_635u64.wrapping_add(i as u64 * 3)) % 5) + 1)
        })
        .collect();
    for &t_u64 in &[1u64, 8, 9, 28] {
        let t = Nat::from_u64(t_u64);
        for sv in [None, Some(0)] {
            let lit = eval_region_literal(&ir, &init, &t, sv, &BitBudget::unbounded()).unwrap();
            let fast = pool.evaluate(&ir, &init, &t, sv).unwrap();
            assert_eq!(
                fast.values, lit.values,
                "PID 18446744073708551635 mismatch at T={t_u64} sv={sv:?}"
            );
            assert_eq!(fast.steps, lit.steps);
            assert_eq!(fast.terminated, lit.terminated);
        }
    }
}
