use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::hierarchy::call_split::split_flat_call_wccs;
use blind_core::hierarchy::lift::classify_hierarchy_kind;
use blind_core::hierarchy::lift::HierarchyClass;
use blind_core::hierarchy::macro_lower::{
    certify_flat_callee_bound, is_macro_lowerable, try_macro_lower_child_flat_direct,
};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, StopResult};
use blind_ir::{CompactOp, RegionIr};
use smallvec::{smallvec, SmallVec};

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn call(t: u32, g: &[u32], c: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            smallvec![t],
            SmallVec::from_slice(g),
            SmallVec::from_slice(c),
        ),
        body,
    }
}

fn cook(pool: &mut Pool, nodes: &[Node]) -> (std::sync::Arc<RegionIr>, Vec<u32>) {
    let (pid, order) = encode(nodes, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    (ir, order)
}

fn map_init(order: &[u32], raw: &[u64]) -> Vec<Nat> {
    order
        .iter()
        .map(|&v| Nat::from_u64(raw[v as usize]))
        .collect()
}

fn pos(order: &[u32], orig: u32) -> usize {
    order.iter().position(|&v| v == orig).unwrap()
}

fn pow2(k: u32) -> Nat {
    let mut v = Nat::ONE;
    for _ in 0..k {
        v = v.add_ref(&v);
    }
    v
}

fn assert_literal_parity(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    steps: u64,
    sv: Option<usize>,
    label: &str,
) {
    let t = Nat::from_u64(steps);
    let fast = pool.evaluate(ir, init, &t, sv).unwrap();
    let lit = eval_region_literal(ir, init, &t, sv, &pool.config().bit_budget).unwrap();
    assert_eq!(
        fast.values, lit.values,
        "{label} values mismatch (T={steps}, sv={sv:?})"
    );
    assert_eq!(
        fast.steps, lit.steps,
        "{label} steps mismatch (T={steps}, sv={sv:?})"
    );
    assert_eq!(
        fast.terminated, lit.terminated,
        "{label} terminated mismatch (T={steps}, sv={sv:?})"
    );
    if lit.terminated {
        assert_eq!(
            fast.first_zero, lit.first_zero,
            "{label} first_zero mismatch (T={steps}, sv={sv:?})"
        );
    }
}

#[test]
fn wave21_tanda4_alt_2p96_exact_and_warm_under_10us() {
    let pid = Nat::from_decimal_str("3444076349770118074715967255015836845401740578851").unwrap();
    let mut pool = Pool::default();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let n = pow2(96).add_u64(1);
    let init = vec![
        Nat::ZERO,
        Nat::from_u64(3),
        Nat::ZERO,
        Nat::from_u64(2),
        Nat::ZERO,
        n,
    ];
    let expected_v4 = Nat::from_decimal_str("118842243771396506390315925506").unwrap();

    // Cold + parity check on small n too.
    let small_init = vec![
        Nat::ZERO,
        Nat::from_u64(3),
        Nat::ZERO,
        Nat::from_u64(2),
        Nat::ZERO,
        Nat::from_u64(41),
    ];
    assert_literal_parity(&mut pool, &ir, &small_init, 1, Some(5), "tanda4_small");

    let r0 = pool.evaluate(&ir, &init, &Nat::ONE, Some(5)).unwrap();
    assert_eq!(r0.values[1], Nat::from_u64(2));
    assert_eq!(r0.values[3], Nat::from_u64(3));
    assert_eq!(r0.values[4], expected_v4);
    assert_eq!(r0.values[5], Nat::ZERO);
    assert_eq!(r0.first_zero, StopResult::Found(Nat::ONE));
    assert!(r0.terminated);

    for _ in 0..32 {
        let r = pool.evaluate(&ir, &init, &Nat::ONE, Some(5)).unwrap();
        assert_eq!(r.values[4], expected_v4);
    }
    let iters = 1000u32;
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = pool.evaluate(&ir, &init, &Nat::ONE, Some(5)).unwrap();
        assert!(r.terminated);
    }
    let avg_us = t0.elapsed().as_secs_f64() * 1e6 / f64::from(iters);
    eprintln!("tanda4_alt_2p96 warm avg = {avg_us:.2} us");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_f64(10.0);
        assert!(
            avg_us < ceiling,
            "tanda4_alt_2p96 warm regression: {avg_us:.2} us (ceiling {ceiling:.1} us)"
        );
    }
}

#[test]
fn wave21_pid_4293974908_macro_lowerable_parity_and_timing() {
    let mut pool = Pool::default();
    let ir = pool
        .analyze(&Nat::from_u64(4_293_974_908), &Limits::default(), None)
        .unwrap();
    assert!(
        is_macro_lowerable(&ir),
        "PID 4293974908 must be certified macro-lowerable via state-idempotence"
    );

    let cases: [[u64; 8]; 5] = [
        [10, 10, 5, 1, 3, 1, 4, 2],
        [10, 10, 5, 1, 3, 0, 4, 2],
        [7, 15, 0, 2, 9, 4, 1, 8],
        [20, 3, 8, 1, 0, 5, 6, 6],
        [1, 1, 1, 1, 1, 1, 1, 1],
    ];
    for (ci, raw) in cases.iter().enumerate() {
        let init: Vec<Nat> = raw.iter().map(|&x| Nat::from_u64(x)).collect();
        for &h in &[1u64, 5, 12, 35, 80] {
            for sv in [None, Some(0), Some(1), Some(4), Some(6), Some(7)] {
                assert_literal_parity(&mut pool, &ir, &init, h, sv, &format!("4293974908#{ci}"));
            }
        }
    }

    let init_big: Vec<Nat> = [10u64, 10, 5, 1, 3, 1, 4, 2]
        .into_iter()
        .map(Nat::from_u64)
        .collect();
    let huge = pow2(96);
    for _ in 0..32 {
        let r = pool.evaluate(&ir, &init_big, &huge, None).unwrap();
        assert_eq!(r.steps, huge);
    }
    let iters = 1000u32;
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = pool.evaluate(&ir, &init_big, &huge, None).unwrap();
        assert_eq!(r.steps, huge);
    }
    let avg_us = t0.elapsed().as_secs_f64() * 1e6 / f64::from(iters);
    eprintln!("PID 4293974908 (T=2^96) warm avg = {avg_us:.2} us");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_f64(5.0);
        assert!(
            avg_us < ceiling,
            "PID 4293974908 warm regression: {avg_us:.2} us (ceiling {ceiling:.1} us)"
        );
    }
}

#[test]
fn wave21_canonical_vs_derived_persistence_and_warm_caches() {
    let mut pool = Pool::default();
    let ir_4908 = pool
        .analyze(&Nat::from_u64(4_293_974_908), &Limits::default(), None)
        .unwrap();
    let mut canonical = std::collections::HashSet::new();
    fn collect_canon(r: &RegionIr, out: &mut std::collections::HashSet<blind_ir::IrHash>) {
        out.insert(r.ir_hash);
        for it in &r.items {
            if let blind_ir::RegionItem::CallNode { child, .. } = it {
                collect_canon(child, out);
            }
        }
    }
    collect_canon(&ir_4908, &mut canonical);

    // Also include a PartialAutonomous program whose driver IR is synthesized.
    let (ir_pa, _) = cook(
        &mut pool,
        &[
            ord(&[0, 1], &[], &[2, 3]),
            call(2, &[5], &[4], vec![ord(&[6], &[], &[7, 8])]),
            ord(&[3], &[], &[1]),
            ord(&[4], &[], &[0]),
            ord(&[1], &[], &[8]),
        ],
    );
    collect_canon(&ir_pa, &mut canonical);

    let init_4908: Vec<Nat> = (0..ir_4908.width)
        .map(|i| Nat::from_u64(i as u64 + 2))
        .collect();
    let init_pa: Vec<Nat> = (0..ir_pa.width)
        .map(|i| Nat::from_u64(i as u64 + 2))
        .collect();
    let t = Nat::from_u64(64);
    let _ = pool.evaluate(&ir_4908, &init_4908, &t, Some(0)).unwrap();
    let _ = pool.evaluate(&ir_pa, &init_pa, &t, Some(0)).unwrap();

    // Every dirty IrHash-keyed entry must belong strictly to canonical ASTs.
    for h in pool.dirty_ir_hashes() {
        assert!(canonical.contains(h), "non-canonical dirty_ir: {h:?}");
    }
    for h in pool.dirty_d0_link_hashes() {
        assert!(canonical.contains(h), "non-canonical dirty_d0_link: {h:?}");
    }
    for h in pool.dirty_summary_hashes() {
        assert!(canonical.contains(h), "non-canonical dirty_summary: {h:?}");
    }
    for (h, _) in pool.dirty_leaf_matrix_entries() {
        assert!(canonical.contains(h), "non-canonical dirty_leaf: {h:?}");
    }
    for (kind, hash, _) in pool.dirty_guard_flow_entries() {
        if kind == 2 {
            assert!(
                canonical.contains(&blind_ir::IrHash(hash)),
                "non-canonical dirty_guard_flow(Ir)"
            );
        }
    }
    for (h, _) in pool.dirty_hier_entries() {
        assert!(canonical.contains(h), "non-canonical dirty_hier: {h:?}");
    }

    // Verify warm L0PlanCache and HierQuotientCache lower_plans hits on repeated evaluation.
    let (_, hits_before, misses_before) = pool.l0_plan_cache_stats();
    let (_, _, _, lower_plans_count, _) = pool.quotient_cache_counts();
    assert!(lower_plans_count >= 1, "macro_lower must cache lower_plan");
    let _ = pool.evaluate(&ir_4908, &init_4908, &t, Some(0)).unwrap();
    let _ = pool.evaluate(&ir_pa, &init_pa, &t, Some(0)).unwrap();
    let (_, hits_after, misses_after) = pool.l0_plan_cache_stats();
    assert!(
        hits_after > hits_before,
        "derived lowered/residual L0 IRs must hit warm L0PlanCache"
    );
    assert_eq!(
        misses_after, misses_before,
        "warm repeat should incur zero L0PlanCache misses"
    );
}

#[test]
fn wave21_wcc_split_k_state_idempotence_and_sink_negative_control() {
    let mut pool = Pool::default();

    // 1. Disjoint inner WCCs: delta (6,7)->() decoupled from PureD0 circulation (4->1, 1|5->4).
    let ops = vec![
        CompactOp::from_slices(&[4], &[], &[1]),
        CompactOp::from_slices(&[1], &[5], &[4]),
        CompactOp::from_slices(&[6, 7], &[], &[]),
    ];
    let (wccs, gw) = split_flat_call_wccs(&ops, 8, None);
    assert_eq!(wccs.len(), 2);
    assert_eq!(gw, None);
    let (_, mb) = certify_flat_callee_bound(&ops, 8, None).expect("k=1 state-idempotent");
    assert_eq!(mb.passes, 1);
    assert!(mb.full);

    // 2. Negative control: circulating body writing a write-only sink is NOT state-idempotent!
    let sink_circ = vec![
        CompactOp::from_slices(&[0], &[], &[1, 2]),
        CompactOp::from_slices(&[1], &[], &[0]),
    ];
    assert!(
        certify_flat_callee_bound(&sink_circ, 3, None).is_none(),
        "circulating write-only sink must never be certified state-idempotent"
    );

    // 3. k=2 state-idempotent body with internal delta + circulation.
    let k2_nodes = vec![
        ord(&[0], &[], &[1]),
        call(
            1,
            &[],
            &[0],
            vec![
                ord(&[2, 3], &[], &[4]),
                ord(&[4], &[], &[5]),
                ord(&[5], &[6], &[4]),
            ],
        ),
    ];
    let (ir_k2, ord_k2) = cook(&mut pool, &k2_nodes);
    assert!(is_macro_lowerable(&ir_k2));
    for g6 in [0u64, 3] {
        let init = map_init(&ord_k2, &[5, 0, 7, 4, 2, 1, g6]);
        for &h in &[1u64, 8, 25] {
            assert_literal_parity(&mut pool, &ir_k2, &init, h, None, "k2_idem");
            assert_literal_parity(&mut pool, &ir_k2, &init, h, Some(pos(&ord_k2, 4)), "k2_sv");
        }
    }

    // 4. Partial WCC split: delta (6,7)->() decoupled from unbounded swap (2->3, 4->2, 3->4).
    let partial_nodes = vec![
        ord(&[0], &[], &[1]),
        call(
            1,
            &[],
            &[0],
            vec![
                ord(&[6, 7], &[], &[]),
                ord(&[2], &[], &[3]),
                ord(&[4], &[], &[2]),
                ord(&[3], &[], &[4]),
            ],
        ),
    ];
    let (ir_ps, ord_ps) = cook(&mut pool, &partial_nodes);
    let init_ps = map_init(&ord_ps, &[3, 0, 5, 0, 9, 0, 11, 4]);
    for &h in &[1u64, 8, 30] {
        assert_literal_parity(&mut pool, &ir_ps, &init_ps, h, None, "partial_wcc");
        assert_literal_parity(
            &mut pool,
            &ir_ps,
            &init_ps,
            h,
            Some(pos(&ord_ps, 7)),
            "partial_wcc_sv",
        );
    }

    // 5. Guarded partial WCC split: call guard consumed in WCC 0, disjoint bounded delta in WCC 1.
    let gsplit_nodes = vec![
        ord(&[0], &[], &[1]),
        call(
            1,
            &[2],
            &[0],
            vec![
                ord(&[2, 3], &[], &[4]),
                ord(&[4], &[], &[2]),
                ord(&[5, 6], &[], &[7]),
            ],
        ),
    ];
    let (ir_gs, ord_gs) = cook(&mut pool, &gsplit_nodes);
    for (v2, v3) in [(3u64, 5), (7, 2)] {
        let init_gs = map_init(&ord_gs, &[4, 0, v2, v3, 0, 8, 5, 0]);
        for &h in &[1u64, 8, 25] {
            assert_literal_parity(&mut pool, &ir_gs, &init_gs, h, None, "guarded_wcc");
        }
    }
}

#[test]
fn wave21_l2_barriers_lifted_clocks_feedback_siblings_lift() {
    let mut pool = Pool::default();
    let huge = pow2(96);

    // 1. clocks.rs: steps.bit_len() > 256 (T = 2^300 + 17) + L2 macro-lowerable child!
    let l2_pay = vec![
        call(
            0,
            &[],
            &[1],
            vec![call(2, &[], &[3], vec![ord(&[4], &[], &[5])])],
        ),
        ord(&[1], &[], &[0]),
        ord(&[3], &[], &[2]),
        ord(&[5], &[], &[4]),
    ];
    let (ir_clk, ord_clk) = cook(&mut pool, &l2_pay);
    let init_clk = map_init(&ord_clk, &[3, 0, 2, 0, 7, 0]);
    assert_literal_parity(&mut pool, &ir_clk, &init_clk, 70, None, "clocks_l2");
    let t300 = pow2(300).add_u64(17);
    let r300 = pool.evaluate(&ir_clk, &init_clk, &t300, None).unwrap();
    assert_eq!(r300.steps, t300);
    assert_eq!(r300.values[pos(&ord_clk, 4)], Nat::from_u64(7));

    // 2. feedback_split.rs: L2 opaque disjoint payload under affine feedback core.
    let l2_fb = vec![
        ord(&[0], &[], &[1, 2]),
        ord(&[2], &[], &[0]),
        call(
            1,
            &[],
            &[3],
            vec![
                call(
                    4,
                    &[],
                    &[5],
                    vec![
                        ord(&[6], &[], &[7]),
                        ord(&[7], &[], &[8]),
                        ord(&[8], &[], &[6]),
                    ],
                ),
                ord(&[5], &[], &[4]),
            ],
        ),
    ];
    let (ir_fb, ord_fb) = cook(&mut pool, &l2_fb);
    let init_fb = map_init(&ord_fb, &[2, 0, 0, 0, 1, 0, 5, 0, 0]);
    for &h in &[8u64, 25, 64] {
        assert_literal_parity(&mut pool, &ir_fb, &init_fb, h, None, "feedback_split_l2");
    }
    let r_fb = pool.evaluate(&ir_fb, &init_fb, &huge, None).unwrap();
    assert_eq!(r_fb.steps, huge);

    // 3. siblings.rs: coupled L2 siblings (both macro-lowerable and true L2).
    let l2_sib = vec![
        ord(&[0], &[], &[1, 2]),
        call(
            1,
            &[],
            &[3],
            vec![
                call(4, &[], &[5], vec![ord(&[6], &[], &[7])]),
                ord(&[5], &[], &[4]),
            ],
        ),
        call(
            2,
            &[],
            &[8],
            vec![
                call(9, &[], &[10], vec![ord(&[7], &[], &[6])]),
                ord(&[10], &[], &[9]),
            ],
        ),
        ord(&[3], &[], &[0]),
    ];
    let (ir_sib, ord_sib) = cook(&mut pool, &l2_sib);
    assert!(try_macro_lower_child_flat_direct(&ir_sib).is_none());
    let init_sib = map_init(&ord_sib, &[1, 0, 0, 0, 2, 0, 11, 3, 0, 2, 0]);
    for &h in &[8u64, 30, 70] {
        assert_literal_parity(&mut pool, &ir_sib, &init_sib, h, None, "siblings_l2");
    }
    let r_sib = pool.evaluate(&ir_sib, &init_sib, &huge, None).unwrap();
    assert_eq!(r_sib.steps, huge);

    // 4. lift.rs: L1/L2 ResourceLoop with GuardedD0 child!
    let guarded_lift = vec![
        call(
            3,
            &[],
            &[],
            vec![ord(&[0], &[6], &[1]), ord(&[1], &[6], &[0])],
        ),
        ord(&[4, 0], &[], &[5, 8]),
        ord(&[8], &[], &[0]),
        ord(&[2], &[], &[3, 7]),
        ord(&[7], &[], &[2]),
    ];
    let (ir_lf, ord_lf) = cook(&mut pool, &guarded_lift);
    let init_lf = map_init(&ord_lf, &[2, 3, 1, 0, 50, 0, 1, 0, 0]);
    for &h in &[1u64, 15, 40] {
        assert_literal_parity(&mut pool, &ir_lf, &init_lf, h, None, "lift_guarded_d0");
        assert_literal_parity(
            &mut pool,
            &ir_lf,
            &init_lf,
            h,
            Some(pos(&ord_lf, 4)),
            "lift_guarded_d0_sv",
        );
    }
    let r_lf = pool
        .evaluate(&ir_lf, &init_lf, &huge, Some(pos(&ord_lf, 4)))
        .unwrap();
    assert!(r_lf.terminated);
}

#[test]
fn wave21_300_real_32b_64b_hierarchical_pids_literal_parity() {
    let mut pool = Pool::default();
    let limits = Limits::default();

    // Known 32b/64b GeneralHierarchical targets from Gate 20 + newly captured corpus.
    let pinned: &[u64] = &[
        4_293_974_908,
        4_293_974_909,
        4_293_975_388,
        4_293_975_389,
        4_293_975_392,
        18_446_744_073_708_552_339,
        18_446_744_073_708_552_637,
        18_446_744_073_708_553_121,
        18_446_744_073_708_553_628,
        18_446_744_073_708_553_629,
        18_446_744_073_708_554_108,
        18_446_744_073_708_554_109,
        18_446_744_073_708_554_112,
        18_446_744_073_708_554_113,
        18_446_744_073_708_554_366,
    ];

    let mut checked = 0usize;
    let mut run_pid = |pool: &mut Pool, pid: u64, horizons: &[u64]| {
        let ir = pool.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
        let init: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64(((pid.wrapping_add(i as u64 * 3)) % 5) + 1))
            .collect();
        for &h in horizons {
            assert_literal_parity(pool, &ir, &init, h, None, &format!("pid={pid}"));
            assert_literal_parity(pool, &ir, &init, h, Some(0), &format!("pid={pid}"));
        }
        checked += 1;
    };

    for &pid in pinned {
        run_pid(&mut pool, pid, &[8, 25, 45]);
    }

    // Sweep 32b and 64b ranges collecting >= 300 real GeneralHierarchical / macro-lowered PIDs.
    let ranges: [(u64, u64, usize); 2] = [
        (4_293_970_000, 15_000, 160),
        (18_446_744_073_708_551_616, 15_000, 160),
    ];
    for (start, len, quota) in ranges {
        let mut found = 0usize;
        for off in 0..len {
            if found >= quota {
                break;
            }
            let pid = start + off;
            let ir = pool.analyze(&Nat::from_u64(pid), &limits, None).unwrap();
            if ir.has_calls
                && matches!(
                    classify_hierarchy_kind(&ir),
                    HierarchyClass::GeneralHierarchical
                )
            {
                run_pid(&mut pool, pid, &[8, 28]);
                found += 1;
            }
        }
        assert!(
            found >= quota,
            "expected at least {quota} PIDs from {start}"
        );
    }

    assert!(
        checked >= 320,
        "expected >= 320 real 32b/64b hierarchical PIDs verified, got {checked}"
    );
}
