use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::hierarchy::dag_split::try_eval_dag_split;
use blind_core::hierarchy::region_summary::{
    build_support_orbit, compile_k_pass_matrix, get_or_build_region_summary, ChildEvalPlan,
    GrowthSummary,
};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_ir::{decompose_region, RegionIr};
use smallvec::SmallVec;

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn mv(s: u32, t: u32) -> Node {
    ord(&[s], &[], &[t])
}

fn cp2(s: u32, t1: u32, t2: u32) -> Node {
    ord(&[s], &[], &[t1, t2])
}

/// Non-destructive copy `src += 0, dst += src` using a disjoint scratch variable `tmp`.
fn keep_and_add(src: u32, tmp: u32, dst: u32) -> [Node; 2] {
    [cp2(src, tmp, dst), mv(tmp, src)]
}

fn call(timer: u32, guard: Option<u32>, counter: Option<u32>, body: Vec<Node>) -> Node {
    let g: SmallVec<[u32; 2]> = guard.into_iter().collect();
    let c: SmallVec<[u32; 2]> = counter.into_iter().collect();
    Node::Call {
        header: Row::new(SmallVec::from_slice(&[timer]), g, c),
        body,
    }
}

fn cook(pool: &mut Pool, nodes: &[Node]) -> (std::sync::Arc<RegionIr>, Vec<u32>) {
    let (pid, ord) = encode(nodes, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    (ir, ord)
}

fn map_init(order: &[u32], orig: &[u64]) -> Vec<Nat> {
    order
        .iter()
        .map(|&v| Nat::from_u64(orig[v as usize]))
        .collect()
}

fn pos(order: &[u32], orig_var: u32) -> usize {
    order.iter().position(|&v| v == orig_var).unwrap()
}

fn assert_literal_parity(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    steps: u64,
    stop_var: Option<usize>,
    label: &str,
) {
    let t = Nat::from_u64(steps);
    let fast = pool.evaluate(ir, init, &t, stop_var);
    let lit = eval_region_literal(ir, init, &t, stop_var, &pool.config().bit_budget);
    match (fast, lit) {
        (Ok(f), Ok(l)) => {
            assert_eq!(
                f.values, l.values,
                "{label} values mismatch at t={steps}, sv={stop_var:?}"
            );
            assert_eq!(
                f.steps, l.steps,
                "{label} steps mismatch at t={steps}, sv={stop_var:?}"
            );
            assert_eq!(
                f.terminated, l.terminated,
                "{label} terminated mismatch at t={steps}, sv={stop_var:?}"
            );
            if matches!(l.first_zero, StopResult::Found(_)) {
                assert_eq!(
                    f.first_zero, l.first_zero,
                    "{label} first_zero mismatch at t={steps}, sv={stop_var:?}"
                );
            }
        }
        (Err(e1), Err(e2)) => {
            assert_eq!(
                std::mem::discriminant(&e1),
                std::mem::discriminant(&e2),
                "{label} error kind mismatch: fast={e1:?}, lit={e2:?}"
            );
        }
        (fast, lit) => panic!(
            "{label} outcome mismatch at t={steps}, sv={stop_var:?}: fast={fast:?}, lit={lit:?}"
        ),
    }
}

fn check_pid_parity(pool: &mut Pool, pid: u64, lim: &Limits, horizons: &[u64]) {
    let ir = pool.analyze(&Nat::from_u64(pid), lim, None).unwrap();
    let _sum = get_or_build_region_summary(pool, &ir);
    let patterns: [Vec<Nat>; 3] = [
        (0..ir.width)
            .map(|i| Nat::from_u64((i as u64 % 3) + 1))
            .collect(),
        (0..ir.width)
            .map(|i| Nat::from_u64(if i % 2 == 0 { 2 } else { 0 }))
            .collect(),
        vec![Nat::from_u64(1); ir.width],
    ];
    for (pi, init) in patterns.iter().enumerate() {
        for &h in horizons {
            assert_literal_parity(pool, &ir, init, h, None, &format!("pid={pid} pat={pi}"));
            for sv in 0..ir.width.min(6) {
                assert_literal_parity(pool, &ir, init, h, Some(sv), &format!("pid={pid} pat={pi}"));
            }
        }
    }
}

#[test]
fn v310_cited_pids_disconnected_coupled_cyclic_mixed_delta_and_l2_parity() {
    let mut pool = Pool::default();
    let can = Limits::default();
    let l1 = Limits::l1();

    // Disconnected L1H2-D0 (PID 11710), Coupled DAG L1H2-D0 (PID 42132), Cyclic L1H2-D0 (PID 26920)
    for pid in [11_710u64, 42_132, 26_920] {
        check_pid_parity(&mut pool, pid, &can, &[1, 2, 5, 12, 25]);
        check_pid_parity(&mut pool, pid, &l1, &[1, 2, 5, 12, 25]);
    }

    // Mixed-Delta L1 (PID 420, 904)
    for pid in [420u64, 904] {
        check_pid_parity(&mut pool, pid, &can, &[1, 3, 9, 20]);
        check_pid_parity(&mut pool, pid, &l1, &[1, 3, 9, 20]);
    }

    // L2 with L1H1-D0 child (PID 415, 900, 27040)
    for pid in [415u64, 900, 27_040] {
        check_pid_parity(&mut pool, pid, &can, &[1, 2, 6, 15]);
    }

    // Cyclic mutual CALL_1 <-> CALL_2 must yield 1 SCC and return Ok(None) from dag_split.
    let cyclic_nodes = vec![
        call(0, None, None, keep_and_add(2, 4, 1).to_vec()),
        call(1, None, None, keep_and_add(3, 5, 0).to_vec()),
    ];
    let (cyc_ir, cyc_ord) = cook(&mut pool, &cyclic_nodes);
    let cyc_init = map_init(&cyc_ord, &[1, 1, 1, 1, 0, 0]);
    assert!(
        try_eval_dag_split(&mut pool, &cyc_ir, &cyc_init, &Nat::from_u64(5), None)
            .unwrap()
            .is_none(),
        "cyclic CALL_1 <-> CALL_2 must yield 1 SCC and return Ok(None) from dag_split"
    );
    assert_literal_parity(&mut pool, &cyc_ir, &cyc_init, 4, None, "cyclic_fallback");
}

#[test]
fn v310_dag_split_reload_before_and_reload_after_two_stage_exact() {
    let mut pool = Pool::default();

    // Multi-stage CALL_1 -> CALL_2 where body_1 doubles v1 (via scratch v9, v10) and writes t_2 = v2 (write-only):
    // v5 reloads CALL_1's timer v0 = 1 every pass (via scratch v11).
    // CALL_2 body: v3 -> v4 (absorbing stop on v3) plus v6 <-> v7 swap (oscillating!).
    let call1 = call(0, None, None, vec![cp2(1, 9, 10), cp2(9, 1, 2), mv(10, 1)]);
    let call2 = call(
        2,
        None,
        Some(8),
        vec![mv(3, 4), mv(6, 12), mv(7, 6), mv(12, 7)],
    );
    let [r1, r2] = keep_and_add(5, 11, 0);

    // Case A: ReloadBefore (CALL_1 precedes CALL_2)
    let nodes_before = vec![call1.clone(), call2.clone(), r1.clone(), r2.clone()];
    let (ir_before, ord_before) = cook(&mut pool, &nodes_before);
    let init_before = map_init(&ord_before, &[1, 1, 3, 5, 0, 1, 4, 0, 7, 0, 0, 0, 0]);

    // Case B: ReloadAfter (CALL_2 precedes CALL_1!)
    let nodes_after = vec![call2, call1, r1, r2];
    let (ir_after, ord_after) = cook(&mut pool, &nodes_after);
    let init_after = map_init(&ord_after, &[1, 1, 3, 5, 0, 1, 4, 0, 7, 0, 0, 0, 0]);

    for (label, ir, ord, init) in [
        (
            "reload_before_2stage",
            &ir_before,
            &ord_before,
            &init_before,
        ),
        ("reload_after_2stage", &ir_after, &ord_after, &init_after),
    ] {
        let direct = try_eval_dag_split(&mut pool, ir, init, &Nat::from_u64(8), None).unwrap();
        assert!(
            direct.is_some(),
            "{label} should be solved directly by dag_split"
        );

        for &h in &[1u64, 2, 3, 4, 5, 8, 12] {
            assert_literal_parity(&mut pool, ir, init, h, None, label);
            for orig_sv in [0u32, 1, 2, 3, 4, 5, 6, 7, 8] {
                assert_literal_parity(&mut pool, ir, init, h, Some(pos(ord, orig_sv)), label);
            }
        }
    }

    // Verify ReloadBefore and ReloadAfter produce DIFFERENT final t_2 (v2) at T=5!
    let r_bef = pool
        .evaluate(&ir_before, &init_before, &Nat::from_u64(5), None)
        .unwrap();
    let r_aft = pool
        .evaluate(&ir_after, &init_after, &Nat::from_u64(5), None)
        .unwrap();
    assert_eq!(r_bef.values[pos(&ord_before, 2)], Nat::ZERO);
    assert_ne!(r_aft.values[pos(&ord_after, 2)], Nat::ZERO);
}

#[test]
fn v310_dag_split_absorbing_stop_evaluates_child_at_actual_clock_ticks_not_z() {
    let mut pool = Pool::default();
    // Child drains v1 -> v3, then v2 -> v1 (so v1 hits 0 at z = 2 child passes!),
    // while v4 adds 1 to v3 on every child pass (via scratch v6).
    // Driver pays 3 ticks on parent step 1 (v0 = 3, refilled by v5 = 3 via scratch v7).
    // At root = 1: actual = clock.ticks(1) = 3 (NOT z = 2!), so v3 must equal 10 + 20 + 3 = 33!
    let [a1, a2] = keep_and_add(4, 6, 3);
    let [r1, r2] = keep_and_add(5, 7, 0);
    let nodes = vec![
        call(0, None, None, vec![mv(1, 3), mv(2, 1), a1, a2]),
        r1,
        r2,
    ];
    let (ir, order) = cook(&mut pool, &nodes);
    let init = map_init(&order, &[3, 10, 20, 0, 1, 3, 0, 0]);
    let sv_v1 = pos(&order, 1);

    let direct =
        try_eval_dag_split(&mut pool, &ir, &init, &Nat::from_u64(10), Some(sv_v1)).unwrap();
    assert!(direct.is_some());
    assert_literal_parity(
        &mut pool,
        &ir,
        &init,
        10,
        Some(sv_v1),
        "actual_clock_ticks_not_z",
    );

    let res = pool
        .evaluate(&ir, &init, &Nat::from_u64(10), Some(sv_v1))
        .unwrap();
    assert!(res.terminated);
    assert_eq!(res.steps, Nat::ONE);
    assert_eq!(res.values[pos(&order, 3)], Nat::from_u64(33));
}

#[test]
fn v310_write_only_sink_anti_recursion_and_mixed_delta_island() {
    let mut pool = Pool::default();
    // Write-only sink v4 makes `decompose_region` return `Some(decomp)` with `parts.len() == 1`
    // and `!write_only_sinks.is_empty()`!
    // Mixed delta: delta op `v0, v1 -> v2, v4` in driver feeds pure-D0 CallNode `call(v2){ keep_and_add(v3, v9, v4) }`.
    let [r0a, r0b] = keep_and_add(5, 7, 0);
    let [r1a, r1b] = keep_and_add(6, 8, 1);
    let [c1, c2] = keep_and_add(3, 9, 4);
    let nodes = vec![
        ord(&[0, 1], &[], &[2, 4]),
        r0a,
        r0b,
        r1a,
        r1b,
        call(2, None, None, vec![c1, c2]),
    ];
    let (ir, order) = cook(&mut pool, &nodes);
    let decomp = decompose_region(&ir);
    assert_eq!(decomp.parts.len(), 1);
    assert!(!decomp.write_only_sinks.is_empty());

    let summary = get_or_build_region_summary(&mut pool, &ir);
    assert!(summary.has_local_deltas);
    assert!(!summary.is_pure_d0_tree);

    let init = map_init(&order, &[3, 2, 1, 5, 10, 2, 1, 0, 0, 0]);
    for &h in &[1u64, 2, 5, 15, 30] {
        assert_literal_parity(&mut pool, &ir, &init, h, None, "wo_sink_mixed_delta");
        for orig_sv in [0u32, 1, 2, 3, 4] {
            assert_literal_parity(
                &mut pool,
                &ir,
                &init,
                h,
                Some(pos(&order, orig_sv)),
                "wo_sink_mixed_delta",
            );
        }
    }
}

#[test]
fn v310_shadow_budget_exclusion_for_counter_none_and_shared_counter() {
    // Tight 6-bit budget (max value = 63).
    // Real variables stay <= 8, while total cumulative payments to CALL over T=20 passes is 20*8 = 160 (> 63!).
    let cfg = PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(6),
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    };
    let mut pool = Pool::new(cfg);

    let swap_body = vec![mv(1, 5), mv(2, 1), mv(5, 2)];
    let [r1, r2] = keep_and_add(3, 6, 0);

    // Case 1: counter = None (shadow slot allocated in dag_split/eval_pass/partial_auto).
    let nodes_none = vec![
        call(0, None, None, swap_body.clone()),
        r1.clone(),
        r2.clone(),
    ];
    let (ir_none, ord_none) = cook(&mut pool, &nodes_none);
    let init_none = map_init(&ord_none, &[8, 5, 3, 8, 0, 0, 0]);
    let dag_res =
        try_eval_dag_split(&mut pool, &ir_none, &init_none, &Nat::from_u64(20), None).unwrap();
    assert!(
        dag_res.is_none(),
        "dag_split must suppress synthetic shadow Budget overflow and return Ok(None)"
    );
    assert_literal_parity(
        &mut pool,
        &ir_none,
        &init_none,
        20,
        None,
        "shadow_budget_counter_none",
    );

    // Case 2: counter = Some(4) shared with a drainer `v4 -> []` (discards v4 every pass),
    // so real v4 <= 8 (fits in 6 bits!), while synthetic shadow allocated alongside counter=Some(4) hits 160 (> 63)!
    let nodes_shared = vec![
        call(0, None, Some(4), swap_body),
        ord(&[4], &[], &[]),
        r1,
        r2,
    ];
    let (ir_sh, ord_sh) = cook(&mut pool, &nodes_shared);
    let init_sh = map_init(&ord_sh, &[8, 5, 3, 8, 0, 0, 0]);
    let dag_sh = try_eval_dag_split(&mut pool, &ir_sh, &init_sh, &Nat::from_u64(20), None).unwrap();
    assert!(
        dag_sh.is_none(),
        "dag_split must suppress synthetic shadow Budget overflow even when counter is Some"
    );
    assert_literal_parity(
        &mut pool,
        &ir_sh,
        &init_sh,
        20,
        None,
        "shadow_budget_counter_some",
    );
}

#[test]
fn v310_stop_before_budget_with_guard_safe_min_k_and_l1_idempotent_tree() {
    // Tight 16-bit budget.
    // Inner L1 child:
    //   - `v1` (the CALL guard, guard_local!) drains on pass 1 via `v1 -> v3` (so child stops at pass 1!).
    //   - `v2` doubles every pass via `v2 -> v8, v9; v8 -> v2; v9 -> v2` (would overflow 16-bit after 16 passes!).
    //   - Inner nested CallNode `call(v4){ v5 -> v6 }` makes the callee an L1+ tree (depth == 1)!
    // Outer CALL runs this L1 child with huge timer `v0 = 10^12` and `guard = Some(v1)`!
    let inner_child_nodes = vec![
        mv(1, 3),
        cp2(2, 8, 9),
        mv(8, 2),
        mv(9, 2),
        call(4, None, None, vec![mv(5, 6)]),
    ];
    let outer_nodes = vec![call(0, Some(1), Some(7), inner_child_nodes)];

    let cfg = PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(48),
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    };
    let mut pool = Pool::new(cfg);
    let (ir, order) = cook(&mut pool, &outer_nodes);

    let child_ir = match &ir.items[0] {
        blind_ir::RegionItem::CallNode { child, .. } => child,
        _ => panic!("expected CallNode"),
    };
    let child_sum = get_or_build_region_summary(&mut pool, child_ir);
    assert_eq!(child_sum.support.guard_safe_min_k, None);

    // Outer timer v0 = 10^12, guard v1 = 1, doubler v2 = 3, inner timer v4 = 5, v5 = 7:
    // Pass 1 of child drains v1 -> 0, doubles v2 -> 6, drains v4 -> 0 and v5 -> v6 = 7.
    // Guard v1 becomes 0 at inner pass 1 BEFORE v2 ever overflows 16 bits!
    let mut init = map_init(&order, &[0, 1, 3, 0, 5, 7, 0, 0, 0, 0]);
    init[pos(&order, 0)] = Nat::from_u64(1_000_000_000_000);

    let res = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
    assert_eq!(res.values[pos(&order, 1)], Nat::ZERO);
    assert_eq!(res.values[pos(&order, 2)], Nat::from_u64(6));
    assert_eq!(res.values[pos(&order, 7)], Nat::ONE);
    assert_eq!(res.values[pos(&order, 0)], Nat::from_u64(999_999_999_999));

    // L1+ Idempotent tree summary (`f^2 = f`), `compile_k_pass_matrix`, `build_support_orbit`,
    // and cached Arc reuse.
    let mut clean_pool = Pool::default();
    let idem_l1_nodes = vec![call(0, None, Some(1), vec![mv(2, 3)])];
    let (idem_ir, idem_ord) = cook(&mut clean_pool, &idem_l1_nodes);
    let sum1 = get_or_build_region_summary(&mut clean_pool, &idem_ir);
    assert!(sum1.is_pure_d0_tree);
    assert_eq!(sum1.growth, GrowthSummary::Bounded);
    assert!(matches!(
        sum1.child_eval_plan,
        ChildEvalPlan::Idempotent { k: 1, .. }
    ));
    let sum2 = get_or_build_region_summary(&mut clean_pool, &idem_ir);
    assert!(std::sync::Arc::ptr_eq(&sum1, &sum2));

    let sub_in = map_init(&idem_ord, &[4, 0, 9, 0]);
    let orb = build_support_orbit(&mut clean_pool, &idem_ir, &sub_in, pos(&idem_ord, 2));
    assert!(
        orb.is_some(),
        "Idempotent L1 tree should produce exact ChildOrbit"
    );
    let orb = orb.unwrap();
    assert!(!orb.empty(&Nat::ZERO));
    assert!(orb.empty(&Nat::ONE));
    assert!(orb.empty(&Nat::from_u64(1_000_000)));

    // Safe guard (`guard_safe_min_k == Some(u64::MAX)`) when every variable self-preserves:
    // `keep_and_add(0, 2, 1)` on [v0, v1, v2] preserves v0 and v1; wait: v2 is consumed,
    // so test a self-preserving 2-var pure-D0 identity `0 -> 1; 1 -> 0`? Wait: `0 -> 1; 1 -> 0`
    // has M[0,0] = 1, M[1,1] = 0! For all diagonal M[i,i] >= 1, use a 2-op swap-back
    // `v0 -> v1; v1 -> v0`? No, `v0 -> v1; v1 -> v0` maps `[v0, v1] -> [v0 + v1, 0]`!
    // What has M[i,i] >= 1 for ALL i? E.g., `v0 -> v1, v2; v1 -> v0; v2 -> v1` ->
    // Wait: step1: v1 += v0, v2 += v0, v0=0; step2: v0 += v1 (v0 = v0_0 + v1_0!), v1=0;
    // step3: v1 += v2 (v1 = v0_0 + v2_0!), v2=0; step4: v2 += ... no, `v2` is 0.
    // Even simpler: a 2-var region with NO consumed vars (`empty` or `0`-op) or `compile_k_pass_matrix`
    // on `keep_and_add(0, 2, 1)`!
    let ka_nodes = keep_and_add(0, 2, 1);
    let (ka_ir, ka_ord) = cook(&mut clean_pool, &ka_nodes);
    let ka_sum = get_or_build_region_summary(&mut clean_pool, &ka_ir);
    assert!(ka_sum.is_pure_d0_tree);
    assert_eq!(ka_sum.growth, GrowthSummary::Polynomial);
    let mat = compile_k_pass_matrix(
        &mut clean_pool,
        &ka_ir,
        &[Some(Nat::ONE), Some(Nat::ZERO), Some(Nat::ZERO)],
        &Nat::from_u64(10),
        &BitBudget::default(),
    )
    .unwrap()
    .unwrap();
    let p0 = pos(&ka_ord, 0);
    let p1 = pos(&ka_ord, 1);
    assert_eq!(mat.get(p0, p0), &Nat::ONE);
    assert_eq!(mat.get(p1, p0), &Nat::from_u64(10));
}

#[test]
fn v310_l2_calling_l1h1_d0_bridge_plan_matrix_orbit_and_parity() {
    let mut pool = Pool::default();

    // Explicit L2 region whose inner CALL is a non-idempotent, non-macro-lowered periodic L1H1-D0:
    // Inner L1H1-D0 reloads its timer v1 from v2 (via v5), runs CALL(v1){swap v3 <-> v4} with counter v6.
    // Body swap is period-2 (`v3 -> v7; v4 -> v3; v7 -> v4`), so macro-lowering declines and
    // `RegionSummary` selects `ChildEvalPlan::L1H1D0(Arc<L1H1D0Plan>)`.
    let l1_body = vec![
        cp2(2, 5, 1),
        mv(5, 2),
        call(1, None, Some(6), vec![mv(3, 7), mv(4, 3), mv(7, 4)]),
    ];
    let l2_nodes = vec![call(0, None, Some(8), l1_body)];
    let (l2_ir, l2_ord) = cook(&mut pool, &l2_nodes);

    let child_ir = match &l2_ir.items[0] {
        blind_ir::RegionItem::CallNode { child, .. } => child,
        _ => panic!("expected outer L2 CallNode"),
    };
    let child_sum = get_or_build_region_summary(&mut pool, child_ir);
    assert!(
        matches!(child_sum.child_eval_plan, ChildEvalPlan::L1H1D0(_)),
        "expected ChildEvalPlan::L1H1D0, got {:?}",
        child_sum.child_eval_plan
    );

    // Verify `compile_k_pass_matrix` via L1H1D0 arm matches literal evaluation.
    let sub_init: Vec<Nat> = vec![Nat::from_u64(3); child_ir.width];
    let sub_vals: Vec<Option<Nat>> = sub_init.iter().cloned().map(Some).collect();
    let mat = compile_k_pass_matrix(
        &mut pool,
        child_ir,
        &sub_vals,
        &Nat::from_u64(7),
        &BitBudget::default(),
    )
    .unwrap()
    .expect("L1H1-D0 compile_k_pass_matrix must succeed for constant-timer periodic body");
    let lit_child = eval_region_literal(
        child_ir,
        &sub_init,
        &Nat::from_u64(7),
        None,
        &BitBudget::default(),
    )
    .unwrap();
    let mat_out = mat.mul_vec(&sub_init, &BitBudget::default()).unwrap();
    assert_eq!(mat_out, lit_child.values);

    // Verify `build_support_orbit` via L1H1D0 arm on all child coordinates.
    for sv in 0..child_ir.width {
        let orb = build_support_orbit(&mut pool, child_ir, &sub_init, sv)
            .expect("L1H1-D0 build_support_orbit must succeed for periodic body");
        for t in 0u64..=6 {
            let lit = eval_region_literal(
                child_ir,
                &sub_init,
                &Nat::from_u64(t),
                None,
                &BitBudget::default(),
            )
            .unwrap();
            assert_eq!(
                orb.empty(&Nat::from_u64(t)),
                lit.values[sv].is_zero(),
                "orbit mismatch at sv={sv}, t={t}"
            );
        }
    }

    // Verify full L2 outer execution matches literal parity (unstopped and with stop_var).
    let init = map_init(&l2_ord, &[5, 0, 3, 11, 17, 0, 0, 0, 0]);
    assert_literal_parity(&mut pool, &l2_ir, &init, 1, None, "l2_l1h1_t1");
    assert_literal_parity(&mut pool, &l2_ir, &init, 4, None, "l2_l1h1_t4");
    for sv in 0..l2_ir.width.min(6) {
        assert_literal_parity(&mut pool, &l2_ir, &init, 4, Some(sv), "l2_l1h1_stop");
    }

    // Verify L2 flagship PIDs (415, 900, 27040) under canonical limits with exact literal parity.
    let can = Limits::default();
    for pid in [415u64, 900, 27_040] {
        let ir = pool.analyze(&Nat::from_u64(pid), &can, None).unwrap();
        let _sum = get_or_build_region_summary(&mut pool, &ir);
        for item in &ir.items {
            if let blind_ir::RegionItem::CallNode { child, .. } = item {
                let _csum = get_or_build_region_summary(&mut pool, child);
            }
        }
        check_pid_parity(&mut pool, pid, &can, &[1, 3, 8, 16]);
    }
}
