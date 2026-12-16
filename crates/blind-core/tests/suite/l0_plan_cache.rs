use std::sync::Arc;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{encode, Limits, Node, Row};
use blind_core::l0::{eval_l0_collaborative, L0Plan, L0PlanKind};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp, RegionIr};

fn r(src: &[u32], g: &[u32], dst: &[u32]) -> Node {
    Node::Ordinary(Row::new(src, g, dst))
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

fn remap(vals: &[u64], order: &[u32]) -> Vec<Nat> {
    order
        .iter()
        .map(|&o| Nat::from_u64(vals[o as usize]))
        .collect()
}

fn pos(order: &[u32], v: u32) -> usize {
    order.iter().position(|&o| o == v).unwrap()
}

/// Exact `.xd` `$divmod(n, d)` AST from `examples/arithmetic.xd`.
fn divmod_nodes() -> Vec<Node> {
    // 0=n, 1=d, 2=q, 3=rem, 4=one, 5=go, 6=t, 7=u, 8=ok, 9=one_bak, 10=trash, 11=d_add
    let body = vec![
        r(&[3, 1], &[], &[7]),
        r(&[4], &[], &[8, 9]),
        r(&[9], &[], &[4]),
        r(&[8], &[1], &[10]),
        r(&[7], &[1], &[3, 11]),
        r(&[7], &[], &[1]),
        r(&[11], &[], &[1]),
        r(&[5], &[], &[10]),
        r(&[8], &[], &[5, 2]),
    ];
    vec![r(&[0], &[], &[3, 6]), call(6, &[5], &[], body)]
}

/// Exact `.xd` `$binomial_inv2(n)` AST from `examples/binomial_inverse.xd`.
fn binomial_inv2_nodes() -> Vec<Node> {
    // 0=n, 1=k, 2=rem, 3=step, 4=go, 5=c, 6=budget, 7=u, 8=ok, 9=cbak, 10=trash, 11=step_add, 12=c2
    let body = vec![
        r(&[2, 3], &[], &[7]),
        r(&[5], &[], &[8, 9]),
        r(&[9], &[], &[5]),
        r(&[8], &[3], &[10]),
        r(&[7], &[3], &[2, 11]),
        r(&[7], &[], &[3]),
        r(&[11], &[], &[3]),
        r(&[4], &[], &[10]),
        r(&[8], &[], &[4, 1]),
        r(&[5], &[4], &[3, 12]),
        r(&[12], &[], &[5]),
    ];
    vec![r(&[0], &[], &[2, 6]), call(6, &[4], &[], body)]
}

/// Exact `.xd` `$stern_brocot_steps(a, b)` AST from `examples/stern_brocot.xd`.
fn stern_brocot_nodes() -> Vec<Node> {
    // 0=a, 1=b, 2=steps, 3=rem_a, 4=rem_b, 5=one, 6=b1, 7=b2, 8=budget, 9=common,
    // 10=f1, 11=ob, 12=f2, 13=ob2
    let body = vec![
        r(&[3, 4], &[], &[9]),
        r(&[5], &[], &[10, 11]),
        r(&[11], &[], &[5]),
        r(&[10], &[3], &[2]),
        r(&[5], &[], &[12, 13]),
        r(&[13], &[], &[5]),
        r(&[12], &[4], &[2]),
        r(&[9], &[3], &[4]),
        r(&[9], &[4], &[3]),
        r(&[9], &[], &[3, 4]),
    ];
    vec![
        r(&[0], &[], &[3, 6]),
        r(&[1], &[], &[4, 7]),
        r(&[6], &[], &[8]),
        r(&[7], &[], &[8]),
        call(8, &[], &[], body),
    ]
}

#[test]
fn xd_divmod_binomial_inv2_stern_brocot_parity_and_cache_reuse() {
    let mut pool = Pool::default();

    // 1. $divmod
    let (dm_ir, dm_ord) = build_ir(&divmod_nodes());
    for (n, d) in [(43u64, 5u64), (100, 7), (17, 17), (5, 9)] {
        let mut orig = [0u64; 12];
        (orig[0], orig[1], orig[4], orig[5]) = (n, d, 1, 1);
        let init = remap(&orig, &dm_ord);
        let fast = pool.evaluate(&dm_ir, &init, &Nat::ONE, None).unwrap();
        let lit =
            eval_region_literal(&dm_ir, &init, &Nat::ONE, None, &pool.config().bit_budget).unwrap();
        assert_eq!(fast.values, lit.values);
        assert_eq!(fast.values[pos(&dm_ord, 2)], Nat::from_u64(n / d));
        assert_eq!(fast.values[pos(&dm_ord, 3)], Nat::from_u64(n % d));
    }
    let mut dm_big = [0u64; 12];
    (dm_big[0], dm_big[1], dm_big[4], dm_big[5]) = (1_000_000_000, 7, 1, 1);
    let dm_init = remap(&dm_big, &dm_ord);
    let _ = pool.evaluate(&dm_ir, &dm_init, &Nat::ONE, None).unwrap();
    let (_, hits0, misses0) = pool.l0_plan_cache_stats();
    let t0 = Instant::now();
    for _ in 0..20 {
        let res = pool.evaluate(&dm_ir, &dm_init, &Nat::ONE, None).unwrap();
        assert_eq!(res.values[pos(&dm_ord, 2)], Nat::from_u64(142_857_142));
        assert_eq!(res.values[pos(&dm_ord, 3)], Nat::from_u64(6));
    }
    let dm_ns = t0.elapsed().as_nanos() / 20;
    eprintln!("warm $divmod(1e9, 7): {dm_ns} ns");
    let (_, hits1, misses1) = pool.l0_plan_cache_stats();
    assert_eq!(
        misses1, misses0,
        "warm divmod should have 0 new L0Plan misses"
    );
    assert_eq!(hits1, hits0 + 20);
    assert!(
        dm_ns < 2_000_000,
        "warm divmod unexpectedly slow: {dm_ns}ns"
    );

    // 2. $binomial_inv2
    let (bi_ir, bi_ord) = build_ir(&binomial_inv2_nodes());
    for n in [10u64, 55, 500] {
        let mut orig = [0u64; 13];
        (orig[0], orig[3], orig[4], orig[5]) = (n, 1, 1, 1);
        let init = remap(&orig, &bi_ord);
        let fast = pool.evaluate(&bi_ir, &init, &Nat::ONE, None).unwrap();
        let lit =
            eval_region_literal(&bi_ir, &init, &Nat::ONE, None, &pool.config().bit_budget).unwrap();
        assert_eq!(fast.values, lit.values);
    }
    let mut bi_big = [0u64; 13];
    (bi_big[0], bi_big[3], bi_big[4], bi_big[5]) = (5_000_000_000, 1, 1, 1);
    let bi_init = remap(&bi_big, &bi_ord);
    let _ = pool.evaluate(&bi_ir, &bi_init, &Nat::ONE, None).unwrap();
    let (_, bh0, bm0) = pool.l0_plan_cache_stats();
    let t_bi = Instant::now();
    for _ in 0..20 {
        let res = pool.evaluate(&bi_ir, &bi_init, &Nat::ONE, None).unwrap();
        assert_eq!(res.values[pos(&bi_ord, 1)], Nat::from_u64(99_999));
        assert_eq!(res.values[pos(&bi_ord, 2)], Nat::from_u64(50_000));
    }
    eprintln!(
        "warm $binomial_inv2(5e9): {} ns",
        t_bi.elapsed().as_nanos() / 20
    );
    let (_, bh1, bm1) = pool.l0_plan_cache_stats();
    assert_eq!(bm1, bm0);
    assert_eq!(bh1, bh0 + 20);

    // 3. $stern_brocot_steps
    let (sb_ir, sb_ord) = build_ir(&stern_brocot_nodes());
    for (a, b) in [(13u64, 8u64), (21, 13), (100, 35)] {
        let mut orig = [0u64; 14];
        (orig[0], orig[1], orig[5]) = (a, b, 1);
        let init = remap(&orig, &sb_ord);
        let fast = pool.evaluate(&sb_ir, &init, &Nat::ONE, None).unwrap();
        let lit =
            eval_region_literal(&sb_ir, &init, &Nat::ONE, None, &pool.config().bit_budget).unwrap();
        assert_eq!(fast.values, lit.values);
    }
    let mut sb_big = [0u64; 14];
    (sb_big[0], sb_big[1], sb_big[5]) = (1_000_000_000, 7, 1);
    let sb_init = remap(&sb_big, &sb_ord);
    let _ = pool.evaluate(&sb_ir, &sb_init, &Nat::ONE, None).unwrap();
    let (_, sh0, sm0) = pool.l0_plan_cache_stats();
    let t_sb = Instant::now();
    for _ in 0..20 {
        let res = pool.evaluate(&sb_ir, &sb_init, &Nat::ONE, None).unwrap();
        assert_eq!(res.values[pos(&sb_ord, 2)], Nat::from_u64(285_714_291));
        assert_eq!(res.values[pos(&sb_ord, 3)], Nat::ONE);
        assert_eq!(res.values[pos(&sb_ord, 4)], Nat::ONE);
    }
    eprintln!(
        "warm $stern_brocot_steps(1e9, 7): {} ns",
        t_sb.elapsed().as_nanos() / 20
    );
    let (_, sh1, sm1) = pool.l0_plan_cache_stats();
    assert_eq!(sm1, sm0);
    assert_eq!(sh1, sh0 + 20);
}

#[test]
fn l0_plan_cache_parity_across_d0_guardflow_crt_returns_resources_dynamic() {
    let mut pool = Pool::default();
    let budget = pool.config().bit_budget;

    // Resource loops & returns/Euclidean PIDs + GuardFlow + PureD0
    let pids: &[(u64, &[u64], u64, Option<usize>)] = &[
        (7, &[3, 4], 20, Some(0)),
        (1771, &[1, 3, 1_000_000], 1_000_000, Some(2)),
        (1879, &[50, 3, 2, 1], 120, Some(0)),
        (2402, &[50, 3, 2, 1], 120, Some(0)),
        (2420, &[50, 3, 2, 1], 120, Some(0)),
        (1039958, &[6, 5, 4, 3, 2, 1], 500, Some(0)),
    ];
    for &(pid, init_raw, st, sv) in pids {
        let ir = pool
            .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
            .unwrap();
        let init: Vec<Nat> = init_raw[..ir.width]
            .iter()
            .map(|&v| Nat::from_u64(v))
            .collect();
        let steps = Nat::from_u64(st);
        let cached1 = pool.evaluate(&ir, &init, &steps, sv).unwrap();
        let cached2 = pool.evaluate(&ir, &init, &steps, sv).unwrap();
        assert_eq!(cached1, cached2);
        let ops = ir.flat_ops().unwrap();
        let uncached =
            eval_l0_collaborative(ops, ir.width, &init, &steps, sv, &budget, true).unwrap();
        assert_eq!(
            (&cached1.values, &cached1.steps, cached1.terminated),
            (&uncached.values, &uncached.steps, uncached.terminated),
            "PID {pid} mismatch vs uncached eval_l0_collaborative"
        );
        if let Some(s) = sv {
            let fz = pool.first_zero_until(&ir, &init, &steps, s).unwrap();
            assert_eq!(fz, cached1.first_zero);
        }
    }

    // Dormant-delta CRT wake (coprime cycles 5, 7 -> wake delta after 35 steps)
    let mut crt_ops = vec![
        CompactOp::from_slices(&[13, 14], &[], &[15, 16]),
        CompactOp::from_slices(&[16], &[], &[14]),
        CompactOp::from_slices(&[12], &[1, 7], &[14]),
    ];
    for i in (0..5u32).rev() {
        crt_ops.push(CompactOp::from_slices(&[i], &[], &[(i + 1) % 5]));
    }
    for i in (0..7u32).rev() {
        crt_ops.push(CompactOp::from_slices(&[5 + i], &[], &[5 + (i + 1) % 7]));
    }
    let crt_ir = region_from_flat_ops(crt_ops.clone(), 17);
    let mut crt_in = vec![Nat::ZERO; 17];
    (crt_in[2], crt_in[8], crt_in[12], crt_in[13]) =
        (Nat::ONE, Nat::ONE, Nat::ONE, Nat::from_u64(20));
    let t200 = Nat::from_u64(200);
    let r1 = pool.evaluate(&crt_ir, &crt_in, &t200, Some(13)).unwrap();
    let r2 = pool.evaluate(&crt_ir, &crt_in, &t200, Some(13)).unwrap();
    let lit = eval_region_literal(&crt_ir, &crt_in, &t200, Some(13), &budget).unwrap();
    assert_eq!(r1, r2);
    assert_eq!(
        (&r1.values, &r1.steps, r1.terminated),
        (&lit.values, &lit.steps, lit.terminated)
    );
    assert!(r1.terminated);

    // Pure L0 plan compile classification checks
    let empty_plan = L0Plan::compile(&[], 2);
    assert!(matches!(empty_plan.kind, L0PlanKind::Empty));
    let d0_plan = L0Plan::compile(&[CompactOp::from_slices(&[0], &[], &[1])], 2);
    assert!(matches!(d0_plan.kind, L0PlanKind::PureD0(_)));
    let gf_plan = L0Plan::compile(
        &[
            CompactOp::from_slices(&[0], &[1], &[2]),
            CompactOp::from_slices(&[1], &[], &[3]),
        ],
        4,
    );
    assert!(matches!(gf_plan.kind, L0PlanKind::GuardedD0(_)));
}

#[test]
fn l0_plan_cache_eviction_and_recook_under_tight_ram() {
    let mut pool = Pool::new(PoolConfig {
        max_ram_bytes: 2048,
        ..PoolConfig::default()
    });
    let hot_ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2, 3]),
        CompactOp::from_slices(&[2], &[], &[1]),
    ];
    let hot_ir = region_from_flat_ops(hot_ops.clone(), 4);
    let p1 = pool.get_or_compile_l0_plan(hot_ir.ir_hash, &hot_ops, 4);
    let p2 = pool.get_or_compile_l0_plan(hot_ir.ir_hash, &hot_ops, 4);
    assert!(Arc::ptr_eq(&p1, &p2));
    let (_, hits, misses) = pool.l0_plan_cache_stats();
    assert_eq!((hits, misses), (1, 1));

    let init = [Nat::from_u64(500), Nat::ONE, Nat::ZERO, Nat::ZERO];
    let expected = pool
        .evaluate(&hot_ir, &init, &Nat::from_u64(600), Some(0))
        .unwrap();
    assert_eq!(expected.first_zero, StopResult::Found(Nat::from_u64(500)));

    // Churn many distinct L0 programs to force evictions, then verify exact recook.
    for k in 0u32..40 {
        let a = 2 + (k % 5);
        let b = 2 + ((k / 5) % 6);
        let c = 3 + ((k / 3) % 5);
        let ops = vec![
            CompactOp::from_slices(&[0, 1], &[], &[a, b]),
            CompactOp::from_slices(&[a], &[], &[1]),
            CompactOp::from_slices(&[b], &[0], &[c]),
            CompactOp::from_slices(&[c], &[], &[a]),
            CompactOp::from_slices(&[b], &[], &[8]),
        ];
        let ir = region_from_flat_ops(ops, 9);
        let mut x = vec![Nat::ZERO; 9];
        (x[0], x[1]) = (Nat::from_u64(25), Nat::ONE);
        let _ = pool.evaluate(&ir, &x, &Nat::from_u64(30), Some(0)).unwrap();
    }
    assert!(pool.stats().evictions > 0);
    assert!(pool.stats().tracked_bytes <= 2048 + 1024);
    let again = pool
        .evaluate(&hot_ir, &init, &Nat::from_u64(600), Some(0))
        .unwrap();
    assert_eq!(again, expected);
}

#[test]
fn l0_plan_cache_pid_51377407_cascaded_stripped_guard_and_fuzz() {
    use blind_codec::decode;
    use blind_ir::lower_tree;

    let l0_lim = Limits::l0();
    let d1_lim = Limits {
        max_depth: Some(1),
        ..Limits::default()
    };
    let mut pool = Pool::default();
    let budget = pool.config().bit_budget;

    // 1. Exact reproducer from 15,000-PID fuzz campaign: PID=51377407 (max_depth=1).
    let ir = lower_tree(&decode(&Nat::from_u64(51_377_407), &d1_lim, None).unwrap()).unwrap();
    let plan = pool.get_or_compile_l0_plan(ir.ir_hash, ir.flat_ops().unwrap(), ir.width);
    assert!(plan.stripped_guards.contains(&1));
    assert!(plan.stripped_guards.contains(&5));

    for init_u64 in [
        [1u64, 1, 2, 0, 0, 0],
        [1, 1, 2, 0, 0, 1],
        [1, 0, 2, 0, 0, 0],
        [3, 1, 5, 0, 0, 0],
        [3, 0, 5, 1, 2, 0],
        [3, 1, 5, 1, 2, 4],
    ] {
        let init: Vec<Nat> = init_u64.iter().map(|&v| Nat::from_u64(v)).collect();
        for &t in &[1u64, 8, 9, 19, 35] {
            let tn = Nat::from_u64(t);
            for sv in [None, Some(0), Some(2), Some(5)] {
                let fast = pool.evaluate(&ir, &init, &tn, sv).unwrap();
                let lit = eval_region_literal(&ir, &init, &tn, sv, &budget).unwrap();
                assert_eq!(
                    (&fast.values, &fast.steps, fast.terminated),
                    (&lit.values, &lit.steps, lit.terminated),
                    "PID 51377407 mismatch init={init_u64:?} t={t} sv={sv:?}"
                );
                if lit.terminated {
                    assert_eq!(fast.first_zero, lit.first_zero);
                }
            }
        }
    }

    // 2. Broad L0 differential fuzz across 2,500 PIDs (L0 + max_depth=1 around 51,377,407).
    let mut tested = 0usize;
    let ranges: [(u64, u64, &Limits); 3] = [
        (1, 1_500, &l0_lim),
        (154_000, 154_600, &l0_lim),
        (51_377_000, 51_377_600, &d1_lim),
    ];
    for (start, end, lim) in ranges {
        for p in start..end {
            let Ok(nodes) = decode(&Nat::from_u64(p), lim, None) else {
                continue;
            };
            let Ok(ir) = lower_tree(&nodes) else {
                continue;
            };
            let w = ir.width;
            if w == 0 || w > 12 {
                continue;
            }
            tested += 1;
            let mut init = vec![Nat::ZERO; w];
            for (i, slot) in init.iter_mut().enumerate() {
                let h = p
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(i as u64 * 17);
                if (h & 3) != 0 {
                    *slot = Nat::from_u64((h >> 3) % 5 + 1);
                }
            }
            for &t in &[9u64, 21] {
                let tn = Nat::from_u64(t);
                for sv in [None, Some((p as usize) % w)] {
                    let fast = pool.evaluate(&ir, &init, &tn, sv).unwrap();
                    let lit = eval_region_literal(&ir, &init, &tn, sv, &budget).unwrap();
                    assert_eq!(
                        (&fast.values, &fast.steps, fast.terminated),
                        (&lit.values, &lit.steps, lit.terminated),
                        "fuzz mismatch PID={p} init={init:?} t={t} sv={sv:?}"
                    );
                    if lit.terminated {
                        assert_eq!(fast.first_zero, lit.first_zero);
                    }
                }
            }
        }
    }
    assert!(tested >= 1_500);

    // 3. Verify Wave 18 L0PlanExt (grading + periodic_block) runs cleanly via Pool::evaluate.
    let graded_ir = lower_tree(&decode(&Nat::from_u64(159_582), &l0_lim, None).unwrap()).unwrap();
    let g_init: Vec<Nat> = (0..graded_ir.width)
        .map(|i| Nat::from_u64((i as u64) + 3))
        .collect();
    let g_fast = pool
        .evaluate(&graded_ir, &g_init, &Nat::from_u64(40), Some(0))
        .unwrap();
    let g_lit =
        eval_region_literal(&graded_ir, &g_init, &Nat::from_u64(40), Some(0), &budget).unwrap();
    assert_eq!(
        (&g_fast.values, &g_fast.steps, g_fast.terminated),
        (&g_lit.values, &g_lit.steps, g_lit.terminated)
    );
}
