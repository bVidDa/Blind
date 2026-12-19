//! Wave 4 (`v3.2.0-rc1`) verification suite:
//! - 3-prime 31-bit CRT-NTT (`Nat::mul_ref`, `Nat::sqr_ref`), zero-alloc `MatrixHash` parity
//! - Persistent `BrentState`, `feedback::step` `smp` reuse & `sv` stop check, safe `DISPATCH_NO_*`
//! - Ephemeral derived matrix powers (`persist = false`)
//! - DiskStore v5-safe `Pool` compaction (`Alias` `PidIndex`, lazy `SupportGraph`, `O(1)` `dirty_hier`,
//!   bounded `QuotientCache`, unified `EvictKey::PhaseAtlas`).

use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::{MatrixHash, NatMatrix};
use blind_core::hierarchy::inductive::eval_region_inductive;
use blind_core::literal::eval_region_literal;
use blind_core::pool::quotient_cache::{
    MAX_COLLIDED_PIDS_PER_ENTRY, MAX_QUOTIENT_ENTRIES, MAX_STRICT_CLASSES,
};
use blind_core::pool::QuotientCache;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp, Hasher128};

fn make_nat_limbs(seed_init: u64, limbs: usize) -> Nat {
    let mut seed = seed_init;
    let mut bytes = Vec::with_capacity(limbs * 4);
    for _ in 0..limbs {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let w = ((seed >> 16) as u32) | 1;
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    Nat::from_le_bytes(&bytes)
}

#[test]
fn v320_w4_ntt_1mbit_and_zero_alloc_matrix_hash_parity() {
    // 1. Verify bit-identical `MatrixHash` against reference `to_le_bytes()` hashing (DiskStore v5).
    let budget = BitBudget::default();
    let vals = vec![
        Nat::ZERO,
        Nat::ONE,
        Nat::from_u64(0xFF),
        Nat::from_u64(0x0102_0304_0506_0708),
        Nat::from_u64(u64::MAX),
        Nat::from_u128(u64::MAX as u128 + 1),
        Nat::from_u128(u128::MAX),
        Nat::from_u64(2)
            .pow_u64_budget(73, &budget)
            .unwrap()
            .add_u64(0xDEAD_BEEF),
        Nat::from_u64(2)
            .pow_u64_budget(257, &budget)
            .unwrap()
            .add_u64(42),
    ];
    let mat = NatMatrix::from_dense(3, 3, vals.clone());
    let mut ref_h = Hasher128::new();
    ref_h.write_u64(3);
    ref_h.write_u64(3);
    for (idx, v) in vals.iter().enumerate() {
        if !v.is_zero() {
            ref_h.write_u64(idx as u64);
            let le = v.to_le_bytes();
            ref_h.write_u64(le.len() as u64);
            ref_h.write_bytes(&le);
        }
    }
    assert_eq!(mat.hash, MatrixHash(ref_h.finish().0));

    // 2. 1M-bit (`32_768` u32 limbs) NTT mul & sqr exactness + timing check.
    let a = make_nat_limbs(0x1234_5678_9ABC_DEF1, 32_768);
    let b = make_nat_limbs(0xFEDC_BA98_7654_3211, 32_768);
    assert!(a.bit_len() >= 1_000_000 && b.bit_len() >= 1_000_000);

    let t0 = Instant::now();
    let prod = a.mul_ref(&b);
    let mul_us = t0.elapsed().as_micros();

    let t1 = Instant::now();
    let sq = a.sqr_ref();
    let sqr_us = t1.elapsed().as_micros();

    // Cross-check algebraic identity: (a + b)^2 - a^2 - b^2 == 2*a*b (exact mod 2^64-59 & full!).
    let m = 0xFFFF_FFFF_FFFF_FFC5u64;
    let (_, ra) = a.div_rem_u64(m);
    let (_, rb) = b.div_rem_u64(m);
    let (_, rp) = prod.div_rem_u64(m);
    let (_, rs) = sq.div_rem_u64(m);
    assert_eq!(rp, ((ra as u128 * rb as u128) % m as u128) as u64);
    assert_eq!(rs, ((ra as u128 * ra as u128) % m as u128) as u64);
    assert_eq!(
        a.add_ref(&b)
            .sqr_ref()
            .sub_checked(&sq)
            .unwrap()
            .sub_checked(&b.sqr_ref())
            .unwrap(),
        prod.add_ref(&prod)
    );
    eprintln!("[v320_w4 NTT 1M-bit] mul={mul_us}us sqr={sqr_us}us");
}

#[test]
fn v320_w4_pool_compaction_lazy_support_pid_index_and_quotient_bounds() {
    let mut pool = Pool::default();

    // 1. PidIndex 4 public read-only methods + reverse_pids immediately after analyze() (no evaluate!).
    assert!(pool.pid_index().is_empty());
    let ir_d0 = pool
        .analyze(&Nat::from_u64(7), &Limits::d0(), None)
        .unwrap();
    let ir_l0 = pool
        .analyze(&Nat::from_u64(7), &Limits::l0(), None)
        .unwrap();
    let ir_def = pool
        .analyze(&Nat::from_u64(7), &Limits::default(), None)
        .unwrap();
    let custom = Limits {
        max_depth: Some(3),
        ..Limits::default()
    };
    let ir_cust = pool.analyze(&Nat::from_u64(7), &custom, None).unwrap();
    assert_eq!(pool.pid_index().len(), 4);
    assert!(!pool.pid_index().is_empty());
    assert!(pool
        .pid_index()
        .contains_key(&(Nat::from_u64(7), Limits::d0())));
    assert_eq!(
        pool.pid_index().get(&(Nat::from_u64(7), Limits::d0())),
        Some(&ir_d0.ir_hash)
    );
    assert_eq!(
        pool.pid_index().get(&(Nat::from_u64(7), Limits::l0())),
        Some(&ir_l0.ir_hash)
    );
    assert_eq!(
        pool.pid_index().get(&(Nat::from_u64(7), Limits::default())),
        Some(&ir_def.ir_hash)
    );
    assert_eq!(
        pool.pid_index().get(&(Nat::from_u64(7), custom)),
        Some(&ir_cust.ir_hash)
    );
    // Reverse PID MUST be recorded on analyze() without evaluate().
    let mat_d0 = NatMatrix::from_d0_ops(ir_d0.flat_ops().unwrap(), ir_d0.width);
    assert!(pool.lookup_matrix_pid(&mat_d0.hash).is_some());

    // 2. Lazy SupportGraph when stop_variable is None (still records d0_links!).
    let mut lazy_pool = Pool::default();
    let pure_ir = lazy_pool
        .analyze(&Nat::from_u64(7), &Limits::d0(), None)
        .unwrap();
    let init = vec![Nat::ONE; pure_ir.width];
    let _ = lazy_pool
        .evaluate(&pure_ir, &init, &Nat::from_u64(50), None)
        .unwrap();
    assert_eq!(lazy_pool.stats().support_entries, 0);
    assert!(lazy_pool.get_d0_link(&pure_ir.ir_hash).is_some());
    // Now evaluate with stop_variable = Some(0) -> SupportGraph materializes lazily!
    let _ = lazy_pool
        .evaluate(&pure_ir, &init, &Nat::from_u64(50), Some(0))
        .unwrap();
    assert_eq!(lazy_pool.stats().support_entries, 1);

    // 3. Bounded QuotientCache caps (`65_536`, `131_072`, `64`).
    assert_eq!(MAX_QUOTIENT_ENTRIES, 65_536);
    assert_eq!(MAX_STRICT_CLASSES, 131_072);
    assert_eq!(MAX_COLLIDED_PIDS_PER_ENTRY, 64);
    let mut qc = QuotientCache::new();
    let qh = [7u8; 32];
    qc.record_or_lookup(qh, 0, "1", "PureD0", Some(true));
    for i in 2..=120u64 {
        let r = qc.record_or_lookup(qh, 0, i.to_string(), "PureD0", Some(true));
        assert!(r.is_hit());
    }
    let entry = qc.lookup(qh, 0).unwrap();
    assert_eq!(entry.collided_pids.len(), MAX_COLLIDED_PIDS_PER_ENTRY);
    assert_eq!(qc.stats().dualities_detected, 119);

    // 4. Unified EvictKey::PhaseAtlas eviction under tight budget.
    let mut tight = Pool::new(PoolConfig {
        max_ram_bytes: 2048,
        ..PoolConfig::default()
    });
    for p in 1u64..=40 {
        let ir_p = tight
            .analyze(&Nat::from_u64(p), &Limits::l0(), None)
            .unwrap();
        let _ = tight.get_or_build_phase_atlas(&ir_p, 0);
    }
    assert!(tight.stats().evictions > 0);
    assert!(tight.stats().tracked_bytes <= 2048);
}

#[test]
fn v320_w4_deep_hierarchy_brent_smp_dispatch_and_ephemeral_powers() {
    let mut pool = Pool::default();
    let ops = |list: &[(&[u32], &[u32], &[u32])]| -> Vec<Node> {
        list.iter()
            .map(|&(a, g, t)| Node::Ordinary(Row::new(a, g, t)))
            .collect()
    };
    let call_n = |t: u32, g: Option<u32>, c: Option<u32>, body: Vec<Node>| Node::Call {
        header: Row::new(
            &[t][..],
            g.into_iter().collect::<Vec<_>>(),
            c.into_iter().collect::<Vec<_>>(),
        ),
        body,
    };

    // 1. State-dependent killable guard: first evaluate with guard=1 (cannot kill call, body
    //    shares var 0 with outer flat op so not autonomous), then evaluate with guard=0 (call IS
    //    dead -> must still succeed and match literal!).
    let mut gnodes = vec![call_n(
        2,
        Some(4),
        Some(3),
        ops(&[(&[0, 1], &[], &[7]), (&[7], &[], &[0])]),
    )];
    gnodes.extend(ops(&[
        (&[5], &[], &[2, 6]),
        (&[6], &[], &[5]),
        (&[0], &[], &[8]),
        (&[8], &[], &[0]),
    ]));
    let (pid_g, ord_g) = encode(&gnodes, &Limits::default()).unwrap();
    let ir_g = pool.analyze(&pid_g, &Limits::default(), None).unwrap();
    let map_init = |ord: &[u32], orig: &[u64]| -> Vec<Nat> {
        ord.iter()
            .map(|&v| Nat::from_u64(orig[v as usize]))
            .collect()
    };
    let init_live = map_init(&ord_g, &[5, 3, 2, 0, 1, 2, 0, 0, 0]);
    let init_dead = map_init(&ord_g, &[5, 3, 2, 0, 0, 2, 0, 0, 0]);
    for init in [&init_live, &init_dead] {
        for t in [12u64, 35] {
            let tn = Nat::from_u64(t);
            let got = pool.evaluate(&ir_g, init, &tn, Some(0)).unwrap();
            let lit =
                eval_region_literal(&ir_g, init, &tn, Some(0), &pool.config().bit_budget).unwrap();
            assert_eq!(
                (&got.values, &got.steps, got.terminated),
                (&lit.values, &lit.steps, lit.terminated)
            );
            if matches!(lit.first_zero, StopResult::Found(_)) {
                assert_eq!(got.first_zero, lit.first_zero);
            }
        }
    }

    // 2. Stop inside feedback::extend_smp window (around step 18) matches eval_region_literal!
    // Build a coupled call region with countdown hitting 0 around step 18.
    let body_sub = ops(&[(&[0, 1], &[], &[2]), (&[2], &[], &[1])]);
    let mut smp_nodes = vec![call_n(3, None, None, body_sub)];
    smp_nodes.extend(ops(&[(&[4], &[], &[3, 5]), (&[5], &[], &[4])]));
    let (pid_s, ord_s) = encode(&smp_nodes, &Limits::default()).unwrap();
    let ir_s = pool.analyze(&pid_s, &Limits::default(), None).unwrap();
    let sv_s = ord_s.iter().position(|&v| v == 0).unwrap();
    let init_s = map_init(&ord_s, &[18, 1, 0, 1, 1, 0]);
    let tn = Nat::from_u64(100);
    let budget_s = pool.config().bit_budget;
    let got_ind =
        eval_region_inductive(&mut pool, &ir_s, &init_s, &tn, Some(sv_s), &budget_s).unwrap();
    let lit_s = eval_region_literal(&ir_s, &init_s, &tn, Some(sv_s), &budget_s).unwrap();
    assert_eq!(got_ind.values, lit_s.values);
    assert_eq!(got_ind.steps, lit_s.steps);
    assert_eq!(got_ind.terminated, lit_s.terminated);
    assert_eq!(got_ind.first_zero, lit_s.first_zero);

    // 3. Persistent BrentState catches a core cycle of period 260 (> old 256 stall cap)
    //    with a write_only observer var in milliseconds up to 10^9 steps!
    // 260-state countdown/reset via a flat region passed directly to eval_region_inductive:
    // Use a 2-phase cycle with period 260: a 13-cycle x 20-cycle = lcm(13, 20) = 260!
    // Build with 2 disjoint cycles of lengths 13 and 20 (both non-polynomial permutations) + write_only sink!
    let mut cyc_ops = Vec::new();
    // Cycle A: vars 0..13 (shift with temp 33) -> period 13
    // Cycle B: vars 13..33 (shift with temp 34) -> period 20
    // Observer: var 35 incremented from var 0 via fanout (write_only!).
    cyc_ops.push(CompactOp::from_slices(&[0], &[], &[33, 35]));
    for i in 1..13u32 {
        cyc_ops.push(CompactOp::from_slices(&[i], &[], &[i - 1]));
    }
    cyc_ops.push(CompactOp::from_slices(&[33], &[], &[12]));
    cyc_ops.push(CompactOp::from_slices(&[13], &[], &[34]));
    for i in 14..33u32 {
        cyc_ops.push(CompactOp::from_slices(&[i], &[], &[i - 1]));
    }
    cyc_ops.push(CompactOp::from_slices(&[34], &[], &[32]));
    let cyc_ir = region_from_flat_ops(cyc_ops, 36);
    let mut cyc_init = vec![Nat::ZERO; 36];
    cyc_init[0] = Nat::from_u64(3);
    cyc_init[13] = Nat::from_u64(5);
    let budget = pool.config().bit_budget;
    let t_big = Nat::from_u64(1_000_000_000);
    let t_brent = Instant::now();
    let res_big =
        eval_region_inductive(&mut pool, &cyc_ir, &cyc_init, &t_big, None, &budget).unwrap();
    assert!(
        t_brent.elapsed().as_millis() < 2000,
        "persistent BrentState should catch period-260 cycle fast"
    );
    // In 10^9 steps: var 0 visits position 0 at t = 0, 13, 26, ..., floor((10^9 - 1)/13) + 1 = 76_923_077 times,
    // adding 3 to write_only var 35 each time -> 230_769_231!
    assert_eq!(res_big.values[35], Nat::from_u64(76_923_077 * 3));
    let t_small = Nat::from_u64(300);
    let res_s =
        eval_region_inductive(&mut pool, &cyc_ir, &cyc_init, &t_small, None, &budget).unwrap();
    let lit_c = eval_region_literal(&cyc_ir, &cyc_init, &t_small, None, &budget).unwrap();
    assert_eq!(res_s.values, lit_c.values);

    // 4. Ephemeral derived matrix powers do NOT leak into DiskStore v5 persistence iterators.
    let mut eph_pool = Pool::default();
    let mut l1 = ops(&[(&[2], &[], &[3, 6]), (&[6], &[], &[2])]);
    l1.push(call_n(
        3,
        None,
        None,
        ops(&[(&[0], &[], &[7]), (&[7], &[], &[1]), (&[1], &[], &[0])]),
    ));
    l1.extend(ops(&[(&[4, 0], &[], &[5]), (&[5], &[], &[0])]));
    let (l1_pid, l1_ord) = encode(&l1, &Limits::default()).unwrap();
    let l1_ir = eph_pool.analyze(&l1_pid, &Limits::default(), None).unwrap();
    let l1_init = map_init(&l1_ord, &[5, 2, 3, 0, 0, 0, 0, 0]);
    let _ = eph_pool
        .evaluate(&l1_ir, &l1_init, &Nat::from_u64(500), None)
        .unwrap();
    assert_eq!(
        eph_pool.power_plan_entries().count(),
        0,
        "lifted L1 derived matrix power plan must stay ephemeral"
    );
    assert_eq!(
        eph_pool.power_product_entries().count(),
        0,
        "lifted L1 derived matrix power product must stay ephemeral"
    );
}
