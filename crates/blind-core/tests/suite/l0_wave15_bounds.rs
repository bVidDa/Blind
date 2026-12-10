use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::census::{run_census, EngineClass};
use blind_core::l0::bounds::{
    check_certificate, check_ladder_certificate, classify_bounds, compute_core_quotient_slice,
    find_small_potential, try_eval_core_quotient_first_zero, try_prove_never_after_horizon,
    BoundKind,
};
use blind_core::l0::eval_l0_collaborative;
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::types::StopResult;
use blind_ir::{
    classify_l0_topology, cook_coexistence, find_synchronized_pair, has_finite_prefix_to_covered,
    lower_tree, prune_coexistence_prefix, prune_dead_at_cut, prune_post_pass1,
    recognize_coexistence, region_from_flat_ops, CompactOp, L0Topology, RegionIr, RegionItem,
};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(vs: &[u64]) -> Vec<Nat> {
    vs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0_flat(pid_u64: u64) -> (Arc<RegionIr>, Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid_u64), &Limits::l0(), None).expect("decode l0 pid");
    let ir = lower_tree(&nodes).expect("lower tree");
    let ops = match &ir.items[0] {
        RegionItem::FlatBlock(ops) => ops.clone(),
        other => panic!("expected FlatBlock for l0 pid {pid_u64}, got {other:?}"),
    };
    let w = ir.width;
    (ir, ops, w)
}

fn is_non_coex_general_l0(ops: &[CompactOp], w: usize) -> bool {
    if classify_l0_topology(ops, w) != L0Topology::GeneralL0 {
        return false;
    }
    let after = prune_dead_at_cut(ops, w);
    let post = prune_post_pass1(&after, w);
    let mut active = &after[..];
    if let Some(ref p) = post {
        if !p.is_empty() && p.len() < after.len() {
            if classify_l0_topology(p, w) != L0Topology::GeneralL0 {
                return false;
            }
            active = p;
        }
    }
    find_synchronized_pair(active, w).is_none() && !has_finite_prefix_to_covered(active, w)
}

fn assert_coex_tail_parity(ops: &[CompactOp], w: usize, init_u64: &[u64], t_total: u64) {
    let Some((steps, tail)) = prune_coexistence_prefix(ops, w) else {
        panic!("expected coexistence prefix pruning");
    };
    assert!(t_total >= steps as u64);
    let bgt = BitBudget::default();
    let orig_ir = region_from_flat_ops(ops.to_vec(), w);
    let tail_ir = region_from_flat_ops(tail, w);
    let init = nats(init_u64);
    let mut mid = init.clone();
    for _ in 0..steps {
        step_ops_nat(ops, &mut mid);
    }
    let rem = Nat::from_u64(t_total - steps as u64);
    let full = Nat::from_u64(t_total);
    let lit_full_all = eval_region_literal(&orig_ir, &init, &full, None, &bgt).unwrap();
    let lit_tail_all = eval_region_literal(&tail_ir, &mid, &rem, None, &bgt).unwrap();
    assert_eq!(
        lit_full_all.values, lit_tail_all.values,
        "unstopped parity mismatch"
    );
    for sv in 0..w {
        let lit_full = eval_region_literal(&orig_ir, &init, &full, Some(sv), &bgt).unwrap();
        let lit_tail = eval_region_literal(&tail_ir, &mid, &rem, Some(sv), &bgt).unwrap();
        let early_zero = matches!(&lit_full.first_zero, StopResult::Found(t) if t <= &Nat::from_u64(steps as u64));
        if !early_zero {
            assert_eq!(
                lit_full.values, lit_tail.values,
                "state parity mismatch sv={sv}"
            );
            let expected_fz = match lit_tail.first_zero {
                StopResult::Found(d) => StopResult::Found(d.add_u64(steps as u64)),
                StopResult::UpTo(d) => StopResult::UpTo(d.add_u64(steps as u64)),
                StopResult::Never => StopResult::Never,
            };
            assert_eq!(
                lit_full.first_zero, expected_fz,
                "fz parity mismatch sv={sv}"
            );
        }
    }
}

#[test]
fn coexistence_witnesses_1039958_5535814_684200_and_fallbacks() {
    // 1039958: (0,1||2), (0||1,2), (2||0) — all 3 ops coexist after 1 pass, must NOT prune.
    let (_, ops_1039, w_1039) = decode_l0_flat(1_039_958);
    let p_1039 = cook_coexistence(&ops_1039, w_1039).expect("1039958 has coexistence summary");
    assert!(!p_1039.prunes(ops_1039.len()));
    assert_eq!(p_1039.keep, vec![0b111]);
    assert_eq!(p_1039.retained_count(ops_1039.len()), 3);
    assert!(recognize_coexistence(&ops_1039, w_1039).is_none());
    assert!(prune_coexistence_prefix(&ops_1039, w_1039).is_none());

    // 5535814: (0,1|2), (0|2|1,3), (3|2|0) — rank-4 coexistence keeps all 3 ops (`keep=7`), no panic/false-prune.
    let (_, ops_5535, w_5535) = decode_l0_flat(5_535_814);
    let p_5535 = cook_coexistence(&ops_5535, w_5535).expect("5535814 has coexistence summary");
    assert!(!p_5535.prunes(ops_5535.len()));
    assert_eq!(p_5535.keep, vec![0b111]);
    assert!(recognize_coexistence(&ops_5535, w_5535).is_none());
    assert!(prune_coexistence_prefix(&ops_5535, w_5535).is_none());

    // Synthetic prefix-peeling witness where op 1 dies after pass 1 while ops 0 and 2 survive.
    let peel_ops = vec![
        op(&[0], &[], &[1]),
        op(&[0, 2], &[], &[3]),
        op(&[1], &[], &[0]),
    ];
    let (steps, tail) = prune_coexistence_prefix(&peel_ops, 4).expect("peel_ops must prune op 1");
    assert_eq!(steps, 1);
    assert_eq!(tail.len(), 2);
    assert_eq!(classify_l0_topology(&tail, 4), L0Topology::PureD0);
    for init in [
        &[1, 1, 1, 1][..],
        &[3, 0, 2, 1],
        &[0, 2, 1, 4],
        &[2, 2, 0, 3],
    ] {
        assert_coex_tail_parity(&peel_ops, 4, init, 15);
    }

    // 684200: (0,1), (1||0,2), (2|0|1) — canonical 1M GeneralL0 witness, keep=7, no prune.
    let (_, ops_684, w_684) = decode_l0_flat(684_200);
    let p_684 = cook_coexistence(&ops_684, w_684).expect("684200 coexistence summary");
    assert_eq!(p_684.steps, 1);
    assert_eq!(p_684.keep, vec![0b111]);
    assert!(prune_coexistence_prefix(&ops_684, w_684).is_none());

    // Large (> 64 vars) fallback path: shifted onto variables 65..=68 (`width = 70`).
    let large_ops = vec![
        op(&[65], &[], &[66]),
        op(&[65, 67], &[], &[68]),
        op(&[66], &[], &[65]),
    ];
    let (l_steps, l_tail) =
        prune_coexistence_prefix(&large_ops, 70).expect("Large fallback prunes");
    assert_eq!(l_steps, 1);
    assert_eq!(l_tail.len(), 2);
    assert_eq!(classify_l0_topology(&l_tail, 70), L0Topology::PureD0);

    // >4-var clause guard: rank-5 union `{0,1,2,3} | {4}` must drop cleanly without unsound pruning.
    let wide_guard = vec![op(&[0, 1], &[2, 3], &[4]), op(&[4], &[], &[0])];
    assert!(prune_coexistence_prefix(&wide_guard, 5).is_none());
}

#[test]
fn coexistence_1m_32b_64b_census_reduction_and_parity() {
    // Scan 1M, 32b, and 64b windows and verify static GeneralL0 drops >= 20% + 100% literal parity.
    let windows = [
        ("1M", 800_000u64, 200_000u64),
        ("32b", 4_293_967_296u64, 20_000u64),
        ("64b", 18_446_744_073_708_551_616u64, 20_000u64),
    ];
    let mut pre_total = 0usize;
    let mut post_total = 0usize;
    for (tag, start, count) in windows {
        let mut pre = 0usize;
        let mut post = 0usize;
        let mut parity_checked = 0usize;
        for offset in 0..count {
            let pid_u64 = start + offset;
            let Ok(nodes) = decode(&Nat::from_u64(pid_u64), &Limits::l0(), None) else {
                continue;
            };
            let Ok(ir) = lower_tree(&nodes) else {
                continue;
            };
            let RegionItem::FlatBlock(ref ops) = ir.items[0] else {
                continue;
            };
            let w = ir.width;
            if !is_non_coex_general_l0(ops, w) {
                continue;
            }
            pre += 1;
            let engine = blind_core::census::classify_region_engine(&ir);
            if engine == EngineClass::GeneralL0 {
                post += 1;
            } else if engine == EngineClass::PostPass1PrefixL0 && parity_checked < 3 {
                // Verify literal parity on real decoded coexistence-collapsed witnesses.
                let init: Vec<u64> = (0..w).map(|i| ((i as u64 + 1) % 3) + 1).collect();
                assert_coex_tail_parity(ops, w, &init, 12);
                parity_checked += 1;
            }
        }
        assert!(pre > 0, "{tag} window had no baseline GeneralL0");
        assert!(
            parity_checked > 0,
            "{tag} window yielded zero collapsed parity checks"
        );
        let drop_pct = 100.0 * (pre - post) as f64 / pre as f64;
        assert!(
            drop_pct >= 20.0,
            "{tag} reduction {drop_pct:.2}% < 20% ({pre} -> {post})"
        );
        pre_total += pre;
        post_total += post;
    }
    let overall_drop = 100.0 * (pre_total - post_total) as f64 / pre_total as f64;
    assert!(
        overall_drop >= 20.0,
        "overall drop {overall_drop:.2}% < 20%"
    );

    // Verify full `run_census` API reports reduced GeneralL0 on 1M prefix.
    let rep = run_census(&Nat::from_u64(1), 10_000, &Limits::l0(), 4);
    let gen_count = rep
        .classes
        .iter()
        .find(|c| c.class == EngineClass::GeneralL0)
        .map_or(0, |c| c.count);
    assert!(gen_count == 0 || gen_count <= 20);
}

#[test]
fn bounds_rate_ladder_and_core_quotient_witnesses() {
    let bgt = BitBudget::default();

    // 1) Witness 971935: Rate bound (`w=[1,1,0,0]`) + exterior write-only var 3 quotient cycle.
    let (ir_971, ops_971, w_971) = decode_l0_flat(971_935);
    assert!(find_small_potential(&ops_971, w_971, BoundKind::TotalFlow).is_none());
    assert!(find_small_potential(&ops_971, w_971, BoundKind::CoreBounded).is_none());
    let cert_971 = classify_bounds(&ops_971, w_971).expect("971935 Rate bound");
    assert_eq!(cert_971.kind, BoundKind::Rate);
    assert!(cert_971.verify(&ops_971, w_971));

    let slice_971 = compute_core_quotient_slice(&ops_971, w_971);
    assert_eq!(slice_971.exact_core, vec![true, true, true, false]);
    assert_eq!(slice_971.exterior_mask, vec![false, false, false, true]);

    assert!(try_prove_never_after_horizon(
        &ops_971,
        w_971,
        &nats(&[2, 1, 0, 5]),
        0,
        &bgt
    ));
    assert!(try_prove_never_after_horizon(
        &ops_971,
        w_971,
        &nats(&[1, 0, 0, 0]),
        0,
        &bgt
    ));
    // Negative controls: sv=1 drains at step 1 from [0,1,0,0], sv=2 drains at step 1 from [0,1,1,0].
    assert!(!try_prove_never_after_horizon(
        &ops_971,
        w_971,
        &nats(&[0, 1, 0, 0]),
        1,
        &bgt
    ));
    assert!(!try_prove_never_after_horizon(
        &ops_971,
        w_971,
        &nats(&[0, 1, 1, 0]),
        2,
        &bgt
    ));

    for init in [
        &[2, 1, 0, 0][..],
        &[1, 0, 3, 5],
        &[0, 1, 1, 2],
        &[3, 2, 1, 4],
    ] {
        let s0 = nats(init);
        for t in [1u64, 3, 12, 25] {
            let steps = Nat::from_u64(t);
            for sv in 0..w_971 {
                let lit = eval_region_literal(&ir_971, &s0, &steps, Some(sv), &bgt).unwrap();
                let q_fz = try_eval_core_quotient_first_zero(&ops_971, w_971, &s0, &steps, sv, 512);
                match (&lit.first_zero, &q_fz) {
                    (StopResult::Found(a), StopResult::Found(b)) => assert_eq!(a, b),
                    (StopResult::UpTo(_), StopResult::Never | StopResult::UpTo(_)) => {
                        if q_fz == StopResult::Never {
                            let long = eval_region_literal(
                                &ir_971,
                                &s0,
                                &Nat::from_u64(60),
                                Some(sv),
                                &bgt,
                            )
                            .unwrap();
                            assert!(matches!(long.first_zero, StopResult::UpTo(_)));
                        }
                    }
                    other => panic!("971935 mismatch init={init:?} t={t} sv={sv}: {other:?}"),
                }
            }
        }
    }

    // 2) Witness 18446744073708572359: 6-var Rate bound + exterior read-only guard var 5.
    let (ir_64, ops_64, w_64) = decode_l0_flat(18_446_744_073_708_572_359);
    let cert_64 = classify_bounds(&ops_64, w_64).expect("64b Rate bound");
    assert_eq!(cert_64.kind, BoundKind::Rate);
    assert!(cert_64.verify(&ops_64, w_64));
    let slice_64 = compute_core_quotient_slice(&ops_64, w_64);
    assert!(slice_64.exterior_mask[5] && !slice_64.exact_core[5]);
    for init in [
        &[1, 1, 1, 1, 1, 1][..],
        &[2, 0, 1, 0, 1, 5],
        &[0, 3, 2, 1, 0, 2],
    ] {
        let s0 = nats(init);
        let steps = Nat::from_u64(20);
        for sv in 0..w_64 {
            let lit = eval_region_literal(&ir_64, &s0, &steps, Some(sv), &bgt).unwrap();
            let col =
                eval_l0_collaborative(&ops_64, w_64, &s0, &steps, Some(sv), &bgt, true).unwrap();
            assert_eq!(col.values, lit.values, "64b witness values sv={sv}");
            let q = try_eval_core_quotient_first_zero(&ops_64, w_64, &s0, &steps, sv, 256);
            if let StopResult::Found(ref qt) = q {
                assert_eq!(lit.first_zero, StopResult::Found(qt.clone()));
            }
        }
    }

    // 3) Synthetic Ladder-only witness (disjoint roles): (0||3,1), (3||0), (1||2), (1,2||1).
    let ladder_ops = vec![
        op(&[0], &[], &[3, 1]),
        op(&[3], &[], &[0]),
        op(&[1], &[], &[2]),
        op(&[1, 2], &[], &[1]),
    ];
    assert!(find_small_potential(&ladder_ops, 4, BoundKind::TotalFlow).is_none());
    assert!(find_small_potential(&ladder_ops, 4, BoundKind::CoreBounded).is_none());
    assert!(find_small_potential(&ladder_ops, 4, BoundKind::Rate).is_none());
    let lad = classify_bounds(&ladder_ops, 4).expect("Ladder should classify");
    assert_eq!(lad.kind, BoundKind::Ladder);
    assert!(lad.verify(&ladder_ops, 4));
    let w1 = lad.ladder_weights.as_ref().expect("ladder_weights present");
    assert!(check_ladder_certificate(&ladder_ops, 4, &lad.weights, w1));
    assert!(!check_certificate(
        &ladder_ops,
        4,
        &[1, 0, 0, 1],
        BoundKind::Rate
    ));
    assert!(!check_ladder_certificate(
        &ladder_ops,
        4,
        &[0, 0, 0, 0],
        &[0, 0, 0, 0]
    ));
    let lad_ir = region_from_flat_ops(ladder_ops.clone(), 4);
    for sv in 0..4 {
        let s0 = nats(&[2, 1, 3, 0]);
        let steps = Nat::from_u64(15);
        let lit = eval_region_literal(&lad_ir, &s0, &steps, Some(sv), &bgt).unwrap();
        let col = eval_l0_collaborative(&ladder_ops, 4, &s0, &steps, Some(sv), &bgt, true).unwrap();
        assert_eq!(col.values, lit.values, "ladder parity sv={sv}");
        let q = try_eval_core_quotient_first_zero(&ladder_ops, 4, &s0, &steps, sv, 128);
        if let StopResult::Found(ref d) = q {
            assert_eq!(lit.first_zero, StopResult::Found(d.clone()));
        }
    }

    // 4) CORE_BOUNDED exterior finite-quotient cycle: (0,1||0,2), (2||1), (3||4), (4||3).
    let cb_ext = vec![
        op(&[0, 1], &[], &[0, 2]),
        op(&[2], &[], &[1]),
        op(&[3], &[], &[4]),
        op(&[4], &[], &[3]),
    ];
    let cb_cert = classify_bounds(&cb_ext, 5).expect("CoreBounded");
    assert_eq!(cb_cert.kind, BoundKind::CoreBounded);
    let slice_cb = compute_core_quotient_slice(&cb_ext, 5);
    assert_eq!(slice_cb.exact_core, vec![true, true, true, false, false]);
    assert_eq!(
        slice_cb.exterior_mask,
        vec![false, false, false, true, true]
    );
    let s0_cb = nats(&[2, 1, 0, 99_999, 1]);
    assert!(try_prove_never_after_horizon(&cb_ext, 5, &s0_cb, 0, &bgt));
    assert!(try_prove_never_after_horizon(&cb_ext, 5, &s0_cb, 3, &bgt));
    assert_eq!(
        try_eval_core_quotient_first_zero(&cb_ext, 5, &s0_cb, &Nat::from_u64(100), 0, 256),
        StopResult::Never
    );
    let cb_ir = region_from_flat_ops(cb_ext.clone(), 5);
    let lit_cb = eval_region_literal(&cb_ir, &s0_cb, &Nat::from_u64(40), Some(0), &bgt).unwrap();
    let col_cb =
        eval_l0_collaborative(&cb_ext, 5, &s0_cb, &Nat::from_u64(40), Some(0), &bgt, true).unwrap();
    assert_eq!(col_cb.values, lit_cb.values);

    // 5) Regression: PID 1771 (`(0||1), (1,2||0)`) on `[1, 3, 1000]`, T=100, sv=2 drains 4 per
    //    pass after pass 1 (`[4, 0, 600]`), so it reaches zero at pass 250 -> `UpTo(100)`, NOT `Never`.
    let (ir_1771, ops_1771, w_1771) = decode_l0_flat(1771);
    let s0_1771 = nats(&[1, 3, 1000]);
    let s100_1771 = nats(&[4, 0, 600]);
    assert!(!try_prove_never_after_horizon(
        &ops_1771, w_1771, &s100_1771, 2, &bgt
    ));
    let lit_1771 =
        eval_region_literal(&ir_1771, &s0_1771, &Nat::from_u64(100), Some(2), &bgt).unwrap();
    let col_1771 = eval_l0_collaborative(
        &ops_1771,
        w_1771,
        &s0_1771,
        &Nat::from_u64(100),
        Some(2),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(lit_1771.first_zero, StopResult::UpTo(Nat::from_u64(100)));
    assert_eq!(col_1771.first_zero, StopResult::UpTo(Nat::from_u64(100)));
}
