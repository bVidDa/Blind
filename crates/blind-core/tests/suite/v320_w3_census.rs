//! Wave 3 verification tests (`w3-census`, Blind-TIPL v3.2.0-rc1):
//! 1. 100.0000% differential parity of zero-alloc `u64` stack tree decoder + `q`-tail factoring
//!    against `decode + lower_tree` across `Limits::{d0, l1h1_d0, default, l0}`, `pid == 0`,
//!    `1..=5_000`, `32b`/`64b` tails including `u64::MAX`.
//! 2. `classify_l1h1_d0_body_regime_direct` 100% parity against `classify_l1h1_d0_regime`.
//! 3. 4 new static `O(ops)` `hierarchy_sub_slot` entries (`L2AlgLoop`, `CoupledSiblings`,
//!    `DagSplitHierarchy`, `HoistedHierarchy`) preserving slots `0..=7`.
//! 4. 5-stage `hunt_frontier_batch` determinism, Busy Beaver Stage-3 jump, and `primes_only`.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::census::{run_census_with_options, CensusReport};
use blind_core::hierarchy::dag_split::is_dag_split_region;
use blind_core::hierarchy::l1h1_d0::{
    classify_l1h1_d0_body_regime_direct, classify_l1h1_d0_regime,
};
use blind_core::hierarchy::siblings::is_coupled_siblings_region;
use blind_core::l0::{hunt_frontier_batch, hunt_frontier_batch_filtered};
use blind_ir::{analyze_hoist_plan, lower_tree, verify_hoist_soundness, RegionItem};
use smallvec::SmallVec;

fn assert_report_parity(fast: &CensusReport, reference: &CensusReport, tag: &str) {
    assert_eq!(fast.total_decoded, reference.total_decoded, "{tag}: total");
    assert_eq!(fast.decode_errors, reference.decode_errors, "{tag}: errors");
    assert_eq!(
        fast.classes.len(),
        reference.classes.len(),
        "{tag}: cls len"
    );
    for (a, b) in fast.classes.iter().zip(&reference.classes) {
        assert_eq!(a.class, b.class, "{tag}: class");
        assert_eq!(a.count, b.count, "{tag}: class count {:?}", a.class);
        assert_eq!(a.samples, b.samples, "{tag}: class samples {:?}", a.class);
    }
    assert_eq!(
        fast.hierarchy_breakdown.len(),
        reference.hierarchy_breakdown.len(),
        "{tag}: hier len"
    );
    for (a, b) in fast
        .hierarchy_breakdown
        .iter()
        .zip(&reference.hierarchy_breakdown)
    {
        assert_eq!(a.class, b.class, "{tag}: hier class");
        assert_eq!(a.label, b.label, "{tag}: hier label");
        assert_eq!(a.count, b.count, "{tag}: hier count {}", a.label);
        assert_eq!(a.samples, b.samples, "{tag}: hier samples {}", a.label);
    }
    assert_eq!(
        fast.l0_frontier.len(),
        reference.l0_frontier.len(),
        "{tag}: l0_frontier len"
    );
    for (a, b) in fast.l0_frontier.iter().zip(&reference.l0_frontier) {
        assert_eq!(a.label, b.label, "{tag}: l0 label");
        assert_eq!(a.count, b.count, "{tag}: l0 count {}", a.label);
        assert_eq!(a.samples, b.samples, "{tag}: l0 samples {}", a.label);
    }
    assert_eq!(
        fast.l1h1_d0_breakdown.len(),
        reference.l1h1_d0_breakdown.len(),
        "{tag}: l1h1 len"
    );
    for (a, b) in fast
        .l1h1_d0_breakdown
        .iter()
        .zip(&reference.l1h1_d0_breakdown)
    {
        assert_eq!(a.regime, b.regime, "{tag}: l1h1 regime");
        assert_eq!(a.count, b.count, "{tag}: l1h1 count {}", a.regime);
        assert_eq!(a.samples, b.samples, "{tag}: l1h1 samples {}", a.regime);
    }
}

#[test]
fn fast_tree_census_exact_parity_all_limits_and_tails() {
    let cases = [
        ("d0", Limits::d0()),
        ("l1h1_d0", Limits::l1h1_d0()),
        ("default", Limits::default()),
        ("l0", Limits::l0()),
    ];
    let windows: [(&str, u64, u64); 7] = [
        ("pid0", 0, 5),
        ("1..5000", 1, 5_000),
        ("unaligned", 7, 193),
        ("32b_tail", u32::MAX as u64 - 249, 250),
        ("64b_tail", u64::MAX - 249, 250),
        ("u64_max_short", u64::MAX - 5, 6),
        ("u64_max_one", u64::MAX, 1),
    ];

    for (lim_name, lim) in cases {
        for (win_name, start, count) in windows {
            let tag = format!("{lim_name}/{win_name}");
            let start_nat = Nat::from_u64(start);
            // `with_quotient = false` exercises `census_fast_tree`; `with_quotient = true`
            // exercises the reference `decode + lower_tree` scalar path.
            let fast = run_census_with_options(&start_nat, count, &lim, 4, Some(1), false);
            let reference = run_census_with_options(&start_nat, count, &lim, 4, Some(1), true);
            assert_report_parity(&fast, &reference, &tag);
            if start == 0 {
                assert_eq!(fast.decode_errors, 1, "{tag}: pid==0 error");
                assert_eq!(fast.total_decoded, count - 1, "{tag}: pid==0 decoded");
            } else {
                assert_eq!(fast.decode_errors, 0, "{tag}: zero errors");
                assert_eq!(fast.total_decoded, count, "{tag}: all decoded");
            }
        }
        // Multi-threaded determinism on fast path (1T vs 4T).
        let mt1 = run_census_with_options(&Nat::from_u64(1), 2_000, &lim, 4, Some(1), false);
        let mt4 = run_census_with_options(&Nat::from_u64(1), 2_000, &lim, 4, Some(4), false);
        assert_report_parity(&mt1, &mt4, &format!("{lim_name}/1T_vs_4T"));
    }

    // Verify l0_frontier is non-empty and 100% matched on a window containing GeneralL0 PID 282,099,293.
    let f_fast = run_census_with_options(
        &Nat::from_u64(282_099_280),
        40,
        &Limits::l0(),
        3,
        Some(1),
        false,
    );
    let f_ref = run_census_with_options(
        &Nat::from_u64(282_099_280),
        40,
        &Limits::l0(),
        3,
        Some(1),
        true,
    );
    assert!(
        !f_fast.l0_frontier.is_empty(),
        "expected non-empty l0_frontier"
    );
    assert_report_parity(&f_fast, &f_ref, "l0/frontier_282m");
}

#[test]
fn l1h1_d0_body_regime_direct_matches_region_classifier() {
    let lim = Limits::l1h1_d0();
    let mut checked = 0usize;
    for pid in 1u64..=1_500 {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &lim, None).unwrap()).unwrap();
        let expected = classify_l1h1_d0_regime(&ir);
        let call = ir.items.iter().find_map(|it| match it {
            RegionItem::CallNode {
                guard,
                child,
                local_to_parent,
                ..
            } => Some((*guard, child, local_to_parent)),
            RegionItem::FlatBlock(_) => None,
        });
        if let Some((guard, child, l2p)) = call {
            let body_ops = child.flat_ops().unwrap();
            let guard_local = guard.and_then(|g| l2p.iter().position(|&pv| pv == g));
            let direct = classify_l1h1_d0_body_regime_direct(body_ops, child.width, guard_local);
            assert_eq!(direct, expected, "L1H1-D0 direct mismatch on PID {pid}");
            checked += 1;
        } else {
            assert_eq!(expected, None);
        }
    }
    assert!(checked > 200);
}

fn nd(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn cl(t: u32, g: &[u32], c: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            SmallVec::from_slice(&[t]),
            SmallVec::from_slice(g),
            SmallVec::from_slice(c),
        ),
        body,
    }
}

fn census_single_hier_label(nodes: &[Node]) -> String {
    let (pid, _) = encode(nodes, &Limits::default()).unwrap();
    let rep = run_census_with_options(&pid, 1, &Limits::default(), 1, Some(1), false);
    assert_eq!(
        rep.hierarchy_breakdown.len(),
        1,
        "expected 1 hier breakdown"
    );
    rep.hierarchy_breakdown[0].label.clone()
}

#[test]
fn hierarchy_sub_slots_8_to_11_static_classification() {
    // Slot 8: L2AlgLoop (3-op ceil-div + floor fixup body)
    let l2_nodes = vec![
        nd(&[0], &[], &[3, 4]),
        cl(
            4,
            &[3],
            &[5],
            vec![
                nd(&[1], &[], &[6, 7]),
                nd(&[6], &[], &[1]),
                nd(&[3, 7], &[], &[]),
            ],
        ),
        nd(&[2], &[], &[8, 9]),
        nd(&[9], &[], &[2]),
        nd(&[5, 8], &[7], &[]),
        nd(&[8], &[], &[]),
        nd(&[7], &[], &[]),
        nd(&[4], &[], &[]),
        nd(&[5], &[], &[0]),
    ];
    assert_eq!(census_single_hier_label(&l2_nodes), "L2AlgLoop");

    // Slot 9: CoupledSiblings (depth-2 sibling calls sharing written var 2 under decoupled controller)
    let sib_nodes = vec![
        cl(
            0,
            &[],
            &[1],
            vec![
                cl(
                    9,
                    &[],
                    &[10],
                    vec![nd(&[2, 3], &[], &[4]), nd(&[4], &[], &[2, 3])],
                ),
                nd(&[10], &[], &[9]),
            ],
        ),
        nd(&[1], &[], &[0]),
        cl(
            5,
            &[],
            &[6],
            vec![nd(&[2], &[], &[7, 8]), nd(&[7], &[], &[2])],
        ),
        nd(&[6], &[], &[5]),
    ];
    let sib_ir = lower_tree(&sib_nodes).unwrap();
    assert!(is_coupled_siblings_region(&sib_ir));
    assert_eq!(census_single_hier_label(&sib_nodes), "CoupledSiblings");

    // Slot 10: DagSplitHierarchy (CALL_1 feeds CALL_2's timer with depth-2 delta body inside CALL_2)
    let dag_nodes = vec![
        cl(
            0,
            &[],
            &[],
            vec![
                nd(&[1], &[], &[9, 10]),
                nd(&[9], &[], &[1, 2]),
                nd(&[10], &[], &[1]),
            ],
        ),
        cl(
            2,
            &[],
            &[8],
            vec![
                cl(
                    12,
                    &[],
                    &[13],
                    vec![
                        nd(&[3, 4], &[], &[6]),
                        nd(&[6], &[], &[3, 7]),
                        nd(&[7], &[], &[4]),
                    ],
                ),
                nd(&[13], &[], &[12]),
            ],
        ),
        nd(&[5], &[], &[11, 0]),
        nd(&[11], &[], &[5]),
        nd(&[3, 14], &[], &[15]),
    ];
    let dag_ir = lower_tree(&dag_nodes).unwrap();
    assert!(is_dag_split_region(&dag_ir));
    assert_eq!(census_single_hier_label(&dag_nodes), "DagSplitHierarchy");

    // Slot 11: HoistedHierarchy (depth-2 ReloadAfter call with disjoint Fib hoisted + coupled outer delta)
    let hoist_nodes = vec![
        cl(
            0,
            &[],
            &[1],
            vec![
                cl(
                    9,
                    &[],
                    &[10],
                    vec![
                        nd(&[2], &[], &[3]),
                        nd(&[3], &[], &[2]),
                        nd(&[4], &[], &[6]),
                        nd(&[5], &[], &[4, 6]),
                        nd(&[6], &[], &[5]),
                    ],
                ),
                nd(&[10], &[], &[9]),
            ],
        ),
        nd(&[1], &[], &[0]),
        nd(&[2, 7], &[], &[8]),
        nd(&[8], &[], &[2, 7]),
    ];
    let hoist_ir = lower_tree(&hoist_nodes).unwrap();
    let plan = analyze_hoist_plan(&hoist_ir);
    assert!(plan.transformed && verify_hoist_soundness(&hoist_ir, &plan));
    assert_eq!(census_single_hier_label(&hoist_nodes), "HoistedHierarchy");

    // Slots 0..=7 preserved (BoundedMacroL0 on PIDs 526/528/570).
    for pid in [526u64, 528, 570] {
        let rep = run_census_with_options(
            &Nat::from_u64(pid),
            1,
            &Limits::default(),
            1,
            Some(1),
            false,
        );
        assert_eq!(rep.hierarchy_breakdown[0].label, "BoundedMacroL0");
    }
}

#[test]
fn hunt_frontier_5stage_parity_dedup_and_busy_beaver() {
    // 1. Determinism across 1T vs 4T on a frontier window with repeated canonical cores.
    let h1 = hunt_frontier_batch(518_000, 1_000, &[], 500, 1);
    let h4 = hunt_frontier_batch(518_000, 1_000, &[], 500, 4);
    assert_eq!(h1.class_counts, h4.class_counts);
    assert_eq!(h1.frontier_pids, h4.frontier_pids);
    assert_eq!(h1.general_l0_pids, h4.general_l0_pids);
    assert_eq!(h1.best_steps, h4.best_steps);
    assert_eq!(h1.best_pid, h4.best_pid);
    assert_eq!(h1.best_probe, h4.best_probe);
    assert_eq!(h1.unproven_cryptids, h4.unproven_cryptids);

    // 2. Stage-2 Brent + Stage-3 macro_step catches Busy Beaver PID 282_099_293 (t = 3_894).
    let bb = hunt_frontier_batch(282_099_293, 1, &[], 10_000, 1);
    assert_eq!(bb.best_pid, Some(282_099_293));
    assert_eq!(bb.best_steps, 3_894);

    // 3. primes_only filter & 64-bit tail window safety.
    let p_all = hunt_frontier_batch(u64::MAX - 199, 200, &[], 500, 2);
    let p_pri = hunt_frontier_batch_filtered(u64::MAX - 199, 200, &[], 500, 2, true);
    assert_eq!(p_all.count, 200);
    assert_eq!(p_pri.count, 200);
    assert!(p_pri.general_l0_count <= p_all.general_l0_count);
}
