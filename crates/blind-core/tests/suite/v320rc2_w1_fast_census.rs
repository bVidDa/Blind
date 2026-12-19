//! Wave 1 (v3.2.0-rc2) fast census parity & Canonical `BoundedMacroL0` stack fast-path tests.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::census::{
    classify_region_engine, run_census_with_options, CensusReport, EngineClass,
};
use blind_core::hierarchy::l1h1_d0::classify_l1h1_d0_regime;
use blind_ir::lower_tree;
use std::collections::BTreeMap;

fn row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row::new(s, g, t)
}

fn assert_report_parity(fast: &CensusReport, reference: &CensusReport, tag: &str) {
    assert_eq!(fast.total_decoded, reference.total_decoded, "{tag}: total");
    assert_eq!(fast.decode_errors, reference.decode_errors, "{tag}: errors");
    assert_eq!(
        fast.classes.len(),
        reference.classes.len(),
        "{tag}: classes len"
    );
    for (a, b) in fast.classes.iter().zip(&reference.classes) {
        assert_eq!(a.class, b.class, "{tag}: class");
        assert_eq!(a.count, b.count, "{tag}: class count {:?}", a.class);
        assert_eq!(a.samples, b.samples, "{tag}: class samples {:?}", a.class);
    }
    assert_eq!(
        fast.hierarchy_breakdown.len(),
        reference.hierarchy_breakdown.len(),
        "{tag}: hierarchy_breakdown len"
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
        "{tag}: l1h1_d0_breakdown len"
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
fn v320rc2_w1_fast_census_50k_parity_default_d0_l0() {
    let cases = [
        ("default", Limits::default()),
        ("d0", Limits::d0()),
        ("l0", Limits::l0()),
    ];
    for (name, lim) in cases {
        let start = Nat::from_u64(1);
        let count = 50_000u64;
        let fast = run_census_with_options(&start, count, &lim, 5, Some(4), false);
        let reference = run_census_with_options(&start, count, &lim, 5, Some(4), true);
        assert_report_parity(&fast, &reference, &format!("{name}/1..=50000"));
        assert_eq!(fast.total_decoded, count, "{name}: decoded count");
        assert_eq!(fast.decode_errors, 0, "{name}: zero decode errors");

        // Direct `classify_region_engine` parity over 1..=2_000.
        let mut ref_cls: BTreeMap<EngineClass, u64> = BTreeMap::new();
        for pid in 1u64..=2_000 {
            let ir = lower_tree(&decode(&Nat::from_u64(pid), &lim, None).unwrap()).unwrap();
            *ref_cls.entry(classify_region_engine(&ir)).or_default() += 1;
        }
        let fast2k = run_census_with_options(&Nat::from_u64(1), 2_000, &lim, 5, Some(1), false);
        let fast_cls: BTreeMap<EngineClass, u64> =
            fast2k.classes.iter().map(|c| (c.class, c.count)).collect();
        assert_eq!(
            fast_cls, ref_cls,
            "{name}: direct classify_region_engine mismatch on 1..=2000"
        );
    }

    // Verify BoundedMacroL0 is actively hit on Canonical 1..=50_000.
    let can = run_census_with_options(
        &Nat::from_u64(1),
        50_000,
        &Limits::default(),
        5,
        Some(4),
        false,
    );
    let bmacro_count = can
        .hierarchy_breakdown
        .iter()
        .find(|h| h.label == "BoundedMacroL0")
        .map_or(0, |h| h.count);
    assert!(
        bmacro_count > 0,
        "expected BoundedMacroL0 hits in Canonical 1..=50_000"
    );
}

#[test]
fn v320rc2_w1_fast_census_u32_tail_window_parity() {
    let start_u64 = u64::from(u32::MAX) - 5_000;
    let count = 5_001u64; // u32::MAX - 5_000 ..= u32::MAX
    for (name, lim) in [
        ("default", Limits::default()),
        ("d0", Limits::d0()),
        ("l0", Limits::l0()),
        ("l1h1_d0", Limits::l1h1_d0()),
    ] {
        let start = Nat::from_u64(start_u64);
        let fast = run_census_with_options(&start, count, &lim, 5, Some(4), false);
        let reference = run_census_with_options(&start, count, &lim, 5, Some(4), true);
        assert_report_parity(&fast, &reference, &format!("{name}/u32_tail_5001"));
    }
}

#[test]
fn v320rc2_w1_no_deltas_with_guards_parity_and_root_ops_after_call() {
    let lim = Limits::default();

    // 1. Explicit `!has_deltas && has_guards` single-call programs (must keep exact
    //    `PureD0Tree` hier_slot=0 and non-None `l1h1_d0_regime_slot`, never misclassified
    //    as BoundedMacroL0).
    let guarded_no_delta_trees: Vec<Vec<Node>> = vec![
        vec![
            Node::Call {
                header: row(&[0], &[1], &[]),
                body: vec![Node::Ordinary(row(&[2], &[1], &[3]))],
            },
            Node::Ordinary(row(&[1], &[2], &[0])),
        ],
        vec![
            Node::Ordinary(row(&[0], &[1], &[2])),
            Node::Call {
                header: row(&[2], &[], &[]),
                body: vec![Node::Ordinary(row(&[0], &[1], &[3]))],
            },
            Node::Ordinary(row(&[1], &[], &[0])),
        ],
    ];

    for (idx, nodes) in guarded_no_delta_trees.iter().enumerate() {
        let ir = lower_tree(nodes).unwrap();
        assert!(
            !ir.has_deltas && ir.has_guards,
            "case {idx}: expected !deltas && guards"
        );
        assert!(
            classify_l1h1_d0_regime(&ir).is_some(),
            "case {idx}: expected non-None l1h1_d0_regime"
        );
        let (pid, _) = encode(nodes, &lim).unwrap();
        let pid_u64 = pid.to_u64().expect("fits u64");
        // Sweep a window covering both aligned `q` group and exact PID.
        let win_start = pid_u64.saturating_sub(25).max(1);
        let fast = run_census_with_options(&Nat::from_u64(win_start), 60, &lim, 5, Some(1), false);
        let reference =
            run_census_with_options(&Nat::from_u64(win_start), 60, &lim, 5, Some(1), true);
        assert_report_parity(&fast, &reference, &format!("no_delta_guarded_{idx}"));
        assert!(
            !fast.l1h1_d0_breakdown.is_empty(),
            "case {idx}: expected non-empty l1h1_d0_breakdown"
        );
    }

    // 2. Delta-bearing single-op call followed by trailing root ordinary ops (verifies
    //    `root_ordinary_ops` counts ops after `seen_call`, not frozen `flat_len`).
    let delta_with_post_ops = vec![
        Node::Call {
            header: row(&[0], &[], &[]),
            body: vec![Node::Ordinary(row(&[1, 2], &[], &[3]))],
        },
        Node::Ordinary(row(&[3], &[1], &[0, 2])),
        Node::Ordinary(row(&[2], &[], &[1])),
    ];
    let (pid, _) = encode(&delta_with_post_ops, &lim).unwrap();
    let pid_u64 = pid.to_u64().expect("fits u64");
    let win_start = pid_u64.saturating_sub(25).max(1);
    let fast = run_census_with_options(&Nat::from_u64(win_start), 60, &lim, 5, Some(1), false);
    let reference = run_census_with_options(&Nat::from_u64(win_start), 60, &lim, 5, Some(1), true);
    assert_report_parity(&fast, &reference, "delta_call_with_post_ops");
}
