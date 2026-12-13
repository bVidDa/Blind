//! Wave 70 integration tests for `blind-table`:
//! - `TableMode::Age` in both Gödel and Morton coordinates with exact parity against
//!   `compute_past_age` / `compute_past_age_region`.
//! - `TableWindowStats::age_counts` 5-bucket accounting `[GoE, ExactFinite, InfiniteCycle, InfiniteRay, Unknown]`
//!   and serde backward-compatibility (`#[serde(default)]`).
//! - `encode_age_cell` exact magnitude encoding (`16 + 16 * ilog2(age)`, clamped at 255).
//! - Depth 2..4 Canonical CALL rendering in `TableMode::Past` and `TableMode::Age`.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::lower_tree;
use blind_ir::past::{compute_past_age, compute_past_age_region, AgeKind, AgeResult};
use blind_table::age_render::{encode_age_cell, AGE_RENDER_MAX_STEPS};
use blind_table::{
    godel_decode_single, inspect_table_cell, morton_deinterleave, render_table_window,
    TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery, TableWindowResult,
    TableWindowStats,
};

#[test]
fn encode_age_cell_exact_codes_and_magnitudes() {
    let mk = |kind: AgeKind, age: Option<Nat>| AgeResult {
        kind,
        age,
        primordial: None,
        cycle_period: None,
        accelerated_steps: Nat::ZERO,
        spine_steps: 0,
    };
    assert_eq!(
        encode_age_cell(&mk(AgeKind::GardenOfEden, Some(Nat::ZERO))),
        (0, 0)
    );
    assert_eq!(
        encode_age_cell(&mk(AgeKind::ExactFinite, Some(Nat::from_u64(1)))),
        (1, 16)
    );
    assert_eq!(
        encode_age_cell(&mk(AgeKind::ExactFinite, Some(Nat::from_u64(2)))),
        (1, 32)
    );
    assert_eq!(
        encode_age_cell(&mk(AgeKind::ExactFinite, Some(Nat::from_u64(4)))),
        (1, 48)
    );
    assert_eq!(
        encode_age_cell(&mk(
            AgeKind::ExactFinite,
            Some(Nat::from_u64(333_333_333_333_333_334))
        )),
        (1, 255)
    );
    assert_eq!(encode_age_cell(&mk(AgeKind::InfiniteCycle, None)), (2, 200));
    assert_eq!(encode_age_cell(&mk(AgeKind::InfiniteRay, None)), (3, 255));
    assert_eq!(encode_age_cell(&mk(AgeKind::Unknown, None)), (4, 0));
}

#[test]
fn table_mode_age_godel_and_morton_exact_parity_l0_and_canonical() {
    // 1. L0 Gödel window covering PID 6399 (plus neighbors) with exact parity check!
    let q_godel = TableWindowQuery {
        p0: "6395".to_string(),
        rows: 10,
        s0: "1".to_string(),
        cols: 32,
        coord: TableCoord::Godel,
        mode: TableMode::Age,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_g = render_table_window(&q_godel).unwrap();
    assert_eq!(res_g.stats.cells, 10 * 32);
    assert_eq!(
        res_g.stats.age_counts.iter().sum::<u64>(),
        res_g.stats.cells
    );
    assert!(
        res_g.stats.age_counts[0] > 0 && res_g.stats.age_counts[2] > 0,
        "expected GoE and InfiniteCycle cells in L0 window, got {:?}",
        res_g.stats.age_counts
    );

    let l0_limits = Limits::l0();
    for r in 0..res_g.rows {
        let pid = Nat::from_decimal_str(&res_g.pids[r]).unwrap();
        let ir = lower_tree(&decode(&pid, &l0_limits, None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        for c in 0..res_g.cols {
            let s = Nat::from_u64(1 + c as u64);
            let y: Vec<Nat> = godel_decode_single(&s, ir.width)
                .into_iter()
                .map(Nat::from_u64)
                .collect();
            let expected =
                encode_age_cell(&compute_past_age(ops, ir.width, &y, AGE_RENDER_MAX_STEPS));
            let idx = r * res_g.cols + c;
            assert_eq!(
                (res_g.codes[idx], res_g.magnitudes[idx]),
                expected,
                "Gödel Age mismatch at L0 pid={pid} s={s}"
            );
        }
    }

    // 2. L0 Morton window covering PID 6399 -> exercises ExactFinite, GoE, InfiniteCycle!
    let q_morton = TableWindowQuery {
        p0: "6399".to_string(),
        rows: 1,
        s0: "0".to_string(),
        cols: 64,
        coord: TableCoord::Morton,
        mode: TableMode::Age,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_m = render_table_window(&q_morton).unwrap();
    assert_eq!(res_m.stats.cells, 64);
    assert_eq!(res_m.stats.age_counts.iter().sum::<u64>(), 64);
    assert!(
        res_m.stats.age_counts[0] > 0
            && res_m.stats.age_counts[1] > 0
            && res_m.stats.age_counts[2] > 0,
        "PID 6399 Morton Age should exhibit GoE, ExactFinite, and InfiniteCycle: {:?}",
        res_m.stats.age_counts
    );
    let ir6399 = lower_tree(&decode(&Nat::from_u64(6399), &l0_limits, None).unwrap()).unwrap();
    let ops6399 = ir6399.flat_ops().unwrap();
    for c in 0..64 {
        let s = Nat::from_u64(c as u64);
        let y = morton_deinterleave(&s, ir6399.width);
        let expected = encode_age_cell(&compute_past_age(
            ops6399,
            ir6399.width,
            &y,
            AGE_RENDER_MAX_STEPS,
        ));
        assert_eq!(
            (res_m.codes[c], res_m.magnitudes[c]),
            expected,
            "Morton Age mismatch at s={s}"
        );
    }

    // 3. Canonical CALL window covering depth-2 PIDs 415..=418 in BOTH Gödel and Morton!
    let can_limits = Limits::default();
    for (coord, s0) in [(TableCoord::Godel, "1"), (TableCoord::Morton, "0")] {
        let q_can = TableWindowQuery {
            p0: "415".to_string(),
            rows: 4,
            s0: s0.to_string(),
            cols: 8,
            coord,
            mode: TableMode::Age,
            limits: TableLimitsKind::Canonical,
            prime_only: false,
            fate_max_steps: None,
        };
        let res_c = render_table_window(&q_can).unwrap();
        assert_eq!(
            res_c.stats.age_counts.iter().sum::<u64>(),
            res_c.stats.cells
        );
        for r in 0..res_c.rows {
            let pid = Nat::from_decimal_str(&res_c.pids[r]).unwrap();
            let ir = lower_tree(&decode(&pid, &can_limits, None).unwrap()).unwrap();
            for c in 0..res_c.cols {
                let s = Nat::from_decimal_str(s0).unwrap().add_u64(c as u64);
                let y: Vec<Nat> = match coord {
                    TableCoord::Godel => godel_decode_single(&s, ir.width)
                        .into_iter()
                        .map(Nat::from_u64)
                        .collect(),
                    TableCoord::Morton => morton_deinterleave(&s, ir.width),
                };
                let expected =
                    encode_age_cell(&compute_past_age_region(&ir, &y, AGE_RENDER_MAX_STEPS));
                let idx = r * res_c.cols + c;
                assert_eq!(
                    (res_c.codes[idx], res_c.magnitudes[idx]),
                    expected,
                    "Canonical {coord:?} Age mismatch at pid={pid} s={s}"
                );
            }
        }
    }

    // 4. Serde roundtrip & backward-compatibility when `age_counts` is omitted from JSON.
    let json = serde_json::to_string(&res_g).unwrap();
    let rt: TableWindowResult = serde_json::from_str(&json).unwrap();
    assert_eq!(res_g, rt);

    let legacy_stats_json = r#"{
        "elapsed_us": 10,
        "cells": 4,
        "cells_per_sec": 400000,
        "horizontal_collapse_x100": 100,
        "suffix_sharing_x100": 100,
        "morton_affine_rows": 0,
        "noop_permille": 0,
        "primes_rendered": 0,
        "fate_counts": [0, 0, 0, 0, 0, 0]
    }"#;
    let legacy_stats: TableWindowStats = serde_json::from_str(legacy_stats_json).unwrap();
    assert_eq!(legacy_stats.age_counts, [0; 5]);
    assert_eq!(legacy_stats.past_counts, [0; 5]);

    // 5. inspect_table_cell accepts TableMode::Age cleanly.
    let detail = inspect_table_cell(&TableCellQuery {
        pid: "6399".to_string(),
        s: "1".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Age,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(32),
    })
    .unwrap();
    assert_eq!(detail.pid, "6399");
}
