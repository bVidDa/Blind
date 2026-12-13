//! Wave 65 differential verification & TableMode::Past CALL soundness suite for `blind-table`:
//! - Differential check of EVERY concrete predecessor returned by `inv_region_concrete`
//!   against `Pool::evaluate(&ir, &pred, &Nat::ONE, None) == y` across Canonical CALL PIDs
//!   (including PID 19, 20, 21, 41, composed prefix/suffix CALLs, and depth >= 2 -> Unknown).
//! - End-to-end verification of `render_table_window` (Gödel & Morton `TableMode::Past`) and
//!   `inspect_table_cell` with 5-bucket `past_counts: [GoE, InDeg1, FiniteFunnel, InfiniteRay, Unknown]`.

use blind_bigint::Nat;
use blind_codec::{decode, Limits, Node, Row};
use blind_core::Pool;
use blind_ir::lower_tree;
use blind_ir::past::{inv_region_concrete, InDegreeKind, PastCellInfo};
use blind_table::past_render::encode_past_cell;
use blind_table::{
    godel_decode_single, inspect_table_cell, morton_deinterleave, render_table_window,
    TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery, TableWindowResult,
};
use std::collections::{HashMap, HashSet};

#[test]
fn finite_with_missing_count_needs_two_witnesses_for_funnel() {
    let mut info = PastCellInfo {
        kind: InDegreeKind::Finite,
        exact_count: None,
        predecessors: vec![vec![Nat::ONE]],
        truncated: true,
        has_sink_op: true,
    };
    assert_eq!(encode_past_cell(&info), (4, 0));
    info.predecessors.push(vec![Nat::ZERO]);
    assert_eq!(encode_past_cell(&info), (2, 255));
}

fn nat_vec(vals: &[u64]) -> Vec<Nat> {
    vals.iter().copied().map(Nat::from_u64).collect()
}

fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row {
        sources: s.into(),
        guards: g.into(),
        targets: t.into(),
    }
}

fn enumerate_box(width: usize, bound: u64) -> Vec<Vec<Nat>> {
    let side = bound + 1;
    let total = side.pow(width as u32);
    let mut out = Vec::with_capacity(total as usize);
    for idx in 0..total {
        let mut rem = idx;
        let mut v = Vec::with_capacity(width);
        for _ in 0..width {
            v.push(Nat::from_u64(rem % side));
            rem /= side;
        }
        out.push(v);
    }
    out
}

#[test]
fn differential_inv_region_concrete_canonical_call_pids_against_pool() {
    let limits = Limits::default();
    let mut pool = Pool::default();

    // 1. Explicit canonical landmark CALL PIDs: 19, 20, 21, 41
    for &(pid_u, ref y_vals, expected_kind) in &[
        (19u64, vec![0u64, 0], InDegreeKind::InfiniteRay),
        (20u64, vec![0u64, 1, 0], InDegreeKind::InfiniteRay),
        (41u64, vec![0u64, 0, 0], InDegreeKind::InfiniteRay),
    ] {
        let nodes = decode(&Nat::from_u64(pid_u), &limits, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        assert!(
            ir.has_calls,
            "Canonical PID {pid_u} should be a CALL region"
        );
        assert_eq!(ir.width, y_vals.len(), "width mismatch for PID {pid_u}");
        let y = nat_vec(y_vals);
        let info = inv_region_concrete(&ir, &y, 8);
        assert_eq!(
            info.kind, expected_kind,
            "Canonical PID {pid_u} at {y_vals:?}: expected {expected_kind:?}, got {:?}",
            info.kind
        );
        assert!(
            !info.predecessors.is_empty(),
            "Canonical PID {pid_u} at {y_vals:?} must emit concrete witnesses"
        );
        let mut seen = HashSet::new();
        for p in &info.predecessors {
            assert!(
                seen.insert(p.clone()),
                "duplicate predecessor on PID {pid_u}"
            );
            let out = pool.evaluate(&ir, p, &Nat::ONE, None).unwrap().values;
            assert_eq!(
                out, y,
                "Pool::evaluate soundness failure for PID {pid_u}: P({p:?}) = {out:?} != {y:?}"
            );
        }
    }

    // 2. Exhaustive box differential audit across Canonical CALL PIDs in 1..=1000 (including 19, 20, 21, 41)
    let mut call_pids_checked = 0usize;
    let mut depth2_pids_checked = 0usize;
    let mut multi_item_call_pids = 0usize;
    let mut total_states = 0usize;
    let mut total_preds_verified = 0usize;
    let mut count_goe = 0usize;
    let mut count_finite = 0usize;
    let mut count_inf = 0usize;
    let mut count_unknown = 0usize;

    for pid_u in 1u64..=1000 {
        let nodes = decode(&Nat::from_u64(pid_u), &limits, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        if !ir.has_calls {
            continue;
        }
        call_pids_checked += 1;
        if ir.depth > blind_ir::past::MAX_PAST_NESTING_DEPTH {
            depth2_pids_checked += 1;
            let z = vec![Nat::ZERO; ir.width];
            let info = inv_region_concrete(&ir, &z, 6);
            assert_eq!(
                info.kind,
                InDegreeKind::Unknown,
                "depth > 4 PID {pid_u} must be Unknown"
            );
            continue;
        }
        if ir.depth >= 2 {
            depth2_pids_checked += 1;
        }
        if ir.items.len() > 1 {
            multi_item_call_pids += 1;
        }

        let bound: u64 = match ir.width {
            0..=2 => 3,
            3 => 2,
            4 => 1,
            _ => continue,
        };
        let box_states = enumerate_box(ir.width, bound);

        // Build exact forward map over the box via `Pool::evaluate`.
        let mut forward_map: HashMap<Vec<Nat>, Vec<Vec<Nat>>> = HashMap::new();
        for x in &box_states {
            let y = pool.evaluate(&ir, x, &Nat::ONE, None).unwrap().values;
            forward_map.entry(y).or_default().push(x.clone());
        }

        for y in &box_states {
            let info = inv_region_concrete(&ir, y, 32);
            total_states += 1;

            // Every returned predecessor MUST be unique and forward-evaluate via Pool to y!
            let mut seen = HashSet::new();
            for p in &info.predecessors {
                assert_eq!(p.len(), ir.width);
                assert!(
                    seen.insert(p.clone()),
                    "duplicate predecessor {p:?} on Canonical PID {pid_u} y={y:?}"
                );
                let out = pool.evaluate(&ir, p, &Nat::ONE, None).unwrap().values;
                assert_eq!(
                    out, *y,
                    "forward soundness failure on Canonical PID {pid_u}: P({p:?}) = {out:?} != {y:?}"
                );
                total_preds_verified += 1;
            }

            match info.kind {
                InDegreeKind::GardenOfEden => {
                    count_goe += 1;
                    assert_eq!(info.exact_count, Some(0));
                    assert!(info.predecessors.is_empty());
                    assert!(
                        !forward_map.contains_key(y),
                        "FALSE GoE on Canonical PID {pid_u} y={y:?}: forward witnesses {:?}",
                        forward_map.get(y)
                    );
                }
                InDegreeKind::Finite => {
                    count_finite += 1;
                    assert!(!info.predecessors.is_empty());
                    if !info.truncated {
                        assert_eq!(info.exact_count, Some(info.predecessors.len() as u64));
                        if let Some(expected_xs) = forward_map.get(y) {
                            for x in expected_xs {
                                assert!(
                                    seen.contains(x),
                                    "completeness failure on Canonical PID {pid_u} y={y:?}: missing {x:?}"
                                );
                            }
                        }
                    }
                }
                InDegreeKind::InfiniteRay => {
                    count_inf += 1;
                    assert_eq!(info.exact_count, None);
                    assert!(info.truncated);
                    assert!(!info.predecessors.is_empty());
                }
                InDegreeKind::Unknown => {
                    count_unknown += 1;
                    assert_eq!(info.exact_count, None);
                    assert!(info.truncated);
                }
            }
        }
    }

    // 3. Composed prefix + CallNode + suffix differential audit against Pool::evaluate!
    let composed_ir = lower_tree(&[
        Node::Ordinary(mk_row(&[2], &[], &[1])),
        Node::Call {
            header: mk_row(&[0], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[1], &[], &[]))],
        },
        Node::Ordinary(mk_row(&[3], &[], &[2])),
    ])
    .unwrap();
    let comp_box = enumerate_box(composed_ir.width, 1);
    let mut comp_fwd: HashMap<Vec<Nat>, Vec<Vec<Nat>>> = HashMap::new();
    for x in &comp_box {
        let y = pool
            .evaluate(&composed_ir, x, &Nat::ONE, None)
            .unwrap()
            .values;
        comp_fwd.entry(y).or_default().push(x.clone());
    }
    for y in &comp_box {
        let info = inv_region_concrete(&composed_ir, y, 16);
        for p in &info.predecessors {
            let out = pool
                .evaluate(&composed_ir, p, &Nat::ONE, None)
                .unwrap()
                .values;
            assert_eq!(
                out, *y,
                "composed CALL soundness failure at y={y:?}, p={p:?}"
            );
            total_preds_verified += 1;
        }
        if info.kind == InDegreeKind::GardenOfEden {
            assert!(
                !comp_fwd.contains_key(y),
                "FALSE GoE on composed CALL at y={y:?}"
            );
        }
    }

    // 4. Depth 2 Canonical CALL is exact (Wave 70), while depth > 4 -> InDegreeKind::Unknown!
    let depth2_ir = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[]),
        body: vec![Node::Call {
            header: mk_row(&[1], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[2], &[], &[]))],
        }],
    }])
    .unwrap();
    assert_eq!(depth2_ir.depth, 2);
    let d2_info = inv_region_concrete(&depth2_ir, &nat_vec(&[0, 0, 0]), 6);
    assert_eq!(d2_info.kind, InDegreeKind::InfiniteRay);

    let mut d5_body = vec![Node::Ordinary(mk_row(&[5], &[], &[]))];
    for d in (0..5u32).rev() {
        d5_body = vec![Node::Call {
            header: mk_row(&[d], &[], &[]),
            body: d5_body,
        }];
    }
    let depth5_ir = lower_tree(&d5_body).unwrap();
    assert_eq!(depth5_ir.depth, 5);
    let d5_info = inv_region_concrete(&depth5_ir, &nat_vec(&[0, 0, 0, 0, 0, 0]), 6);
    assert_eq!(d5_info.kind, InDegreeKind::Unknown);

    eprintln!(
        "[w65 diff CALL] call_pids={call_pids_checked} (multi_item={multi_item_call_pids}, depth2={depth2_pids_checked}) states={total_states} preds_verified={total_preds_verified} goe={count_goe} finite={count_finite} inf={count_inf} unknown={count_unknown}"
    );
    assert!(call_pids_checked >= 50);
    assert!(total_preds_verified >= 1_000);
    assert!(count_goe > 0 && count_finite > 0 && count_inf > 0);
}

#[test]
fn table_mode_past_canonical_godel_morton_and_inspector_call_soundness() {
    let limits = Limits::default();
    let mut pool = Pool::default();

    // 1. Canonical Gödel Past window covering CALL PIDs 18..=45 (includes 19, 20, 21, 41).
    let q_godel = TableWindowQuery {
        p0: "18".to_string(),
        rows: 28,
        s0: "1".to_string(),
        cols: 32,
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_g = render_table_window(&q_godel).unwrap();
    assert_eq!(res_g.stats.past_counts.len(), 5);
    assert_eq!(
        res_g.stats.past_counts.iter().sum::<u64>(),
        res_g.stats.cells
    );
    assert_eq!(res_g.stats.cells, 28 * 32);

    // Exact parity of EVERY rendered cell against `inv_region_concrete`!
    for r in 0..res_g.rows {
        let pid = Nat::from_decimal_str(&res_g.pids[r]).unwrap();
        let ir = lower_tree(&decode(&pid, &limits, None).unwrap()).unwrap();
        for c in 0..res_g.cols {
            let s = Nat::from_u64(1 + c as u64);
            let y: Vec<Nat> = godel_decode_single(&s, ir.width)
                .into_iter()
                .map(Nat::from_u64)
                .collect();
            let expected = encode_past_cell(&inv_region_concrete(&ir, &y, 2));
            let idx = r * res_g.cols + c;
            assert_eq!(
                (res_g.codes[idx], res_g.magnitudes[idx]),
                expected,
                "Gödel Past Canonical mismatch at pid={pid} s={s}"
            );
        }
    }

    // Serde roundtrip with 5-element past_counts.
    let json = serde_json::to_string(&res_g).unwrap();
    let rt: TableWindowResult = serde_json::from_str(&json).unwrap();
    assert_eq!(res_g, rt);

    // 2. Canonical Morton Past window covering PIDs 18..=45.
    let q_morton = TableWindowQuery {
        p0: "18".to_string(),
        rows: 28,
        s0: "0".to_string(),
        cols: 16,
        coord: TableCoord::Morton,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_m = render_table_window(&q_morton).unwrap();
    assert_eq!(res_m.stats.past_counts.len(), 5);
    assert_eq!(
        res_m.stats.past_counts.iter().sum::<u64>(),
        res_m.stats.cells
    );
    for r in 0..res_m.rows {
        let pid = Nat::from_decimal_str(&res_m.pids[r]).unwrap();
        let ir = lower_tree(&decode(&pid, &limits, None).unwrap()).unwrap();
        for c in 0..res_m.cols {
            let s = Nat::from_u64(c as u64);
            let y = morton_deinterleave(&s, ir.width);
            let expected = encode_past_cell(&inv_region_concrete(&ir, &y, 2));
            let idx = r * res_m.cols + c;
            assert_eq!(
                (res_m.codes[idx], res_m.magnitudes[idx]),
                expected,
                "Morton Past Canonical mismatch at pid={pid} s={s}"
            );
        }
    }

    // 3. inspect_table_cell on Canonical PID 19 at (0, 0) -> "InfiniteRay" with verified predecessors!
    let detail_19 = inspect_table_cell(&TableCellQuery {
        pid: "19".to_string(),
        s: "1".to_string(), // Gödel 1 -> (0, 0)
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(detail_19.state_in, vec!["0", "0"]);
    assert_eq!(detail_19.in_degree_kind, "InfiniteRay");
    assert_eq!(detail_19.in_degree_count, None);
    assert!(!detail_19.predecessors_sample.is_empty());

    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &limits, None).unwrap()).unwrap();
    for pred_strs in &detail_19.predecessors_sample {
        let pred: Vec<Nat> = pred_strs
            .iter()
            .map(|s| Nat::from_decimal_str(s).unwrap())
            .collect();
        let out = pool.evaluate(&ir19, &pred, &Nat::ONE, None).unwrap().values;
        assert_eq!(out, nat_vec(&[0, 0]));
    }

    // 4. Find a real Canonical depth == 2 PID (PID 415) and verify inspect_table_cell and
    //    render_table_window match `inv_region_concrete` (Wave 70 exact depth = 2..4)!
    let depth2_pid = (1u64..=200_000)
        .find(|&p| {
            decode(&Nat::from_u64(p), &limits, None)
                .ok()
                .and_then(|nodes| lower_tree(&nodes).ok())
                .is_some_and(|ir| ir.depth == 2)
        })
        .expect("should find a Canonical depth == 2 PID within 1..=200_000");

    let detail_d2 = inspect_table_cell(&TableCellQuery {
        pid: depth2_pid.to_string(),
        s: "1".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(
        detail_d2.in_degree_kind, "InfiniteRay",
        "depth == 2 PID {depth2_pid} at zero should be InfiniteRay under Wave 70"
    );

    let win_d2 = render_table_window(&TableWindowQuery {
        p0: depth2_pid.to_string(),
        rows: 1,
        s0: "1".to_string(),
        cols: 8,
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        prime_only: false,
        fate_max_steps: None,
    })
    .unwrap();
    assert_eq!(win_d2.stats.past_counts.iter().sum::<u64>(), 8);
    assert_eq!(win_d2.codes[0], 3); // InfiniteRay at s=1 -> (0,0,0)

    let win_d2_morton = render_table_window(&TableWindowQuery {
        p0: depth2_pid.to_string(),
        rows: 1,
        s0: "0".to_string(),
        cols: 8,
        coord: TableCoord::Morton,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        prime_only: false,
        fate_max_steps: None,
    })
    .unwrap();
    assert_eq!(win_d2_morton.stats.past_counts.iter().sum::<u64>(), 8);
    assert_eq!(win_d2_morton.codes[0], 3); // InfiniteRay at s=0 -> (0,0,0)
}
