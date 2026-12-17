//! Regression checks for the exact state at each outer pass of a CALL.
use blind_bigint::{BitBudget, Nat};
use blind_codec::decode;
use blind_core::literal::{step_ops_nat, step_region_literal};
use blind_core::Pool;
use blind_ir::{lower_tree, CompactOp};
use blind_table::fate::RowFateCtx;
use blind_table::{
    godel_decode_single, inspect_table_cell, morton_deinterleave, render_table_window, FateKind,
    TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
};

#[test]
fn nested_calls_match_literal_steps_in_windows_and_inspector() {
    // All the CALL vectors in FORMAT.md, plus the same timer as PID 19 in D0.
    use TableLimitsKind::{Canonical, D0};
    for (limits, pid) in [
        (Canonical, 19),
        (Canonical, 415),
        (Canonical, 11151),
        (Canonical, 245319),
        (Canonical, 5633207),
        (D0, 10),
    ] {
        let ir =
            lower_tree(&decode(&Nat::from_u64(pid), &limits.to_limits(), None).unwrap()).unwrap();
        assert!(ir.has_calls);
        for coord in [TableCoord::Godel, TableCoord::Morton] {
            let win = render_table_window(&TableWindowQuery {
                p0: pid.to_string(),
                rows: 1,
                s0: "0".into(),
                cols: 64,
                coord,
                mode: TableMode::Fate,
                limits,
                prime_only: false,
                fate_max_steps: None,
            })
            .unwrap();
            let mut counts = [0; 6];
            for i in 0..win.cols {
                let s = Nat::from_u64(i as u64);
                let initial = match coord {
                    TableCoord::Godel => godel_decode_single(&s, ir.width)
                        .into_iter()
                        .map(Nat::from_u64)
                        .collect(),
                    TableCoord::Morton => morton_deinterleave(&s, ir.width),
                };
                let mut first = initial.clone();
                step_region_literal(&ir, &mut first, &BitBudget::default()).unwrap();
                let mut second = first.clone();
                step_region_literal(&ir, &mut second, &BitBudget::default()).unwrap();
                assert_eq!(first, second);
                let (kind, mag) = if !initial[0].is_zero() {
                    assert!(first[0].is_zero());
                    (FateKind::Halts(1), 1)
                } else {
                    (FateKind::Fixed, u8::from(first != initial))
                };
                counts[kind.code() as usize] += 1;
                assert_eq!((win.codes[i], win.magnitudes[i]), (kind.code(), mag));
                for (mode, expected) in [
                    (TableMode::OneStep, &first),
                    (TableMode::Fate, &first),
                    (TableMode::Horizon(0), &initial),
                    (TableMode::Horizon(2), &second),
                ] {
                    let detail = inspect_table_cell(&TableCellQuery {
                        pid: pid.to_string(),
                        s: i.to_string(),
                        coord,
                        mode,
                        limits,
                        fate_max_steps: None,
                    })
                    .unwrap();
                    assert_eq!(detail.fate, kind, "pid={pid}, s={i}, {coord:?}, {mode:?}");
                    assert_eq!(
                        detail.state_out,
                        expected
                            .iter()
                            .map(Nat::to_decimal_string)
                            .collect::<Vec<_>>()
                    );
                }
            }
            assert_eq!(win.stats.fate_counts, counts);
        }
    }
}

#[test]
fn failed_wide_pass_is_replayed_from_its_input_before_classifying() {
    // x1 doubles 65 times and is then cleared. Both fixed-width passes
    // overflow before the final clear. Only the complete pass is meaningful.
    let mut ops = Vec::new();
    for _ in 0..65 {
        ops.push(CompactOp::from_slices(&[1], &[], &[2, 3]));
        ops.push(CompactOp::from_slices(&[2], &[], &[1]));
        ops.push(CompactOp::from_slices(&[3], &[], &[1]));
    }
    ops.push(CompactOp::from_slices(&[1], &[], &[]));
    let input = [0, 1u64 << 63, 0, 0];
    let mut literal = input.map(Nat::from_u64);
    step_ops_nat(&ops, &mut literal);
    assert!(literal.iter().all(Nat::is_zero));
    let mut ctx = RowFateCtx::from_flat(&ops, 4);
    let mut pool = Pool::default();
    let out = ctx.classify_u64(&input, Some(2), &mut pool);
    assert_eq!((out.kind, out.magnitude), (FateKind::Fixed, 1));
    let short = ctx.classify_u64(&input, Some(1), &mut pool);
    assert_eq!(short.kind, FateKind::Open);
}
