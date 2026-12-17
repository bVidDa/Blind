//! v3.1.0 integration tests for `blind-table`:
//! - `TableLimitsKind::L1H1D0` window rendering (`OneStep`, `Fate`, `Past`, `Age`) in Gödel & Morton
//! - `MacroPyramidQuery` with `limits: L1H1D0 | D0 | Canonical` + serde backward compatibility
//! - `prime_only` on `Canonical` and `L1H1D0` via `classify_prime_sieve_region`
//! - `inspect_table_cell` exact WCC box-GoE product formula (`1 - rho = Prod_c (1 - rho_c)`)
//! - `fate.rs:175` `var0_consumed` fix on CALL regions not consuming var 0.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::past::{compute_past_age_region, inv_region_concrete, InDegreeKind};
use blind_ir::{
    build_region_from_items, classify_prime_sieve_region, lower_tree, region_from_flat_ops,
    CompactOp, PrimeSieveClass, RegionItem,
};
use blind_table::age_render::{encode_age_cell, AGE_RENDER_MAX_STEPS};
use blind_table::fate::{FateKind, RowFateCtx};
use blind_table::past_render::encode_past_cell;
use blind_table::{
    godel_decode_single, inspect_table_cell, morton_deinterleave, render_macro_pyramid,
    render_macro_pyramid_with_threads, render_table_window, MacroPyramidQuery, TableCellQuery,
    TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
};

#[test]
fn l1h1_d0_window_past_age_godel_and_morton_exact_parity() {
    let lim = Limits::l1h1_d0();
    for (coord, s0) in [(TableCoord::Godel, "1"), (TableCoord::Morton, "0")] {
        // Past mode parity
        let qp = TableWindowQuery {
            p0: "1".to_string(),
            rows: 32,
            s0: s0.to_string(),
            cols: 16,
            coord,
            mode: TableMode::Past,
            limits: TableLimitsKind::L1H1D0,
            prime_only: false,
            fate_max_steps: None,
        };
        let rp = render_table_window(&qp).unwrap();
        assert_eq!(rp.limits, TableLimitsKind::L1H1D0);
        assert_eq!(rp.stats.past_counts.iter().sum::<u64>(), rp.stats.cells);
        for r in 0..rp.rows {
            let pid = Nat::from_decimal_str(&rp.pids[r]).unwrap();
            let ir = lower_tree(&decode(&pid, &lim, None).unwrap()).unwrap();
            for c in 0..rp.cols {
                let s = Nat::from_decimal_str(s0).unwrap().add_u64(c as u64);
                let y: Vec<Nat> = match coord {
                    TableCoord::Godel => godel_decode_single(&s, ir.width)
                        .into_iter()
                        .map(Nat::from_u64)
                        .collect(),
                    TableCoord::Morton => morton_deinterleave(&s, ir.width),
                };
                let expected = encode_past_cell(&inv_region_concrete(&ir, &y, 2));
                let idx = r * rp.cols + c;
                assert_eq!(
                    (rp.codes[idx], rp.magnitudes[idx]),
                    expected,
                    "L1H1D0 {coord:?} Past mismatch at pid={pid} s={s}"
                );
            }
        }

        // Age mode parity
        let qa = TableWindowQuery {
            mode: TableMode::Age,
            ..qp.clone()
        };
        let ra = render_table_window(&qa).unwrap();
        assert_eq!(ra.stats.age_counts.iter().sum::<u64>(), ra.stats.cells);
        for r in 0..ra.rows {
            let pid = Nat::from_decimal_str(&ra.pids[r]).unwrap();
            let ir = lower_tree(&decode(&pid, &lim, None).unwrap()).unwrap();
            for c in 0..ra.cols {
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
                let idx = r * ra.cols + c;
                assert_eq!(
                    (ra.codes[idx], ra.magnitudes[idx]),
                    expected,
                    "L1H1D0 {coord:?} Age mismatch at pid={pid} s={s}"
                );
            }
        }
    }
}

#[test]
fn prime_only_works_on_l1h1_d0_and_canonical_and_macro_pyramid() {
    // 1. prime_only on Canonical and L1H1D0 includes hierarchical CALL primes!
    for limits_kind in [TableLimitsKind::L1H1D0, TableLimitsKind::Canonical] {
        let q = TableWindowQuery {
            p0: "1".to_string(),
            rows: 100,
            s0: "1".to_string(),
            cols: 4,
            coord: TableCoord::Godel,
            mode: TableMode::Past,
            limits: limits_kind,
            prime_only: true,
            fate_max_steps: None,
        };
        let res = render_table_window(&q).unwrap();
        assert!(
            res.rows > 0,
            "prime_only on {limits_kind:?} must return primes"
        );
        assert_eq!(res.stats.primes_rendered, res.rows as u64);
        let lim = limits_kind.to_limits();
        let mut saw_call_prime = false;
        for pid_s in &res.pids {
            let pid = Nat::from_decimal_str(pid_s).unwrap();
            let ir = lower_tree(&decode(&pid, &lim, None).unwrap()).unwrap();
            assert_eq!(
                classify_prime_sieve_region(&ir).0,
                PrimeSieveClass::IrreduciblePrime,
                "rendered row pid={pid} must be IrreduciblePrime"
            );
            saw_call_prime |= ir.has_calls;
        }
        assert!(
            saw_call_prime,
            "expected at least one hierarchical CALL prime in {limits_kind:?} 1..=100"
        );
    }

    // 2. MacroPyramidQuery supports L1H1D0, D0, Canonical and defaults missing `limits` to L0.
    let legacy_json = r#"{"p0":1,"total_span":64,"num_tiles":4}"#;
    let parsed: MacroPyramidQuery = serde_json::from_str(legacy_json).unwrap();
    assert_eq!(parsed.limits, TableLimitsKind::L0);

    for limits_kind in [
        TableLimitsKind::L1H1D0,
        TableLimitsKind::D0,
        TableLimitsKind::Canonical,
    ] {
        let q = MacroPyramidQuery {
            p0: 1,
            total_span: 200,
            num_tiles: 4,
            sample_per_tile: 8,
            include_phase_sample: false,
            limits: limits_kind,
        };
        let r1 = render_macro_pyramid_with_threads(&q, Some(1));
        let r2 = render_macro_pyramid_with_threads(&q, Some(2));
        assert_eq!(r1.tiles, r2.tiles);
        assert_eq!(r1.total_scanned, 200);
        assert!(r1.total_primes > 0, "{limits_kind:?} must find primes");
        let rep = render_macro_pyramid(&q);
        assert_eq!(rep.total_primes, r1.total_primes);
    }
}

#[test]
fn inspect_cell_hierarchical_box_goe_and_fate_var0_consumed_fix() {
    // 1. Canonical CALL PID 19: inspect_table_cell reports is_prime=true, prime_factors=1,
    //    and exact box-GoE permille over [0..=3]^2 (16 states: timer > 0 -> 12 GoE, timer == 0 -> 4 non-GoE => 750 permille!).
    let d19 = inspect_table_cell(&TableCellQuery {
        pid: "19".to_string(),
        s: "1".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::Canonical,
        fate_max_steps: Some(32),
    })
    .unwrap();
    assert!(d19.is_prime);
    assert_eq!(d19.prime_factors, 1);
    assert_eq!(d19.row_goe_permille, Some(750));

    // Verify against brute-force enumeration of [0..=3]^2.
    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
    let mut goe = 0u64;
    for a in 0..=3u64 {
        for b in 0..=3u64 {
            if inv_region_concrete(&ir19, &[Nat::from_u64(a), Nat::from_u64(b)], 1).kind
                == InDegreeKind::GardenOfEden
            {
                goe += 1;
            }
        }
    }
    assert_eq!((goe * 1000 / 16) as u32, 750);

    // 2. fate.rs:175 var0_consumed fix: Call(timer=1){(2||)} does NOT consume var 0!
    //    When x = [1, 1, 1], var 0 stays 1 forever -> non-halting (`Fixed` or `ProvedNever`).
    let child = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[])], 1);
    let ir_no_v0 = build_region_from_items(
        3,
        vec![RegionItem::CallNode {
            timer: 1,
            guard: None,
            counter: None,
            child,
            local_to_parent: vec![2],
        }],
    );
    assert!(!ir_no_v0.ports.consumes().contains(&0));
    let mut ctx = RowFateCtx::from_region(&ir_no_v0);
    let mut pool = blind_core::Pool::default();
    let out = ctx.classify_nat(&[Nat::ONE, Nat::ONE, Nat::ONE], Some(16), &mut pool);
    assert!(
        matches!(out.kind, FateKind::Fixed | FateKind::ProvedNever(_)),
        "expected non-halting fate when var0 is never consumed, got {:?}",
        out.kind
    );
}
