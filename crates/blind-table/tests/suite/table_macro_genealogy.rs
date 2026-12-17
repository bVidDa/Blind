//! Wave 73 integration tests for `blind-table`:
//! - Macro-Scale Grand Table Pyramid (`macro_zoom.rs`)
//! - Unified Genealogy Tracer (`genealogy.rs`)
//! - JSON serde roundtrips including `BlindQuerySpec` / `BlindQueryReport`.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::{
    decode_l0_u64_to_compact, query_programs_l0, BlindQueryReport, BlindQuerySpec,
};
use blind_core::literal::step_ops_nat;
use blind_core::Pool;
use blind_ir::{classify_prime_sieve_l0, lower_tree, CompactOp, PrimeSieveClass};
use blind_table::{
    render_macro_pyramid, render_macro_pyramid_json, render_macro_pyramid_with_threads,
    trace_genealogy, trace_genealogy_json, GenealogyQuery, GenealogyReport, MacroPyramidQuery,
    MacroPyramidReport, TableLimitsKind, MAX_PYRAMID_TILES,
};

const EMPTY_OP: CompactOp = CompactOp {
    sources: [0; 2],
    guards: [0; 2],
    targets: [0; 2],
    nsrc: 0,
    nguard: 0,
    ntarget: 0,
};

fn direct_sieve_counts(start: u64, len: u64) -> (u64, u64, u64, u64, u64) {
    let mut stack = [EMPTY_OP; 32];
    let (mut primes, mut strict_red, mut comp, mut passive, mut cguard) = (0, 0, 0, 0, 0);
    for off in 0..len {
        let pid = start + off;
        let (ops_vec, w);
        let (ops, width): (&[CompactOp], usize) =
            if let Some((n, width)) = decode_l0_u64_to_compact(pid, &mut stack) {
                (&stack[..n], width)
            } else {
                let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
                let ir = lower_tree(&nodes).unwrap();
                ops_vec = ir.flat_ops().unwrap().to_vec();
                w = ir.width;
                (&ops_vec, w)
            };
        let (cls, _) = classify_prime_sieve_l0(ops, width);
        match cls {
            PrimeSieveClass::IrreduciblePrime => primes += 1,
            PrimeSieveClass::StrictReducible => strict_red += 1,
            PrimeSieveClass::Composite => comp += 1,
            PrimeSieveClass::PassiveSink => passive += 1,
            PrimeSieveClass::ConstGuard => cguard += 1,
        }
    }
    (primes, strict_red, comp, passive, cguard)
}

#[test]
fn wave73_macro_pyramid_exact_sieve_parity_and_phase_samples() {
    let q = MacroPyramidQuery {
        p0: 1,
        total_span: 10_000,
        num_tiles: 16,
        sample_per_tile: 64,
        include_phase_sample: true,
        limits: TableLimitsKind::L0,
    };

    let rep1 = render_macro_pyramid_with_threads(&q, Some(1));
    let rep4 = render_macro_pyramid_with_threads(&q, Some(4));
    assert_eq!(rep1.p0, rep4.p0);
    assert_eq!(rep1.total_span, rep4.total_span);
    assert_eq!(rep1.num_tiles, rep4.num_tiles);
    assert_eq!(rep1.total_scanned, rep4.total_scanned);
    assert_eq!(rep1.total_primes, rep4.total_primes);
    assert_eq!(rep1.tiles, rep4.tiles);

    assert_eq!(rep4.num_tiles, 16);
    assert_eq!(rep4.tiles.len(), 16);
    assert_eq!(rep4.total_scanned, 10_000);
    assert_eq!(rep4.total_primes, 176);

    let sum_scanned: u64 = rep4.tiles.iter().map(|t| t.scanned).sum();
    let sum_primes: u64 = rep4.tiles.iter().map(|t| t.prime_count).sum();
    let sum_phase_sampled: u32 = rep4.tiles.iter().map(|t| t.phase_sampled).sum();
    let sum_age_tubes: u32 = rep4.tiles.iter().map(|t| t.age_tube_count).sum();
    assert_eq!(sum_scanned, rep4.total_scanned);
    assert_eq!(sum_primes, rep4.total_primes);
    assert_eq!(
        sum_phase_sampled, 176,
        "all 176 primes sampled across 16 tiles"
    );
    assert!(
        sum_age_tubes >= 3,
        "must detect at least PID 6399, 7303, 7627 age tubes"
    );

    let mut cursor = u128::from(q.p0);
    for (idx, tile) in rep4.tiles.iter().enumerate() {
        assert_eq!(tile.tile_index, idx);
        assert_eq!(u128::from(tile.start_pid), cursor);
        assert_eq!(tile.end_pid, cursor + u128::from(tile.scanned));
        cursor = tile.end_pid;

        let (p, sr, co, ps, cg) = direct_sieve_counts(tile.start_pid, tile.scanned);
        assert_eq!(tile.prime_count, p, "tile {idx} prime count mismatch");
        assert_eq!(p + sr + co + ps + cg, tile.scanned);
        assert_eq!(tile.prime_permille, ((p * 1000) / tile.scanned) as u32);
        assert_eq!(
            tile.strict_reducible_permille,
            ((sr * 1000) / tile.scanned) as u32
        );
        assert_eq!(tile.composite_permille, ((co * 1000) / tile.scanned) as u32);
        assert_eq!(
            tile.passive_sink_permille,
            ((ps * 1000) / tile.scanned) as u32
        );
        assert_eq!(
            tile.const_guard_permille,
            ((cg * 1000) / tile.scanned) as u32
        );
        assert!(tile.zero_test_permille <= 1000);
        assert!(tile.phase_halt_permille <= 1000);
        assert!(tile.phase_mixed_permille <= 1000);
        assert!(tile.phase_never_permille <= 1000);

        if let Some(ex) = tile.exemplar_prime_pid {
            assert!(ex >= tile.start_pid && u128::from(ex) < tile.end_pid);
            let mut stack = [EMPTY_OP; 32];
            let (n, w) = decode_l0_u64_to_compact(ex, &mut stack).unwrap();
            assert_eq!(
                classify_prime_sieve_l0(&stack[..n], w).0,
                PrimeSieveClass::IrreduciblePrime
            );
        } else {
            assert_eq!(tile.prime_count, 0);
        }
    }
    assert_eq!(cursor, u128::from(q.p0) + u128::from(q.total_span));

    // JSON wrapper & serde roundtrip.
    let q_json = serde_json::to_string(&q).unwrap();
    let rep_json = render_macro_pyramid_json(&q_json).unwrap();
    let rt: MacroPyramidReport = serde_json::from_str(&rep_json).unwrap();
    assert_eq!(rt.tiles, rep4.tiles);
    assert_eq!(rt.total_primes, 176);

    // Clamping & edge cases: num_tiles=0 -> 1, num_tiles=999 -> 512, span=0, u64::MAX boundary.
    let clamped_hi = render_macro_pyramid(&MacroPyramidQuery {
        p0: 1,
        total_span: 600,
        num_tiles: 999,
        sample_per_tile: 8,
        include_phase_sample: false,
        limits: TableLimitsKind::L0,
    });
    assert_eq!(clamped_hi.num_tiles, MAX_PYRAMID_TILES);
    assert_eq!(clamped_hi.total_scanned, 600);

    let clamped_lo = render_macro_pyramid(&MacroPyramidQuery {
        p0: 1,
        total_span: 0,
        num_tiles: 0,
        sample_per_tile: 8,
        include_phase_sample: false,
        limits: TableLimitsKind::L0,
    });
    assert_eq!(clamped_lo.num_tiles, 1);
    assert_eq!(clamped_lo.total_scanned, 0);

    let ovf = render_macro_pyramid(&MacroPyramidQuery {
        p0: u64::MAX - 3,
        total_span: 10,
        num_tiles: 2,
        sample_per_tile: 4,
        include_phase_sample: false,
        limits: TableLimitsKind::L0,
    });
    assert_eq!(ovf.total_scanned, 4);
    assert_eq!(ovf.tiles.last().unwrap().end_pid, u128::from(u64::MAX) + 1);

    let max_single = render_macro_pyramid(&MacroPyramidQuery {
        p0: u64::MAX,
        total_span: 1,
        num_tiles: 1,
        sample_per_tile: 1,
        include_phase_sample: false,
        limits: TableLimitsKind::L0,
    });
    assert_eq!(max_single.total_scanned, 1);
    assert_eq!(max_single.tiles[0].start_pid, u64::MAX);
    assert_eq!(max_single.tiles[0].end_pid, u128::from(u64::MAX) + 1);
    assert_eq!(
        max_single.tiles[0].end_pid - u128::from(max_single.tiles[0].start_pid),
        1
    );
}

#[test]
fn wave73_genealogy_pid_6399_1e18_and_small_spine() {
    // 1. PID 6399 at [3, 10^18, 0] — exact 10^18 spine leap + PhaseAtlas Diverges!
    let q_big = GenealogyQuery {
        pid: "6399".to_string(),
        state: vec![
            "3".to_string(),
            "1000000000000000000".to_string(),
            "0".to_string(),
        ],
        stop_var: 0,
        limits: TableLimitsKind::L0,
        past_depth: 4,
        max_past_nodes: 24,
        future_steps: 6,
    };
    let r_big = trace_genealogy(&q_big).unwrap();
    assert_eq!(r_big.pid, "6399");
    assert_eq!(r_big.width, 3);
    assert_eq!(r_big.stop_var, 0);
    assert_eq!(r_big.age_kind, "ExactFinite");
    assert_eq!(r_big.exact_age.as_deref(), Some("333333333333333334"));
    assert_eq!(
        r_big.primordial,
        Some(vec!["2".to_string(), "0".to_string(), "1".to_string()])
    );
    let accel_u64: u64 = r_big.accelerated_steps.parse().unwrap();
    assert!(accel_u64 >= 333_333_333_333_333_330);
    assert_eq!(r_big.phase.as_deref(), Some("Diverges"));
    assert!(r_big.proven_never);
    assert_eq!(r_big.fate, "Diverges");
    assert!(r_big.halt_density.is_some());
    assert!(r_big.never_density.is_some());

    // Graph must contain root, past nodes, primordial node, and future nodes.
    assert!(r_big
        .nodes
        .iter()
        .any(|n| n.role == "root" && n.offset == "0"));
    assert!(r_big
        .nodes
        .iter()
        .any(|n| n.role == "past" && n.offset.starts_with('-')));
    assert!(r_big.nodes.iter().any(|n| {
        n.role == "primordial"
            && n.offset == "-333333333333333334"
            && n.state == vec!["2", "0", "1"]
    }));
    assert!(r_big
        .nodes
        .iter()
        .any(|n| n.role == "future" && n.offset.parse::<i128>().unwrap_or(0) > 0));
    assert!(r_big
        .edges
        .iter()
        .any(|e| e.label == "P^333333333333333334" && e.to == 0));

    // 2. PID 6399 at [3, 10, 0] — exact age 4, primordial [2, 0, 1] reached directly by BFS!
    let q_small = GenealogyQuery {
        pid: "6399".to_string(),
        state: vec!["3".to_string(), "10".to_string(), "0".to_string()],
        stop_var: 0,
        limits: TableLimitsKind::L0,
        past_depth: 6,
        max_past_nodes: 32,
        future_steps: 5,
    };
    let r_small = trace_genealogy(&q_small).unwrap();
    assert_eq!(r_small.age_kind, "ExactFinite");
    assert_eq!(r_small.exact_age.as_deref(), Some("4"));
    assert_eq!(
        r_small.primordial,
        Some(vec!["2".to_string(), "0".to_string(), "1".to_string()])
    );
    assert_eq!(r_small.phase.as_deref(), Some("Diverges"));
    assert!(r_small.proven_never);
    assert_eq!(r_small.fate, "Diverges");

    // Verify EVERY single-step "P" edge satisfies exact literal forward semantics!
    let ir6399 = lower_tree(&decode(&Nat::from_u64(6399), &Limits::l0(), None).unwrap()).unwrap();
    let ops6399 = ir6399.flat_ops().unwrap();
    for edge in &r_small.edges {
        if edge.label == "P" {
            let mut from_st: Vec<Nat> = r_small.nodes[edge.from]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            let to_st: Vec<Nat> = r_small.nodes[edge.to]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            step_ops_nat(ops6399, &mut from_st);
            assert_eq!(from_st, to_st, "edge P({:?}) != {:?}", edge.from, edge.to);
        }
    }
    assert!(r_small
        .nodes
        .iter()
        .any(|n| n.role == "primordial" && n.offset == "-4" && n.state == vec!["2", "0", "1"]));
}

#[test]
fn wave73_genealogy_pid_2_can_pid_19_and_json_roundtrips() {
    // 1. L0 PID 2 at [5, 3].
    let q2 = GenealogyQuery {
        pid: "2".to_string(),
        state: vec!["5".to_string(), "3".to_string()],
        stop_var: 0,
        limits: TableLimitsKind::L0,
        past_depth: 4,
        max_past_nodes: 24,
        future_steps: 8,
    };
    let r2 = trace_genealogy(&q2).unwrap();
    assert_eq!(r2.pid, "2");
    assert_eq!(r2.width, 2);
    assert!(r2.phase.is_some());
    assert!(r2.halt_density.is_some());
    assert!(r2.never_density.is_some());
    assert!(!r2.nodes.is_empty());
    let ir2 = lower_tree(&decode(&Nat::from_u64(2), &Limits::l0(), None).unwrap()).unwrap();
    let ops2 = ir2.flat_ops().unwrap();
    for edge in &r2.edges {
        if edge.label == "P" {
            let mut from_st: Vec<Nat> = r2.nodes[edge.from]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            let to_st: Vec<Nat> = r2.nodes[edge.to]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            step_ops_nat(ops2, &mut from_st);
            assert_eq!(from_st, to_st, "PID 2 edge soundness failure");
        }
    }

    // 2. Canonical CALL PID 19 at [0, 0].
    let q19 = GenealogyQuery {
        pid: "19".to_string(),
        state: vec!["0".to_string(), "0".to_string()],
        stop_var: 0,
        limits: TableLimitsKind::Canonical,
        past_depth: 3,
        max_past_nodes: 16,
        future_steps: 6,
    };
    let r19 = trace_genealogy(&q19).unwrap();
    assert_eq!(r19.pid, "19");
    assert_eq!(r19.width, 2);
    assert_eq!(r19.age_kind, "InfiniteCycle");
    assert_eq!(r19.exact_age, None);
    assert_eq!(r19.phase, None);
    assert!(!r19.proven_never);
    assert_eq!(r19.fate, "Halts(0)");
    assert!(
        r19.nodes.iter().any(|n| n.role == "past"),
        "CAN PID 19 [0, 0] must emit concrete past witnesses"
    );

    // Verify EVERY single-step "P" edge for CAN PID 19 via Pool::evaluate!
    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
    let mut pool = Pool::default();
    for edge in &r19.edges {
        if edge.label == "P" {
            let from_st: Vec<Nat> = r19.nodes[edge.from]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            let to_st: Vec<Nat> = r19.nodes[edge.to]
                .state
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();
            let out = pool
                .evaluate(&ir19, &from_st, &Nat::ONE, None)
                .unwrap()
                .values;
            assert_eq!(out, to_st, "CAN PID 19 edge soundness failure");
        }
    }

    // 3. JSON wrapper + serde roundtrip for Genealogy and BlindQuery.
    let q19_json = serde_json::to_string(&q19).unwrap();
    let r19_json = trace_genealogy_json(&q19_json).unwrap();
    let r19_rt: GenealogyReport = serde_json::from_str(&r19_json).unwrap();
    assert_eq!(r19, r19_rt);

    let bq_spec: BlindQuerySpec =
        serde_json::from_str(r#"{"start":1,"count":500,"prime_only":true}"#).unwrap();
    let bq_rep = query_programs_l0(&bq_spec);
    let bq_json = serde_json::to_string(&bq_rep).unwrap();
    let bq_rt: BlindQueryReport = serde_json::from_str(&bq_json).unwrap();
    assert_eq!(bq_rep, bq_rt);

    // 4. Error handling on width mismatch and out-of-bounds stop_var.
    assert!(trace_genealogy(&GenealogyQuery {
        pid: "6399".to_string(),
        state: vec!["3".to_string(), "10".to_string()],
        stop_var: 0,
        limits: TableLimitsKind::L0,
        past_depth: 2,
        max_past_nodes: 8,
        future_steps: 4,
    })
    .is_err());
    assert!(trace_genealogy(&GenealogyQuery {
        pid: "6399".to_string(),
        state: vec!["3".to_string(), "10".to_string(), "0".to_string()],
        stop_var: 5,
        limits: TableLimitsKind::L0,
        past_depth: 2,
        max_past_nodes: 8,
        future_steps: 4,
    })
    .is_err());
}
