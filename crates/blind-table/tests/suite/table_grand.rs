use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::literal::{eval_region_literal, step_region_literal};
use blind_core::StopResult;
use blind_ir::{lower_tree, prime_factorize_l0, CompactOp};
use blind_table::classify::classify_transition_nat;
use blind_table::{
    exact_padic_valuation, first_primes, godel_decode_single, inspect_table_cell,
    morton_deinterleave, morton_reinterleave, render_table_window, try_compile_morton_affine,
    AffineChunkPlan, CellCode, FateKind, GodelSieveWindow, MortonWidthPlan, TableCellQuery,
    TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
};

fn pow10_str(exp: usize) -> String {
    let mut s = String::with_capacity(exp + 1);
    s.push('1');
    for _ in 0..exp {
        s.push('0');
    }
    s
}

/// Independent literal oracle for `OneStep` and `Horizon(k)` using `blind_codec::decode`,
/// `blind_ir::lower_tree`, and `blind_core::literal`.
fn literal_oracle_cell(
    pid: &Nat,
    s: &Nat,
    coord: TableCoord,
    mode: TableMode,
    limits: Limits,
) -> (u8, u8) {
    let nodes = decode(pid, &limits, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let width = ir.width;
    if width == 0 {
        return (CellCode::Identity.as_u8(), 0);
    }
    let state_in: Vec<Nat> = match coord {
        TableCoord::Godel => godel_decode_single(s, width)
            .into_iter()
            .map(Nat::from_u64)
            .collect(),
        TableCoord::Morton => morton_deinterleave(s, width),
    };
    let budget = BitBudget::default();
    let state_out = match mode {
        TableMode::OneStep => {
            let mut y = state_in.clone();
            step_region_literal(&ir, &mut y, &budget).unwrap();
            y
        }
        TableMode::Horizon(k) => {
            eval_region_literal(&ir, &state_in, &Nat::from_u64(k), None, &budget)
                .unwrap()
                .values
        }
        TableMode::Fate | TableMode::Past | TableMode::Age => unreachable!(),
    };
    classify_transition_nat(&state_in, &state_out)
}

/// Independent literal oracle check for a Fate verdict (0 discrepancies allowed).
fn verify_fate_against_literal_oracle(
    pid: &Nat,
    s: &Nat,
    coord: TableCoord,
    limits: Limits,
    code: u8,
    mag: u8,
) -> Result<(), String> {
    let nodes = decode(pid, &limits, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let width = ir.width;
    if width == 0 {
        return if code == FateKind::Fixed.code() {
            Ok(())
        } else {
            Err(format!("empty program expected Fixed, got {code}"))
        };
    }
    let x0: Vec<Nat> = match coord {
        TableCoord::Godel => godel_decode_single(s, width)
            .into_iter()
            .map(Nat::from_u64)
            .collect(),
        TableCoord::Morton => morton_deinterleave(s, width),
    };
    let check_halt = !x0[0].is_zero();
    let budget = BitBudget {
        max_value_bits: Some(8192),
        ..BitBudget::default()
    };

    match code {
        0 => {
            // Fixed: literal orbit must reach a fixed point x_{t+1} == x_t (without halting if x0[0] > 0).
            let mut st = x0.clone();
            let mut found = false;
            for _ in 0..=300 {
                let prev = st.clone();
                step_region_literal(&ir, &mut st, &budget).map_err(|e| e.to_string())?;
                if check_halt && st[0].is_zero() {
                    return Err(format!("PID {pid} s={s}: claimed Fixed but halted!"));
                }
                if st == prev {
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(format!("PID {pid} s={s}: claimed Fixed but did not fix"));
            }
            Ok(())
        }
        1 => {
            // Periodic(L): literal orbit must repeat with period >= 2 without halting.
            let mut seen = std::collections::HashMap::<Vec<Nat>, u32>::new();
            let mut st = x0.clone();
            seen.insert(st.clone(), 0);
            let mut found_period = None;
            for step in 1..=300u32 {
                step_region_literal(&ir, &mut st, &budget).map_err(|e| e.to_string())?;
                if check_halt && st[0].is_zero() {
                    return Err(format!(
                        "PID {pid} s={s}: claimed Periodic({mag}) but halted"
                    ));
                }
                if let Some(&first_step) = seen.get(&st) {
                    found_period = Some(step - first_step);
                    break;
                }
                seen.insert(st.clone(), step);
            }
            match found_period {
                Some(p) if p >= 2 => Ok(()),
                other => Err(format!(
                    "PID {pid} s={s}: claimed Periodic({mag}) but oracle got {other:?}"
                )),
            }
        }
        2 => {
            // Halts(k): x0[0] > 0 and literal first_zero must find zero.
            if !check_halt {
                return Err(format!("PID {pid} s={s}: claimed Halts with x0[0]==0"));
            }
            let cap = Nat::from_u64(4096);
            let lit =
                eval_region_literal(&ir, &x0, &cap, Some(0), &budget).map_err(|e| e.to_string())?;
            if !matches!(lit.first_zero, StopResult::Found(_)) {
                return Err(format!(
                    "PID {pid} s={s}: claimed Halts({mag}) but literal got {:?}",
                    lit.first_zero
                ));
            }
            Ok(())
        }
        3 => {
            // ProvedNever: x0[0] > 0 and literal simulation over 300 steps must NEVER hit x[0]==0.
            if !check_halt {
                return Err(format!(
                    "PID {pid} s={s}: claimed ProvedNever with x0[0]==0"
                ));
            }
            let cap = Nat::from_u64(300);
            let lit =
                eval_region_literal(&ir, &x0, &cap, Some(0), &budget).map_err(|e| e.to_string())?;
            if matches!(lit.first_zero, StopResult::Found(_)) {
                return Err(format!(
                    "PID {pid} s={s}: claimed ProvedNever but literal HALTED at {:?}!",
                    lit.first_zero
                ));
            }
            Ok(())
        }
        4 => {
            // Diverges: literal simulation over 256 steps must not halt (if check_halt) and must not cycle/fix.
            let mut st = x0.clone();
            let mut seen = std::collections::HashSet::<Vec<Nat>>::new();
            seen.insert(st.clone());
            for _ in 0..128 {
                if step_region_literal(&ir, &mut st, &budget).is_err() {
                    // Exceeded 8192 bits -> definitely diverging!
                    return Ok(());
                }
                if check_halt && st[0].is_zero() {
                    return Err(format!("PID {pid} s={s}: claimed Diverges but halted"));
                }
                if !seen.insert(st.clone()) {
                    return Err(format!(
                        "PID {pid} s={s}: claimed Diverges but entered cycle/fixed point"
                    ));
                }
            }
            Ok(())
        }
        5 => Ok(()), // Open is always sound.
        other => Err(format!("unknown fate code {other}")),
    }
}

#[test]
fn morton_z_order_bijection_roundtrip_arbitrary_precision() {
    let huge_samples = [
        Nat::ZERO,
        Nat::ONE,
        Nat::from_u64(42),
        Nat::from_u64(u64::MAX),
        Nat::from_decimal_str(&pow10_str(30)).unwrap(),
        Nat::from_decimal_str(&pow10_str(100))
            .unwrap()
            .add_u64(987_654_321),
        Nat::from_decimal_str(&pow10_str(300))
            .unwrap()
            .add_u64(0xDEAD_BEEF),
    ];
    for s in &huge_samples {
        for w in 1..=16usize {
            let coords = morton_deinterleave(s, w);
            assert_eq!(coords.len(), w);
            let back = morton_reinterleave(&coords);
            assert_eq!(&back, s, "Morton roundtrip failed for w={w}, s={s}");
        }
    }
}

#[test]
fn godel_sieve_high_prime_powers_exact_parity() {
    // 2^40, 2^80 (exceeds 2^63 u64 cap!), and 3^45 (exceeds 3^40 u64 cap!) + 10^300!
    let two40 = Nat::from_u64(1u64 << 40);
    let two80 = two40.mul_ref(&two40);
    let three45 = Nat::from_u64(3)
        .pow_u64_budget(45, &BitBudget::default())
        .unwrap();
    let ten300 = Nat::from_decimal_str(&pow10_str(300)).unwrap();

    for (label, s0) in [
        ("2^40 - 3", two40.sub_u64_checked(3).unwrap()),
        ("2^80 - 4", two80.sub_u64_checked(4).unwrap()),
        ("3^45 - 2", three45.sub_u64_checked(2).unwrap()),
        ("10^300", ten300),
    ] {
        let cols = 16usize;
        let width = 10usize;
        let sieve = GodelSieveWindow::build(&s0, cols, width);
        let primes = first_primes(width);
        for j in 0..cols {
            let sj = s0.add_u64(j as u64);
            let row = sieve.col_slice(j);
            for i in 0..width {
                let expected = exact_padic_valuation(&sj, primes[i]);
                assert_eq!(
                    row[i], expected,
                    "sieve mismatch for {label} col={j} prime={}",
                    primes[i]
                );
            }
        }
        if label.starts_with("2^80") || label.starts_with("3^45") {
            assert!(
                sieve.exact_high_power_hits >= 1,
                "expected exact high-power Nat fallback hit on {label}"
            );
        }
    }

    // Verify full window parity on `s0 = 2^40 - 4` across 36 rows x 16 cols.
    let s0_2_40 = two40.sub_u64_checked(4).unwrap();
    let q = TableWindowQuery {
        p0: (1u64 << 28).to_string(),
        rows: 36,
        s0: s0_2_40.to_decimal_string(),
        cols: 16,
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res = render_table_window(&q).unwrap();
    let p0 = Nat::from_u64(1u64 << 28);
    for r in 0..res.rows {
        let pid = p0.add_u64(r as u64);
        for c in 0..res.cols {
            let sj = s0_2_40.add_u64(c as u64);
            let (ec, em) = literal_oracle_cell(
                &pid,
                &sj,
                TableCoord::Godel,
                TableMode::OneStep,
                Limits::l0(),
            );
            let idx = r * res.cols + c;
            assert_eq!(
                (res.codes[idx], res.magnitudes[idx]),
                (ec, em),
                "high-power Gödel mismatch at r={r} c={c}"
            );
        }
    }
}

#[test]
fn morton_two_branch_affine_split_parity() {
    // Undecided delta: (0, 1 || 2) where x0 and x1 cross over inside the hypercube!
    let ops_delta = vec![CompactOp::from_slices(&[0, 1], &[], &[2])];
    // Undecided guard: (0 | 1 | 2) where x1 crosses 0 inside the hypercube!
    let ops_guard = vec![CompactOp::from_slices(&[0], &[1], &[2])];

    let s0 = Nat::from_u64(0);
    let plan = MortonWidthPlan::build(&s0, 32, 3);
    assert!(!plan.chunks.is_empty());

    let compiled_delta = try_compile_morton_affine(&ops_delta, &plan.chunks[0])
        .expect("undecided delta must compile to 2-branch affine");
    assert!(
        matches!(compiled_delta, AffineChunkPlan::TwoBranch { .. }),
        "expected TwoBranch for undecided delta"
    );

    let compiled_guard = try_compile_morton_affine(&ops_guard, &plan.chunks[0])
        .expect("undecided guard must compile to 2-branch affine");
    assert!(
        matches!(compiled_guard, AffineChunkPlan::TwoBranch { .. }),
        "expected TwoBranch for undecided guard"
    );

    // Check 100% parity on both programs over 32 columns against literal execution.
    for ops in [&ops_delta, &ops_guard] {
        let mut codes = vec![0u8; 32];
        let mut mags = vec![0u8; 32];
        let (all_affine, _) =
            blind_table::morton::eval_morton_row_onestep(ops, &plan, &mut codes, &mut mags);
        assert!(all_affine);
        for j in 0..32u64 {
            let x = morton_deinterleave(&Nat::from_u64(j), 3);
            let mut y = x.clone();
            blind_core::literal::step_ops_nat(ops, &mut y);
            let (ec, em) = classify_transition_nat(&x, &y);
            assert_eq!(
                (codes[j as usize], mags[j as usize]),
                (ec, em),
                "2-branch Morton parity mismatch at col={j}"
            );
        }
    }
}

#[test]
fn bit_exact_parity_near_and_far_godel_and_morton() {
    let p_starts = [
        ("1", Nat::from_u64(1)),
        ("2^28", Nat::from_u64(1u64 << 28)),
        ("2^48", Nat::from_u64(1u64 << 48)),
    ];
    let s_starts = [
        ("1", Nat::from_u64(1)),
        ("10^30", Nat::from_decimal_str(&pow10_str(30)).unwrap()),
        ("10^100", Nat::from_decimal_str(&pow10_str(100)).unwrap()),
    ];

    let mut total_checked = 0usize;
    for (p_lbl, p0) in &p_starts {
        for (s_lbl, s0) in &s_starts {
            for coord in [TableCoord::Godel, TableCoord::Morton] {
                let q = TableWindowQuery {
                    p0: p0.to_decimal_string(),
                    rows: 24,
                    s0: s0.to_decimal_string(),
                    cols: 24,
                    coord,
                    mode: TableMode::OneStep,
                    limits: TableLimitsKind::L0,
                    prime_only: false,
                    fate_max_steps: None,
                };
                let res = render_table_window(&q).unwrap();
                assert_eq!(res.rows, 24);
                assert_eq!(res.cols, 24);
                assert_eq!(res.codes.len(), 24 * 24);
                assert_eq!(res.magnitudes.len(), 24 * 24);
                for r in 0..res.rows {
                    let pid = p0.add_u64(r as u64);
                    for c in 0..res.cols {
                        let sj = s0.add_u64(c as u64);
                        let (ec, em) =
                            literal_oracle_cell(&pid, &sj, coord, TableMode::OneStep, Limits::l0());
                        let idx = r * res.cols + c;
                        assert_eq!(
                            (res.codes[idx], res.magnitudes[idx]),
                            (ec, em),
                            "parity mismatch coord={coord:?} p0={p_lbl} s0={s_lbl} r={r} c={c}"
                        );
                        total_checked += 1;
                    }
                }
            }
        }
    }
    assert_eq!(total_checked, 3 * 3 * 2 * 24 * 24);
    println!("bit_exact_parity_near_and_far_godel_and_morton: verified {total_checked} cells (0 discrepancies)");
}

#[test]
fn horizon_prime_only_hierarchical_and_inspect_cell() {
    // Horizon(5) parity in Gödel and Morton + Canonical hierarchical programs.
    for (limits_kind, coord, mode) in [
        (
            TableLimitsKind::L0,
            TableCoord::Godel,
            TableMode::Horizon(5),
        ),
        (
            TableLimitsKind::L0,
            TableCoord::Morton,
            TableMode::Horizon(5),
        ),
        (
            TableLimitsKind::Canonical,
            TableCoord::Godel,
            TableMode::OneStep,
        ),
        (
            TableLimitsKind::Canonical,
            TableCoord::Morton,
            TableMode::Horizon(3),
        ),
        (
            TableLimitsKind::D0,
            TableCoord::Godel,
            TableMode::Horizon(4),
        ),
    ] {
        let q = TableWindowQuery {
            p0: "15".to_string(),
            rows: 12,
            s0: "10".to_string(),
            cols: 12,
            coord,
            mode,
            limits: limits_kind,
            prime_only: false,
            fate_max_steps: None,
        };
        let res = render_table_window(&q).unwrap();
        let lim = limits_kind.to_limits();
        for r in 0..res.rows {
            let pid = Nat::from_u64(15 + r as u64);
            for c in 0..res.cols {
                let sj = Nat::from_u64(10 + c as u64);
                let (ec, em) = literal_oracle_cell(&pid, &sj, coord, mode, lim);
                let idx = r * res.cols + c;
                assert_eq!(
                    (res.codes[idx], res.magnitudes[idx]),
                    (ec, em),
                    "mismatch limits={limits_kind:?} coord={coord:?} mode={mode:?} r={r} c={c}"
                );
            }
        }
    }

    // prime_only filter check
    let q_prime = TableWindowQuery {
        p0: "1".to_string(),
        rows: 100,
        s0: "1".to_string(),
        cols: 16,
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        prime_only: true,
        fate_max_steps: None,
    };
    let res_p = render_table_window(&q_prime).unwrap();
    assert_eq!(res_p.rows, 100);
    assert_eq!(res_p.stats.primes_rendered, res_p.rows as u64);
    for pid_s in &res_p.pids {
        let pid = Nat::from_decimal_str(pid_s).unwrap();
        let ir = lower_tree(&decode(&pid, &Limits::l0(), None).unwrap()).unwrap();
        let fact = prime_factorize_l0(ir.flat_ops().unwrap(), ir.width);
        assert!(fact.is_irreducible_prime, "non-prime PID {pid_s} leaked!");
    }

    // inspect_table_cell on 10^100 Gödel and 10^30 Morton + serde JSON roundtrip.
    let s100 = Nat::from_decimal_str(&pow10_str(100)).unwrap().add_u64(2); // even -> v_2 = 1
    let cell_q = TableCellQuery {
        pid: "7".to_string(),
        s: s100.to_decimal_string(),
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    };
    let detail = inspect_table_cell(&cell_q).unwrap();
    assert_eq!(detail.pid, "7");
    assert!(!detail.tree_repr.is_empty());
    let json = serde_json::to_string(&detail).unwrap();
    let roundtrip: blind_table::TableCellDetail = serde_json::from_str(&json).unwrap();
    assert_eq!(detail, roundtrip);

    let cell_morton = TableCellQuery {
        pid: "7".to_string(),
        s: pow10_str(30),
        coord: TableCoord::Morton,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    };
    let detail_m = inspect_table_cell(&cell_morton).unwrap();
    assert_eq!(detail_m.coord, TableCoord::Morton);
    assert!(!detail_m.next_s_preview.is_empty());

    // 10^300 Gödel window & JSON API wrappers
    let q300 = TableWindowQuery {
        p0: (1u64 << 28).to_string(),
        rows: 8,
        s0: pow10_str(300),
        cols: 8,
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let q300_json = serde_json::to_string(&q300).unwrap();
    let res300_json = blind_table::render_table_window_json(&q300_json).unwrap();
    let res300: blind_table::TableWindowResult = serde_json::from_str(&res300_json).unwrap();
    assert_eq!(res300.stats.cells, 64);

    let c300_json = serde_json::to_string(&TableCellQuery {
        pid: "1771".to_string(),
        s: pow10_str(300),
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    let d300_json = blind_table::inspect_table_cell_json(&c300_json).unwrap();
    let d300: blind_table::TableCellDetail = serde_json::from_str(&d300_json).unwrap();
    assert_eq!(d300.pid, "1771");
    assert!(!d300.next_s_preview.is_empty());
}

#[test]
fn fate_noop_counts_only_immediate_fixed_points() {
    // L0 PID 19 drains both registers. Of (0,0), (1,0), (0,1), only (0,0) is unchanged.
    for (coord, s0) in [(TableCoord::Godel, "1"), (TableCoord::Morton, "0")] {
        let query = TableWindowQuery {
            p0: "19".to_string(),
            rows: 1,
            s0: s0.to_string(),
            cols: 3,
            coord,
            mode: TableMode::Fate,
            limits: TableLimitsKind::L0,
            prime_only: false,
            fate_max_steps: None,
        };
        let res = render_table_window(&query).unwrap();
        assert_eq!(res.codes, [0, 2, 0]);
        assert_eq!(res.magnitudes, [0, 1, 1]);
        assert_eq!(res.stats.fate_counts, [2, 0, 1, 0, 0, 0]);
        assert_eq!(res.stats.noop_permille, 333);

        if coord == TableCoord::Morton {
            // (0, 2^64) takes one step to stabilize via the arbitrary-precision path.
            let large = render_table_window(&TableWindowQuery {
                s0: "680564733841876926926749214863536422912".to_string(),
                cols: 1,
                ..query
            })
            .unwrap();
            assert_eq!(large.stats.fate_counts[0], 1);
            assert_eq!(large.stats.noop_permille, 0);
        }
    }
}

#[test]
fn fate_rich_window_100x100_zero_oracle_discrepancies() {
    // Rich L0 neighborhood around PID 1750..1850 containing resource loops, periodic orbits,
    // proved-never trajectories, halting trajectories, and diverging trajectories.
    let q_fate = TableWindowQuery {
        p0: "1750".to_string(),
        rows: 100,
        s0: "1".to_string(),
        cols: 100,
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: Some(256),
    };
    let res = render_table_window(&q_fate).unwrap();
    assert_eq!(res.stats.cells, 10_000);
    println!(
        "FATE RICH 100x100 (p0=1750, s0=1): {} us ({} ms), {} cells/s, fate_counts={:?}",
        res.stats.elapsed_us,
        res.stats.elapsed_us / 1000,
        res.stats.cells_per_sec,
        res.stats.fate_counts
    );

    let mut discrepancies = 0usize;
    for r in 0..res.rows {
        let pid = Nat::from_u64(1750 + r as u64);
        for c in 0..res.cols {
            let s = Nat::from_u64(1 + c as u64);
            let idx = r * res.cols + c;
            if let Err(msg) = verify_fate_against_literal_oracle(
                &pid,
                &s,
                TableCoord::Godel,
                Limits::l0(),
                res.codes[idx],
                res.magnitudes[idx],
            ) {
                eprintln!("RICH FATE ORACLE DISCREPANCY: {msg}");
                discrepancies += 1;
            }
        }
    }
    assert_eq!(
        discrepancies, 0,
        "expected 0 oracle discrepancies on rich 100x100 Fate"
    );
    #[cfg(not(debug_assertions))]
    assert!(
        res.stats.elapsed_us < crate::perf_ceiling_u64(15_000),
        "Rich Fate 100x100 exceeded target: {} us",
        res.stats.elapsed_us
    );
}

#[test]
fn fate_exercises_fixed_periodic_halts_proved_never_and_diverges() {
    let lim = Limits::l0();
    let row = |s: &[u32], g: &[u32], t: &[u32]| {
        Node::Ordinary(Row::new(s.to_vec(), g.to_vec(), t.to_vec()))
    };

    // 1. Halts(1): (0||1) on x=(2, 1) -> s = 2^2 * 3^1 = 12
    let (pid_halt, _) = encode(&[row(&[0], &[], &[1])], &lim).unwrap();
    let d_halt = inspect_table_cell(&TableCellQuery {
        pid: pid_halt.to_decimal_string(),
        s: "12".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(d_halt.fate, FateKind::Halts(1));

    // 2. Fixed: (0||1) on x=(0, 2) -> s = 9
    let d_fix = inspect_table_cell(&TableCellQuery {
        pid: pid_halt.to_decimal_string(),
        s: "9".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(d_fix.fate, FateKind::Fixed);

    // 3. Periodic(2): swap vars 1 <-> 2 via temp 3, while var 0 is untouched:
    //    (0||4) -> wait: to keep x[0] > 0 untouched, put op0 = (0|1) (never fires if x[1]==0? no, use x=(0, 2, 0, 0)!)
    //    Better: (0||0) isn't valid (roles disjoint), so use (0|3) (guard 3 is 0) + (1||3)(2||1)(3||2) -> wait, 3 is used!
    //    Use (0|4) with x4=0, and 2-cycle on (1,2) via scratch 3: (1||3) (2||1) (3||2) on x=(1, 2, 1, 0, 0) -> x=(1,1,2,0,0) -> (1,2,1,0,0)!
    let (pid_per, order_per) = encode(
        &[
            row(&[0], &[4], &[]),
            row(&[1], &[], &[3]),
            row(&[2], &[], &[1]),
            row(&[3], &[], &[2]),
        ],
        &lim,
    )
    .unwrap();
    let orig_per = [1u64, 2, 1, 0, 0];
    let primes = first_primes(5);
    let mut s_per = Nat::ONE;
    for (new_idx, &orig_var) in order_per.iter().enumerate() {
        let e = orig_per[orig_var as usize];
        if e > 0 {
            s_per = s_per.mul_ref(
                &Nat::from_u64(primes[new_idx])
                    .pow_u64_budget(e, &BitBudget::default())
                    .unwrap(),
            );
        }
    }
    let d_per = inspect_table_cell(&TableCellQuery {
        pid: pid_per.to_decimal_string(),
        s: s_per.to_decimal_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(d_per.fate, FateKind::Periodic(2));
    verify_fate_against_literal_oracle(
        &pid_per,
        &s_per,
        TableCoord::Godel,
        lim,
        d_per.fate.code(),
        2,
    )
    .unwrap();

    // 4. ProvedNever: Fibonacci-like growing PureD0 (0||2)(1||0,2)(2||1) on x=(1,1,0) -> var 0 never 0!
    let (pid_fib, order_fib) = encode(
        &[
            row(&[0], &[], &[2]),
            row(&[1], &[], &[0, 2]),
            row(&[2], &[], &[1]),
        ],
        &lim,
    )
    .unwrap();
    let orig_fib = [1u64, 1, 0];
    let mut s_fib = Nat::ONE;
    for (new_idx, &orig_var) in order_fib.iter().enumerate() {
        let e = orig_fib[orig_var as usize];
        if e > 0 {
            s_fib = s_fib.mul_ref(&Nat::from_u64(primes[new_idx]));
        }
    }
    let d_never = inspect_table_cell(&TableCellQuery {
        pid: pid_fib.to_decimal_string(),
        s: s_fib.to_decimal_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert!(
        matches!(d_never.fate, FateKind::ProvedNever(_)),
        "expected ProvedNever for Fibonacci, got {:?}",
        d_never.fate
    );
    verify_fate_against_literal_oracle(
        &pid_fib,
        &s_fib,
        TableCoord::Godel,
        lim,
        d_never.fate.code(),
        1,
    )
    .unwrap();

    // 5. Diverges: PureD0 doubling on vars (1, 2) when var 0 == 0: (0||3)(1||2,3)(2||1) on x=(0, 1, 0, 0)
    let (pid_div, order_div) = encode(
        &[
            row(&[0], &[], &[3]),
            row(&[1], &[], &[2, 3]),
            row(&[2], &[], &[1]),
        ],
        &lim,
    )
    .unwrap();
    // Ensure new var 0 is 0 while the doubling pair is active (orig var 1 = 1).
    let pos_orig1 = order_div.iter().position(|&o| o == 1).unwrap();
    let s_div = Nat::from_u64(primes[pos_orig1]);
    let d_div = inspect_table_cell(&TableCellQuery {
        pid: pid_div.to_decimal_string(),
        s: s_div.to_decimal_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(64),
    })
    .unwrap();
    assert_eq!(d_div.fate, FateKind::Diverges);
    verify_fate_against_literal_oracle(
        &pid_div,
        &s_div,
        TableCoord::Godel,
        lim,
        d_div.fate.code(),
        255,
    )
    .unwrap();
}

#[test]
fn perf_1000x1000_godel_and_morton_and_100x100_fate() {
    let p_far = (1u64 << 48).to_string();
    let s_far = pow10_str(30);

    // 1. Gödel 1000x1000 at (p0=2^48, s0=10^30)
    let q_godel = TableWindowQuery {
        p0: p_far.clone(),
        rows: 1000,
        s0: s_far.clone(),
        cols: 1000,
        coord: TableCoord::Godel,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_godel = render_table_window(&q_godel).unwrap();
    assert_eq!(res_godel.stats.cells, 1_000_000);
    let godel_ms = res_godel.stats.elapsed_us / 1000;
    println!(
        "GODEL 1000x1000 (p0=2^48, s0=10^30): {} us ({} ms), {} cells/s, collapse={}x/100, suffix_sharing={}x/100, noop={}‰, primes={}",
        res_godel.stats.elapsed_us,
        godel_ms,
        res_godel.stats.cells_per_sec,
        res_godel.stats.horizontal_collapse_x100,
        res_godel.stats.suffix_sharing_x100,
        res_godel.stats.noop_permille,
        res_godel.stats.primes_rendered
    );
    assert!(
        res_godel.stats.suffix_sharing_x100 >= 250,
        "expected >= 2.50x vertical suffix sharing, got {}",
        res_godel.stats.suffix_sharing_x100
    );
    assert!(
        res_godel.stats.horizontal_collapse_x100 >= 150,
        "expected >= 1.50x horizontal collapse, got {}",
        res_godel.stats.horizontal_collapse_x100
    );

    // 2. Morton 1000x1000 at (p0=2^48, s0=10^30)
    let q_morton = TableWindowQuery {
        p0: p_far,
        rows: 1000,
        s0: s_far,
        cols: 1000,
        coord: TableCoord::Morton,
        mode: TableMode::OneStep,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_morton = render_table_window(&q_morton).unwrap();
    assert_eq!(res_morton.stats.cells, 1_000_000);
    let morton_ms = res_morton.stats.elapsed_us / 1000;
    println!(
        "MORTON 1000x1000 (p0=2^48, s0=10^30): {} us ({} ms), {} cells/s, affine_rows={}/{}, noop={}‰",
        res_morton.stats.elapsed_us,
        morton_ms,
        res_morton.stats.cells_per_sec,
        res_morton.stats.morton_affine_rows,
        res_morton.rows,
        res_morton.stats.noop_permille
    );
    assert!(
        res_morton.stats.morton_affine_rows > 500,
        "expected majority of Morton rows to collapse to affine maps, got {}",
        res_morton.stats.morton_affine_rows
    );

    // 3. Asymptotic Fate 100x100 (10,000 cells) + 0 oracle discrepancies across sampled & full check!
    let q_fate = TableWindowQuery {
        p0: "1".to_string(),
        rows: 100,
        s0: "1".to_string(),
        cols: 100,
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: Some(256),
    };
    let res_fate = render_table_window(&q_fate).unwrap();
    assert_eq!(res_fate.stats.cells, 10_000);
    let fate_ms = res_fate.stats.elapsed_us / 1000;
    println!(
        "FATE 100x100 (p0=1, s0=1): {} us ({} ms), {} cells/s, fate_counts={:?}",
        res_fate.stats.elapsed_us,
        fate_ms,
        res_fate.stats.cells_per_sec,
        res_fate.stats.fate_counts
    );

    // Exhaustive oracle soundness check across ALL 10,000 cells of the 100x100 Fate window!
    let mut discrepancies = 0usize;
    for r in 0..res_fate.rows {
        let pid = Nat::from_u64(1 + r as u64);
        for c in 0..res_fate.cols {
            let s = Nat::from_u64(1 + c as u64);
            let idx = r * res_fate.cols + c;
            if let Err(msg) = verify_fate_against_literal_oracle(
                &pid,
                &s,
                TableCoord::Godel,
                Limits::l0(),
                res_fate.codes[idx],
                res_fate.magnitudes[idx],
            ) {
                eprintln!("ORACLE DISCREPANCY: {msg}");
                discrepancies += 1;
            }
        }
    }
    assert_eq!(
        discrepancies, 0,
        "expected 0 oracle discrepancies in 100x100 Fate"
    );

    // Strict release-mode timing assertions!
    #[cfg(not(debug_assertions))]
    {
        assert!(
            res_godel.stats.elapsed_us < crate::perf_ceiling_u64(150_000),
            "Gödel 1000x1000 exceeded target: {} us",
            res_godel.stats.elapsed_us
        );
        assert!(
            res_morton.stats.elapsed_us < crate::perf_ceiling_u64(250_000),
            "Morton 1000x1000 exceeded target: {} us",
            res_morton.stats.elapsed_us
        );
        assert!(
            res_fate.stats.elapsed_us < crate::perf_ceiling_u64(15_000),
            "Fate 100x100 exceeded target: {} us",
            res_fate.stats.elapsed_us
        );
    }
}
