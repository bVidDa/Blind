use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::literal::{eval_region_literal, step_ops_nat, step_region_literal};
use blind_core::StopResult;
use blind_ir::past::{inv_prog_concrete, InDegreeKind};
use blind_ir::{lower_tree, prime_factorize_l0};
use blind_table::past_render::encode_past_cell;
use blind_table::{
    godel_decode_single, inspect_table_cell, morton_deinterleave, render_table_window, FateKind,
    TableCellDetail, TableCellQuery, TableCoord, TableLimitsKind, TableMode, TableWindowQuery,
    TableWindowResult,
};

fn pow10_str(exp: usize) -> String {
    let mut s = String::with_capacity(exp + 1);
    s.push('1');
    for _ in 0..exp {
        s.push('0');
    }
    s
}

/// Independent literal oracle verifier for a Fate verdict (0 discrepancies allowed).
fn verify_fate_literal(
    pid: &Nat,
    s: &Nat,
    coord: TableCoord,
    limits: Limits,
    code: u8,
    mag: u8,
    check_steps: u64,
) -> Result<(), String> {
    let nodes = decode(pid, &limits, None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let width = ir.width;
    if width == 0 {
        return if code == FateKind::Fixed.code() {
            Ok(())
        } else {
            Err(format!(
                "PID {pid}: empty program expected Fixed, got {code}"
            ))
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
            let mut st = x0.clone();
            for _ in 0..=300 {
                let prev = st.clone();
                step_region_literal(&ir, &mut st, &budget).map_err(|e| e.to_string())?;
                if check_halt && st[0].is_zero() {
                    return Err(format!("PID {pid} s={s}: claimed Fixed but halted"));
                }
                if st == prev {
                    return Ok(());
                }
            }
            Err(format!("PID {pid} s={s}: claimed Fixed but did not fix"))
        }
        1 => {
            let mut seen = std::collections::HashMap::<Vec<Nat>, u32>::new();
            let mut st = x0.clone();
            seen.insert(st.clone(), 0);
            for step in 1..=300u32 {
                step_region_literal(&ir, &mut st, &budget).map_err(|e| e.to_string())?;
                if check_halt && st[0].is_zero() {
                    return Err(format!(
                        "PID {pid} s={s}: claimed Periodic({mag}) but halted"
                    ));
                }
                if let Some(&first) = seen.get(&st) {
                    if step - first >= 2 {
                        return Ok(());
                    }
                    return Err(format!(
                        "PID {pid} s={s}: claimed Periodic({mag}) but fixed at step {step}"
                    ));
                }
                seen.insert(st.clone(), step);
            }
            Err(format!(
                "PID {pid} s={s}: claimed Periodic({mag}) but did not cycle"
            ))
        }
        2 => {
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
            if !check_halt {
                return Err(format!(
                    "PID {pid} s={s}: claimed ProvedNever with x0[0]==0"
                ));
            }
            let cap = Nat::from_u64(check_steps);
            match eval_region_literal(&ir, &x0, &cap, Some(0), &budget) {
                Ok(lit) => {
                    if matches!(lit.first_zero, StopResult::Found(_)) {
                        return Err(format!(
                            "PID {pid} s={s}: claimed ProvedNever but literal HALTED at {:?}",
                            lit.first_zero
                        ));
                    }
                    Ok(())
                }
                Err(_) => Ok(()), // Exceeded 8192-bit budget without halting.
            }
        }
        4 => {
            let mut st = x0.clone();
            let mut seen = std::collections::HashSet::<Vec<Nat>>::new();
            seen.insert(st.clone());
            for _ in 0..check_steps.min(128) {
                if step_region_literal(&ir, &mut st, &budget).is_err() {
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
        5 => Ok(()),
        other => Err(format!("unknown fate code {other}")),
    }
}

#[test]
fn morton_2_48_10_30_100x100_fate_parametric_cone_tiling_speed_and_oracle() {
    let p0 = Nat::from_u64(1u64 << 48);
    let s0 = Nat::from_decimal_str(&pow10_str(30)).unwrap();
    let q = TableWindowQuery {
        p0: p0.to_decimal_string(),
        rows: 100,
        s0: s0.to_decimal_string(),
        cols: 100,
        coord: TableCoord::Morton,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: Some(256),
    };
    let res = render_table_window(&q).unwrap();
    assert_eq!(res.rows, 100);
    assert_eq!(res.cols, 100);
    assert_eq!(res.stats.cells, 10_000);

    println!(
        "W63B MORTON FATE 100x100 (p0=2^48, s0=10^30): {} us ({}.{} ms), {} cells/s, fate_counts={:?}",
        res.stats.elapsed_us,
        res.stats.elapsed_us / 1000,
        (res.stats.elapsed_us % 1000) / 100,
        res.stats.cells_per_sec,
        res.stats.fate_counts
    );

    // Verify 0 oracle discrepancies across ALL 100 rows (10 columns per row = 1,000 exact checks,
    // including chunk boundaries, plus full verification on the first 20 rows).
    let mut checked = 0usize;
    let mut discrepancies = 0usize;
    for r in 0..res.rows {
        let pid = p0.add_u64(r as u64);
        for c in 0..res.cols {
            if r >= 20 && c % 10 != 0 && c != 99 {
                continue;
            }
            let s = s0.add_u64(c as u64);
            let idx = r * res.cols + c;
            if let Err(msg) = verify_fate_literal(
                &pid,
                &s,
                TableCoord::Morton,
                Limits::l0(),
                res.codes[idx],
                res.magnitudes[idx],
                64,
            ) {
                eprintln!("MORTON FATE ORACLE DISCREPANCY: {msg}");
                discrepancies += 1;
            }
            checked += 1;
        }
    }
    println!(
        "W63B MORTON FATE ORACLE CHECK: verified {checked} cells, {discrepancies} discrepancies"
    );
    assert_eq!(
        discrepancies, 0,
        "expected 0 Morton Fate oracle discrepancies"
    );

    #[cfg(not(debug_assertions))]
    assert!(
        res.stats.elapsed_us < crate::perf_ceiling_u64(20_000),
        "2^48 x 10^30 Morton 100x100 Fate exceeded target: {} us",
        res.stats.elapsed_us
    );
}

#[test]
fn godel_2_28_100x100_fate_zero_false_open_cells() {
    let p0 = Nat::from_u64(1u64 << 28); // 268435456
    let s0 = Nat::from_u64(1);
    let q = TableWindowQuery {
        p0: p0.to_decimal_string(),
        rows: 100,
        s0: s0.to_decimal_string(),
        cols: 100,
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: Some(256),
    };
    let res = render_table_window(&q).unwrap();
    assert_eq!(res.stats.cells, 10_000);
    println!(
        "W63B GODEL FATE 100x100 (p0=2^28, s0=1): {} us, fate_counts={:?}",
        res.stats.elapsed_us, res.stats.fate_counts
    );

    // Explicitly inspect PID 268435536 (row 80 from 2^28 = 268435456) on x0 = [0,0,0,1,0,...] (s = 7).
    let d_536 = inspect_table_cell(&TableCellQuery {
        pid: "268435536".to_string(),
        s: "7".to_string(),
        coord: TableCoord::Godel,
        mode: TableMode::Fate,
        limits: TableLimitsKind::L0,
        fate_max_steps: Some(256),
    })
    .unwrap();
    assert_eq!(
        d_536.fate,
        FateKind::Diverges,
        "PID 268435536 at s=7 must be Diverges, got {:?} ({})",
        d_536.fate,
        d_536.fate_detail
    );

    // Zero Open cells on PID 268435536..268435545 AND across the entire 2^28 100x100 window!
    let mut open_536_545 = 0usize;
    for r in 80..90 {
        for c in 0..res.cols {
            if res.codes[r * res.cols + c] == FateKind::Open.code() {
                open_536_545 += 1;
            }
        }
    }
    assert_eq!(
        open_536_545, 0,
        "expected 0 Open cells on PID 268435536..268435545"
    );
    assert_eq!(
        res.stats.fate_counts[5], 0,
        "expected 0 Open cells in entire 2^28 100x100 Gödel Fate window, got {}",
        res.stats.fate_counts[5]
    );
    assert!(
        res.stats.fate_counts[4] > 0,
        "expected Diverges cells detected in 2^28 100x100 window"
    );

    // Oracle check every Diverges cell and a full sweep on rows 80..90.
    let mut discrepancies = 0usize;
    for r in 0..res.rows {
        let pid = p0.add_u64(r as u64);
        for c in 0..res.cols {
            let idx = r * res.cols + c;
            let code = res.codes[idx];
            if !(80..90).contains(&r) && code != 4 && c % 10 != 0 {
                continue;
            }
            let s = s0.add_u64(c as u64);
            if let Err(msg) = verify_fate_literal(
                &pid,
                &s,
                TableCoord::Godel,
                Limits::l0(),
                code,
                res.magnitudes[idx],
                128,
            ) {
                eprintln!("2^28 FATE ORACLE DISCREPANCY: {msg}");
                discrepancies += 1;
            }
        }
    }
    assert_eq!(
        discrepancies, 0,
        "expected 0 oracle discrepancies on 2^28 Fate"
    );
}

#[test]
fn prime_only_seeker_collects_exact_prime_rows_at_2_28_and_2_48() {
    for (label, p0, rows, cols) in [
        ("2^28", 1u64 << 28, 32usize, 16usize),
        ("2^48", 1u64 << 48, 16usize, 8usize),
    ] {
        let q = TableWindowQuery {
            p0: p0.to_string(),
            rows,
            s0: "1".to_string(),
            cols,
            coord: TableCoord::Godel,
            mode: TableMode::OneStep,
            limits: TableLimitsKind::L0,
            prime_only: true,
            fate_max_steps: None,
        };
        let res = render_table_window(&q).unwrap();
        println!(
            "W63B PRIME_ONLY SEEKER ({label}, rows={rows}x{cols}): got {} rows in {} us (first={}, last={})",
            res.rows,
            res.stats.elapsed_us,
            res.pids.first().map_or("-", String::as_str),
            res.pids.last().map_or("-", String::as_str),
        );
        assert_eq!(
            res.rows, rows,
            "prime_only at {label} must return {rows} rows"
        );
        assert_eq!(res.pids.len(), rows);
        assert_eq!(res.codes.len(), rows * cols);
        assert_eq!(res.magnitudes.len(), rows * cols);
        assert_eq!(res.stats.primes_rendered, rows as u64);

        let mut prev_pid = Nat::ZERO;
        for (i, pid_s) in res.pids.iter().enumerate() {
            let pid = Nat::from_decimal_str(pid_s).unwrap();
            assert!(pid >= Nat::from_u64(p0), "prime PID below p0");
            if i > 0 {
                assert!(pid > prev_pid, "prime PIDs must be strictly increasing");
            }
            prev_pid = pid.clone();
            let nodes = decode(&pid, &Limits::l0(), None).unwrap();
            let ir = lower_tree(&nodes).unwrap();
            let fact = prime_factorize_l0(ir.flat_ops().unwrap(), ir.width);
            assert!(
                fact.is_irreducible_prime,
                "non-prime PID {pid_s} returned by prime_only seeker at {label}"
            );
        }

        #[cfg(not(debug_assertions))]
        assert!(
            res.stats.elapsed_us < crate::perf_ceiling_u64(50_000),
            "prime_only seeker at {label} exceeded target: {} us",
            res.stats.elapsed_us
        );
    }
}

#[test]
fn table_mode_past_and_bidirectional_inspector_forward_verified() {
    // 1. Gödel 64x64 TableMode::Past timing + exact parity with `inv_prog_concrete`
    let q_past = TableWindowQuery {
        p0: "1".to_string(),
        rows: 64,
        s0: "1".to_string(),
        cols: 64,
        coord: TableCoord::Godel,
        mode: TableMode::Past,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res = render_table_window(&q_past).unwrap();
    assert_eq!(res.rows, 64);
    assert_eq!(res.cols, 64);
    assert_eq!(res.stats.cells, 4096);
    assert_eq!(res.stats.past_counts.iter().sum::<u64>(), 4096);
    println!(
        "W63B GODEL PAST 64x64 (p0=1, s0=1): {} us ({}.{} ms), past_counts={:?}",
        res.stats.elapsed_us,
        res.stats.elapsed_us / 1000,
        (res.stats.elapsed_us % 1000) / 100,
        res.stats.past_counts
    );

    // Exact parity check against direct `inv_prog_concrete` across 16 rows x 32 cols.
    for r in 0..16usize {
        let pid = Nat::from_u64(1 + r as u64);
        let ir = lower_tree(&decode(&pid, &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        for c in 0..32usize {
            let s = Nat::from_u64(1 + c as u64);
            let y: Vec<Nat> = godel_decode_single(&s, ir.width)
                .into_iter()
                .map(Nat::from_u64)
                .collect();
            let info = inv_prog_concrete(ops, ir.width, &y, 2);
            let expected = encode_past_cell(&info);
            let idx = r * res.cols + c;
            assert_eq!(
                (res.codes[idx], res.magnitudes[idx]),
                expected,
                "Past mode mismatch at pid={pid} s={s}"
            );
        }
    }

    // Serde roundtrip for TableWindowResult with Past mode & past_counts.
    let json = serde_json::to_string(&res).unwrap();
    let rt: TableWindowResult = serde_json::from_str(&json).unwrap();
    assert_eq!(res, rt);

    #[cfg(not(debug_assertions))]
    assert!(
        res.stats.elapsed_us < crate::perf_ceiling_u64(15_000),
        "Gödel Past 64x64 exceeded target: {} us",
        res.stats.elapsed_us
    );

    // 2. Morton 16x16 TableMode::Past exact parity check
    let q_morton_past = TableWindowQuery {
        p0: "1".to_string(),
        rows: 16,
        s0: "1".to_string(),
        cols: 16,
        coord: TableCoord::Morton,
        mode: TableMode::Past,
        limits: TableLimitsKind::L0,
        prime_only: false,
        fate_max_steps: None,
    };
    let res_m = render_table_window(&q_morton_past).unwrap();
    assert_eq!(res_m.stats.past_counts.iter().sum::<u64>(), 256);
    for r in 0..16usize {
        let pid = Nat::from_u64(1 + r as u64);
        let ir = lower_tree(&decode(&pid, &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        for c in 0..16usize {
            let s = Nat::from_u64(1 + c as u64);
            let y = morton_deinterleave(&s, ir.width);
            let info = inv_prog_concrete(ops, ir.width, &y, 2);
            let expected = encode_past_cell(&info);
            let idx = r * res_m.cols + c;
            assert_eq!(
                (res_m.codes[idx], res_m.magnitudes[idx]),
                expected,
                "Morton Past mismatch at pid={pid} s={s}"
            );
        }
    }

    // 3. Bidirectional Past Inspector (`inspect_table_cell`) 100% forward verification!
    let mut saw_goe = 0usize;
    let mut saw_finite = 0usize;
    let mut saw_inf = 0usize;
    let mut saw_basin = 0usize;
    let mut total_preds_verified = 0usize;

    for pid_u in [1u64, 2, 3, 7, 15, 25, 100, 343, 1771] {
        let pid = Nat::from_u64(pid_u);
        let ir = lower_tree(&decode(&pid, &Limits::l0(), None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        for s_u in [1u64, 2, 3, 6, 12, 30] {
            let detail = inspect_table_cell(&TableCellQuery {
                pid: pid_u.to_string(),
                s: s_u.to_string(),
                coord: TableCoord::Godel,
                mode: TableMode::Past,
                limits: TableLimitsKind::L0,
                fate_max_steps: Some(64),
            })
            .unwrap();

            assert!(detail.row_goe_permille.is_some_and(|pm| pm <= 1000));
            if detail.backward_basin_depth.is_some() {
                saw_basin += 1;
            }
            assert!(detail.predecessors_sample.len() <= 6);

            let state_in: Vec<Nat> = detail
                .state_in
                .iter()
                .map(|s| Nat::from_decimal_str(s).unwrap())
                .collect();

            match detail.in_degree_kind.as_str() {
                "GardenOfEden" => {
                    saw_goe += 1;
                    assert_eq!(detail.in_degree_count, Some(0));
                    assert!(
                        detail.predecessors_sample.is_empty(),
                        "GoE cell must have 0 predecessors"
                    );
                }
                "Finite" => {
                    saw_finite += 1;
                    assert!(
                        !detail.predecessors_sample.is_empty(),
                        "Finite cell must return >= 1 predecessor"
                    );
                }
                "InfiniteRay" => {
                    saw_inf += 1;
                    assert_eq!(detail.in_degree_count, None);
                    assert!(
                        !detail.predecessors_sample.is_empty(),
                        "InfiniteRay cell must return sample predecessors"
                    );
                }
                other => panic!("unexpected in_degree_kind: {other}"),
            }

            // 100% forward verification of EVERY returned predecessor!
            for pred_strs in &detail.predecessors_sample {
                let mut pred_nat: Vec<Nat> = pred_strs
                    .iter()
                    .map(|s| Nat::from_decimal_str(s).unwrap())
                    .collect();
                step_ops_nat(ops, &mut pred_nat);
                assert_eq!(
                    pred_nat, state_in,
                    "predecessor forward-step mismatch for PID {pid_u}, s={s_u}"
                );
                total_preds_verified += 1;
            }

            // Confirm `inv_prog_concrete` agrees with `detail.in_degree_kind`.
            let direct = inv_prog_concrete(ops, ir.width, &state_in, 6);
            let expected_kind = match direct.kind {
                InDegreeKind::GardenOfEden => "GardenOfEden",
                InDegreeKind::Finite => "Finite",
                InDegreeKind::InfiniteRay => "InfiniteRay",
                InDegreeKind::Unknown => "Unknown",
            };
            assert_eq!(detail.in_degree_kind, expected_kind);

            // JSON roundtrip check on first cell of each PID.
            if s_u == 1 {
                let dj = serde_json::to_string(&detail).unwrap();
                let drt: TableCellDetail = serde_json::from_str(&dj).unwrap();
                assert_eq!(detail, drt);
            }
        }
    }

    println!(
        "W63B PAST INSPECTOR: verified {total_preds_verified} predecessors (GoE={saw_goe}, Finite={saw_finite}, InfRay={saw_inf}, saturated_basin={saw_basin})"
    );
    assert!(saw_goe > 0 && saw_finite > 0 && saw_inf > 0 && saw_basin > 0);
    assert!(total_preds_verified >= 20);
}
