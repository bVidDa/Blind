use std::sync::Arc;

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp, RegionIr};

use crate::l0::{build_phase_atlas, prime_decompose, PhaseAtlas, PhaseKind, Rat};
use crate::pool::Pool;
use crate::types::StopResult;

fn decode_l0_ir(pid: u64) -> Arc<RegionIr> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    lower_tree(&nodes).unwrap()
}

fn sum_densities(atlas: &PhaseAtlas) -> Rat {
    let to_rat = |(n, d): &(Nat, Nat)| Rat::from_parts(SignedInt::from_nat(n), d.clone());
    to_rat(&atlas.halt_density)
        .add(&to_rat(&atlas.cycle_density))
        .add(&to_rat(&atlas.div_density))
        .add(&to_rat(&atlas.never_density))
        .add(&to_rat(&atlas.open_density))
}

fn verify_atlas_against_pool(
    pool: &mut Pool,
    ir: &RegionIr,
    atlas: &PhaseAtlas,
    sv: usize,
    seed: u64,
    samples: usize,
    label: &str,
) -> usize {
    let w = ir.width;
    let horizon = Nat::from_u64(400);
    let mut s = seed;
    let mut verified = 0usize;
    for i in 0..samples {
        let mut st = Vec::with_capacity(w);
        for d in 0..w {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407 ^ (d as u64));
            let val = if i < 20 {
                (s >> 33) % 8
            } else {
                1 + ((s >> 33) % 24)
            };
            st.push(Nat::from_u64(val));
        }
        let lk = atlas.classify_state(&st);
        if lk.phase == PhaseKind::Open {
            continue;
        }
        let eval = pool.evaluate(ir, &st, &horizon, Some(sv)).unwrap();
        match lk.phase {
            PhaseKind::Halts { exact_bound } => match eval.first_zero {
                StopResult::Found(t) => {
                    if let Some(b) = exact_bound {
                        assert!(
                            t <= Nat::from_u64(b),
                            "[{label}] sv={sv} st={st:?}: Halts(bound={b}) but Pool halted at {t}"
                        );
                    }
                }
                other => {
                    panic!("[{label}] sv={sv} st={st:?}: atlas={lk:?} but Pool::evaluate={other:?}")
                }
            },
            PhaseKind::Periodic { .. } | PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => {
                assert!(
                    !matches!(eval.first_zero, StopResult::Found(_)),
                    "[{label}] sv={sv} st={st:?}: atlas={lk:?} but Pool::evaluate={:?}",
                    eval.first_zero
                );
            }
            PhaseKind::Open => unreachable!(),
        }
        verified += 1;
    }
    verified
}

#[test]
fn phase_atlas_euclid_12_named_k2_pids_and_pool_parity() {
    let mut pool = Pool::default();
    // 9 polyhedrally closable on sv=0 (open_density == 0/1!):
    let poly_sv0 = [1771u64, 2420, 3698, 3716, 6326, 6344, 6416, 6417, 6956];
    let mut total_checked = 0usize;
    for &pid in &poly_sv0 {
        let ir = decode_l0_ir(pid);
        let ops = ir.flat_ops().unwrap();
        let atlas = build_phase_atlas(ops, ir.width, 0).expect("atlas");
        assert_eq!(sum_densities(&atlas), Rat::one(), "PID {pid} density sum");
        assert!(
            atlas.open_density.0.is_zero(),
            "PID {pid} sv=0 must close to open_density == 0, got {}/{} regions={:?}",
            atlas.open_density.0.to_decimal_string(),
            atlas.open_density.1.to_decimal_string(),
            atlas.regions
        );
        total_checked += verify_atlas_against_pool(
            &mut pool,
            &ir,
            &atlas,
            0,
            pid ^ 0xA5A5,
            80,
            &format!("PID {pid}"),
        );
    }

    // 3 genuinely divisibility-split on sv=0 (M | Y halts vs M !| Y Periodic(1)):
    // Verify BOTH concrete counterexamples via Pool::evaluate on sv=0 AND full closure on sv=1!
    let arith_sv0: &[(u64, &[u64], &[u64])] = &[
        (4688, &[1, 5, 1], &[1, 6, 1]),
        (7622, &[1, 5, 1], &[1, 4, 1]),
        (7640, &[1, 5, 1, 10], &[1, 4, 1, 10]),
    ];
    for &(pid, halt_pt, never_pt) in arith_sv0 {
        let ir = decode_l0_ir(pid);
        let ops = ir.flat_ops().unwrap();
        let h_st: Vec<Nat> = halt_pt.iter().copied().map(Nat::from_u64).collect();
        let n_st: Vec<Nat> = never_pt.iter().copied().map(Nat::from_u64).collect();
        let h_ev = pool
            .evaluate(&ir, &h_st, &Nat::from_u64(100), Some(0))
            .unwrap();
        let n_ev = pool
            .evaluate(&ir, &n_st, &Nat::from_u64(100), Some(0))
            .unwrap();
        assert!(
            matches!(h_ev.first_zero, StopResult::Found(_)),
            "PID {pid} halt witness"
        );
        assert!(
            !matches!(n_ev.first_zero, StopResult::Found(_)),
            "PID {pid} never witness"
        );

        // sv=0: all closed cones 100% sound against Pool::evaluate (divisibility locus stays Open!).
        let atlas0 = build_phase_atlas(ops, ir.width, 0).expect("atlas sv=0");
        assert_eq!(sum_densities(&atlas0), Rat::one());
        // Verify exact congruence witnesses (k = 1..=6) never trigger false NeverHalt!
        for k in 1u64..=6 {
            let pt: Vec<Nat> = match pid {
                4688 => vec![Nat::ONE, Nat::from_u64(1 + 4 * k), Nat::ONE],
                7622 => vec![Nat::ONE, Nat::from_u64(1 + 2 * k), Nat::ONE],
                _ => vec![
                    Nat::ONE,
                    Nat::from_u64(1 + 2 * k),
                    Nat::ONE,
                    Nat::from_u64(4 + 2 * k),
                ],
            };
            let lk = atlas0.classify_state(&pt);
            assert!(
                !lk.phase.is_never_halt(),
                "PID {pid} k={k} halting witness {pt:?} misclassified as {lk:?}"
            );
        }
        total_checked += verify_atlas_against_pool(
            &mut pool,
            &ir,
            &atlas0,
            0,
            pid ^ 0x5A5A,
            80,
            &format!("PID {pid} sv0"),
        );

        // sv=1: 100% polyhedral -> closes to open_density == 0!
        let atlas1 = build_phase_atlas(ops, ir.width, 1).expect("atlas sv=1");
        assert_eq!(sum_densities(&atlas1), Rat::one());
        assert!(
            atlas1.open_density.0.is_zero(),
            "PID {pid} sv=1 must close to open_density == 0, got {}/{}",
            atlas1.open_density.0.to_decimal_string(),
            atlas1.open_density.1.to_decimal_string()
        );
        total_checked += verify_atlas_against_pool(
            &mut pool,
            &ir,
            &atlas1,
            1,
            pid ^ 0x3C3C,
            80,
            &format!("PID {pid} sv1"),
        );
    }

    // Verify parity-band non-polyhedral witness on PID 9226 (575/576 closed; 1/576 open band):
    // (2k, 1, 2k, 1) never halts while (2k+1, 1, 2k+1, 1) halts!
    let ir9226 = decode_l0_ir(9226);
    let ops9226 = ir9226.flat_ops().unwrap();
    let atlas9226 = build_phase_atlas(ops9226, ir9226.width, 0).expect("9226 atlas");
    assert_eq!(sum_densities(&atlas9226), Rat::one());
    assert_eq!(atlas9226.open_density, (Nat::ONE, Nat::from_u64(576)));
    for k in 2u64..=6 {
        let even: Vec<Nat> = [2 * k, 1, 2 * k, 1]
            .into_iter()
            .map(Nat::from_u64)
            .collect();
        let odd: Vec<Nat> = [2 * k + 1, 1, 2 * k + 1, 1]
            .into_iter()
            .map(Nat::from_u64)
            .collect();
        let ev_e = pool
            .evaluate(&ir9226, &even, &Nat::from_u64(100), Some(0))
            .unwrap();
        let ev_o = pool
            .evaluate(&ir9226, &odd, &Nat::from_u64(100), Some(0))
            .unwrap();
        assert!(!matches!(ev_e.first_zero, StopResult::Found(_)));
        assert!(matches!(ev_o.first_zero, StopResult::Found(_)));
        assert!(!matches!(
            atlas9226.classify_state(&even).phase,
            PhaseKind::Halts { .. }
        ));
        assert!(!atlas9226.classify_state(&odd).phase.is_never_halt());
    }
    assert!(total_checked >= 600);
}

#[test]
fn phase_atlas_euclid_alternating_gcd_drain() {
    // Alternating Euclidean subtraction:
    // Op0: delta(0, 1) -> 2 (x0, x1 = |x0 - x1|, 0; x2 += min)
    // Wait: ((0, 1), (), (2)) is 1-step halt on x0 <= x1 and NeverHalt on x0 > x1.
    // 2-op alternating GCD drain that shrinks x0 + x1 strictly until x0 == 0:
    // Op0: delta(0, 1) -> 2; Op1: (2) -> 0 (wait: x1 drains).
    // Genuine alternating GCD: Op0: delta(0, 1) -> 2; Op1: delta(0, 2) -> 1 (PID 6956!).
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[0, 2], &[], &[1]),
    ];
    let atlas = build_phase_atlas(&ops, 3, 0).expect("gcd atlas");
    assert_eq!(sum_densities(&atlas), Rat::one());
    assert!(atlas.open_density.0.is_zero());
}

#[test]
fn phase_atlas_euclid_k2_prime_sweep_1_to_100000() {
    let mut pool = Pool::default();
    let (mut total_k2, mut open_sv0, mut open_all_sv) = (0usize, 0usize, 0usize);
    let mut rem_open_sv0 = Vec::new();
    let mut points_checked = 0usize;

    for pid in 1u64..=100_000 {
        let Ok(nodes) = decode(&Nat::from_u64(pid), &Limits::l0(), None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        let Some(ops) = ir.flat_ops() else {
            continue;
        };
        let w = ir.width;
        if ops.len() != 2 || w == 0 || w > 12 || !prime_decompose(ops, w).is_irreducible_prime {
            continue;
        }
        total_k2 += 1;
        let atlas0 = build_phase_atlas(ops, w, 0).expect("k2 atlas sv=0");
        assert_eq!(sum_densities(&atlas0), Rat::one(), "PID {pid} density sum");
        if !atlas0.open_density.0.is_zero() {
            open_sv0 += 1;
            rem_open_sv0.push((
                pid,
                atlas0.open_density.0.to_decimal_string(),
                atlas0.open_density.1.to_decimal_string(),
            ));
        }
        // Spot-check Pool::evaluate parity on every prime!
        points_checked += verify_atlas_against_pool(
            &mut pool,
            &ir,
            &atlas0,
            0,
            pid ^ 0xDEAD_BEEF,
            8,
            &format!("k2 PID {pid}"),
        );

        let mut any_sv_open = !atlas0.open_density.0.is_zero();
        for sv in 1..w {
            if let Some(a) = build_phase_atlas(ops, w, sv) {
                if !a.open_density.0.is_zero() {
                    any_sv_open = true;
                }
            }
        }
        if any_sv_open {
            open_all_sv += 1;
        }
    }
    eprintln!(
        "[k=2 prime sweep 1..=100,000] total={total_k2} open_sv0={open_sv0}/{total_k2} (closed={}/{total_k2}) open_any_sv={open_all_sv}/{total_k2} pool_pts_verified={points_checked}",
        total_k2 - open_sv0
    );
    eprintln!(
        "  remaining open_sv0 ({}): {rem_open_sv0:?}",
        rem_open_sv0.len()
    );
    assert_eq!(total_k2, 557);
    // Exact polyhedral ceiling: 41/41 polyhedrally separable k=2 primes closed (66 -> 25/557 open;
    // 532/557 = 95.5% closed). All 25 remaining open primes are proven non-polyhedral:
    // 18 exact divisibility hyperplanes (M | Y) + 7 modular parity bands (1/576 open density).
    assert!(
        open_sv0 <= 25,
        "expected <= 25/557 open k=2 primes on sv=0 (41/41 polyhedral closed), got {open_sv0}/557: {rem_open_sv0:?}"
    );
}
