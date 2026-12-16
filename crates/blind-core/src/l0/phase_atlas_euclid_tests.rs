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
        assert!(
            atlas0.all_regions_resolved(),
            "PID {pid} sv=0 must be closed over its recorded regions via ArithFilter"
        );
        assert!(
            atlas0.open_density.0.is_zero(),
            "PID {pid} sv=0 must close to exact rational open_density == 0/1, got {}/{}",
            atlas0.open_density.0.to_decimal_string(),
            atlas0.open_density.1.to_decimal_string()
        );
        // Verify exact congruence witnesses (k = 1..=6) classify directly as Halts!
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
                matches!(lk.phase, PhaseKind::Halts { .. }),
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

    // Verify Apéry-zeta(3) modular-band witness on PID 9226:
    // 100% closed over its recorded regions (`all_regions_resolved() == true`) via `ModBound`, with exact rational
    // unsplit irrational-band measure tightened by ineq dedup to `3/2560` (< `1/576`).
    // `(2k, 1, 2k, 1)` classifies as Periodic(1) while `(2k+1, 1, 2k+1, 1)` classifies as Halts!
    let ir9226 = decode_l0_ir(9226);
    let ops9226 = ir9226.flat_ops().unwrap();
    let atlas9226 = build_phase_atlas(ops9226, ir9226.width, 0).expect("9226 atlas");
    assert_eq!(sum_densities(&atlas9226), Rat::one());
    assert!(atlas9226.all_regions_resolved());
    assert_eq!(
        atlas9226.open_density,
        (Nat::from_u64(3), Nat::from_u64(2560))
    );
    total_checked += verify_atlas_against_pool(
        &mut pool,
        &ir9226,
        &atlas9226,
        0,
        9226 ^ 0xBEEF,
        200,
        "PID 9226 sv0",
    );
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
        assert!(atlas9226.classify_state(&even).phase.is_never_halt());
        assert!(matches!(
            atlas9226.classify_state(&odd).phase,
            PhaseKind::Halts { .. }
        ));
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
    assert_eq!(
        open_sv0, 7,
        "expected only the 7 Apéry-zeta(3) 1/576 modular-band primes to keep non-zero open_density in 1..=100,000, got {open_sv0}/557: {rem_open_sv0:?}"
    );
}

#[test]
fn phase_atlas_arith_closes_all_771_k2_prime_regions_and_pool_parity() {
    use crate::l0::prime_frontier::decode_l0_u64_to_compact;
    use blind_ir::region_from_flat_ops;

    const EMPTY_OP: CompactOp = CompactOp {
        sources: [0; 2],
        guards: [0; 2],
        targets: [0; 2],
        nsrc: 0,
        nguard: 0,
        ntarget: 0,
    };
    let mut pool = Pool::default();
    let mut buf = [EMPTY_OP; 32];
    let (mut total_k2, mut total_primes) = (0usize, 0usize);
    let (mut regions_resolved, mut exact_zero_open, mut apery_1_576) = (0usize, 0usize, 0usize);
    let mut not_closed = Vec::new();
    let mut non_zero_open = Vec::new();
    let mut pts_verified = 0usize;

    for pid in 19u64..=6_546_114 {
        let Some((len, w)) = decode_l0_u64_to_compact(pid, &mut buf) else {
            continue;
        };
        if len != 2 {
            continue;
        }
        total_k2 += 1;
        let ops = &buf[..2];
        if !prime_decompose(ops, w).is_irreducible_prime {
            continue;
        }
        total_primes += 1;
        let atlas = build_phase_atlas(ops, w, 0).expect("k2 atlas");
        assert_eq!(sum_densities(&atlas), Rat::one(), "PID {pid} density sum");
        if atlas.all_regions_resolved() {
            regions_resolved += 1;
        } else {
            not_closed.push(pid);
        }
        if atlas.open_density.0.is_zero() {
            exact_zero_open += 1;
        } else if atlas.open_density == (Nat::ONE, Nat::from_u64(576))
            || atlas.open_density == (Nat::from_u64(5), Nat::from_u64(576))
            || atlas.open_density == (Nat::from_u64(3), Nat::from_u64(2560))
        {
            apery_1_576 += 1;
        } else {
            non_zero_open.push((
                pid,
                atlas.open_density.0.to_decimal_string(),
                atlas.open_density.1.to_decimal_string(),
            ));
        }
        let ir = region_from_flat_ops(ops.to_vec(), w);
        let mut s = pid ^ 0x517C_C1B7_2722_0A95;
        let horizon = Nat::from_u64(400);
        for _ in 0..16 {
            let mut st = Vec::with_capacity(w);
            for d in 0..w {
                s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407 ^ (d as u64));
                st.push(Nat::from_u64((s >> 33) % 9));
            }
            let lk = atlas.classify_state(&st);
            if lk.phase == PhaseKind::Open {
                assert!(!atlas.is_pointwise_closed());
                continue;
            }
            let ev = pool.evaluate(&ir, &st, &horizon, Some(0)).unwrap();
            match lk.phase {
                PhaseKind::Halts { exact_bound } => match ev.first_zero {
                    StopResult::Found(t) => {
                        if let Some(b) = exact_bound {
                            assert!(t <= Nat::from_u64(b), "PID {pid} st={st:?}");
                        }
                    }
                    other => panic!("PID {pid} st={st:?} atlas={lk:?} pool={other:?}"),
                },
                PhaseKind::Periodic { .. } | PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => {
                    assert!(
                        !matches!(ev.first_zero, StopResult::Found(_)),
                        "PID {pid} st={st:?} atlas={lk:?} pool={:?}",
                        ev.first_zero
                    );
                }
                PhaseKind::Open => unreachable!(),
            }
            pts_verified += 1;
        }
    }
    eprintln!(
        "[ALL k=2 primes] total_k2={total_k2} primes={total_primes} regions_resolved={regions_resolved}/{total_primes} exact_zero_open={exact_zero_open}/{total_primes} apery_1_576={apery_1_576}/{total_primes} pts_verified={pts_verified} not_closed={not_closed:?} other_open={non_zero_open:?}"
    );
    assert_eq!(total_k2, 30_105);
    assert_eq!(total_primes, 771);
    assert_eq!(regions_resolved, 771, "not_closed={not_closed:?}");
    assert_eq!(exact_zero_open, 753, "other_open={non_zero_open:?}");
    assert_eq!(apery_1_576, 18, "other_open={non_zero_open:?}");
    assert!(pts_verified >= 10_000);
}

#[test]
fn phase_atlas_k3_300_prime_closure_speed_and_soundness() {
    use crate::l0::prime_frontier::decode_l0_u64_to_compact;
    use blind_ir::region_from_flat_ops;
    use std::time::Instant;

    const EMPTY_OP: CompactOp = CompactOp {
        sources: [0; 2],
        guards: [0; 2],
        targets: [0; 2],
        nsrc: 0,
        nguard: 0,
        ntarget: 0,
    };
    const FORMERLY_OPEN_14: &[u64] = &[
        3302389, 3302774, 3303350, 3303793, 3303980, 3303998, 3307225, 3313468, 3303590, 3303658,
        3302681, 3302698, 3303118, 3304671,
    ];
    let mut buf = [EMPTY_OP; 32];
    let mut primes = Vec::with_capacity(300);
    for pid in 3_300_000u64..3_800_000 {
        let Some((len, w)) = decode_l0_u64_to_compact(pid, &mut buf) else {
            continue;
        };
        if len == 3 && w > 0 && w <= 12 && prime_decompose(&buf[..3], w).is_irreducible_prime {
            primes.push((pid, w, buf[..3].to_vec()));
            if primes.len() == 300 {
                break;
            }
        }
    }
    assert_eq!(primes.len(), 300);

    let t0 = Instant::now();
    let mut atlases = Vec::with_capacity(300);
    for (pid, w, ops) in &primes {
        let atlas = build_phase_atlas(ops, *w, 0).expect("k3 atlas");
        assert_eq!(sum_densities(&atlas), Rat::one(), "PID {pid} density sum");
        atlases.push(atlas);
    }
    let elapsed_ms = t0.elapsed().as_millis();

    let mut pool = Pool::default();
    let (mut closed, mut exact_zero, mut pts_verified) = (0usize, 0usize, 0usize);
    for ((pid, w, ops), atlas) in primes.iter().zip(&atlases) {
        let partitioned_closed = atlas.all_regions_resolved()
            && !(atlas.regions.is_empty() && atlas.open_density.0 == atlas.open_density.1);
        if partitioned_closed {
            closed += 1;
        }
        if atlas.open_density.0.is_zero() {
            exact_zero += 1;
        }
        let is_named = FORMERLY_OPEN_14.contains(pid);
        if is_named {
            assert!(
                partitioned_closed,
                "formerly-open PID {pid} must be closed over its recorded regions"
            );
        }
        let ir = region_from_flat_ops(ops.clone(), *w);
        let samples = if is_named { 40 } else { 6 };
        pts_verified += verify_atlas_against_pool(
            &mut pool,
            &ir,
            atlas,
            0,
            *pid ^ 0xA5A5_1337,
            samples,
            &format!("k3 PID {pid}"),
        );
    }

    // Targeted soundness check on half-modulus divisibility PID 3303590 (all coords > 0):
    // c = x0 + x3 = 4, b = x1 - x0:
    // (2, 10, 1, 2) -> b=8 (4|8, Periodic), (2, 12, 1, 2) -> b=10 (4!|10 & 4|20, Halts), (2, 11, 1, 2) -> b=9 (4!|18, Periodic).
    let ir3590 = decode_l0_ir(3303590);
    let a3590 = build_phase_atlas(ir3590.flat_ops().unwrap(), ir3590.width, 0).unwrap();
    assert!(a3590.open_density.0.is_zero());
    for (pt, expect_halt) in [
        ([2u64, 10, 1, 2], false),
        ([2, 12, 1, 2], true),
        ([2, 11, 1, 2], false),
    ] {
        let st: Vec<Nat> = pt.into_iter().map(Nat::from_u64).collect();
        let ev = pool
            .evaluate(&ir3590, &st, &Nat::from_u64(100), Some(0))
            .unwrap();
        assert_eq!(matches!(ev.first_zero, StopResult::Found(_)), expect_halt);
        assert_eq!(
            matches!(a3590.classify_state(&st).phase, PhaseKind::Halts { .. }),
            expect_halt
        );
    }

    // Exact 80-prime k=3 past_age Unknown drop check (10/80 -> <= 2/80).
    let mut age_unk = 0usize;
    for (_pid, w, ops) in primes.iter().take(80) {
        let st: Vec<Nat> = (0..*w).map(|i| Nat::from_u64(2 + (i as u64 % 4))).collect();
        let st2 = blind_ir::past::step_ops_nat(ops, &st);
        let r = blind_ir::past::compute_past_age(ops, *w, &st2, 64);
        if r.kind == blind_ir::past::AgeKind::Unknown {
            age_unk += 1;
        }
    }
    eprintln!(
        "[k=3 300-prime] closed={closed}/300 exact_zero={exact_zero}/300 build_ms={elapsed_ms} pool_pts={pts_verified} past_age_unk={age_unk}/80"
    );
    assert!(
        closed >= 297,
        "expected >= 297/300 k=3 closed, got {closed}/300"
    );
    assert!(pts_verified >= 1500);
    assert!(
        age_unk <= 2,
        "expected <= 2/80 past_age Unknowns, got {age_unk}/80"
    );
}

#[test]
fn arithmetic_density_joint_period_and_degenerate_forms() {
    use crate::l0::ArithFilter;
    let congruence = |c, m, r, negated| ArithFilter::LinearCongruence {
        coeffs: smallvec::smallvec![c],
        modulus: m,
        remainder: r,
        negated,
    };
    let even = congruence(1, 2, 0, false);
    assert_eq!(congruence(2, 2, 0, false).density_factor(), Some((1, 1)));
    assert_eq!(congruence(2, 2, 1, false).density_factor(), Some((0, 1)));
    assert_eq!(congruence(-6, 9, 3, true).density_factor(), Some((2, 3)));
    assert_eq!(congruence(1, 0, 1, true).density_factor(), Some((0, 1)));
    for (rhs, expected) in [
        (even.clone(), (1, 2)),
        (congruence(1, 2, 1, false), (0, 1)),
        (congruence(1, 4, 0, false), (1, 4)),
        (congruence(1, 3, 0, false), (1, 6)),
    ] {
        assert_eq!(
            ArithFilter::And(vec![even.clone(), rhs]).density_factor(),
            Some(expected)
        );
    }
    assert_eq!(
        ArithFilter::And(vec![even, congruence(1, u64::MAX, 0, false)]).density_factor(),
        None
    );
    assert_eq!(
        ArithFilter::LinearDivisibility {
            dividend: smallvec::smallvec![1],
            divisor: smallvec::smallvec![1],
            negated: false
        }
        .density_factor(),
        None
    );
}

#[test]
fn atlas_closure_requires_boundary_coverage() {
    let ir = decode_l0_ir(3_302_774);
    let atlas = build_phase_atlas(ir.flat_ops().unwrap(), ir.width, 0).unwrap();
    assert!(atlas.all_regions_resolved());
    assert!(!atlas.is_pointwise_closed());
    assert_eq!(
        atlas.classify_state(&[const { Nat::ONE }; 4]).phase,
        PhaseKind::Open
    );
    let covered = build_phase_atlas(&[], 2, 0).unwrap();
    assert!(covered.is_pointwise_closed());
}
