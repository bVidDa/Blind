//! Wave 49 Track B integration tests:
//! 1. Sound O(ops) Monotonicity Classifier (`MonotoneSubTuring` vs `ZeroTestCapable`):
//!    - 9/9 historical cryptids classified `ZeroTestCapable` (via ops, PID, and `Pool::inspect`).
//!    - Soundness property test: $\forall x \le y \implies f(x) \le f(y)$ across 50 monotone programs.
//!    - `SimdCensusSummary` `monotone_count` + `zero_test_count` exact parity.
//! 2. Internal IR Pass `RelayFusion` (`fuse_relays`):
//!    - 3-phase guarded lockstep (`chc_lia_lin_3phase_guarded_D`, 7 vars -> 4 core vars).
//!    - Lowered Petri nets (`mcc_producer_consumer_pnml` & `biomodels_enzymatic_dimer_sbml`)
//!      with conserved ping-pong pairs `(c_a, c_b)` and 100% literal trace parity.
//! 3. Semantic `QuotientCache` & automatic cross-PID duality detection via `Pool`.
//! 4. Exact `MacroStep` CPS/Minsky accelerator (`c = 100_000` drained in 1 macro-step +
//!    `ZeroTestCapable` bouncer parity) & 4-stage screening funnel on 28-bit PIDs (`1 << 27`..).

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::l0::universal_l0::{compile_minsky_to_l0, MinskyInstr};
use blind_core::l0::{
    classify_ops_monotonicity, classify_pid_l0_monotonicity, detect_macro_step, fuse_relays,
    lower_petri_net_to_tipl, macro_step_eval, run_funnel_screen, run_l0_simd_census,
    MonotonicityClass, PetriTransition,
};
use blind_core::literal::step_ops_nat;
use blind_core::pool::{compute_quotient_hash, QuotientLookupResult};
use blind_core::Pool;
use blind_ir::{lower_tree, CompactOp};
use smallvec::SmallVec;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0_ops(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

/// Deterministic zero-float SplitMix64 PRNG for property testing.
struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

#[test]
fn wave49_monotonicity_9_of_9_cryptids_and_soundness_property_50_monotone() {
    let mut pool = Pool::default();
    let lim = Limits::l0();

    // 1. All 9 historical L0 cryptids MUST classify as ZeroTestCapable!
    let historical_cryptids: [(&str, u64); 9] = [
        ("PID_7354737_periodic_orbit", 7_354_737),
        ("PID_7354741_lucas_mod5", 7_354_741),
        ("PID_12160868_lucas_mod10", 12_160_868),
        ("PID_12315829_sink_lucas_5v", 12_315_829),
        ("PID_13015669_sink_lucas_6v", 13_015_669),
        ("PID_10061672_octagon", 10_061_672),
        ("PID_20598152_periodic_stride", 20_598_152),
        ("PID_67504929_mod9", 67_504_929),
        ("PID_68090162_dyadic_mod4", 68_090_162),
    ];
    for (name, pid) in historical_cryptids {
        let (ops, width) = decode_l0_ops(pid);
        assert_eq!(
            classify_ops_monotonicity(&ops, width),
            MonotonicityClass::ZeroTestCapable,
            "[{name}] ops classifier must be ZeroTestCapable"
        );
        assert_eq!(
            classify_pid_l0_monotonicity(pid),
            MonotonicityClass::ZeroTestCapable,
            "[{name}] stack-PID classifier must be ZeroTestCapable"
        );
        let cert = pool.inspect(&Nat::from_u64(pid), &lim, None).unwrap();
        assert_eq!(
            cert.monotonicity, "ZeroTestCapable",
            "[{name}] ProgramCertificate.monotonicity mismatch"
        );
    }

    // 2. Explicit monotone edge cases: PureD0, guarded-with-unconditional-wipe, delta-with-wipe.
    let c7 = pool
        .inspect(&Nat::from_u64(7), &Limits::default(), None)
        .unwrap();
    assert_eq!(c7.monotonicity, "MonotoneSubTuring");

    let guarded_wiped = vec![op(&[0], &[1], &[2]), op(&[0], &[], &[])];
    assert_eq!(
        classify_ops_monotonicity(&guarded_wiped, 3),
        MonotonicityClass::MonotoneSubTuring
    );
    let guarded_unwiped = vec![op(&[0], &[1], &[2])];
    assert_eq!(
        classify_ops_monotonicity(&guarded_unwiped, 3),
        MonotonicityClass::ZeroTestCapable
    );
    let delta_wiped = vec![
        op(&[0, 1], &[], &[2]),
        op(&[0], &[], &[]),
        op(&[1], &[], &[]),
    ];
    assert_eq!(
        classify_ops_monotonicity(&delta_wiped, 3),
        MonotonicityClass::MonotoneSubTuring
    );

    // 3. Soundness property test: 50 distinct MonotoneSubTuring programs must satisfy
    //    forall x <= y => f(x) <= f(y) and f^2(x) <= f^2(y) coordinatewise!
    let mut monotone_progs: Vec<(Vec<CompactOp>, usize)> = vec![
        (guarded_wiped, 3),
        (delta_wiped, 3),
        // Dead-after-clear delta op is also monotone:
        (vec![op(&[0], &[], &[2]), op(&[0, 1], &[], &[3])], 4),
    ];
    let mut rng = SplitMix64(0xB11D_4900_CAFE_BABE);
    for pid in 1u64..20_000 {
        if monotone_progs.len() >= 50 {
            break;
        }
        if classify_pid_l0_monotonicity(pid) == MonotonicityClass::MonotoneSubTuring {
            let (ops, w) = decode_l0_ops(pid);
            assert_eq!(
                classify_ops_monotonicity(&ops, w),
                MonotonicityClass::MonotoneSubTuring
            );
            if w > 0 && w <= 16 {
                monotone_progs.push((ops, w));
            }
        }
    }
    assert_eq!(monotone_progs.len(), 50);

    for (idx, (ops, width)) in monotone_progs.iter().enumerate() {
        for _trial in 0..16 {
            let mut x: Vec<Nat> = Vec::with_capacity(*width);
            let mut y: Vec<Nat> = Vec::with_capacity(*width);
            for _ in 0..*width {
                let xv = rng.next_u64() % 7;
                let inc = rng.next_u64() % 5;
                x.push(Nat::from_u64(xv));
                y.push(Nat::from_u64(xv + inc));
            }
            for step in 1..=2 {
                step_ops_nat(ops, &mut x);
                step_ops_nat(ops, &mut y);
                for v in 0..*width {
                    assert!(
                        x[v] <= y[v],
                        "Monotonicity VIOLATION on program #{idx} step {step} var {v}: {} > {}",
                        x[v].to_decimal_string(),
                        y[v].to_decimal_string()
                    );
                }
            }
        }
    }

    // 4. Verify SimdCensusSummary monotone_count + zero_test_count exact parity!
    let sum = run_l0_simd_census(1, 2_000, Some(2), false);
    assert_eq!(sum.monotone_count + sum.zero_test_count, 2_000);
    let exact_mono = (1u64..=2_000)
        .filter(|&pid| classify_pid_l0_monotonicity(pid).is_monotone())
        .count() as u64;
    assert_eq!(sum.monotone_count, exact_mono);
    assert_eq!(sum.zero_test_count, 2_000 - exact_mono);
}

#[test]
fn wave49_relay_fusion_3phase_lockstep_and_petri_ping_pong() {
    // 1. 7-variable 3-phase guarded lockstep (`chc_lia_lin_3phase_guarded_D`):
    //    vars: 0=p0, 1=p1, 2=p2, 3=guard_enable, 4=relay0, 5=relay1, 6=relay2 (init 0).
    //    Each pass rotates active token through guarded relay chain and drains guard_enable via
    //    delta? Here: p0 -> r0 -> p1, p1 -> r1 -> p2, p2 -> r2 -> p0 (with direct forwardable
    //    relays r0/r1/r2 where intervening reads prevent simultaneous overwrite without double-buf,
    //    plus a directly fusible relay chain!).
    let ops_3phase = vec![
        op(&[0], &[3], &[4]), // p0 | g -> r0
        op(&[4], &[], &[5]),  // r0 -> r1 (directly fusible into op 0 -> target 5!)
        op(&[1], &[3], &[6]), // p1 | g -> r2
        op(&[5], &[], &[1]),  // r1 -> p1
        op(&[2], &[3], &[4]), // p2 | g -> r0
        op(&[6], &[], &[2]),  // r2 -> p2
        op(&[4], &[], &[0]),  // r0 -> p0
    ];
    let init_3phase = nats(&[10, 20, 30, 1, 0, 0, 0]);
    let res_3p = fuse_relays(&ops_3phase, 7, &init_3phase);
    assert!(res_3p.verified_parity);
    assert_eq!(res_3p.verified_passes, 10);
    assert_eq!(res_3p.orig_width, 7);
    // All 3 relay vars (4, 5, 6) are detected as pure intra-pass relays -> 7 vars reduced to 4!
    assert_eq!(res_3p.relay_vars, vec![4, 5, 6]);
    assert_eq!(res_3p.real_vars, vec![0, 1, 2, 3]);
    assert_eq!(res_3p.core_vars, vec![0, 1, 2, 3]);
    assert!(
        res_3p.fused_ops.len() < ops_3phase.len(),
        "direct relay forwarding must shrink op count: {} vs {}",
        res_3p.fused_ops.len(),
        ops_3phase.len()
    );
    // Independently check 25 passes of literal trace parity on real_vars!
    let (mut st_orig, mut st_fused) = (init_3phase.clone(), init_3phase.clone());
    for _ in 0..25 {
        step_ops_nat(&ops_3phase, &mut st_orig);
        step_ops_nat(&res_3p.fused_ops, &mut st_fused);
        for &v in &res_3p.real_vars {
            assert_eq!(st_orig[v], st_fused[v]);
        }
        for &r in &res_3p.cut_zero_vars {
            assert!(st_orig[r].is_zero());
        }
    }

    // 2. Lowered Petri net: `mcc_producer_consumer_pnml` (4 places + ca + t1 = 6 vars -> 4 core vars!)
    let pc_places = vec![
        ("ProdReady".into(), Nat::from_u64(100)),
        ("Buffer".into(), Nat::from_u64(5)),
        ("ConsReady".into(), Nat::from_u64(100)),
        ("Done".into(), Nat::from_u64(1)),
    ];
    let pc_tr = vec![
        PetriTransition {
            name: "Produce".into(),
            inputs: vec![("ProdReady".into(), 1)],
            outputs: vec![("Buffer".into(), 1), ("ProdReady".into(), 1)],
        },
        PetriTransition {
            name: "Consume".into(),
            inputs: vec![("Buffer".into(), 1), ("ConsReady".into(), 1)],
            outputs: vec![("Done".into(), 1), ("ConsReady".into(), 1)],
        },
    ];
    let pc = lower_petri_net_to_tipl(&pc_places, &pc_tr).unwrap();
    let pc_ops: Vec<CompactOp> = pc
        .ops
        .iter()
        .map(|(s, g, t)| CompactOp::from_slices(s, g, t))
        .collect();
    let pc_init: Vec<Nat> = pc
        .initial
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    let res_pc = fuse_relays(&pc_ops, pc.width, &pc_init);
    assert!(res_pc.verified_parity);
    assert_eq!(res_pc.verified_passes, 10);
    assert_eq!(pc.width, 6);
    assert!(
        !res_pc.relay_vars.is_empty(),
        "MCC producer-consumer must detect aux relay t1"
    );
    assert!(
        res_pc
            .ping_pong_pairs
            .iter()
            .any(|p| p.conserved_sum == "1" && p.cut_constant_a),
        "MCC producer-consumer must detect conserved ping-pong constant pair (ca, t1) == 1"
    );
    assert_eq!(
        res_pc.core_vars.len(),
        4,
        "MCC producer-consumer core_vars must reduce 6 -> 4 exact Petri places: {:?}",
        res_pc.core_vars
    );

    // 3. Lowered Petri net: `biomodels_enzymatic_dimer_sbml` (3 places + ca + t1 + t2 = 6 vars -> 3 core vars!)
    let dm_places = vec![
        ("Monomer".into(), Nat::from_u64(12)),
        ("Dimer".into(), Nat::from_u64(4)),
        ("Active".into(), Nat::from_u64(2)),
    ];
    let dm_tr = vec![
        PetriTransition {
            name: "dimerize".into(),
            inputs: vec![("Monomer".into(), 2)],
            outputs: vec![("Dimer".into(), 1)],
        },
        PetriTransition {
            name: "dissociate".into(),
            inputs: vec![("Dimer".into(), 1)],
            outputs: vec![("Monomer".into(), 2)],
        },
        PetriTransition {
            name: "activate".into(),
            inputs: vec![("Dimer".into(), 1)],
            outputs: vec![("Dimer".into(), 1), ("Active".into(), 1)],
        },
    ];
    let dm = lower_petri_net_to_tipl(&dm_places, &dm_tr).unwrap();
    let dm_ops: Vec<CompactOp> = dm
        .ops
        .iter()
        .map(|(s, g, t)| CompactOp::from_slices(s, g, t))
        .collect();
    let dm_init: Vec<Nat> = dm
        .initial
        .iter()
        .map(|s| Nat::from_decimal_str(s).unwrap())
        .collect();
    let res_dm = fuse_relays(&dm_ops, dm.width, &dm_init);
    assert!(res_dm.verified_parity);
    assert_eq!(res_dm.verified_passes, 10);
    assert_eq!(dm.width, 6);
    assert!(
        res_dm
            .ping_pong_pairs
            .iter()
            .any(|p| p.conserved_sum == "1" && p.cut_constant_a),
        "BioModels dimer must detect conserved ping-pong pair (ca, t1) == 1"
    );
    assert_eq!(
        res_dm.core_vars.len(),
        3,
        "BioModels dimer core_vars must reduce 6 -> 3 exact species: {:?}",
        res_dm.core_vars
    );
}

#[test]
fn wave49_quotient_cache_duality_detection_via_pool() {
    let mut pool = Pool::default();
    let lim = Limits::l0();

    // Build two DISTINCT canonical PIDs whose dead-at-cut semantics are 100% identical:
    // Program A: (0 -> 1); (1 -> 0)  [PureD0 identity/swap]
    // Program B: (0 -> 1); (0 -> 1); (1 -> 0)  [second (0 -> 1) is dead-at-cut because 0 == 0!]
    let row = |s: &[u32], g: &[u32], t: &[u32]| {
        Node::Ordinary(Row::new(
            SmallVec::from_slice(s),
            SmallVec::from_slice(g),
            SmallVec::from_slice(t),
        ))
    };
    let (pid_a, _) = encode(&[row(&[0], &[], &[1]), row(&[1], &[], &[0])], &lim).unwrap();
    let (pid_b, _) = encode(
        &[
            row(&[0], &[], &[1]),
            row(&[0], &[], &[1]),
            row(&[1], &[], &[0]),
        ],
        &lim,
    )
    .unwrap();
    assert_ne!(pid_a, pid_b, "PIDs must be syntactically distinct");

    let ir_a = pool.analyze(&pid_a, &lim, None).unwrap();
    let ir_b = pool.analyze(&pid_b, &lim, None).unwrap();
    let qh_a = compute_quotient_hash(&ir_a);
    let qh_b = compute_quotient_hash(&ir_b);
    assert_eq!(
        qh_a, qh_b,
        "Semantically dual PIDs must share exact quotient_hash"
    );

    // Also build a third distinct L0 delta duality pair (with a dead trailing delta op):
    let (pid_c, _) = encode(
        &[
            row(&[0, 1], &[], &[2]),
            row(&[2], &[], &[1]),
            row(&[0], &[], &[]),
        ],
        &lim,
    )
    .unwrap();
    let (pid_d, _) = encode(
        &[
            row(&[0, 1], &[], &[2]),
            row(&[2], &[], &[1]),
            row(&[0], &[], &[]),
            row(&[0, 1], &[], &[2]), // dead at cut because 0 was unconditionally zeroed!
        ],
        &lim,
    )
    .unwrap();
    assert_ne!(pid_c, pid_d);
    let ir_c = pool.analyze(&pid_c, &lim, None).unwrap();
    let ir_d = pool.analyze(&pid_d, &lim, None).unwrap();
    let qh_c = compute_quotient_hash(&ir_c);
    let qh_d = compute_quotient_hash(&ir_d);
    assert_eq!(qh_c, qh_d);
    assert_ne!(qh_a, qh_c);

    // Record into Pool's QuotientCache and verify automatic cross-PID duality detection!
    let r1 = pool.quotient_cache_mut().record_or_lookup(
        qh_a,
        0,
        pid_a.to_decimal_string(),
        "PureD0Unguarded",
        Some(true),
    );
    assert!(matches!(r1, QuotientLookupResult::Miss(_)));

    let r2 = pool.quotient_cache_mut().record_or_lookup(
        qh_b,
        0,
        pid_b.to_decimal_string(),
        "PureD0Unguarded",
        None,
    );
    match r2 {
        QuotientLookupResult::Hit { entry, new_duality } => {
            assert!(new_duality, "second distinct PID must trigger new_duality");
            assert_eq!(entry.canonical_pid, pid_a.to_decimal_string());
            assert_eq!(entry.never_proved, Some(true));
            assert_eq!(entry.hit_count, 1);
            assert_eq!(entry.collided_pids, vec![pid_b.to_decimal_string()]);
        }
        QuotientLookupResult::Miss(_) => panic!("expected QuotientCache hit"),
    }

    let _ = pool.quotient_cache_mut().record_or_lookup(
        qh_c,
        0,
        pid_c.to_decimal_string(),
        "ResourceLoopDeltaClosed",
        Some(false),
    );
    let r4 = pool.quotient_cache_mut().record_or_lookup(
        qh_d,
        0,
        pid_d.to_decimal_string(),
        "ResourceLoopDeltaClosed",
        Some(false),
    );
    assert!(matches!(
        r4,
        QuotientLookupResult::Hit {
            new_duality: true,
            ..
        }
    ));

    let stats = pool.quotient_cache().stats();
    assert_eq!(stats.entries, 2);
    assert_eq!(stats.misses, 2);
    assert_eq!(stats.hits, 2);
    assert_eq!(stats.dualities_detected, 2);

    let duals = pool.quotient_cache().dualities();
    assert_eq!(duals.len(), 2);
    assert!(duals
        .iter()
        .any(|d| d.canonical_pid == pid_a.to_decimal_string()
            && d.dual_pid == pid_b.to_decimal_string()));
    assert!(duals
        .iter()
        .any(|d| d.canonical_pid == pid_c.to_decimal_string()
            && d.dual_pid == pid_d.to_decimal_string()));
}

#[test]
fn wave49_macro_step_minsky_100k_and_zero_test_bouncer_parity() {
    // 1. Minsky counter-drain loop: drain r0 = 100_000 into r1 in ONE exact O(1) macro-step!
    let prog = [
        MinskyInstr::JzDec {
            reg: 0,
            next_nz: 1,
            next_z: 2,
        },
        MinskyInstr::Inc { reg: 1, next: 0 },
        MinskyInstr::Halt,
    ];
    let mach = compile_minsky_to_l0(2, &prog).unwrap();
    assert_eq!(
        classify_ops_monotonicity(&mach.ops, mach.width),
        MonotonicityClass::ZeroTestCapable
    );

    let init_100k = mach
        .initial_state(&[Nat::from_u64(100_000), Nat::ZERO])
        .unwrap();
    let accel = detect_macro_step(&mach.ops, mach.width, &init_100k, 8)
        .expect("must detect exact period-2 Minsky counter-drain loop");
    assert_eq!(accel.period, 2);
    assert_eq!(accel.drain_var, mach.reg_vars[0]);
    assert_eq!(accel.drain_rate, Nat::ONE);
    assert_eq!(accel.exit_threshold, Nat::ZERO);
    assert_eq!(accel.max_blocks, Nat::from_u64(100_000));
    assert_eq!(accel.total_steps, Nat::from_u64(200_000));

    let res_100k = macro_step_eval(
        &mach.ops,
        mach.width,
        &init_100k,
        &Nat::from_u64(200_005),
        None,
    );
    assert_eq!(
        res_100k.macro_jumps, 1,
        "c = 100_000 Minsky loop must drain in EXACTLY 1 macro-step jump!"
    );
    assert_eq!(res_100k.macro_steps_skipped, Nat::from_u64(200_000));
    assert!(mach.is_halted(&res_100k.state));
    assert_eq!(
        mach.extract_regs(&res_100k.state),
        vec![Nat::ZERO, Nat::from_u64(100_000)]
    );

    // Exact stop_var parity on c = 100_000: r0 hits 0 on step 199_999 (the 100,000th JzDec)!
    let res_stop = macro_step_eval(
        &mach.ops,
        mach.width,
        &init_100k,
        &Nat::from_u64(250_000),
        Some(mach.reg_vars[0]),
    );
    assert!(res_stop.hit_stop_var);
    assert_eq!(res_stop.steps, Nat::from_u64(199_999));
    assert_eq!(res_stop.macro_jumps, 1);

    // Bit-for-bit literal oracle parity on c = 500 across 1,005 steps!
    let init_500 = mach
        .initial_state(&[Nat::from_u64(500), Nat::from_u64(7)])
        .unwrap();
    let mut oracle = init_500.clone();
    for _ in 0..1_005 {
        step_ops_nat(&mach.ops, &mut oracle);
    }
    let fast_500 = macro_step_eval(
        &mach.ops,
        mach.width,
        &init_500,
        &Nat::from_u64(1_005),
        None,
    );
    assert_eq!(fast_500.state, oracle);
    assert_eq!(fast_500.macro_jumps, 1);

    // 2. ZeroTestCapable bouncer parity: PID 7_354_741 on halting negative control [18, 2, 2, 2]
    //    (halts at x0 == 0 on step 17,187 after multiple linear sweep epochs!).
    let (ops_735, w_735) = decode_l0_ops(7_354_741);
    let init_735 = nats(&[18, 2, 2, 2]);
    let fast_bouncer = macro_step_eval(&ops_735, w_735, &init_735, &Nat::from_u64(20_000), Some(0));
    assert!(
        fast_bouncer.macro_jumps > 0,
        "PID 7354741 bouncer must trigger MacroStep jumps across linear sweeps"
    );
    assert!(fast_bouncer.hit_stop_var);
    assert_eq!(fast_bouncer.steps, Nat::from_u64(17_187));

    let mut lit_bouncer = init_735;
    let mut lit_stop = None;
    for step in 1..=17_200u64 {
        step_ops_nat(&ops_735, &mut lit_bouncer);
        if lit_bouncer[0].is_zero() {
            lit_stop = Some(step);
            break;
        }
    }
    assert_eq!(lit_stop, Some(17_187));
    assert_eq!(fast_bouncer.state, lit_bouncer);
}

#[test]
fn wave49_28bit_four_stage_funnel_screen() {
    let start_28b = 1u64 << 27; // 134,217,728 (28-bit PIDs!)
    let count = 4_000u64;
    let rep = run_funnel_screen(start_28b, count);

    assert_eq!(rep.start, start_28b);
    assert_eq!(rep.count, count);
    assert_eq!(
        rep.stage1_monotone_fast + rep.stage1_zero_test,
        count,
        "Stage 1 must partition all 28-bit PIDs into MonotoneSubTuring vs ZeroTestCapable"
    );
    assert_eq!(
        rep.stage2_topology_closed + rep.stage2_frontier_survivors,
        rep.stage1_zero_test,
        "Stage 2 must partition all ZeroTestCapable PIDs into closed vs frontier"
    );
    assert!(rep.stage1_monotone_fast > 0);
    assert!(rep.stage1_zero_test > 0);
    assert_eq!(
        rep.stage2_frontier_survivors as usize,
        rep.frontier_pids.len()
    );
    assert_eq!(
        rep.stage3_unique_quotients + (rep.stage3_cache_hits as usize),
        rep.frontier_pids.len()
    );

    // Cross-check Stage 1 & Stage 2 exact parity against run_l0_simd_census!
    let simd = run_l0_simd_census(start_28b, count, Some(2), true);
    assert_eq!(rep.stage1_monotone_fast, simd.monotone_count);
    assert_eq!(rep.stage1_zero_test, simd.zero_test_count);
    let mut simd_frontier = simd.frontier_pids.clone();
    simd_frontier.sort_unstable();
    assert_eq!(rep.frontier_pids, simd_frontier);
}
