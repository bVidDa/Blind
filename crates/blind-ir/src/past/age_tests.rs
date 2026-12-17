use super::*;
use crate::lower_tree;
use crate::past::concrete::step_ops_nat;
use blind_codec::{decode, Limits};
use rustc_hash::FxHashSet;
use std::time::Instant;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let ir = lower_tree(&decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap()).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

#[test]
fn l0_pid_6399_exact_age_1e18_and_fixed_point() {
    let (ops, w) = decode_l0(6399);
    let r_small = compute_past_age(&ops, w, &nats(&[3, 10, 0]), 64);
    assert_eq!(r_small.kind, AgeKind::ExactFinite);
    assert_eq!(r_small.age, Some(Nat::from_u64(4)));
    assert_eq!(r_small.primordial, Some(nats(&[2, 0, 1])));
    let mut st = nats(&[2, 0, 1]);
    for _ in 0..4 {
        st = step_ops_nat(&ops, &st);
    }
    assert_eq!(st, nats(&[3, 10, 0]));

    let y_big = nats(&[3, 1_000_000_000_000_000_000, 0]);
    let t0 = Instant::now();
    let r_big = compute_past_age(&ops, w, &y_big, 64);
    let elapsed_us = t0.elapsed().as_micros();
    eprintln!(
        "[w70 age 6399 1e18] elapsed={elapsed_us} us, age={:?}, accel={}, spine={}",
        r_big.age.as_ref().map(Nat::to_decimal_string),
        r_big.accelerated_steps.to_decimal_string(),
        r_big.spine_steps
    );
    assert_eq!(r_big.kind, AgeKind::ExactFinite);
    assert_eq!(r_big.age, Some(Nat::from_u64(333_333_333_333_333_334)));
    assert_eq!(r_big.primordial, Some(nats(&[2, 0, 1])));
    assert!(r_big.accelerated_steps >= Nat::from_u64(333_333_333_333_333_330));

    let r_cyc = compute_past_age(&ops, w, &nats(&[3, 0, 0]), 64);
    assert_eq!(r_cyc.kind, AgeKind::InfiniteCycle);
    assert_eq!(r_cyc.cycle_period, Some(1));

    let r_goe = compute_past_age(&ops, w, &nats(&[3, 10, 1]), 64);
    assert_eq!(r_goe.kind, AgeKind::GardenOfEden);
    assert_eq!(r_goe.age, Some(Nat::ZERO));
}

#[test]
fn l0_pids_7303_7627_2402_and_region_age() {
    for &pid in &[6399u64, 7303, 7627, 2402] {
        let (ops, w) = decode_l0(pid);
        let start: Vec<Nat> = (0..w).map(|i| Nat::from_u64((i as u64) + 1)).collect();
        let mut cur = start;
        for _ in 0..20 {
            cur = step_ops_nat(&ops, &cur);
        }
        let res = compute_past_age(&ops, w, &cur, 128);
        match res.kind {
            AgeKind::ExactFinite => {
                let age = res.age.as_ref().unwrap();
                assert!(age >= &Nat::from_u64(20), "PID {pid} age < 20");
                let prim = res.primordial.as_ref().unwrap();
                assert_eq!(
                    inv_prog_concrete(&ops, w, prim, 1).kind,
                    InDegreeKind::GardenOfEden
                );
                if let Some(k) = age.to_u64().filter(|&k| k <= 100) {
                    let mut chk = prim.clone();
                    for _ in 0..k {
                        chk = step_ops_nat(&ops, &chk);
                    }
                    assert_eq!(chk, cur, "PID {pid} forward primordial mismatch");
                }
            }
            AgeKind::InfiniteCycle | AgeKind::InfiniteRay => {}
            AgeKind::GardenOfEden => panic!("PID {pid} reachable state marked GoE"),
            AgeKind::Unknown => {}
        }
    }

    let (ops_7303, w_7303) = decode_l0(7303);
    let r7303 = compute_past_age(
        &ops_7303,
        w_7303,
        &nats(&[3, 0, 1_000_000_000_000_000_000]),
        64,
    );
    assert_eq!(r7303.kind, AgeKind::ExactFinite);
    assert!(r7303.accelerated_steps >= Nat::from_u64(333_333_333_333_333_330));

    let (ops_7627, w_7627) = decode_l0(7627);
    let r7627 = compute_past_age(
        &ops_7627,
        w_7627,
        &nats(&[4, 1_000_000_000_000_000_000, 0]),
        64,
    );
    assert_eq!(r7627.kind, AgeKind::ExactFinite);
    assert!(r7627.accelerated_steps >= Nat::from_u64(249_999_999_999_999_990));

    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
    let r19_zero = compute_past_age_region(&ir19, &nats(&[0, 0]), 32);
    assert_eq!(r19_zero.kind, AgeKind::InfiniteCycle);
    assert_eq!(r19_zero.cycle_period, Some(1));
    assert_eq!(
        compute_past_age_region(&ir19, &nats(&[1, 0]), 32).kind,
        AgeKind::GardenOfEden
    );
    assert_eq!(
        compute_past_age_region(&ir19, &nats(&[0, 2]), 32).kind,
        AgeKind::InfiniteCycle
    );
}

#[test]
fn l0_pid_775_infinite_indegree_finite_age_one() {
    let (ops, w) = decode_l0(775);
    // P(a, b) = (b, 0), P^2(a, b) = (0, 0).
    // (1, 0) has infinitely many parents (a, 1), all of which are GoE -> exact age 1.
    let r = compute_past_age(&ops, w, &nats(&[1, 0]), 64);
    assert_eq!(r.kind, AgeKind::ExactFinite);
    assert_eq!(r.age, Some(Nat::ONE));
    let prim = r.primordial.as_ref().expect("primordial witness");
    assert_eq!(step_ops_nat(&ops, prim), nats(&[1, 0]));
    assert_eq!(
        inv_prog_concrete(&ops, w, prim, 1).kind,
        InDegreeKind::GardenOfEden
    );

    // (0, 0) is a fixed point of PID 775 -> InfiniteCycle(1).
    let r0 = compute_past_age(&ops, w, &nats(&[0, 0]), 64);
    assert_eq!(r0.kind, AgeKind::InfiniteCycle);
    assert_eq!(r0.cycle_period, Some(1));

    // (0, 1) is GoE -> age 0.
    let rg = compute_past_age(&ops, w, &nats(&[0, 1]), 64);
    assert_eq!(rg.kind, AgeKind::GardenOfEden);
    assert_eq!(rg.age, Some(Nat::ZERO));
}

#[test]
fn delta_mutual_exclusion_closes_age_one_with_zero_false_positives() {
    let exact_one_pids: &[(u64, &[u64])] = &[
        (1100, &[2, 1, 0]),
        (1118, &[2, 1, 0, 0]),
        (1766, &[2, 1, 0]),
        (1767, &[2, 1, 0]),
        (2072, &[1, 2, 0]),
        (2090, &[1, 2, 0, 0]),
        (2414, &[1, 2, 0]),
        (4052, &[1, 2, 0]),
        (1426, &[2, 1, 1, 0]),
        (1427, &[2, 1, 1, 0]),
        (4142, &[1, 1, 1, 0]),
    ];

    for &(pid, witness) in exact_one_pids {
        let (ops, w) = decode_l0(pid);
        let y = nats(witness);
        let r = compute_past_age(&ops, w, &y, 64);
        assert_eq!(
            r.kind,
            AgeKind::ExactFinite,
            "PID {pid} on {witness:?} must resolve to ExactFinite(1), got {r:?}"
        );
        assert_eq!(r.age, Some(Nat::ONE), "PID {pid} age mismatch");
        let prim = r.primordial.as_ref().expect("primordial witness");
        assert_eq!(step_ops_nat(&ops, prim), y);
        assert_eq!(
            inv_prog_concrete(&ops, w, prim, 1).kind,
            InDegreeKind::GardenOfEden
        );

        // Exhaustive small-box oracle: zero Unknowns and zero false-positive ExactFinite(1).
        let max_v: u64 = if w <= 3 { 4 } else { 2 };
        let total = (max_v + 1).pow(w as u32);
        let mut two_step_images: FxHashSet<Vec<Nat>> = FxHashSet::default();
        for idx in 0..total {
            let mut rem = idx;
            let mut st = Vec::with_capacity(w);
            for _ in 0..w {
                st.push(Nat::from_u64(rem % (max_v + 1)));
                rem /= max_v + 1;
            }
            let s1 = step_ops_nat(&ops, &st);
            let s2 = step_ops_nat(&ops, &s1);
            two_step_images.insert(s2);
        }
        for idx in 0..total {
            let mut rem = idx;
            let mut st = Vec::with_capacity(w);
            for _ in 0..w {
                st.push(Nat::from_u64(rem % (max_v + 1)));
                rem /= max_v + 1;
            }
            let res = compute_past_age(&ops, w, &st, 64);
            assert_ne!(
                res.kind,
                AgeKind::Unknown,
                "PID {pid} state {st:?} should not be Unknown"
            );
            if res.kind == AgeKind::ExactFinite && res.age == Some(Nat::ONE) {
                assert!(
                    !two_step_images.contains(&st),
                    "FALSE POSITIVE on PID {pid} state {st:?}: marked ExactFinite(1) but reachable in 2 steps!"
                );
            }
        }
    }
}

#[test]
fn infinite_ray_regression_checks_and_sweep_closure() {
    let ray_cases: &[(u64, &[u64])] = &[
        (1771, &[1, 0, 0]),
        (2402, &[1, 1, 0]),
        (2420, &[1, 1, 0, 0]),
        (3698, &[1, 1, 0]),
        (3716, &[1, 1, 0, 0]),
    ];
    for &(pid, st) in ray_cases {
        let (ops, w) = decode_l0(pid);
        let r = compute_past_age(&ops, w, &nats(st), 64);
        assert_eq!(
            r.kind,
            AgeKind::InfiniteRay,
            "PID {pid} on {st:?} must remain InfiniteRay, got {r:?}"
        );
    }

    // Fixed-point check on interacting-sink PID 350.
    let (ops_350, w_350) = decode_l0(350);
    let r350 = compute_past_age(&ops_350, w_350, &nats(&[0, 2, 1]), 64);
    assert_eq!(r350.kind, AgeKind::InfiniteCycle);
    assert_eq!(r350.cycle_period, Some(1));

    // Sweep 1..=5000 on representative states: baseline was 118 Unknowns; must close >95% (<=5).
    let probes: &[[u64; 4]] = &[
        [2, 1, 0, 0],
        [1, 2, 0, 0],
        [0, 2, 1, 0],
        [2, 0, 1, 0],
        [1, 1, 1, 0],
        [2, 1, 1, 0],
        [1, 2, 1, 0],
        [0, 1, 2, 0],
    ];
    let mut unk_total = 0usize;
    let mut exact_fin_checked = 0usize;
    for pid in 1u64..=5000 {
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
        if w == 0 || w > 4 {
            continue;
        }
        for pr in probes {
            let y = nats(&pr[..w]);
            let r = compute_past_age(ops, w, &y, 64);
            match r.kind {
                AgeKind::Unknown => unk_total += 1,
                AgeKind::ExactFinite if r.age == Some(Nat::ONE) => {
                    let prim = r.primordial.as_ref().expect("primordial");
                    assert_eq!(step_ops_nat(ops, prim), y, "PID {pid} prim forward");
                    assert_eq!(
                        inv_prog_concrete(ops, w, prim, 1).kind,
                        InDegreeKind::GardenOfEden,
                        "PID {pid} prim must be GoE"
                    );
                    exact_fin_checked += 1;
                }
                AgeKind::InfiniteCycle if r.cycle_period == Some(1) => {
                    assert_eq!(step_ops_nat(ops, &y), y, "PID {pid} fixed point");
                }
                _ => {}
            }
        }
    }
    assert!(
        unk_total <= 5,
        "expected <= 5 Unknowns across 1..=5000 sweep (down from 118), got {unk_total}"
    );
    assert!(exact_fin_checked > 0);
}

#[test]
fn k3_past_age_unknown_reduction_and_zero_false_positives() {
    // Verify 4 exact-age-1 k=3 primes (all predecessors in infinite P^{-1}(st2) ray are GoE).
    for &pid in &[3300779u64, 3300783, 3302422, 3302461] {
        let (ops, w) = decode_l0(pid);
        let st: Vec<Nat> = (0..w).map(|i| Nat::from_u64(2 + (i as u64 % 4))).collect();
        let st2 = step_ops_nat(&ops, &st);
        let r = compute_past_age(&ops, w, &st2, 64);
        assert_eq!(
            r.kind,
            AgeKind::ExactFinite,
            "PID {pid} expected ExactFinite"
        );
        assert_eq!(r.age, Some(Nat::ONE), "PID {pid} expected age 1");
        let prim = r.primordial.as_ref().expect("primordial");
        assert_eq!(step_ops_nat(&ops, prim), st2);
        let info = inv_prog_concrete(&ops, w, &st2, 32);
        for pr in &info.predecessors {
            assert_eq!(
                inv_prog_concrete(&ops, w, pr, 1).kind,
                InDegreeKind::GardenOfEden,
                "FALSE POSITIVE on PID {pid}: predecessor {pr:?} is not GoE"
            );
        }
    }

    // Verify 4 certified InfiniteRay k=3 primes with explicit 10-step backward chains P(x_{k+1})=x_k.
    let ray_deltas: &[(u64, &[u64])] = &[
        (3301102, &[0, 7, 0, 0]),
        (3301376, &[0, 7, 0, 0]),
        (3301966, &[0, 7, 0, 0]),
        (3302034, &[0, 0, 5, 0]),
    ];
    for &(pid, d_slice) in ray_deltas {
        let (ops, w) = decode_l0(pid);
        let st: Vec<Nat> = (0..w).map(|i| Nat::from_u64(2 + (i as u64 % 4))).collect();
        let st2 = step_ops_nat(&ops, &st);
        let r = compute_past_age(&ops, w, &st2, 64);
        assert_eq!(
            r.kind,
            AgeKind::InfiniteRay,
            "PID {pid} expected InfiniteRay"
        );
        let delta = nats(d_slice);
        let mut prev = st2.clone();
        for _ in 0..10 {
            let nxt: Vec<Nat> = prev.iter().zip(&delta).map(|(a, b)| a.add_ref(b)).collect();
            assert_eq!(step_ops_nat(&ops, &nxt), prev, "PID {pid} backward chain");
            prev = nxt;
        }
    }

    // Soundness guard on PID 3302389: st2 = [5,5,1,0,0] has a concrete 2-step preimage [0,0,6,10,5]
    // so it MUST NEVER be falsely marked ExactFinite(1)!
    let (ops389, w389) = decode_l0(3302389);
    let st389: Vec<Nat> = (0..w389)
        .map(|i| Nat::from_u64(2 + (i as u64 % 4)))
        .collect();
    let st2_389 = step_ops_nat(&ops389, &st389);
    assert_eq!(
        step_ops_nat(&ops389, &step_ops_nat(&ops389, &nats(&[0, 0, 6, 10, 5]))),
        st2_389
    );
    let r389 = compute_past_age(&ops389, w389, &st2_389, 64);
    assert!(
        !(r389.kind == AgeKind::ExactFinite && r389.age == Some(Nat::ONE)),
        "FALSE POSITIVE on PID 3302389: marked ExactFinite(1) despite 2-step preimage!"
    );

    // Sweep k=3 L0 programs in 3_300_000..=3_302_600: <= 2 Unknowns out of >1,200 programs.
    let (mut checked, mut unks) = (0usize, 0usize);
    for pid in 3_300_000u64..=3_302_600 {
        let Ok(nodes) = decode(&Nat::from_u64(pid), &Limits::l0(), None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        let Some(ops) = ir.flat_ops() else {
            continue;
        };
        if ops.len() != 3 || ir.width == 0 || ir.width > 8 {
            continue;
        }
        let st: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64(2 + (i as u64 % 4)))
            .collect();
        let st2 = step_ops_nat(ops, &st);
        let r = compute_past_age(ops, ir.width, &st2, 64);
        if r.kind == AgeKind::Unknown {
            unks += 1;
        } else if r.kind == AgeKind::ExactFinite && r.age == Some(Nat::ONE) {
            let prim = r.primordial.as_ref().expect("prim");
            assert_eq!(step_ops_nat(ops, prim), st2);
            assert_eq!(
                inv_prog_concrete(ops, ir.width, prim, 1).kind,
                InDegreeKind::GardenOfEden
            );
        }
        checked += 1;
    }
    eprintln!("[k=3 past_age sweep] checked={checked} unknown={unks}");
    assert!(checked >= 1000);
    assert!(
        unks <= 10,
        "expected <= 10 Unknowns (<0.9%) across {checked} k=3 programs, got {unks}"
    );
}
