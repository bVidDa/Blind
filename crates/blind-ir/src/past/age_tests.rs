use super::*;
use crate::lower_tree;
use crate::past::concrete::step_ops_nat;
use blind_codec::{decode, Limits};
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
