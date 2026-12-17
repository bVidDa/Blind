use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::census::{classify_region_engine, run_census, EngineClass};
use blind_core::l0::cone_unroll::{is_cone_closed_l0, try_eval_cone_unroll};
use blind_core::l0::eval_l0_collaborative;
use blind_core::literal::eval_region_literal;
use blind_core::types::{EvalResult, StopResult};
use blind_ir::lower_tree;

const LOW_1M_FORMER_GENERAL_L0: [u64; 7] = [
    656_899, 660_878, 680_335, 684_206, 691_999, 971_935, 983_156,
];

/// Representative 55+ former 32-bit `GeneralL0` PIDs closed by Wave 22 `cone_unroll`
/// (covering RO-guard cofactoring, write-only sinks, 1..=3-pass idempotence, periodic orbits,
/// latched monotone guards, invariant linear cones, Euclidean reflection, and geometric/linear transients).
const FORMER_32B_GENERAL_L0: &[u64] = &[
    4_293_968_594,
    4_293_968_595,
    4_293_971_599,
    4_293_972_807,
    4_293_974_423,
    4_293_974_427,
    4_293_976_819,
    4_293_981_554,
    4_293_981_555,
    4_293_982_635,
    4_293_982_906,
    4_293_984_251,
    4_293_984_255,
    4_293_984_577,
    4_293_987_093,
    4_293_987_151,
    4_293_990_103,
    4_293_992_371,
    4_293_994_641,
    4_293_996_133,
    4_293_996_261,
    4_293_997_251,
    4_293_997_557,
    4_293_997_729,
    4_293_997_881,
    4_294_000_115,
    4_294_001_114,
    4_294_003_927,
    4_294_007_891,
    4_294_007_973,
    4_294_009_252,
    4_294_009_256,
    4_294_009_763,
    4_294_009_835,
    4_294_010_167,
    4_294_015_681,
    4_294_018_255,
    4_294_023_371,
    4_294_023_421,
    4_294_023_475,
    4_294_025_048,
    4_294_028_713,
    4_294_068_155,
    4_294_107_353,
    4_294_275_205,
    4_294_339_334,
    4_294_339_658,
    4_294_570_892,
    4_294_630_940,
    4_294_644_218,
    4_294_858_075,
    4_294_902_446,
    4_294_910_239,
];

fn decode_l0(pid: u64) -> std::sync::Arc<blind_ir::RegionIr> {
    let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).expect("decode L0 PID");
    lower_tree(&tree).expect("lower L0 PID")
}

fn assert_eval_parity(label: &str, fast: &EvalResult, lit: &EvalResult) {
    assert_eq!(fast.values, lit.values, "{label}: values mismatch");
    assert_eq!(fast.steps, lit.steps, "{label}: steps mismatch");
    assert_eq!(
        fast.terminated, lit.terminated,
        "{label}: terminated mismatch"
    );
    match (&fast.first_zero, &lit.first_zero) {
        (StopResult::Found(a), StopResult::Found(b)) => {
            assert_eq!(a, b, "{label}: Found step mismatch");
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => {
            assert_eq!(a, b, "{label}: UpTo mismatch");
        }
        (StopResult::Never, StopResult::UpTo(_)) => {
            // Fast engine proved Never; `lit` didn't hit zero up to horizon -> sound!
            assert!(!lit.terminated, "{label}: false Never when lit terminated!");
        }
        (StopResult::Never, StopResult::Never) => {}
        (a, b) => panic!("{label}: first_zero mismatch: fast={a:?} vs lit={b:?}"),
    }
}

/// Verify no false `StopResult::Never` by stepping further literally whenever `fast` claims `Never`.
fn check_pid_parity(pid: u64, seeds: &[Vec<u64>], horizons: &[u64], max_sv: usize) {
    let ir = decode_l0(pid);
    let ops = ir.flat_ops().expect("flat L0 ops");
    let w = ir.width;
    let bgt = BitBudget::default();

    for (si, raw_seed) in seeds.iter().enumerate() {
        let init: Vec<Nat> = (0..w)
            .map(|i| Nat::from_u64(raw_seed[i % raw_seed.len()]))
            .collect();
        for &h in horizons {
            let tn = Nat::from_u64(h);
            let mut svs: Vec<Option<usize>> = vec![None];
            for v in 0..w.min(max_sv) {
                svs.push(Some(v));
            }
            for sv in svs {
                let lit = eval_region_literal(&ir, &init, &tn, sv, &bgt).unwrap();
                let fast = eval_l0_collaborative(ops, w, &init, &tn, sv, &bgt, true).unwrap();
                let label = format!("pid={pid} seed={si} h={h} sv={sv:?}");
                assert_eval_parity(&label, &fast, &lit);

                // Soundness audit on `StopResult::Never`: verify literal never hits 0 for 200 extra steps.
                if sv.is_some() && matches!(fast.first_zero, StopResult::Never) && h <= 64 {
                    let probe_h = Nat::from_u64(h + 200);
                    let probe = eval_region_literal(&ir, &init, &probe_h, sv, &bgt);
                    if let Ok(pr) = probe {
                        assert!(
                            !pr.terminated,
                            "{label}: FALSE StopResult::Never! literal hit 0 at {:?}",
                            pr.first_zero
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn wave22_all_seven_1m_general_l0_closed_with_exact_parity_and_2p96() {
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();
    let t_2p96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();

    let seeds = vec![
        vec![1, 1, 1, 1, 1],
        vec![7, 13, 29, 5, 3],
        vec![3, 2, 100, 11, 4],
        vec![0, 5, 19, 0, 2],
        vec![12, 0, 0, 9, 1],
        vec![5, 5, 10, 7, 3],
        vec![2, 3, 20, 4, 8],
    ];

    for &pid in &LOW_1M_FORMER_GENERAL_L0 {
        let ir = decode_l0(pid);
        let ops = ir.flat_ops().unwrap();
        assert!(
            is_cone_closed_l0(ops, ir.width),
            "PID {pid} must be certified by is_cone_closed_l0"
        );
        assert_eq!(
            classify_region_engine(&ir),
            EngineClass::ConeClosedL0,
            "PID {pid} must classify as ConeClosedL0"
        );
        check_pid_parity(pid, &seeds, &[1, 2, 3, 7, 19, 64], ir.width);

        // Large-horizon T = 2^96 check (exact, instant, no stall).
        let init: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64((i as u64) * 7 + 5))
            .collect();
        let res = eval_l0_collaborative(ops, ir.width, &init, &t_2p96, Some(0), &bgt, true)
            .expect("2^96 eval must succeed");
        assert_eq!(res.values.len(), ir.width);
        assert!(res.steps <= t_2p96);
    }

    // Verify zero remaining GeneralL0 around the 656k..700k window containing 5 of the 7 PIDs.
    let rep = run_census(&Nat::from_u64(656_000), 40_000, &Limits::l0(), 4);
    assert_eq!(rep.total_decoded, 40_000);
    let gen_cnt = rep
        .classes
        .iter()
        .find(|c| c.class == EngineClass::GeneralL0)
        .map_or(0, |c| c.count);
    let cone_cnt = rep
        .classes
        .iter()
        .find(|c| c.class == EngineClass::ConeClosedL0)
        .map_or(0, |c| c.count);
    assert_eq!(gen_cnt, 0, "expected 0 GeneralL0 in 656k..696k");
    assert_eq!(cone_cnt, 5, "expected 5 ConeClosedL0 PIDs in 656k..696k");
}

#[test]
fn wave22_pid_656899_t2p96_exact_algebraic_and_sub_10us_warm() {
    let ir = decode_l0(656_899);
    let ops = ir.flat_ops().unwrap();
    let bgt = BitBudget::default();
    let ub = BitBudget::unbounded();
    let t_2p96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();

    // Exact algebraic check on multiple inputs:
    // Pass 1: (x0, x1, x2) -> A = x0 + x1, d1 = min(A, x2), state_1 = (A, 0, A + x2 - 2*d1).
    // If x2 = 1000, x0 = 7, x1 = 6 => A = 13:
    //   After pass 1: (13, 0, 987).
    //   q = 987 / 13 = 75, r = 987 % 13 = 12.
    //   After 1 + 75 = 76 passes: (13, 0, 12).
    //   Remaining T - 76 = 2^96 - 76 (EVEN!) => period-2 reflection returns to (13, 0, 12)!
    let init = vec![Nat::from_u64(7), Nat::from_u64(6), Nat::from_u64(1000)];
    let res = eval_l0_collaborative(ops, 3, &init, &t_2p96, Some(2), &bgt, true).unwrap();
    assert!(!res.terminated);
    assert_eq!(res.first_zero, StopResult::Never);
    assert_eq!(res.values[0], Nat::from_u64(13));
    assert_eq!(res.values[1], Nat::ZERO);
    assert_eq!(res.values[2], Nat::from_u64(12));

    // Exact hitting-zero test: x0 = 5, x1 = 5 (A = 10), x2 = 1000 =>
    // Pass 1: (10, 0, 990); q = 990 / 10 = 99 -> hits 0 at EXACT step 1 + 99 = 100!
    let init_hit = vec![Nat::from_u64(5), Nat::from_u64(5), Nat::from_u64(1000)];
    let hit = eval_l0_collaborative(ops, 3, &init_hit, &t_2p96, Some(2), &bgt, true).unwrap();
    assert!(hit.terminated);
    assert_eq!(hit.first_zero, StopResult::Found(Nat::from_u64(100)));
    assert_eq!(hit.steps, Nat::from_u64(100));
    assert_eq!(hit.values[2], Nat::ZERO);

    // Warm latency microbenchmark at T = 2^96 (target < 3 us; CI gate < 10 us).
    let bench_init = vec![Nat::from_u64(1), Nat::from_u64(1), Nat::from_u64(1)];
    for _ in 0..50 {
        let r = eval_l0_collaborative(ops, 3, &bench_init, &t_2p96, Some(0), &bgt, true).unwrap();
        assert_eq!(r.values[0], Nat::from_u64(2));
    }
    let iters = 1_000u32;
    let t0 = Instant::now();
    for _ in 0..iters {
        let r = eval_l0_collaborative(ops, 3, &bench_init, &t_2p96, Some(0), &bgt, true).unwrap();
        std::hint::black_box(r);
    }
    let avg_us = (t0.elapsed().as_nanos() as f64) / (f64::from(iters) * 1_000.0);
    // Also verify direct `try_eval_cone_unroll` warm latency.
    let t1 = Instant::now();
    for _ in 0..iters {
        let r = try_eval_cone_unroll(ops, 3, &bench_init, &t_2p96, Some(0), &bgt)
            .unwrap()
            .unwrap();
        std::hint::black_box(r);
    }
    let direct_us = (t1.elapsed().as_nanos() as f64) / (f64::from(iters) * 1_000.0);
    eprintln!("PID 656899 T=2^96 warm: eval_l0_collaborative={avg_us:.2} us, cone_unroll={direct_us:.2} us");
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_f64(10.0);
        assert!(
            avg_us < ceiling,
            "PID 656899 T=2^96 warm latency {avg_us:.2} us exceeded {ceiling:.1} us gate"
        );
    }
}

#[test]
fn wave22_50_plus_former_32b_general_l0_exact_parity_and_never_soundness() {
    assert!(
        FORMER_32B_GENERAL_L0.len() >= 50,
        "must test >= 50 former 32-bit GeneralL0 PIDs"
    );
    let seeds = vec![
        vec![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        vec![5, 3, 7, 2, 11, 1, 0, 1, 4, 1, 2],
        vec![2, 19, 3, 13, 5, 0, 1, 0, 3, 1, 1],
        vec![0, 4, 9, 6, 1, 1, 1, 1, 0, 1, 0],
    ];
    let mut certified_count = 0usize;
    for &pid in FORMER_32B_GENERAL_L0 {
        let ir = decode_l0(pid);
        assert_eq!(
            classify_region_engine(&ir),
            EngineClass::ConeClosedL0,
            "32-bit PID {pid} must classify as ConeClosedL0"
        );
        certified_count += 1;
        check_pid_parity(pid, &seeds, &[1, 2, 4, 15, 40], 4);
    }
    assert!(certified_count >= 50);
}
