//! Wave 4 (`axioms-census`) integration & adversarial soundness tests for Blind v2.8.0:
//! 1. Stride-64 (`MAX_STRIDE_PERIOD = 64`), miss latency, and `O(1)` eval on `PID 70,641,659`.
//! 2. `PassPolyhedron` 1-2 step pullback closing sole 200M `open_prime` (`PID 4,251,325,982`).
//! 3. Axiom 19 `PisanoDoublingOrbit` + independent verifier + standalone Lean 4 exporter +
//!    500-program halting adversarial soundness suite (incl. `PID 78,762,399`).
//! 4. Fast 64-bit census screening (`hunt_frontier_batch` & `hunt_frontier_batch_filtered`).

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    emit_lean4_pisano_doubling, hunt_frontier_batch, hunt_frontier_batch_filtered,
    try_eval_periodic_stride, try_prove_never_pass_linear, try_prove_never_periodic_stride,
    try_prove_never_pisano_doubling, verify_pass_linear_cert, verify_periodic_stride_cert,
    verify_pisano_doubling_cert, MAX_STRIDE_PERIOD,
};
use blind_core::literal::step_ops_nat;
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
};
use blind_core::StopResult;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    (ops, ir.width)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_clean_lean4(src: &str, sv: usize, label: &str) {
    for bad in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
    ] {
        assert!(!src.contains(bad), "[{label}] forbidden token `{bad}`");
    }
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(src.contains(&sig), "[{label}] missing `{sig}`");
}

#[test]
fn stride64_proves_p17_p18_targets_and_fast_eval_and_miss_latency() {
    assert_eq!(MAX_STRIDE_PERIOD, 64);
    let odd_primes = [
        3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    ];
    for (pid, exp_p) in [
        (70_641_659u64, 17usize),
        (4_248_007_751, 17),
        (4_248_010_955, 17),
        (18_446_744_073_659_609_404, 18),
    ] {
        let (ops, w) = decode_l0(pid);
        let init = nats(&odd_primes[..w]);
        let cert = try_prove_never_periodic_stride(&ops, w, &init, 0)
            .unwrap_or_else(|| panic!("Stride-64 failed on PID {pid}"));
        assert_eq!(cert.period, exp_p, "PID {pid} period");
        verify_periodic_stride_cert(&ops, w, &init, 0, &cert).unwrap();
        let full = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid))).unwrap();
        verify_proof_certificate(&ops, w, &init, &full).unwrap();
        let lean = export_lean4_theorem(&ops, w, &init, &full);
        assert_clean_lean4(&lean, 0, &format!("stride_{pid}"));
    }

    // Exact O(1) eval(T = 50,000) on PID 70,641,659
    let (ops, w) = decode_l0(70_641_659);
    let init = nats(&[3, 5, 7, 11, 13]);
    let budget = BitBudget::default();
    let t0 = std::time::Instant::now();
    let res = try_eval_periodic_stride(&ops, w, &init, &Nat::from_u64(50_000), Some(0), &budget)
        .unwrap()
        .unwrap();
    let eval_us = t0.elapsed().as_micros();
    assert_eq!(res.first_zero, StopResult::Never);
    assert!(!res.terminated);
    // Spot-check T = 100 exact parity vs literal stepping
    let res100 = try_eval_periodic_stride(&ops, w, &init, &Nat::from_u64(100), Some(0), &budget)
        .unwrap()
        .unwrap();
    let mut lit = init.clone();
    for _ in 0..100 {
        step_ops_nat(&ops, &mut lit);
    }
    assert_eq!(res100.values, lit);

    // Measure average miss latency on non-stride L0 programs (78_762_399 & 70_641_663 & 97_457_252)
    let miss_cases: Vec<_> = [
        (78_762_399u64, vec![7u64, 11, 3, 5, 13]),
        (70_641_663, vec![5, 2, 7, 3, 11]),
        (97_457_252, vec![2, 3, 5, 7, 11]),
        (4_251_325_982, vec![1, 2, 3, 4]),
    ]
    .into_iter()
    .map(|(pid, p)| {
        let (o, w) = decode_l0(pid);
        (o, w, nats(&p))
    })
    .collect();
    let iters = 200usize;
    let m0 = std::time::Instant::now();
    for _ in 0..iters {
        for (o, w, init) in &miss_cases {
            assert!(try_prove_never_periodic_stride(o, *w, init, 0).is_none());
        }
    }
    let avg_miss_ns = m0.elapsed().as_nanos() / ((iters * miss_cases.len()) as u128);
    println!("STRIDE64 eval(50k)={eval_us} us | avg_miss={avg_miss_ns} ns");
}

#[test]
fn pass_polyhedron_pullback_closes_sole_200m_open_prime_all_4_probes() {
    let (ops, w) = decode_l0(4_251_325_982);
    assert_eq!(w, 4);
    for probe in [[1u64, 2, 3, 4], [2, 3, 5, 7], [3, 5, 7, 11], [5, 2, 7, 3]] {
        let init = nats(&probe);
        let cert = try_prove_never_pass_linear(&ops, w, &init, 0)
            .unwrap_or_else(|| panic!("PassLinear failed on PID 4251325982 {probe:?}"));
        verify_pass_linear_cert(&ops, w, &init, 0, &cert).unwrap();
        let full = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(4_251_325_982)))
            .unwrap();
        assert!(matches!(full.axiom, ProofAxiom::PassLinearInvariant(_)));
        verify_proof_certificate(&ops, w, &init, &full).unwrap();
        let lean = export_lean4_theorem(&ops, w, &init, &full);
        assert_clean_lean4(&lean, 0, &format!("poly_4251325982_{probe:?}"));
    }
}

#[test]
fn axiom19_pisano_proves_100m_cryptids_and_rejects_forged_certs() {
    for (pid, probe, exp_m, exp_len) in [
        (70_641_663u64, vec![5u64, 2, 7, 3, 11], 8u64, 12usize),
        (97_457_252, vec![2, 3, 5, 7, 11], 10, 12),
        (97_509_092, vec![2, 3, 5, 7, 11, 13], 10, 12),
    ] {
        let (ops, w) = decode_l0(pid);
        let init = nats(&probe);
        let cert = try_prove_never_pisano_doubling(&ops, w, &init, 0)
            .unwrap_or_else(|| panic!("Axiom 19 failed on PID {pid}"));
        assert_eq!(cert.modulus, exp_m);
        assert_eq!(cert.orbit.len(), exp_len);
        verify_pisano_doubling_cert(&ops, w, &init, 0, &cert).unwrap();

        // Forged certificate checks
        let mut bad_mod = cert.clone();
        bad_mod.modulus += 1;
        assert!(verify_pisano_doubling_cert(&ops, w, &init, 0, &bad_mod).is_err());
        let mut bad_orb = cert.clone();
        bad_orb.orbit.pop();
        assert!(verify_pisano_doubling_cert(&ops, w, &init, 0, &bad_orb).is_err());
        let mut zero_orb = cert.clone();
        zero_orb.orbit.push((0, 1));
        assert!(verify_pisano_doubling_cert(&ops, w, &init, 0, &zero_orb).is_err());
        let mut bad_q1 = cert.clone();
        bad_q1.init_q1 = "01".to_string();
        assert!(verify_pisano_doubling_cert(&ops, w, &init, 0, &bad_q1).is_err());

        // Integrated proof_cert + Lean 4 export
        let full = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid))).unwrap();
        assert!(matches!(full.axiom, ProofAxiom::PisanoDoubling(_)));
        verify_proof_certificate(&ops, w, &init, &full).unwrap();
        let lean_full = export_lean4_theorem(&ops, w, &init, &full);
        assert_clean_lean4(&lean_full, 0, &format!("pisano_export_{pid}"));
        let lean_standalone = emit_lean4_pisano_doubling(&ops, w, &init, 0, &cert);
        assert_clean_lean4(&lean_standalone, 0, &format!("pisano_standalone_{pid}"));
    }
}

#[test]
fn adversarial_zero_false_positives_across_500_halting_l0_programs() {
    // Mandatory halting Pisano specimens (PID 78,762,399 halts at t=6,943 and t=31,532)
    for (pid, probe) in [
        (78_762_399u64, vec![7u64, 11, 3, 5, 13]),
        (78_762_399, vec![11, 13, 17, 19, 23]),
        (70_641_663, vec![3, 5, 7, 11, 13]),
        (70_641_663, vec![2, 3, 5, 7, 11]),
    ] {
        let (ops, w) = decode_l0(pid);
        let init = nats(&probe);
        assert!(
            try_prove_never_pisano_doubling(&ops, w, &init, 0).is_none(),
            "Pisano false positive on halting PID {pid} {probe:?}"
        );
        assert!(
            prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid))).is_none(),
            "prove_never false positive on halting PID {pid} {probe:?}"
        );
    }

    // Collect 500 distinct halting L0 programs (starting > 0 on x0, reaching x0 == 0 within 64 steps)
    let small_primes = [
        2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    ];
    let mut halted_cases: Vec<(u64, Vec<CompactOp>, usize, Vec<Nat>)> = Vec::with_capacity(500);
    let mut pid = 1u64;
    while halted_cases.len() < 500 && pid < 50_000 {
        pid += 1;
        let Ok(nodes) = decode(&Nat::from_u64(pid), &Limits::l0(), None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        if ir.width == 0 || ir.width > 16 {
            continue;
        }
        let Some(raw_ops) = ir.flat_ops() else {
            continue;
        };
        let ops = prune_dead_at_cut(raw_ops, ir.width);
        let init = nats(&small_primes[..ir.width]);
        let mut st = init.clone();
        let mut halts = false;
        for _ in 0..64 {
            step_ops_nat(&ops, &mut st);
            if st[0].is_zero() {
                halts = true;
                break;
            }
        }
        if halts {
            halted_cases.push((pid, ops, ir.width, init));
        }
    }
    assert_eq!(halted_cases.len(), 500);

    let workers = std::thread::available_parallelism()
        .map(|n| n.get().clamp(2, 8))
        .unwrap_or(4);
    let chunk_size = halted_cases.len().div_ceil(workers);
    std::thread::scope(|s| {
        for chunk in halted_cases.chunks(chunk_size) {
            s.spawn(move || {
                for (pid, ops, width, init) in chunk {
                    assert!(
                        try_prove_never_pisano_doubling(ops, *width, init, 0).is_none(),
                        "Pisano false positive on halting PID {pid}"
                    );
                    assert!(
                        try_prove_never_pass_linear(ops, *width, init, 0).is_none(),
                        "PassLinear false positive on halting PID {pid}"
                    );
                    assert!(
                        try_prove_never_periodic_stride(ops, *width, init, 0).is_none(),
                        "Stride64 false positive on halting PID {pid}"
                    );
                }
            });
        }
    });
}

#[test]
fn simd_census_filtered_primes_only_and_64b_screening() {
    let all = hunt_frontier_batch(1, 5_000, &[], 500, 0);
    let primes = hunt_frontier_batch_filtered(1, 5_000, &[], 500, 0, true);
    assert_eq!(all.count, 5_000);
    assert_eq!(primes.count, 5_000);
    assert!(primes.general_l0_count <= all.general_l0_count);
    assert!(primes.unproven_cryptids.is_empty());

    // 64-bit window containing Stride P=18 PID 18,446,744,073,659,609,404
    let r64 = hunt_frontier_batch_filtered(
        18_446_744_073_659_609_390,
        36,
        &[vec![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]],
        500,
        1,
        false,
    );
    assert!(
        !r64.unproven_cryptids
            .iter()
            .any(|c| c.pid == 18_446_744_073_659_609_404),
        "PID 18446744073659609404 must be proved Never by Stride-64"
    );
}

#[test]
#[ignore]
fn dump_v280_lean4_and_bench_64b_1m() {
    let scratch = std::env::temp_dir().join("blind_v280_lean4");
    std::fs::create_dir_all(&scratch).unwrap();
    for (fname, pid, probe) in [
        (
            "pid_4251325982_poly.lean",
            4_251_325_982u64,
            vec![1u64, 2, 3, 4],
        ),
        (
            "pid_70641659_stride17.lean",
            70_641_659,
            vec![3, 5, 7, 11, 13],
        ),
        (
            "pid_70641663_pisano_m8.lean",
            70_641_663,
            vec![5, 2, 7, 3, 11],
        ),
        (
            "pid_97457252_pisano_m10.lean",
            97_457_252,
            vec![2, 3, 5, 7, 11],
        ),
    ] {
        let (ops, w) = decode_l0(pid);
        let init = nats(&probe);
        let full = prove_never_certificate(&ops, w, &init, 0, Some(&Nat::from_u64(pid))).unwrap();
        let mut lean = export_lean4_theorem(&ops, w, &init, &full);
        lean.push_str("\n#print axioms BlindCert.never_zero\n");
        std::fs::write(scratch.join(fname), lean).unwrap();
    }
    let start64 = 18_446_744_073_659_600_000u64;
    let r_all = hunt_frontier_batch_filtered(start64, 1_000_000, &[], 10_000, 0, false);
    let r_pri = hunt_frontier_batch_filtered(start64, 1_000_000, &[], 10_000, 0, true);
    println!(
        "64B_1M all: {:.1} ms ({:.0} PID/s, frontier={}, gen_l0={}, unproven={})",
        r_all.elapsed_ms,
        r_all.pids_per_sec,
        r_all.frontier_count,
        r_all.general_l0_count,
        r_all.unproven_cryptids.len()
    );
    println!(
        "64B_1M primes_only: {:.1} ms ({:.0} PID/s, frontier={}, gen_l0={}, unproven={})",
        r_pri.elapsed_ms,
        r_pri.pids_per_sec,
        r_pri.frontier_count,
        r_pri.general_l0_count,
        r_pri.unproven_cryptids.len()
    );
}
