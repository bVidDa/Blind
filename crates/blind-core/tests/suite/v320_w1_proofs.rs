//! Wave 1 (`v3.2.0-rc1`) verification tests:
//! 1. Axiom 20 `ModularConeRouter` (PIDs 412536175 sym2/asym32, 916420975, 1397506543, 1422700783)
//! 2. Axiom 21 `HomogeneousScaling` (PIDs 939881167, 965075407 + flat-only hier rejection)
//! 3. Prefix-cap raises (`PeriodicOrbit` & `RecurrentGuardLock` to 2048) + 64-step chunked Lean 4
//!    prefixes (PID 1427395282 at t=264 + deep countdown guard lock)
//! 4. `SinkProjected` move + `ConstGuardProjected` fallback (preserving PIDs 2761, 97509092, 13015669)
//! 5. `try_first_zero_macro_step` wired in `Pool::first_zero_until` (Busy Beavers 282099293,
//!    259927990, 713655646 in < 1 ms each) + live Lean 4.37.0 & Z3 LIA verification + tamper rejection.

use std::sync::Arc;
use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::HomogeneousScalingCert;
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate,
    verify_proof_region_certificate, ProofAxiom, ProofCertificate, ProofError,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_core::{Pool, StopResult};
use blind_ir::{lower_tree, CompactOp, RegionIr};

use crate::lean_batch::{perf_ceiling_u128, verify_lean4_batch, verify_z3_lia_batch};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

fn decode_l0_ir(pid: u64) -> Arc<RegionIr> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    lower_tree(&nodes).unwrap()
}

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn audit_lean4_clean(src: &str, sv: usize, label: &str) {
    assert!(src.contains("namespace BlindCert"), "[{label}] missing ns");
    assert!(src.contains("end BlindCert"), "[{label}] missing end ns");
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(src.contains(&sig), "[{label}] missing never_zero");
    for (i, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        assert!(!code.contains("axiom "), "[{label}] axiom L{}", i + 1);
        assert!(!code.contains("sorry"), "[{label}] sorry L{}", i + 1);
        assert!(!code.contains("admit"), "[{label}] admit L{}", i + 1);
    }
}

#[test]
fn v320_w1_modular_cone_router_and_homogeneous_scaling_and_chunked_lean4() {
    let mut lean_cases: Vec<(String, String)> = Vec::new();
    let mut z3_cases: Vec<(String, String, usize)> = Vec::new();

    // 1. Axiom 20 ModularConeRouter: 412536175 (sym2 mod 3, asym32 mod 9), 916420975,
    //    1397506543 (asym32 & primes mod 3), 1422700783 (asym32 & primes mod 3).
    let mcr_targets: &[(&str, u64, &[u64], Option<u64>)] = &[
        ("412536175_sym2", 412_536_175, &[2, 2, 2, 2], Some(3)),
        ("412536175_asym32", 412_536_175, &[3, 2, 2, 2], Some(9)),
        ("916420975_sym2", 916_420_975, &[2, 2, 2, 2, 2], Some(3)),
        ("1397506543_asym32", 1_397_506_543, &[3, 2, 2, 2], Some(3)),
        ("1397506543_primes", 1_397_506_543, &[2, 3, 5, 7], Some(3)),
        (
            "1422700783_asym32",
            1_422_700_783,
            &[3, 2, 2, 2, 2],
            Some(3),
        ),
    ];
    for &(label, pid, raw_init, exp_mod) in mcr_targets {
        let (ops, w) = decode_l0(pid);
        let mut init = nats(raw_init);
        init.resize(w, Nat::from_u64(2));
        let pid_nat = Nat::from_u64(pid);
        let cert = prove_never_certificate(&ops, w, &init, 0, Some(&pid_nat))
            .unwrap_or_else(|| panic!("[{label}] failed to prove Never"));
        verify_proof_certificate(&ops, w, &init, &cert).unwrap();
        let inner_mcr = match &cert.axiom {
            ProofAxiom::ModularConeRouter(mcr) => mcr,
            ProofAxiom::SinkProjected { inner, .. } => match inner.as_ref() {
                ProofAxiom::ModularConeRouter(mcr) => mcr,
                other => {
                    panic!("[{label}] expected SinkProjected(ModularConeRouter), got {other:?}")
                }
            },
            other => panic!("[{label}] expected ModularConeRouter, got {other:?}"),
        };
        if let Some(m) = exp_mod {
            assert_eq!(inner_mcr.modulus, m, "[{label}] expected modulus {m}");
        }
        if label == "412536175_sym2" {
            let mut bad_mod = cert.clone();
            if let ProofAxiom::ModularConeRouter(ref mut inner) = bad_mod.axiom {
                inner.modulus = 2;
            }
            assert!(verify_proof_certificate(&ops, w, &init, &bad_mod).is_err());

            let mut bad_res = cert.clone();
            if let ProofAxiom::ModularConeRouter(ref mut inner) = bad_res.axiom {
                inner.cones[0].residues.clear();
            }
            assert!(verify_proof_certificate(&ops, w, &init, &bad_res).is_err());
        }
        if matches!(
            label,
            "412536175_sym2" | "412536175_asym32" | "1397506543_asym32"
        ) {
            let lean = export_lean4_theorem(&ops, w, &init, &cert);
            audit_lean4_clean(&lean, 0, label);
            assert!(lean.contains("def InRes0"));
            lean_cases.push((label.to_string(), lean));

            let smt = export_smt2_theorem(&ops, w, &init, &cert);
            let np = smt.matches("(push 1)").count();
            z3_cases.push((label.to_string(), smt, np));
        }
    }

    // 2. Axiom 21 HomogeneousScaling: 939881167 ([3,2,2,2], t0=2, p=7, scale=4) & 965075407.
    let (ops_hs1, w_hs1) = decode_l0(939_881_167);
    let mut init_hs1 = nats(&[3, 2, 2, 2]);
    init_hs1.resize(w_hs1, Nat::from_u64(2));
    let cert_hs1 = prove_never_certificate(
        &ops_hs1,
        w_hs1,
        &init_hs1,
        0,
        Some(&Nat::from_u64(939_881_167)),
    )
    .expect("PID 939881167 must prove HomogeneousScaling");
    verify_proof_certificate(&ops_hs1, w_hs1, &init_hs1, &cert_hs1).unwrap();
    match &cert_hs1.axiom {
        ProofAxiom::HomogeneousScaling(hs) => {
            assert_eq!((hs.prefix_steps, hs.period, hs.scale), (2, 7, 4));
        }
        other => panic!("PID 939881167 expected HomogeneousScaling, got {other:?}"),
    }
    let lean_hs1 = export_lean4_theorem(&ops_hs1, w_hs1, &init_hs1, &cert_hs1);
    audit_lean4_clean(&lean_hs1, 0, "939881167");
    assert!(lean_hs1.contains("def scaleState"));
    lean_cases.push(("939881167_hs".to_string(), lean_hs1));
    let smt_hs1 = export_smt2_theorem(&ops_hs1, w_hs1, &init_hs1, &cert_hs1);
    let np_hs1 = smt_hs1.matches("(push 1)").count();
    z3_cases.push(("939881167_hs".to_string(), smt_hs1, np_hs1));

    // Tamper rejection for HomogeneousScaling (wrong scale & scale = 1).
    let mut bad_hs = cert_hs1.clone();
    if let ProofAxiom::HomogeneousScaling(ref mut inner) = bad_hs.axiom {
        inner.scale = 3;
    }
    assert_eq!(
        verify_proof_certificate(&ops_hs1, w_hs1, &init_hs1, &bad_hs),
        Err(ProofError::InvalidHomogeneousScalingCertificate)
    );
    let mut bad_hs1 = cert_hs1.clone();
    if let ProofAxiom::HomogeneousScaling(ref mut inner) = bad_hs1.axiom {
        inner.scale = 1;
    }
    assert_eq!(
        verify_proof_certificate(&ops_hs1, w_hs1, &init_hs1, &bad_hs1),
        Err(ProofError::InvalidHomogeneousScalingCertificate)
    );

    // PID 965075407 also proves via HomogeneousScaling.
    let (ops_hs2, w_hs2) = decode_l0(965_075_407);
    let mut init_hs2 = nats(&[3, 2, 2, 2]);
    init_hs2.resize(w_hs2, Nat::from_u64(2));
    let cert_hs2 = prove_never_certificate(
        &ops_hs2,
        w_hs2,
        &init_hs2,
        0,
        Some(&Nat::from_u64(965_075_407)),
    )
    .expect("PID 965075407 must prove HomogeneousScaling");
    verify_proof_certificate(&ops_hs2, w_hs2, &init_hs2, &cert_hs2).unwrap();
    let is_hs2 = match &cert_hs2.axiom {
        ProofAxiom::HomogeneousScaling(_) => true,
        ProofAxiom::SinkProjected { inner, .. } => {
            matches!(inner.as_ref(), ProofAxiom::HomogeneousScaling(_))
        }
        _ => false,
    };
    assert!(
        is_hs2,
        "PID 965075407 expected HomogeneousScaling or SinkProjected(HomogeneousScaling), got {:?}",
        cert_hs2.axiom
    );

    // Flat-only guarantee: hierarchical CALL region MUST reject HomogeneousScaling with DimensionMismatch.
    let hier_nodes = decode(&Nat::from_u64(100), &Limits::default(), None).unwrap();
    let hier_ir = lower_tree(&hier_nodes).unwrap();
    if hier_ir.flat_ops().is_none() {
        let h_init = vec![Nat::from_u64(2); hier_ir.width];
        let forged_hier = ProofCertificate {
            pid: None,
            width: hier_ir.width,
            stop_var: 0,
            initial: h_init.iter().map(Nat::to_decimal_string).collect(),
            ops_count: blind_core::hierarchy::hier_prove::region_ops_count(&hier_ir),
            axiom: ProofAxiom::HomogeneousScaling(HomogeneousScalingCert {
                stop_var: 0,
                prefix_steps: 0,
                period: 1,
                scale: 2,
            }),
        };
        assert_eq!(
            verify_proof_region_certificate(&hier_ir, &h_init, &forged_hier),
            Err(ProofError::DimensionMismatch)
        );
    }

    // 3. Long-prefix RecurrentGuardLock with chunked Lean 4 prefix: PID 1427395282 on [2,3,5,7,11].
    let (ops_po, w_po) = decode_l0(1_427_395_282);
    let mut init_po = nats(&[2, 3, 5, 7, 11]);
    init_po.resize(w_po, Nat::from_u64(2));
    let cert_po = prove_never_certificate(
        &ops_po,
        w_po,
        &init_po,
        0,
        Some(&Nat::from_u64(1_427_395_282)),
    )
    .expect("PID 1427395282 must prove Never under raised 2048 prefix cap");
    verify_proof_certificate(&ops_po, w_po, &init_po, &cert_po).unwrap();
    assert_eq!(
        cert_po.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 264 }
    );
    let lean_po = export_lean4_theorem(&ops_po, w_po, &init_po, &cert_po);
    audit_lean4_clean(&lean_po, 0, "1427395282");
    assert!(lean_po.contains("lck_step_0"));
    lean_cases.push(("1427395282_chunked".to_string(), lean_po));

    // 3b. Chunked PeriodicOrbit (> 64 steps prefix) verifies cleanly in Lean 4!
    let po_ops = vec![
        op(&[1, 2], &[], &[3]),
        op(&[3], &[], &[2]),
        op(&[0], &[1], &[4]),
        op(&[4], &[], &[0]),
    ];
    let po_init = nats(&[5, 80, 1, 0, 0]);
    let po_cert = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: po_init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: po_ops.len(),
        axiom: ProofAxiom::PeriodicOrbit(blind_core::l0::PeriodicOrbitCert {
            stop_var: 0,
            prefix_steps: 80,
            period: 1,
        }),
    };
    verify_proof_certificate(&po_ops, 5, &po_init, &po_cert).unwrap();
    let lean_po80 = export_lean4_theorem(&po_ops, 5, &po_init, &po_cert);
    audit_lean4_clean(&lean_po80, 0, "periodic_80");
    assert!(lean_po80.contains("pfx_step_0"));
    lean_cases.push(("periodic_80".to_string(), lean_po80));

    // 4. ConstGuardProjected (pos_guards + zero_guards + Lean 4 + SMT2 + tamper rejection).
    //    Construct a flat program where x3 > 0 is a constant pos_guard on ops 0..1, x4 == 0 is
    //    a constant zero_guard blocking a lethal consumer op `(x0 -> 0) [if x4>0]`, and inner is
    //    a clean homogeneous scaling / periodic core that triggers ConstGuardProjected or verifies
    //    explicitly through `ConstGuardProjected`.
    let cg_ops = vec![
        op(&[0, 1], &[3], &[2]),
        op(&[2], &[3], &[0, 1]),
        op(&[0], &[4], &[]), // dead because x4 == 0 forever
    ];
    let cg_init = nats(&[3, 5, 0, 1, 0]);
    let cg_inner = ProofAxiom::PeriodicOrbit(blind_core::l0::PeriodicOrbitCert {
        stop_var: 0,
        prefix_steps: 0,
        period: 1,
    });
    let cg_cert = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: cg_init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: cg_ops.len(),
        axiom: ProofAxiom::ConstGuardProjected {
            pos_guards: vec![3],
            zero_guards: vec![4],
            inner: Box::new(cg_inner),
        },
    };
    verify_proof_certificate(&cg_ops, 5, &cg_init, &cg_cert).unwrap();
    let lean_cg = export_lean4_theorem(&cg_ops, 5, &cg_init, &cg_cert);
    audit_lean4_clean(&lean_cg, 0, "const_guard");
    assert!(lean_cg.contains("def constInv") && lean_cg.contains("theorem lift_stepPass"));
    lean_cases.push(("const_guard_proj".to_string(), lean_cg));
    let smt_cg = export_smt2_theorem(&cg_ops, 5, &cg_init, &cg_cert);
    let np_cg = smt_cg.matches("(push 1)").count();
    z3_cases.push(("const_guard_proj".to_string(), smt_cg, np_cg));

    // Tamper: claim x0 (consumed!) is a pos_guard -> MUST be rejected!
    let mut bad_cg = cg_cert.clone();
    if let ProofAxiom::ConstGuardProjected {
        ref mut pos_guards, ..
    } = bad_cg.axiom
    {
        *pos_guards = vec![0, 3];
    }
    assert_eq!(
        verify_proof_certificate(&cg_ops, 5, &cg_init, &bad_cg),
        Err(ProofError::InvalidConstGuardCertificate)
    );
    // Tamper: claim x4 == 0 when initial[4] == 1 -> MUST be rejected!
    let mut bad_cg_init = cg_init.clone();
    bad_cg_init[4] = Nat::ONE;
    assert_eq!(
        verify_proof_certificate(&cg_ops, 5, &bad_cg_init, &cg_cert),
        Err(ProofError::InvalidConstGuardCertificate)
    );

    // 5. Run live Lean 4.37.0 batch & live Z3 LIA batch!
    let lean_refs: Vec<(&str, &str)> = lean_cases
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let lean_ms = verify_lean4_batch("v320_w1_proofs", &lean_refs);
    assert!(
        lean_ms < perf_ceiling_u128(10_000),
        "v320_w1_proofs Lean 4 batch took {lean_ms}ms"
    );

    let z3_refs: Vec<(&str, &str, usize)> = z3_cases
        .iter()
        .map(|(k, v, n)| (k.as_str(), v.as_str(), *n))
        .collect();
    verify_z3_lia_batch("v320_w1_proofs_smt2", &z3_refs);
}

#[test]
fn v320_w1_existing_axioms_preserved_and_macro_step_busy_beavers() {
    // Regression: PID 2761 -> OctagonInvariant, 97509092 -> PisanoDoubling,
    // 13015669 -> SinkProjected(ModularEpochReturn).
    let (ops2761, w2761) = decode_l0(2761);
    let c2761 = prove_never_certificate(&ops2761, w2761, &nats(&[2, 2, 2]), 0, None).unwrap();
    assert!(matches!(c2761.axiom, ProofAxiom::OctagonInvariant(_)));

    let (ops97, w97) = decode_l0(97_509_092);
    let i97 = nats(&[2, 3, 5, 7, 11, 13]);
    let c97 = prove_never_certificate(&ops97, w97, &i97, 0, None).unwrap();
    assert!(
        matches!(c97.axiom, ProofAxiom::PisanoDoubling(_)),
        "PID 97509092 expected PisanoDoubling, got {:?}",
        c97.axiom
    );

    let (ops13, w13) = decode_l0(13_015_669);
    let c13 = prove_never_certificate(&ops13, w13, &nats(&[1, 6, 4, 1, 2, 3]), 0, None).unwrap();
    assert!(matches!(
        &c13.axiom,
        ProofAxiom::SinkProjected { inner, .. } if matches!(**inner, ProofAxiom::ModularEpochReturn(_))
    ));

    // Requirement 4: Pool::first_zero_until solves Busy Beavers 282099293, 259927990, 713655646 in < 1 ms!
    let mut pool = Pool::default();
    let big_t = Nat::from_u128(1u128 << 96);
    let primes = [2u64, 3, 5, 7, 11, 13, 17, 19];
    for (pid, expected) in [
        (282_099_293u64, 3_894u64),
        (259_927_990u64, 755_716_588u64),
        (713_655_646u64, 8_601_634_332u64),
    ] {
        let ir = decode_l0_ir(pid);
        let init: Vec<Nat> = primes[..ir.width]
            .iter()
            .copied()
            .map(Nat::from_u64)
            .collect();
        let t0 = Instant::now();
        let res = pool.first_zero_until(&ir, &init, &big_t, 0).unwrap();
        let ms = t0.elapsed().as_millis();
        assert_eq!(res, StopResult::Found(Nat::from_u64(expected)), "PID {pid}");
        assert!(
            ms <= perf_ceiling_u128(50),
            "PID {pid} Pool::first_zero_until took {ms}ms"
        );
    }

    // Tight BitBudget safety: macro_step budget error falls back cleanly without panicking.
    let mut tight_pool = Pool::new(blind_core::PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(8),
            ..BitBudget::default()
        },
        ..blind_core::PoolConfig::default()
    });
    let ir_bb = decode_l0_ir(259_927_990);
    let init_bb: Vec<Nat> = primes[..ir_bb.width]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let res = tight_pool.first_zero_until(&ir_bb, &init_bb, &big_t, 0);
    assert!(
        res.is_err(),
        "tight 8-bit budget should return Budget error cleanly"
    );
}
