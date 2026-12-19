//! Wave 2 (v3.2.0-rc2) Lean 4 integration tests:
//! 1. `ConstGuardProjected(SinkProjected(...))` — verifies `namespace CgSub` + `namespace Sub`
//!    have zero namespace collision and zero deprecated `if_pos`/`if_neg` warnings.
//! 2. `GeometricSaturation` (`satSteps=128`) — verifies chunked prefix `satState`, `sat_eq`,
//!    `prefix_pos` so Lean 4.37.0 never hits `maxRecDepth`.
//! 3. `try_export_lean4_region_theorem` / `try_export_lean4_theorem` / `try_export_lean4_split_bundle`
//!    fallible error guarantees (zero silent empty namespaces or vacuous `rfl` tautologies).
//! 4. `TwoOpDecidable` 771-PID drift check against `enumerate_all_771_k2_primes_with_witnesses()`.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits, Node, Row};
use blind_core::l0::two_op_decidable_lean4::{
    enumerate_all_771_k2_primes_with_witnesses, export_two_op_decidable_lean4,
};
use blind_core::l0::{try_prove_never_geometric, GeometricNeverCert};
use blind_core::lean4_export::{
    try_export_lean4_region_theorem, try_export_lean4_split_bundle, try_export_lean4_theorem,
};
use blind_core::proof_cert::{
    prove_growth_certificate, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate,
};
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};
use smallvec::smallvec;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn check_in_lean4_if_available(src: &str, tag: &str) {
    let lean_cmd = if cfg!(windows) { "lean.exe" } else { "lean" };
    let ok = std::process::Command::new(lean_cmd)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !ok {
        return;
    }
    let path = std::env::temp_dir().join(format!("blind_w2_{tag}_{}.lean", std::process::id()));
    std::fs::write(&path, src).expect("write temp lean file");
    let out = std::process::Command::new(lean_cmd)
        .arg(&path)
        .output()
        .expect("invoke lean");
    let _ = std::fs::remove_file(&path);
    assert!(
        out.status.success(),
        "[{tag}] Lean 4 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stderr.trim().is_empty() && stdout.trim().is_empty(),
        "[{tag}] Lean 4 emitted warnings:\nstdout: {stdout}\nstderr: {stderr}"
    );
}

#[test]
fn v320rc2_w2_const_guard_nested_sink_projected_no_namespace_collision() {
    // Construct a program that triggers ConstGuardProjected wrapping SinkProjected:
    //   Core (vars 0, 1): delta (0, 1) | 3 -> 2 (x0 - x1 = 6 invariant, x2 is write-only sink)
    //   Dead op: (0 | 4 | ) guarded by zero_guard x4 = 0 (stripped by ConstGuardProjected)
    let ops = vec![op(&[0, 1], &[3], &[2]), op(&[0], &[4], &[])];
    let init = nats(&[10, 4, 0, 1, 0]);
    let cert = ProofCertificate {
        pid: None,
        width: 5,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::ConstGuardProjected {
            pos_guards: vec![3],
            zero_guards: vec![4],
            inner: Box::new(ProofAxiom::SinkProjected {
                kept_vars: vec![0, 1],
                inner: Box::new(ProofAxiom::FarkasDual {
                    y: vec![1, -1],
                    initial_dot: "6".to_string(),
                }),
            }),
        },
    };
    verify_proof_certificate(&ops, 5, &init, &cert).expect("nested ConstGuard(SinkProjected) cert");
    let lean = try_export_lean4_theorem(&ops, 5, &init, &cert).expect("export nested Lean 4");
    assert!(lean.contains("namespace CgSub"), "must use namespace CgSub");
    assert!(
        lean.contains("namespace Sub"),
        "inner SinkProjected uses Sub"
    );
    assert!(!lean.contains("if_pos"), "must not emit deprecated if_pos");
    assert!(!lean.contains("if_neg"), "must not emit deprecated if_neg");
    check_in_lean4_if_available(&lean, "const_guard_sink_nested");
}

#[test]
fn v320rc2_w2_geometric_saturation_128_chunked_prefix() {
    let nodes = decode(&Nat::from_u64(1_741_759), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    let ub = BitBudget::unbounded();
    let big = Nat::from_u64(2)
        .pow_u64_budget(128, &ub)
        .unwrap()
        .add_u64(4);
    let init = vec![Nat::from_u64(1), Nat::from_u64(1), big, Nat::from_u64(1)];
    let gcert: GeometricNeverCert = try_prove_never_geometric(&ops, ir.width, &init, 0)
        .expect("PID 1741759 GeometricSaturation");
    assert!(
        gcert.saturation_steps >= 120,
        "expected satSteps >= 120, got {}",
        gcert.saturation_steps
    );
    let cert = ProofCertificate {
        pid: Some("1741759".to_string()),
        width: ir.width,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops.len(),
        axiom: ProofAxiom::GeometricSaturation(gcert),
    };
    verify_proof_certificate(&ops, ir.width, &init, &cert).expect("verify GeoSat 128");
    let lean = try_export_lean4_theorem(&ops, ir.width, &init, &cert).expect("export GeoSat 128");
    assert!(lean.contains("def satState : State"));
    assert!(lean.contains("theorem sat_eq :"));
    assert!(lean.contains("theorem prefix_pos"));
    assert!(lean.contains("checkRunAndPos"));
    check_in_lean4_if_available(&lean, "geo_sat_128");
}

#[test]
fn v320rc2_w2_try_export_errors_on_unsupported_and_misrouted_axioms() {
    // 1. SemigroupGrowthWitness rejected by both flat and split exporters
    let ops_d0 = vec![op(&[0], &[], &[1, 2]), op(&[1], &[], &[0])];
    let gcert = prove_growth_certificate(&ops_d0, 3, None).expect("growth cert");
    assert!(try_export_lean4_theorem(&ops_d0, 3, &[], &gcert).is_err());

    let flat_nodes = vec![
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![1, 2])),
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let flat_ir = lower_tree(&flat_nodes).unwrap();
    assert!(try_export_lean4_region_theorem(&flat_ir, &[], &gcert).is_err());
    assert!(try_export_lean4_split_bundle(&flat_ir, &[], &gcert, false).is_err());

    // 2. Unsupported flat-only axiom on a depth >= 1 hierarchical RegionIr must return Err
    let hier_nodes = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![]),
        body: vec![Node::Ordinary(Row::new(
            smallvec![1],
            smallvec![],
            smallvec![],
        ))],
    }];
    let hier_ir = lower_tree(&hier_nodes).unwrap();
    let init_h = nats(&[2, 3]);
    let unsupported_hier_cert = ProofCertificate {
        pid: None,
        width: 2,
        stop_var: 0,
        initial: vec!["2".into(), "3".into()],
        ops_count: 1,
        axiom: ProofAxiom::FarkasDual {
            y: vec![1, 0],
            initial_dot: "2".into(),
        },
    };
    let err = try_export_lean4_region_theorem(&hier_ir, &init_h, &unsupported_hier_cert)
        .expect_err("hierarchical region must reject unsupported flat-only axiom");
    assert!(err.contains("unsupported hierarchical Lean 4 export"));

    // 3. Misrouted hierarchical axiom into flat try_export_lean4_theorem must return Err
    let misrouted = ProofCertificate {
        pid: None,
        width: 2,
        stop_var: 0,
        initial: vec!["2".into(), "3".into()],
        ops_count: 1,
        axiom: ProofAxiom::HierSinkProjected {
            kept_vars: vec![0],
            inner: Box::new(ProofAxiom::NoReachableConsumer),
        },
    };
    assert!(try_export_lean4_theorem(&ops_d0, 2, &init_h, &misrouted).is_err());

    // 4. Smoke-verify regular flat prove_never still succeeds via try_export_lean4_theorem
    let cert_ok = prove_never_certificate(&ops_d0, 3, &nats(&[1, 1, 0]), 0, None).unwrap();
    assert!(try_export_lean4_theorem(&ops_d0, 3, &nats(&[1, 1, 0]), &cert_ok).is_ok());
}

#[test]
fn v320rc2_w2_two_op_decidable_771_pid_drift_check() {
    let (primes, summary) = enumerate_all_771_k2_primes_with_witnesses();
    assert_eq!(summary.total_k2, 30_105);
    assert_eq!(summary.total_primes, 771);
    assert_eq!(primes.len(), 771);
    let lean = export_two_op_decidable_lean4();
    assert!(!lean.contains("set_option linter."));
    for p in &primes {
        let needle = format!("(⟨{}, {}, ", p.pid, p.width);
        assert!(
            lean.contains(&needle),
            "TwoOpDecidable.lean drifted: missing PID {} (width={})",
            p.pid,
            p.width
        );
    }
}
