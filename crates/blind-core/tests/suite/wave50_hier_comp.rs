//! Wave 50 integration tests: Compositional Hierarchical `depth >= 1` Verification
//! (`CALL` Summarization -> `blind-its` + Live Lean 4.36.0 & SMT-LIB2 Proofs + `depth = 1` Census).

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::hierarchy::{
    census_depth1_frontier, try_prove_compositional_hier, AffineDrainSummary, CallSummaryEntry,
    CallSummaryKind, DeadCallReason, DivModSummary, HierItsSummaryCert, SingleStepMode,
};
use blind_core::proof_cert::{
    export_lean4_region_theorem, export_smt2_region_theorem, prove_never_region_certificate,
    verify_proof_region_certificate, ProofAxiom, ProofCertificate, ProofError,
};
use blind_ir::lower_tree;
use blind_its::{ItsCert, ItsLinIneq};
use smallvec::smallvec;
use std::io::Write as IoWrite;
use std::process::{Command, Stdio};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn lean_executable() -> std::path::PathBuf {
    let name = if cfg!(windows) { "lean.exe" } else { "lean" };
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let cand = dir.join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    for env_key in ["HOME", "USERPROFILE"] {
        if let Some(home) = std::env::var_os(env_key) {
            let cand = std::path::PathBuf::from(home)
                .join(".elan")
                .join("bin")
                .join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    std::path::PathBuf::from("lean")
}

fn assert_clean_lean4_and_verify_live(lean_src: &str, label: &str) {
    for bad in [
        "axiom ",
        "\naxiom",
        "sorry",
        "admit",
        "import Mathlib",
        "native_decide",
        "unsafe ",
    ] {
        assert!(
            !lean_src.contains(bad),
            "[{label}] forbidden Lean token `{bad}`:\n{lean_src}"
        );
    }
    assert!(
        lean_src.contains("namespace BlindCert") && lean_src.contains("end BlindCert"),
        "[{label}] missing BlindCert namespace"
    );
    assert!(
        lean_src.contains("theorem never_zero (t : Nat)"),
        "[{label}] missing theorem never_zero"
    );

    let tmp_dir = std::env::temp_dir();
    let safe_label: String = label
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let file_path = tmp_dir.join(format!(
        "blind_w50_{safe_label}_{}.lean",
        std::process::id()
    ));
    std::fs::write(&file_path, lean_src).expect("write temp lean file");
    let output = Command::new(lean_executable())
        .arg(&file_path)
        .output()
        .unwrap_or_else(|e| {
            panic!("[{label}] failed to run Lean 4.36.0 via PATH or ~/.elan/bin: {e}")
        });
    let _ = std::fs::remove_file(&file_path);
    assert!(
        output.status.success(),
        "[{label}] live lean failed (exit={:?}):\nstdout:\n{}\nstderr:\n{}\n--- LEAN SRC ---\n{lean_src}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

fn assert_balanced_smt2_and_z3_unsat(smt2: &str, label: &str) {
    assert!(smt2.contains("(set-logic LIA)"), "[{label}] missing LIA");
    let n_push = smt2.matches("(push 1)").count();
    let n_chk = smt2.matches("(check-sat)").count();
    let n_pop = smt2.matches("(pop 1)").count();
    assert!(n_push >= 3, "[{label}] expected >= 3 VCs, got {n_push}");
    assert_eq!(n_push, n_chk, "[{label}] push/check-sat mismatch");
    assert_eq!(n_push, n_pop, "[{label}] push/pop mismatch");

    let mut depth = 0i64;
    for (lineno, raw) in smt2.lines().enumerate() {
        let code = raw.split(';').next().unwrap_or("");
        for c in code.chars() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                assert!(depth >= 0, "[{label}] unmatched `)` line {}", lineno + 1);
            }
        }
    }
    assert_eq!(depth, 0, "[{label}] unbalanced SMT2 parens (depth={depth})");

    let py = r#"
import sys, z3
src = sys.stdin.read()
hdr, blocks, cur = [], [], None
for ln in src.splitlines():
    s = ln.strip()
    if s == "(push 1)":
        cur = []
    elif s == "(pop 1)" and cur is not None:
        blocks.append("\n".join(cur))
        cur = None
    elif cur is not None:
        if not s.startswith("(check-sat)"):
            cur.append(ln)
    elif not s.startswith("(set-logic"):
        hdr.append(ln)
h = "\n".join(hdr)
s_hdr = z3.Solver()
s_hdr.set("timeout", 5000)
s_hdr.from_string(h)
hdr_st = str(s_hdr.check())
out = []
for b in blocks:
    sv = z3.Solver()
    sv.set("timeout", 5000)
    sv.from_string(h + "\n" + b)
    out.append(str(sv.check()))
print(hdr_st + "|" + ",".join(out))
"#;
    let mut child = Command::new("python")
        .arg("-B")
        .arg("-c")
        .arg(py)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("[{label}] failed to spawn python z3: {e}"));
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(smt2.as_bytes()).unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "[{label}] python z3 error:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let res = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let expected = format!("sat|{}", vec!["unsat"; n_push].join(","));
    assert_eq!(res, expected, "[{label}] Z3 result: {res}\n{smt2}");
}

#[test]
fn real_depth1_pids_1000000000023_and_1000000000067_live_lean_and_z3() {
    let primes = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29];

    // 1. PID 1,000,000,000,023 (width=7, depth=1, SingleStepCall(IdempotentBody)) sv=0
    let pid23 = Nat::from_u64(1_000_000_000_023);
    let ir23 = lower_tree(&decode(&pid23, &Limits::default(), None).unwrap()).unwrap();
    assert!(ir23.has_calls && ir23.depth == 1);
    let init23 = nats(&primes[..ir23.width]);
    let cert23 = prove_never_region_certificate(&ir23, &init23, 0, Some(&pid23))
        .expect("PID 1000000000023 sv=0 MUST prove Never");
    assert!(
        matches!(
            cert23.axiom,
            ProofAxiom::HierarchicalItsSummary(ref hi)
                if matches!(hi.call_summaries[0].summary, CallSummaryKind::SingleStepCall { mode: SingleStepMode::IdempotentBody })
        ),
        "expected HierarchicalItsSummary(SingleStepCall), got {:?}",
        cert23.axiom
    );
    verify_proof_region_certificate(&ir23, &init23, &cert23).unwrap();
    let smt23 = export_smt2_region_theorem(&ir23, &init23, &cert23).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt23, "PID-1000000000023-sv0");
    let lean23 = export_lean4_region_theorem(&ir23, &init23, &cert23);
    assert_clean_lean4_and_verify_live(&lean23, "PID-1000000000023-sv0");

    // 2. PID 1,000,000,000,067 (width=9, depth=1, DeadCall(TimerZero)) sv=0, sv=2, sv=4
    let pid67 = Nat::from_u64(1_000_000_000_067);
    let ir67 = lower_tree(&decode(&pid67, &Limits::default(), None).unwrap()).unwrap();
    assert!(ir67.has_calls && ir67.depth == 1);
    let init67 = nats(&primes[..ir67.width]);

    // sv=0 -> HierarchicalItsSummary(DeadCall)
    let cert67_0 = prove_never_region_certificate(&ir67, &init67, 0, Some(&pid67))
        .expect("PID 1000000000067 sv=0 MUST prove Never");
    assert!(
        matches!(
            cert67_0.axiom,
            ProofAxiom::HierarchicalItsSummary(ref hi)
                if matches!(hi.call_summaries[0].summary, CallSummaryKind::DeadCall { reason: DeadCallReason::TimerZero })
        ),
        "expected HierarchicalItsSummary(DeadCall), got {:?}",
        cert67_0.axiom
    );
    verify_proof_region_certificate(&ir67, &init67, &cert67_0).unwrap();
    let smt67_0 = export_smt2_region_theorem(&ir67, &init67, &cert67_0).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt67_0, "PID-1000000000067-sv0");
    let lean67_0 = export_lean4_region_theorem(&ir67, &init67, &cert67_0);
    assert_clean_lean4_and_verify_live(&lean67_0, "PID-1000000000067-sv0");

    // sv=2 -> also directly certifiable via HierarchicalItsSummary (AND NoReachableConsumer)
    let hi67_2 = try_prove_compositional_hier(&ir67, &init67, 2)
        .expect("PID 1000000000067 sv=2 must certify via compositional ITS");
    let cert67_2 = ProofCertificate {
        pid: Some(pid67.to_decimal_string()),
        width: ir67.width,
        stop_var: 2,
        initial: init67.iter().map(Nat::to_decimal_string).collect(),
        ops_count: cert67_0.ops_count,
        axiom: ProofAxiom::HierarchicalItsSummary(hi67_2),
    };
    verify_proof_region_certificate(&ir67, &init67, &cert67_2).unwrap();
    let smt67_2 = export_smt2_region_theorem(&ir67, &init67, &cert67_2).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt67_2, "PID-1000000000067-sv2");
    let lean67_2 = export_lean4_region_theorem(&ir67, &init67, &cert67_2);
    assert_clean_lean4_and_verify_live(&lean67_2, "PID-1000000000067-sv2");

    // sv=4 (consumed inside the DeadCall!) -> proved ONLY by HierarchicalItsSummary!
    let cert67_4 = prove_never_region_certificate(&ir67, &init67, 4, Some(&pid67))
        .expect("PID 1000000000067 sv=4 MUST prove Never via DeadCall");
    assert!(matches!(
        cert67_4.axiom,
        ProofAxiom::HierarchicalItsSummary(_)
    ));
    verify_proof_region_certificate(&ir67, &init67, &cert67_4).unwrap();
    let smt67_4 = export_smt2_region_theorem(&ir67, &init67, &cert67_4).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt67_4, "PID-1000000000067-sv4");
    let lean67_4 = export_lean4_region_theorem(&ir67, &init67, &cert67_4);
    assert_clean_lean4_and_verify_live(&lean67_4, "PID-1000000000067-sv4");
}

#[test]
fn structured_affine_drain_and_divmod_calls_live_lean_and_z3() {
    // 1. Active AffineDrainCall:
    //    CALL(timer=x1, counter=x4) { x2 -> x3, x0; x3 -> x2, x0 }   (adds +2*x1 to x0!)
    //    x4 -> x1                                                     (restores timer x1!)
    //    x0, x5 -> x6; x6 -> x5                                       (subtracts 1 from x0 using unit x5=1!)
    //    Wait: even better, make x0 ALSO consumed so NoReachableConsumer cannot apply!
    //    If x0 grows by +2*x1 - x5 (with x1=3, x5=1 -> net +5 per pass!), x0 grows forever!
    //    - NoReachableConsumer fails (x0 is consumed by (x0, x5 -> x6))
    //    - PeriodicOrbit fails (x0 grows strictly forever!)
    //    - RecurrentGuardLock fails (x5=1 stays > 0 forever!)
    //    - ONLY Wave 50 AffineDrainCall + blind-its proves x0 >= 1 forever!
    let nodes_aff = vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3, 0])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2, 0])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![0, 5], smallvec![], smallvec![6])),
        Node::Ordinary(Row::new(smallvec![6], smallvec![], smallvec![5])),
    ];
    let (pid_aff, ord_aff) = encode(&nodes_aff, &Limits::default()).unwrap();
    let ir_aff = lower_tree(&decode(&pid_aff, &Limits::default(), None).unwrap()).unwrap();
    // x0=2 (sv), x1=3 (timer), x2=1 (unit), x3=0 (scratch), x4=0 (counter), x5=1 (consumer unit), x6=0 (scratch)
    let raw_aff = [2u64, 3, 1, 0, 0, 1, 0];
    let init_aff: Vec<Nat> = ord_aff
        .iter()
        .map(|&o| Nat::from_u64(raw_aff[o as usize]))
        .collect();
    let sv_aff = ord_aff.iter().position(|&o| o == 0).unwrap();
    let cert_aff = prove_never_region_certificate(&ir_aff, &init_aff, sv_aff, Some(&pid_aff))
        .expect("AffineDrainCall (+2*timer - 1) MUST prove Never");
    assert!(
        matches!(
            cert_aff.axiom,
            ProofAxiom::HierarchicalItsSummary(ref hi)
                if matches!(hi.call_summaries[0].summary, CallSummaryKind::AffineDrainCall(_))
        ),
        "expected AffineDrainCall summary, got {:?}",
        cert_aff.axiom
    );
    verify_proof_region_certificate(&ir_aff, &init_aff, &cert_aff).unwrap();
    let smt_aff = export_smt2_region_theorem(&ir_aff, &init_aff, &cert_aff).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt_aff, "AffineDrainCall-plus2");
    let lean_aff = export_lean4_region_theorem(&ir_aff, &init_aff, &cert_aff);
    assert_clean_lean4_and_verify_live(&lean_aff, "AffineDrainCall-plus2");

    // 2. Active DivModCall (Exact Conservation: x0 = 2*q + r, with growing counter x5!):
    //    CALL(timer=x0, counter=x5) { x2 -> x1, x4; x3 -> x2; x4 -> x3 }
    //    x1 -> x0, x0    (adds 2*q back to x0)
    //    x2 -> x0, x3    (adds r back to x0 and restores r=0, s=1!)
    //    x0 stays 7 forever while x5 grows 0 -> 7 -> 14 -> 21 -> ... (strictly non-periodic!)
    let nodes_dm = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![5]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1, 4])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![3])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0, 4])),
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![0, 3])),
    ];
    let (pid_dm, ord_dm) = encode(&nodes_dm, &Limits::default()).unwrap();
    let ir_dm = lower_tree(&decode(&pid_dm, &Limits::default(), None).unwrap()).unwrap();
    // x0=7 (sv/dividend), x1=0 (q), x2=0 (r), x3=1 (s), x4=0 (tmp), x5=0 (growing counter)
    let raw_dm = [7u64, 0, 0, 1, 0, 0];
    let init_dm: Vec<Nat> = ord_dm
        .iter()
        .map(|&o| Nat::from_u64(raw_dm[o as usize]))
        .collect();
    let sv_dm = ord_dm.iter().position(|&o| o == 0).unwrap();
    let cert_dm = prove_never_region_certificate(&ir_dm, &init_dm, sv_dm, Some(&pid_dm))
        .expect("DivModCall (2*q + r conservation) MUST prove Never");
    assert!(
        matches!(
            cert_dm.axiom,
            ProofAxiom::HierarchicalItsSummary(ref hi)
                if matches!(hi.call_summaries[0].summary, CallSummaryKind::DivModCall(ref dm) if dm.divisor == 2)
        ),
        "expected DivModCall(d=2) summary, got {:?}",
        cert_dm.axiom
    );
    verify_proof_region_certificate(&ir_dm, &init_dm, &cert_dm).unwrap();
    let smt_dm = export_smt2_region_theorem(&ir_dm, &init_dm, &cert_dm).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt_dm, "DivModCall-conserve-d2");
    let lean_dm = export_lean4_region_theorem(&ir_dm, &init_dm, &cert_dm);
    assert_clean_lean4_and_verify_live(&lean_dm, "DivModCall-conserve-d2");

    // 3. Active DivModCall (Non-cancelling Halving: x0' = x0 / 2 + 1 with growing counter x5!):
    //    CALL(timer=x0, counter=x5) { x2 -> x1, x4; x3 -> x2; x4 -> x3 }
    //    x1 -> x0           (only +1*q, NOT 2*q!)
    //    x2 -> x3           (reset r=0, s=1 without adding r to x0)
    //    x6 -> x4, x0; x4 -> x6   (add +1 from unit x6=1 -> x0' = x0/2 + 1 >= 1!)
    let nodes_half = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![5]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1, 4])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![3])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
        Node::Ordinary(Row::new(smallvec![6], smallvec![], smallvec![4, 0])),
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![6])),
    ];
    let (pid_h, ord_h) = encode(&nodes_half, &Limits::default()).unwrap();
    let ir_h = lower_tree(&decode(&pid_h, &Limits::default(), None).unwrap()).unwrap();
    let raw_h = [9u64, 0, 0, 1, 0, 0, 1];
    let init_h: Vec<Nat> = ord_h
        .iter()
        .map(|&o| Nat::from_u64(raw_h[o as usize]))
        .collect();
    let sv_h = ord_h.iter().position(|&o| o == 0).unwrap();
    let cert_h = prove_never_region_certificate(&ir_h, &init_h, sv_h, Some(&pid_h))
        .expect("DivModCall (halving x0' = x0/2 + 1) MUST prove Never");
    assert!(matches!(
        cert_h.axiom,
        ProofAxiom::HierarchicalItsSummary(ref hi)
            if matches!(hi.call_summaries[0].summary, CallSummaryKind::DivModCall(_))
    ));
    verify_proof_region_certificate(&ir_h, &init_h, &cert_h).unwrap();
    let smt_h = export_smt2_region_theorem(&ir_h, &init_h, &cert_h).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt_h, "DivModCall-halving");
    let lean_h = export_lean4_region_theorem(&ir_h, &init_h, &cert_h);
    assert_clean_lean4_and_verify_live(&lean_h, "DivModCall-halving");
}

#[test]
fn adversarial_soundness_halting_and_tampered_certs_rejected() {
    // 1. Halting depth=1 PID 7,900,273 sv=0 MUST return None!
    let pid_halt = Nat::from_u64(7_900_273);
    let ir_halt = lower_tree(&decode(&pid_halt, &Limits::default(), None).unwrap()).unwrap();
    let init_halt = nats(&[2, 1, 3, 7]);
    assert!(prove_never_region_certificate(&ir_halt, &init_halt, 0, Some(&pid_halt)).is_none());
    assert!(try_prove_compositional_hier(&ir_halt, &init_halt, 0).is_none());

    // 2. Synthetic halting depth=1 program (drains x0 by 1 per pass via AffineDrainCall -> halts at t=5!):
    //    CALL(timer=x1, counter=x4) { x0, x2 -> x3; x3 -> x2 } ; x4 -> x1
    let nodes_dec = vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![0, 2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![1])),
    ];
    let (pid_dec, ord_dec) = encode(&nodes_dec, &Limits::default()).unwrap();
    let ir_dec = lower_tree(&decode(&pid_dec, &Limits::default(), None).unwrap()).unwrap();
    let raw_dec = [5u64, 1, 1, 0, 0];
    let init_dec: Vec<Nat> = ord_dec
        .iter()
        .map(|&o| Nat::from_u64(raw_dec[o as usize]))
        .collect();
    let sv_dec = ord_dec.iter().position(|&o| o == 0).unwrap();
    assert!(prove_never_region_certificate(&ir_dec, &init_dec, sv_dec, Some(&pid_dec)).is_none());
    assert!(try_prove_compositional_hier(&ir_dec, &init_dec, sv_dec).is_none());

    // 3. Tampered HierItsSummaryCerts MUST ALL be rejected!
    let pid23 = Nat::from_u64(1_000_000_000_023);
    let ir23 = lower_tree(&decode(&pid23, &Limits::default(), None).unwrap()).unwrap();
    let init23 = nats(&[2, 3, 5, 7, 11, 13, 17]);
    let valid = prove_never_region_certificate(&ir23, &init23, 0, Some(&pid23)).unwrap();
    let ProofAxiom::HierarchicalItsSummary(ref valid_hi) = valid.axiom else {
        panic!("expected HierarchicalItsSummary");
    };

    let make_cert = |hi: HierItsSummaryCert| ProofCertificate {
        pid: valid.pid.clone(),
        width: valid.width,
        stop_var: valid.stop_var,
        initial: valid.initial.clone(),
        ops_count: valid.ops_count,
        axiom: ProofAxiom::HierarchicalItsSummary(hi),
    };

    // 3a. Lying DeadCall on a live CallNode!
    let mut t1 = valid_hi.clone();
    t1.call_summaries[0].summary = CallSummaryKind::DeadCall {
        reason: DeadCallReason::TimerZero,
    };
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t1)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3b. Lying AffineDrainCall delta!
    let mut t2 = valid_hi.clone();
    t2.call_summaries[0].summary = CallSummaryKind::AffineDrainCall(AffineDrainSummary {
        fixed_vars: vec![],
        deltas: vec![(0, 5)],
        drain_step: 1,
    });
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t2)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3c. Lying DivModCall!
    let mut t3 = valid_hi.clone();
    t3.call_summaries[0].summary = CallSummaryKind::DivModCall(DivModSummary {
        divisor: 2,
        quotient_var: 0,
        remainder_var: 2,
        complement_var: 3,
        fixed_vars: vec![],
        extra_deltas: vec![],
    });
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t3)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3d. Tampered ITS invariant (not inductive / false at init)!
    let mut t4 = valid_hi.clone();
    t4.its_cert = ItsCert::Octagon {
        ineqs: vec![ItsLinIneq::new(vec![-1, 0, 0, 0, 0, 0, 0], -999)],
    };
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t4)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3e. Missing CallSummaryEntry!
    let mut t5 = valid_hi.clone();
    t5.call_summaries.clear();
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t5)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3f. Wrong stop_var inside HierItsSummaryCert!
    let mut t6 = valid_hi.clone();
    t6.stop_var = 1;
    assert_eq!(
        verify_proof_region_certificate(&ir23, &init23, &make_cert(t6)),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );

    // 3g. Forged HierItsSummaryCert on a halting program (`ir_dec`)!
    let forged_halt = ProofCertificate {
        pid: Some(pid_dec.to_decimal_string()),
        width: ir_dec.width,
        stop_var: sv_dec,
        initial: init_dec.iter().map(Nat::to_decimal_string).collect(),
        ops_count: blind_core::hierarchy::region_ops_count(&ir_dec),
        axiom: ProofAxiom::HierarchicalItsSummary(HierItsSummaryCert {
            stop_var: sv_dec,
            prefix_steps: 0,
            call_summaries: vec![CallSummaryEntry {
                item_index: 0,
                summary: CallSummaryKind::DeadCall {
                    reason: DeadCallReason::TimerZero,
                },
            }],
            its_cert: ItsCert::Octagon {
                ineqs: vec![ItsLinIneq::new(
                    {
                        let mut c = vec![0; ir_dec.width];
                        c[sv_dec] = -1;
                        c
                    },
                    -1,
                )],
            },
        }),
    };
    assert_eq!(
        verify_proof_region_certificate(&ir_dec, &init_dec, &forged_halt),
        Err(ProofError::InvalidHierarchicalItsCertificate)
    );
}

#[test]
fn census_depth1_frontier_1000_pid_window_closes_100_percent() {
    let primes = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29];
    let summary = census_depth1_frontier(1_000_000_000_000, 1_000, &primes);
    assert_eq!(summary.scanned_pids, 1_000);
    assert!(
        summary.total_hier >= 500,
        "expected >= 500 hier PIDs, got {}",
        summary.total_hier
    );
    assert_eq!(
        summary.halted
            + summary.proved_basic
            + summary.proved_compositional_its
            + summary.open_cryptids.len(),
        summary.total_hier
    );
    assert!(
        summary.proved_compositional_its >= 2,
        "expected compositional ITS to close >= 2 real PIDs, got {summary:?}"
    );
    assert!(
        !summary.open_cryptids.contains(&1_000_000_000_023),
        "PID 1000000000023 must be closed!"
    );
    assert!(
        !summary.open_cryptids.contains(&1_000_000_000_067),
        "PID 1000000000067 must be closed!"
    );
    assert!(
        summary.open_cryptids.is_empty(),
        "expected 0 open depth=1 cryptids in [10^12, 10^12+1000), got {:?}",
        summary.open_cryptids
    );
    eprintln!("Wave 50 Census [10^12..+1000]: {summary:?}");
}
