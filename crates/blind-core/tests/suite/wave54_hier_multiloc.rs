//! Wave 54B integration tests: Hybrid `L1 -> L0` Stuttering Flattening, Complete
//! `L1 -> MultiLocIts` Verification (0/1/2-guard bodies + mid-pass zero drops),
//! Live Z3 (`LIA`) + Live Lean 4.36.0 Proofs, Adversarial Halting Controls, Tampered
//! Certificate Rejection, and Pure-Python Multi-Location `.ari`/`.smt2` Parsers.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::hierarchy::{
    flatten_l1_to_l0, lower_l1_to_multiloc_its, region_ops_count, try_prove_hier_multiloc,
    verify_hier_multiloc_cert, HierMultiLocCert,
};
use blind_core::literal::{eval_region_literal, step_ops_nat};
use blind_core::proof_cert::{
    export_lean4_region_theorem, export_lean4_theorem, export_smt2_region_theorem,
    prove_never_certificate, prove_never_region_certificate, verify_proof_certificate,
    verify_proof_region_certificate, ProofAxiom, ProofCertificate, ProofError,
};
use blind_ir::lower_tree;
use blind_its::{ItsLinIneq, MultiLocCert};
use smallvec::smallvec;
use std::io::Write as IoWrite;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn lean_executable() -> PathBuf {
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
            let cand = PathBuf::from(home).join(".elan").join("bin").join(name);
            if cand.is_file() {
                return cand;
            }
        }
    }
    PathBuf::from("lean")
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

    let safe_label: String = label
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let file_path = std::env::temp_dir().join(format!(
        "blind_w54b_{safe_label}_{}.lean",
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
fn flatten_l1_to_l0_stuttering_parity_and_live_lean4_on_pid_342709206928087() {
    let pid = Nat::from_u64(342_709_206_928_087);
    let ir = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    assert!(ir.has_calls && ir.depth == 1 && ir.width == 5);

    let flat = flatten_l1_to_l0(&ir).expect("PID 342709206928087 must flatten cleanly to L0");
    assert_eq!(flat.flat_width, ir.width + 2);
    assert_eq!(flat.orig_to_flat.len(), ir.width);
    let flat_pid_dec = flat.pid_dec.as_ref().expect("flat L0 PID must be encoded");
    let flat_pid = Nat::from_decimal_str(flat_pid_dec).expect("valid decimal PID");
    let decoded_flat = lower_tree(&decode(&flat_pid, &Limits::l0(), None).unwrap()).unwrap();
    assert_eq!(decoded_flat.flat_ops().unwrap(), flat.flat_ops.as_slice());

    // Exact stuttering simulation parity: 1 L1 pass with timer=B == B + 1 flat L0 passes!
    let init = nats(&[2, 3, 5, 7, 11]);
    let mut l1_st = init.clone();
    let mut flat_st = flat.map_initial(&init).expect("map_initial");
    assert_eq!(flat_st[flat.phase_one_var], Nat::ONE);
    assert_eq!(flat_st[flat.phase_active_var], Nat::ZERO);

    let bgt = BitBudget::unbounded();
    let mut prev_x2 = l1_st[2].clone();
    for pass in 0..6 {
        let timer_b = l1_st[0].to_u64().expect("small timer");
        let l1_res = eval_region_literal(&ir, &l1_st, &Nat::ONE, None, &bgt).unwrap();
        l1_st = l1_res.values;

        for _ in 0..=(timer_b as usize) {
            step_ops_nat(&flat.flat_ops, &mut flat_st);
        }
        assert_eq!(
            flat.project_state(&flat_st).as_deref(),
            Some(l1_st.as_slice()),
            "stuttering parity mismatch at L1 pass {pass} (B={timer_b})"
        );
        assert_eq!(flat_st[flat.phase_one_var], Nat::ONE);
        assert_eq!(flat_st[flat.phase_active_var], Nat::ZERO);
        assert!(
            l1_st[2] > prev_x2,
            "PID 342709206928087 x2 must strictly grow (non-periodic)"
        );
        prev_x2 = l1_st[2].clone();
    }

    // Live Lean 4 proof on the flattened L0 program for growing stop_var x2!
    let flat_init = flat.map_initial(&init).unwrap();
    let flat_sv = flat.orig_to_flat[2];
    let flat_cert = prove_never_certificate(
        &flat.flat_ops,
        flat.flat_width,
        &flat_init,
        flat_sv,
        Some(&flat_pid),
    )
    .expect("flattened L0 of PID 342709206928087 sv=2 MUST prove Never");
    verify_proof_certificate(&flat.flat_ops, flat.flat_width, &flat_init, &flat_cert).unwrap();
    let flat_lean = export_lean4_theorem(&flat.flat_ops, flat.flat_width, &flat_init, &flat_cert);
    assert_clean_lean4_and_verify_live(&flat_lean, "FlattenedL1-342709206928087-sv2");

    // Pre-call op L1 (PID 6,264,373,090,639,825) is cleanly declined by 1-token flatten_l1_to_l0.
    let pid_pre = Nat::from_u64(6_264_373_090_639_825);
    let ir_pre = lower_tree(&decode(&pid_pre, &Limits::default(), None).unwrap()).unwrap();
    assert!(flatten_l1_to_l0(&ir_pre).is_none());
}

#[test]
fn prove_never_hier_multiloc_pid_342709206928087_live_z3_and_lean4() {
    let pid = Nat::from_u64(342_709_206_928_087);
    let ir = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    let init = nats(&[2, 3, 5, 7, 11]);

    // Both sv=0 (timer drops to 0 at Post_0 and restores in post-op) AND sv=2 (growing body var).
    for sv in [0usize, 2usize] {
        let cert = prove_never_region_certificate(&ir, &init, sv, Some(&pid))
            .unwrap_or_else(|| panic!("PID 342709206928087 sv={sv} MUST prove Never"));
        assert!(
            matches!(cert.axiom, ProofAxiom::HierarchicalMultiLocIts(_)),
            "expected HierarchicalMultiLocIts for PID 342709206928087 sv={sv}, got {:?}",
            cert.axiom
        );
        verify_proof_region_certificate(&ir, &init, &cert).unwrap();

        let smt2 = export_smt2_region_theorem(&ir, &init, &cert).expect("export smt2");
        assert_balanced_smt2_and_z3_unsat(&smt2, &format!("PID-342709206928087-sv{sv}"));

        let lean4 = export_lean4_region_theorem(&ir, &init, &cert);
        assert_clean_lean4_and_verify_live(&lean4, &format!("PID-342709206928087-sv{sv}"));
    }
}

#[test]
fn prove_never_hier_multiloc_two_guard_call_body_live_z3_and_lean4() {
    // Coupled non-periodic L1 with TWO guards inside the CALL body (Fibonacci-style exponential
    // growth on (x4, x6), so neither PeriodicOrbit nor AffineDrainCall can summarize it!):
    //   CALL(timer=x0, counter=x1) {
    //     (x4 | x2, x3 | x5, x6)
    //     (x5 || x4)
    //     (x6 | x2, x3 | x5, x4)
    //     (x5 || x6)
    //   }
    //   (x1 || x0)
    // - 2 guards inside CALL body -> flatten_l1_to_l0 returns None (100% guard arity needs MultiLocIts!)
    // - (x4, x6) grows exponentially -> PeriodicOrbit & AffineDrainCall do NOT apply!
    // - x0 is the CALL timer -> NoReachableConsumer does NOT apply!
    let nodes = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![4], smallvec![2, 3], smallvec![5, 6])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![4])),
                Node::Ordinary(Row::new(smallvec![6], smallvec![2, 3], smallvec![5, 4])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![6])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let (pid, order) = encode(&nodes, &Limits::default()).unwrap();
    let ir = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    assert!(
        flatten_l1_to_l0(&ir).is_none(),
        "2-guard body must not flatten to L0"
    );

    let raw = [3u64, 0, 2, 3, 5, 0, 1];
    let init: Vec<Nat> = order
        .iter()
        .map(|&o| Nat::from_u64(raw[o as usize]))
        .collect();
    let sv = order.iter().position(|&o| o == 0).unwrap();

    let lowered = lower_l1_to_multiloc_its(&ir, &init, sv).expect("lower 2-guard L1");
    assert_eq!(lowered.spec.its.num_locs, 3);
    assert!(lowered.spec.its.rules.len() >= 5);

    let cert = prove_never_region_certificate(&ir, &init, sv, Some(&pid))
        .expect("2-guard body L1 MUST prove Never via HierarchicalMultiLocIts");
    assert!(
        matches!(cert.axiom, ProofAxiom::HierarchicalMultiLocIts(_)),
        "expected HierarchicalMultiLocIts, got {:?}",
        cert.axiom
    );
    verify_proof_region_certificate(&ir, &init, &cert).unwrap();

    let smt2 = export_smt2_region_theorem(&ir, &init, &cert).expect("export smt2");
    assert_balanced_smt2_and_z3_unsat(&smt2, "TwoGuardCallBody");

    let lean4 = export_lean4_region_theorem(&ir, &init, &cert);
    assert_clean_lean4_and_verify_live(&lean4, "TwoGuardCallBody");
}

#[test]
fn prove_never_hier_multiloc_mid_pass_zero_drop_before_call_live_z3_and_lean4() {
    // 1. Real PID 6,264,373,090,639,825: (0||1) [2||3 (1,4||5) (5||1,4)] (1||0) (3||2)
    //    x0 drops to 0 BEFORE the CALL and is restored in post-op (1||0).
    let pid_real = Nat::from_u64(6_264_373_090_639_825);
    let ir_real = lower_tree(&decode(&pid_real, &Limits::default(), None).unwrap()).unwrap();
    let init_real = nats(&[2, 3, 5, 7, 11, 13]);
    let hml_real = try_prove_hier_multiloc(&ir_real, &init_real, 0)
        .expect("PID 6264373090639825 MUST certify via MultiLocIts despite mid-pass x0==0");
    verify_hier_multiloc_cert(&ir_real, &init_real, 0, &hml_real).unwrap();
    let cert_real = ProofCertificate {
        pid: Some(pid_real.to_decimal_string()),
        width: ir_real.width,
        stop_var: 0,
        initial: init_real.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_real),
        axiom: ProofAxiom::HierarchicalMultiLocIts(hml_real),
    };
    let smt_real = export_smt2_region_theorem(&ir_real, &init_real, &cert_real).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt_real, "PID-6264373090639825-midpass");
    let lean_real = export_lean4_region_theorem(&ir_real, &init_real, &cert_real);
    assert_clean_lean4_and_verify_live(&lean_real, "PID-6264373090639825-midpass");

    // 2. Non-periodic variant where PeriodicOrbit does NOT apply:
    //    (0||1)                                        -- drops x0 to 0 before CALL!
    //    [2||3 (1,4||5) (5||1,4) (4|1|5) (5||1,4)]     -- x1 grows strictly via delta+guard!
    //    (1||0)                                        -- restores x0 > 0 in post-ops!
    //    (3||2)                                        -- restores timer x2!
    let nodes_np = vec![
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![1])),
        Node::Call {
            header: Row::new(smallvec![2], smallvec![], smallvec![3]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![1, 4], smallvec![], smallvec![5])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![1, 4])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![1], smallvec![5])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![1, 4])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
    ];
    let (pid_np, ord_np) = encode(&nodes_np, &Limits::default()).unwrap();
    let ir_np = lower_tree(&decode(&pid_np, &Limits::default(), None).unwrap()).unwrap();
    let raw_np = [2u64, 3, 5, 0, 7, 0];
    let init_np: Vec<Nat> = ord_np
        .iter()
        .map(|&o| Nat::from_u64(raw_np[o as usize]))
        .collect();
    let sv_np = ord_np.iter().position(|&o| o == 0).unwrap();

    let cert_np = prove_never_region_certificate(&ir_np, &init_np, sv_np, Some(&pid_np))
        .expect("non-periodic mid-pass drop L1 MUST prove Never");
    assert!(
        matches!(cert_np.axiom, ProofAxiom::HierarchicalMultiLocIts(_)),
        "expected HierarchicalMultiLocIts for non-periodic mid-pass drop, got {:?}",
        cert_np.axiom
    );
    verify_proof_region_certificate(&ir_np, &init_np, &cert_np).unwrap();

    let smt_np = export_smt2_region_theorem(&ir_np, &init_np, &cert_np).unwrap();
    assert_balanced_smt2_and_z3_unsat(&smt_np, "MidPassDrop-NonPeriodic");
    let lean_np = export_lean4_region_theorem(&ir_np, &init_np, &cert_np);
    assert_clean_lean4_and_verify_live(&lean_np, "MidPassDrop-NonPeriodic");
}

#[test]
fn adversarial_halting_l1_controls_and_tampered_multiloc_certs_rejected() {
    // 1. Halting control #1: real depth-1 PID 7,900,273 sv=0.
    let pid_h1 = Nat::from_u64(7_900_273);
    let ir_h1 = lower_tree(&decode(&pid_h1, &Limits::default(), None).unwrap()).unwrap();
    let init_h1 = nats(&[2, 1, 3, 7]);
    assert!(prove_never_region_certificate(&ir_h1, &init_h1, 0, Some(&pid_h1)).is_none());
    assert!(try_prove_hier_multiloc(&ir_h1, &init_h1, 0).is_none());

    // 2. Halting control #2: timer x0 consumed by CALL and never restored (halts at pass 1).
    let nodes_h2 = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![1]),
        body: vec![Node::Ordinary(Row::new(
            smallvec![2],
            smallvec![],
            smallvec![3],
        ))],
    }];
    let (pid_h2, ord_h2) = encode(&nodes_h2, &Limits::default()).unwrap();
    let ir_h2 = lower_tree(&decode(&pid_h2, &Limits::default(), None).unwrap()).unwrap();
    let raw_h2 = [4u64, 0, 1, 0];
    let init_h2: Vec<Nat> = ord_h2
        .iter()
        .map(|&o| Nat::from_u64(raw_h2[o as usize]))
        .collect();
    let sv_h2 = ord_h2.iter().position(|&o| o == 0).unwrap();
    assert!(prove_never_region_certificate(&ir_h2, &init_h2, sv_h2, Some(&pid_h2)).is_none());
    assert!(try_prove_hier_multiloc(&ir_h2, &init_h2, sv_h2).is_none());

    // 3. Halting control #3: CALL body drains x0 by 1 per pass (halts at pass 5).
    let nodes_h3 = vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![0, 2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![1])),
    ];
    let (pid_h3, ord_h3) = encode(&nodes_h3, &Limits::default()).unwrap();
    let ir_h3 = lower_tree(&decode(&pid_h3, &Limits::default(), None).unwrap()).unwrap();
    let raw_h3 = [5u64, 1, 1, 0, 0];
    let init_h3: Vec<Nat> = ord_h3
        .iter()
        .map(|&o| Nat::from_u64(raw_h3[o as usize]))
        .collect();
    let sv_h3 = ord_h3.iter().position(|&o| o == 0).unwrap();
    assert!(prove_never_region_certificate(&ir_h3, &init_h3, sv_h3, Some(&pid_h3)).is_none());
    assert!(try_prove_hier_multiloc(&ir_h3, &init_h3, sv_h3).is_none());

    // 4. Halting control #4: 2-guard CALL body drains x0 to 0 in 2 passes.
    let nodes_h4 = vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![5]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![0, 2], smallvec![3, 4], smallvec![6])),
                Node::Ordinary(Row::new(smallvec![6], smallvec![], smallvec![2])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![1])),
    ];
    let (pid_h4, ord_h4) = encode(&nodes_h4, &Limits::default()).unwrap();
    let ir_h4 = lower_tree(&decode(&pid_h4, &Limits::default(), None).unwrap()).unwrap();
    let raw_h4 = [2u64, 1, 1, 1, 1, 0, 0];
    let init_h4: Vec<Nat> = ord_h4
        .iter()
        .map(|&o| Nat::from_u64(raw_h4[o as usize]))
        .collect();
    let sv_h4 = ord_h4.iter().position(|&o| o == 0).unwrap();
    assert!(prove_never_region_certificate(&ir_h4, &init_h4, sv_h4, Some(&pid_h4)).is_none());
    assert!(try_prove_hier_multiloc(&ir_h4, &init_h4, sv_h4).is_none());

    // 5. Tampered HierMultiLocCerts MUST all be rejected!
    let pid_ok = Nat::from_u64(342_709_206_928_087);
    let ir_ok = lower_tree(&decode(&pid_ok, &Limits::default(), None).unwrap()).unwrap();
    let init_ok = nats(&[2, 3, 5, 7, 11]);
    let valid = prove_never_region_certificate(&ir_ok, &init_ok, 0, Some(&pid_ok)).unwrap();
    let ProofAxiom::HierarchicalMultiLocIts(ref valid_hml) = valid.axiom else {
        panic!("expected HierarchicalMultiLocIts");
    };
    let wrap = |hml: HierMultiLocCert| ProofCertificate {
        pid: valid.pid.clone(),
        width: valid.width,
        stop_var: valid.stop_var,
        initial: valid.initial.clone(),
        ops_count: valid.ops_count,
        axiom: ProofAxiom::HierarchicalMultiLocIts(hml),
    };

    // 5a. Wrong stop_var inside HierMultiLocCert.
    let mut t1 = valid_hml.clone();
    t1.stop_var = 1;
    assert_eq!(
        verify_proof_region_certificate(&ir_ok, &init_ok, &wrap(t1)),
        Err(ProofError::InvalidHierarchicalMultiLocCertificate)
    );

    // 5b. False-at-init invariant.
    let mut t2 = valid_hml.clone();
    t2.multiloc_cert = MultiLocCert::PerLocOctagon {
        per_loc_bounds: vec![vec![ItsLinIneq::new(vec![-1, 0, 0, 0, 0], -999)]; 3],
    };
    assert_eq!(
        verify_proof_region_certificate(&ir_ok, &init_ok, &wrap(t2)),
        Err(ProofError::InvalidHierarchicalMultiLocCertificate)
    );

    // 5c. Trivially-true invariant (fails safety exclusion at Outer).
    let mut t3 = valid_hml.clone();
    t3.multiloc_cert = MultiLocCert::PerLocOctagon {
        per_loc_bounds: vec![Vec::new(); 3],
    };
    assert_eq!(
        verify_proof_region_certificate(&ir_ok, &init_ok, &wrap(t3)),
        Err(ProofError::InvalidHierarchicalMultiLocCertificate)
    );

    // 5d. Non-safety certificate kind smuggled into HierMultiLocCert.
    let mut t4 = valid_hml.clone();
    t4.multiloc_cert = MultiLocCert::FinitePathTermination { max_steps: 1 };
    assert_eq!(
        verify_proof_region_certificate(&ir_ok, &init_ok, &wrap(t4)),
        Err(ProofError::InvalidHierarchicalMultiLocCertificate)
    );

    // 5e. Forged cert on halting program ir_h3.
    let forged = ProofCertificate {
        pid: Some(pid_h3.to_decimal_string()),
        width: ir_h3.width,
        stop_var: sv_h3,
        initial: init_h3.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_h3),
        axiom: ProofAxiom::HierarchicalMultiLocIts(HierMultiLocCert {
            stop_var: sv_h3,
            prefix_steps: 0,
            multiloc_cert: MultiLocCert::PerLocOctagon {
                per_loc_bounds: vec![
                    vec![ItsLinIneq::new(
                        {
                            let mut c = vec![0; ir_h3.width];
                            c[sv_h3] = -1;
                            c
                        },
                        -1,
                    )];
                    3
                ],
            },
        }),
    };
    assert_eq!(
        verify_proof_region_certificate(&ir_h3, &init_h3, &forged),
        Err(ProofError::InvalidHierarchicalMultiLocCertificate)
    );
}

#[test]
fn python_multiloc_formats_ari_and_chc_parsers_validate() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let py = r#"
import sys
sys.path.insert(0, sys.argv[1])
from benchmarks.challenges.multiloc_formats import (
    parse_ari_to_multiloc_spec,
    parse_chc_to_multiloc_spec,
)

ari = """
(format LCTRS)
(fun start (-> Int Int Loc))
(fun loop (-> Int Int Loc))
(fun done (-> Int Int Loc))
(entrypoint start)
(rule (start x y) (loop x y) :guard (and (>= x 0) (>= y 1)))
(rule (loop x y) (loop (- x 1) (+ y 1)) :guard (> x 0))
(rule (loop x y) (done x y) :guard (<= x 0))
"""
s_ari = parse_ari_to_multiloc_spec(ari)
assert s_ari["its"]["num_locs"] == 3
assert s_ari["its"]["num_vars"] == 2
assert s_ari["its"]["init_loc"] == 0
assert len(s_ari["its"]["rules"]) == 3
assert s_ari["mode"] == {"kind": "termination"}

chc = """
(set-logic HORN)
(declare-fun outer (Int Int) Bool)
(declare-fun incall (Int Int) Bool)
(declare-fun post (Int Int) Bool)
(assert (forall ((x Int) (y Int))
  (=> (and (= x 5) (= y 0)) (outer x y))))
(assert (forall ((x Int) (y Int))
  (=> (outer x y) (incall x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (incall x y) (>= x 1) (= xp (- x 1)) (= yp (+ y 1))) (incall xp yp))))
(assert (forall ((x Int) (y Int))
  (=> (and (incall x y) (<= x 0)) (post x y))))
(assert (forall ((x Int) (y Int) (xp Int) (yp Int))
  (=> (and (post x y) (= xp y) (= yp 0)) (outer xp yp))))
(assert (forall ((x Int) (y Int))
  (=> (and (outer x y) (= x 0)) false)))
(check-sat)
"""
s_chc = parse_chc_to_multiloc_spec(chc)
assert s_chc["its"]["num_locs"] == 3
assert s_chc["its"]["num_vars"] == 2
assert s_chc["its"]["init_loc"] == 0
assert len(s_chc["its"]["rules"]) == 4
assert s_chc["mode"]["kind"] == "safety"
assert s_chc["mode"]["bad_loc"] == 0
assert len(s_chc["mode"]["bad_guard"]["ineqs"]) == 2
print("OK")
"#;
    let output = Command::new("python")
        .arg("-B")
        .arg("-c")
        .arg(py)
        .arg(&repo_root)
        .output()
        .expect("spawn python for multiloc_formats");
    assert!(
        output.status.success(),
        "multiloc_formats test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "OK");
}
