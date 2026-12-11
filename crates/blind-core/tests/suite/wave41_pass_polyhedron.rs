use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::l0::{
    emit_lean4_pass_linear_body, emit_smt2_pass_linear_spec, try_prove_never_octagon,
    try_prove_never_pass_linear, verify_pass_linear_cert, PassLinearInvariantCert,
};
use blind_core::proof_cert::ProofError;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn nat_dec(s: &str) -> Nat {
    Nat::from_decimal_str(s).unwrap()
}

fn validate_lean4_body(body: &str, sv: usize, label: &str) {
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
            !body.contains(bad),
            "[{label}] forbidden token `{bad}`:\n{body}"
        );
    }
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(body.contains(&sig), "[{label}] missing `{sig}`:\n{body}");
    assert!(
        body.contains("def Inv (st : State) : Prop :="),
        "[{label}] missing `def Inv`"
    );
    assert!(
        body.contains("theorem inv_init"),
        "[{label}] missing `inv_init`"
    );
    assert!(
        body.contains("theorem inv_step"),
        "[{label}] missing `inv_step`"
    );
    assert!(
        body.contains("theorem inv_pos"),
        "[{label}] missing `inv_pos`"
    );
    // Ensure `def Inv` contains ZERO Nat subtraction `-` (no underflow patterns!).
    let inv_line = body
        .lines()
        .skip_while(|l| !l.starts_with("def Inv "))
        .nth(1)
        .expect("Inv body line");
    assert!(
        !inv_line.contains(" - "),
        "[{label}] Nat subtraction inside def Inv: `{inv_line}`"
    );
    // Balanced delimiters check.
    let mut stack = Vec::new();
    for (lineno, raw) in body.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        for c in code.chars() {
            match c {
                '(' | '{' | '[' | '⟨' => stack.push(c),
                ')' => assert_eq!(
                    stack.pop(),
                    Some('('),
                    "[{label}] unmatched `)` line {}",
                    lineno + 1
                ),
                '}' => assert_eq!(
                    stack.pop(),
                    Some('{'),
                    "[{label}] unmatched `}}` line {}",
                    lineno + 1
                ),
                ']' => assert_eq!(
                    stack.pop(),
                    Some('['),
                    "[{label}] unmatched `]` line {}",
                    lineno + 1
                ),
                '⟩' => assert_eq!(
                    stack.pop(),
                    Some('⟨'),
                    "[{label}] unmatched `⟩` line {}",
                    lineno + 1
                ),
                _ => {}
            }
        }
    }
    assert!(stack.is_empty(), "[{label}] unclosed delimiters: {stack:?}");
}

fn validate_smt2_script(smt2: &str, label: &str) {
    assert!(
        smt2.contains("(set-logic LIA)"),
        "[{label}] missing LIA logic"
    );
    assert!(smt2.contains("(define-fun Inv"), "[{label}] missing Inv");
    assert_eq!(
        smt2.matches("(push 1)").count(),
        3,
        "[{label}] expected 3 VCs"
    );
    assert_eq!(
        smt2.matches("(check-sat)").count(),
        3,
        "[{label}] expected 3 check-sats"
    );
    assert_eq!(
        smt2.matches("(pop 1)").count(),
        3,
        "[{label}] expected 3 pops"
    );
}

fn assert_z3_unsat_all_vcs(smt2: &str, label: &str) {
    use std::io::Write;
    use std::process::{Command, Stdio};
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
out = []
for b in blocks:
    sv = z3.Solver()
    sv.set("timeout", 2000)
    sv.from_string(h + "\n" + b)
    out.append(str(sv.check()))
print(",".join(out))
"#;
    let Ok(mut child) = Command::new("python")
        .arg("-c")
        .arg(py)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return; // skip live z3 if python unavailable
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(smt2.as_bytes());
    }
    let output = child.wait_with_output().unwrap();
    if !output.status.success() {
        let err = String::from_utf8_lossy(&output.stderr);
        if err.contains("No module named 'z3'") {
            return;
        }
        panic!("[{label}] python z3 failed: {err}");
    }
    let statuses = String::from_utf8_lossy(&output.stdout).trim().to_string();
    assert_eq!(
        statuses, "unsat,unsat,unsat",
        "[{label}] Z3 VC statuses: {statuses}\n{smt2}"
    );
}

fn t_weighted_2x_y_ops() -> Vec<CompactOp> {
    vec![
        op(&[0, 2], &[1], &[3]),
        op(&[3], &[], &[2]),
        op(&[1, 2], &[], &[3]),
        op(&[3], &[], &[2]),
        op(&[1, 2], &[], &[3]),
        op(&[3], &[], &[2]),
    ]
}

fn t_rev_ops() -> Vec<CompactOp> {
    vec![
        op(&[0, 2], &[], &[4]),
        op(&[4], &[], &[1, 2]),
        op(&[1, 3], &[], &[5]),
        op(&[5], &[], &[0, 3]),
    ]
}

fn t_cat3_ops() -> Vec<CompactOp> {
    vec![
        op(&[0, 3], &[], &[6]),
        op(&[6], &[], &[1, 3]),
        op(&[1, 4], &[], &[6]),
        op(&[6], &[], &[2, 4]),
        op(&[2, 5], &[], &[6]),
        op(&[6], &[], &[0, 5]),
    ]
}

fn t_relu_abs_drift_ops() -> Vec<CompactOp> {
    vec![
        op(&[0], &[], &[4, 5]),
        op(&[5], &[], &[4]),
        op(&[1], &[], &[5, 6]),
        op(&[6], &[], &[1]),
        op(&[4, 5], &[], &[3]),
        op(&[4], &[], &[0]),
        op(&[5], &[], &[0]),
        op(&[2], &[], &[0, 6]),
        op(&[6], &[], &[2]),
        op(&[2], &[], &[1, 6]),
        op(&[6], &[], &[2]),
    ]
}

#[test]
fn bench1_weighted_2x_y_raw_and_canonical_pid_397687403363392() {
    // Raw ordering: even init (100000, 150000, 1, 0) & odd init (100000, 150001, 1, 0)
    let ops = t_weighted_2x_y_ops();
    for (label, init) in [
        ("weighted_2x_y_even", nats(&[100_000, 150_000, 1, 0])),
        ("weighted_2x_y_odd", nats(&[100_000, 150_001, 1, 0])),
    ] {
        let cert = try_prove_never_pass_linear(&ops, 4, &init, 0)
            .unwrap_or_else(|| panic!("{label}: expected PassLinearInvariantCert"));
        verify_pass_linear_cert(&ops, 4, &init, 0, &cert).unwrap();
        let lean = emit_lean4_pass_linear_body(&ops, 4, &init, 0, &cert);
        validate_lean4_body(&lean, 0, label);
        let smt2 = emit_smt2_pass_linear_spec(&ops, 4, &init, 0, &cert);
        validate_smt2_script(&smt2, label);
        assert_z3_unsat_all_vcs(&smt2, label);
    }

    // Canonical encoded PID 397687403363392
    let node = |s: &[u32], g: &[u32], t: &[u32]| {
        Node::Ordinary(Row {
            sources: s.iter().copied().collect(),
            guards: g.iter().copied().collect(),
            targets: t.iter().copied().collect(),
        })
    };
    let tree = vec![
        node(&[0, 2], &[1], &[3]),
        node(&[3], &[], &[2]),
        node(&[1, 2], &[], &[3]),
        node(&[3], &[], &[2]),
        node(&[1, 2], &[], &[3]),
        node(&[3], &[], &[2]),
    ];
    let (pid, order) = encode(&tree, &Limits::l0()).unwrap();
    assert_eq!(pid.to_decimal_string(), "397687403363392");
    let raw_init = [100_000u64, 150_000, 1, 0];
    let canon_init: Vec<Nat> = order
        .iter()
        .map(|&orig| Nat::from_u64(raw_init[orig as usize]))
        .collect();
    let canon_sv = order.iter().position(|&orig| orig == 0).unwrap();
    let nodes = decode(&pid, &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let canon_ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    let cert = try_prove_never_pass_linear(&canon_ops, ir.width, &canon_init, canon_sv)
        .expect("PID 397687403363392 must certify");
    verify_pass_linear_cert(&canon_ops, ir.width, &canon_init, canon_sv, &cert).unwrap();
    let lean = emit_lean4_pass_linear_body(&canon_ops, ir.width, &canon_init, canon_sv, &cert);
    validate_lean4_body(&lean, canon_sv, "pid_397687403363392");
    let smt2 = emit_smt2_pass_linear_spec(&canon_ops, ir.width, &canon_init, canon_sv, &cert);
    validate_smt2_script(&smt2, "pid_397687403363392");
    assert_z3_unsat_all_vcs(&smt2, "pid_397687403363392");
}

#[test]
fn bench2_frontier_crn_rev_huge_eq_1e18() {
    let ops = t_rev_ops();
    let init = vec![
        nat_dec("1000000000000000000"),
        Nat::from_u64(50),
        Nat::from_u64(7),
        Nat::from_u64(5),
        Nat::ZERO,
        Nat::ZERO,
    ];
    let cert = try_prove_never_pass_linear(&ops, 6, &init, 0)
        .expect("frontier_crn_rev_huge_eq must certify");
    verify_pass_linear_cert(&ops, 6, &init, 0, &cert).unwrap();
    let lean = emit_lean4_pass_linear_body(&ops, 6, &init, 0, &cert);
    validate_lean4_body(&lean, 0, "frontier_crn_rev_huge_eq");
    let smt2 = emit_smt2_pass_linear_spec(&ops, 6, &init, 0, &cert);
    validate_smt2_script(&smt2, "frontier_crn_rev_huge_eq");
    assert_z3_unsat_all_vcs(&smt2, "frontier_crn_rev_huge_eq");
}

#[test]
fn bench3_frontier_crn_cat3_huge_cycle_1e18() {
    let ops = t_cat3_ops();
    let init = vec![
        nat_dec("1000000000000000003"),
        nat_dec("1000000000000000007"),
        nat_dec("1000000000000000011"),
        Nat::from_u64(5),
        Nat::from_u64(3),
        Nat::from_u64(7),
        Nat::ZERO,
    ];
    let cert = try_prove_never_pass_linear(&ops, 7, &init, 0)
        .expect("frontier_crn_cat3_huge_cycle must certify");
    verify_pass_linear_cert(&ops, 7, &init, 0, &cert).unwrap();
    let lean = emit_lean4_pass_linear_body(&ops, 7, &init, 0, &cert);
    validate_lean4_body(&lean, 0, "frontier_crn_cat3_huge_cycle");
    let smt2 = emit_smt2_pass_linear_spec(&ops, 7, &init, 0, &cert);
    validate_smt2_script(&smt2, "frontier_crn_cat3_huge_cycle");
    assert_z3_unsat_all_vcs(&smt2, "frontier_crn_cat3_huge_cycle");
}

#[test]
fn bench4_frontier_relu_abs_drift() {
    let ops = t_relu_abs_drift_ops();
    let init = nats(&[3, 5, 1, 0, 0, 0, 0]);
    let cert = try_prove_never_pass_linear(&ops, 7, &init, 0)
        .expect("frontier_relu_abs_drift must certify");
    verify_pass_linear_cert(&ops, 7, &init, 0, &cert).unwrap();
    let lean = emit_lean4_pass_linear_body(&ops, 7, &init, 0, &cert);
    validate_lean4_body(&lean, 0, "frontier_relu_abs_drift");
    let smt2 = emit_smt2_pass_linear_spec(&ops, 7, &init, 0, &cert);
    validate_smt2_script(&smt2, "frontier_relu_abs_drift");
    assert_z3_unsat_all_vcs(&smt2, "frontier_relu_abs_drift");
}

#[test]
fn prefix_transient_step_certified_and_z3_verified() {
    // t_weighted_2x_y with x2 = 0, x3 = 1 initially: step 1 drains x3 -> x2 = 1, x3 = 0.
    let ops = t_weighted_2x_y_ops();
    let init = nats(&[100_000, 150_000, 0, 1]);
    let cert = try_prove_never_pass_linear(&ops, 4, &init, 0)
        .expect("transient x2=0,x3=1 must certify via prefix_steps");
    assert!(cert.prefix_steps >= 1);
    verify_pass_linear_cert(&ops, 4, &init, 0, &cert).unwrap();
    let lean = emit_lean4_pass_linear_body(&ops, 4, &init, 0, &cert);
    validate_lean4_body(&lean, 0, "prefix_transient");
    let smt2 = emit_smt2_pass_linear_spec(&ops, 4, &init, 0, &cert);
    validate_smt2_script(&smt2, "prefix_transient");
    assert_z3_unsat_all_vcs(&smt2, "prefix_transient");
}

#[test]
fn adversarial_soundness_halting_and_forged_certificates_rejected() {
    // 1. Halting t_weighted_2x_y: 2*x0 - x1 == 0 -> halts at t = 5
    let w_ops = t_weighted_2x_y_ops();
    assert!(try_prove_never_pass_linear(&w_ops, 4, &nats(&[5, 10, 1, 0]), 0).is_none());
    // 2. Halting t_weighted_2x_y: 2*x0 - x1 < 0 -> halts at t = 5
    assert!(try_prove_never_pass_linear(&w_ops, 4, &nats(&[5, 12, 1, 0]), 0).is_none());
    // 3. Halting CRN rev: kr = 0, A = 3 < kf = 7 -> A hits 0 at t = 1
    let r_ops = t_rev_ops();
    assert!(try_prove_never_pass_linear(&r_ops, 6, &nats(&[3, 0, 7, 0, 0, 0]), 0).is_none());
    // 4. Halting ReLU abs drift: bias x2 = 0, 2*3 - 6 = 0 -> x0 hits 0 at t = 1
    let relu_ops = t_relu_abs_drift_ops();
    assert!(try_prove_never_pass_linear(&relu_ops, 7, &nats(&[3, 6, 0, 0, 0, 0, 0]), 0).is_none());

    // 5. Forged certificate mutations on a real valid cert MUST ALL be rejected!
    let init = nats(&[100_000, 150_000, 1, 0]);
    let good: PassLinearInvariantCert = try_prove_never_pass_linear(&w_ops, 4, &init, 0).unwrap();
    verify_pass_linear_cert(&w_ops, 4, &init, 0, &good).unwrap();

    // 5a. Forged denom == 0 on safety_witness
    let mut bad = good.clone();
    bad.safety_witness.denom = "0".into();
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5b. Forged denom == 0 on a feasible branch
    let mut bad = good.clone();
    let feas_b = bad
        .step_witnesses
        .iter()
        .position(|bw| bw[0].denom != "0")
        .unwrap();
    bad.step_witnesses[feas_b][0].denom = "0".into();
    bad.step_witnesses[feas_b][0].slack = "1".into();
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5c. Negative multiplier string
    let mut bad = good.clone();
    bad.safety_witness.inv_mults[0] = "-1".into();
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5d. Missing branch in step_witnesses
    let mut bad = good.clone();
    bad.step_witnesses.pop();
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5e. Wrong slack
    let mut bad = good.clone();
    bad.safety_witness.slack = "999999999".into();
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5f. Wrong active_branches count
    let mut bad = good.clone();
    bad.active_branches += 1;
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &init, 0, &bad),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5g. Reusing good cert against halting initial state
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &nats(&[5, 10, 1, 0]), 0, &good),
        Err(ProofError::InvalidFarkasCertificate)
    );

    // 5h. Initial stop_var == 0
    assert_eq!(
        verify_pass_linear_cert(&w_ops, 4, &nats(&[0, 10, 1, 0]), 0, &good),
        Err(ProofError::InitialZero)
    );
}

#[test]
fn octagon_op_cap_lifted_above_24_up_to_36() {
    // 28-op L0 program (14 pairs of copy-restore + guarded countdown): exceeds old 24-op cap, <= 36.
    let mut ops = vec![
        op(&[0, 2], &[1], &[3]),
        op(&[3], &[], &[2]),
        op(&[1, 2], &[], &[4]),
        op(&[4], &[], &[2]),
    ];
    for _ in 0..12 {
        ops.push(op(&[2], &[], &[5]));
        ops.push(op(&[5], &[], &[2]));
    }
    assert_eq!(ops.len(), 28);
    let init = nats(&[100, 50, 1, 0, 0, 0]);
    let oct = try_prove_never_octagon(&ops, 6, &init, 0)
        .expect("28-op countdown must now certify under lifted 36-op octagon cap");
    assert_eq!(oct.stop_var, 0);
}
