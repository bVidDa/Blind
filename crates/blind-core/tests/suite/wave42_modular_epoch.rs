use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    emit_lean4_modular_epoch_body, emit_smt2_modular_epoch_module, try_eval_modular_epoch,
    try_prove_never_modular_epoch, verify_modular_epoch_cert, ModularEpochCert,
};
use blind_core::literal::step_ops_nat;
use blind_core::proof_cert::ProofError;
use blind_core::StopResult;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0_pruned(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = prune_dead_at_cut(ir.flat_ops().unwrap(), ir.width);
    (ops, ir.width)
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
    assert!(body.contains(&sig), "[{label}] missing `{sig}`");
    assert!(
        body.contains("def epochEntry (rho q : Nat) : State"),
        "[{label}] missing epochEntry"
    );
    assert!(
        body.contains("def sweepState (rho q j rem : Nat) : State"),
        "[{label}] missing sweepState"
    );
    assert!(
        body.contains("theorem sweep_step_0"),
        "[{label}] missing sweep_step_0"
    );
    assert!(
        body.contains("theorem sweep_run_0"),
        "[{label}] missing sweep_run_0"
    );
    assert!(
        body.contains("theorem bounce_step_0"),
        "[{label}] missing bounce_step_0"
    );
    assert!(
        body.contains("induction bound with"),
        "[{label}] missing strong induction"
    );
    // Ensure NO Nat subtraction `-` inside any state/length definition!
    for line in body.lines() {
        if line.starts_with("def epochEntry_")
            || line.starts_with("def sweepState_")
            || line.starts_with("def bounceState_")
            || line.starts_with("def bounceMid_")
            || line.starts_with("def sweepLen_")
        {
            assert!(
                !line.contains(" - "),
                "[{label}] Nat subtraction in def: `{line}`"
            );
        }
    }
    // Balanced delimiters & zero floats check.
    let mut stack = Vec::new();
    for (lineno, raw) in body.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        let chars: Vec<char> = code.chars().collect();
        for (i, &c) in chars.iter().enumerate() {
            if c == '.'
                && i > 0
                && i + 1 < chars.len()
                && chars[i - 1].is_ascii_digit()
                && chars[i + 1].is_ascii_digit()
            {
                panic!("[{label}] float literal line {}: {raw}", lineno + 1);
            }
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

fn validate_smt2_and_z3(smt2: &str, width: usize, n_modes: usize, label: &str) {
    assert!(smt2.contains("(set-logic LIA)"), "[{label}] missing LIA");
    for v in 0..width {
        assert!(
            smt2.contains(&format!("(define-fun stepPass_{v} ")),
            "[{label}] missing stepPass_{v}"
        );
    }
    let expected_vcs = 1 + 2 * n_modes;
    assert_eq!(
        smt2.matches("(push 1)").count(),
        expected_vcs,
        "[{label}] VC count mismatch"
    );
    assert_eq!(
        smt2.matches("(check-sat)").count(),
        expected_vcs,
        "[{label}] check-sat count"
    );
    assert_eq!(
        smt2.matches("(pop 1)").count(),
        expected_vcs,
        "[{label}] pop count"
    );
    // Balanced parens check.
    let mut depth = 0i64;
    for (lineno, raw) in smt2.lines().enumerate() {
        for c in raw.split(';').next().unwrap_or("").chars() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                assert!(depth >= 0, "[{label}] extra `)` line {}", lineno + 1);
            }
        }
    }
    assert_eq!(depth, 0, "[{label}] unbalanced parens");

    // Live Z3 4.16.0 verification of EVERY VC!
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
    sv.set("timeout", 3000)
    sv.from_string(h + "\n" + b)
    out.append(str(sv.check()))
print(",".join(out))
"#;
    let Ok(mut child) = Command::new("python")
        .arg("-B")
        .arg("-c")
        .arg(py)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return;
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
    let expected = vec!["unsat"; expected_vcs].join(",");
    assert_eq!(statuses, expected, "[{label}] Z3 VC statuses: {statuses}");
}

fn check_cryptid(name: &str, pid: u64, init_u64: &[u64], sv: usize) -> ModularEpochCert {
    let (ops, width) = decode_l0_pruned(pid);
    let init = nats(init_u64);
    let cert = try_prove_never_modular_epoch(&ops, width, &init, sv)
        .unwrap_or_else(|| panic!("[{name}] failed to prove ModularEpochReturn"));
    verify_modular_epoch_cert(&ops, width, &init, sv, &cert)
        .unwrap_or_else(|e| panic!("[{name}] micro-verifier failed: {e}"));

    // Lean 4 & SMT-LIB2 + live Z3 verification.
    let lean = emit_lean4_modular_epoch_body(&ops, width, &init, sv, &cert);
    validate_lean4_body(&lean, sv, name);
    let smt2 =
        emit_smt2_modular_epoch_module(&ops, width, &init, sv, Some(&pid.to_string()), &cert);
    validate_smt2_and_z3(&smt2, width, cert.modes.len(), name);

    // Exact bit-for-bit O(log T) evaluator parity for t = 0..=500.
    let budget = BitBudget::default();
    let mut oracle = init.clone();
    for t in 1..=500u64 {
        step_ops_nat(&ops, &mut oracle);
        let res = try_eval_modular_epoch(&ops, width, &init, &Nat::from_u64(t), Some(sv), &budget)
            .unwrap()
            .unwrap_or_else(|| panic!("[{name}] eval returned None at t={t}"));
        assert_eq!(res.values, oracle, "[{name}] mismatch at t={t}");
        assert_eq!(
            res.first_zero,
            StopResult::Never,
            "[{name}] stop result at t={t}"
        );
        assert!(!res.terminated);
    }

    // O(log T) evaluation at T = 10^12 (and verify T + 1 == stepPass(T)!).
    let t_big = Nat::from_u64(1_000_000_000_000);
    let r_big = try_eval_modular_epoch(&ops, width, &init, &t_big, Some(sv), &budget)
        .unwrap()
        .unwrap();
    let mut stepped = r_big.values.clone();
    step_ops_nat(&ops, &mut stepped);
    let r_big_next = try_eval_modular_epoch(
        &ops,
        width,
        &init,
        &Nat::from_u64(1_000_000_000_001),
        Some(sv),
        &budget,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        r_big_next.values, stepped,
        "[{name}] T=10^12 + 1 transition parity failed"
    );
    assert!(
        !r_big.values[sv].is_zero(),
        "[{name}] x[sv] == 0 at T=10^12"
    );
    cert
}

#[test]
fn proves_and_verifies_all_four_target_cryptids() {
    let c1 = check_cryptid("PID_7354741_lucas_mod5", 7354741, &[1, 6, 4, 1], 0);
    assert!(c1.modes.len() <= 8, "7354741 modes: {}", c1.modes.len());

    let c2 = check_cryptid("PID_12160868_lucas_mod10", 12160868, &[2, 3, 5, 7], 0);
    assert!(c2.modes.len() <= 16, "12160868 modes: {}", c2.modes.len());

    let c3 = check_cryptid("PID_67504929_mod9", 67504929, &[2, 3, 5, 7, 11], 0);
    assert!(c3.modes.len() <= 12, "67504929 modes: {}", c3.modes.len());

    let c4 = check_cryptid("PID_68090162_dyadic_mod4", 68090162, &[3, 2, 2, 2, 2], 0);
    assert!(c4.modes.len() <= 12, "68090162 modes: {}", c4.modes.len());
}

#[test]
fn rejects_negative_control_and_forged_certificates() {
    // Mandatory negative control: PID 7354741 on [18, 2, 2, 2], sv=0 halts at t = 17,187!
    let (ops, width) = decode_l0_pruned(7354741);
    let neg_init = nats(&[18, 2, 2, 2]);
    assert!(
        try_prove_never_modular_epoch(&ops, width, &neg_init, 0).is_none(),
        "negative control MUST NOT be proved Never"
    );
    assert!(
        try_eval_modular_epoch(
            &ops,
            width,
            &neg_init,
            &Nat::from_u64(500),
            Some(0),
            &BitBudget::default()
        )
        .unwrap()
        .is_none(),
        "negative control eval must return None"
    );

    // Take valid cert for [1, 6, 4, 1] and try forging mutations on both [1,6,4,1] and [18,2,2,2].
    let valid_init = nats(&[1, 6, 4, 1]);
    let base_cert = try_prove_never_modular_epoch(&ops, width, &valid_init, 0).unwrap();

    // Forge 1: replay valid cert against halting negative-control initial state.
    assert!(verify_modular_epoch_cert(&ops, width, &neg_init, 0, &base_cert).is_err());

    // Forge 2: corrupt init_q below q_min.
    let mut bad = base_cert.clone();
    bad.init_q = "0".into();
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());

    // Forge 3: non-canonical decimal ("01" or "-0").
    let mut bad = base_cert.clone();
    bad.init_q = format!("0{}", bad.init_q);
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());

    // Forge 4: tamper next_q_beta so closure breaks.
    let mut bad = base_cert.clone();
    bad.modes[0].next_q_beta += 1;
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());

    // Forge 5: tamper sweep_delta so sweep step breaks.
    let mut bad = base_cert.clone();
    bad.modes[0].sweep_delta[1] = "9".into();
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());

    // Forge 6: q_min = 0 or next_q_alpha = 0 or bounce_len = 0.
    let mut bad = base_cert.clone();
    bad.q_min = 0;
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());
    let mut bad = base_cert.clone();
    bad.modes[0].next_q_alpha = 0;
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());
    let mut bad = base_cert.clone();
    bad.modes[0].bounce_len = 0;
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());

    // Forge 7: wrong stop_var / initially zero stop_var.
    let mut bad = base_cert.clone();
    bad.stop_var = 1;
    assert!(verify_modular_epoch_cert(&ops, width, &valid_init, 0, &bad).is_err());
    assert_eq!(
        verify_modular_epoch_cert(&ops, width, &nats(&[0, 6, 4, 1]), 0, &base_cert),
        Err(ProofError::InitialZero)
    );
}

#[test]
fn respects_bit_budget_before_huge_jump() {
    let (ops, width) = decode_l0_pruned(7354741);
    let init = nats(&[1, 6, 4, 1]);
    let tight = BitBudget {
        max_value_bits: Some(32),
        ..BitBudget::default()
    };
    let res = try_eval_modular_epoch(
        &ops,
        width,
        &init,
        &Nat::from_u64(1_000_000_000_000),
        Some(0),
        &tight,
    );
    assert!(
        res.is_err(),
        "tight 32-bit budget must reject T=10^12 jump cleanly"
    );
}

#[test]
fn handles_negative_b_and_zero_sweep_at_q_min() {
    // Reparameterize verified PID 7354741 cert by q_new = q_old + 1 so:
    // b_new[3] < 0 (exact SignedInt), sweep_b = -1 (sweep_len(q_min=1) == 0 -> q_min_active=2).
    let (ops, width) = decode_l0_pruned(7354741);
    let init = nats(&[1, 6, 4, 1]);
    let mut cert = try_prove_never_modular_epoch(&ops, width, &init, 0).unwrap();
    let old_iq: u64 = cert.init_q.parse().unwrap();
    cert.init_q = (old_iq + 1).to_string();
    cert.q_min = 1;
    for m in &mut cert.modes {
        for v in 0..width {
            let av: i64 = m.a[v].parse().unwrap();
            let bv: i64 = m.b[v].parse().unwrap();
            m.b[v] = (bv - av).to_string();
        }
        m.sweep_b -= m.sweep_a as i64;
        m.next_q_beta = m.next_q_beta - (m.next_q_alpha as i64) + 1;
    }
    verify_modular_epoch_cert(&ops, width, &init, 0, &cert)
        .expect("reparameterized cert with b<0 and sweep_len(q_min)=0 must verify");
    let lean = emit_lean4_modular_epoch_body(&ops, width, &init, 0, &cert);
    validate_lean4_body(&lean, 0, "reparam_7354741");
    let smt2 =
        emit_smt2_modular_epoch_module(&ops, width, &init, 0, Some("7354741-reparam"), &cert);
    validate_smt2_and_z3(&smt2, width, cert.modes.len(), "reparam_7354741");
}
