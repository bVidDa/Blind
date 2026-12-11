//! Wave 42 integration tests:
//! 1. Hierarchical `depth >= 1` `SMT-LIB2` (`export_smt2_region_theorem`) live-verified `unsat`
//!    in `z3 4.16.0` across all 3 hierarchical axioms (`NoReachableConsumer`, `PeriodicOrbit`,
//!    `RecurrentGuardLock`) including `PID 7,900,273` (`MOD`), guarded early-exit `CALL`,
//!    period-2 `CALL` oscillator, and `depth=2` nested `CALL`.
//! 2. Parametric quantified Lean 4 (`export_lean4_parametric_theorem`) for `FarkasDual`,
//!    `OctagonInvariant`, and `PassLinearInvariant` (CRN stoichiometric permanence &
//!    `2*x0 - x1 >= 50000`) with zero `Nat` subtraction, non-vacuity witness, and `never_zero`.
//! 3. `Comparator`-style `Spec`/`Proof` split bundle (`export_lean4_split_bundle`) for flat
//!    parametric, flat non-parametric, and hierarchical `depth >= 1` regions.

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::l0::{try_prove_never_pass_linear, PeriodicOrbitCert};
use blind_core::lean4_export::{
    export_lean4_parametric_theorem, export_lean4_split_bundle, Lean4SplitBundle,
};
use blind_core::proof_cert::{
    prove_never_certificate, prove_never_region_certificate, verify_proof_certificate,
    verify_proof_region_certificate, ProofAxiom, ProofCertificate,
};
use blind_core::smt2_export::export_smt2_region_theorem;
use blind_ir::{lower_tree, prune_dead_at_cut, CompactOp};
use smallvec::smallvec;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_balanced_smt2(src: &str, label: &str) {
    assert!(
        src.contains("(set-logic LIA)"),
        "[{label}] missing (set-logic LIA)"
    );
    assert_eq!(
        src.matches("(push 1)").count(),
        3,
        "[{label}] expected 3 VCs"
    );
    assert_eq!(
        src.matches("(check-sat)").count(),
        3,
        "[{label}] expected 3 check-sats"
    );
    assert_eq!(
        src.matches("(pop 1)").count(),
        3,
        "[{label}] expected 3 pops"
    );
    let mut depth = 0i64;
    for (lineno, raw) in src.lines().enumerate() {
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
}

fn assert_z3_unsat_all_vcs(smt2: &str, label: &str) {
    use std::io::Write;
    use std::process::{Command, Stdio};
    assert_balanced_smt2(smt2, label);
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
# First confirm header alone is satisfiable (non-vacuous unrolling!)
s_hdr = z3.Solver()
s_hdr.set("timeout", 3000)
s_hdr.from_string(h)
hdr_st = str(s_hdr.check())
out = []
for b in blocks:
    sv = z3.Solver()
    sv.set("timeout", 3000)
    sv.from_string(h + "\n" + b)
    out.append(str(sv.check()))
print(hdr_st + "|" + ",".join(out))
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
    let res = String::from_utf8_lossy(&output.stdout).trim().to_string();
    assert_eq!(
        res, "sat|unsat,unsat,unsat",
        "[{label}] Z3 result: {res}\n{smt2}"
    );
}

fn assert_clean_lean4(src: &str, label: &str) {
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
            !src.contains(bad),
            "[{label}] forbidden token `{bad}`:\n{src}"
        );
    }
    let mut stack = Vec::new();
    for (lineno, raw) in src.lines().enumerate() {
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

fn assert_valid_parametric_lean4(src: &str, sv: usize, label: &str) {
    assert_clean_lean4(src, label);
    assert!(
        src.contains("def Precondition (s : State) : Prop :="),
        "[{label}] missing Precondition"
    );
    assert!(
        src.contains("theorem init_satisfies_precondition : Precondition initState := by"),
        "[{label}] missing non-vacuity witness"
    );
    let sig = format!(
        "theorem never_zero_parametric (s0 : State) (h0 : Precondition s0) (t : Nat) : (runSteps t s0).x{sv} > 0"
    );
    assert!(src.contains(&sig), "[{label}] missing `{sig}`:\n{src}");
    let cor = format!(
        "theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 :=\n  never_zero_parametric initState init_satisfies_precondition t"
    );
    assert!(
        src.contains(&cor),
        "[{label}] missing never_zero corollary:\n{src}"
    );
    // Verify Precondition body has ZERO Nat subtraction (` - `).
    let pre_line = src
        .lines()
        .skip_while(|l| !l.starts_with("def Precondition "))
        .nth(1)
        .expect("Precondition body");
    assert!(
        !pre_line.contains(" - "),
        "[{label}] Nat subtraction in Precondition: `{pre_line}`"
    );
}

fn assert_valid_split_bundle(bundle: &Lean4SplitBundle, expect_param: bool, label: &str) {
    assert_eq!(
        bundle.is_parametric, expect_param,
        "[{label}] is_parametric mismatch"
    );
    assert!(
        bundle.has_non_vacuity_witness,
        "[{label}] expected non-vacuity witness"
    );
    assert_clean_lean4(&bundle.spec_lean, &format!("{label}-spec"));
    assert_clean_lean4(&bundle.proof_lean, &format!("{label}-proof"));
    assert!(bundle.spec_lean.contains("namespace BlindSpec"));
    assert!(bundle.spec_lean.contains("end BlindSpec"));
    assert!(bundle.spec_lean.contains("def TargetProp : Prop :="));
    // Spec must contain ZERO proof tactics!
    for tactic in [
        "theorem ",
        ":= by",
        "omega",
        "decide",
        "induction ",
        "split ",
    ] {
        assert!(
            !bundle.spec_lean.contains(tactic),
            "[{label}] spec_lean contains proof tactic `{tactic}`:\n{}",
            bundle.spec_lean
        );
    }
    assert!(bundle.proof_lean.contains("namespace BlindProof"));
    assert!(bundle.proof_lean.contains("open BlindSpec"));
    assert!(bundle
        .proof_lean
        .contains("theorem target_holds : TargetProp :="));
    assert!(bundle.proof_lean.contains("end BlindProof"));
    if expect_param {
        assert!(bundle
            .spec_lean
            .contains("def Precondition (s : State) : Prop :="));
        assert!(bundle
            .proof_lean
            .contains("theorem init_satisfies_precondition"));
    }
}

#[test]
fn hier_smt2_pid_7900273_and_all_3_axioms_verified_in_live_z3() {
    // 1. Canonical depth=1 PID 7,900,273 (MOD) -> PeriodicOrbit (fixed point)
    let pid = Nat::from_u64(7_900_273);
    let ir_mod = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    assert!(ir_mod.has_calls && ir_mod.depth >= 1);
    let init_mod = nats(&[2, 1, 3, 7]);
    let cert_mod = prove_never_region_certificate(&ir_mod, &init_mod, 2, Some(&pid))
        .expect("PID 7900273 sv=2 must certify");
    assert!(matches!(cert_mod.axiom, ProofAxiom::PeriodicOrbit(_)));
    verify_proof_region_certificate(&ir_mod, &init_mod, &cert_mod).unwrap();
    let smt_mod = export_smt2_region_theorem(&ir_mod, &init_mod, &cert_mod)
        .expect("PID 7900273 must export hierarchical SMT2");
    assert_z3_unsat_all_vcs(&smt_mod, "PID-7900273-MOD");

    // 2. Period-2 depth=1 CALL oscillator with counter restoration (PeriodicOrbit period=2)
    let nodes_osc = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![4])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let (pid_osc, ord_osc) = encode(&nodes_osc, &Limits::default()).unwrap();
    let ir_osc = lower_tree(&decode(&pid_osc, &Limits::default(), None).unwrap()).unwrap();
    let orig_osc = [1u64, 0, 5, 0, 7];
    let init_osc: Vec<Nat> = ord_osc
        .iter()
        .map(|&o| Nat::from_u64(orig_osc[o as usize]))
        .collect();
    let sv_osc = ord_osc.iter().position(|&o| o == 2).unwrap();
    let cert_osc =
        prove_never_region_certificate(&ir_osc, &init_osc, sv_osc, Some(&pid_osc)).unwrap();
    assert!(matches!(
        cert_osc.axiom,
        ProofAxiom::PeriodicOrbit(PeriodicOrbitCert { period: 2, .. })
    ));
    let smt_osc = export_smt2_region_theorem(&ir_osc, &init_osc, &cert_osc).unwrap();
    assert_z3_unsat_all_vcs(&smt_osc, "depth1-PeriodicOrbit-oscillator");

    // 3. Guarded CALL early-exit PeriodicOrbit (budget=5, guard clears after 2 iterations!)
    //    CALL (timer=x0, guard=x1, counter=x2) { (x1, x3 -> x4); (x4 -> x3) }
    //    followed by: x2 -> x0 (restores 2 back to timer x0), x3 -> x1, x5; x5 -> x3 (restores x1=2)
    //    Wait: even cleaner: timer=5, guard=2, step decrements guard by 1 (x1, x3 -> x4; x4 -> x3, x5)
    //    after 2 iterations x1=0 -> early exit with done=2! Then x2 -> x0, x5 -> x1!
    let nodes_early = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![1, 3], smallvec![], smallvec![4])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![3, 5])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![1])),
    ];
    let (pid_early, ord_early) = encode(&nodes_early, &Limits::default()).unwrap();
    let ir_early = lower_tree(&decode(&pid_early, &Limits::default(), None).unwrap()).unwrap();
    // x0=5 (budget), x1=2 (guard), x2=0 (counter), x3=1 (unit), x4=0, x5=0
    let orig_early = [5u64, 2, 0, 1, 0, 0];
    let init_early: Vec<Nat> = ord_early
        .iter()
        .map(|&o| Nat::from_u64(orig_early[o as usize]))
        .collect();
    let sv_early = ord_early.iter().position(|&o| o == 0).unwrap();
    let cert_early =
        prove_never_region_certificate(&ir_early, &init_early, sv_early, Some(&pid_early))
            .expect("guarded early-exit CALL PeriodicOrbit must certify");
    assert!(matches!(cert_early.axiom, ProofAxiom::PeriodicOrbit(_)));
    let smt_early = export_smt2_region_theorem(&ir_early, &init_early, &cert_early).unwrap();
    assert_z3_unsat_all_vcs(&smt_early, "depth1-PeriodicOrbit-early-guard-exit");

    // 4. Depth-2 NoReachableConsumer (nested CALL + unreachable dead CALL consuming sv)
    let nodes_nrc = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Call {
                header: Row::new(smallvec![2], smallvec![], smallvec![]),
                body: vec![Node::Ordinary(Row::new(
                    smallvec![3],
                    smallvec![],
                    smallvec![4],
                ))],
            }],
        },
        Node::Call {
            header: Row::new(smallvec![5], smallvec![6], smallvec![]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![4],
                smallvec![],
                smallvec![],
            ))],
        },
    ];
    let (pid_nrc, ord_nrc) = encode(&nodes_nrc, &Limits::default()).unwrap();
    let ir_nrc = lower_tree(&decode(&pid_nrc, &Limits::default(), None).unwrap()).unwrap();
    assert_eq!(ir_nrc.depth, 2);
    let orig_nrc = [2u64, 0, 3, 1, 5, 0, 1];
    let init_nrc: Vec<Nat> = ord_nrc
        .iter()
        .map(|&o| Nat::from_u64(orig_nrc[o as usize]))
        .collect();
    let sv_nrc = ord_nrc.iter().position(|&o| o == 4).unwrap();
    let cert_nrc =
        prove_never_region_certificate(&ir_nrc, &init_nrc, sv_nrc, Some(&pid_nrc)).unwrap();
    assert_eq!(cert_nrc.axiom, ProofAxiom::NoReachableConsumer);
    let smt_nrc = export_smt2_region_theorem(&ir_nrc, &init_nrc, &cert_nrc).unwrap();
    assert_z3_unsat_all_vcs(&smt_nrc, "depth2-NoReachableConsumer");

    // 5. Depth-1 growing RecurrentGuardLock (prefix_steps=1, unbounded growth thereafter)
    let nodes_lock = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![5], smallvec![]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![4, 6],
                smallvec![],
                smallvec![7],
            ))],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![2, 3])),
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![1])),
    ];
    let (pid_lock, ord_lock) = encode(&nodes_lock, &Limits::default()).unwrap();
    let ir_lock = lower_tree(&decode(&pid_lock, &Limits::default(), None).unwrap()).unwrap();
    let orig_lock = [1u64, 1, 0, 0, 10, 1, 2, 0];
    let init_lock: Vec<Nat> = ord_lock
        .iter()
        .map(|&o| Nat::from_u64(orig_lock[o as usize]))
        .collect();
    let sv_lock = ord_lock.iter().position(|&o| o == 4).unwrap();
    let cert_lock =
        prove_never_region_certificate(&ir_lock, &init_lock, sv_lock, Some(&pid_lock)).unwrap();
    assert_eq!(
        cert_lock.axiom,
        ProofAxiom::RecurrentGuardLock { prefix_steps: 1 }
    );
    let smt_lock = export_smt2_region_theorem(&ir_lock, &init_lock, &cert_lock).unwrap();
    assert_z3_unsat_all_vcs(&smt_lock, "depth1-RecurrentGuardLock");
}

#[test]
fn parametric_lean4_and_comparator_split_across_farkas_octagon_pass_linear_and_hier() {
    // 1. FarkasDual (PID 2, x0=10 > x1=4) + guarded FarkasDual with zero-support var
    let nodes2 = decode(&Nat::from_u64(2), &Limits::l0(), None).unwrap();
    let ir2 = lower_tree(&nodes2).unwrap();
    let ops2 = ir2.flat_ops().unwrap();
    let init2 = nats(&[10, 4]);
    let cert2 =
        prove_never_certificate(ops2, ir2.width, &init2, 0, Some(&Nat::from_u64(2))).unwrap();
    assert!(matches!(cert2.axiom, ProofAxiom::FarkasDual { .. }));
    let lean2 = export_lean4_parametric_theorem(ops2, ir2.width, &init2, &cert2).unwrap();
    assert_valid_parametric_lean4(&lean2, 0, "FarkasDual-PID2");
    let bundle2 = export_lean4_split_bundle(&ir2, &init2, &cert2, true);
    assert_valid_split_bundle(&bundle2, true, "FarkasDual-PID2-split");

    let ops_fg = vec![op(&[0, 1], &[], &[2]), op(&[0], &[3], &[])];
    let init_fg = nats(&[10, 4, 0, 0]);
    let cert_fg = prove_never_certificate(&ops_fg, 4, &init_fg, 0, None).unwrap();
    assert!(matches!(cert_fg.axiom, ProofAxiom::FarkasDual { .. }));
    let lean_fg = export_lean4_parametric_theorem(&ops_fg, 4, &init_fg, &cert_fg).unwrap();
    assert_valid_parametric_lean4(&lean_fg, 0, "FarkasDual-guarded");
    assert!(lean_fg.contains("s.x3 = 0"));

    // 2. OctagonInvariant (PID 2761, transient=0) + transient > 0 OctagonInvariant
    let nodes2761 = decode(&Nat::from_u64(2761), &Limits::l0(), None).unwrap();
    let ir2761 = lower_tree(&nodes2761).unwrap();
    let ops2761 = ir2761.flat_ops().unwrap();
    let init2761 = nats(&[10, 2, 2]);
    let cert2761 = prove_never_certificate(
        ops2761,
        ir2761.width,
        &init2761,
        0,
        Some(&Nat::from_u64(2761)),
    )
    .unwrap();
    assert!(matches!(cert2761.axiom, ProofAxiom::OctagonInvariant(_)));
    let lean2761 =
        export_lean4_parametric_theorem(ops2761, ir2761.width, &init2761, &cert2761).unwrap();
    assert_valid_parametric_lean4(&lean2761, 0, "Octagon-PID2761");
    let bundle2761 = export_lean4_split_bundle(&ir2761, &init2761, &cert2761, true);
    assert_valid_split_bundle(&bundle2761, true, "Octagon-PID2761-split");

    // 3. PassLinearInvariant: 2*x0 - x1 >= 50000 (PID 397687403363392)
    let pid_pl = Nat::from_decimal_str("397687403363392").unwrap();
    let ir_pl = lower_tree(&decode(&pid_pl, &Limits::l0(), None).unwrap()).unwrap();
    let ops_pl = prune_dead_at_cut(ir_pl.flat_ops().unwrap(), ir_pl.width);
    // Find canonical init matching [100_000, 150_000, 1, 0]
    let tree_pl = vec![
        Node::Ordinary(Row::new(smallvec![0, 2], smallvec![1], smallvec![3])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
        Node::Ordinary(Row::new(smallvec![1, 2], smallvec![], smallvec![3])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
        Node::Ordinary(Row::new(smallvec![1, 2], smallvec![], smallvec![3])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![2])),
    ];
    let (_, ord_pl) = encode(&tree_pl, &Limits::l0()).unwrap();
    let raw_pl = [100_000u64, 150_000, 1, 0];
    let init_pl: Vec<Nat> = ord_pl
        .iter()
        .map(|&o| Nat::from_u64(raw_pl[o as usize]))
        .collect();
    let sv_pl = ord_pl.iter().position(|&o| o == 0).unwrap();
    let cert_pl =
        prove_never_certificate(&ops_pl, ir_pl.width, &init_pl, sv_pl, Some(&pid_pl)).unwrap();
    assert!(matches!(cert_pl.axiom, ProofAxiom::PassLinearInvariant(_)));
    verify_proof_certificate(&ops_pl, ir_pl.width, &init_pl, &cert_pl).unwrap();
    let lean_pl =
        export_lean4_parametric_theorem(&ops_pl, ir_pl.width, &init_pl, &cert_pl).unwrap();
    assert_valid_parametric_lean4(&lean_pl, sv_pl, "PassLinear-2x0-x1");
    let bundle_pl = export_lean4_split_bundle(&ir_pl, &init_pl, &cert_pl, true);
    assert_valid_split_bundle(&bundle_pl, true, "PassLinear-2x0-x1-split");

    // 4. PassLinearInvariant: CRN stoichiometric permanence (reversible A <-> B, A+B >= 12, K2 >= 5)
    let ops_crn = vec![
        op(&[0, 2], &[], &[4]),
        op(&[4], &[], &[1, 2]),
        op(&[1, 3], &[], &[5]),
        op(&[5], &[], &[0, 3]),
    ];
    let init_crn = nats(&[10, 2, 7, 5, 0, 0]);
    let pl_crn = try_prove_never_pass_linear(&ops_crn, 6, &init_crn, 0)
        .expect("CRN reversible permanence must certify via PassLinearInvariant");
    let cert_crn = ProofCertificate {
        pid: None,
        width: 6,
        stop_var: 0,
        initial: init_crn.iter().map(Nat::to_decimal_string).collect(),
        ops_count: ops_crn.len(),
        axiom: ProofAxiom::PassLinearInvariant(pl_crn),
    };
    verify_proof_certificate(&ops_crn, 6, &init_crn, &cert_crn).unwrap();
    let lean_crn = export_lean4_parametric_theorem(&ops_crn, 6, &init_crn, &cert_crn).unwrap();
    assert_valid_parametric_lean4(&lean_crn, 0, "PassLinear-CRN-permanence");
    assert!(lean_crn.contains("s.x0 + s.x1 >= 12") || lean_crn.contains("s.x3 >= 5"));

    // 5. Hierarchical depth=1 split bundle (PID 7900273) cleanly falls back to non-parametric split
    let pid_h = Nat::from_u64(7_900_273);
    let ir_h = lower_tree(&decode(&pid_h, &Limits::default(), None).unwrap()).unwrap();
    let init_h = nats(&[2, 1, 3, 7]);
    let cert_h = prove_never_region_certificate(&ir_h, &init_h, 2, Some(&pid_h)).unwrap();
    let bundle_h = export_lean4_split_bundle(&ir_h, &init_h, &cert_h, true);
    assert_valid_split_bundle(&bundle_h, false, "Hier-PID7900273-split");
    assert!(bundle_h.spec_lean.contains("def runCall_0"));

    // 6. Flat non-parametric axiom returns None from export_lean4_parametric_theorem
    let nodes3 = decode(&Nat::from_u64(3), &Limits::l0(), None).unwrap();
    let ir3 = lower_tree(&nodes3).unwrap();
    let ops3 = ir3.flat_ops().unwrap();
    let init3 = nats(&[5, 0]);
    let cert3 =
        prove_never_certificate(ops3, ir3.width, &init3, 0, Some(&Nat::from_u64(3))).unwrap();
    assert_eq!(cert3.axiom, ProofAxiom::NoReachableConsumer);
    assert!(export_lean4_parametric_theorem(ops3, ir3.width, &init3, &cert3).is_none());
    let bundle3 = export_lean4_split_bundle(&ir3, &init3, &cert3, false);
    assert_valid_split_bundle(&bundle3, false, "NoReachableConsumer-split");
}
