//! Wave 4 integration tests:
//! 1. Conway `PRIMEGAME` (`NeverHalts` in < 5 ms + live Lean 4.37.0, 0 warnings, clean axioms)
//! 2. Conway `ADDER` (`Terminates` for all `a, b >= 0` + live Lean 4.37.0)
//! 3. Conway `MULT` (`Terminates` for all `a, b >= 0` via 2-level lex `PerLocRanking` + live Lean 4.37.0)
//! 4. FRACTRAN unreduced semantics (`4/2` is NOT reduced to `2/1`)
//! 5. Recursive `L2` `HierItsSummary` & exact `ItsDivWitness` (`uses_convex_divmod == false`)
//! 6. Summary-assisted `HierMultiLocIts` (`err_loc` + `call_summaries` + live Lean 4.37.0)

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::fractran::{
    analyze_fractran, ExpBound, FractranInit, FractranProgram, FractranVerdict,
};
use blind_core::hierarchy::multiloc_prove::{
    export_hier_multiloc_summary_lean4, try_prove_hier_multiloc_with_summaries, MultiLocCallSummary,
};
use blind_core::hierarchy::{
    try_prove_compositional_hier, verify_hier_its_cert, verify_hier_multiloc_cert,
    AffineDrainSummary, CallSummaryKind,
};
use blind_ir::lower_tree;
use blind_its::MultiLocCert;
use smallvec::smallvec;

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

fn assert_live_lean4_zero_warnings_clean_axioms(
    lean_src: &str,
    theorem_full_name: &str,
    label: &str,
) {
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

    let full_src = format!("{lean_src}\n#print axioms {theorem_full_name}\n");
    let safe_label: String = label
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let file_path =
        std::env::temp_dir().join(format!("blind_w4_{safe_label}_{}.lean", std::process::id()));
    std::fs::write(&file_path, &full_src).expect("write temp lean file");
    let output = Command::new(lean_executable())
        .arg(&file_path)
        .output()
        .unwrap_or_else(|e| panic!("[{label}] failed to invoke lean: {e}"));
    let _ = std::fs::remove_file(&file_path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "[{label}] live lean failed (exit={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}\n--- SRC ---\n{full_src}",
        output.status.code()
    );
    assert!(
        !stdout.contains("warning:") && !stderr.contains("warning:"),
        "[{label}] Lean emitted warnings:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("sorryAx"),
        "[{label}] proof depends on sorryAx:\n{stdout}"
    );
    // Verify `#print axioms` reports only standard Lean core axioms (or no axioms).
    for line in stdout.lines() {
        if let Some(rest) =
            line.strip_prefix(&format!("'{theorem_full_name}' depends on axioms: ["))
        {
            let inner = rest.trim_end_matches(']');
            for ax in inner.split(',').map(str::trim).filter(|a| !a.is_empty()) {
                assert!(
                    matches!(ax, "propext" | "Classical.choice" | "Quot.sound"),
                    "[{label}] unexpected axiom `{ax}` in:\n{stdout}"
                );
            }
        }
    }
}

fn assert_balanced_lia_smt2(smt2: &str, label: &str) {
    assert!(smt2.contains("(set-logic LIA)"), "[{label}] missing LIA");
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
    assert_eq!(depth, 0, "[{label}] unbalanced SMT2 parens");
}

// =========================================================================
// 1. Conway PRIMEGAME — NeverHalts in < 5 ms + live Lean 4.37.0
// =========================================================================

#[test]
fn conway_primegame_never_halts_fast_and_live_lean4() {
    let prog = FractranProgram::conway_primegame();
    let init = FractranInit::from_exact(&[(2, 1)]);

    // Measure pure verification time (without Lean string formatting).
    let t0 = Instant::now();
    let fast_res = analyze_fractran(&prog, &init, false);
    let elapsed_us = t0.elapsed().as_micros();
    assert_eq!(fast_res.verdict, FractranVerdict::NeverHalts);
    assert!(
        elapsed_us < 5_000,
        "Conway PRIMEGAME took {elapsed_us} us (must be < 5000 us / 5 ms)"
    );
    eprintln!("[W4] Conway PRIMEGAME NeverHalts verified in {elapsed_us} us");

    let full = analyze_fractran(&prog, &init, true);
    assert_eq!(full.verdict, FractranVerdict::NeverHalts);
    assert_balanced_lia_smt2(full.smt2.as_deref().expect("PRIMEGAME smt2"), "PRIMEGAME");
    let lean = full.lean4.as_deref().expect("PRIMEGAME lean4");
    assert_live_lean4_zero_warnings_clean_axioms(
        lean,
        "BlindFractran.fractran_never_halts",
        "conway_primegame",
    );
}

// =========================================================================
// 2. Conway ADDER ([3/2]) — Terminates for all a, b >= 0 + live Lean 4.37.0
// =========================================================================

#[test]
fn conway_adder_terminates_symbolic_and_live_lean4() {
    let prog = FractranProgram::conway_adder();
    let init = FractranInit::symbolic_nonneg(&[2, 3]);

    let t0 = Instant::now();
    let res = analyze_fractran(&prog, &init, true);
    let elapsed_us = t0.elapsed().as_micros();
    assert_eq!(res.verdict, FractranVerdict::Terminates);
    eprintln!("[W4] Conway ADDER Terminates (symbolic a,b>=0) in {elapsed_us} us");

    assert_balanced_lia_smt2(res.smt2.as_deref().expect("ADDER smt2"), "ADDER");
    let lean = res.lean4.as_deref().expect("ADDER lean4");
    assert_live_lean4_zero_warnings_clean_axioms(
        lean,
        "BlindFractran.fractran_terminates",
        "conway_adder",
    );
}

// =========================================================================
// 3. Conway MULT (6 fractions) — Terminates for ALL a, b >= 0 via 2-level lex
// =========================================================================

#[test]
fn conway_mult_terminates_symbolic_lex2_and_live_lean4() {
    let prog = FractranProgram::conway_mult();
    let init = FractranInit::symbolic_nonneg(&[2, 3]);

    let t0 = Instant::now();
    let res = analyze_fractran(&prog, &init, true);
    let elapsed_us = t0.elapsed().as_micros();
    assert_eq!(
        res.verdict,
        FractranVerdict::Terminates,
        "Conway MULT must prove Terminates for ALL a, b >= 0"
    );
    eprintln!("[W4] Conway MULT Terminates (symbolic a,b>=0) in {elapsed_us} us");

    // Verify phase splitting lifted primes 11 and 13, and 2-level lex PerLocRanking was used.
    let lifted_primes: Vec<u64> = res
        .lowering
        .state_prime_indices
        .iter()
        .map(|&idx| res.lowering.primes[idx])
        .collect();
    assert_eq!(lifted_primes, vec![11, 13]);
    assert!(
        matches!(
            res.cert,
            Some(MultiLocCert::PerLocRanking {
                ref per_loc_rank2,
                ..
            }) if !per_loc_rank2.is_empty()
        ),
        "expected 2-level lex PerLocRanking for Conway MULT, got {:?}",
        res.cert
    );

    assert_balanced_lia_smt2(res.smt2.as_deref().expect("MULT smt2"), "MULT");
    let lean = res.lean4.as_deref().expect("MULT lean4");
    assert_live_lean4_zero_warnings_clean_axioms(
        lean,
        "BlindFractran.fractran_terminates",
        "conway_mult",
    );
}

// =========================================================================
// 4. FRACTRAN Semantics — 4/2 MUST NOT be reduced to 2/1!
// =========================================================================

#[test]
fn fractran_4_over_2_not_reduced_to_2_over_1() {
    let prog_4_2 = FractranProgram::from_pairs(&[(4, 2)]).unwrap();
    // Starting at x_2 = 0 (n = 1): 4/2 requires x_2 >= 1, so it HALTS immediately!
    let init_zero = FractranInit::from_nat(1).unwrap();
    let res_zero = analyze_fractran(&prog_4_2, &init_zero, true);
    assert_eq!(
        res_zero.verdict,
        FractranVerdict::Terminates,
        "4/2 starting at x_2 = 0 MUST terminate (must NOT be reduced to 2/1)"
    );
    let lean_zero = res_zero.lean4.as_deref().expect("4/2 zero lean4");
    assert_live_lean4_zero_warnings_clean_axioms(
        lean_zero,
        "BlindFractran.fractran_terminates",
        "fractran_4_2_halts",
    );

    // Starting at x_2 = 1 (n = 2): 4/2 fires forever (x_2 = 1, 2, 3, ...).
    let init_one = FractranInit {
        bounds: vec![(2, ExpBound::AtLeast(1))],
    };
    let res_one = analyze_fractran(&prog_4_2, &init_one, true);
    assert_eq!(
        res_one.verdict,
        FractranVerdict::NeverHalts,
        "4/2 starting at x_2 >= 1 MUST never halt"
    );
    let lean_one = res_one.lean4.as_deref().expect("4/2 one lean4");
    assert_live_lean4_zero_warnings_clean_axioms(
        lean_one,
        "BlindFractran.fractran_never_halts",
        "fractran_4_2_never_halts",
    );

    // Contrast with 2/1 starting at x_2 = 0: never halts!
    let prog_2_1 = FractranProgram::from_pairs(&[(2, 1)]).unwrap();
    let res_2_1 = analyze_fractran(&prog_2_1, &init_zero, false);
    assert_eq!(res_2_1.verdict, FractranVerdict::NeverHalts);
}

// =========================================================================
// 5. Recursive L2 HierItsSummary & Exact ItsDivWitness (Deliverable 2a)
// =========================================================================

#[test]
fn compositional_divmod_uses_exact_div_witness_and_recursive_l2_summary() {
    // 5a. DivModCall lowered with exact ItsDivWitness (NOT lossy convex approximation):
    //    CALL(timer=x0, counter=x5) { x2 -> x1, x4; x3 -> x2; x4 -> x3 }
    //    x1 -> x0, x4; x4 -> x0; x2 -> x0, x3
    //    Exact conservation x0 = 2*q + r keeps x0 = 7 forever while x5 grows forever!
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
    let raw_dm = [7u64, 0, 0, 1, 0, 0];
    let init_dm: Vec<Nat> = ord_dm
        .iter()
        .map(|&o| Nat::from_u64(raw_dm[o as usize]))
        .collect();
    let sv_dm = ord_dm.iter().position(|&o| o == 0).unwrap();
    let cert_dm = try_prove_compositional_hier(&ir_dm, &init_dm, sv_dm)
        .expect("DivModCall with exact ItsDivWitness MUST prove Never");
    assert!(
        matches!(
            cert_dm.call_summaries[0].summary,
            CallSummaryKind::DivModCall(ref dm) if dm.divisor == 2
        ),
        "expected DivModCall(d=2) summary, got {:?}",
        cert_dm.call_summaries[0].summary
    );
    verify_hier_its_cert(&ir_dm, &init_dm, sv_dm, &cert_dm)
        .expect("micro-verifier must accept exact DivModCall cert");

    // 5b. Recursive L2 (depth == 2) program:
    //    Outer CALL(timer=x1, counter=x4) contains an inner CALL(timer=x2, counter=x7)
    //    that drains x2 into x0 (adding +2*x2 per inner call via x3/x5 toggle),
    //    restoring x2 from x7 so each outer iteration adds +2 to x0 cleanly!
    //    Outer pass:
    //      CALL(timer=x1, counter=x4) {
    //        CALL(timer=x2, counter=x7) { x3 -> x5, x0; x5 -> x3, x0 }
    //        x7 -> x2
    //      }
    //      x4 -> x1
    //      x0, x6 -> x8; x8 -> x6   (consumes 1 from x0 using unit x6=1)
    let nodes_l2 = vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![
                Node::Call {
                    header: Row::new(smallvec![2], smallvec![], smallvec![7]),
                    body: vec![
                        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![5, 0])),
                        Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![3, 0])),
                    ],
                },
                Node::Ordinary(Row::new(smallvec![7], smallvec![], smallvec![2])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![0, 6], smallvec![], smallvec![8])),
        Node::Ordinary(Row::new(smallvec![8], smallvec![], smallvec![6])),
    ];
    let (pid_l2, ord_l2) = encode(&nodes_l2, &Limits::default()).unwrap();
    let ir_l2 = lower_tree(&decode(&pid_l2, &Limits::default(), None).unwrap()).unwrap();
    assert_eq!(
        ir_l2.depth, 2,
        "must be an L2 (depth=2) hierarchical program"
    );
    // x0=2 (sv), x1=3 (outer timer), x2=1 (inner timer), x3=1 (unit), x4=0 (outer ctr),
    // x5=0 (scratch), x6=1 (consumer unit), x7=0 (inner ctr), x8=0 (scratch)
    let raw_l2 = [2u64, 3, 1, 1, 0, 0, 1, 0, 0];
    let init_l2: Vec<Nat> = ord_l2
        .iter()
        .map(|&o| Nat::from_u64(raw_l2[o as usize]))
        .collect();
    let sv_l2 = ord_l2.iter().position(|&o| o == 0).unwrap();
    let cert_l2 = try_prove_compositional_hier(&ir_l2, &init_l2, sv_l2)
        .expect("L2 nested AffineDrainCall MUST prove Never via recursive child_summaries");
    assert_eq!(cert_l2.call_summaries.len(), 1);
    assert_eq!(
        cert_l2.call_summaries[0].child_summaries.len(),
        1,
        "L2 outer CallSummaryEntry must carry its verified L1 child summary"
    );
    assert!(
        matches!(
            cert_l2.call_summaries[0].summary,
            CallSummaryKind::AffineDrainCall(_)
        ),
        "expected L2 AffineDrainCall, got {:?}",
        cert_l2.call_summaries[0].summary
    );
    verify_hier_its_cert(&ir_l2, &init_l2, sv_l2, &cert_l2)
        .expect("micro-verifier must accept L2 recursive summary cert");

    // Negative check: stripping child_summaries from an L2 cert MUST be rejected!
    let mut tampered = cert_l2.clone();
    tampered.call_summaries[0].child_summaries.clear();
    assert!(
        verify_hier_its_cert(&ir_l2, &init_l2, sv_l2, &tampered).is_err(),
        "micro-verifier MUST reject L2 cert with missing child_summaries"
    );
}

// =========================================================================
// 6. Summary-Assisted HierMultiLocIts + Live Lean 4.37.0 (Deliverable 2b)
// =========================================================================

#[test]
fn multiloc_with_call_summaries_err_loc_and_live_lean4() {
    // Active AffineDrainCall inside a hierarchical depth-1 program:
    //    CALL(timer=x1, counter=x4) { x2 -> x3, x0; x3 -> x2, x0 }   (+2*x1 to x0!)
    //    x4 -> x1                                                     (restores timer x1!)
    //    x0, x5 -> x6; x6 -> x5                                       (subtracts 1 from x0!)
    let nodes = vec![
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
    let (pid, ord) = encode(&nodes, &Limits::default()).unwrap();
    let ir = lower_tree(&decode(&pid, &Limits::default(), None).unwrap()).unwrap();
    assert!(ir.has_calls && ir.depth == 1);
    let raw = [2u64, 3, 1, 0, 0, 1, 0];
    let init: Vec<Nat> = ord
        .iter()
        .map(|&o| Nat::from_u64(raw[o as usize]))
        .collect();
    let sv = ord.iter().position(|&o| o == 0).unwrap();
    let v_unit = ord.iter().position(|&o| o == 2).unwrap();
    let v_scr = ord.iter().position(|&o| o == 3).unwrap();

    let call_summaries = vec![MultiLocCallSummary {
        call_index: 0,
        summary: CallSummaryKind::AffineDrainCall(AffineDrainSummary {
            fixed_vars: vec![(v_unit, 1), (v_scr, 0)],
            deltas: vec![(sv, 2)],
            drain_step: 1,
        }),
    }];
    let cert = try_prove_hier_multiloc_with_summaries(&ir, &init, sv, &call_summaries)
        .expect("summary-assisted HierMultiLocIts MUST prove Never");
    assert_eq!(cert.call_summaries.len(), 1);
    verify_hier_multiloc_cert(&ir, &init, sv, &cert)
        .expect("verify_hier_multiloc_cert must accept summary-assisted cert");

    // Negative check: tampering with call_summaries must fail verification.
    let mut bad_cert = cert.clone();
    bad_cert.call_summaries.clear();
    assert!(
        verify_hier_multiloc_cert(&ir, &init, sv, &bad_cert).is_err(),
        "verify_hier_multiloc_cert must reject missing call_summaries"
    );

    // Live Lean 4.37.0 verification of summary-assisted MultiLocIts bridge!
    let lean = export_hier_multiloc_summary_lean4(&ir, &init, sv, &cert)
        .expect("export_hier_multiloc_summary_lean4 must produce Lean 4 proof");
    assert!(
        lean.contains("call_0_summary"),
        "expected call_0_summary lemma in exported Lean 4"
    );
    assert_live_lean4_zero_warnings_clean_axioms(
        &lean,
        "BlindCert.never_zero",
        "multiloc_call_summaries",
    );
    let _ = nats(&[]);
}
