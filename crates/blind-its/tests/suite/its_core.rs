//! Wave 46: Nondeterministic Integer Transition Systems (`NondetIts`) & Relational/Modular Queries.
//!
//! Tests all 5 mandatory Wave 3 gaps, Octagon / FarkasPolyhedron / ModularInvariant /
//! RankingTermination / FiniteStepTermination engines, independent micro-verifier rejection
//! of tampered certificates, adversarial negative controls, and live Z3 + Lean 4.37.0 checking.

use std::process::Command;

use blind_its::{
    export_its_lean4, export_its_smt2, verify_its, verify_its_cert, ItsCert, ItsConjunction,
    ItsLinExpr, ItsLinIneq, ItsModGuard, ItsRule, ItsSafetyQuery, ItsVerdict, NondetIts,
};

fn eq_ineqs(coeffs: Vec<i64>, rhs: i64) -> [ItsLinIneq; 2] {
    let le = ItsLinIneq::new(coeffs.clone(), rhs);
    let ge = le.flipped().unwrap();
    [le, ge]
}

fn gap1_nondet_branch(point_init: bool) -> (NondetIts, ItsSafetyQuery) {
    let init = if point_init {
        // x = 10 /\ y = 10
        let [x_le, x_ge] = eq_ineqs(vec![1, 0], 10);
        let [y_le, y_ge] = eq_ineqs(vec![0, 1], 10);
        ItsConjunction {
            ineqs: vec![x_le, x_ge, y_le, y_ge],
            mods: Vec::new(),
        }
    } else {
        // x >= 0 /\ y >= 0
        ItsConjunction {
            ineqs: vec![
                ItsLinIneq::new(vec![-1, 0], 0),
                ItsLinIneq::new(vec![0, -1], 0),
            ],
            mods: Vec::new(),
        }
    };
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init,
        rules: vec![
            ItsRule {
                name: "r1_dec_x".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1, 0], -1)], // x > 0
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], -1),
                    ItsLinExpr::new(vec![0, 1], 1),
                ],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "r2_dec_y".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![0, -1], -1)], // y > 0
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], -2),
                ],
                div_witnesses: Vec::new(),
            },
        ],
    };
    (its, ItsSafetyQuery::Termination)
}

fn gap2_negative_diff_map() -> (NondetIts, ItsSafetyQuery) {
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction::truth(),
        rules: vec![ItsRule {
            name: "sub_y".into(),
            guard: ItsConjunction {
                ineqs: vec![
                    ItsLinIneq::new(vec![-1, 0], -1), // x > 0
                    ItsLinIneq::new(vec![0, -1], -1), // y > 0
                ],
                mods: Vec::new(),
            },
            update: vec![
                ItsLinExpr::new(vec![1, -1], 0), // x' = x - y
                ItsLinExpr::new(vec![0, 1], 0),  // y' = y
            ],
            div_witnesses: Vec::new(),
        }],
    };
    (its, ItsSafetyQuery::Termination)
}

fn gap3_mod_parity() -> (NondetIts, ItsSafetyQuery) {
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction::truth(),
        rules: vec![ItsRule {
            name: "collatz_odd".into(),
            guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-1, 0], -2)],  // x > 1
                mods: vec![ItsModGuard::new(vec![1, 0], 2, 1)], // x % 2 == 1
            },
            update: vec![
                ItsLinExpr::new(vec![3, 0], 1), // x' = 3x + 1
                ItsLinExpr::new(vec![0, 1], 1), // y' = y + 1
            ],
            div_witnesses: Vec::new(),
        }],
    };
    (its, ItsSafetyQuery::Termination)
}

fn gap4_multi_branch_hyperplane() -> (NondetIts, ItsSafetyQuery) {
    let [x_le, x_ge] = eq_ineqs(vec![1, 0], 0);
    let [y_le, y_ge] = eq_ineqs(vec![0, 1], 0);
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction {
            ineqs: vec![x_le, x_ge, y_le, y_ge],
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "step1".into(),
                guard: ItsConjunction::truth(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], 2),
                ],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "step2".into(),
                guard: ItsConjunction::truth(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 2),
                    ItsLinExpr::new(vec![0, 1], 4),
                ],
                div_witnesses: Vec::new(),
            },
        ],
    };
    // Unsafe: y != 2x  <=>  (y - 2x >= 1) \/ (2x - y >= 1)
    let query = ItsSafetyQuery::Safety {
        unsafe_disjuncts: vec![
            ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![2, -1], -1)], // 2x - y <= -1 <=> y - 2x >= 1
                mods: Vec::new(),
            },
            ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-2, 1], -1)], // -2x + y <= -1 <=> 2x - y >= 1
                mods: Vec::new(),
            },
        ],
    };
    (its, query)
}

fn gap5_divmod_query() -> (NondetIts, ItsSafetyQuery) {
    let [x_le, x_ge] = eq_ineqs(vec![1, 0], 1);
    let [y_le, y_ge] = eq_ineqs(vec![0, 1], 0);
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction {
            ineqs: vec![x_le, x_ge, y_le, y_ge],
            mods: Vec::new(),
        },
        rules: vec![ItsRule {
            name: "shift36".into(),
            guard: ItsConjunction::truth(),
            update: vec![
                ItsLinExpr::new(vec![1, 0], 3),
                ItsLinExpr::new(vec![0, 1], 6),
            ],
            div_witnesses: Vec::new(),
        }],
    };
    let query = ItsSafetyQuery::Safety {
        unsafe_disjuncts: vec![ItsConjunction {
            ineqs: Vec::new(),
            mods: vec![ItsModGuard::new(vec![1, 1], 3, 0)], // (x + y) % 3 == 0
        }],
    };
    (its, query)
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

fn check_live_lean4(label: &str, lean_src: &str) {
    assert!(
        !lean_src.contains("sorry"),
        "{label}: Lean 4 contains sorry"
    );
    assert!(
        !lean_src.contains("axiom "),
        "{label}: Lean 4 contains axiom"
    );
    let tmp_path =
        std::env::temp_dir().join(format!("blind_w46_{label}_{}.lean", std::process::id()));
    std::fs::write(&tmp_path, lean_src).expect("write temp lean file");
    let out = Command::new(lean_executable())
        .arg(&tmp_path)
        .output()
        .expect("run Lean 4.37.0 via PATH or ~/.elan/bin");
    let _ = std::fs::remove_file(&tmp_path);
    assert!(
        out.status.success(),
        "{label}: lean failed!\nstdout:\n{}\nstderr:\n{}\n--- SOURCE ---\n{lean_src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn check_live_z3(label: &str, smt2_src: &str) {
    assert!(
        smt2_src.contains("(set-logic LIA)"),
        "{label}: missing (set-logic LIA)"
    );
    assert!(
        smt2_src.contains("(check-sat)"),
        "{label}: missing (check-sat)"
    );
    let py_script = r#"
import sys, z3
src = sys.stdin.read()
s = z3.Solver()
# Execute push/pop check-sat VCs sequentially via z3.parse_smt2_string per chunk or z3 API.
ctx = z3.Context()
# Use z3 binary if available, else parse each (push 1)...(pop 1) block via z3-python!
lines = src.splitlines()
preamble = []
blocks = []
cur = None
for ln in lines:
    st = ln.strip()
    if st == "(push 1)":
        cur = []
    elif st == "(pop 1)":
        blocks.append("\n".join(cur))
        cur = None
    elif cur is not None:
        if not st.startswith("(check-sat)"):
            cur.append(ln)
    else:
        if not st.startswith("(set-logic"):
            preamble.append(ln)
pre_str = "\n".join(preamble)
assert len(blocks) >= 1, "no push/pop VC blocks found"
for idx, blk in enumerate(blocks):
    full = pre_str + "\n" + blk + "\n"
    slv = z3.Solver()
    slv.from_string(full)
    res = slv.check()
    if res != z3.unsat:
        print(f"VC {idx} returned {res}, model={slv.model() if res == z3.sat else None}", file=sys.stderr)
        sys.exit(1)
print(f"OK:{len(blocks)}")
"#;
    let mut child = Command::new("python")
        .arg("-c")
        .arg(py_script)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn python z3");
    {
        use std::io::Write;
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(smt2_src.as_bytes())
            .expect("write smt2 to python stdin");
    }
    let out = child.wait_with_output().expect("wait python z3");
    assert!(
        out.status.success(),
        "{label}: live z3 check failed!\nstdout:\n{}\nstderr:\n{}\n--- SMT2 ---\n{smt2_src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn mandatory_gap1_nondet_branch_terminates_and_exports() {
    for (tag, point_init) in [("gap1_ge0", false), ("gap1_pt10", true)] {
        let (its, q) = gap1_nondet_branch(point_init);
        let verdict = verify_its(&its, &q);
        let ItsVerdict::Terminating { cert } = verdict else {
            panic!("{tag}: expected Terminating, got {verdict:?}");
        };
        assert!(
            matches!(cert, ItsCert::RankingTermination { .. }),
            "{cert:?}"
        );
        verify_its_cert(&its, &q, &cert).expect("independent micro-verifier");
        let smt2 = export_its_smt2(&its, &q, &cert);
        let lean4 = export_its_lean4(&its, &q, &cert);
        check_live_z3(tag, &smt2);
        check_live_lean4(tag, &lean4);
    }
}

#[test]
fn mandatory_gap2_negative_diff_map_terminates_and_exports() {
    let (its, q) = gap2_negative_diff_map();
    let verdict = verify_its(&its, &q);
    let ItsVerdict::Terminating { cert } = verdict else {
        panic!("gap2: expected Terminating, got {verdict:?}");
    };
    assert!(
        matches!(cert, ItsCert::RankingTermination { .. }),
        "{cert:?}"
    );
    verify_its_cert(&its, &q, &cert).expect("independent micro-verifier");
    let smt2 = export_its_smt2(&its, &q, &cert);
    let lean4 = export_its_lean4(&its, &q, &cert);
    check_live_z3("gap2_neg_diff", &smt2);
    check_live_lean4("gap2_neg_diff", &lean4);
}

#[test]
fn mandatory_gap3_mod_parity_terminates_and_exports() {
    let (its, q) = gap3_mod_parity();
    let verdict = verify_its(&its, &q);
    let ItsVerdict::Terminating { cert } = verdict else {
        panic!("gap3: expected Terminating, got {verdict:?}");
    };
    assert!(
        matches!(cert, ItsCert::FiniteStepTermination { max_steps: 1, .. }),
        "expected 1-step finite termination, got {cert:?}"
    );
    verify_its_cert(&its, &q, &cert).expect("independent micro-verifier");
    let smt2 = export_its_smt2(&its, &q, &cert);
    let lean4 = export_its_lean4(&its, &q, &cert);
    check_live_z3("gap3_mod_parity", &smt2);
    check_live_lean4("gap3_mod_parity", &lean4);
}

#[test]
fn mandatory_gap4_multi_branch_hyperplane_safe_and_exports() {
    let (its, q) = gap4_multi_branch_hyperplane();
    let verdict = verify_its(&its, &q);
    let ItsVerdict::Safe { cert } = verdict else {
        panic!("gap4: expected Safe, got {verdict:?}");
    };
    assert!(
        matches!(cert, ItsCert::FarkasPolyhedron { .. }),
        "expected FarkasPolyhedron cert, got {cert:?}"
    );
    verify_its_cert(&its, &q, &cert).expect("independent micro-verifier");
    let smt2 = export_its_smt2(&its, &q, &cert);
    let lean4 = export_its_lean4(&its, &q, &cert);
    check_live_z3("gap4_hyperplane", &smt2);
    check_live_lean4("gap4_hyperplane", &lean4);
}

#[test]
fn mandatory_gap5_divmod_query_safe_and_exports() {
    let (its, q) = gap5_divmod_query();
    let verdict = verify_its(&its, &q);
    let ItsVerdict::Safe { cert } = verdict else {
        panic!("gap5: expected Safe, got {verdict:?}");
    };
    assert!(
        matches!(cert, ItsCert::ModularInvariant { .. }),
        "expected ModularInvariant cert, got {cert:?}"
    );
    verify_its_cert(&its, &q, &cert).expect("independent micro-verifier");
    let smt2 = export_its_smt2(&its, &q, &cert);
    let lean4 = export_its_lean4(&its, &q, &cert);
    check_live_z3("gap5_divmod", &smt2);
    check_live_lean4("gap5_divmod", &lean4);
}

#[test]
fn octagon_universal_multi_rule_safety_and_exports() {
    // init: x = 0 /\ y = 0
    // r1: x < 10 => (x + 1, y + 1)
    // r2: y > 0  => (x - 1, y - 1)
    // unsafe: x >= 11 \/ x - y >= 1
    let [x_le, x_ge] = eq_ineqs(vec![1, 0], 0);
    let [y_le, y_ge] = eq_ineqs(vec![0, 1], 0);
    let its = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction {
            ineqs: vec![x_le, x_ge, y_le, y_ge],
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "inc_both".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![1, 0], 9)], // x <= 9
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], 1),
                ],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "dec_both".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![0, -1], -1)], // y >= 1
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], -1),
                    ItsLinExpr::new(vec![0, 1], -1),
                ],
                div_witnesses: Vec::new(),
            },
        ],
    };
    let q = ItsSafetyQuery::Safety {
        unsafe_disjuncts: vec![
            ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-1, 0], -11)], // x >= 11
                mods: Vec::new(),
            },
            ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-1, 1], -1)], // x - y >= 1
                mods: Vec::new(),
            },
        ],
    };
    let verdict = verify_its(&its, &q);
    let ItsVerdict::Safe { cert } = verdict else {
        panic!("octagon test: expected Safe, got {verdict:?}");
    };
    verify_its_cert(&its, &q, &cert).expect("micro-verifier");
    check_live_z3("octagon_safe", &export_its_smt2(&its, &q, &cert));
    check_live_lean4("octagon_safe", &export_its_lean4(&its, &q, &cert));
}

#[test]
fn adversarial_negative_controls_never_fabricate_proofs() {
    // 1. Reachable unsafe state MUST return Counterexample (NEVER Safe).
    let [x_le, x_ge] = eq_ineqs(vec![1, 0], 0);
    let [y_le, y_ge] = eq_ineqs(vec![0, 1], 0);
    let buggy = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction {
            ineqs: vec![x_le, x_ge, y_le, y_ge],
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "good".into(),
                guard: ItsConjunction::truth(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], 2),
                ],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "bad_drift".into(),
                guard: ItsConjunction::truth(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], 3),
                ],
                div_witnesses: Vec::new(),
            },
        ],
    };
    let unsafe_q = ItsSafetyQuery::Safety {
        unsafe_disjuncts: vec![ItsConjunction {
            ineqs: vec![ItsLinIneq::new(vec![2, -1], -1)], // y - 2x >= 1
            mods: Vec::new(),
        }],
    };
    let v1 = verify_its(&buggy, &unsafe_q);
    match v1 {
        ItsVerdict::Counterexample {
            initial_state,
            steps,
        } => {
            assert_eq!(initial_state, vec![0, 0]);
            assert_eq!(steps.len(), 1);
            assert_eq!(steps[0].state, vec![1, 3]);
        }
        other => panic!("expected Counterexample for reachable unsafe state, got {other:?}"),
    }

    // 2. Non-terminating diverging system: x >= 0 => x' = x + 1.
    let nonterm_inc = NondetIts {
        vars: vec!["x".into()],
        init: ItsConjunction {
            ineqs: vec![ItsLinIneq::new(vec![-1], 0)], // x >= 0
            mods: Vec::new(),
        },
        rules: vec![ItsRule {
            name: "inc".into(),
            guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-1], 0)],
                mods: Vec::new(),
            },
            update: vec![ItsLinExpr::new(vec![1], 1)],
            div_witnesses: Vec::new(),
        }],
    };
    let v2 = verify_its(&nonterm_inc, &ItsSafetyQuery::Termination);
    assert!(
        !matches!(v2, ItsVerdict::Terminating { .. }),
        "non-terminating inc MUST NOT return Terminating: {v2:?}"
    );

    // 3. Non-terminating self-loop: x > 0 => x' = x.
    let nonterm_loop = NondetIts {
        vars: vec!["x".into()],
        init: ItsConjunction {
            ineqs: vec![ItsLinIneq::new(vec![-1], -1)],
            mods: Vec::new(),
        },
        rules: vec![ItsRule {
            name: "noop".into(),
            guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![-1], -1)],
                mods: Vec::new(),
            },
            update: vec![ItsLinExpr::new(vec![1], 0)],
            div_witnesses: Vec::new(),
        }],
    };
    let v3 = verify_its(&nonterm_loop, &ItsSafetyQuery::Termination);
    assert!(
        !matches!(v3, ItsVerdict::Terminating { .. }),
        "non-terminating self-loop MUST NOT return Terminating: {v3:?}"
    );

    // 4. Non-terminating nondeterministic ping-pong:
    //    x > 0 => (x - 1, y + 1)  |  y > 0 => (x + 1, y - 1)  (sum x + y is constant!)
    let ping_pong = NondetIts {
        vars: vec!["x".into(), "y".into()],
        init: ItsConjunction {
            ineqs: vec![
                ItsLinIneq::new(vec![-1, 0], -1),
                ItsLinIneq::new(vec![0, -1], 0),
            ],
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "l".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1, 0], -1)],
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], -1),
                    ItsLinExpr::new(vec![0, 1], 1),
                ],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "r".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![0, -1], -1)],
                    mods: Vec::new(),
                },
                update: vec![
                    ItsLinExpr::new(vec![1, 0], 1),
                    ItsLinExpr::new(vec![0, 1], -1),
                ],
                div_witnesses: Vec::new(),
            },
        ],
    };
    let v4 = verify_its(&ping_pong, &ItsSafetyQuery::Termination);
    assert!(
        !matches!(v4, ItsVerdict::Terminating { .. }),
        "non-terminating ping-pong MUST NOT return Terminating: {v4:?}"
    );
}

#[test]
fn micro_verifier_rejects_tampered_certificates() {
    // Bogus ranking function on Gap 1 (wrong lower bound and wrong weights).
    let (g1, q1) = gap1_nondet_branch(false);
    let bad_rank = ItsCert::RankingTermination {
        ranking: ItsLinExpr::new(vec![1, 1], 0), // R = x + y does not decrease under Rule 1!
        lower_bound: -10,
        inv_equalities: Vec::new(),
        inv_ineqs: vec![
            ItsLinIneq::new(vec![-1, 0], 0),
            ItsLinIneq::new(vec![0, -1], 1),
        ],
        inv_mods: Vec::new(),
    };
    assert!(verify_its_cert(&g1, &q1, &bad_rank).is_err());

    // Bogus modular invariant on Gap 5 (wrong residue 2 instead of 1).
    let (g5, q5) = gap5_divmod_query();
    let bad_mod = ItsCert::ModularInvariant {
        congruences: vec![ItsModGuard::new(vec![1, 1], 3, 2)],
        ineqs: Vec::new(),
    };
    assert!(verify_its_cert(&g5, &q5, &bad_mod).is_err());

    // Non-octagonal inequality rejected by Octagon cert.
    let (g4, q4) = gap4_multi_branch_hyperplane();
    let non_oct = ItsCert::Octagon {
        ineqs: vec![
            ItsLinIneq::new(vec![2, -1], 0),
            ItsLinIneq::new(vec![-2, 1], 0),
        ],
    };
    assert!(verify_its_cert(&g4, &q4, &non_oct).is_err());
}

#[test]
fn finite_step_termination_max_steps_3_live_lean4() {
    // init: x >= 0; rules: x <= 2 => x' = x + 1 | x <= 2 => x' = x + 2.
    // Up to 3 steps can execute (0 -> 1 -> 2 -> 3), never 4 (`no_4_steps`).
    let inv_ineqs = vec![ItsLinIneq::new(vec![-1], 0)]; // x >= 0
    let its = NondetIts {
        vars: vec!["x".into()],
        init: ItsConjunction {
            ineqs: inv_ineqs.clone(),
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "inc1".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![1], 2)],
                    mods: Vec::new(),
                },
                update: vec![ItsLinExpr::new(vec![1], 1)],
                div_witnesses: Vec::new(),
            },
            ItsRule {
                name: "inc2".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![1], 2)],
                    mods: Vec::new(),
                },
                update: vec![ItsLinExpr::new(vec![1], 2)],
                div_witnesses: Vec::new(),
            },
        ],
    };
    let cert = ItsCert::FiniteStepTermination {
        max_steps: 3,
        inv_ineqs,
        witness_notes: Vec::new(),
    };
    let lean4 = export_its_lean4(&its, &ItsSafetyQuery::Termination, &cert);
    assert!(
        lean4.contains("theorem no_4_steps"),
        "expected dynamic `no_4_steps` theorem:\n{lean4}"
    );
    assert!(
        lean4.contains(
            "no_4_steps _ _ _ _ _ (inv_init _ h0) (hstep 0) (hstep 1) (hstep 2) (hstep 3)"
        ),
        "expected 4-step invocation in `no_infinite_run`:\n{lean4}"
    );
    check_live_lean4("finite_step_max3", &lean4);
}
