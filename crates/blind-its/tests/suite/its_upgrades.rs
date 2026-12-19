//! Wave 4 (v3.2.0-rc2) tests for all 4 generic `blind-its` upgrades:
//! - Upgrade A: `PerLocRanking` (`per_loc_inv` + 2-level lex ranking + unbounded Tier-1 negative test)
//! - Upgrade B: Coupled `PerLocPolyhedron x PerLocModular`
//! - Upgrade C: Exact pure-`LIA` `ItsDivWitness` in `NondetIts` & `MultiLocIts`
//! - Upgrade D: SCC-local active variable projection (`n > 8`) + `accelerate_self_loops`
//!
//! Includes live `lean.exe` (0 warnings + `#print axioms` clean) verification on every upgrade!

use std::process::Command;

use blind_its::{
    accelerate_self_loops, export_its_lean4, export_its_smt2, verify_its, verify_its_cert,
    verify_multiloc_cert, verify_multiloc_its, ItsConjunction, ItsDivWitness, ItsLinExpr,
    ItsLinIneq, ItsRule, ItsSafetyQuery, ItsVerdict, MultiLocCert, MultiLocIts, MultiLocMode,
    MultiLocRule, MultiLocSafetyQuery, MultiLocSpec, MultiLocVerdict, NondetIts,
};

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

fn check_live_lean4_strict(label: &str, lean_src: &str, theorem_name: &str) {
    assert!(!lean_src.contains("sorry"), "{label}: contains sorry");
    assert!(!lean_src.contains("axiom "), "{label}: contains axiom");
    assert!(!lean_src.contains("admit"), "{label}: contains admit");

    let full_src = format!("{lean_src}\n#print axioms {theorem_name}\n");
    let tmp_path =
        std::env::temp_dir().join(format!("blind_w4_its_{label}_{}.lean", std::process::id()));
    std::fs::write(&tmp_path, &full_src).expect("write temp lean file");
    let out = Command::new(lean_executable())
        .arg(&tmp_path)
        .output()
        .expect("run lean.exe");
    let _ = std::fs::remove_file(&tmp_path);

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "{label}: lean failed!\nstdout:\n{stdout}\nstderr:\n{stderr}\n--- SOURCE ---\n{full_src}"
    );
    assert!(
        !stdout.contains("warning:") && !stderr.contains("warning:"),
        "{label}: expected 0 Lean warnings!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("sorryAx"),
        "{label}: #print axioms reported sorryAx!\nstdout:\n{stdout}"
    );
    for line in stdout.lines() {
        if line.contains("depends on axioms:") {
            assert!(
                !line.contains("Quot.sound")
                    || line.contains("propext")
                    || line.contains("Classical.choice"),
                "{label}: unexpected axiom line: {line}"
            );
        }
    }
}

#[test]
fn upgrade_a_lex2_per_loc_ranking_with_inv_and_soundness_negative() {
    // Nested 2-variable lexicographic loop:
    // init: x >= 0 /\ y >= 0 at loc 0
    // loc 0 -> loc 0 (inner): y >= 1 => x' = x, y' = y - 1
    // loc 0 -> loc 0 (outer): x >= 1 /\ y <= 0 => x' = x - 1, y' = x + 5 (resets y arbitrarily high!)
    // Requires 2-level lex ranking R1 = x, R2 = y with per_loc_inv: x >= 0 /\ y >= 0!
    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 1,
            num_vars: 2,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: vec![
                    ItsLinIneq::new(vec![-1, 0], 0), // x >= 0
                    ItsLinIneq::new(vec![0, -1], 0), // y >= 0
                ],
                mods: Vec::new(),
            },
            rules: vec![
                MultiLocRule {
                    name: "inner_dec_y".into(),
                    from_loc: 0,
                    to_loc: 0,
                    guard: ItsConjunction {
                        ineqs: vec![ItsLinIneq::new(vec![0, -1], -1)], // y >= 1
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: vec![
                        ItsLinExpr::new(vec![1, 0], 0),
                        ItsLinExpr::new(vec![0, 1], -1),
                    ],
                    div_witnesses: Vec::new(),
                },
                MultiLocRule {
                    name: "outer_dec_x_reset_y".into(),
                    from_loc: 0,
                    to_loc: 0,
                    guard: ItsConjunction {
                        ineqs: vec![
                            ItsLinIneq::new(vec![-1, 0], -1), // x >= 1
                            ItsLinIneq::new(vec![0, 1], 0),   // y <= 0
                        ],
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: vec![
                        ItsLinExpr::new(vec![1, 0], -1), // x' = x - 1
                        ItsLinExpr::new(vec![1, 0], 5),  // y' = x + 5
                    ],
                    div_witnesses: Vec::new(),
                },
            ],
        },
        mode: MultiLocMode::Termination,
    };

    let rep = verify_multiloc_its(&spec, true, true);
    let MultiLocVerdict::Terminating(cert) = &rep.verdict else {
        panic!(
            "expected Terminating(PerLocRanking lex2), got {:?}",
            rep.verdict
        );
    };
    match cert {
        MultiLocCert::PerLocRanking { per_loc_rank2, .. } => {
            assert!(
                !per_loc_rank2.is_empty(),
                "expected 2-level lex PerLocRanking, got {cert:?}"
            );
        }
        other => panic!("expected PerLocRanking, got {other:?}"),
    }
    assert!(verify_multiloc_cert(&spec, cert));
    let smt2 = rep.smt2.as_deref().expect("smt2");
    assert!(smt2.contains("(set-logic LIA)"));
    assert!(smt2.contains("Rank2_0"));
    let lean4 = rep.lean4.as_deref().expect("lean4");
    assert!(lean4.contains("theorem no_inf_in_scc"));
    check_live_lean4_strict("upgrade_a_lex2", lean4, "BlindIts.no_infinite_run");

    // CRITICAL SOUNDNESS NEGATIVE TEST:
    // Non-terminating 2-location cycle where Tier-1 strict edge has NO lower bound (x can go -> -inf)
    // and resets y upward while Tier-2 edge decrements y!
    // loc 0 -> loc 1: x' = x - 1, y' = 10  (UNBOUNDED strict Tier-1 edge!)
    // loc 1 -> loc 0: y >= 1 => x' = x, y' = y - 1
    let unsound_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 2,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                MultiLocRule {
                    name: "unbounded_r1_drop".into(),
                    from_loc: 0,
                    to_loc: 1,
                    guard: ItsConjunction::truth(), // NO lower bound on x!
                    mod_guards: Vec::new(),
                    update: vec![
                        ItsLinExpr::new(vec![1, 0], -1),
                        ItsLinExpr::new(vec![0, 0], 10),
                    ],
                    div_witnesses: Vec::new(),
                },
                MultiLocRule {
                    name: "dec_y_back".into(),
                    from_loc: 1,
                    to_loc: 0,
                    guard: ItsConjunction {
                        ineqs: vec![ItsLinIneq::new(vec![0, -1], -1)],
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: vec![
                        ItsLinExpr::new(vec![1, 0], 0),
                        ItsLinExpr::new(vec![0, 1], -1),
                    ],
                    div_witnesses: Vec::new(),
                },
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let forged_lex2 = MultiLocCert::PerLocRanking {
        per_loc_rank: vec![
            ItsLinExpr::new(vec![1, 0], 0),
            ItsLinExpr::new(vec![1, 0], 0),
        ],
        lower_bound: 0,
        per_loc_inv: Vec::new(),
        per_loc_rank2: vec![
            ItsLinExpr::new(vec![0, 1], 0),
            ItsLinExpr::new(vec![0, 1], 0),
        ],
        lower_bound2: 0,
    };
    assert!(
        !verify_multiloc_cert(&unsound_spec, &forged_lex2),
        "CRITICAL SOUNDNESS BUG: unbounded Tier-1 strict edge MUST be rejected!"
    );
    let rep_unsound = verify_multiloc_its(&unsound_spec, false, false);
    assert!(
        !matches!(rep_unsound.verdict, MultiLocVerdict::Terminating(_)),
        "non-terminating unbounded Tier-1 cycle must not be proved terminating"
    );
}

#[test]
fn upgrade_b_coupled_polyhedron_x_modular_live_lean4() {
    // Coupled safety problem requiring BOTH linear bounds (x >= 0) AND modular congruence (x % 2 == 0):
    // init: x = 0 at loc 0
    // loc 0 -> loc 0: x' = x + 2
    // loc 0 -> loc 1 (bad): guard x <= 1 /\ x >= 1  (i.e. x == 1, impossible because x is even!)
    // Plus another bad guard x <= -1 (impossible because x >= 0!).
    // Actually: loc 0 -> loc 1 guarded by (x >= 1 /\ x <= 1) (only odd 1!) AND loc 0 -> loc 1 guarded by x <= -2!
    // Neither pure PerLocOctagon (cannot rule out x == 1 since x >= 0 allows x = 1) NOR pure PerLocModular
    // (cannot rule out x <= -2 since -2 is even!) can prove safety alone!
    // Coupled PerLocPolyhedron x PerLocModular discovers `x >= 0 /\ x % 2 == 0` at loc 0!
    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![1], 0), ItsLinIneq::new(vec![-1], 0)],
                mods: Vec::new(),
            },
            rules: vec![
                MultiLocRule {
                    name: "inc2".into(),
                    from_loc: 0,
                    to_loc: 0,
                    guard: ItsConjunction::truth(),
                    mod_guards: Vec::new(),
                    update: vec![ItsLinExpr::new(vec![1], 2)],
                    div_witnesses: Vec::new(),
                },
                MultiLocRule {
                    name: "bad_odd_one".into(),
                    from_loc: 0,
                    to_loc: 1,
                    guard: ItsConjunction {
                        ineqs: vec![
                            ItsLinIneq::new(vec![1], 1),   // x <= 1
                            ItsLinIneq::new(vec![-1], -1), // x >= 1
                        ],
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: vec![ItsLinExpr::new(vec![1], 0)],
                    div_witnesses: Vec::new(),
                },
                MultiLocRule {
                    name: "bad_neg_even".into(),
                    from_loc: 0,
                    to_loc: 1,
                    guard: ItsConjunction {
                        ineqs: vec![ItsLinIneq::new(vec![1], -2)], // x <= -2
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: vec![ItsLinExpr::new(vec![1], 0)],
                    div_witnesses: Vec::new(),
                },
            ],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 1,
            bad_guard: ItsConjunction::truth(),
            bad_mod_guards: Vec::new(),
        }),
    };

    let rep = verify_multiloc_its(&spec, true, true);
    let MultiLocVerdict::Safe(cert) = &rep.verdict else {
        panic!(
            "expected Safe via coupled PerLocPolyhedron x PerLocModular, got {:?}",
            rep.verdict
        );
    };
    assert!(
        matches!(cert, MultiLocCert::PerLocFarkasPolyhedron { .. }),
        "expected PerLocFarkasPolyhedron with coupled mods, got {cert:?}"
    );
    assert!(verify_multiloc_cert(&spec, cert));
    let lean4 = rep.lean4.as_deref().expect("lean4");
    check_live_lean4_strict("upgrade_b_coupled", lean4, "BlindIts.safety");
}

#[test]
fn upgrade_c_div_witness_nondet_and_multiloc_live_lean4() {
    // 1. NondetIts exact halving termination with ItsDivWitness:
    //    x >= 1, 2 * q = x - 0 => x' = q
    //    x >= 1, 2 * q = x - 1 => x' = q
    let nondet_its = NondetIts {
        vars: vec!["x".into()],
        init: ItsConjunction {
            ineqs: vec![ItsLinIneq::new(vec![-1], 0)], // x >= 0
            mods: Vec::new(),
        },
        rules: vec![
            ItsRule {
                name: "half_even".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1], -1)], // x >= 1
                    mods: Vec::new(),
                },
                update: vec![ItsLinExpr::new(vec![0, 1], 0)], // x' = q0
                div_witnesses: vec![ItsDivWitness {
                    divisor: 2,
                    expr: ItsLinExpr::var(1, 0),
                    remainder: 0,
                }],
            },
            ItsRule {
                name: "half_odd".into(),
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1], -1)], // x >= 1
                    mods: Vec::new(),
                },
                update: vec![ItsLinExpr::new(vec![0, 1], 0)], // x' = q0
                div_witnesses: vec![ItsDivWitness {
                    divisor: 2,
                    expr: ItsLinExpr::var(1, 0),
                    remainder: 1,
                }],
            },
        ],
    };
    let verdict = verify_its(&nondet_its, &ItsSafetyQuery::Termination);
    let ItsVerdict::Terminating { cert } = verdict else {
        panic!("expected Terminating for exact div_witness halving, got {verdict:?}");
    };
    verify_its_cert(&nondet_its, &ItsSafetyQuery::Termination, &cert).expect("micro-verify");
    let smt2 = export_its_smt2(&nondet_its, &ItsSafetyQuery::Termination, &cert);
    assert!(smt2.contains("(set-logic LIA)"));
    assert!(smt2.contains("(exists ((q0 Int))"));
    let lean4 = export_its_lean4(&nondet_its, &ItsSafetyQuery::Termination, &cert);
    assert!(lean4.contains("∃ q0 : Int"));
    check_live_lean4_strict("upgrade_c_nondet_div", &lean4, "BlindIts.no_infinite_run");

    // 2. MultiLocIts safety with ItsDivWitness:
    //    init: x = 10, y = 5 at loc 0 (invariant: x = 2 * y, y >= 1)
    //    loc 0 -> loc 0: x >= 4, 2 * q = x - 0 => x' = x + 2, y' = q + 1 (preserves x = 2 * y!)
    //    bad: loc 0, x <= 0
    let ml_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 1,
            num_vars: 2,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: vec![
                    ItsLinIneq::new(vec![1, 0], 10),
                    ItsLinIneq::new(vec![-1, 0], -10),
                    ItsLinIneq::new(vec![0, 1], 5),
                    ItsLinIneq::new(vec![0, -1], -5),
                ],
                mods: Vec::new(),
            },
            rules: vec![MultiLocRule {
                name: "step_div2".into(),
                from_loc: 0,
                to_loc: 0,
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1, 0], -4)], // x >= 4
                    mods: Vec::new(),
                },
                mod_guards: Vec::new(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0, 0], 2), // x' = x + 2
                    ItsLinExpr::new(vec![0, 0, 1], 1), // y' = q0 + 1
                ],
                div_witnesses: vec![ItsDivWitness {
                    divisor: 2,
                    expr: ItsLinExpr::var(2, 0),
                    remainder: 0,
                }],
            }],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![1, -2], -1)], // x - 2y <= -1 (violates x == 2y)
                mods: Vec::new(),
            },
            bad_mod_guards: Vec::new(),
        }),
    };
    let rep = verify_multiloc_its(&ml_spec, true, true);
    let MultiLocVerdict::Safe(ml_cert) = &rep.verdict else {
        panic!(
            "expected Safe for MultiLocIts div_witness, got {:?}",
            rep.verdict
        );
    };
    assert!(verify_multiloc_cert(&ml_spec, ml_cert));
    let ml_smt2 = rep.smt2.as_deref().expect("smt2");
    assert!(ml_smt2.contains("(set-logic LIA)"));
    assert!(ml_smt2.contains("(exists ((q0 Int))"));
    let ml_lean4 = rep.lean4.as_deref().expect("lean4");
    assert!(ml_lean4.contains("∃ q0 : Int"));
    check_live_lean4_strict("upgrade_c_multiloc_div", ml_lean4, "BlindIts.safety");
}

#[test]
fn upgrade_d_accelerate_self_loops_and_active_var_projection() {
    // 1. accelerate_self_loops with stride 2 (`ItsDivWitness`):
    //    loc 0 self-loop: x >= 1 => x' = x - 2, y' = y + 3 (disjoint from exit x <= 0 -> loc 1).
    let loop_its = MultiLocIts {
        num_locs: 2,
        num_vars: 2,
        init_loc: 0,
        init_constraints: ItsConjunction {
            ineqs: vec![
                ItsLinIneq::new(vec![1, 0], 6),
                ItsLinIneq::new(vec![-1, 0], -6),
                ItsLinIneq::new(vec![0, 1], 0),
                ItsLinIneq::new(vec![0, -1], 0),
            ],
            mods: Vec::new(),
        },
        rules: vec![
            MultiLocRule {
                name: "drain2".into(),
                from_loc: 0,
                to_loc: 0,
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![-1, 0], -1)], // x >= 1
                    mods: Vec::new(),
                },
                mod_guards: Vec::new(),
                update: vec![
                    ItsLinExpr::new(vec![1, 0], -2),
                    ItsLinExpr::new(vec![0, 1], 3),
                ],
                div_witnesses: Vec::new(),
            },
            MultiLocRule {
                name: "exit".into(),
                from_loc: 0,
                to_loc: 1,
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(vec![1, 0], 0)], // x <= 0
                    mods: Vec::new(),
                },
                mod_guards: Vec::new(),
                update: vec![ItsLinExpr::var(2, 0), ItsLinExpr::var(2, 1)],
                div_witnesses: Vec::new(),
            },
        ],
    };
    let accel = accelerate_self_loops(&loop_its);
    assert!(accel.validate().is_ok());
    // Self-loop of slope 2 accelerated into 2 exact ItsDivWitness rules (rem=0, rem=1) + exit rule = 3 rules!
    assert_eq!(accel.rules.len(), 3);
    assert_eq!(accel.rules[0].div_witnesses.len(), 1);
    assert_eq!(accel.rules[1].div_witnesses.len(), 1);

    // Concrete check: from (6, 0), rem=1 rule fires in 1 step -> (0, 9)!
    assert_eq!(accel.rules[0].apply(&[6, 0]), None);
    assert_eq!(accel.rules[1].apply(&[6, 0]), Some(vec![0, 9]));
    // From (5, 0), rem=0 rule fires in 1 step -> (-1, 9)!
    assert_eq!(accel.rules[0].apply(&[5, 0]), Some(vec![-1, 9]));

    // Accelerated system preserves exact invariant 3x + 2y == 18 and proves bad (loc 1, y <= 8) unreachable!
    let accel_spec = MultiLocSpec {
        its: accel.clone(),
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 1,
            bad_guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(vec![0, 1], 8)], // y <= 8
                mods: Vec::new(),
            },
            bad_mod_guards: Vec::new(),
        }),
    };
    let rep_acc = verify_multiloc_its(&accel_spec, true, true);
    let MultiLocVerdict::Safe(acc_cert) = &rep_acc.verdict else {
        panic!(
            "expected Safe on accelerated ITS, got {:?}",
            rep_acc.verdict
        );
    };
    assert!(verify_multiloc_cert(&accel_spec, acc_cert));
    let acc_lean = rep_acc.lean4.as_deref().expect("lean4");
    check_live_lean4_strict("upgrade_d_accel", acc_lean, "BlindIts.safety");

    // 2. SCC-local active variable projection on n = 12 variables (> 8 octagon cap!):
    //    Only vars 0 and 1 are active (x0 = 0, x1 = 0; inc both <= 5; bad x0 - x1 >= 1).
    let n = 12usize;
    let mut init_ineqs = Vec::new();
    for v in 0..n {
        let mut pos = vec![0i64; n];
        pos[v] = 1;
        let mut neg = vec![0i64; n];
        neg[v] = -1;
        init_ineqs.push(ItsLinIneq::new(pos, 0));
        init_ineqs.push(ItsLinIneq::new(neg, 0));
    }
    let mut upd_inc: Vec<ItsLinExpr> = (0..n).map(|v| ItsLinExpr::var(n, v)).collect();
    upd_inc[0].constant = 1;
    upd_inc[1].constant = 1;
    let mut g_le5 = vec![0i64; n];
    g_le5[0] = 1;
    let mut bad_diff = vec![0i64; n];
    bad_diff[0] = -1;
    bad_diff[1] = 1; // x1 - x0 <= -1 <=> x0 - x1 >= 1
    let big_oct_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 1,
            num_vars: n,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: init_ineqs,
                mods: Vec::new(),
            },
            rules: vec![MultiLocRule {
                name: "inc01".into(),
                from_loc: 0,
                to_loc: 0,
                guard: ItsConjunction {
                    ineqs: vec![ItsLinIneq::new(g_le5, 5)],
                    mods: Vec::new(),
                },
                mod_guards: Vec::new(),
                update: upd_inc,
                div_witnesses: Vec::new(),
            }],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: ItsConjunction {
                ineqs: vec![ItsLinIneq::new(bad_diff, -1)],
                mods: Vec::new(),
            },
            bad_mod_guards: Vec::new(),
        }),
    };
    let rep_big = verify_multiloc_its(&big_oct_spec, false, true);
    let MultiLocVerdict::Safe(MultiLocCert::PerLocOctagon { .. }) = &rep_big.verdict else {
        panic!(
            "expected PerLocOctagon via active-var projection on n=12, got {:?}",
            rep_big.verdict
        );
    };
    let big_lean = rep_big.lean4.as_deref().expect("lean4");
    check_live_lean4_strict("upgrade_d_proj12", big_lean, "BlindIts.safety");

    // 3. SCC-local active variable projection in PerLocRanking on n = 12 variables with var-swapping 2-loc SCC!
    let mut upd_swap: Vec<ItsLinExpr> = (0..n).map(|v| ItsLinExpr::var(n, v)).collect();
    upd_swap[0] = ItsLinExpr::var(n, 1); // x0' = x1
    upd_swap[1] = ItsLinExpr::new(
        {
            let mut c = vec![0; n];
            c[0] = 1;
            c
        },
        -1,
    ); // x1' = x0 - 1
    let mut g_x0_pos = vec![0i64; n];
    g_x0_pos[0] = -1;
    let mut g_x1_pos = vec![0i64; n];
    g_x1_pos[1] = -1;
    let big_rank_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: n,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                MultiLocRule {
                    name: "s01".into(),
                    from_loc: 0,
                    to_loc: 1,
                    guard: ItsConjunction {
                        ineqs: vec![ItsLinIneq::new(g_x0_pos, -1)],
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: upd_swap.clone(),
                    div_witnesses: Vec::new(),
                },
                MultiLocRule {
                    name: "s10".into(),
                    from_loc: 1,
                    to_loc: 0,
                    guard: ItsConjunction {
                        ineqs: vec![ItsLinIneq::new(g_x1_pos, -1)],
                        mods: Vec::new(),
                    },
                    mod_guards: Vec::new(),
                    update: upd_swap,
                    div_witnesses: Vec::new(),
                },
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep_rank = verify_multiloc_its(&big_rank_spec, false, true);
    assert!(
        matches!(rep_rank.verdict, MultiLocVerdict::Terminating(_)),
        "expected Terminating on n=12 var-swapping SCC via projection, got {:?}",
        rep_rank.verdict
    );
    let rank_lean = rep_rank.lean4.as_deref().expect("lean4");
    check_live_lean4_strict("upgrade_d_rank12", rank_lean, "BlindIts.no_infinite_run");
}
