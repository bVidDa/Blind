//! Wave 54A: Multi-Location CFG Engine (`MultiLocIts`) test suite.
//!
//! Tests all 5 `MultiLocCert` families (`PerLocOctagon`, `PerLocFarkasPolyhedron`,
//! `PerLocModular`, `PerLocRanking`, `FinitePathTermination`), 2-phase `Outer`/`InCall`
//! phase invariants, multi-location TermCOMP / CHC-COMP benchmarks, exact BFS counterexamples,
//! tampered certificate rejection, JSON roundtrip, and live Z3 + live Lean 4.37.0 checking.

use std::process::Command;

use blind_its::{
    export_multiloc_lean4, export_multiloc_smt2, verify_multiloc_cert, verify_multiloc_its,
    ItsConjunction, ItsLinExpr, ItsLinIneq, ItsModGuard, MultiLocCert, MultiLocIts, MultiLocMode,
    MultiLocRule, MultiLocSafetyQuery, MultiLocSpec, MultiLocVerdict,
};

fn eq_ineqs(coeffs: Vec<i64>, rhs: i64) -> [ItsLinIneq; 2] {
    let le = ItsLinIneq::new(coeffs, rhs);
    let ge = le.flipped().expect("flip eq");
    [le, ge]
}

fn conj(ineqs: Vec<ItsLinIneq>) -> ItsConjunction {
    ItsConjunction {
        ineqs,
        mods: Vec::new(),
    }
}

fn mk_rule(
    name: &str,
    from_loc: usize,
    to_loc: usize,
    ineqs: Vec<ItsLinIneq>,
    mod_guards: Vec<ItsModGuard>,
    update: Vec<ItsLinExpr>,
) -> MultiLocRule {
    MultiLocRule {
        name: name.into(),
        from_loc,
        to_loc,
        guard: conj(ineqs),
        mod_guards,
        update,
        div_witnesses: Vec::new(),
    }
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
        lean_src.contains("namespace BlindIts"),
        "{label}: missing namespace BlindIts"
    );
    assert!(
        lean_src.contains("def Inv (loc : Nat)"),
        "{label}: missing per-loc def Inv (loc : Nat)"
    );
    assert!(
        !lean_src.contains("sorry"),
        "{label}: Lean 4 contains sorry"
    );
    assert!(
        !lean_src.contains("axiom "),
        "{label}: Lean 4 contains axiom"
    );
    assert!(
        !lean_src.contains("admit"),
        "{label}: Lean 4 contains admit"
    );
    let tmp_path =
        std::env::temp_dir().join(format!("blind_w54_{label}_{}.lean", std::process::id()));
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
lines = src.splitlines()
preamble, blocks, cur = [], [], None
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
    elif not st.startswith("(set-logic"):
        preamble.append(ln)
pre_str = "\n".join(preamble)
assert len(blocks) >= 1, "no push/pop VC blocks found"
for idx, blk in enumerate(blocks):
    slv = z3.Solver()
    slv.from_string(pre_str + "\n" + blk + "\n")
    res = slv.check()
    if res != z3.unsat:
        print(f"VC {idx} returned {res}", file=sys.stderr)
        sys.exit(1)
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
            .expect("write smt2");
    }
    let out = child.wait_with_output().expect("wait python z3");
    assert!(
        out.status.success(),
        "{label}: live z3 check failed!\nstderr:\n{}\n--- SMT2 ---\n{smt2_src}",
        String::from_utf8_lossy(&out.stderr),
    );
}

fn outer_incall_its() -> MultiLocIts {
    // loc 0 = Outer, loc 1 = InCall; x0 == 0 IS reachable in InCall, NEVER in Outer.
    MultiLocIts {
        num_locs: 2,
        num_vars: 2,
        init_loc: 0,
        init_constraints: conj(vec![ItsLinIneq::new(vec![-1, 0], -1)]),
        rules: vec![
            mk_rule(
                "enter",
                0,
                1,
                vec![],
                vec![],
                vec![
                    ItsLinExpr::new(vec![0, 0], 0),
                    ItsLinExpr::new(vec![1, 0], 0),
                ],
            ),
            mk_rule(
                "work",
                1,
                1,
                vec![],
                vec![],
                vec![
                    ItsLinExpr::new(vec![0, 0], 0),
                    ItsLinExpr::new(vec![0, 1], 1),
                ],
            ),
            mk_rule(
                "ret",
                1,
                0,
                vec![],
                vec![],
                vec![
                    ItsLinExpr::new(vec![0, 1], 0),
                    ItsLinExpr::new(vec![0, 1], 0),
                ],
            ),
        ],
    }
}

#[test]
fn per_loc_octagon_outer_incall_safe_and_dual_cex() {
    let [x0_le, x0_ge] = eq_ineqs(vec![1, 0], 0);
    let safe_spec = MultiLocSpec {
        its: outer_incall_its(),
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: conj(vec![x0_le.clone(), x0_ge.clone()]),
            bad_mod_guards: Vec::new(),
        }),
    };

    let report = verify_multiloc_its(&safe_spec, true, true);
    let MultiLocVerdict::Safe(cert) = &report.verdict else {
        panic!("expected Safe, got {:?}", report.verdict);
    };
    assert!(matches!(cert, MultiLocCert::PerLocOctagon { .. }));
    assert!(verify_multiloc_cert(&safe_spec, cert));
    check_live_z3("outer_incall_oct", report.smt2.as_deref().expect("smt2"));
    check_live_lean4("outer_incall_oct", report.lean4.as_deref().expect("lean4"));

    // JSON roundtrip check.
    let spec_json = serde_json::to_string(&safe_spec).expect("serialize spec");
    let spec_rt: MultiLocSpec = serde_json::from_str(&spec_json).expect("deserialize spec");
    assert_eq!(safe_spec, spec_rt);

    // Dual query: bad_loc == InCall (1) with x0 == 0 MUST yield an exact counterexample.
    let unsafe_spec = MultiLocSpec {
        its: outer_incall_its(),
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 1,
            bad_guard: conj(vec![x0_le, x0_ge]),
            bad_mod_guards: Vec::new(),
        }),
    };
    match verify_multiloc_its(&unsafe_spec, false, false).verdict {
        MultiLocVerdict::Counterexample { trace, rule_names } => {
            assert_eq!(trace.len(), 2);
            assert_eq!((trace[0].0, trace[1].0, trace[1].1[0]), (0, 1, 0));
            assert_eq!(rule_names, vec!["enter".to_owned()]);
        }
        other => panic!("expected Counterexample at InCall, got {other:?}"),
    }
}

#[test]
fn per_loc_farkas_polyhedron_three_phase_hyperplane() {
    // loc 0: y == 2x, loc 1: y == 2x + 1, loc 2: y == 2x; bad_loc = 1 with y <= 2x.
    let [x0, x1] = eq_ineqs(vec![1, 0], 0);
    let [y0, y1] = eq_ineqs(vec![0, 1], 0);
    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 3,
            num_vars: 2,
            init_loc: 0,
            init_constraints: conj(vec![x0, x1, y0, y1]),
            rules: vec![
                mk_rule(
                    "phase0_to_1",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], 0),
                        ItsLinExpr::new(vec![0, 1], 1),
                    ],
                ),
                mk_rule(
                    "phase1_to_2",
                    1,
                    2,
                    vec![],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], 1),
                        ItsLinExpr::new(vec![0, 1], 1),
                    ],
                ),
                mk_rule(
                    "phase2_to_0",
                    2,
                    0,
                    vec![],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], 1),
                        ItsLinExpr::new(vec![0, 1], 2),
                    ],
                ),
            ],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 1,
            bad_guard: conj(vec![ItsLinIneq::new(vec![-2, 1], 0)]),
            bad_mod_guards: Vec::new(),
        }),
    };

    let report = verify_multiloc_its(&spec, true, true);
    let MultiLocVerdict::Safe(cert) = &report.verdict else {
        panic!("expected Safe, got {:?}", report.verdict);
    };
    assert!(matches!(cert, MultiLocCert::PerLocFarkasPolyhedron { .. }));
    assert!(verify_multiloc_cert(&spec, cert));
    check_live_z3("three_phase_poly", report.smt2.as_deref().expect("smt2"));
    check_live_lean4("three_phase_poly", report.lean4.as_deref().expect("lean4"));
}

#[test]
fn per_loc_modular_alternating_parity_and_multi_residue() {
    // Case A: Alternating parity across 2 locations (x % 2 == 0 in loc 0, x % 2 == 1 in loc 1).
    let [x0, x1] = eq_ineqs(vec![1], 0);
    let parity_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 1,
            init_loc: 0,
            init_constraints: conj(vec![x0, x1]),
            rules: vec![
                mk_rule(
                    "to_odd",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "to_even",
                    1,
                    0,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
            ],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: ItsConjunction::truth(),
            bad_mod_guards: vec![ItsModGuard::new(vec![1], 2, 1)],
        }),
    };
    let rep_a = verify_multiloc_its(&parity_spec, true, true);
    assert!(matches!(
        rep_a.verdict,
        MultiLocVerdict::Safe(MultiLocCert::PerLocModular { modulus: 2, .. })
    ));
    check_live_z3("mod_parity", rep_a.smt2.as_deref().expect("smt2"));
    check_live_lean4("mod_parity", rep_a.lean4.as_deref().expect("lean4"));

    // Case B: Multi-residue set mod 3 ({1} in loc 0, {1, 2} in loc 1; bad: x % 3 == 0 in loc 1).
    let [a0, a1] = eq_ineqs(vec![1], 1);
    let mod3_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 1,
            init_loc: 0,
            init_constraints: conj(vec![a0, a1]),
            rules: vec![
                mk_rule(
                    "keep1",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 0)],
                ),
                mk_rule(
                    "shift2",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "ret_from_1",
                    1,
                    0,
                    vec![],
                    vec![ItsModGuard::new(vec![1], 3, 1)],
                    vec![ItsLinExpr::new(vec![1], 3)],
                ),
                mk_rule(
                    "ret_from_2",
                    1,
                    0,
                    vec![],
                    vec![ItsModGuard::new(vec![1], 3, 2)],
                    vec![ItsLinExpr::new(vec![1], 2)],
                ),
            ],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 1,
            bad_guard: ItsConjunction::truth(),
            bad_mod_guards: vec![ItsModGuard::new(vec![1], 3, 0)],
        }),
    };
    let rep_b = verify_multiloc_its(&mod3_spec, true, true);
    match &rep_b.verdict {
        MultiLocVerdict::Safe(MultiLocCert::PerLocModular {
            modulus: 3,
            per_loc_residues,
            ..
        }) => {
            assert_eq!(per_loc_residues[0], vec![1]);
            assert_eq!(per_loc_residues[1], vec![1, 2]);
        }
        other => panic!("expected PerLocModular mod 3, got {other:?}"),
    }
    check_live_z3("mod3_multi_res", rep_b.smt2.as_deref().expect("smt2"));
    check_live_lean4("mod3_multi_res", rep_b.lean4.as_deref().expect("lean4"));
}

#[test]
fn per_loc_ranking_termcomp_multi_location_and_multi_scc() {
    // 1. Two-phase loop: L0 --(x > 0, x'=x)--> L1 --(true, x'=x-1)--> L0.
    let two_phase = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "check",
                    0,
                    1,
                    vec![ItsLinIneq::new(vec![-1], -1)],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 0)],
                ),
                mk_rule(
                    "dec",
                    1,
                    0,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], -1)],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep1 = verify_multiloc_its(&two_phase, true, true);
    assert!(matches!(
        rep1.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::PerLocRanking { .. })
    ));
    check_live_z3("rank_two_phase", rep1.smt2.as_deref().expect("smt2"));
    check_live_lean4("rank_two_phase", rep1.lean4.as_deref().expect("lean4"));

    // 2. Multi-SCC CFG with Bellman-Ford offsets (+1 on bump, -2 on drop2).
    let multi_scc = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 3,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "setup",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 5)],
                ),
                mk_rule(
                    "bump",
                    1,
                    2,
                    vec![ItsLinIneq::new(vec![-1], -1)],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "drop2",
                    2,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], -2)],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep2 = verify_multiloc_its(&multi_scc, true, true);
    assert!(matches!(
        rep2.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::PerLocRanking { .. })
    ));
    check_live_z3("rank_multi_scc", rep2.smt2.as_deref().expect("smt2"));
    check_live_lean4("rank_multi_scc", rep2.lean4.as_deref().expect("lean4"));

    // 3. TermCOMP 2-variable weighted multi-loc loop (3x + 2y).
    let weighted = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 2,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "r_dec_x",
                    0,
                    1,
                    vec![
                        ItsLinIneq::new(vec![-1, 0], -1),
                        ItsLinIneq::new(vec![0, -1], 0),
                    ],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], -1),
                        ItsLinExpr::new(vec![0, 1], 1),
                    ],
                ),
                mk_rule(
                    "r_dec_y",
                    1,
                    0,
                    vec![
                        ItsLinIneq::new(vec![-1, 0], 0),
                        ItsLinIneq::new(vec![0, -1], -1),
                    ],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], 1),
                        ItsLinExpr::new(vec![0, 1], -2),
                    ],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep3 = verify_multiloc_its(&weighted, true, true);
    assert!(matches!(
        rep3.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::PerLocRanking { .. })
    ));
    check_live_z3("rank_weighted", rep3.smt2.as_deref().expect("smt2"));
    check_live_lean4("rank_weighted", rep3.lean4.as_deref().expect("lean4"));

    // 4. Variable-swapping multi-loc loop (requires distinct w_loc per location).
    let swap_loop = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 2,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "to_y",
                    0,
                    1,
                    vec![ItsLinIneq::new(vec![-1, 0], -1)],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![1, 0], 0),
                        ItsLinExpr::new(vec![1, 0], 0),
                    ],
                ),
                mk_rule(
                    "to_x",
                    1,
                    0,
                    vec![ItsLinIneq::new(vec![0, -1], -1)],
                    vec![],
                    vec![
                        ItsLinExpr::new(vec![0, 1], -1),
                        ItsLinExpr::new(vec![0, 1], 0),
                    ],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep4 = verify_multiloc_its(&swap_loop, true, true);
    assert!(matches!(
        rep4.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::PerLocRanking { .. })
    ));
    check_live_z3("rank_swap", rep4.smt2.as_deref().expect("smt2"));
    check_live_lean4("rank_swap", rep4.lean4.as_deref().expect("lean4"));
}

#[test]
fn finite_path_termination_dag_and_symbolic_parity_lock() {
    let dag_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 3,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "e01",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "e12",
                    1,
                    2,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    let rep_dag = verify_multiloc_its(&dag_spec, true, true);
    assert_eq!(
        rep_dag.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::FinitePathTermination { max_steps: 2 })
    );
    check_live_z3("finite_dag", rep_dag.smt2.as_deref().expect("smt2"));
    check_live_lean4("finite_dag", rep_dag.lean4.as_deref().expect("lean4"));

    let lock_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 1,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![mk_rule(
                "collatz_odd",
                0,
                0,
                vec![ItsLinIneq::new(vec![-1], -2)],
                vec![ItsModGuard::new(vec![1], 2, 1)],
                vec![ItsLinExpr::new(vec![3], 1)],
            )],
        },
        mode: MultiLocMode::Termination,
    };
    let rep_lock = verify_multiloc_its(&lock_spec, true, true);
    assert_eq!(
        rep_lock.verdict,
        MultiLocVerdict::Terminating(MultiLocCert::FinitePathTermination { max_steps: 1 })
    );
    check_live_z3("finite_lock", rep_lock.smt2.as_deref().expect("smt2"));
    check_live_lean4("finite_lock", rep_lock.lean4.as_deref().expect("lean4"));
}

#[test]
fn exact_bfs_counterexamples_and_lasso_detection() {
    let [x0, x1] = eq_ineqs(vec![1], 0);
    let [b0, b1] = eq_ineqs(vec![1], 3);
    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 3,
            num_vars: 1,
            init_loc: 0,
            init_constraints: conj(vec![x0, x1]),
            rules: vec![
                mk_rule(
                    "start",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "inc",
                    1,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "finish",
                    1,
                    2,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
            ],
        },
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 2,
            bad_guard: conj(vec![b0, b1]),
            bad_mod_guards: Vec::new(),
        }),
    };
    match verify_multiloc_its(&spec, false, false).verdict {
        MultiLocVerdict::Counterexample { trace, rule_names } => {
            assert_eq!(
                trace,
                vec![(0, vec![0]), (1, vec![1]), (1, vec![2]), (2, vec![3])]
            );
            assert_eq!(rule_names, vec!["start", "inc", "finish"]);
        }
        other => panic!("expected 3-step Counterexample, got {other:?}"),
    }

    let lasso_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 2,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule(
                    "up",
                    0,
                    1,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], 1)],
                ),
                mk_rule(
                    "down",
                    1,
                    0,
                    vec![],
                    vec![],
                    vec![ItsLinExpr::new(vec![1], -1)],
                ),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    match verify_multiloc_its(&lasso_spec, false, false).verdict {
        MultiLocVerdict::Counterexample { trace, rule_names } => {
            assert_eq!(rule_names, vec!["up", "down"]);
            assert_eq!(trace.first(), trace.last());
        }
        other => panic!("expected lasso Counterexample, got {other:?}"),
    }
}

#[test]
fn micro_verifier_rejects_all_tampered_certificates() {
    let [x0_le, x0_ge] = eq_ineqs(vec![1, 0], 0);
    let safe_spec = MultiLocSpec {
        its: outer_incall_its(),
        mode: MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: 0,
            bad_guard: conj(vec![x0_le, x0_ge]),
            bad_mod_guards: Vec::new(),
        }),
    };

    // 1. Tampered PerLocOctagon (non-octagonal coeff + missing InCall guard).
    let non_oct = MultiLocCert::PerLocOctagon {
        per_loc_bounds: vec![
            vec![ItsLinIneq::new(vec![-2, 0], -2)],
            vec![ItsLinIneq::new(vec![0, -1], -1)],
        ],
    };
    assert!(!verify_multiloc_cert(&safe_spec, &non_oct));
    assert!(export_multiloc_smt2(&safe_spec, &non_oct).is_none());
    assert!(export_multiloc_lean4(&safe_spec, &non_oct).is_none());
    assert!(!verify_multiloc_cert(
        &safe_spec,
        &MultiLocCert::PerLocOctagon {
            per_loc_bounds: vec![vec![ItsLinIneq::new(vec![-1, 0], -1)], Vec::new()],
        }
    ));

    // 2. Tampered PerLocFarkasPolyhedron (wrong loc count + weakened bound).
    assert!(!verify_multiloc_cert(
        &safe_spec,
        &MultiLocCert::PerLocFarkasPolyhedron {
            per_loc_inv: vec![ItsConjunction::truth()],
        }
    ));
    assert!(!verify_multiloc_cert(
        &safe_spec,
        &MultiLocCert::PerLocFarkasPolyhedron {
            per_loc_inv: vec![
                conj(vec![ItsLinIneq::new(vec![-1, 0], 0)]),
                ItsConjunction::truth(),
            ],
        }
    ));

    // 3. Tampered PerLocModular (out-of-range residue).
    assert!(!verify_multiloc_cert(
        &safe_spec,
        &MultiLocCert::PerLocModular {
            modulus: 2,
            per_loc_expr: vec![ItsLinExpr::var(2, 0); 2],
            per_loc_residues: vec![vec![2], vec![0]],
        }
    ));

    // 4. Tampered PerLocRanking (sign flip + too-high lower bound).
    let term_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 1,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![mk_rule(
                "dec",
                0,
                0,
                vec![ItsLinIneq::new(vec![-1], -1)],
                vec![],
                vec![ItsLinExpr::new(vec![1], -1)],
            )],
        },
        mode: MultiLocMode::Termination,
    };
    assert!(!verify_multiloc_cert(
        &term_spec,
        &MultiLocCert::PerLocRanking {
            per_loc_rank: vec![ItsLinExpr::new(vec![-1], 0)],
            lower_bound: 0,
            per_loc_inv: Vec::new(),
            per_loc_rank2: Vec::new(),
            lower_bound2: 0,
        }
    ));
    assert!(!verify_multiloc_cert(
        &term_spec,
        &MultiLocCert::PerLocRanking {
            per_loc_rank: vec![ItsLinExpr::new(vec![1], 0)],
            lower_bound: 2,
            per_loc_inv: Vec::new(),
            per_loc_rank2: Vec::new(),
            lower_bound2: 0,
        }
    ));
    assert!(verify_multiloc_cert(
        &term_spec,
        &MultiLocCert::PerLocRanking {
            per_loc_rank: vec![ItsLinExpr::new(vec![1], 0)],
            lower_bound: 1,
            per_loc_inv: Vec::new(),
            per_loc_rank2: Vec::new(),
            lower_bound2: 0,
        }
    ));

    // 5. Tampered FinitePathTermination (under-counted DAG depth).
    let dag_spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs: 3,
            num_vars: 1,
            init_loc: 0,
            init_constraints: ItsConjunction::truth(),
            rules: vec![
                mk_rule("a", 0, 1, vec![], vec![], vec![ItsLinExpr::new(vec![1], 1)]),
                mk_rule("b", 1, 2, vec![], vec![], vec![ItsLinExpr::new(vec![1], 1)]),
            ],
        },
        mode: MultiLocMode::Termination,
    };
    assert!(!verify_multiloc_cert(
        &dag_spec,
        &MultiLocCert::FinitePathTermination { max_steps: 1 }
    ));
    assert!(verify_multiloc_cert(
        &dag_spec,
        &MultiLocCert::FinitePathTermination { max_steps: 2 }
    ));
}
