//! Wave 69 integration tests: Exact Symbolic `L1 -> L0` Reduction & Zero-Axiom Lean 4.36.0
//! Equivalence Certificates (`reduce_l1_to_l0`, `emit_lean4_l1_reduce`).

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits, Node, Row};
use blind_core::hierarchy::{emit_lean4_l1_reduce, reduce_l1_to_l0, L1ReduceRegime, L1Reduction};
use blind_core::literal::{step_ops_nat, step_region_literal};
use blind_ir::{lower_tree, RegionIr, RegionItem};
use smallvec::smallvec;
use std::sync::Arc;

fn find_lean_exe() -> Option<std::path::PathBuf> {
    if let Ok(out) = std::process::Command::new("lean").arg("--version").output() {
        if out.status.success() {
            return Some(std::path::PathBuf::from("lean"));
        }
    }
    let home = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME"))?;
    let cand = std::path::PathBuf::from(home)
        .join(".elan")
        .join("bin")
        .join(if cfg!(windows) { "lean.exe" } else { "lean" });
    cand.is_file().then_some(cand)
}

fn audit_zero_axiom(src: &str, expected_thm: &str, label: &str) {
    assert!(!src.trim().is_empty(), "[{label}] empty Lean 4 output");
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        for bad in [
            "axiom ",
            "sorry",
            "admit",
            "import Mathlib",
            "native_decide",
            "unsafe ",
            "implemented_by",
        ] {
            assert!(
                !code.contains(bad),
                "[{label}] forbidden Lean 4 token `{bad}` on line {}:\n{src}",
                lineno + 1
            );
        }
    }
    assert!(
        src.contains(expected_thm),
        "[{label}] missing expected theorem `{expected_thm}`:\n{src}"
    );
}

fn verify_live_lean4(src: &str, label: &str) {
    let lean = find_lean_exe().expect("live Lean 4.36.0 (`lean.exe`) must be available");
    let tmp = std::env::temp_dir().join(format!(
        "blind_w69_l1_reduce_{label}_{}.lean",
        std::process::id()
    ));
    std::fs::write(&tmp, src).expect("write temp lean file");
    let out = std::process::Command::new(&lean)
        .arg(&tmp)
        .output()
        .expect("run lean");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "[{label}] live Lean 4.36.0 rejected proof!\nstdout:\n{}\nstderr:\n{}\n--- SOURCE ---\n{src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn count_call_iters_single(region: &RegionIr, init: &[Nat]) -> u64 {
    for item in &region.items {
        if let RegionItem::CallNode {
            timer,
            guard,
            child,
            local_to_parent,
            ..
        } = item
        {
            let k = init[*timer as usize].to_u64().unwrap();
            let Some(gv) = *guard else {
                return k;
            };
            let body: Vec<_> = child
                .flat_ops()
                .unwrap()
                .iter()
                .map(|op| op.remap(local_to_parent))
                .collect();
            let mut st = init.to_vec();
            let mut done = 0u64;
            while done < k && !st[gv as usize].is_zero() {
                step_ops_nat(&body, &mut st);
                done += 1;
            }
            return done;
        }
    }
    0
}

fn verify_corner_grid(region: &RegionIr, red: &L1Reduction, grid: &[u64], label: &str) {
    let w = region.width;
    let total = grid.len().pow(w as u32);
    for idx in 0..total {
        let mut n = idx;
        let mut init = Vec::with_capacity(w);
        for _ in 0..w {
            init.push(Nat::from_u64(grid[n % grid.len()]));
            n /= grid.len();
        }
        let mut l1_st = init.clone();
        step_region_literal(region, &mut l1_st, &BitBudget::default())
            .expect("step_region_literal");

        let mut flat_st = red.map_initial(&init).expect("map_initial");
        if red.is_exact_one_pass() {
            step_ops_nat(&red.flat_ops, &mut flat_st);
            let proj = red.project_state(&flat_st).expect("project_state");
            assert_eq!(
                proj, l1_st,
                "[{label}] exact 1-pass mismatch on init {init:?} (regime={:?})",
                red.regime
            );
        } else {
            let k = count_call_iters_single(region, &init);
            for _ in 0..=k {
                step_ops_nat(&red.flat_ops, &mut flat_st);
            }
            let proj = red.project_state(&flat_st).expect("project_state");
            assert_eq!(
                proj,
                l1_st,
                "[{label}] stuttering mismatch after k+1={} ticks on init {init:?}",
                k + 1
            );
            assert_eq!(flat_st[red.phase_one_var.unwrap()], Nat::ONE);
            assert_eq!(flat_st[red.phase_active_var.unwrap()], Nat::ZERO);
        }
    }
}

fn decode_l1(pid: u64) -> Arc<RegionIr> {
    let nodes = decode(&Nat::from_u64(pid), &Limits::default(), None).expect("decode PID");
    lower_tree(&nodes).expect("lower PID")
}

#[test]
fn wave69_flagship_call_19_20_21_41_and_dead_calls_live_lean4() {
    // 1. CALL 19: IdempotentPreGuard with orig_to_flat == [1, 0], 0 extra vars.
    let ir19 = decode_l1(19);
    let red19 = reduce_l1_to_l0(&ir19).expect("CALL 19 must reduce");
    assert_eq!(red19.regime, L1ReduceRegime::IdempotentPreGuard);
    assert_eq!(red19.extra_vars, 0);
    assert_eq!(red19.orig_to_flat, vec![1, 0]);
    assert!(red19.pid_dec.is_some());
    verify_corner_grid(&ir19, &red19, &[0, 1, 2, 5], "call_19");
    let lean19 = emit_lean4_l1_reduce(&ir19, &red19).expect("Lean 4 for CALL 19");
    audit_zero_axiom(&lean19, "theorem l1_reduce_equiv", "call_19");
    verify_live_lean4(&lean19, "call_19");

    // 2. CALL 20: genuinely guarded ((2,),(0,1),()); ((0,),(1,),()), NOT L0 25!
    let ir20 = decode_l1(20);
    let red20 = reduce_l1_to_l0(&ir20).expect("CALL 20 must reduce");
    assert_eq!(red20.regime, L1ReduceRegime::IdempotentPreGuard);
    assert_eq!(red20.extra_vars, 0);
    assert_ne!(red20.pid_dec.as_deref(), Some("25"), "CALL 20 != L0 25!");
    verify_corner_grid(&ir20, &red20, &[0, 1, 2, 5], "call_20");
    let lean20 = emit_lean4_l1_reduce(&ir20, &red20).expect("Lean 4 for CALL 20");
    audit_zero_axiom(&lean20, "theorem l1_reduce_equiv", "call_20");
    verify_live_lean4(&lean20, "call_20");

    // 3. CALL 21 & CALL 41: exact symbolic reduction, NEVER spurious L0 45!
    for pid in [21u64, 41u64] {
        let ir = decode_l1(pid);
        let red = reduce_l1_to_l0(&ir).unwrap_or_else(|| panic!("CALL {pid} must reduce"));
        if pid == 41 {
            assert_ne!(
                red.pid_dec.as_deref(),
                Some("45"),
                "CALL 41 must NOT spuriously reduce to L0 45"
            );
        }
        verify_corner_grid(&ir, &red, &[0, 1, 2, 5], &format!("call_{pid}"));
        let lean = emit_lean4_l1_reduce(&ir, &red).expect("Lean 4 emitter");
        let thm = if red.is_exact_one_pass() {
            "theorem l1_reduce_equiv"
        } else {
            "theorem l1_reduce_stuttering_equiv"
        };
        audit_zero_axiom(&lean, thm, &format!("call_{pid}"));
        verify_live_lean4(&lean, &format!("call_{pid}"));
    }

    // 4. Dead calls: CALL 903, 909, 915, 925 -> DeadCallElim (0 extra vars).
    for pid in [903u64, 909, 915, 925] {
        let ir = decode_l1(pid);
        let red = reduce_l1_to_l0(&ir).unwrap_or_else(|| panic!("CALL {pid} must reduce"));
        assert_eq!(
            red.regime,
            L1ReduceRegime::DeadCallElim,
            "CALL {pid} must be DeadCallElim"
        );
        assert_eq!(red.extra_vars, 0);
        verify_corner_grid(&ir, &red, &[0, 1, 2, 5], &format!("call_{pid}"));
        let lean = emit_lean4_l1_reduce(&ir, &red).expect("Lean 4 for dead call");
        audit_zero_axiom(&lean, "theorem l1_reduce_equiv", &format!("call_{pid}"));
        verify_live_lean4(&lean, &format!("call_{pid}"));
    }
}

#[test]
fn wave69_all_three_regimes_complex_programs_live_lean4() {
    // 1. DeadCallElim via dead guard with pre-op and post-op:
    //    (1||); Call((0, (1,), (2,)), [(3||)]); (0||2)
    let dead_guard_ir = lower_tree(&[
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![])),
        Node::Call {
            header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![3],
                smallvec![],
                smallvec![],
            ))],
        },
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![2])),
    ])
    .unwrap();
    let r_dg = reduce_l1_to_l0(&dead_guard_ir).expect("dead guard reduces");
    assert_eq!(r_dg.regime, L1ReduceRegime::DeadCallElim);
    verify_corner_grid(&dead_guard_ir, &r_dg, &[0, 1, 2, 5], "dead_guard");
    let l_dg = emit_lean4_l1_reduce(&dead_guard_ir, &r_dg).expect("lean dead_guard");
    audit_zero_axiom(&l_dg, "theorem l1_reduce_equiv", "dead_guard");
    verify_live_lean4(&l_dg, "dead_guard");

    // 2. IdempotentPreGuard (MustZero chain: 2->3; 3->4) + counter 1 + post-op (1||4):
    let chain_ir = lower_tree(&[
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![4])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![4])),
    ])
    .unwrap();
    let r_ch = reduce_l1_to_l0(&chain_ir).expect("chain idempotent reduces");
    assert_eq!(r_ch.regime, L1ReduceRegime::IdempotentPreGuard);
    verify_corner_grid(&chain_ir, &r_ch, &[0, 1, 2], "idemp_chain");
    let l_ch = emit_lean4_l1_reduce(&chain_ir, &r_ch).expect("lean idemp_chain");
    audit_zero_axiom(&l_ch, "theorem l1_reduce_equiv", "idemp_chain");
    verify_live_lean4(&l_ch, "idemp_chain");

    // 3. IdempotentPreGuard (NoTargetFeedsRead delta body + guarded call + counter):
    //    Call((0, (1,), (2,)), [delta(3, 4) -> ()])
    let delta_idemp_ir = lower_tree(&[Node::Call {
        header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
        body: vec![Node::Ordinary(Row::new(
            smallvec![3, 4],
            smallvec![],
            smallvec![],
        ))],
    }])
    .unwrap();
    let r_di = reduce_l1_to_l0(&delta_idemp_ir).expect("delta idempotent reduces");
    assert_eq!(r_di.regime, L1ReduceRegime::IdempotentPreGuard);
    verify_corner_grid(&delta_idemp_ir, &r_di, &[0, 1, 2], "idemp_delta");
    let l_di = emit_lean4_l1_reduce(&delta_idemp_ir, &r_di).expect("lean idemp_delta");
    audit_zero_axiom(&l_di, "theorem l1_reduce_equiv", "idemp_delta");
    verify_live_lean4(&l_di, "idemp_delta");

    // 4. StutteringFlatten (unguarded non-idempotent doubling/swap body + counter + post-op):
    //    Call((0, (), (1,)), [(2||3), (3||2)]) — wait: swap with tmp (2||3),(4||2),(3||4)
    let stut_un_ir = lower_tree(&[
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
                Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![4])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![])),
    ])
    .unwrap();
    let r_su = reduce_l1_to_l0(&stut_un_ir).expect("stuttering unguarded reduces");
    assert_eq!(r_su.regime, L1ReduceRegime::StutteringFlatten);
    assert_eq!(r_su.extra_vars, 2);
    verify_corner_grid(&stut_un_ir, &r_su, &[0, 1, 2], "stut_unguarded");
    let l_su = emit_lean4_l1_reduce(&stut_un_ir, &r_su).expect("lean stut_unguarded");
    audit_zero_axiom(
        &l_su,
        "theorem l1_reduce_stuttering_equiv",
        "stut_unguarded",
    );
    verify_live_lean4(&l_su, "stut_unguarded");

    // 5. StutteringFlatten (guarded CALL where body MODIFIES guard — e.g., clamped sub a - k*b):
    //    Call((0, (1,), (2,)), [delta(1, 3) -> (4,); (4||3)])
    let stut_gd_ir = lower_tree(&[Node::Call {
        header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
        body: vec![
            Node::Ordinary(Row::new(smallvec![1, 3], smallvec![], smallvec![4])),
            Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![3])),
        ],
    }])
    .unwrap();
    let r_sg = reduce_l1_to_l0(&stut_gd_ir).expect("stuttering guarded reduces");
    assert_eq!(r_sg.regime, L1ReduceRegime::StutteringFlatten);
    assert_eq!(r_sg.extra_vars, 2);
    verify_corner_grid(&stut_gd_ir, &r_sg, &[0, 1, 2], "stut_guarded");
    let l_sg = emit_lean4_l1_reduce(&stut_gd_ir, &r_sg).expect("lean stut_guarded");
    audit_zero_axiom(&l_sg, "theorem l1_reduce_stuttering_equiv", "stut_guarded");
    verify_live_lean4(&l_sg, "stut_guarded");
}

#[test]
fn wave69_canonical_1_to_1000_soundness_audit() {
    let (mut total_l1, mut n_dead, mut n_idemp, mut n_stut, mut n_none) = (0, 0, 0, 0, 0);
    for pid in 1u64..=1000 {
        let Ok(nodes) = decode(&Nat::from_u64(pid), &Limits::default(), None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&nodes) else {
            continue;
        };
        if !ir.has_calls || ir.depth != 1 {
            continue;
        }
        total_l1 += 1;
        match reduce_l1_to_l0(&ir) {
            Some(red) => {
                match red.regime {
                    L1ReduceRegime::DeadCallElim => n_dead += 1,
                    L1ReduceRegime::IdempotentPreGuard | L1ReduceRegime::IdempotentGuardRelay => {
                        n_idemp += 1
                    }
                    L1ReduceRegime::StutteringFlatten => n_stut += 1,
                }
                if ir.width <= 4 {
                    verify_corner_grid(&ir, &red, &[0, 1, 2, 5], &format!("canon_{pid}"));
                } else if ir.width == 5 {
                    verify_corner_grid(&ir, &red, &[0, 1, 2], &format!("canon_{pid}"));
                }
            }
            None => n_none += 1,
        }
    }
    eprintln!(
        "[wave69] Canonical 1..=1000 depth-1 CALL audit: total={total_l1}, dead={n_dead}, idemp={n_idemp}, stut={n_stut}, none={n_none}"
    );
    assert!(total_l1 > 0);
    assert!(n_dead >= 4, "expected at least CALL 903/909/915/925");
    assert!(n_idemp >= 2, "expected at least CALL 19/20");
}
