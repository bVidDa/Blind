//! Wave 70 integration tests: Hierarchical Axiom 18 (`HierBackwardBasinCert`) —
//! both Path 1 (`StutteringFlatBasin`) and Path 2 (`DirectCallPreservingBasin`) —
//! plus zero-axiom Lean 4.36.0 live verification (`emit_lean4_hier_backward_basin`).

use blind_bigint::Nat;
use blind_codec::{decode, Limits, Node, Row};
use blind_core::l0::hier_past_basin::{
    try_prove_never_hier_backward_basin, try_prove_never_hier_direct_basin,
    try_prove_never_hier_stuttering_basin, verify_hier_backward_basin_cert, HierBackwardBasinCert,
    HierBackwardBasinKind,
};
use blind_core::literal::step_region_literal;
use blind_core::proof_cert::emit_lean4_hier_backward_basin;
use blind_ir::lower_tree;
use smallvec::smallvec;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row::new(s, g, t)
}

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

fn audit_zero_axiom_basin(src: &str, theorem_name: &str, label: &str) {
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
        src.contains(&format!("theorem {theorem_name} (t : Nat)")),
        "[{label}] missing main theorem `{theorem_name}`:\n{src}"
    );
}

fn verify_live_lean4(src: &str, label: &str) {
    let Some(lean) = find_lean_exe() else {
        eprintln!("[w70] skipping live lean4 check for {label} (lean binary not found)");
        return;
    };
    let tmp = std::env::temp_dir().join(format!(
        "blind_w70_hier_basin_{label}_{}.lean",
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

#[test]
fn wave70_path1_stuttering_flat_basin_and_live_lean4() {
    // Single-CALL L1 with counter = var 1 (never decremented, only incremented by CALL):
    // Call(timer=0, guard=None, counter=1) { (2||) }; post-op: (1||3)? No, keep var 1 strictly positive!
    // Canonical PID 21: Call(header=((0,),(),(1,)), body=(((2,),(),()),))
    // Starting from [2, 1, 3], stop_var = 1 (counter) stays >= 1 forever!
    // Note: stop_var = 1 IS the CallNode counter, so Path 2 cannot be oblivious to var 1,
    // while Path 1 (StutteringFlatBasin) proves it via `flatten_l1_to_l0`!
    let ir21 = lower_tree(&decode(&Nat::from_u64(21), &Limits::default(), None).unwrap()).unwrap();
    let init = nats(&[2, 1, 3]);
    let cert = try_prove_never_hier_stuttering_basin(&ir21, &init, 1)
        .expect("Path 1 StutteringFlatBasin must prove PID 21 counter > 0");
    assert!(matches!(
        cert.kind,
        HierBackwardBasinKind::StutteringFlatBasin { .. }
    ));
    assert!(verify_hier_backward_basin_cert(&ir21, &init, &cert));

    // Verify combined entry point also proves it.
    let cert2 = try_prove_never_hier_backward_basin(&ir21, &init, 1).unwrap();
    assert!(verify_hier_backward_basin_cert(&ir21, &init, &cert2));

    // Emit and live-verify Lean 4.36.0 proof!
    let lean_src = emit_lean4_hier_backward_basin(&ir21, &init, &cert, "pid21_counter_never_zero")
        .expect("emit Lean 4 for StutteringFlatBasin");
    audit_zero_axiom_basin(&lean_src, "pid21_counter_never_zero", "stuttering_pid21");
    verify_live_lean4(&lean_src, "stuttering_pid21");
}

#[test]
fn wave70_path2_direct_call_preserving_basin_and_live_lean4() {
    // 1. Pre-call FlatBlock + Guarded CallNode + Post-call FlatBlock:
    //    (flatten_l1_to_l0 returns None because of pre-call ops!)
    //    Pre: (2 || 3) -> wait: let's have a non-trivial 2-layer backward basin!
    //    Pre:  delta(2, 3) -> ()   (consumes min(x2, x3); x2 > x3 preserves x2 > 0!)
    //    Call: Call(0 | 1 | ) { (4 || ) }   (body doesn't touch 2 or 3)
    //    Post: (3 || 4)            (drains x3 into x4; never decreases x2!)
    //    Wait: even more interesting — body ALSO touches stop_var via a basin-preserving op!
    //    Pre:  (3 || 2)  (adds x3 into x2)
    //    Call: Call(0 | 1 | ) { delta(2, 4) -> (2,) }? No, canonical ops have disjoint src/tgt.
    //    Use:
    //      Pre:  (3 || 2)            (x2' = x2 + x3, x3' = 0)
    //      Call: Call(0 | 1 | ) { (4 || 2) }  (body adds x4 into x2, never drains x2!)
    //      Post: delta(2, 3) -> ()   (drains min(x2, x3); x2 == 0 after delta iff x2 <= x3 before!)
    //    Let's trace `stop_var = 2`:
    //    At `init = [2, 1, 5, 1, 2]`:
    //      Pre: (3||2) sets x2=6, x3=0.
    //      Call: body adds x4 into x2 (x2=8, x4=0).
    //      Post: delta(2,3) with x3=0 is a no-op -> x2=8 > 0!
    //    And check backward closure of B = { x2 == 0, x2 <= x3 }? Wait: Pre (3||2) maps (x2,x3) to (x2+x3, 0),
    //    so pullback of { x2 <= x3 } under Pre is { x2 + x3 <= 0 } = { x2 == 0 && x3 == 0 } ⊆ { x2 == 0 }!
    //    Wait: what about pullback of { x2 <= x3 } under Post delta(2, 3)?
    //    Under delta(2,3), x2' = max(0, x2 - x3), x3' = max(0, x3 - x2).
    //    x2' <= x3' iff x2 <= x3! So B = { x2 == 0, x2 <= x3 } is 100% CLOSED under Pre, Call body, AND Post!
    // Canonical first-appearance order: 0, 1, 2, 3, 4
    //   Pre:  (0 || 1)                     (x1' = x1 + x0, x0' = 0)
    //   Call: Call(2 | 3 | ) { (4 || 1) }  (body adds x4 into x1, never drains x1)
    //   Post: delta(0, 1) -> ()            (drains min(x0, x1); x1' == 0 iff x1 <= x0)
    // For stop_var = 1, B = { x1 == 0, x0 > 0 && x1 <= x0 } is jointly backward-closed
    // under Pre, Call body, and Post, and oblivious to timer=2!
    let tree = vec![
        Node::Ordinary(mk_row(&[0], &[], &[1])),
        Node::Call {
            header: Row::new(smallvec![2], smallvec![3], smallvec![]),
            body: vec![Node::Ordinary(mk_row(&[4], &[], &[1]))],
        },
        Node::Ordinary(mk_row(&[0, 1], &[], &[])),
    ];
    let ir = lower_tree(&tree).expect("lower direct basin CALL region");
    assert_eq!(ir.depth, 1);
    assert_eq!(ir.width, 5);
    let init = nats(&[1, 5, 2, 1, 2]);

    // Stuttering path returns None because of pre-call ops!
    assert!(try_prove_never_hier_stuttering_basin(&ir, &init, 1).is_none());

    // Direct path proves it with a nontrivial multi-cone basin!
    let cert = try_prove_never_hier_backward_basin(&ir, &init, 1)
        .expect("Path 2 DirectCallPreservingBasin must prove region");
    match &cert.kind {
        HierBackwardBasinKind::DirectCallPreservingBasin { basin_cert } => {
            assert!(
                basin_cert.cones.len() >= 2,
                "expected nontrivial multi-cone basin, got {} cones",
                basin_cert.cones.len()
            );
        }
        other => panic!("expected DirectCallPreservingBasin, got {other:?}"),
    }
    assert!(verify_hier_backward_basin_cert(&ir, &init, &cert));

    // Confirm literal forward execution stays > 0 for 20 steps.
    let mut st = init.clone();
    let budget = blind_bigint::BitBudget::default();
    for _ in 0..20 {
        assert!(!st[1].is_zero());
        step_region_literal(&ir, &mut st, &budget).unwrap();
    }

    // Emit and live-verify Lean 4.36.0 proof!
    let lean_src =
        emit_lean4_hier_backward_basin(&ir, &init, &cert, "direct_pre_call_post_never_zero")
            .expect("emit Lean 4 for DirectCallPreservingBasin");
    audit_zero_axiom_basin(
        &lean_src,
        "direct_pre_call_post_never_zero",
        "direct_multi_cone",
    );
    assert!(lean_src.contains("def iterBody0"));
    assert!(lean_src.contains("def stepCall0"));
    assert!(lean_src.contains("def stepRegion"));
    verify_live_lean4(&lean_src, "direct_multi_cone");

    // 2. Also test unguarded CALL where body preserves a delta basin on stop_var itself:
    //    Call(0||) { delta(1, 2) -> () } with init = [3, 5, 1] -> x1 > x2 is preserved forever!
    //    Wait: delta(1,2) -> () has x1' = x1 - x2, x2' = 0 when x1 > x2, so B = { x1 == 0, x1 <= x2 }
    //    is saturated in 1 layer!
    let delta_body_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![]),
        body: vec![Node::Ordinary(mk_row(&[1, 2], &[], &[]))],
    }];
    let ir_db = lower_tree(&delta_body_tree).unwrap();
    let init_db = nats(&[3, 5, 1]);
    let cert_db = try_prove_never_hier_direct_basin(&ir_db, &init_db, 1)
        .expect("DirectCallPreservingBasin must prove delta-body CALL");
    assert!(verify_hier_backward_basin_cert(&ir_db, &init_db, &cert_db));
    let lean_db =
        emit_lean4_hier_backward_basin(&ir_db, &init_db, &cert_db, "delta_body_call_never")
            .expect("emit Lean 4 for delta-body CALL");
    audit_zero_axiom_basin(&lean_db, "delta_body_call_never", "direct_delta_body");
    verify_live_lean4(&lean_db, "direct_delta_body");
}

#[test]
fn wave70_hier_basin_soundness_rejections() {
    // 1. Halting state MUST be rejected by BOTH provers and verifier!
    //    Call(0||) { delta(1, 2) -> () } at [3, 2, 5] halts (x1 becomes 0 in 1 body step)!
    let delta_body_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![]),
        body: vec![Node::Ordinary(mk_row(&[1, 2], &[], &[]))],
    }];
    let ir_db = lower_tree(&delta_body_tree).unwrap();
    let halt_init = nats(&[3, 2, 5]);
    assert!(try_prove_never_hier_backward_basin(&ir_db, &halt_init, 1).is_none());

    // 2. Tampered certificate (claiming valid cert on halting initial state) MUST fail micro-verifier!
    let good_init = nats(&[3, 5, 1]);
    let good_cert = try_prove_never_hier_direct_basin(&ir_db, &good_init, 1).unwrap();
    assert!(!verify_hier_backward_basin_cert(
        &ir_db, &halt_init, &good_cert
    ));
    assert!(emit_lean4_hier_backward_basin(&ir_db, &halt_init, &good_cert, "tampered").is_none());

    // 3. Tampered certificate referencing timer variable in DirectCallPreservingBasin MUST fail!
    let mut bad_cert: HierBackwardBasinCert = good_cert.clone();
    bad_cert.stop_var = 0; // timer!
    assert!(!verify_hier_backward_basin_cert(
        &ir_db, &good_init, &bad_cert
    ));

    // 4. Initial state with stop_var == 0 MUST fail!
    assert!(try_prove_never_hier_backward_basin(&ir_db, &nats(&[3, 0, 1]), 1).is_none());

    // 5. Flat L0 program (no CALL) MUST return None.
    let ir2 = lower_tree(&decode(&Nat::from_u64(2), &Limits::l0(), None).unwrap()).unwrap();
    assert!(try_prove_never_hier_backward_basin(&ir2, &nats(&[1, 1]), 0).is_none());
}
