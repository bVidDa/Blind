//! Wave 68 integration tests: Zero-axiom Lean 4.36.0 certifier for hierarchical `CALL`
//! backward pre-image infinite rays (`export_lean4_call_infinite_ray`).

use blind_bigint::Nat;
use blind_codec::{decode, Limits, Node, Row};
use blind_core::proof_cert::export_lean4_call_infinite_ray;
use blind_ir::lower_tree;
use smallvec::smallvec;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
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

fn audit_zero_axiom(src: &str, theorem_name: &str, label: &str) {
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
        src.contains(&format!("theorem {theorem_name} (k : Nat)")),
        "[{label}] missing main theorem `{theorem_name}`:\n{src}"
    );
    assert!(
        src.contains(&format!("theorem {theorem_name}_injective")),
        "[{label}] missing injectivity theorem `{theorem_name}_injective`:\n{src}"
    );
}

fn verify_live_lean4(src: &str, label: &str) {
    let lean = find_lean_exe().expect("live Lean 4.36.0 (`lean.exe`) must be available");
    let tmp = std::env::temp_dir().join(format!(
        "blind_w68_hier_past_{label}_{}.lean",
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
fn wave68_flagship_call_pids_19_20_21_41_live_lean4() {
    let cases: &[(u64, &[u64], &str)] = &[
        (19, &[0, 0], "pid19_infinite_predecessors"),
        (20, &[0, 1, 0], "pid20_infinite_predecessors"),
        (21, &[0, 3, 0], "pid21_infinite_predecessors"),
        (41, &[0, 0, 0], "pid41_infinite_predecessors"),
    ];

    for &(pid, target_u64, thm) in cases {
        let nodes = decode(&Nat::from_u64(pid), &Limits::default(), None).expect("decode PID");
        let ir = lower_tree(&nodes).expect("lower PID");
        let target = nats(target_u64);

        let lean_src = export_lean4_call_infinite_ray(&ir, &target, thm)
            .unwrap_or_else(|| panic!("expected InfiniteRay Lean 4 proof for PID {pid}"));
        audit_zero_axiom(&lean_src, thm, &format!("pid_{pid}"));
        assert!(lean_src.contains("def evalOp0"));
        assert!(lean_src.contains("def iterBody"));
        assert!(lean_src.contains("def evalCall"));
        verify_live_lean4(&lean_src, &format!("pid_{pid}"));
    }
}

#[test]
fn wave68_general_depth1_call_rays_live_lean4() {
    // 1. Counter-bounded delta body sink ray:
    //    Call(header=((0,), (), (1,)), body=(((2, 3), (), ()),)) at [0, 2, 0, 0]
    let delta_sink_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![1]),
        body: vec![Node::Ordinary(Row::new(
            smallvec![2, 3],
            smallvec![],
            smallvec![],
        ))],
    }];
    let delta_ir = lower_tree(&delta_sink_tree).expect("lower delta sink CALL");
    let delta_src =
        export_lean4_call_infinite_ray(&delta_ir, &nats(&[0, 2, 0, 0]), "delta_counter_body_sink")
            .expect("must certify counter-bounded delta sink CALL");
    audit_zero_axiom(&delta_src, "delta_counter_body_sink", "delta_sink");
    verify_live_lean4(&delta_src, "delta_sink");

    // 2. Guarded counter-bounded body sink ray:
    //    Call(header=((0,), (1,), (2,)), body=(((3,), (), ()),)) at [0, 1, 2, 0]
    let guarded_sink_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![1], smallvec![2]),
        body: vec![Node::Ordinary(Row::new(
            smallvec![3],
            smallvec![],
            smallvec![],
        ))],
    }];
    let guarded_ir = lower_tree(&guarded_sink_tree).expect("lower guarded sink CALL");
    let guarded_src = export_lean4_call_infinite_ray(
        &guarded_ir,
        &nats(&[0, 1, 2, 0]),
        "guarded_counter_body_sink",
    )
    .expect("must certify guarded counter-bounded body sink CALL");
    audit_zero_axiom(&guarded_src, "guarded_counter_body_sink", "guarded_sink");
    verify_live_lean4(&guarded_src, "guarded_sink");

    // 3. Period-2 body cycle header-draining ray (canonical order: 0=timer, 1=a, 2=tmp, 3=b):
    //    Call(header=((0,), (), ()), body=[(1||2), (3||1), (2||3)]) at [0, 1, 0, 2]
    let period2_tree = vec![Node::Call {
        header: Row::new(smallvec![0], smallvec![], smallvec![]),
        body: vec![
            Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![2])),
            Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![1])),
            Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![3])),
        ],
    }];
    let period2_ir = lower_tree(&period2_tree).expect("lower period-2 CALL");
    let period2_src =
        export_lean4_call_infinite_ray(&period2_ir, &nats(&[0, 1, 0, 2]), "period2_header_drain")
            .expect("must certify period-2 header-draining CALL");
    audit_zero_axiom(&period2_src, "period2_header_drain", "period2");
    verify_live_lean4(&period2_src, "period2");

    // 4. Multi-item depth-1 region: FlatBlock prefix + CallNode + FlatBlock suffix
    //    Canonical order: Prefix (0||1); Call (2||) [(3||)]; Suffix (1||4) at [0, 0, 0, 0, 5]
    let multi_tree = vec![
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![1])),
        Node::Call {
            header: Row::new(smallvec![2], smallvec![], smallvec![]),
            body: vec![Node::Ordinary(Row::new(
                smallvec![3],
                smallvec![],
                smallvec![],
            ))],
        },
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![4])),
    ];
    let multi_ir = lower_tree(&multi_tree).expect("lower multi-item CALL");
    let multi_src =
        export_lean4_call_infinite_ray(&multi_ir, &nats(&[0, 0, 0, 0, 5]), "multi_item_call_ray")
            .expect("must certify multi-item depth-1 CALL region");
    audit_zero_axiom(&multi_src, "multi_item_call_ray", "multi_item");
    assert!(multi_src.contains("def evalRegion"));
    verify_live_lean4(&multi_src, "multi_item");
}

#[test]
fn wave68_hier_past_lean4_soundness_rejections() {
    // PID 19 at [0, 1] has only 1 finite predecessor ([0, 1]); NOT an InfiniteRay!
    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
    assert!(
        export_lean4_call_infinite_ray(&ir19, &nats(&[0, 1]), "bad_finite").is_none(),
        "PID 19 at (0, 1) is Finite(1) and must return None"
    );
    // PID 19 at [1, 0] is GardenOfEden (timer > 0 on exit)!
    assert!(
        export_lean4_call_infinite_ray(&ir19, &nats(&[1, 0]), "bad_goe").is_none(),
        "PID 19 at (1, 0) is GardenOfEden and must return None"
    );

    // PID 20 at [0, 0, 1]: guard == 0 and body doesn't touch guard -> Finite(1)!
    let ir20 = lower_tree(&decode(&Nat::from_u64(20), &Limits::default(), None).unwrap()).unwrap();
    assert!(
        export_lean4_call_infinite_ray(&ir20, &nats(&[0, 0, 1]), "bad_guard_zero").is_none(),
        "PID 20 at (0, 0, 1) is Finite(1) and must return None"
    );

    // PID 21 at [0, 0, 0]: counter == 0 forces k == 0 -> Finite(1)!
    let ir21 = lower_tree(&decode(&Nat::from_u64(21), &Limits::default(), None).unwrap()).unwrap();
    assert!(
        export_lean4_call_infinite_ray(&ir21, &nats(&[0, 0, 0]), "bad_counter_zero").is_none(),
        "PID 21 at (0, 0, 0) is Finite(1) and must return None"
    );

    // Flat L0 PID 2 (no CALL): must return None.
    let ir2 = lower_tree(&decode(&Nat::from_u64(2), &Limits::l0(), None).unwrap()).unwrap();
    assert!(export_lean4_call_infinite_ray(&ir2, &nats(&[0, 0]), "bad_flat").is_none());

    // Dimension mismatch & invalid theorem names: must return None.
    assert!(export_lean4_call_infinite_ray(&ir19, &nats(&[0]), "bad_dim").is_none());
    assert!(export_lean4_call_infinite_ray(&ir19, &nats(&[0, 0]), "").is_none());
    assert!(export_lean4_call_infinite_ray(&ir19, &nats(&[0, 0]), "123bad").is_none());
    assert!(export_lean4_call_infinite_ray(&ir19, &nats(&[0, 0]), "bad name").is_none());
}
