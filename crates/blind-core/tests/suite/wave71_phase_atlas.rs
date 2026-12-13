//! Wave 71 (`PhaseAtlas` + Parametric Global Lean 4.36.0 & `QF_LIA` SMT-LIB2 Export) test suite.

use blind_bigint::{Nat, SignedInt};
use blind_codec::{decode, Limits};
use blind_core::l0::{
    build_phase_atlas, emit_lean4_phase_atlas_region, emit_smt2_phase_atlas_region,
    prime_decompose, try_certify_never_from_atlas, PhaseCertKind, PhaseKind, Rat,
};
use blind_core::literal::step_ops_nat;
use blind_core::proof_cert::verify_proof_certificate;
use blind_ir::{lower_tree, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

fn sum_densities(atlas: &blind_core::l0::PhaseAtlas) -> Rat {
    let to_rat = |(n, d): &(Nat, Nat)| Rat::from_parts(SignedInt::from_nat(n), d.clone());
    to_rat(&atlas.halt_density)
        .add(&to_rat(&atlas.cycle_density))
        .add(&to_rat(&atlas.div_density))
        .add(&to_rat(&atlas.never_density))
        .add(&to_rat(&atlas.open_density))
}

fn halts_within(ops: &[CompactOp], init: &[Nat], sv: usize, max_steps: usize) -> Option<usize> {
    if init[sv].is_zero() {
        return Some(0);
    }
    let mut st = init.to_vec();
    for step in 1..=max_steps {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() {
            return Some(step);
        }
    }
    None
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

fn audit_lean4_phase_region(src: &str, sv: usize, label: &str) {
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
            "[{label}] forbidden Lean 4 token `{bad}`:\n{src}"
        );
    }
    assert!(
        src.contains("theorem phase_region_never_halts (s0 : State) (h0 : InPhaseRegion s0)"),
        "[{label}] missing universal theorem header:\n{src}"
    );
    let goal = format!("∀ t : Nat, (runSteps t s0).x{sv} > 0");
    assert!(
        src.contains(&goal),
        "[{label}] missing universal safety goal `{goal}`:\n{src}"
    );
}

fn verify_live_lean4(src: &str, label: &str) {
    let lean = find_lean_exe().expect("live Lean 4.36.0 (`lean.exe`) must be available");
    let tmp = std::env::temp_dir().join(format!(
        "blind_w71_atlas_{label}_{}.lean",
        std::process::id()
    ));
    std::fs::write(&tmp, src).expect("write temp lean file");
    let out = std::process::Command::new(&lean)
        .arg(&tmp)
        .output()
        .expect("run lean.exe");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "[{label}] live Lean 4.36.0 rejected proof!\nstdout:\n{}\nstderr:\n{}\n--- SOURCE ---\n{src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn verify_live_z3_qflia(smt2: &str, label: &str) {
    assert!(
        smt2.contains("(set-logic QF_LIA)"),
        "[{label}] expected QF_LIA logic header"
    );
    let tmp = std::env::temp_dir().join(format!(
        "blind_w71_atlas_{label}_{}.smt2",
        std::process::id()
    ));
    std::fs::write(&tmp, smt2).expect("write temp smt2 file");
    let script = r#"
import shutil, subprocess, sys
src = open(sys.argv[1], encoding="utf-8").read()
z3_bin = shutil.which("z3")
if z3_bin:
    p = subprocess.run([z3_bin, sys.argv[1]], capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout, p.stderr, file=sys.stderr)
        sys.exit(p.returncode)
    lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
    assert lines == ["unsat", "unsat", "unsat"], f"unexpected z3 output: {lines}"
    sys.exit(0)
import z3
chunks = src.split("(push 1)")
header = chunks[0]
results = []
for ch in chunks[1:]:
    body = ch.split("(check-sat)")[0]
    s = z3.Solver()
    s.from_string(header + "\n" + body)
    results.append(str(s.check()))
assert results == ["unsat", "unsat", "unsat"], f"unexpected z3 results: {results}"
"#;
    let out = std::process::Command::new("python")
        .args(["-c", script, tmp.to_str().unwrap()])
        .output()
        .expect("run python z3 verifier");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "[{label}] live Z3 rejected QF_LIA SMT2 proof!\nstdout:\n{}\nstderr:\n{}\n--- SMT2 ---\n{smt2}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn wave71_analytic_phase_atlases_densities_and_zero_alloc_lookup() {
    // 1. Symmetric delta `((0, 1) || 2)`, stop_var = 0:
    //    `x0 > x1` -> Periodic(1) (density 1/2), `x1 >= x0` -> Halts(1) (density 1/2).
    let ops_delta = vec![op(&[0, 1], &[], &[2])];
    let atlas = build_phase_atlas(&ops_delta, 3, 0).expect("delta atlas");
    assert_eq!(sum_densities(&atlas), Rat::one());
    assert_eq!(atlas.halt_density, (Nat::ONE, Nat::from_u64(2)));
    assert_eq!(atlas.cycle_density, (Nat::ONE, Nat::from_u64(2)));
    assert_eq!(atlas.open_density, (Nat::ZERO, Nat::ONE));
    assert!(atlas.backward_basin.is_some());

    // Interior, boundary equality, and zero-face checks:
    assert_eq!(
        atlas.classify_state(&nats(&[0, 5, 1])).phase,
        PhaseKind::Halts {
            exact_bound: Some(0)
        }
    );
    assert_eq!(
        atlas.classify_state(&nats(&[3, 7, 1])).phase,
        PhaseKind::Halts {
            exact_bound: Some(1)
        }
    );
    assert_eq!(
        atlas.classify_state(&nats(&[5, 5, 1])).phase,
        PhaseKind::Halts {
            exact_bound: Some(1)
        }
    );
    assert_eq!(
        atlas.classify_state(&nats(&[7, 3, 1])).phase,
        PhaseKind::Periodic { period: 1 }
    );
    assert_eq!(
        atlas.classify_state(&nats(&[7, 0, 1])).phase,
        PhaseKind::Periodic { period: 1 }
    );

    // Zero-allocation verification on `classify_state`!
    let probe = nats(&[7, 3, 1]);
    let probe_halt = nats(&[3, 7, 1]);
    let _ = atlas.classify_state(&probe); // warm up
    crate::reset_thread_alloc_stats();
    for _ in 0..1000 {
        let r1 = atlas.classify_state(&probe);
        let r2 = atlas.classify_state(&probe_halt);
        assert!(r1.phase.is_never_halt());
        assert!(matches!(r2.phase, PhaseKind::Halts { .. }));
    }
    let (allocs, alloc_bytes, _) = crate::pause_thread_alloc_stats();
    assert_eq!(
        allocs, 0,
        "classify_state must perform ZERO heap allocations"
    );
    assert_eq!(alloc_bytes, 0, "classify_state must allocate ZERO bytes");

    // Accurate memory accounting & `serde::Serialize` check:
    fn assert_serializable<T: serde::Serialize>(_: &T) {}
    assert!(atlas.approx_bytes() > 0);
    assert_serializable(&atlas);

    // Fast `try_certify_never_from_atlas`:
    assert!(try_certify_never_from_atlas(&ops_delta, &atlas, &nats(&[3, 7, 1])).is_none());
    assert!(try_certify_never_from_atlas(&ops_delta, &atlas, &nats(&[5, 5, 1])).is_none());
    let cert = try_certify_never_from_atlas(&ops_delta, &atlas, &nats(&[7, 3, 1]))
        .expect("certify non-halting state from atlas");
    verify_proof_certificate(&ops_delta, 3, &nats(&[7, 3, 1]), &cert)
        .expect("atlas cert must independently verify");

    // 2. Linear growth `((0) || 0, 1)`: Diverges(degree=1), density 1/1.
    let ops_lin = vec![op(&[0], &[], &[0, 1])];
    let atlas_lin = build_phase_atlas(&ops_lin, 2, 0).expect("linear growth atlas");
    assert_eq!(sum_densities(&atlas_lin), Rat::one());
    assert_eq!(atlas_lin.div_density, (Nat::ONE, Nat::ONE));
    assert_eq!(
        atlas_lin.classify_state(&nats(&[4, 1])).phase,
        PhaseKind::Diverges { growth_degree: 1 }
    );

    // 3. Exponential growth `((0) || 0, 0)`: Diverges(degree=u8::MAX), density 1/1.
    let ops_exp = vec![op(&[0], &[], &[0, 0])];
    let atlas_exp = build_phase_atlas(&ops_exp, 2, 0).expect("exp growth atlas");
    assert_eq!(sum_densities(&atlas_exp), Rat::one());
    assert_eq!(atlas_exp.div_density, (Nat::ONE, Nat::ONE));
    assert_eq!(
        atlas_exp.classify_state(&nats(&[2, 0])).phase,
        PhaseKind::Diverges {
            growth_degree: u8::MAX
        }
    );

    // 4. Period-2 swap `((0) || 2); ((1) || 0); ((2) || 1)`:
    let ops_swap = vec![
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
    ];
    let atlas_swap = build_phase_atlas(&ops_swap, 3, 0).expect("swap atlas");
    assert_eq!(sum_densities(&atlas_swap), Rat::one());
    assert_eq!(atlas_swap.cycle_density, (Nat::ONE, Nat::ONE));
    assert_eq!(
        atlas_swap.classify_state(&nats(&[3, 5, 0])).phase,
        PhaseKind::Periodic { period: 2 }
    );
    assert_eq!(
        atlas_swap.classify_state(&nats(&[3, 0, 0])).phase,
        PhaseKind::Halts {
            exact_bound: Some(1)
        }
    );

    // 5. Empty ops: Periodic(1), density 1/1.
    let atlas_empty = build_phase_atlas(&[], 2, 0).expect("empty atlas");
    assert_eq!(atlas_empty.cycle_density, (Nat::ONE, Nat::ONE));
    assert_eq!(
        atlas_empty.classify_state(&nats(&[1, 0])).phase,
        PhaseKind::Periodic { period: 1 }
    );
}

#[test]
fn wave71_accuracy_sweep_l0_primes_1_to_1000_and_named_pids() {
    let mut pids: Vec<u64> = Vec::new();
    for pid in 1u64..=1000 {
        let (ops, width) = decode_l0(pid);
        if width > 0 && width <= 12 && prime_decompose(&ops, width).is_irreducible_prime {
            pids.push(pid);
        }
    }
    for extra in [2u64, 6399, 7303, 7627, 2402] {
        if !pids.contains(&extra) {
            pids.push(extra);
        }
    }

    let probes: &[[u64; 12]] = &[
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        [5, 2, 7, 3, 1, 4, 6, 2, 3, 5, 1, 2],
        [3, 3, 2, 5, 4, 1, 2, 3, 1, 4, 2, 1],
        [4, 1, 4, 2, 3, 3, 1, 5, 2, 1, 3, 4],
        [2, 5, 1, 0, 3, 2, 4, 1, 0, 2, 5, 1],
        [6, 0, 3, 2, 1, 0, 2, 4, 3, 1, 2, 0],
    ];

    let mut total_cases = 0usize;
    let mut built_atlases = 0usize;
    let mut zero_open_atlases = 0usize;
    let mut states_checked = 0usize;
    let mut certified_non_open_states = 0usize;
    let mut atlas_certs_verified = 0usize;

    for &pid in &pids {
        let (ops, width) = decode_l0(pid);
        if width == 0 || width > 12 {
            continue;
        }
        for sv in 0..width {
            total_cases += 1;
            let Some(atlas) = build_phase_atlas(&ops, width, sv) else {
                continue;
            };
            built_atlases += 1;
            assert_eq!(
                sum_densities(&atlas),
                Rat::one(),
                "PID {pid} sv={sv} densities must sum to 1/1!"
            );
            if atlas.open_density.0.is_zero() {
                zero_open_atlases += 1;
            }
            for p in probes {
                let init = nats(&p[..width]);
                let lookup = atlas.classify_state(&init);
                states_checked += 1;
                let lit_halt = halts_within(&ops, &init, sv, 128);
                match lookup.phase {
                    PhaseKind::Halts { exact_bound } => {
                        certified_non_open_states += 1;
                        let actual = lit_halt.unwrap_or_else(|| {
                            panic!(
                                "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said {:?}, literal did not halt in 128 steps!",
                                &p[..width],
                                lookup
                            )
                        });
                        if let Some(b) = exact_bound {
                            assert!(
                                (actual as u64) <= b,
                                "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas exact_bound={b}, literal halted at {actual}!",
                                &p[..width]
                            );
                        }
                    }
                    PhaseKind::Periodic { period } => {
                        certified_non_open_states += 1;
                        assert!(
                            lit_halt.is_none(),
                            "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said Periodic({period}), literal halted at {:?}!",
                            &p[..width],
                            lit_halt
                        );
                        // Verify trajectory repeats with period dividing `period` after a short transient.
                        let mut traj = vec![init.clone()];
                        let mut cur = init.clone();
                        for _ in 0..40 {
                            step_ops_nat(&ops, &mut cur);
                            traj.push(cur.clone());
                        }
                        let p_us = period as usize;
                        assert!(
                            p_us > 0 && traj[40] == traj[40 - p_us],
                            "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said Periodic({period}), traj[40] != traj[40-p]!",
                            &p[..width]
                        );
                    }
                    PhaseKind::Diverges { .. } | PhaseKind::NeverHalt => {
                        certified_non_open_states += 1;
                        assert!(
                            lit_halt.is_none(),
                            "CONTRADICTION PID {pid} sv={sv} init={:?}: atlas said {:?}, literal halted at {:?}!",
                            &p[..width],
                            lookup,
                            lit_halt
                        );
                    }
                    PhaseKind::Open => {}
                }
                if lookup.phase.is_never_halt() && atlas_certs_verified < 40 {
                    if let Some(cert) = try_certify_never_from_atlas(&ops, &atlas, &init) {
                        verify_proof_certificate(&ops, width, &init, &cert)
                            .expect("try_certify_never_from_atlas cert must verify");
                        atlas_certs_verified += 1;
                    }
                }
            }
        }
    }

    let permille = built_atlases * 1000 / total_cases.max(1);
    eprintln!(
        "[Wave 71 sweep] pids={} cases={} built={}/{} ({}.{}%) zero_open={} states_checked={} non_open_states={} certs_verified={}",
        pids.len(),
        total_cases,
        built_atlases,
        total_cases,
        permille / 10,
        permille % 10,
        zero_open_atlases,
        states_checked,
        certified_non_open_states,
        atlas_certs_verified
    );
    assert!(built_atlases > 0, "must build atlases across L0 primes");
    assert_eq!(
        built_atlases, total_cases,
        "every L0 prime in 1..=1000 + named PIDs should build a PhaseAtlas"
    );
    assert!(atlas_certs_verified >= 10, "must verify >= 10 atlas certs");
}

#[test]
fn wave71_live_lean4_and_z3_parametric_phase_region_proofs() {
    // Test 1: Delta `((0, 1) || 2)`, sv=0 -> relaxed super-cone `x0 > x1` (InductiveCone!).
    let ops_delta = vec![op(&[0, 1], &[], &[2])];
    let atlas_delta = build_phase_atlas(&ops_delta, 3, 0).expect("delta atlas");
    let non_halt_region = atlas_delta
        .regions
        .iter()
        .find(|r| r.phase.is_never_halt() && !r.density_num.is_zero())
        .expect("non-halting delta region");
    let halt_region = atlas_delta
        .regions
        .iter()
        .find(|r| matches!(r.phase, PhaseKind::Halts { .. }))
        .expect("halting delta region");
    assert!(emit_lean4_phase_atlas_region(&ops_delta, 3, 0, halt_region).is_none());
    assert!(emit_smt2_phase_atlas_region(&ops_delta, 3, 0, halt_region).is_none());

    let lean_delta = emit_lean4_phase_atlas_region(&ops_delta, 3, 0, non_halt_region)
        .expect("lean4 delta region");
    let smt_delta =
        emit_smt2_phase_atlas_region(&ops_delta, 3, 0, non_halt_region).expect("smt2 delta region");
    audit_lean4_phase_region(&lean_delta, 0, "delta");
    verify_live_lean4(&lean_delta, "delta");
    verify_live_z3_qflia(&smt_delta, "delta");

    // Test 2: 2-layer backward-basin program `Op0: (0, 1 || ); Op1: (2 || 1)`, sv=0:
    //   Basin = {x0 == 0} U {x0 <= x1 + x2}; cone `x0 > x1 + x2` proved by BackwardBasinComplement or InductiveCone!
    let ops_bb = vec![op(&[0, 1], &[], &[]), op(&[2], &[], &[1])];
    let atlas_bb = build_phase_atlas(&ops_bb, 3, 0).expect("2-layer basin atlas");
    let reg_bb = atlas_bb
        .regions
        .iter()
        .find(|r| r.phase.is_never_halt() && !r.density_num.is_zero())
        .expect("non-halting 2-layer basin region");
    let lean_bb =
        emit_lean4_phase_atlas_region(&ops_bb, 3, 0, reg_bb).expect("lean4 2-layer basin");
    let smt_bb = emit_smt2_phase_atlas_region(&ops_bb, 3, 0, reg_bb).expect("smt2 2-layer basin");
    audit_lean4_phase_region(&lean_bb, 0, "basin2");
    verify_live_lean4(&lean_bb, "basin2");
    verify_live_z3_qflia(&smt_bb, "basin2");

    // Test 3: Non-convex complement (`Op0: (0,1||); Op1: (1||0); Op2: (2||1)`, sv=0):
    //   `x1 > x0 + x2` flips to `x0' > x1' + x2'` in 1 step -> exercises `BackwardBasinComplement`!
    let ops_flip = vec![
        op(&[0, 1], &[], &[]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
    ];
    let atlas_flip = build_phase_atlas(&ops_flip, 3, 0).expect("flip basin atlas");
    assert!(
        atlas_flip.backward_basin.is_some(),
        "flip program must saturate backward basin"
    );
    let mut saw_basin_comp = false;
    for (idx, reg) in atlas_flip.regions.iter().enumerate() {
        if !reg.phase.is_never_halt() || reg.density_num.is_zero() {
            continue;
        }
        if let Some(lean_src) = emit_lean4_phase_atlas_region(&ops_flip, 3, 0, reg) {
            let smt_src =
                emit_smt2_phase_atlas_region(&ops_flip, 3, 0, reg).expect("smt2 flip region");
            let lbl = format!("flip_r{idx}");
            audit_lean4_phase_region(&lean_src, 0, &lbl);
            verify_live_lean4(&lean_src, &lbl);
            verify_live_z3_qflia(&smt_src, &lbl);
            if lean_src.contains("def inBasin") {
                saw_basin_comp = true;
            }
        }
    }
    assert!(
        saw_basin_comp,
        "expected BackwardBasinComplement proof on non-convex flip cone"
    );

    // Test 4: Real decoded L0 primes (including PID 2, 6399, 7303, 7627, 2402 and primes in 1..=1000):
    let mut live_verified = 0usize;
    let mut used_basin_complement = 0usize;
    let mut used_inductive_cone = 0usize;
    let mut candidate_pids = vec![2u64, 2402, 6399, 7303, 7627];
    for pid in 1u64..=1000 {
        let (ops, width) = decode_l0(pid);
        if width > 0
            && width <= 6
            && prime_decompose(&ops, width).is_irreducible_prime
            && !candidate_pids.contains(&pid)
        {
            candidate_pids.push(pid);
        }
    }
    'outer: for &pid in &candidate_pids {
        let (ops, width) = decode_l0(pid);
        if ops.is_empty() || width == 0 || width > 6 {
            continue;
        }
        for sv in 0..width {
            let Some(atlas) = build_phase_atlas(&ops, width, sv) else {
                continue;
            };
            for (ridx, reg) in atlas.regions.iter().enumerate() {
                if !reg.phase.is_never_halt() || reg.density_num.is_zero() {
                    continue;
                }
                let Some(lean_src) = emit_lean4_phase_atlas_region(&ops, width, sv, reg) else {
                    continue;
                };
                let smt_src = emit_smt2_phase_atlas_region(&ops, width, sv, reg)
                    .expect("smt2 must succeed whenever lean4 succeeds");
                let label = format!("pid{pid}_sv{sv}_r{ridx}");
                audit_lean4_phase_region(&lean_src, sv, &label);
                verify_live_lean4(&lean_src, &label);
                verify_live_z3_qflia(&smt_src, &label);
                live_verified += 1;
                if lean_src.contains("def inBasin") {
                    used_basin_complement += 1;
                } else {
                    used_inductive_cone += 1;
                }
                if live_verified >= 8 && used_inductive_cone >= 2 {
                    break 'outer;
                }
                break; // one region per (pid, sv)
            }
        }
    }
    eprintln!(
        "[Wave 71 live Lean 4 + Z3] verified={} (inductive_cone={}, basin_complement={})",
        live_verified + 2 + usize::from(saw_basin_comp),
        used_inductive_cone,
        used_basin_complement + usize::from(saw_basin_comp)
    );
    assert!(
        live_verified >= 5,
        "expected >= 5 real L0 prime regions verified live by Lean 4.36.0 + Z3"
    );
    // Also check PhaseCertKind coverage in delta & basin tests:
    assert_ne!(non_halt_region.cert_kind, PhaseCertKind::Open);
}

#[test]
fn wave71_full_176_l0_primes_1_to_10000_coverage_and_soundness() {
    let mut primes = Vec::new();
    for pid in 1u64..=10_000 {
        let (ops, width) = decode_l0(pid);
        if width > 0 && width <= 12 && prime_decompose(&ops, width).is_irreducible_prime {
            primes.push((pid, ops, width));
        }
    }
    assert_eq!(
        primes.len(),
        176,
        "expected exact 176 L0 primes in 1..=10_000"
    );

    let probes: &[[u64; 12]] = &[
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        [5, 2, 7, 3, 1, 4, 6, 2, 3, 5, 1, 2],
        [3, 3, 2, 5, 4, 1, 2, 3, 1, 4, 2, 1],
    ];

    let (mut total_cases, mut built, mut zero_open, mut states_ok) =
        (0usize, 0usize, 0usize, 0usize);
    let mut total_regions = 0usize;
    let t0 = std::time::Instant::now();
    for (pid, ops, width) in &primes {
        for sv in 0..*width {
            total_cases += 1;
            let Some(atlas) = build_phase_atlas(ops, *width, sv) else {
                continue;
            };
            built += 1;
            total_regions += atlas.regions.len();
            assert_eq!(
                sum_densities(&atlas),
                Rat::one(),
                "PID {pid} sv={sv} density sum != 1/1"
            );
            if atlas.open_density.0.is_zero() {
                zero_open += 1;
            }
            for p in probes {
                let init = nats(&p[..*width]);
                let lk = atlas.classify_state(&init);
                let lit_halt = halts_within(ops, &init, sv, 64);
                match lk.phase {
                    PhaseKind::Halts { exact_bound } => {
                        let actual = lit_halt.unwrap_or_else(|| {
                            panic!(
                                "176-prime CONTRADICTION PID {pid} sv={sv} init={:?}: {lk:?}",
                                &p[..*width]
                            )
                        });
                        if let Some(b) = exact_bound {
                            assert!(
                                (actual as u64) <= b,
                                "PID {pid} sv={sv}: actual {actual} > bound {b}"
                            );
                        }
                    }
                    PhaseKind::Periodic { .. }
                    | PhaseKind::Diverges { .. }
                    | PhaseKind::NeverHalt => {
                        assert!(
                            lit_halt.is_none(),
                            "176-prime CONTRADICTION PID {pid} sv={sv} init={:?}: {lk:?} halted at {lit_halt:?}",
                            &p[..*width]
                        );
                    }
                    PhaseKind::Open => {}
                }
                states_ok += 1;
            }
        }
    }
    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "[Wave 71 176-prime sweep] primes=176 cases={total_cases} built={built}/{total_cases} zero_open={zero_open}/{built} regions={total_regions} states_verified={states_ok} elapsed={elapsed_ms}ms"
    );
    assert_eq!(
        built, total_cases,
        "all 176 L0 primes across all stop_vars must build a PhaseAtlas"
    );
}
