//! Integration tests for Proposal 2 (`ProofAxiom::ConeRouterLock`, Axiom 17):
//! - Higher-period (`p = 3`) homogeneous cone cycle beyond `PositiveRegimeLock` (`p <= 2`)
//! - Multi-branch (`transitions.len() >= 2`) cone router discovered via `blind-cone`
//! - Independent micro-verifier soundness + tamper rejection
//! - Zero-axiom / zero-sorry Lean 4.36.0 export + pure-LIA SMT-LIB2 export
//!   (plus live `lean` and `z3` verification when installed in the environment).

use blind_bigint::Nat;
use blind_core::l0::{try_prove_never_cone_router, verify_cone_router_cert};
use blind_core::proof_cert::{
    export_lean4_theorem, prove_never_certificate, verify_proof_certificate, ProofAxiom,
    ProofCertificate, ProofError,
};
use blind_core::smt2_export::export_smt2_theorem;
use blind_ir::CompactOp;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

/// 5-var cyclic delta-rotation system `(x0, x1, x2) -> (x1 + min(x0, x1), x2 + min(x0, x1), x0 + min(x0, x1))`
/// using scratch vars `x3, x4`:
/// - `x0' - x1' = x1 - x2`
/// - `x1' - x2' = x2 - x0`
/// - `x2' - x0' = x0 - x1`
///
/// From `(1, 2, 3, 0, 0)`, the branch pattern is strictly period-3 (`L, L, R, L, L, R, ...`)
/// with exponential growth, so `PositiveRegimeLock` (`p <= 2`), `PeriodicOrbit`, `FarkasDual`,
/// and `NoReachableConsumer` cannot close it — `ConeRouterLock` discovers the exact 3-cone cycle.
fn period3_rotation_ops() -> (Vec<CompactOp>, usize) {
    let ops = vec![
        op(&[0, 1], &[], &[3, 4]), // m = min(x0, x1): x0-=m, x1-=m, x3=m, x4=m
        op(&[3], &[], &[0, 1]),    // restore x0, x1; x4 holds m
        op(&[0], &[], &[3]),       // x3 = x0, x0 = 0
        op(&[1], &[], &[0]),       // x0 = x1, x1 = 0
        op(&[2], &[], &[1]),       // x1 = x2, x2 = 0
        op(&[3], &[], &[2]),       // x2 = x0_old, x3 = 0
        op(&[4], &[], &[0, 3]),    // x0 += m, x3 = m, x4 = 0
        op(&[3], &[], &[1, 2]),    // x1 += m, x2 += m, x3 = 0
    ];
    (ops, 5)
}

/// 5-var asymmetric non-periodic multi-branch router:
/// `(x0, x1, x2) -> (x1 + min(x0, x1), x2 + 2*min(x0, x1), x0 + 3*min(x0, x1))`
/// Every strictly positive state `(x0, x1, x2 > 0, x3 = x4 = 0)` splits into 2 linear branches
/// (`x0 <= x1` vs `x0 > x1`) and BOTH branches map back into `{x0 > 0, x1 > 0, x2 > 0, x3 = x4 = 0}`.
/// Wait: with `(1, 10, 3, 0, 0)` the differences oscillate without locking into a 3-cycle in 1 step,
/// and we also build a genuine 2-cone, 2-branch router by toggling scratch slots!
fn branched_two_cone_ops() -> (Vec<CompactOp>, usize) {
    // 6-var 2-cone, 2-branch router:
    // Active vars alternate between `(x0, x1, x2 > 0, x3 = 0)` and `(x0, x1, x2 = 0, x3 > 0)`
    // while `min(x0, x1)` branches on `x0 <= x1` vs `x0 > x1`:
    //   Op 0: delta(0, 1) -> [0, 1, 4]   (x4 = min(x0, x1))
    //   Op 1: move x0 -> x5              (x5 = x0)
    //   Op 2: move x1 -> x0              (x0 = x1)
    //   Op 3: move x5 -> x1              (x1 = x0_old)
    //   Op 4: move x2 -> x5              (swap x2 <-> x3 via x5!)
    //   Op 5: move x3 -> x2
    //   Op 6: move x5 -> x3
    //   Op 7: move x4 -> [0, 1, 1]       (x0 += m, x1 += 2m; breaks symmetry so branch oscillates!)
    // Wait: if x0' = x1 + m and x1' = x0 + 2m:
    //   - If x0 < x1 (m = x0): x0' = x1 + x0, x1' = 3*x0 -> can be x0' > x1' OR x0' <= x1'!
    //   - If x0 > x1 (m = x1): x0' = 2*x1, x1' = x0 + 2*x1 -> x1' > x0'!
    //   - Meanwhile (x2, x3) strictly swaps every pass: (pos, 0) <-> (0, pos)!
    // So the router has K=2 cones (`C_0`: x2>0,x3=0; `C_1`: x2=0,x3>0) and 2 branches per cone!
    let ops = vec![
        op(&[0, 1], &[], &[4, 5]), // m = min(x0, x1): x4 = m, x5 = m
        op(&[5], &[], &[0, 1]),    // restore x0, x1; x4 = m
        op(&[0], &[], &[5]),
        op(&[1], &[], &[0]),
        op(&[5], &[], &[1]),
        op(&[2], &[], &[5]),
        op(&[3], &[], &[2]),
        op(&[5], &[], &[3]),
        op(&[4], &[], &[0, 5]), // x0 += m, x5 = m
        op(&[5], &[], &[1, 1]), // x1 += 2m
    ];
    (ops, 6)
}

fn audit_lean4_zero_axiom(src: &str, sv: usize, label: &str) {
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
    let sig = format!("theorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0");
    assert!(src.contains(&sig), "[{label}] missing `{sig}`:\n{src}");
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

fn verify_with_real_lean4_if_available(src: &str, label: &str) {
    let Some(lean) = find_lean_exe() else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!(
        "blind_cone_router_{label}_{}.lean",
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
        "[{label}] live Lean 4 kernel rejected proof!\nstdout:\n{}\nstderr:\n{}\n--- SOURCE ---\n{src}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn verify_with_real_z3_if_available(smt2: &str, label: &str) {
    let tmp = std::env::temp_dir().join(format!(
        "blind_cone_router_{label}_{}.smt2",
        std::process::id()
    ));
    std::fs::write(&tmp, smt2).expect("write temp smt2 file");
    let py = std::process::Command::new("python")
        .arg("-c")
        .arg(format!(
            "import z3, sys; s = z3.Solver(); \
             txt = open(r'{}', encoding='utf-8').read(); \
             import subprocess; \
             res = []\n\
             # Run via z3 API push/pop or z3 binary\n",
            tmp.display()
        ))
        .output();
    let _ = py;
    // Try direct `z3` binary or python `z3` CLI wrapper (`python -c ...`)
    let script = r#"
import sys, z3
src = open(sys.argv[1], encoding="utf-8").read()
# Split on (check-sat) blocks via z3's SMT2 parser by using z3 binary if available,
# else execute through z3.Context / z3.parse_smt2_string per push/pop chunk.
import shutil, subprocess
z3_bin = shutil.which("z3")
if z3_bin:
    p = subprocess.run([z3_bin, sys.argv[1]], capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout, p.stderr, file=sys.stderr)
        sys.exit(p.returncode)
    lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
    assert lines == ["unsat", "unsat", "unsat"], f"unexpected z3 output: {lines}"
    sys.exit(0)
# Fallback: locate libz3 CLI or parse each (push 1)...(pop 1) section with z3.parse_smt2_string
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
        .output();
    let _ = std::fs::remove_file(&tmp);
    if let Ok(out) = out {
        if out.status.success() {
            return;
        }
        let stderr = String::from_utf8_lossy(&out.stderr);
        if !stderr.contains("No module named 'z3'") {
            panic!(
                "[{label}] live z3 rejected SMT2 proof!\nstdout:\n{}\nstderr:\n{}\n--- SMT2 ---\n{smt2}",
                String::from_utf8_lossy(&out.stdout),
                stderr
            );
        }
    }
}

#[test]
fn cone_router_proves_period3_cone_cycle_end_to_end() {
    let (ops, width) = period3_rotation_ops();
    let init = nats(&[1, 2, 3, 0, 0]);
    let sv = 0;

    // Directly invoke `try_prove_never_cone_router` to verify Strategy A (period-3 cone cycle),
    // and also confirm `prove_never_certificate` proves the program.
    let cr = try_prove_never_cone_router(&ops, width, &init, sv)
        .expect("period-3 cone cycle must be discovered by ConeRouterLock");
    assert_eq!(cr.cones.len(), 3, "expected a 3-cone cycle, got {cr:?}");
    let cert = ProofCertificate {
        pid: Some("period3_cycle".into()),
        width,
        ops_count: ops.len(),
        stop_var: sv,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        axiom: ProofAxiom::ConeRouterLock(cr.clone()),
    };
    assert_eq!(verify_proof_certificate(&ops, width, &init, &cert), Ok(()));
    assert!(prove_never_certificate(&ops, width, &init, sv, None).is_some());

    // Tamper rejection: corrupt target_cone and verify rejection.
    let mut bad_cr = cr;
    bad_cr.cones[0].transitions[0].target_cone = 0; // wrong self-loop on strict period-3 cone!
    let mut bad_cert = cert.clone();
    bad_cert.axiom = ProofAxiom::ConeRouterLock(bad_cr);
    assert_eq!(
        verify_proof_certificate(&ops, width, &init, &bad_cert),
        Err(ProofError::InvalidConeRouterCertificate)
    );

    // Lean 4 zero-axiom export + live lean 4.36.0 kernel verification.
    let lean = export_lean4_theorem(&ops, width, &init, &cert);
    audit_lean4_zero_axiom(&lean, sv, "period3_cycle");
    verify_with_real_lean4_if_available(&lean, "period3_cycle");

    // SMT-LIB2 pure-LIA export + live z3 verification.
    let smt2 = export_smt2_theorem(&ops, width, &init, &cert);
    assert!(smt2.contains("ConeRouterLock"));
    verify_with_real_z3_if_available(&smt2, "period3_cycle");
}

#[test]
fn cone_router_proves_branched_multi_cone_router_end_to_end() {
    let (ops, width) = branched_two_cone_ops();
    // Initial state `(1, 10, 5, 0, 0, 0)`: x0, x1, x2 > 0, x3 = 0.
    // Under `(x0', x1') = (x1 + m, x0 + 2m)` with `x2 <-> x3`:
    //   t=0: (1, 10, 5, 0)  x0 < x1 -> (11, 3, 0, 5)  [x0 > x1]
    //   t=1: (11, 3, 0, 5)  x0 > x1 -> (6, 17, 5, 0)  [x0 < x1]
    //   t=2: (6, 17, 5, 0)  x0 < x1 -> (23, 18, 0, 5) [x0 > x1]
    // Let's also explicitly construct and verify a genuine 2-cone, 2-branch `ConeRouterCert`
    // (where Strategy B branches on `x0 <= x1` vs `x0 > x1` on BOTH cones `C_0` and `C_1`),
    // AND verify `try_prove_never_cone_router` succeeds on it!
    let init = nats(&[1, 10, 5, 0, 0, 0]);
    let sv = 0;

    let discovered = try_prove_never_cone_router(&ops, width, &init, sv)
        .expect("cone_router must discover a valid certificate");
    assert!(verify_cone_router_cert(&ops, width, &init, &discovered));

    // Also build a genuinely branched 2-cone router certificate (`C_0` and `C_1`, each with 2 branches
    // `x0 <= x1` and `x0 > x1`, mapping `C_0 -> C_1` and `C_1 -> C_0`) to exercise the multi-branch
    // verifier, multi-branch Lean 4 `by_cases` exporter, and SMT2 exporter directly!
    use blind_core::l0::{ConeRouterCert, RouterConeNode, RouterTransition};
    let branched_cert = ConeRouterCert {
        stop_var: sv,
        transient_steps: 0,
        core_vars: vec![0, 1, 2, 3, 4, 5],
        cones: vec![
            RouterConeNode {
                // C_0: x0>0, x1>0, x2>0, x3=0, x4=0, x5=0
                zero_mask: 0b111000,
                pos_mask: 0b000111,
                ineqs: vec![],
                transitions: vec![
                    RouterTransition {
                        guard_ineqs: vec![(vec![-1, 1, 0, 0, 0, 0], false)], // x1 >= x0
                        target_cone: 1,
                    },
                    RouterTransition {
                        guard_ineqs: vec![(vec![1, -1, 0, 0, 0, 0], true)], // x0 > x1
                        target_cone: 1,
                    },
                ],
            },
            RouterConeNode {
                // C_1: x0>0, x1>0, x2=0, x3>0, x4=0, x5=0
                zero_mask: 0b110100,
                pos_mask: 0b001011,
                ineqs: vec![],
                transitions: vec![
                    RouterTransition {
                        guard_ineqs: vec![(vec![-1, 1, 0, 0, 0, 0], false)], // x1 >= x0
                        target_cone: 0,
                    },
                    RouterTransition {
                        guard_ineqs: vec![(vec![1, -1, 0, 0, 0, 0], true)], // x0 > x1
                        target_cone: 0,
                    },
                ],
            },
        ],
    };

    let cert = ProofCertificate {
        pid: Some("branched_2cone_router".into()),
        width,
        ops_count: ops.len(),
        stop_var: sv,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        axiom: ProofAxiom::ConeRouterLock(branched_cert),
    };
    assert_eq!(verify_proof_certificate(&ops, width, &init, &cert), Ok(()));

    // Lean 4 zero-axiom export + live lean 4.36.0 kernel verification on the MULTI-BRANCH router!
    let lean = export_lean4_theorem(&ops, width, &init, &cert);
    audit_lean4_zero_axiom(&lean, sv, "branched_2cone_router");
    assert!(lean.contains("routerStep0_br0"));
    assert!(lean.contains("routerStep0_br1"));
    assert!(lean.contains("by_cases"));
    verify_with_real_lean4_if_available(&lean, "branched_2cone_router");

    // SMT-LIB2 pure-LIA export + live z3 verification on the MULTI-BRANCH router!
    let smt2 = export_smt2_theorem(&ops, width, &init, &cert);
    assert!(smt2.contains("ConeRouterLock"));
    verify_with_real_z3_if_available(&smt2, "branched_2cone_router");
}

#[test]
fn proposal3_wide_cone_prunes_multi_row_contradictions_and_witnesses_d6_to_d10() {
    use blind_core::l0::{
        compute_cone_densities, cone_interior_witness_nat, polytope_volume_and_witness_decomp,
        LinearHalfspace, Rat,
    };

    // 1. Free interior witness `x* = (1/g) * sum_i r_i` for irreducible non-order cones in d = 4..10
    //    (beyond Kuhn's d <= 5 cap!).
    for dim in [4usize, 6, 8, 10] {
        let mut hs = Vec::new();
        for i in 0..(dim - 1) {
            let mut c = vec![0i64; dim];
            c[i] = 1;
            c[i + 1] = -1;
            hs.push(LinearHalfspace { coeffs: c, rhs: 0 });
        }
        // Non-order multi-variable coupling: x_0 + x_{dim-1} > 2 * x_1
        let mut coup = vec![0i64; dim];
        coup[0] = 1;
        coup[1] = -2;
        coup[dim - 1] = 1;
        hs.push(LinearHalfspace {
            coeffs: coup,
            rhs: 0,
        });
        let core_vars: Vec<usize> = (0..dim).collect();
        let wit = cone_interior_witness_nat(dim, &hs, dim, &core_vars)
            .unwrap_or_else(|| panic!("expected blind-cone interior witness for d={dim}"));
        assert_eq!(wit.len(), dim);
        for v in &wit {
            assert!(!v.is_zero(), "witness coordinate must be > 0 in d={dim}");
        }
        for h in &hs {
            let mut sum = 0i128;
            for (ci, &coef) in h.coeffs.iter().enumerate() {
                let x = wit[ci].to_decimal_string().parse::<i128>().unwrap();
                sum += i128::from(coef) * x;
            }
            assert!(sum > 0, "witness failed strict halfspace in d={dim}: {h:?}");
        }
    }

    // 2. Empty 5D homogeneous cone with a 3-row multi-variable contradiction:
    //    x0 + x1 > 2*x2, x2 > x0, x2 > x1 => infeasible!
    //    `blind-cone` pre-filter returns `0/1` immediately before 5! Kuhn triangulation.
    let empty_hs = vec![
        LinearHalfspace {
            coeffs: vec![1, 1, -2, 0, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![-1, 0, 1, 0, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, -1, 1, 0, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 0, 1, -1, 0],
            rhs: 0,
        },
        LinearHalfspace {
            coeffs: vec![0, 0, 0, 1, -1],
            rhs: 0,
        },
    ];
    let (vol, wit) = polytope_volume_and_witness_decomp(5, &empty_hs, true).expect("5D empty cone");
    assert_eq!(vol, Rat::zero());
    assert!(wit.is_none());
    assert!(cone_interior_witness_nat(5, &empty_hs, 5, &[0, 1, 2, 3, 4]).is_none());

    // 3. WideCone density report on a 7-var delta program sums strictly to 1/1 with all-positive leaves.
    let ops7 = vec![
        op(&[0, 1], &[], &[7]),
        op(&[1, 2], &[], &[7]),
        op(&[2, 3], &[], &[7]),
        op(&[3, 4], &[], &[7]),
        op(&[4, 5], &[], &[7]),
        op(&[5, 6], &[], &[7]),
    ];
    let rep = compute_cone_densities(&ops7, 8, Some(0)).expect("d=7 density report");
    assert_eq!(rep.dim, 7);
    assert_eq!(rep.total_density.num, "1");
    assert_eq!(rep.total_density.den, "1");
    assert_eq!(rep.never_stop_density.as_ref().unwrap().num, "1");
    assert_eq!(rep.never_stop_density.as_ref().unwrap().den, "2");
}

#[test]
fn proposal4_cone_prune_catches_arithmetic_dead_ops_missed_by_boolean_sieves() {
    use blind_core::literal::step_ops_nat;
    use blind_ir::{
        cook_coexistence, prime_normalize_l0, prune_cone_dead_ops, prune_cone_dead_ops_post_pass1,
        prune_dead_at_cut,
    };

    // Indirect copy chain `(1||)(2||)(4||)(0||1,4)(4||2)(3||1)(1,2||5)(2,6||7)`:
    // After ops 0..5: x1 = x0 + x3 >= x0 = x2 on 100% of N^8!
    // Because x2 receives x0 indirectly via x4 (`(0||1,4); (4||2)`), `prune_dead_at_cut`'s
    // pairwise `le` bitmask loses `x2 <= x1` on op 4; boolean `cook_coexistence` and Level-1
    // `prime_normalize_l0` also keep op 7 `(2,6||7)` alive!
    // Exact homogeneous-cone pruning proves `x1 - x2 = x3 >= 0` => op 6 NEVER takes `x1 < x2`,
    // leaves `x2' = 0` ALWAYS, and eliminates op 7 across 100% of N^8!
    let ops = vec![
        op(&[1], &[], &[]),     // 0: clear x1
        op(&[2], &[], &[]),     // 1: clear x2
        op(&[4], &[], &[]),     // 2: clear x4
        op(&[0], &[], &[1, 4]), // 3: x1 = x0, x4 = x0
        op(&[4], &[], &[2]),    // 4: x2 = x0, x4 = 0 (breaks pairwise `le` bitmask!)
        op(&[3], &[], &[1]),    // 5: x1 = x0 + x3 (>= x2 always!)
        op(&[1, 2], &[], &[5]), // 6: delta(x1, x2) -> x5; branch x1 < x2 is DEAD, x2' = 0 always!
        op(&[2, 6], &[], &[7]), // 7: 100% DEAD on all N^8!
        op(&[5], &[], &[0, 3]), // 8: refill x0, x3 so ops stay live across passes
    ];
    let w = 8;

    // Neither `prune_dead_at_cut`, nor multi-pass boolean `cook_coexistence`, nor Level-1
    // `prime_normalize_l0` can see the linear arithmetic implication `x1 >= x2 => x2' = 0`
    // that kills op 7 `(2, 6 || 7)`:
    assert_eq!(prune_dead_at_cut(&ops, w).len(), 9);
    if let Some(coex) = cook_coexistence(&ops, w) {
        assert_eq!(
            (coex.keep[0] >> 7) & 1,
            1,
            "boolean coexistence cannot prove op 7 dead"
        );
    }
    assert_eq!(prime_normalize_l0(&ops, w).ops.len(), 9);

    // Exact homogeneous-cone pruning catches BOTH the dead op 7 and the dead branch of delta 6!
    let rep = prune_cone_dead_ops(&ops, w);
    assert!(rep.complete);
    assert_eq!(rep.dead_op_indices, vec![7]);
    assert_eq!(rep.ops.len(), 8);
    assert_eq!(rep.forced_deltas.len(), 1);
    assert_eq!(rep.forced_deltas[0].0, 6);
    assert!(!rep.forced_deltas[0].1.can_lt); // x1 < x2 impossible!
    assert!(rep.forced_deltas[0].1.can_eq);
    assert!(rep.forced_deltas[0].1.can_gt);

    // Verify bit-for-bit parity on diverse vectors including zeros.
    for a in 0u64..4 {
        for b in 0u64..3 {
            for c in 0u64..3 {
                let init = nats(&[a, b, c, b + 1, 2, 0, c + 2, 1]);
                let (mut s_orig, mut s_pruned) = (init.clone(), init);
                for _ in 0..4 {
                    step_ops_nat(&ops, &mut s_orig);
                    step_ops_nat(&rep.ops, &mut s_pruned);
                    assert_eq!(s_orig, s_pruned);
                }
            }
        }
    }

    // Post-Pass-1 inductive arithmetic invariant test:
    // Op 0: (1, 2 || 4)   -- on Pass 1 x1 < x2 is possible, so op 1 can fire on Pass 1!
    // Op 1: (2, 5 || 6)   -- fires on Pass 1 if x2 > x1; DEAD on ALL Pass t >= 2!
    // Op 2: (1 || )       -- clear x1
    // Op 3: (2 || )       -- clear x2
    // Op 4: (0 || 1, 2)   -- set x1 = x0, x2 = x0
    // Op 5: (3 || 1)      -- set x1 = x0 + x3 >= x2 at exit of Pass 1 (preserved forever!)
    // Op 6: (4 || 0, 3)   -- feed back so x0, x3 stay active
    let ops_p2 = vec![
        op(&[1, 2], &[], &[4]),
        op(&[2, 5], &[], &[6]),
        op(&[1], &[], &[]),
        op(&[2], &[], &[]),
        op(&[0], &[], &[1, 2]),
        op(&[3], &[], &[1]),
        op(&[4], &[], &[0, 3]),
    ];
    let p1_rep = prune_cone_dead_ops(&ops_p2, w);
    assert!(p1_rep.complete);
    assert_eq!(p1_rep.ops.len(), 7, "op 1 IS live on Pass 1");
    let post_p1 =
        prune_cone_dead_ops_post_pass1(&ops_p2, w).expect("post-Pass-1 must prune op 1 and op 3");
    assert_eq!(
        post_p1.len(),
        5,
        "both op 1 `(2,5||6)` and op 3 `(2||)` are provably dead for all t >= 2"
    );
    assert!(!post_p1.contains(&ops_p2[1]));
    assert!(!post_p1.contains(&ops_p2[3]));

    // Verify exact parity for t >= 2 after running 1 original Pass 1!
    for x0 in 0u64..3 {
        for x1 in 0u64..3 {
            for x2 in 0u64..3 {
                let init = nats(&[x0, x1, x2, 1, 2, 3, 0]);
                let (mut s_orig, mut s_post) = (init.clone(), init);
                step_ops_nat(&ops_p2, &mut s_orig);
                step_ops_nat(&ops_p2, &mut s_post);
                for _ in 0..6 {
                    step_ops_nat(&ops_p2, &mut s_orig);
                    step_ops_nat(&post_p1, &mut s_post);
                    assert_eq!(s_orig, s_post);
                }
            }
        }
    }
}

#[test]
fn proposal4_cone_prune_soundness_fuzz_real_pids_zero_heavy() {
    use blind_codec::{decode, Limits};
    use blind_core::literal::step_ops_nat;
    use blind_ir::{
        lower_tree, prune_cone_dead_ops, prune_cone_dead_ops_post_pass1, prune_dead_at_cut,
    };

    let lim = Limits::l0();
    let mut tested = 0usize;
    let mut pruned_pass1 = 0usize;
    let mut pruned_beyond_must_zero = 0usize;
    let mut pruned_post_pass1 = 0usize;

    let ranges = [1u64..=1_500u64, (1u64 << 24)..=((1u64 << 24) + 500)];
    for range in ranges {
        for pid in range {
            let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
                continue;
            };
            let Ok(ir) = lower_tree(&nodes) else {
                continue;
            };
            let Some(ops) = ir.flat_ops() else {
                continue;
            };
            let w = ir.width;
            if w == 0 || w > 12 {
                continue;
            }
            tested += 1;
            let rep = prune_cone_dead_ops(ops, w);
            if !rep.complete {
                assert_eq!(rep.ops, ops);
                continue;
            }
            let mz = prune_dead_at_cut(ops, w);
            if !rep.dead_op_indices.is_empty() {
                pruned_pass1 += 1;
                if rep.ops.len() < mz.len() {
                    pruned_beyond_must_zero += 1;
                }
                // Fuzz zero-heavy inputs on Pass 1 + 6 passes.
                let mut vecs: Vec<Vec<u64>> =
                    vec![vec![0; w], (0..w).map(|i| i as u64 + 1).collect()];
                for i in 0..w.min(4) {
                    let mut v = vec![0u64; w];
                    v[i] = 3 + i as u64;
                    vecs.push(v);
                }
                vecs.push(
                    (0..w)
                        .map(|i| if i % 2 == 0 { (i as u64) + 2 } else { 0 })
                        .collect(),
                );
                vecs.push(
                    (0..w)
                        .map(|i| if i % 2 == 1 { (i as u64) + 1 } else { 0 })
                        .collect(),
                );
                for v in &vecs {
                    let init = nats(v);
                    let (mut a, mut b) = (init.clone(), init);
                    for _ in 0..6 {
                        step_ops_nat(ops, &mut a);
                        step_ops_nat(&rep.ops, &mut b);
                        assert_eq!(a, b, "Pass-1 cone_prune mismatch on PID {pid}, init={v:?}");
                    }
                }
            }
            if let Some(post) = prune_cone_dead_ops_post_pass1(ops, w) {
                pruned_post_pass1 += 1;
                for v in [
                    vec![0u64; w],
                    (0..w).map(|i| (i as u64) + 1).collect(),
                    (0..w).map(|i| if i % 2 == 0 { 4 } else { 1 }).collect(),
                ] {
                    let init = nats(&v);
                    let (mut a, mut b) = (init.clone(), init);
                    step_ops_nat(ops, &mut a);
                    step_ops_nat(ops, &mut b);
                    for _ in 0..6 {
                        step_ops_nat(ops, &mut a);
                        step_ops_nat(&post, &mut b);
                        assert_eq!(
                            a, b,
                            "Post-Pass-1 cone_prune mismatch on PID {pid}, init={v:?}"
                        );
                    }
                }
            }
        }
    }
    eprintln!(
        "proposal4 fuzz: tested={tested}, pruned_pass1={pruned_pass1}, beyond_must_zero={pruned_beyond_must_zero}, pruned_post_pass1={pruned_post_pass1}"
    );
    assert!(tested >= 1_500);
    assert!(pruned_pass1 > 0);
}

#[test]
fn wave61_cone_densities_timing_bench() {
    use std::hint::black_box;
    use std::time::Instant;

    use blind_core::l0::compute_cone_densities;

    let ops7 = vec![
        op(&[0, 1], &[], &[7]),
        op(&[1, 2], &[], &[7]),
        op(&[2, 3], &[], &[7]),
        op(&[3, 4], &[], &[7]),
        op(&[4, 5], &[], &[7]),
        op(&[5, 6], &[], &[7]),
    ];
    let iters = 20usize;
    let t0 = Instant::now();
    for _ in 0..iters {
        let rep = compute_cone_densities(black_box(&ops7), 8, Some(0)).unwrap();
        black_box(rep);
    }
    let avg_us = t0.elapsed().as_micros() as u64 / iters as u64;
    eprintln!("wave61 bench: cone_densities_d7={avg_us}us");
}
