//! v3.1.0 W2 (`hier-proofs`) integration & live Lean 4.37.0 verification tests:
//! - `HierSinkSlice` + `ProofAxiom::HierSinkProjected` + `PhaseAtlas` on `PID 2468, 415, 900, 11710, 17843`
//!   and Canonical L2 `PhaseAtlas(0)` coverage (>= 54%).
//! - `StutteringFlatBasin` live Lean 4.37.0 bridge on original `L1` `Stutter.runRegion`.
//! - Native `L1H1-D0` `PhaseAtlas` (`support-mask DFA` + `timer mod p` `ArithFilter::LinearCongruence`).
//! - Multi-`CALL` `l1_reduce` (`DeadCallElim` / `IdempotentPreGuard`) + live Lean 4.37.0.
//! - Standalone `BlindL1H1D0Decidable` (`|B| = 1` decidability with `2^W + 1` bound) live Lean 4.37.0.
//! - `OneHotRingDivMod` discovery, verification, SMT-LIB2, and live Lean 4.37.0 (`runCall_*_ring`).
//! - `FlatBlock` chunking (> 3 branching ops) and exact `L2`/`L3` tree `MultiLocIts` live Lean 4.37.0
//!   (`stepCall_{inner}_comm_adj_{cid}`).

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, Limits, Node, Row};
use blind_core::hierarchy::compositional_prove::{try_prove_compositional_hier, CallSummaryKind};
use blind_core::hierarchy::hier_slice::{
    compute_hier_sink_slice, try_prove_hier_sink_sliced, validate_region_disjoint,
};
use blind_core::hierarchy::l1h1_d0_decidable_lean4::export_lean4_l1h1_d0_decidable;
use blind_core::hierarchy::multiloc_prove::{lower_l1_to_multiloc_its, try_prove_hier_multiloc};
use blind_core::hierarchy::{
    build_l1_phase_atlas, emit_lean4_l1_reduce, reduce_l1_to_l0, region_ops_count,
    verify_proof_region_certificate, L1ReduceRegime,
};
use blind_core::l0::hier_past_basin::{
    try_prove_never_hier_stuttering_basin, HierBackwardBasinKind,
};
use blind_core::l0::{PhaseAtlas, PhaseKind, Rat};
use blind_core::literal::{step_ops_nat, step_region_literal};
use blind_core::proof_cert::{
    emit_lean4_hier_backward_basin, export_lean4_region_theorem, export_smt2_region_theorem,
    ProofAxiom, ProofCertificate,
};
use blind_ir::lower_tree;
use smallvec::smallvec;

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row::new(s, g, t)
}

fn audit_lean4_static(src: &str, required_tokens: &[&str], label: &str) {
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
    for tok in required_tokens {
        assert!(
            src.contains(tok),
            "[{label}] missing expected token `{tok}`:\n{src}"
        );
    }
}

fn audit_and_verify_lean4(src: &str, required_tokens: &[&str], label: &str) {
    audit_lean4_static(src, required_tokens, label);
    crate::lean_batch::verify_lean4_batch(label, &[(label, src)]);
}

fn sum_atlas_densities(atlas: &PhaseAtlas) -> Rat {
    let to_rat = |(n, d): &(Nat, Nat)| Rat::from_parts(SignedInt::from_nat(n), d.clone());
    to_rat(&atlas.halt_density)
        .add(&to_rat(&atlas.cycle_density))
        .add(&to_rat(&atlas.div_density))
        .add(&to_rat(&atlas.never_density))
        .add(&to_rat(&atlas.open_density))
}

#[test]
fn v310_hier_sink_slice_closes_flagship_pids_and_l2_atlas() {
    let lim = Limits::default();
    let budget = BitBudget::default();

    // 1. Flagship PIDs `2468, 415, 900, 11710, 17843`:
    //    All 5 build a sound PhaseAtlas(0) with exact density sum 1/1;
    //    2468, 415, 11710, 17843 close with open_density == 0, while 900 (depth 2 -> L1)
    //    closes 1/2 Periodic(1) via HierSinkSlice + Route 2 (x0 == 1 halts inside x1 >= x0),
    //    and proves NeverHalt at [2, 1, 1] via HierSinkProjected (`KeepCall` + `CollapseCall`)!
    for pid in [2468u64, 415, 900, 11710, 17843] {
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        assert!(validate_region_disjoint(&ir), "PID {pid} must be disjoint");
        let atlas = build_l1_phase_atlas(&ir, 0, &budget)
            .unwrap_or_else(|| panic!("PID {pid} (depth={}) must build PhaseAtlas", ir.depth));
        assert_eq!(
            sum_atlas_densities(&atlas),
            Rat::one(),
            "PID {pid} densities must sum to 1/1"
        );
        if pid != 900 {
            assert!(
                atlas.open_density.0.is_zero(),
                "PID {pid} (depth={}) must close with 0 open density, got {:?}",
                ir.depth,
                atlas.open_density
            );
        }
    }
    // PID 900 at [2, 1, 1]: KeepCall + CollapseCall -> L1 Periodic(1), live Lean 4.37.0!
    let lean900 = {
        let ir900 = lower_tree(&decode(&Nat::from_u64(900), &lim, None).unwrap()).unwrap();
        let init900 = nats(&[2, 1, 1]);
        let ax900 =
            try_prove_hier_sink_sliced(&ir900, &init900, 0).expect("PID 900 HierSinkProjected");
        let cert900 = ProofCertificate {
            pid: Some("900".into()),
            width: ir900.width,
            stop_var: 0,
            initial: init900.iter().map(Nat::to_decimal_string).collect(),
            ops_count: region_ops_count(&ir900),
            axiom: ax900,
        };
        verify_proof_region_certificate(&ir900, &init900, &cert900).expect("verify PID 900");
        let lean900 = export_lean4_region_theorem(&ir900, &init900, &cert900);
        audit_lean4_static(
            &lean900,
            &["theorem proj_runSteps", "theorem never_zero"],
            "hier_sink_projected_pid900_keepcall",
        );
        lean900
    };

    // 2. Canonical L2 `PhaseAtlas(0)` scan across PID 1..=10,000 must be >= 54%!
    let (total_l2, closed_l2) = std::thread::scope(|s| {
        let mut handles = Vec::new();
        let chunks = [
            (1u64, 2_500u64),
            (2_501, 5_000),
            (5_001, 7_500),
            (7_501, 10_000),
        ];
        for (lo, hi) in chunks {
            let lim_ref = &lim;
            let bgt_ref = &budget;
            handles.push(s.spawn(move || {
                let (mut tot, mut cls) = (0usize, 0usize);
                for pid in lo..=hi {
                    let Ok(nodes) = decode(&Nat::from_u64(pid), lim_ref, None) else {
                        continue;
                    };
                    let Ok(ir) = lower_tree(&nodes) else {
                        continue;
                    };
                    if ir.depth != 2 {
                        continue;
                    }
                    tot += 1;
                    if let Some(atlas) = build_l1_phase_atlas(&ir, 0, bgt_ref) {
                        assert_eq!(sum_atlas_densities(&atlas), Rat::one());
                        if atlas.open_density.0.is_zero() {
                            cls += 1;
                        }
                    }
                }
                (tot, cls)
            }));
        }
        handles.into_iter().fold((0usize, 0usize), |(t, c), h| {
            let (dt, dc) = h.join().unwrap();
            (t + dt, c + dc)
        })
    });
    assert!(total_l2 > 0, "expected canonical L2 PIDs in 1..=10,000");
    assert!(
        closed_l2 * 100 >= total_l2 * 54,
        "expected Canonical L2 PhaseAtlas(0) >= 54%, got {closed_l2}/{total_l2}"
    );

    // 3. Live Lean 4.37.0 verification of `HierSinkProjected` covering DropCall, CollapseCall, KeepCall!
    // L2 program:
    //   var 0: stop_var (kept, preserved by Farkas delta(0,1)->() at init [5, 1, ...])
    //   var 1: paired with 0 in delta(0,1)->()
    //   var 2: outer timer (kept via CollapseCall or KeepCall)
    //   var 3, 4: inner sink call vars (DropCall!)
    let l2_tree = vec![
        Node::Ordinary(mk_row(&[0, 1], &[], &[])),
        Node::Call {
            header: Row::new(smallvec![2], smallvec![], smallvec![1]),
            body: vec![Node::Call {
                header: Row::new(smallvec![3], smallvec![], smallvec![]),
                body: vec![Node::Ordinary(mk_row(&[4], &[], &[]))],
            }],
        },
        Node::Call {
            header: Row::new(smallvec![5], smallvec![], smallvec![]),
            body: vec![Node::Ordinary(mk_row(&[6], &[], &[]))],
        },
    ];
    let ir_l2 = lower_tree(&l2_tree).unwrap();
    assert_eq!(ir_l2.depth, 2);
    let init = nats(&[10, 1, 2, 3, 4, 5, 6]);
    let slice = compute_hier_sink_slice(&ir_l2, 0).expect("must slice L2");
    assert!(slice.kept_vars.len() < ir_l2.width);
    assert_eq!(
        slice.sliced_ir.depth, 0,
        "DropCall + CollapseCall drops depth to 0"
    );
    let axiom = try_prove_hier_sink_sliced(&ir_l2, &init, 0).expect("must prove HierSinkProjected");
    assert!(matches!(axiom, ProofAxiom::HierSinkProjected { .. }));
    let cert = ProofCertificate {
        pid: None,
        width: ir_l2.width,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_l2),
        axiom,
    };
    verify_proof_region_certificate(&ir_l2, &init, &cert).expect("verify HierSinkProjected");
    let lean_src = export_lean4_region_theorem(&ir_l2, &init, &cert);
    audit_lean4_static(
        &lean_src,
        &["theorem proj_runSteps", "theorem never_zero"],
        "hier_sink_projected_l2",
    );
    crate::lean_batch::verify_lean4_batch(
        "v310_hier_sink_slice",
        &[
            ("hier_sink_projected_pid900_keepcall", &lean900),
            ("hier_sink_projected_l2", &lean_src),
        ],
    );
    let smt_src = export_smt2_region_theorem(&ir_l2, &init, &cert).expect("smt2 HierSinkProjected");
    assert!(smt_src.contains("HierSinkProjected"));
}

#[test]
fn v310_stuttering_flat_basin_bridges_original_l1_run_region_live_lean4() {
    let ir21 = lower_tree(&decode(&Nat::from_u64(21), &Limits::default(), None).unwrap()).unwrap();
    let init = nats(&[2, 1, 3]);
    let hbb = try_prove_never_hier_stuttering_basin(&ir21, &init, 1).unwrap();
    assert!(matches!(
        hbb.kind,
        HierBackwardBasinKind::StutteringFlatBasin { .. }
    ));
    let lean_src = emit_lean4_hier_backward_basin(&ir21, &init, &hbb, "never_zero").unwrap();
    audit_and_verify_lean4(
        &lean_src,
        &[
            "theorem l1_reduce_stuttering_lift",
            "theorem iterL0_runRegion",
            "def toBasin",
            "theorem never_zero (t : Nat) : (Stutter.runRegion t origInit).v1 > 0",
        ],
        "stuttering_basin_orig_l1",
    );
}

#[test]
fn v310_l1h1_d0_atlas_mod_congruence_multi_call_reduce_and_decidable_live_lean4() {
    let budget = BitBudget::default();

    // 1. Native L1H1-D0 PhaseAtlas with 2-cycle swap body -> `timer mod 2` congruence split!
    //    Call(0 || ) { (1||2); (3||1); (2||3) } ; post: (1||) -> halts iff x1' > 0 after swap?
    //    Make stop_var = 1; start with x1>0, x2=0? On full positive orthant all vars > 0, so
    //    use a 2-phase one-hot toggle inside body:
    //      Pre: (1 || )  -- clears x1 so after pre x1=0, x2>0
    //      Call(0 || ) { (1 || 3); (2 || 1); (3 || 2) } -- swaps x1 and x2 each iteration!
    //    On x0 odd -> x1 > 0, x2 == 0 -> NeverHalt (next pass Pre clears x1, Call has timer=0 -> halts at 2! Wait: keep timer refilled!)
    //    Simpler single-pass: Pre: (1||); Call(0||) { (1||3); (2||1); (3||2) }
    //      Pass 1:
    //        x0 even (x0 mod 2 == 0): after pass 1, x1 == 0 -> Halts(1), density 1/2!
    //        x0 odd  (x0 mod 2 == 1): after pass 1, x1 > 0, x0 == 0; Pass 2: Pre clears x1 -> Halts(2)!
    //    Even better: NO pre-op clearing sv on pass 2 — guard Pre by x0 so it only runs when x0 > 0:
    //      Pre: (1 | 0 -> )
    //      Call(0 || ) { (1 || 3); (2 || 1); (3 || 2) }
    //    Pass 1 (x0 > 0):
    //      - Pre clears x1 (x1 = 0, x2 > 0, x3 > 0). Wait: x3 > 0 would make x2>0 too!
    //      Use Pre: (1 | 0 -> ); (3 | 0 -> ) -> now x1=0, x3=0, x2>0!
    //      - Call runs x0 times: swaps (x1, x2) via empty x3!
    //        x0 even -> x1 == 0 -> Halts(1), density 1/2!
    //        x0 odd  -> x1 > 0, x0 == 0 -> Pass 2: Pre skipped (x0==0), Call skipped (x0==0) -> NeverHalt, density 1/2!
    let mod_tree = vec![
        Node::Ordinary(mk_row(&[0], &[1], &[])),
        Node::Ordinary(mk_row(&[2], &[1], &[])),
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![]),
            body: vec![
                Node::Ordinary(mk_row(&[0], &[], &[2])),
                Node::Ordinary(mk_row(&[3], &[], &[0])),
                Node::Ordinary(mk_row(&[2], &[], &[3])),
            ],
        },
    ];
    let ir_mod = lower_tree(&mod_tree).unwrap();
    let atlas = build_l1_phase_atlas(&ir_mod, 0, &budget).expect("L1H1-D0 mod atlas must succeed");
    assert_eq!(sum_atlas_densities(&atlas), Rat::one());
    assert!(atlas.open_density.0.is_zero(), "must close with 0 open");
    assert_eq!(atlas.halt_density, (Nat::ONE, Nat::from_u64(2)));
    assert_eq!(atlas.never_density, (Nat::ONE, Nat::from_u64(2)));
    assert!(
        atlas.regions.iter().any(|r| r.arith_filter.is_some()),
        "must emit ArithFilter::LinearCongruence"
    );
    // Spot-check concrete states: even timer x1 halts at 1, odd timer x1 never halts!
    assert!(matches!(
        atlas.classify_state(&nats(&[5, 4, 7, 9])).phase,
        PhaseKind::Halts { .. }
    ));
    assert_eq!(
        atlas.classify_state(&nats(&[5, 3, 7, 9])).phase,
        PhaseKind::NeverHalt
    );

    // 2. Multi-CALL `l1_reduce` (`IdempotentPreGuard` + `DeadCallElim` across 2 calls) + live Lean 4!
    let multi_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Ordinary(mk_row(&[2], &[], &[3]))],
        },
        Node::Call {
            header: Row::new(smallvec![4], smallvec![], smallvec![]),
            body: vec![Node::Ordinary(mk_row(&[3], &[], &[5]))],
        },
        // Third call has timer=0 (must_zero after Call 0 drained 0!) -> DeadCallElim!
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![]),
            body: vec![Node::Ordinary(mk_row(&[5], &[], &[]))],
        },
    ];
    let ir_multi = lower_tree(&multi_tree).unwrap();
    let red = reduce_l1_to_l0(&ir_multi).expect("multi-CALL must reduce");
    assert_eq!(red.regime, L1ReduceRegime::IdempotentPreGuard);
    assert_eq!(red.extra_vars, 0);
    for a in 0..=2u64 {
        for b in 0..=2u64 {
            let init = nats(&[a, 1, 2, 1, b, 3]);
            let mut l1_st = init.clone();
            step_region_literal(&ir_multi, &mut l1_st, &budget).unwrap();
            let mut l0_st = red.map_initial(&init).unwrap();
            step_ops_nat(&red.flat_ops, &mut l0_st);
            assert_eq!(red.project_state(&l0_st).unwrap(), l1_st);
        }
    }
    let lean_multi = emit_lean4_l1_reduce(&ir_multi, &red).expect("multi-CALL Lean 4");
    audit_lean4_static(
        &lean_multi,
        &["theorem l1_reduce_equiv"],
        "multi_call_l1_reduce",
    );

    // 3. Standalone `BlindL1H1D0Decidable` (`|B| = 1` decidability dichotomy) live Lean 4.37.0!
    let dec_src = export_lean4_l1h1_d0_decidable();
    audit_lean4_static(
        &dec_src,
        &[
            "namespace BlindL1H1D0Decidable",
            "theorem projBool_stepOp",
            "theorem single_op_support_idempotent",
            "theorem projBool_iterBody_idemp",
            "theorem projBool_stepCall",
            "theorem l1h1_d0_support_idemp_decidable",
            "theorem l1h1_d0_single_op_body_decidable",
        ],
        "blind_l1h1_d0_decidable",
    );
    crate::lean_batch::verify_lean4_batch(
        "v310_l1h1_d0_and_multi_call",
        &[
            ("multi_call_l1_reduce", &lean_multi),
            ("blind_l1h1_d0_decidable", &dec_src),
        ],
    );
}

#[test]
fn v310_onehot_ring_divmod_and_live_lean4() {
    // 3-phase one-hot ring counter (r0=2, r1=3, r2=4, tmp=5, quotient=1, timer=0):
    // Body rotates (r0 -> r1 -> r2 -> r0) via tmp=5, adding +1 to q=1 on r2 -> r0!
    //   (4 || 1, 5)   -- if r2==1: q += 1, tmp = 1, r2 = 0
    //   (3 || 4)      -- r2 = r1, r1 = 0
    //   (2 || 3)      -- r1 = r0, r0 = 0
    //   (5 || 2)      -- r0 = tmp, tmp = 0
    // Post-ops:
    //   (1 || 0, 0, 0) -- refill timer = 3 * q (wait: target mult 2 max -> use 2 ops or copy!)
    //   Let's keep x0 >= 3 forever:
    //   Call(0 || ) { (4||1,5); (3||4); (2||3); (5||2) }
    //   Post: (1 || 0, 6); (6 || 0, 0)  -- x0' = 3 * q!
    // Starting from init = [3, 0, 1, 0, 0, 0, 0] (x0=3, q=0, r0=1, r1=0, r2=0, tmp=0, s=0):
    //   Call runs 3 times: q' = 1, r0' = 1, r1' = 0, r2' = 0, x0' = 0.
    //   Post: (1||0,6) -> x0=1, x6=1; (6||0,0) -> x0=3!
    //   Back to [3, 0, 1, 0, 0, 0, 0]! Even better: start at x0 = 6 -> q = 2 -> x0' = 6!
    //   To avoid PeriodicOrbit catching it before compositional ITS, call `try_prove_compositional_hier` directly
    //   AND test `prove_never_region_certificate` on an unboundedly growing ring (x0' = 4*q)!
    //   With Post: (1 || 0, 6); (6 || 0, 0); wait -> (1 || 0, 6) + (6 || 0, 0) = 3*q;
    //   Add extra op (1 || 0, 6) -> 4*q via (1 || 6, 7); (6 || 0, 0); (7 || 0, 0) => x0' = 4 * q!
    //   From x0 = 6: q = 2 -> x0' = 8 -> q = 2 (rem 2) -> x0' = 8 -> wait, x0=9 -> q=3 -> x0'=12 -> q=4 -> x0'=16 -> DIVERGES!
    // 3-phase one-hot ring counter in canonical first-appearance variable order (width = 8):
    //   0=timer, 1=r2, 2=quotient, 3=tmp, 4=r1, 5=r0, 6=s1, 7=s2.
    // Body rotates (r0 -> r1 -> r2 -> r0) via tmp=3, adding +1 to q=2 on r2 -> r0.
    // Post: (2 || 0, 6); (6 || 0, 7); (7 || 0) => x0' = 3 * q (divisor=3 requires OneHotRingDivMod!).
    let ring_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![]),
            body: vec![
                Node::Ordinary(mk_row(&[1], &[], &[2, 3])),
                Node::Ordinary(mk_row(&[4], &[], &[1])),
                Node::Ordinary(mk_row(&[5], &[], &[4])),
                Node::Ordinary(mk_row(&[3], &[], &[5])),
            ],
        },
        Node::Ordinary(mk_row(&[2], &[], &[0, 6])),
        Node::Ordinary(mk_row(&[6], &[], &[0, 7])),
        Node::Ordinary(mk_row(&[7], &[], &[0])),
    ];
    let ir_ring = lower_tree(&ring_tree).unwrap();
    let init = nats(&[6, 0, 0, 0, 0, 1, 0, 0]);
    let hcert = try_prove_compositional_hier(&ir_ring, &init, 0)
        .expect("OneHotRingDivMod must prove unbounded 3-phase ring");
    assert!(
        matches!(
            hcert.call_summaries[0].summary,
            CallSummaryKind::OneHotRingDivMod(_)
        ),
        "expected OneHotRingDivMod, got {:?}",
        hcert.call_summaries[0].summary
    );
    let cert = ProofCertificate {
        pid: None,
        width: ir_ring.width,
        stop_var: 0,
        initial: init.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_ring),
        axiom: ProofAxiom::HierarchicalItsSummary(hcert),
    };
    verify_proof_region_certificate(&ir_ring, &init, &cert).expect("verify OneHotRingDivMod");
    let lean_src = export_lean4_region_theorem(&ir_ring, &init, &cert);
    audit_and_verify_lean4(
        &lean_src,
        &["theorem runCall_0_ring", "theorem never_zero"],
        "onehot_ring_divmod",
    );
    let smt_src =
        export_smt2_region_theorem(&ir_ring, &init, &cert).expect("smt2 OneHotRingDivMod");
    assert!(smt_src.contains("OneHotRingDivMod"));
}

#[test]
fn v310_l2_and_l3_tree_multiloc_its_and_chunking_live_lean4() {
    // 1. Exact L2 tree MultiLocIts (`1 + 2*2 = 5` core locs, zero stack vars) with unbounded growth:
    //    Outer Call(0 || 1) { Inner Call(2 || ) { (3 || ) } }; (1 || 0, 3); (3 || 0)
    //    Pass 1..k: x0 doubles every pass (2 -> 4 -> 8 -> ...), width = 4, depth = 2!
    let l2_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Call {
                header: Row::new(smallvec![2], smallvec![], smallvec![]),
                body: vec![Node::Ordinary(mk_row(&[3], &[], &[]))],
            }],
        },
        Node::Ordinary(mk_row(&[1], &[], &[0, 3])),
        Node::Ordinary(mk_row(&[3], &[], &[0])),
    ];
    let ir_l2 = lower_tree(&l2_tree).unwrap();
    assert_eq!(ir_l2.depth, 2);
    let init_l2 = nats(&[2, 0, 3, 1]);
    let lowered_l2 = lower_l1_to_multiloc_its(&ir_l2, &init_l2, 0).expect("lower L2");
    assert_eq!(lowered_l2.spec.its.num_locs, 5, "1 + 2*2 = 5 core locs");
    assert_eq!(lowered_l2.spec.its.num_vars, ir_l2.width, "zero stack vars");
    let ml_l2 = try_prove_hier_multiloc(&ir_l2, &init_l2, 0).expect("prove L2 MultiLocIts");
    let cert_l2 = ProofCertificate {
        pid: None,
        width: ir_l2.width,
        stop_var: 0,
        initial: init_l2.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_l2),
        axiom: ProofAxiom::HierarchicalMultiLocIts(ml_l2),
    };
    verify_proof_region_certificate(&ir_l2, &init_l2, &cert_l2).expect("verify L2 MultiLocIts");
    let lean_l2 = export_lean4_region_theorem(&ir_l2, &init_l2, &cert_l2);
    audit_lean4_static(
        &lean_l2,
        &["stepCall_0_comm_adj_1", "theorem never_zero"],
        "l2_tree_multiloc",
    );

    // 2. Exact L3 (`depth == 3`) tree MultiLocIts (`1 + 2*3 = 7` core locs, zero stack vars) live Lean 4!
    let l3_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Call {
                header: Row::new(smallvec![2], smallvec![], smallvec![]),
                body: vec![Node::Call {
                    header: Row::new(smallvec![3], smallvec![], smallvec![]),
                    body: vec![Node::Ordinary(mk_row(&[4], &[], &[]))],
                }],
            }],
        },
        Node::Ordinary(mk_row(&[1], &[], &[0, 4])),
        Node::Ordinary(mk_row(&[4], &[], &[0])),
    ];
    let ir_l3 = lower_tree(&l3_tree).unwrap();
    assert_eq!(ir_l3.depth, 3);
    let init_l3 = nats(&[2, 0, 2, 2, 1]);
    let lowered_l3 = lower_l1_to_multiloc_its(&ir_l3, &init_l3, 0).expect("lower L3");
    assert_eq!(lowered_l3.spec.its.num_locs, 7, "1 + 2*3 = 7 core locs");
    assert_eq!(lowered_l3.spec.its.num_vars, ir_l3.width, "zero stack vars");
    let ml_l3 = try_prove_hier_multiloc(&ir_l3, &init_l3, 0).expect("prove L3 MultiLocIts");
    let cert_l3 = ProofCertificate {
        pid: None,
        width: ir_l3.width,
        stop_var: 0,
        initial: init_l3.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_l3),
        axiom: ProofAxiom::HierarchicalMultiLocIts(ml_l3),
    };
    verify_proof_region_certificate(&ir_l3, &init_l3, &cert_l3).expect("verify L3 MultiLocIts");
    let lean_l3 = export_lean4_region_theorem(&ir_l3, &init_l3, &cert_l3);
    audit_lean4_static(
        &lean_l3,
        &[
            "stepCall_0_comm_adj_1",
            "stepCall_1_comm_adj_2",
            "theorem never_zero",
        ],
        "l3_tree_multiloc",
    );

    // 3. Deterministic `FlatBlock` chunking (> 3 branching ops in post-block) + live Lean 4!
    let chunk_tree = vec![
        Node::Call {
            header: Row::new(smallvec![0], smallvec![], smallvec![1]),
            body: vec![Node::Ordinary(mk_row(&[2], &[], &[]))],
        },
        // 4 guarded ops in post-block (> 3 branching ops -> triggers chunking!)
        Node::Ordinary(mk_row(&[1], &[0], &[3])), // inactive since x0==0 after call
        Node::Ordinary(mk_row(&[3], &[0], &[4])),
        Node::Ordinary(mk_row(&[4], &[0], &[3])),
        Node::Ordinary(mk_row(&[3], &[4], &[0])),
        Node::Ordinary(mk_row(&[1], &[], &[0, 2])),
        Node::Ordinary(mk_row(&[2], &[], &[0])),
    ];
    let ir_chunk = lower_tree(&chunk_tree).unwrap();
    let init_ch = nats(&[2, 0, 1, 0, 0]);
    let lowered_ch = lower_l1_to_multiloc_its(&ir_chunk, &init_ch, 0).expect("lower chunked");
    assert!(
        lowered_ch.spec.its.num_locs > 3,
        "expected intermediate chunk location(s), got {}",
        lowered_ch.spec.its.num_locs
    );
    let ml_ch = try_prove_hier_multiloc(&ir_chunk, &init_ch, 0).expect("prove chunked MultiLocIts");
    let cert_ch = ProofCertificate {
        pid: None,
        width: ir_chunk.width,
        stop_var: 0,
        initial: init_ch.iter().map(Nat::to_decimal_string).collect(),
        ops_count: region_ops_count(&ir_chunk),
        axiom: ProofAxiom::HierarchicalMultiLocIts(ml_ch),
    };
    verify_proof_region_certificate(&ir_chunk, &init_ch, &cert_ch).expect("verify chunked");
    let lean_ch = export_lean4_region_theorem(&ir_chunk, &init_ch, &cert_ch);
    audit_lean4_static(
        &lean_ch,
        &["ml_post_0_c0", "theorem never_zero"],
        "chunked_flatblock_multiloc",
    );
    crate::lean_batch::verify_lean4_batch(
        "v310_l2_l3_chunked_multiloc",
        &[
            ("l2_tree_multiloc", &lean_l2),
            ("l3_tree_multiloc", &lean_l3),
            ("chunked_flatblock_multiloc", &lean_ch),
        ],
    );
}
