//! v3.1.0 verification suite for `blind-ir`:
//! - Exact WCC decomposition + read-only guard specialization (`P^{-1}` and `Past Age`)
//! - Exact 3-regime `L1H1-D0` `CallNode` inversion & guarded early-exit `k ∈ {0, 1}` trap
//! - Ray lifting across prefix guards, `FlatBlock`s, and `CallNode k = 0`
//! - `PID 131, 401, 420, 11710, 17843` `past_age` closure + `PID 775` regression
//! - `hier_prime_sieve` `L0` bit-identity + `L1`/`L2` reduction & soundness.

use blind_bigint::Nat;
use blind_codec::{decode, Limits, Node, Row};
use blind_ir::past::{
    compute_past_age, compute_past_age_region, inv_prog_concrete, inv_region_concrete,
    step_ops_nat, AgeKind, InDegreeKind,
};
use blind_ir::{
    classify_prime_sieve_l0, classify_prime_sieve_region, lower_tree, prime_factorize_l0,
    prime_factorize_region, prime_normalize_l0, prime_normalize_region, CompactOp, PrimeSieveClass,
    RegionIr, RegionItem,
};

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row {
        sources: s.into(),
        guards: g.into(),
        targets: t.into(),
    }
}

fn eval_region_exact(ir: &RegionIr, state: &[Nat]) -> Vec<Nat> {
    let mut st = state.to_vec();
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                st = step_ops_nat(ops, &st);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let t = *timer as usize;
                let g_opt = guard.map(|v| v as usize);
                let c_opt = counter.map(|v| v as usize);
                let budget = st[t].to_u64().expect("test timer fits in u64");
                if budget == 0 || g_opt.is_some_and(|g| st[g].is_zero()) {
                    continue;
                }
                let mut completed = 0u64;
                while completed < budget && g_opt.is_none_or(|g| !st[g].is_zero()) {
                    let sub_in: Vec<Nat> = local_to_parent
                        .iter()
                        .map(|&pv| st[pv as usize].clone())
                        .collect();
                    let sub_out = eval_region_exact(child, &sub_in);
                    for (i, &pv) in local_to_parent.iter().enumerate() {
                        st[pv as usize] = sub_out[i].clone();
                    }
                    completed += 1;
                }
                st[t] = st[t].sub_checked(&Nat::from_u64(completed)).unwrap();
                if let Some(c) = c_opt {
                    st[c] = st[c].add_u64(completed);
                }
            }
        }
    }
    st
}

#[test]
fn target_pids_131_401_420_11710_17843_and_775_resolve_past_age() {
    // 1. L0 PID 775 regression -> ExactFinite(1) at [1, 0]
    let ir775 = lower_tree(&decode(&Nat::from_u64(775), &Limits::l0(), None).unwrap()).unwrap();
    let r775 = compute_past_age_region(&ir775, &nats(&[1, 0]), 64);
    assert_eq!(r775.kind, AgeKind::ExactFinite);
    assert_eq!(r775.age, Some(Nat::ONE));
    let p775 = r775.primordial.as_ref().expect("PID 775 primordial");
    assert_eq!(eval_region_exact(&ir775, p775), nats(&[1, 0]));
    assert_eq!(
        inv_region_concrete(&ir775, p775, 1).kind,
        InDegreeKind::GardenOfEden
    );

    // 2. Canonical, L0, & L1H1-D0 PIDs 131, 401, 420, 11710, 17843 resolve past_age (zero Unknown!).
    let probe_sets: &[(u64, Limits)] = &[
        (131, Limits::default()),
        (401, Limits::default()),
        (420, Limits::default()),
        (11710, Limits::default()),
        (17843, Limits::default()),
        (131, Limits::l1h1_d0()),
        (401, Limits::l1h1_d0()),
        (420, Limits::l1h1_d0()),
        (11710, Limits::l1h1_d0()),
        (17843, Limits::l1h1_d0()),
        (131, Limits::l0()),
        (401, Limits::l0()),
        (420, Limits::l0()),
        (11710, Limits::l0()),
        (17843, Limits::l0()),
    ];
    for &(pid, lim) in probe_sets {
        let nodes = decode(&Nat::from_u64(pid), &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let w = ir.width;
        let test_states: Vec<Vec<Nat>> = vec![
            vec![Nat::ZERO; w],
            (0..w).map(|i| Nat::from_u64((i % 2) as u64)).collect(),
            (0..w)
                .map(|i| Nat::from_u64(((i + 1) % 2) as u64))
                .collect(),
            eval_region_exact(
                &ir,
                &(0..w)
                    .map(|i| Nat::from_u64(1 + (i as u64 % 3)))
                    .collect::<Vec<_>>(),
            ),
        ];
        for y in &test_states {
            let res = compute_past_age_region(&ir, y, 64);
            eprintln!(
                "[pid={pid} depth={} w={w} y={:?}] => {:?} age={:?}",
                ir.depth,
                y.iter().map(Nat::to_decimal_string).collect::<Vec<_>>(),
                res.kind,
                res.age.as_ref().map(Nat::to_decimal_string)
            );
            assert_ne!(
                res.kind,
                AgeKind::Unknown,
                "PID {pid} (lim={lim:?}) at y={y:?} must resolve past_age, got Unknown"
            );
            if res.kind == AgeKind::ExactFinite {
                let age = res.age.as_ref().expect("ExactFinite age");
                let prim = res
                    .primordial
                    .as_ref()
                    .expect("ExactFinite must have primordial");
                assert_eq!(
                    inv_region_concrete(&ir, prim, 1).kind,
                    InDegreeKind::GardenOfEden,
                    "PID {pid} primordial {prim:?} must be GoE"
                );
                if let Some(k) = age.to_u64().filter(|&v| v <= 32) {
                    let mut st = prim.clone();
                    for _ in 0..k {
                        st = eval_region_exact(&ir, &st);
                    }
                    assert_eq!(&st, y, "PID {pid} P^{k}(prim) != y");
                }
            }
        }
    }
}

#[test]
fn wcc_soundness_shared_sink_guard_specialization_and_age_combinations() {
    // 1. Shared write-only additive sink MUST NOT be split: (0||2), (1||2) at [0, 0, 2]
    //    has exact 3 predecessors: [0,0,2], [0,1,1], [0,2,0]... wait: [a, b, 2-a-b] -> 6 preds!
    let shared_sink = vec![
        CompactOp::from_slices(&[0], &[], &[2]),
        CompactOp::from_slices(&[1], &[], &[2]),
    ];
    let inv_ss = inv_prog_concrete(&shared_sink, 3, &nats(&[0, 0, 2]), 16);
    assert_eq!(inv_ss.kind, InDegreeKind::Finite);
    assert_eq!(inv_ss.exact_count, Some(6));
    for p in &inv_ss.predecessors {
        assert_eq!(step_ops_nat(&shared_sink, p), nats(&[0, 0, 2]));
    }

    // 2. Read-only guard specialization + disjoint WCCs:
    //    op0 = (0 | 4 | 1), op1 = (2 | 4 | 3)
    //    At y = [0, 2, 0, 3, 1]: var 4 is read-only > 0 -> splits into WCC {0,1} (3 preds) x {2,3} (4 preds) = 12 preds!
    let ro_ops = vec![
        CompactOp::from_slices(&[0], &[4], &[1]),
        CompactOp::from_slices(&[2], &[4], &[3]),
    ];
    let inv_ro = inv_prog_concrete(&ro_ops, 5, &nats(&[0, 2, 0, 3, 1]), 20);
    assert_eq!(inv_ro.kind, InDegreeKind::Finite);
    assert_eq!(inv_ro.exact_count, Some(12));
    assert_eq!(inv_ro.predecessors.len(), 12);
    for p in &inv_ro.predecessors {
        assert_eq!(step_ops_nat(&ro_ops, p), nats(&[0, 2, 0, 3, 1]));
    }

    // At y[4] == 0: both guarded ops delete -> exact identity (Finite(1), InfiniteCycle(1))!
    let inv_ro0 = inv_prog_concrete(&ro_ops, 5, &nats(&[5, 2, 7, 3, 0]), 10);
    assert_eq!(inv_ro0.kind, InDegreeKind::Finite);
    assert_eq!(inv_ro0.exact_count, Some(1));
    assert_eq!(inv_ro0.predecessors, vec![nats(&[5, 2, 7, 3, 0])]);
    let age_ro0 = compute_past_age(&ro_ops, 5, &nats(&[5, 2, 7, 3, 0]), 32);
    assert_eq!(age_ro0.kind, AgeKind::InfiniteCycle);
    assert_eq!(age_ro0.cycle_period, Some(1));

    // 3. Past Age LCM of periods: period-2 swap on {0,1,2} x period-3 cycle on {3,4,5,6} -> InfiniteCycle(6)!
    let lcm_ops = vec![
        // Swap 0 and 1 via scratch 2 (period 2)
        CompactOp::from_slices(&[0], &[], &[2]),
        CompactOp::from_slices(&[1], &[], &[0]),
        CompactOp::from_slices(&[2], &[], &[1]),
        // 3-cycle 3 -> 4 -> 5 -> 3 via scratch 6 (period 3)
        CompactOp::from_slices(&[3], &[], &[6]),
        CompactOp::from_slices(&[5], &[], &[3]),
        CompactOp::from_slices(&[4], &[], &[5]),
        CompactOp::from_slices(&[6], &[], &[4]),
    ];
    let age_lcm = compute_past_age(&lcm_ops, 7, &nats(&[1, 2, 0, 1, 2, 3, 0]), 64);
    assert_eq!(age_lcm.kind, AgeKind::InfiniteCycle);
    assert_eq!(age_lcm.cycle_period, Some(6));

    // 4. ExactFinite(1) x InfiniteCycle(2) -> ExactFinite(1) with full-width GoE primordial!
    let fin_cyc = vec![
        // Component A ({0,1}): PID 775-like (0||), (1||0) -> at [1, 0] has ExactFinite(1)
        CompactOp::from_slices(&[0], &[], &[]),
        CompactOp::from_slices(&[1], &[], &[0]),
        // Component B ({2,3,4}): period-2 swap
        CompactOp::from_slices(&[2], &[], &[4]),
        CompactOp::from_slices(&[3], &[], &[2]),
        CompactOp::from_slices(&[4], &[], &[3]),
    ];
    let y_fc = nats(&[1, 0, 5, 8, 0]);
    let age_fc = compute_past_age(&fin_cyc, 5, &y_fc, 64);
    assert_eq!(age_fc.kind, AgeKind::ExactFinite);
    assert_eq!(age_fc.age, Some(Nat::ONE));
    let prim_fc = age_fc.primordial.as_ref().expect("full-width primordial");
    assert_eq!(step_ops_nat(&fin_cyc, prim_fc), y_fc);
    assert_eq!(
        inv_prog_concrete(&fin_cyc, 5, prim_fc, 1).kind,
        InDegreeKind::GardenOfEden
    );
}

#[test]
fn l1h1_d0_three_regimes_early_exit_trap_and_ray_lifting() {
    // 1. Regime 1 (idempotent body with counter = 10^18): Call(0||1){(2||3)} at [0, 10^15, 0, 5]
    //    k=0 gives 1 pred; each k in 1..=10^15 gives 6 preds -> exact count 1 + 6 * 10^15!
    let call_idem = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[1]),
        body: vec![Node::Ordinary(mk_row(&[2], &[], &[3]))],
    }])
    .unwrap();
    let k_big: u64 = 1_000_000_000_000_000;
    let r_big = inv_region_concrete(&call_idem, &nats(&[0, k_big, 0, 5]), 8);
    assert_eq!(r_big.kind, InDegreeKind::Finite);
    assert_eq!(r_big.exact_count, Some(1 + 6 * k_big));
    assert_eq!(r_big.predecessors.len(), 8);
    for p in &r_big.predecessors {
        assert_eq!(eval_region_exact(&call_idem, p), nats(&[0, k_big, 0, 5]));
    }

    // 2. Guarded early-exit trap: Call(0 | 1 | 2) { (1 || 3) } wipes guard `1` in 1 step!
    //    At y = [0, 0, 100, 3]: ONLY k in {0, 1} are valid!
    //    k = 0: [0, 0, 100, 3] (1 pred).
    //    k = 1: x[1] >= 1, x[1] + x[3] = 3 -> x[1] in {1, 2, 3} (3 preds).
    //    Total MUST be Finite(4), NEVER k >= 2!
    let call_early = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[1], &[2]),
        body: vec![Node::Ordinary(mk_row(&[1], &[], &[3]))],
    }])
    .unwrap();
    let r_early = inv_region_concrete(&call_early, &nats(&[0, 0, 100, 3]), 10);
    assert_eq!(r_early.kind, InDegreeKind::Finite);
    assert_eq!(r_early.exact_count, Some(4));
    assert_eq!(r_early.predecessors.len(), 4);
    for p in &r_early.predecessors {
        assert_eq!(eval_region_exact(&call_early, p), nats(&[0, 0, 100, 3]));
    }

    // 3. Regime 3 (exponential doubling breaking CALL_MAX_DEPTH=64):
    //    Call(0||) { (1||2,3), (2||1), (3||1) } maps (x1, x2, x3) -> (2*x1 + x2 + x3, 0, 0).
    //    At y = [0, 8, 0, 0]: k=0 (1), k=1 (25), k=2 (9), k=3 (4), k=4 (2), k>=5 impossible -> exact Finite(41)!
    let call_exp = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[]),
        body: vec![
            Node::Ordinary(mk_row(&[1], &[], &[2, 3])),
            Node::Ordinary(mk_row(&[2], &[], &[1])),
            Node::Ordinary(mk_row(&[3], &[], &[1])),
        ],
    }])
    .unwrap();
    let r_exp = inv_region_concrete(&call_exp, &nats(&[0, 8, 0, 0]), 10);
    assert_eq!(r_exp.kind, InDegreeKind::Finite);
    assert_eq!(r_exp.exact_count, Some(41));
    for p in &r_exp.predecessors {
        assert_eq!(eval_region_exact(&call_exp, p), nats(&[0, 8, 0, 0]));
    }

    // 4. Ray lifting across FlatBlock + read-only guard + CallNode k=0:
    //    Item 0: Call(0||){(1||)} (k=0 passthrough when var 0 == 0)
    //    Item 1: FlatBlock [(2|3|4)] (var 3 is read-only guard; var 4 is target)
    //    Item 2: Call(3||){(4||)} (InfiniteRay on timer=3!)
    let ray_ir = lower_tree(&[
        Node::Call {
            header: mk_row(&[0], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[1], &[], &[]))],
        },
        Node::Ordinary(mk_row(&[2], &[3], &[4])),
        Node::Call {
            header: mk_row(&[3], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[4], &[], &[]))],
        },
    ])
    .unwrap();
    let y_ray = nats(&[0, 1, 0, 0, 0]);
    let r_ray = inv_region_concrete(&ray_ir, &y_ray, 6);
    assert_eq!(r_ray.kind, InDegreeKind::InfiniteRay);
    assert!(r_ray.predecessors.len() >= 2);
    for p in &r_ray.predecessors {
        assert_eq!(eval_region_exact(&ray_ir, p), y_ray);
    }
}

#[test]
fn hier_prime_sieve_l0_bit_identity_and_l1_l2_reductions() {
    // 1. L0 bit-identity over 1..=2048.
    let l0 = Limits::l0();
    for pid in 1u64..=2048 {
        let ir = lower_tree(&decode(&Nat::from_u64(pid), &l0, None).unwrap()).unwrap();
        let ops = ir.flat_ops().unwrap();
        assert_eq!(
            classify_prime_sieve_region(&ir),
            classify_prime_sieve_l0(ops, ir.width),
            "L0 classify mismatch on PID {pid}"
        );
        let nf_reg = prime_normalize_region(&ir);
        let nf_l0 = prime_normalize_l0(ops, ir.width);
        assert_eq!(nf_reg.strict_hash, nf_l0.strict_hash);
        assert_eq!(nf_reg.is_strictly_reduced(), nf_l0.is_strictly_reduced());
        let f_reg = prime_factorize_region(&ir);
        let f_l0 = prime_factorize_l0(ops, ir.width);
        assert_eq!(f_reg.is_irreducible_prime, f_l0.is_irreducible_prime);
        assert_eq!(f_reg.factors.len(), f_l0.factors.len());
    }

    // 2. Empty-body CallNode collapses to flat op -> StrictReducible!
    let empty_body_call = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[1]),
        body: vec![
            Node::Ordinary(mk_row(&[2], &[], &[])),
            Node::Ordinary(mk_row(&[2], &[], &[3])), // dead after (2||)
        ],
    }])
    .unwrap();
    let nf_eb = prime_normalize_region(&empty_body_call);
    assert!(nf_eb.is_strictly_reduced());
    assert_eq!(
        classify_prime_sieve_region(&empty_body_call).0,
        PrimeSieveClass::StrictReducible
    );

    // 3. Backward dead-counter elimination: Call(0||1){(2||)}, (1||) -> counter 1 dropped!
    let dead_counter = lower_tree(&[
        Node::Call {
            header: mk_row(&[0], &[], &[1]),
            body: vec![Node::Ordinary(mk_row(&[2], &[], &[]))],
        },
        Node::Ordinary(mk_row(&[1], &[], &[])),
    ])
    .unwrap();
    let nf_dc = prime_normalize_region(&dead_counter);
    assert!(nf_dc.removed_dead_targets >= 1);
    assert_eq!(
        classify_prime_sieve_region(&dead_counter).0,
        PrimeSieveClass::StrictReducible
    );
    // Semantic equivalence check (respecting canonical_to_orig alpha-renaming!):
    for init in [nats(&[2, 5, 3]), nats(&[0, 4, 7]), nats(&[3, 0, 1])] {
        let orig_out = eval_region_exact(&dead_counter, &init);
        let canon_in: Vec<Nat> = nf_dc
            .canonical_to_orig
            .iter()
            .map(|&ov| init[ov as usize].clone())
            .collect();
        let canon_out = eval_region_exact(&nf_dc.region, &canon_in);
        let mut lifted = init.clone();
        for (&ov, val) in nf_dc.canonical_to_orig.iter().zip(canon_out.iter()) {
            lifted[ov as usize] = val.clone();
        }
        assert_eq!(orig_out, lifted);
    }

    // 4. Cross-level inductive zero subset Z_ind:
    //    (0||), Call(1||){ (0||2), (3||) } -> var 0 is inductive zero in child -> (0||2) pruned!
    let zind_prunable = lower_tree(&[
        Node::Ordinary(mk_row(&[0], &[], &[])),
        Node::Call {
            header: mk_row(&[1], &[], &[]),
            body: vec![
                Node::Ordinary(mk_row(&[0], &[], &[2])),
                Node::Ordinary(mk_row(&[3], &[], &[])),
            ],
        },
    ])
    .unwrap();
    let nf_zind = prime_normalize_region(&zind_prunable);
    assert!(nf_zind.removed_dead_ops >= 1);

    // Non-inductive zero MUST NOT be pruned!
    // (0||), Call(1||){ (0||2), (3||0) } -> iteration 1 writes 0 from 3, so iteration 2 fires (0||2)!
    let zind_non_inductive = lower_tree(&[
        Node::Ordinary(mk_row(&[0], &[], &[])),
        Node::Call {
            header: mk_row(&[1], &[], &[]),
            body: vec![
                Node::Ordinary(mk_row(&[0], &[], &[2])),
                Node::Ordinary(mk_row(&[3], &[], &[0])),
            ],
        },
    ])
    .unwrap();
    let nf_ni = prime_normalize_region(&zind_non_inductive);
    assert_eq!(nf_ni.removed_dead_ops, 0);
    let st = nats(&[1, 2, 0, 5]);
    assert_eq!(
        eval_region_exact(&zind_non_inductive, &st)[2],
        Nat::from_u64(5)
    );

    // 5. Mazurkiewicz canonical hash invariance across commuting CallNode and op.
    let order_a = lower_tree(&[
        Node::Call {
            header: mk_row(&[0], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[1], &[], &[2]))],
        },
        Node::Ordinary(mk_row(&[3], &[], &[2])),
    ])
    .unwrap();
    let order_b = lower_tree(&[
        Node::Ordinary(mk_row(&[3], &[], &[2])),
        Node::Call {
            header: mk_row(&[0], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[1], &[], &[2]))],
        },
    ])
    .unwrap();
    assert_eq!(
        prime_normalize_region(&order_a).strict_hash,
        prime_normalize_region(&order_b).strict_hash
    );

    // 6. Depth-1 & depth-2 IrreduciblePrime classification!
    //    Call(0||){(1||0),(0||1)}? Wait: simpler irreducible depth-1:
    //    Call(0||){(1||)} is Composite? No, {0,1} connected by Call! Both 0 and 1 are read+written!
    let ir19 = lower_tree(&decode(&Nat::from_u64(19), &Limits::default(), None).unwrap()).unwrap();
    assert_eq!(
        classify_prime_sieve_region(&ir19).0,
        PrimeSieveClass::IrreduciblePrime
    );
    assert!(prime_factorize_region(&ir19).is_irreducible_prime);

    let ir415 =
        lower_tree(&decode(&Nat::from_u64(415), &Limits::default(), None).unwrap()).unwrap();
    assert_eq!(ir415.depth, 2);
    assert_eq!(
        classify_prime_sieve_region(&ir415).0,
        PrimeSieveClass::IrreduciblePrime
    );
}
