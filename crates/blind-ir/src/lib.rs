pub mod coexistence;
pub mod cone_prune;
pub mod decompose;
pub mod hash;
pub mod hier_hoist;
pub mod hier_prime_sieve;
pub mod ir;
pub mod lower;
pub mod mazurkiewicz;
pub mod past;
pub mod prime_sieve;

pub use coexistence::{
    cook_coexistence, prune_coexistence_prefix, recognize_coexistence, CoexistencePrefix,
    MAX_COEXISTENCE_PASSES,
};
pub use cone_prune::{
    prune_cone_dead_ops, prune_cone_dead_ops_post_pass1, BranchReachability, ConePruneReport,
    MAX_PRUNE_VARS,
};
pub use decompose::{
    classify_l0_topology, decompose_region, find_synchronized_pair, has_finite_prefix_to_covered,
    prune_dead_at_cut, prune_post_pass1, ComponentPart, L0Topology, RegionDecomposition,
    ResourceLoopKind,
};
pub use hash::{Hasher128, IrHash};
pub use hier_hoist::{
    analyze_hoist_plan, verify_hoist_soundness, HoistPlan, HoistedBlock, LevelTimerLaw, TripLaw,
};
pub use hier_prime_sieve::{
    classify_prime_sieve_region, prime_factorize_region, prime_normalize_region, RegionPrimeFactor,
    RegionPrimeFactorization, RegionStrictNormalForm,
};
pub use ir::{CompactOp, PortIds, PortSignature, RegionIr, RegionItem};
pub use lower::{lower_tree, region_from_flat_ops};
pub use mazurkiewicz::{
    build_region_from_items, item_ports, items_commute_general, op_commutes_with_item, op_ports,
    ports_commute, slide_ops_mazurkiewicz, Ports128,
};
pub use past::{
    box_goe_permille, box_goe_permille_fast, compute_backward_basin, compute_past_age,
    compute_past_age_region, cone_subsumes, has_concrete_predecessor, has_concrete_predecessor_u64,
    inv_prog_concrete, inv_region_concrete, is_conservative_ops, is_symbolic_garden_of_eden,
    partition_region_static_wccs, past_ancestor_tree, pullback_op, pullback_op_checked,
    pullback_prog, state_in_basin, step_op_nat, step_ops_nat, step_ops_nat_in_place, AgeKind,
    AgeResult, BackwardBasinResult, InDegreeKind, PastCellInfo, PastCone, PastConeLimit, PastExpr,
    PastTreeResult, PreparedL1H1D0Past, PreparedPastOps, RegionImageConstraints, WccComponent,
    MAX_PAST_INEQS, MAX_PAST_NESTING_DEPTH, MAX_PAST_VARS,
};
pub use prime_sieve::{
    asymptotic_conjugacy_l0, classify_prime_sieve_l0, irreducible_prime_hash_l0, ops_commute,
    prime_factorize_l0, prime_normalize_l0, AsymptoticConjugacy, ConstGuardBranch, PrimeFactor,
    PrimeFactorization, PrimeSieveClass, StrictNormalForm,
};

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::Nat;
    use blind_codec::{decode, translate, Limits};

    #[test]
    fn prime_hash_matches_full_factorization() {
        assert_eq!(irreducible_prime_hash_l0(&[], 0), None);
        let limits = Limits::l0();
        let mut primes = 0;
        for pid in 1..=4096 {
            let tree = decode(&Nat::from_u64(pid), &limits, None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            let ops = ir.flat_ops().unwrap();
            let full = prime_factorize_l0(ops, ir.width);
            assert_eq!(
                irreducible_prime_hash_l0(ops, ir.width),
                full.is_irreducible_prime.then_some(full.strict.strict_hash),
                "L0 PID {pid}"
            );
            primes += usize::from(full.is_irreducible_prime);
        }
        assert!(primes > 0 && primes < 4096);
    }

    #[test]
    fn classify_prime_sieve_matches_full_factorization_differential() {
        let expected_class = |fact: &PrimeFactorization| -> PrimeSieveClass {
            if fact.strict.ops.is_empty() || fact.strict.is_strictly_reduced() {
                PrimeSieveClass::StrictReducible
            } else if fact.factors.len() > 1 {
                PrimeSieveClass::Composite
            } else if !fact.passive_sinks.is_empty() {
                PrimeSieveClass::PassiveSink
            } else if !fact.const_guards.is_empty() {
                PrimeSieveClass::ConstGuard
            } else {
                debug_assert!(fact.is_irreducible_prime);
                PrimeSieveClass::IrreduciblePrime
            }
        };

        // Empty program.
        let empty_fact = prime_factorize_l0(&[], 0);
        assert_eq!(
            classify_prime_sieve_l0(&[], 0),
            (
                PrimeSieveClass::StrictReducible,
                empty_fact.strict.strict_hash
            )
        );

        let limits = Limits::l0();
        let mut counts = [0usize; 5];
        let pids = (1u64..=8192).chain((1u64 << 28)..((1u64 << 28) + 2048));
        for pid in pids {
            let tree = decode(&Nat::from_u64(pid), &limits, None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            let ops = ir.flat_ops().unwrap();
            let fact = prime_factorize_l0(ops, ir.width);
            let want = (expected_class(&fact), fact.strict.strict_hash);
            let got = classify_prime_sieve_l0(ops, ir.width);
            assert_eq!(
                got, want,
                "classify_prime_sieve_l0 mismatch on L0 PID {pid}"
            );
            counts[got.0 as usize] += 1;
        }
        // Every class must be exercised by the differential corpus.
        for (idx, &c) in counts.iter().enumerate() {
            assert!(c > 0, "PrimeSieveClass variant {idx} was never exercised");
        }

        // Exercise N=16 stack tier (> 8 ops) and wide (> 64 vars) fallback tier.
        let mut ten_ops: Vec<CompactOp> = (0..10u32)
            .map(|i| CompactOp::from_slices(&[i], &[], &[(i + 1) % 10]))
            .collect();
        let fact10 = prime_factorize_l0(&ten_ops, 10);
        assert_eq!(
            classify_prime_sieve_l0(&ten_ops, 10),
            (expected_class(&fact10), fact10.strict.strict_hash)
        );
        ten_ops.push(CompactOp::from_slices(&[10], &[11], &[12]));
        let fact11 = prime_factorize_l0(&ten_ops, 13);
        assert_eq!(
            classify_prime_sieve_l0(&ten_ops, 13),
            (expected_class(&fact11), fact11.strict.strict_hash)
        );

        let wide_ops = vec![
            CompactOp::from_slices(&[70, 71], &[], &[72]),
            CompactOp::from_slices(&[70, 73], &[71], &[74]),
            CompactOp::from_slices(&[72], &[], &[]),
            CompactOp::from_slices(&[65], &[], &[66]),
        ];
        let fact_wide = prime_factorize_l0(&wide_ops, 80);
        assert_eq!(
            classify_prime_sieve_l0(&wide_ops, 80),
            (expected_class(&fact_wide), fact_wide.strict.strict_hash)
        );
    }

    #[test]
    fn ir_hash_decoupled_from_limits_and_pid() {
        let l0_pid = Nat::from_u64(343);
        let can_pid = translate(&l0_pid, &Limits::l0(), &Limits::default()).unwrap();
        assert_eq!(can_pid, Nat::from_u64(507));

        let ir_l0 = lower_tree(&decode(&l0_pid, &Limits::l0(), None).unwrap()).unwrap();
        let ir_can = lower_tree(&decode(&can_pid, &Limits::default(), None).unwrap()).unwrap();
        assert_eq!(ir_l0.ir_hash, ir_can.ir_hash);
    }

    #[test]
    fn topology_distinguishes_type_a_and_type_b() {
        // PID 1771 in L0: delta(d, e) -> ... closing loop through D0 chain (Type A)
        let tree_1771 = decode(&Nat::from_u64(1771), &Limits::l0(), None).unwrap();
        let ir_1771 = lower_tree(&tree_1771).unwrap();
        let decomp = decompose_region(&ir_1771);
        for part in &decomp.parts {
            if let Some(ops) = part.region.flat_ops() {
                let topo = classify_l0_topology(ops, part.region.width);
                assert!(
                    matches!(
                        topo,
                        L0Topology::ResourceLoop {
                            kind: ResourceLoopKind::DeltaClosed,
                            ..
                        } | L0Topology::FiniteSupply { .. }
                            | L0Topology::Nonrenewable
                    ),
                    "unexpected topology for 1771: {topo:?}"
                );
            }
        }

        // Autonomous D0 cycle feeding a delta: (0,1 -> 2), (3 -> 4), (4 -> 3), wait -> (0,3->5)
        let ops_type_b = vec![
            CompactOp::from_slices(&[0, 3], &[], &[5]),
            CompactOp::from_slices(&[3], &[], &[4]),
            CompactOp::from_slices(&[4], &[], &[3]),
        ];
        assert!(matches!(
            classify_l0_topology(&ops_type_b, 6),
            L0Topology::ResourceLoop {
                kind: ResourceLoopKind::AutonomousD0,
                ..
            }
        ));
    }

    #[test]
    fn crosspass_pruning_and_finite_prefix_on_census_samples() {
        let decode_ops = |pid: u64| -> (Vec<CompactOp>, usize) {
            let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            (ir.flat_ops().unwrap().to_vec(), ir.width)
        };

        // 154142: (0,1||2) (2||0,1) (0) -> post-pass-1 is empty PureD0!
        let (ops_154, w_154) = decode_ops(154_142);
        let tail_154 = prune_post_pass1(&ops_154, w_154).expect("154142 prunes post pass 1");
        assert!(tail_154.is_empty());

        // 155324: (0,1) (1||0) (0||1) -> post-pass-1 is [(1||0), (0||1)] PureD0!
        let (ops_155, w_155) = decode_ops(155_324);
        let tail_155 = prune_post_pass1(&ops_155, w_155).expect("155324 prunes post pass 1");
        assert!(!tail_155.iter().any(CompactOp::is_delta));
        assert_eq!(tail_155.len(), 2);

        // 161918: (0,1||2) (2||0,1) (0,3) -> unpruned post-pass-1, finite prefix to SynchronizedPair!
        let (ops_161, w_161) = decode_ops(161_918);
        assert!(prune_post_pass1(&ops_161, w_161).is_none());
        assert!(has_finite_prefix_to_covered(&ops_161, w_161));

        // 18446744073709451623: drops (3||1,2) post-pass-1!
        let (ops_64, w_64) = decode_ops(18_446_744_073_709_451_623);
        let tail_64 = prune_post_pass1(&ops_64, w_64).expect("64-bit tail drops (3||1,2)");
        assert!(tail_64.len() < ops_64.len());

        // Pass 1 ends with mz={1}; Pass 2 skips (1,3||4) and (1||()), leaving 2 ops.
        let ops_shrink = vec![
            CompactOp::from_slices(&[0], &[], &[3]),
            CompactOp::from_slices(&[1, 3], &[], &[4]),
            CompactOp::from_slices(&[2], &[], &[0]),
            CompactOp::from_slices(&[1], &[], &[]),
        ];
        let tail_shrink = prune_post_pass1(&ops_shrink, 5).expect("1 stays inductive");
        assert_eq!(tail_shrink.len(), 1); // only (0||3) survives; 1 and 2 are both inductive!
        assert!(!tail_shrink.iter().any(CompactOp::is_delta));
    }

    #[test]
    fn prime_sieve_strict_reduction_commutation_and_conjugacy_levels() {
        let decode_ops = |pid: u64| -> (Vec<CompactOp>, usize) {
            let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            (ir.flat_ops().unwrap().to_vec(), ir.width)
        };
        let ((ops_big, w_big), (ops_8, w_8)) = (decode_ops(16_777_232), decode_ops(8));
        let (nf_big, nf_8) = (
            prime_normalize_l0(&ops_big, w_big),
            prime_normalize_l0(&ops_8, w_8),
        );
        assert_eq!(nf_big.strict_hash, nf_8.strict_hash);
        assert_eq!(nf_big.removed_dead_ops, 2);
        assert_eq!(nf_big.canonical_to_orig, vec![0, 1, 2]);

        let wipe = vec![
            CompactOp::from_slices(&[0], &[], &[1, 2]),
            CompactOp::from_slices(&[1], &[], &[]),
        ];
        assert_eq!(prime_normalize_l0(&wipe, 3).removed_dead_targets, 1);
        let guarded = vec![
            CompactOp::from_slices(&[0], &[], &[1]),
            CompactOp::from_slices(&[1], &[2], &[]),
        ];
        assert_eq!(prime_normalize_l0(&guarded, 3).removed_dead_targets, 0);
        let delta = vec![
            CompactOp::from_slices(&[0], &[], &[1]),
            CompactOp::from_slices(&[1, 2], &[], &[]),
        ];
        assert_eq!(prime_normalize_l0(&delta, 3).removed_dead_targets, 0);

        let a = vec![
            CompactOp::from_slices(&[0], &[], &[2]),
            CompactOp::from_slices(&[1], &[], &[2]),
        ];
        let b = vec![a[1], a[0]];
        assert!(ops_commute(&a[0], &a[1]));
        assert_eq!(
            prime_normalize_l0(&a, 3).strict_hash,
            prime_normalize_l0(&b, 3).strict_hash
        );
        let tricky = vec![
            CompactOp::from_slices(&[5], &[], &[1, 4]),
            CompactOp::from_slices(&[0, 4], &[], &[6]),
            CompactOp::from_slices(&[1, 2], &[], &[7]),
        ];
        let nf1 = prime_normalize_l0(&tricky, 8);
        let nf2 = prime_normalize_l0(&nf1.ops, nf1.active_width);
        assert_eq!(nf1.ops, nf2.ops);
        assert_eq!(nf1.strict_hash, nf2.strict_hash);

        let ((ops1, w1), (ops2, w2)) = (decode_ops(1861), decode_ops(2083));
        assert_ne!(
            prime_normalize_l0(&ops1, w1).strict_hash,
            prime_normalize_l0(&ops2, w2).strict_hash
        );
        assert_eq!(
            asymptotic_conjugacy_l0(&ops1, w1).asymptotic_min_rotation_hash,
            asymptotic_conjugacy_l0(&ops2, w2).asymptotic_min_rotation_hash
        );
    }
}
