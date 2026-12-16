use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::l0::{classify_ops_monotonicity, hunt_prime_frontier, MonotonicityClass};
use blind_core::Pool;
use blind_ir::{lower_tree, prime_factorize_l0};
use blind_store::{
    inverse_search_primes, prime_atlas_probes, PrimeAtlas, PRIME_ATLAS_MAGIC, PRIME_ATLAS_VERSION,
};
use smallvec::smallvec;

fn eval_pid_1step(pool: &mut Pool, pid: &Nat, input: &[u64]) -> Vec<u64> {
    let ir = pool.analyze(pid, &Limits::l0(), None).unwrap();
    let nat_in: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool.evaluate(&ir, &nat_in, &Nat::ONE, None).unwrap();
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn verify_synthesized_pid(pid_str: &str, pairs: &[(Vec<u64>, Vec<u64>)]) {
    let pid = Nat::from_decimal_str(pid_str).expect("valid decimal PID");
    let mut pool = Pool::default();
    let ir = pool.analyze(&pid, &Limits::l0(), None).unwrap();
    for (inp, exp) in pairs {
        assert!(ir.width <= inp.len());
        assert_eq!(inp[ir.width..], exp[ir.width..]);
        let got = eval_pid_1step(&mut pool, &pid, &inp[..ir.width]);
        assert_eq!(got, exp[..ir.width], "literal mismatch on PID {pid_str}");
    }
}

#[test]
fn prime_atlas_exact_coverage_1_to_10000() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let frontier = hunt_prime_frontier(1, 10_000, false);

    assert_eq!(
        atlas.len(),
        176,
        "expected exactly 176 L0 primes in 1..=10000"
    );
    assert_eq!(
        atlas.len() as u64,
        frontier.irreducible_primes,
        "PrimeAtlas must match hunt_prime_frontier exact count"
    );
    assert_eq!(atlas.scanned_pids(), 10_000);
    assert_eq!(atlas.limits_kind(), "l0");

    // Known reducible/composite PIDs must NOT appear in PrimeAtlas.
    for non_prime in [3u128, 7, 18, 19, 100, 343] {
        assert!(
            atlas.get_by_pid(non_prime).is_none(),
            "non-prime PID {non_prime} must not be indexed"
        );
    }

    // Literally verify EVERY single entry in [1..=10_000].
    let mut pool = Pool::default();
    let lim = Limits::l0();
    for entry in atlas.entries() {
        assert_eq!(atlas.get_by_pid(entry.pid), Some(entry));
        let pid_nat = Nat::from_u128(entry.pid);
        let nodes = decode(&pid_nat, &lim, None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let ops = ir.flat_ops().unwrap();
        assert_eq!(usize::from(entry.width), ir.width);
        assert_eq!(usize::from(entry.ops_count), ops.len());

        let fact = prime_factorize_l0(ops, ir.width);
        assert!(
            fact.is_irreducible_prime,
            "indexed PID {} is not irreducible",
            entry.pid
        );
        let expected_ztc =
            classify_ops_monotonicity(ops, ir.width) == MonotonicityClass::ZeroTestCapable;
        assert_eq!(entry.is_zero_test_capable, expected_ztc);

        // Verify all 4 canonical probe outputs literally through Pool::evaluate.
        let probes = prime_atlas_probes(ir.width);
        assert_eq!(entry.io_probes.len(), 4);
        for (p_in, p_out) in probes.iter().zip(entry.io_probes.iter()) {
            let literal_out = eval_pid_1step(&mut pool, &pid_nat, p_in);
            assert_eq!(
                p_out, &literal_out,
                "probe mismatch for prime PID {}",
                entry.pid
            );
        }

        // Probe lookup must recover this entry.
        let hits = atlas.find_by_probes(&entry.io_probes);
        assert!(
            hits.iter().any(|h| h.pid == entry.pid),
            "find_by_probes missed PID {}",
            entry.pid
        );
    }

    let stats = atlas.stats();
    assert_eq!(stats.entry_count, 176);
    assert_eq!(stats.scanned_pids, 10_000);
    assert_eq!(stats.zero_test_capable_count + stats.monotone_count, 176);
    assert!(stats.zero_test_capable_count > 0);
    assert_eq!(stats.distinct_strict_hashes, 176);
    assert!(stats.distinct_behavioral_hashes > 100);
}

#[test]
fn prime_atlas_binary_roundtrip_and_corruption_rejection() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let bytes1 = atlas.to_bytes();
    let bytes2 = atlas.to_bytes();
    assert_eq!(
        bytes1, bytes2,
        "BLNDPRAT serialization must be deterministic"
    );
    assert_eq!(&bytes1[0..8], PRIME_ATLAS_MAGIC);
    assert_eq!(
        u32::from_le_bytes(bytes1[8..12].try_into().unwrap()),
        PRIME_ATLAS_VERSION
    );

    let reloaded = PrimeAtlas::from_bytes(&bytes1).expect("valid roundtrip");
    assert_eq!(reloaded, atlas);
    assert_eq!(reloaded.stats(), atlas.stats());
    assert_eq!(reloaded.get_by_pid(1771), atlas.get_by_pid(1771));
    let p1771 = atlas.get_by_pid(1771).unwrap();
    assert!(!reloaded.find_by_probes(&p1771.io_probes).is_empty());

    // 1. Truncated header rejected.
    assert!(PrimeAtlas::from_bytes(&bytes1[..16]).is_err());

    // 2. Bad magic rejected.
    let mut bad_magic = bytes1.clone();
    bad_magic[0] ^= 0xFF;
    assert!(PrimeAtlas::from_bytes(&bad_magic).is_err());

    // 3. Unsupported version rejected.
    let mut bad_ver = bytes1.clone();
    bad_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
    assert!(PrimeAtlas::from_bytes(&bad_ver).is_err());

    // 4. Single bit flip in body rejected by integrity checksum.
    let mut flipped = bytes1.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x01;
    assert!(PrimeAtlas::from_bytes(&flipped).is_err());

    // 5. Trailing garbage byte rejected.
    let mut trailing = bytes1.clone();
    trailing.push(0x42);
    assert!(PrimeAtlas::from_bytes(&trailing).is_err());
}

#[test]
fn prime_inverse_single_prime_and_identity() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let mut pool = Pool::default();

    // Identity check.
    let id_pairs = vec![
        (vec![1, 2, 3], vec![1, 2, 3]),
        (vec![0, 5, 0], vec![0, 5, 0]),
    ];
    let id_res = inverse_search_primes(&atlas, &id_pairs, 2);
    assert!(id_res.found);
    assert_eq!(id_res.kind, "Identity");
    assert_eq!(id_res.pid, None);
    assert_eq!(id_res.verified_pairs, 2);

    // Direct O(1) canonical probe recovery for PID 1771 (width 3 resource loop).
    let probes_3 = prime_atlas_probes(3);
    let pairs_1771: Vec<(Vec<u64>, Vec<u64>)> = probes_3
        .iter()
        .map(|p| {
            (
                p.clone(),
                eval_pid_1step(&mut pool, &Nat::from_u64(1771), p),
            )
        })
        .collect();
    let res_1771 = inverse_search_primes(&atlas, &pairs_1771, 2);
    assert!(res_1771.found);
    assert_eq!(res_1771.kind, "SinglePrime");
    assert_eq!(res_1771.pid.as_deref(), Some("1771"));
    assert_eq!(res_1771.verified_pairs, 4);
    verify_synthesized_pid(res_1771.pid.as_deref().unwrap(), &pairs_1771);

    // Direct recovery on custom non-canonical probes for ZeroTestCapable PID 669 (width 2)
    // embedded with a passive trailing identity variable x2.
    let custom_669_pairs: Vec<(Vec<u64>, Vec<u64>)> =
        [vec![5, 0, 9], vec![5, 3, 4], vec![0, 7, 2], vec![8, 0, 1]]
            .into_iter()
            .map(|inp| {
                let mut out = eval_pid_1step(&mut pool, &Nat::from_u64(669), &inp[..2]);
                out.push(inp[2]);
                (inp, out)
            })
            .collect();
    let res_669 = inverse_search_primes(&atlas, &custom_669_pairs, 2);
    assert!(res_669.found);
    assert_eq!(res_669.kind, "SinglePrime");
    assert_eq!(res_669.pid.as_deref(), Some("669"));
    assert_eq!(res_669.verified_pairs, 4);
    verify_synthesized_pid(res_669.pid.as_deref().unwrap(), &custom_669_pairs);
}

#[test]
fn prime_inverse_tensor_product_recovery() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let mut pool = Pool::default();

    // Build genuine tensor product: PID 669 on {0, 1} (x) PID 2 on {2, 3}.
    // PID 669 = (0 [if 1>0] -> 0); (1 -> 0)
    // PID 2   = ((2, 3) -> 0)
    let tensor_nodes = vec![
        Node::Ordinary(Row::new(smallvec![0], smallvec![1], smallvec![])),
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![])),
        Node::Ordinary(Row::new(smallvec![2, 3], smallvec![], smallvec![])),
    ];
    let (true_pid, order) = encode(&tensor_nodes, &Limits::l0()).unwrap();
    assert_eq!(order, vec![0, 1, 2, 3]);
    assert!(
        atlas.get_by_pid(true_pid.to_u128().unwrap()).is_none(),
        "composite tensor product must not be in PrimeAtlas"
    );

    let inputs = [
        vec![4, 0, 5, 2],
        vec![4, 3, 2, 7],
        vec![7, 0, 9, 9],
        vec![6, 1, 0, 5],
        vec![3, 2, 8, 3],
    ];
    let pairs: Vec<(Vec<u64>, Vec<u64>)> = inputs
        .iter()
        .map(|x| (x.clone(), eval_pid_1step(&mut pool, &true_pid, x)))
        .collect();

    let res = inverse_search_primes(&atlas, &pairs, 1);
    assert!(res.found, "tensor product recovery failed: {res:?}");
    assert_eq!(res.kind, "TensorProduct");
    assert_eq!(res.factor_pids, vec!["669".to_string(), "2".to_string()]);
    assert_eq!(res.verified_pairs, pairs.len());
    let synth_pid = res.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_pid, &pairs);

    // Cross-check on unseen inputs to prove true generalization!
    let unseen = [vec![11, 0, 13, 4], vec![11, 5, 4, 13]];
    let synth_nat = Nat::from_decimal_str(synth_pid).unwrap();
    for u in &unseen {
        assert_eq!(
            eval_pid_1step(&mut pool, &synth_nat, u),
            eval_pid_1step(&mut pool, &true_pid, u)
        );
    }
}

#[test]
fn prime_inverse_composition_2_recovery() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let mut pool = Pool::default();

    // Case A: P2 o P1 on width 2: P1 = PID 2 ((0,1)->0), P2 = PID 775 ((0->0); (1->0))
    // Computes (a, b) -> (b - min(a, b), 0). Requires 3 ops -> NOT in [1..=10_000]!
    let comp_a_nodes = vec![
        Node::Ordinary(Row::new(smallvec![0, 1], smallvec![], smallvec![])),
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![])),
        Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0])),
    ];
    let (pid_a, order_a) = encode(&comp_a_nodes, &Limits::l0()).unwrap();
    assert_eq!(order_a, vec![0, 1]);
    assert!(atlas.get_by_pid(pid_a.to_u128().unwrap()).is_none());

    let inputs_a = [vec![2, 5], vec![7, 3], vec![4, 4], vec![0, 6], vec![9, 0]];
    let pairs_a: Vec<(Vec<u64>, Vec<u64>)> = inputs_a
        .iter()
        .map(|x| (x.clone(), eval_pid_1step(&mut pool, &pid_a, x)))
        .collect();
    let res_a = inverse_search_primes(&atlas, &pairs_a, 2);
    assert!(res_a.found, "Composition2 (w=2) failed: {res_a:?}");
    assert_eq!(res_a.kind, "Composition2");
    assert_eq!(res_a.factor_pids.len(), 2);
    assert_eq!(res_a.verified_pairs, pairs_a.len());
    verify_synthesized_pid(res_a.pid.as_deref().unwrap(), &pairs_a);

    // Case B: P2 o P1 on width 3: PID 1771 composed with itself (f^2 of PID 1771, 4 ops!).
    let ir_1771 = pool
        .analyze(&Nat::from_u64(1771), &Limits::l0(), None)
        .unwrap();
    let inputs_b = [
        vec![2, 3, 5],
        vec![7, 2, 4],
        vec![1, 6, 3],
        vec![0, 4, 2],
        vec![5, 0, 8],
    ];
    let pairs_b: Vec<(Vec<u64>, Vec<u64>)> = inputs_b
        .iter()
        .map(|x| {
            let nat_x: Vec<Nat> = x.iter().copied().map(Nat::from_u64).collect();
            let res2 = pool
                .evaluate(&ir_1771, &nat_x, &Nat::from_u64(2), None)
                .unwrap();
            let y: Vec<u64> = res2.values.iter().map(|v| v.to_u64().unwrap()).collect();
            (x.clone(), y)
        })
        .collect();

    let res_b = inverse_search_primes(&atlas, &pairs_b, 2);
    assert!(res_b.found, "Composition2 (PID 1771^2) failed: {res_b:?}");
    assert_eq!(res_b.kind, "Composition2");
    assert_eq!(
        res_b.factor_pids,
        vec!["1771".to_string(), "1771".to_string()]
    );
    assert_eq!(res_b.verified_pairs, pairs_b.len());
    let synth_b = res_b.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_b, &pairs_b);

    // Generalization check on unseen input.
    let unseen = vec![10, 3, 7];
    let synth_b_nat = Nat::from_decimal_str(synth_b).unwrap();
    let got_unseen = eval_pid_1step(&mut pool, &synth_b_nat, &unseen);
    let nat_u: Vec<Nat> = unseen.iter().copied().map(Nat::from_u64).collect();
    let exp_unseen: Vec<u64> = pool
        .evaluate(&ir_1771, &nat_u, &Nat::from_u64(2), None)
        .unwrap()
        .values
        .iter()
        .map(|v| v.to_u64().unwrap())
        .collect();
    assert_eq!(got_unseen, exp_unseen);
}

#[test]
fn prime_inverse_unsatisfiable_returns_not_found() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");

    // Violates TIPL conservation at zero: f(0, 0) must be (0, 0), never (1, 1).
    let impossible_zero = vec![(vec![0, 0], vec![1, 1]), (vec![2, 3], vec![3, 4])];
    let res1 = inverse_search_primes(&atlas, &impossible_zero, 2);
    assert!(!res1.found);
    assert_eq!(res1.pid, None);
    assert_eq!(res1.verified_pairs, 0);

    // Conflicting non-deterministic pairs.
    let conflicting = vec![(vec![2, 3], vec![1, 0]), (vec![2, 3], vec![0, 1])];
    let res2 = inverse_search_primes(&atlas, &conflicting, 2);
    assert!(!res2.found);
    assert_eq!(res2.pid, None);
    assert_eq!(res2.verified_pairs, 0);

    // Empty pairs.
    let res3 = inverse_search_primes(&atlas, &[], 2);
    assert!(!res3.found);
    assert_eq!(res3.pid, None);
}
