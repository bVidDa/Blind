use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::Pool;
use blind_ir::past::{box_goe_permille, compute_backward_basin, is_conservative_ops};
use blind_ir::{lower_tree, CompactOp};
use blind_store::{inverse_search_primes, PrimeAtlas, PRIME_ATLAS_MAGIC, PRIME_ATLAS_VERSION};
use smallvec::SmallVec;

fn eval_pid_1step(pool: &mut Pool, pid: &Nat, input: &[u64]) -> Vec<u64> {
    let ir = pool.analyze(pid, &Limits::l0(), None).unwrap();
    let nat_in: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool.evaluate(&ir, &nat_in, &Nat::ONE, None).unwrap();
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn eval_pid_ksteps(pool: &mut Pool, pid: &Nat, input: &[u64], k: u64) -> Vec<u64> {
    let ir = pool.analyze(pid, &Limits::l0(), None).unwrap();
    let nat_in: Vec<Nat> = input.iter().copied().map(Nat::from_u64).collect();
    let res = pool
        .evaluate(&ir, &nat_in, &Nat::from_u64(k), None)
        .unwrap();
    res.values.iter().map(|v| v.to_u64().unwrap()).collect()
}

fn decode_ops_l0(pid: u128) -> (Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u128(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    (ir.flat_ops().unwrap().to_vec(), ir.width)
}

fn encode_ops_l0(ops: &[CompactOp]) -> Nat {
    let nodes: Vec<Node> = ops
        .iter()
        .map(|op| {
            Node::Ordinary(Row::new(
                SmallVec::from_slice(op.src_slice()),
                SmallVec::from_slice(op.guard_slice()),
                SmallVec::from_slice(op.target_slice()),
            ))
        })
        .collect();
    let (pid, order) = encode(&nodes, &Limits::l0()).unwrap();
    assert!(
        order.iter().enumerate().all(|(i, &v)| v as usize == i),
        "expected identity canonical order, got {order:?}"
    );
    pid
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

fn recompute_v2_checksum(bytes: &mut [u8]) {
    const FNV1A_64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut h = FNV1A_64_OFFSET;
    for &b in b"BLNDPRAT-CRC-V2"
        .iter()
        .chain(bytes[0..32].iter())
        .chain(bytes[40..].iter())
    {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV1A_64_PRIME);
    }
    let crc = h ^ (h >> 33);
    bytes[32..40].copy_from_slice(&crc.to_le_bytes());
}

#[test]
fn wave64_prime_atlas_v2_taxonomy_and_binary_roundtrip() {
    let t0 = Instant::now();
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let build_ms = t0.elapsed().as_millis();

    assert_eq!(atlas.len(), 176, "expected 176 L0 primes in 1..=10000");
    assert_eq!(PRIME_ATLAS_VERSION, 2);

    let stats = atlas.stats();
    eprintln!(
        "[wave64] PrimeAtlas v2 [1..=10000]: {} primes in {} ms | conservative={} dissipative={} mean_goe={}‰ saturated_basin={}",
        stats.entry_count,
        build_ms,
        stats.conservative_count,
        stats.dissipative_count,
        stats.mean_goe_permille,
        stats.saturated_basin_count,
    );

    // Exact cross-verification of EVERY entry's Past-Forest taxonomy against blind_ir::past.
    let mut sat_check = 0usize;
    let mut cons_check = 0usize;
    let mut goe_sum = 0u64;
    for entry in atlas.entries() {
        let (ops, width) = decode_ops_l0(entry.pid);
        let (expected_goe, expected_cons) = box_goe_permille(&ops, width, 3);
        assert_eq!(expected_cons, is_conservative_ops(&ops));
        assert_eq!(
            entry.is_conservative, expected_cons,
            "is_conservative mismatch for PID {}",
            entry.pid
        );
        assert_eq!(
            entry.goe_permille, expected_goe,
            "goe_permille mismatch for PID {}",
            entry.pid
        );
        assert!(entry.goe_permille <= 1_000);

        let basin = compute_backward_basin(&ops, width, 0, 4, 16);
        let expected_depth = basin.saturated.then_some(basin.layers as u16);
        assert_eq!(
            entry.finite_basin_depth, expected_depth,
            "finite_basin_depth mismatch for PID {}",
            entry.pid
        );

        if entry.is_conservative {
            cons_check += 1;
        }
        if entry.finite_basin_depth.is_some() {
            sat_check += 1;
        }
        goe_sum += u64::from(entry.goe_permille);
    }

    assert_eq!(stats.conservative_count, cons_check);
    assert_eq!(stats.dissipative_count, 176 - cons_check);
    assert_eq!(stats.conservative_count + stats.dissipative_count, 176);
    assert!(stats.conservative_count > 0);
    assert!(stats.dissipative_count > 0);
    assert_eq!(stats.saturated_basin_count, sat_check);
    assert!(stats.saturated_basin_count > 0);
    assert_eq!(stats.mean_goe_permille, (goe_sum / 176) as u32);
    assert!(
        stats.mean_goe_permille > 400,
        "expected mean_goe_permille > 400, got {}",
        stats.mean_goe_permille
    );

    // BLNDPRAT v2 deterministic roundtrip & strict corruption rejection.
    let bytes = atlas.to_bytes();
    assert_eq!(bytes, atlas.to_bytes());
    assert_eq!(&bytes[0..8], PRIME_ATLAS_MAGIC);
    assert_eq!(u32::from_le_bytes(bytes[8..12].try_into().unwrap()), 2);

    let reloaded = PrimeAtlas::from_bytes(&bytes).expect("BLNDPRAT v2 roundtrip");
    assert_eq!(reloaded, atlas);
    assert_eq!(reloaded.stats(), stats);

    // Reject v1 header.
    let mut v1_hdr = bytes.clone();
    v1_hdr[8..12].copy_from_slice(&1u32.to_le_bytes());
    recompute_v2_checksum(&mut v1_hdr);
    assert!(PrimeAtlas::from_bytes(&v1_hdr).is_err());

    // Reject forged goe_permille > 1000 (first entry layout: 40 hdr + 16 pid + 2 w + 2 ops + 8 sh + 8 bh + 1 ztc + 1 cons = offset 78).
    let mut bad_goe = bytes.clone();
    bad_goe[78..82].copy_from_slice(&1_001u32.to_le_bytes());
    recompute_v2_checksum(&mut bad_goe);
    assert!(PrimeAtlas::from_bytes(&bad_goe).is_err());

    // Reject forged invalid option tag for finite_basin_depth (offset 82).
    let mut bad_opt = bytes.clone();
    bad_opt[82] = 2;
    recompute_v2_checksum(&mut bad_opt);
    assert!(PrimeAtlas::from_bytes(&bad_opt).is_err());

    // Reject bit flip without checksum update.
    let mut flipped = bytes.clone();
    flipped[77] ^= 0x01;
    assert!(PrimeAtlas::from_bytes(&flipped).is_err());
}

#[test]
fn wave64_mitm_depth2_conservative_sink_and_50k_benchmark() {
    let atlas_10k = PrimeAtlas::build_range(1, 10_000, "l0");
    let mut pool = Pool::default();

    // Case 1 (Conservative outer prime P2): PID 1771 o PID 1771 (width 3, 4 ops).
    let p1771 = atlas_10k.get_by_pid(1771).expect("PID 1771 in atlas");
    assert!(
        p1771.is_conservative,
        "PID 1771 must be conservative for this test"
    );
    let inputs_cons = [
        vec![2, 3, 5],
        vec![7, 2, 4],
        vec![1, 6, 3],
        vec![0, 4, 2],
        vec![5, 0, 8],
    ];
    let pairs_cons: Vec<(Vec<u64>, Vec<u64>)> = inputs_cons
        .iter()
        .map(|x| {
            (
                x.clone(),
                eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), x, 2),
            )
        })
        .collect();

    let t_d2_cons = Instant::now();
    let res_cons = inverse_search_primes(&atlas_10k, &pairs_cons, 2);
    let d2_cons_us = t_d2_cons.elapsed().as_micros();
    assert!(
        res_cons.found,
        "Depth-2 conservative MITM failed: {res_cons:?}"
    );
    assert_eq!(res_cons.kind, "Composition2");
    assert_eq!(res_cons.factor_pids.len(), 2);
    assert_eq!(res_cons.verified_pairs, pairs_cons.len());
    let synth_cons = res_cons.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_cons, &pairs_cons);
    // Unseen generalization probe.
    let unseen_cons = vec![12, 5, 9];
    assert_eq!(
        eval_pid_1step(
            &mut pool,
            &Nat::from_decimal_str(synth_cons).unwrap(),
            &unseen_cons
        ),
        eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &unseen_cons, 2)
    );

    // Case 2 (Sink / dissipative outer prime P2): P2 = PID 669 (guarded sink on width 2),
    // composed after P1 = PID 1771 (width 3).
    let p669 = atlas_10k.get_by_pid(669).expect("PID 669 in atlas");
    assert!(
        !p669.is_conservative,
        "PID 669 must be dissipative (sink) for this test"
    );
    let (ops_1771, _) = decode_ops_l0(1771);
    let (ops_669, _) = decode_ops_l0(669);
    let mut sink_comp_ops = ops_1771.clone();
    sink_comp_ops.extend_from_slice(&ops_669);
    let true_sink_pid = encode_ops_l0(&sink_comp_ops);
    assert!(atlas_10k
        .get_by_pid(true_sink_pid.to_u128().unwrap_or(0))
        .is_none());

    let inputs_sink = [
        vec![4, 2, 7],
        vec![2, 5, 3],
        vec![8, 3, 1],
        vec![0, 6, 4],
        vec![5, 0, 9],
        vec![3, 3, 6],
    ];
    let pairs_sink: Vec<(Vec<u64>, Vec<u64>)> = inputs_sink
        .iter()
        .map(|x| (x.clone(), eval_pid_1step(&mut pool, &true_sink_pid, x)))
        .collect();

    let t_d2_sink = Instant::now();
    let res_sink = inverse_search_primes(&atlas_10k, &pairs_sink, 2);
    let d2_sink_us = t_d2_sink.elapsed().as_micros();
    assert!(res_sink.found, "Depth-2 sink MITM failed: {res_sink:?}");
    assert_eq!(res_sink.kind, "Composition2");
    assert_eq!(res_sink.factor_pids.len(), 2);
    assert_eq!(res_sink.verified_pairs, pairs_sink.len());
    let synth_sink = res_sink.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_sink, &pairs_sink);
    // Unseen generalization probes (covering both guard-fire and guard-skip branches).
    for unseen in [vec![11, 4, 2], vec![3, 9, 8], vec![7, 0, 5]] {
        assert_eq!(
            eval_pid_1step(
                &mut pool,
                &Nat::from_decimal_str(synth_sink).unwrap(),
                &unseen
            ),
            eval_pid_1step(&mut pool, &true_sink_pid, &unseen)
        );
    }

    // Benchmark Depth-2 MITM on the larger [1..=50_000] atlas!
    let t_build_50k = Instant::now();
    let atlas_50k = PrimeAtlas::build_range(1, 50_000, "l0");
    let build_50k_ms = t_build_50k.elapsed().as_millis();

    let t_50k_cons = Instant::now();
    let res_50k_cons = inverse_search_primes(&atlas_50k, &pairs_cons, 2);
    let d2_50k_cons_us = t_50k_cons.elapsed().as_micros();
    assert!(res_50k_cons.found);
    assert_eq!(res_50k_cons.kind, "Composition2");
    verify_synthesized_pid(res_50k_cons.pid.as_deref().unwrap(), &pairs_cons);

    let t_50k_sink = Instant::now();
    let res_50k_sink = inverse_search_primes(&atlas_50k, &pairs_sink, 2);
    let d2_50k_sink_us = t_50k_sink.elapsed().as_micros();
    assert!(res_50k_sink.found);
    assert_eq!(res_50k_sink.kind, "Composition2");
    verify_synthesized_pid(res_50k_sink.pid.as_deref().unwrap(), &pairs_sink);

    eprintln!(
        "[wave64] Depth-2 MITM: 10k cons={}us (checked={}), 10k sink={}us (checked={}) | 50k atlas ({} primes, build={}ms): cons={}us (checked={}), sink={}us (checked={})",
        d2_cons_us,
        res_cons.candidates_checked,
        d2_sink_us,
        res_sink.candidates_checked,
        atlas_50k.len(),
        build_50k_ms,
        d2_50k_cons_us,
        res_50k_cons.candidates_checked,
        d2_50k_sink_us,
        res_50k_sink.candidates_checked,
    );
}

#[test]
fn wave64_mitm_depth3_composition_recovery() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");
    let mut pool = Pool::default();

    // Case A: 3-step self-composition PID 1771^3 = 1771 o 1771 o 1771 (width 3, 6 ops, conservative outer).
    // PID 1771 is `x0 -> x1; (x1, x2) -> x0`. When x2 > 3*(x0 + x1), 3 steps subtract 3*(x0 + x1) from x2,
    // which is mathematically impossible in <= 2 steps of L0 primes in [1..=10000].
    let inputs_a = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 15],
        vec![2, 2, 18],
        vec![3, 1, 14],
        vec![2, 3, 12],
        vec![2, 3, 7],
        vec![5, 4, 7],
        vec![0, 4, 15],
    ];
    let pairs_a: Vec<(Vec<u64>, Vec<u64>)> = inputs_a
        .iter()
        .map(|x| {
            (
                x.clone(),
                eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), x, 3),
            )
        })
        .collect();

    // Must NOT be solved at max_compose_depth = 2 (genuinely needs depth 3!).
    let res_a_d2 = inverse_search_primes(&atlas, &pairs_a, 2);
    assert!(
        !res_a_d2.found,
        "1771^3 unexpectedly collapsed to depth <= 2: {res_a_d2:?}"
    );

    let t_a = Instant::now();
    let res_a = inverse_search_primes(&atlas, &pairs_a, 3);
    let d3_a_us = t_a.elapsed().as_micros();
    assert!(res_a.found, "Depth-3 MITM (1771^3) failed: {res_a:?}");
    assert_eq!(res_a.kind, "Composition3");
    assert_eq!(res_a.factor_pids.len(), 3);
    assert_eq!(res_a.verified_pairs, pairs_a.len());
    let synth_a = res_a.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_a, &pairs_a);

    // Unseen generalization probes for 1771^3 (both high-x2 and low-x2 regimes).
    let synth_a_nat = Nat::from_decimal_str(synth_a).unwrap();
    for unseen in [vec![2, 3, 25], vec![4, 1, 19], vec![6, 5, 10]] {
        assert_eq!(
            eval_pid_1step(&mut pool, &synth_a_nat, &unseen),
            eval_pid_ksteps(&mut pool, &Nat::from_u64(1771), &unseen, 3),
            "unseen generalization mismatch on 1771^3 for {unseen:?}"
        );
    }

    // Case B: Heterogeneous 3-step composition P3 o P2 o P1 with sink outer prime:
    // P1 = PID 1771, P2 = PID 1771, P3 = PID 669 (guarded sink on {0, 1}).
    let (ops_1771, _) = decode_ops_l0(1771);
    let (ops_669, _) = decode_ops_l0(669);
    let mut ops_b = Vec::with_capacity(ops_1771.len() * 2 + ops_669.len());
    ops_b.extend_from_slice(&ops_1771);
    ops_b.extend_from_slice(&ops_1771);
    ops_b.extend_from_slice(&ops_669);
    let true_pid_b = encode_ops_l0(&ops_b);

    let inputs_b = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![1, 2, 7],
        vec![2, 2, 5],
        vec![3, 1, 14],
        vec![1, 3, 6],
        vec![2, 3, 8],
        vec![4, 2, 9],
    ];
    let pairs_b: Vec<(Vec<u64>, Vec<u64>)> = inputs_b
        .iter()
        .map(|x| (x.clone(), eval_pid_1step(&mut pool, &true_pid_b, x)))
        .collect();

    let res_b_d2 = inverse_search_primes(&atlas, &pairs_b, 2);
    assert!(
        !res_b_d2.found,
        "669 o 1771 o 1771 unexpectedly collapsed to depth <= 2: {res_b_d2:?}"
    );

    let t_b = Instant::now();
    let res_b = inverse_search_primes(&atlas, &pairs_b, 3);
    let d3_b_us = t_b.elapsed().as_micros();
    assert!(
        res_b.found,
        "Depth-3 MITM (669 o 1771 o 1771) failed: {res_b:?}"
    );
    assert_eq!(res_b.kind, "Composition3");
    assert_eq!(res_b.factor_pids.len(), 3);
    assert_eq!(res_b.verified_pairs, pairs_b.len());
    let synth_b = res_b.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_b, &pairs_b);

    // Unseen generalization probes for 669 o 1771 o 1771.
    let synth_b_nat = Nat::from_decimal_str(synth_b).unwrap();
    for unseen in [vec![2, 3, 20], vec![4, 2, 7], vec![3, 5, 11]] {
        assert_eq!(
            eval_pid_1step(&mut pool, &synth_b_nat, &unseen),
            eval_pid_1step(&mut pool, &true_pid_b, &unseen),
            "unseen generalization mismatch on 669 o 1771 o 1771 for {unseen:?}"
        );
    }

    // Case C: Heterogeneous 3-step composition with conservative outer prime P3 = 1771:
    // P1 = PID 1771, P2 = PID 669, P3 = PID 1771.
    // Includes both c < x0+x1 (so step 1 leaves x1 > 0 and 669 fires!) and c >= x0+x1 (669 skipped,
    // both 1771s fire!).
    let mut ops_c = Vec::with_capacity(ops_1771.len() * 2 + ops_669.len());
    ops_c.extend_from_slice(&ops_1771);
    ops_c.extend_from_slice(&ops_669);
    ops_c.extend_from_slice(&ops_1771);
    let true_pid_c = encode_ops_l0(&ops_c);

    let inputs_c = [
        vec![1, 1, 10],
        vec![2, 1, 12],
        vec![2, 3, 7],
        vec![5, 4, 7],
        vec![6, 3, 4],
        vec![3, 1, 14],
        vec![1, 3, 6],
        vec![4, 2, 9],
    ];
    let pairs_c: Vec<(Vec<u64>, Vec<u64>)> = inputs_c
        .iter()
        .map(|x| (x.clone(), eval_pid_1step(&mut pool, &true_pid_c, x)))
        .collect();

    let res_c_d2 = inverse_search_primes(&atlas, &pairs_c, 2);
    assert!(
        !res_c_d2.found,
        "1771 o 669 o 1771 unexpectedly collapsed to depth <= 2: {res_c_d2:?}"
    );

    let t_c = Instant::now();
    let res_c = inverse_search_primes(&atlas, &pairs_c, 3);
    let d3_c_us = t_c.elapsed().as_micros();
    assert!(
        res_c.found,
        "Depth-3 MITM (1771 o 669 o 1771) failed: {res_c:?}"
    );
    assert_eq!(res_c.kind, "Composition3");
    assert_eq!(res_c.factor_pids.len(), 3);
    assert_eq!(res_c.verified_pairs, pairs_c.len());
    let synth_c = res_c.pid.as_deref().unwrap();
    verify_synthesized_pid(synth_c, &pairs_c);

    let synth_c_nat = Nat::from_decimal_str(synth_c).unwrap();
    for unseen in [vec![2, 3, 20], vec![4, 2, 7], vec![3, 5, 11]] {
        assert_eq!(
            eval_pid_1step(&mut pool, &synth_c_nat, &unseen),
            eval_pid_1step(&mut pool, &true_pid_c, &unseen),
            "unseen generalization mismatch on 1771 o 669 o 1771 for {unseen:?}"
        );
    }

    eprintln!(
        "[wave64] Depth-3 MITM: 1771^3={}us (factors={:?}, checked={}) | 669o1771^2={}us (factors={:?}, checked={}) | 1771o669o1771={}us (factors={:?}, checked={})",
        d3_a_us,
        res_a.factor_pids,
        res_a.candidates_checked,
        d3_b_us,
        res_b.factor_pids,
        res_b.candidates_checked,
        d3_c_us,
        res_c.factor_pids,
        res_c.candidates_checked,
    );
}

#[test]
fn wave64_mitm_unsatisfiable_negative_controls_depth2_and_depth3() {
    let atlas = PrimeAtlas::build_range(1, 10_000, "l0");

    // 1. Violates TIPL zero fixed point: f(0, 0, 0) must be (0, 0, 0).
    let zero_viol = vec![
        (vec![0, 0, 0], vec![1, 0, 0]),
        (vec![2, 3, 4], vec![3, 2, 4]),
    ];
    for depth in [2, 3] {
        let res = inverse_search_primes(&atlas, &zero_viol, depth);
        assert!(!res.found, "depth={depth} must reject zero-violation");
        assert_eq!(res.pid, None);
        assert_eq!(res.verified_pairs, 0);
    }

    // 2. Non-deterministic conflicting pairs.
    let conflicting = vec![
        (vec![3, 5, 2], vec![1, 2, 7]),
        (vec![3, 5, 2], vec![7, 2, 1]),
    ];
    for depth in [2, 3] {
        let res = inverse_search_primes(&atlas, &conflicting, depth);
        assert!(!res.found, "depth={depth} must reject conflicting pairs");
        assert_eq!(res.pid, None);
        assert_eq!(res.verified_pairs, 0);
    }

    // 3. Impossible unbounded mass amplification (TIPL ops at most double per op, never 1000x in <=3 steps).
    let impossible_growth = vec![
        (vec![1, 1, 1], vec![999, 888, 777]),
        (vec![2, 3, 4], vec![555, 444, 333]),
    ];
    for depth in [2, 3] {
        let t0 = Instant::now();
        let res = inverse_search_primes(&atlas, &impossible_growth, depth);
        let us = t0.elapsed().as_micros();
        assert!(
            !res.found,
            "depth={depth} must reject impossible growth: {res:?}"
        );
        assert_eq!(res.pid, None);
        assert_eq!(res.verified_pairs, 0);
        eprintln!(
            "[wave64] Negative control depth={depth}: {us}us (checked={})",
            res.candidates_checked
        );
    }
}
