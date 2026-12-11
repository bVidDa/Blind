use blind_bigint::{BitBudget, Nat};
use blind_codec::Limits;
use blind_core::d0::{
    behavioral_hash_d0, behavioral_hash_pure_d0_matrix, optimize_d0_ops_local, synthesize_matrix,
    synthesize_matrix_dag, verify_d0_realization, NatMatrix,
};
use blind_core::l0::{
    find_inductive_dominant_deltas, try_prove_never_octagon, verify_octagon_never_cert,
};
use blind_core::literal::eval_region_literal;
use blind_core::Pool;
use blind_ir::CompactOp;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn mat_u64(n: usize, vals: &[u64]) -> NatMatrix {
    NatMatrix::from_dense(n, n, vals.iter().copied().map(Nat::from_u64).collect())
}

#[test]
fn wave28_tropical_octagon_never_dominant_deltas_and_zero_false_never() {
    // 1. Coupled 2-delta core:
    // op0: ((0, 1) || 2)  -> d0 = min(x0, x1); x0 -= d0, x1 -= d0, x2 += d0
    // op1: ((2, 3) || 1)  -> d1 = min(x2, x3); x2 -= d1, x3 -= d1, x1 += d1
    // op2: ((3)    || 3)  -> x3 unchanged (or omitted)
    // Start with x0 = 10, x1 = 2, x2 = 0, x3 = 3:
    // Step 1: d0 = 2 => x0 = 8, x1 = 0, x2 = 2; d1 = 2 => x2 = 0, x3 = 1, x1 = 2!
    // Step 2: d0 = 2 => x0 = 6, x1 = 0, x2 = 2; d1 = 1 => x2 = 1, x3 = 0, x1 = 1!
    // Step 3: d0 = 1 => x0 = 5, x1 = 0, x2 = 2; d1 = 0 => x2 = 2, x3 = 0, x1 = 0!
    // Step 4+: x1 = 0, x3 = 0 => fixed point with x0 = 5 >= 1 forever!
    let ops_coupled = vec![op(&[0, 1], &[], &[2]), op(&[2, 3], &[], &[1])];
    let init_safe = nats(&[10, 2, 0, 3]);
    let cert = try_prove_never_octagon(&ops_coupled, 4, &init_safe, 0)
        .expect("octagon must prove Never for safe coupled 2-delta core");
    assert!(verify_octagon_never_cert(
        &ops_coupled,
        4,
        &init_safe,
        &cert
    ));

    // Reject malformed raw IR and truncated states before replaying a certificate.
    for bad in [
        op(&[0, 0], &[], &[]),
        op(&[4], &[], &[]),
        CompactOp {
            nsrc: 3,
            ..ops_coupled[0]
        },
    ] {
        assert!(try_prove_never_octagon(&[bad], 4, &init_safe, 0).is_none());
        assert!(!verify_octagon_never_cert(&[bad], 4, &init_safe, &cert));
        assert!(find_inductive_dominant_deltas(&[bad], 4, &init_safe).is_empty());
    }
    // A point outside i128 skips abstract transfer before the first literal replay.
    let huge = [Nat::from_u128(u128::MAX)];
    assert!(try_prove_never_octagon(&[op(&[1], &[], &[])], 1, &huge, 0).is_none());
    assert!(try_prove_never_octagon(&ops_coupled, 4, &[], 0).is_none());
    assert!(!verify_octagon_never_cert(&ops_coupled, 4, &[], &cert));

    // Tampering with certificate must fail independent verification!
    let mut bad_cert = cert.clone();
    bad_cert.stop_var = 1; // x1 DOES hit 0!
    assert!(!verify_octagon_never_cert(
        &ops_coupled,
        4,
        &init_safe,
        &bad_cert
    ));

    // Negative control: x0 = 3, x1 = 2, x2 = 0, x3 = 5 => x0 hits 0 at step 2!
    let init_hit = nats(&[3, 2, 0, 5]);
    assert!(try_prove_never_octagon(&ops_coupled, 4, &init_hit, 0).is_none());

    // 2. Inductive dominant delta:
    // ((0, 1) || 2), ((2) || 0, 1) -> preserves x0 - x1! If x1 <= x0 initially, x1 <= x0 forever!
    let ops_dom = vec![op(&[0, 1], &[], &[2]), op(&[2], &[], &[0, 1])];
    let init_dom = nats(&[9, 4, 0]);
    let doms = find_inductive_dominant_deltas(&ops_dom, 3, &init_dom);
    assert!(
        doms.iter()
            .any(|d| d.op_index == 0 && d.winner_var == 1 && d.loser_var == 0),
        "expected x1 <= x0 dominance, got {doms:?}"
    );
    let cert_dom = try_prove_never_octagon(&ops_dom, 3, &init_dom, 0)
        .expect("x0 >= 5 must be proven Never by octagon");
    assert!(verify_octagon_never_cert(&ops_dom, 3, &init_dom, &cert_dom));

    // 3. Differential zero-false-Never audit across 200 real L0 PIDs (small + 32b frontier)!
    let mut pool = Pool::default();
    let lim = Limits::l0();
    let bgt = BitBudget::default();
    let mut pids: Vec<u64> = (1..=150).collect();
    pids.extend_from_slice(&[
        656_899,
        971_935,
        4_293_970_196,
        4_293_994_640,
        4_294_002_703,
        4_294_007_819,
        4_294_007_923,
        4_294_008_247,
        4_294_020_596,
        4_294_033_807,
        4_294_039_027,
    ]);
    let mut proven = 0usize;
    for &pid in &pids {
        let ir = pool.analyze(&Nat::from_u64(pid), &lim, None).unwrap();
        let ops = ir.flat_ops().unwrap();
        let w = ir.width;
        let init: Vec<Nat> = (0..w).map(|i| Nat::from_u64(5 + 3 * (i as u64))).collect();
        for sv in 0..w {
            if let Some(c) = try_prove_never_octagon(ops, w, &init, sv) {
                proven += 1;
                assert!(verify_octagon_never_cert(ops, w, &init, &c));
                let lit =
                    eval_region_literal(&ir, &init, &Nat::from_u64(60), Some(sv), &bgt).unwrap();
                assert!(
                    !lit.terminated,
                    "FALSE Never from octagon on pid={pid} sv={sv} (hit at {:?})",
                    lit.first_zero
                );
            }
        }
    }
    assert!(proven >= 20, "expected >= 20 proven Nevers, got {proven}");
}

#[test]
fn wave28_synth_dag_pippenger_and_local_rewrites() {
    // 1. Shared-column binary dense 4x4 matrix (all rows share x0 + x1 + x2 + x3!):
    let all_ones_4 = mat_u64(4, &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]);
    let base4 = synthesize_matrix(&all_ones_4, None).unwrap();
    let dag4 = synthesize_matrix_dag(&all_ones_4, None).unwrap();
    assert!(verify_d0_realization(&dag4.ops, dag4.width, &all_ones_4));
    assert!(
        dag4.ops.len() <= base4.ops.len(),
        "DAG synthesis must never be worse than baseline: dag={} base={}",
        dag4.ops.len(),
        base4.ops.len()
    );

    // 2. Dense shared-subset 5x5 matrix where rows share pairs (x0+x1+x2) and (x2+x3+x4):
    let shared5 = mat_u64(
        5,
        &[
            1, 1, 1, 0, 0, //
            1, 1, 1, 1, 0, //
            1, 1, 1, 0, 1, //
            0, 0, 1, 1, 1, //
            0, 1, 1, 1, 1,
        ],
    );
    let base5 = synthesize_matrix(&shared5, None).unwrap();
    let dag5 = synthesize_matrix_dag(&shared5, None).unwrap();
    assert!(verify_d0_realization(&dag5.ops, dag5.width, &shared5));
    assert!(
        (dag5.ops.len(), dag5.auxiliaries, dag5.pid.bit_len())
            <= (base5.ops.len(), base5.auxiliaries, base5.pid.bit_len())
    );

    // 3. Matrix with small integer entries 2..=12 across 4x4:
    let small4 = mat_u64(
        4,
        &[
            3, 3, 2, 0, //
            3, 3, 2, 1, //
            6, 6, 4, 0, //
            1, 1, 2, 5,
        ],
    );
    let dag_s = synthesize_matrix_dag(&small4, None).unwrap();
    assert!(verify_d0_realization(&dag_s.ops, dag_s.width, &small4));

    // 4. Local rewrite saturation strips dead clears and fuses forwarding chains!
    let redundant = vec![
        op(&[0], &[], &[2]), // forward chain 0 -> 2 -> 1
        op(&[2], &[], &[1]),
        op(&[3], &[], &[]), // dead clear on zero aux 3 -> stripped
    ];
    let target2 = NatMatrix::from_d0_ops(&redundant, 4);
    let target_sub = mat_u64(
        2,
        &[
            target2.get(0, 0).to_u64().unwrap(),
            target2.get(0, 1).to_u64().unwrap(),
            target2.get(1, 0).to_u64().unwrap(),
            target2.get(1, 1).to_u64().unwrap(),
        ],
    );
    let (opt, opt_w) = optimize_d0_ops_local(&redundant, 2, 4);
    assert_eq!(opt.len(), 1, "expected 1 op after rewrite, got {opt:?}");
    assert_eq!(opt_w, 2);
    assert!(verify_d0_realization(&opt, opt_w, &target_sub));
}

#[test]
fn wave28_behavioral_bisimulation_collapses_hidden_auxiliaries() {
    // System A (width 2, 0 aux): Fibonacci matrix [[0, 1], [1, 1]] on observable ports [0, 1]
    let fib_a = mat_u64(2, &[0, 1, 1, 1]);
    let bh_a = behavioral_hash_pure_d0_matrix(&fib_a, &[0, 1]).unwrap();

    // System B (width 4, 2 hidden auxiliaries synthesized via D0 ops!)
    // Exact same observable Fibonacci evolution on [0, 1] when hidden aux start at 0!
    let syn = synthesize_matrix_dag(&fib_a, None).unwrap();
    assert!(syn.width >= 3, "Fibonacci 2x2 needs at least 1 aux in D0");
    let bh_b = behavioral_hash_d0(&syn.ops, syn.width, &[0, 1]).unwrap();
    assert_eq!(
        bh_a, bh_b,
        "hidden-auxiliary D0 realization of Fibonacci must share BehavioralHash with 2x2 matrix!"
    );

    // System C (width 5, extra dead & redundant aux copy): still identical on [0, 1]!
    let mut ops_c = syn.ops.clone();
    let extra = syn.width as u32;
    ops_c.push(op(&[extra], &[], &[extra])); // dead self-loop on hidden aux
    let bh_c = behavioral_hash_d0(&ops_c, syn.width + 1, &[0, 1]).unwrap();
    assert_eq!(bh_a, bh_c);

    // Negative control: different observable matrix [[1, 1], [1, 0]] (swapped) -> different hash!
    let fib_swap = mat_u64(2, &[1, 1, 1, 0]);
    let bh_swap = behavioral_hash_pure_d0_matrix(&fib_swap, &[0, 1]).unwrap();
    assert_ne!(bh_a, bh_swap);

    // GuardFlowD0 behavioral equivalence: dead auxiliary var 3 must NOT change BehavioralHash on [0, 1, 2]!
    let gf1 = vec![op(&[0], &[2], &[1])];
    let gf2 = vec![op(&[0], &[2], &[1]), op(&[3], &[2], &[3])];
    let bh_gf1 = behavioral_hash_d0(&gf1, 3, &[0, 1, 2]).unwrap();
    let bh_gf2 = behavioral_hash_d0(&gf2, 4, &[0, 1, 2]).unwrap();
    assert_eq!(bh_gf1, bh_gf2);

    // Negative control for GuardFlowD0: different target changes BehavioralHash!
    let gf3 = vec![op(&[1], &[2], &[0])];
    let bh_gf3 = behavioral_hash_d0(&gf3, 3, &[0, 1, 2]).unwrap();
    assert_ne!(bh_gf1, bh_gf3);
}
