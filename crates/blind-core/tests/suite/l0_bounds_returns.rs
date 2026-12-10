use blind_bigint::{BitBudget, Nat};
use blind_core::d0::NatMatrix;
use blind_core::l0::{
    classify_bounds, eval_l0_collaborative, eval_l0_component, find_small_potential,
    first_zero_saturated, try_eval_finite_returns, try_eval_produced_reservoir,
    try_prove_never_after_horizon, try_shortcut_reservoir_step, BoundKind, FiniteSupplyProfile,
    PositiveFirClock,
};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn assert_eval_parity(
    ops: &[CompactOp],
    w: usize,
    init: &[u64],
    steps: u64,
    sv: Option<usize>,
    fast: &blind_core::EvalResult,
    ctx: &str,
) {
    let ir = region_from_flat_ops(ops.to_vec(), w);
    let lit = eval_region_literal(
        &ir,
        &nats(init),
        &Nat::from_u64(steps),
        sv,
        &BitBudget::unbounded(),
    )
    .unwrap();
    assert_eq!(fast.values, lit.values, "{ctx}: values mismatch");
    assert_eq!(fast.steps, lit.steps, "{ctx}: steps mismatch");
    assert_eq!(
        fast.terminated, lit.terminated,
        "{ctx}: terminated mismatch"
    );
    match (&fast.first_zero, &lit.first_zero) {
        (StopResult::Found(a), StopResult::Found(b)) => assert_eq!(a, b, "{ctx}: Found mismatch"),
        (StopResult::Never, StopResult::Never) => {}
        (StopResult::Never, StopResult::UpTo(_)) => {
            assert!(!lit.terminated, "{ctx}: false Never when lit terminated");
        }
        (StopResult::UpTo(a), StopResult::Never) => {
            assert_eq!(a, &Nat::from_u64(steps), "{ctx}: UpTo mismatch");
        }
        (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b, "{ctx}: UpTo mismatch"),
        (l, r) => panic!("{ctx}: StopResult mismatch fast={l:?} lit={r:?}"),
    }
}

#[test]
fn bounds_total_flow_core_bounded_and_negative_controls() {
    let bgt = BitBudget::default();
    let cb_ops = vec![op(&[0], &[], &[1, 2]), op(&[1, 2], &[], &[0])];
    assert!(find_small_potential(&cb_ops, 3, BoundKind::TotalFlow).is_none());
    let cert = classify_bounds(&cb_ops, 3).expect("CoreBounded should certify exchange");
    assert_eq!(cert.kind, BoundKind::CoreBounded);
    assert!(try_prove_never_after_horizon(
        &cb_ops,
        3,
        &nats(&[3, 1, 1]),
        0,
        &bgt
    ));
    assert!(!try_prove_never_after_horizon(
        &cb_ops,
        3,
        &nats(&[3, 1, 2]),
        1,
        &bgt
    ));

    // Pure TotalFlow example: delta(0, 1) -> 2, 2 -> 0, 3 -> 3 (unbounded exterior, TotalFlow on 0,1,2):
    let real_tf = vec![
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[0]),
        op(&[3], &[], &[3]),
    ];
    let tf = classify_bounds(&real_tf, 4).expect("real_tf should be TotalFlow");
    assert_eq!(tf.kind, BoundKind::TotalFlow);
    assert!(try_prove_never_after_horizon(
        &real_tf,
        4,
        &nats(&[5, 0, 0, 1]),
        0,
        &bgt
    ));
    // Negative control: sv=1 drains 5 -> 0 in 2 steps ([3,5,0,1] -> [3,2,0,1] -> [3,0,0,1]), so NOT Never!
    assert!(!try_prove_never_after_horizon(
        &real_tf,
        4,
        &nats(&[3, 5, 0, 1]),
        1,
        &bgt
    ));

    // Negative control: amplifying + non-draining delta has NO TotalFlow or CoreBounded potential (only Rate)
    let amp = vec![op(&[0], &[], &[0, 0]), op(&[0, 1], &[], &[0, 1])];
    assert!(find_small_potential(&amp, 2, BoundKind::TotalFlow).is_none());
    assert!(find_small_potential(&amp, 2, BoundKind::CoreBounded).is_none());
    assert_eq!(
        classify_bounds(&amp, 2).map(|c| c.kind),
        Some(BoundKind::Rate)
    );
    // All-4-kinds negative control: unbounded amplification into both delta variables has NO bound
    let amp_all = vec![
        op(&[0], &[], &[0, 0]),
        op(&[1], &[], &[1, 1]),
        op(&[0, 1], &[], &[0, 1]),
    ];
    assert!(classify_bounds(&amp_all, 2).is_none());
    let amp_drop = vec![
        op(&[0], &[], &[1]),
        op(&[1, 2], &[], &[0]),
        op(&[2], &[], &[2, 2]),
    ];
    assert!(!try_prove_never_after_horizon(
        &amp_drop,
        3,
        &nats(&[5, 0, 1]),
        0,
        &bgt
    ));

    // End-to-end eval_l0_collaborative TotalFlow Never vs Found vs UpTo negative control
    let r_nev = eval_l0_collaborative(
        &real_tf,
        4,
        &nats(&[7, 0, 3, 2]),
        &Nat::from_u64(10_000),
        Some(0),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(r_nev.first_zero, StopResult::Never);
    let r_up = eval_l0_collaborative(
        &real_tf,
        4,
        &nats(&[3, 7, 0, 2]),
        &Nat::from_u64(2),
        Some(1),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(r_up.first_zero, StopResult::UpTo(Nat::from_u64(2)));
    let r_hit = eval_l0_collaborative(
        &real_tf,
        4,
        &nats(&[3, 7, 0, 2]),
        &Nat::from_u64(10_000),
        Some(1),
        &bgt,
        true,
    )
    .unwrap();
    assert_eq!(r_hit.first_zero, StopResult::Found(Nat::from_u64(3)));
    assert_eval_parity(
        &real_tf,
        4,
        &[3, 7, 0, 2],
        100,
        Some(1),
        &r_hit,
        "total_flow_hit",
    );
}

#[test]
fn produced_reservoir_p_saturation_tight_budget_and_parity() {
    let pr_ops = vec![
        op(&[0], &[], &[1]),
        op(&[1, 2], &[], &[4]),
        op(&[3], &[], &[3, 2]),
        op(&[4], &[], &[4, 4]),
    ];
    let prof = FiniteSupplyProfile::analyze(&pr_ops, 5).expect("FiniteSupplyProfile must analyze");
    assert!(prof.in_cone[0] && prof.in_cone[1]);
    assert!(!prof.in_cone[3] && !prof.in_cone[4]);
    assert_eq!(prof.res_vars, vec![1]);

    let init = [3u64, 5, 10, 1, 1];
    let bgt_ub = BitBudget::unbounded();
    let res_par = try_eval_produced_reservoir(
        &pr_ops,
        5,
        &nats(&init),
        &Nat::from_u64(40),
        Some(1),
        &bgt_ub,
    )
    .unwrap()
    .expect("produced_reservoir should handle T=40");
    assert_eval_parity(
        &pr_ops,
        5,
        &init,
        40,
        Some(1),
        &res_par,
        "produced_reservoir_T40",
    );

    let tight = BitBudget {
        max_value_bits: Some(24),
        max_matrix_cells: 16 * 16,
        max_matrix_bits: 1024,
    };
    let big_init = [500u64, 500, 1, 1, 1];
    let res_norm = try_eval_produced_reservoir(
        &pr_ops,
        5,
        &nats(&big_init),
        &Nat::from_u64(100_000),
        Some(1),
        &tight,
    );
    assert!(
        matches!(res_norm, Err(EvalError::Budget(_))),
        "normal eval must hit tight budget on exploding ext: {res_norm:?}"
    );

    let fz_sat = first_zero_saturated(
        &pr_ops,
        5,
        &nats(&big_init),
        &Nat::from_u64(100_000),
        1,
        &tight,
    )
    .unwrap()
    .expect("first_zero_saturated must bypass exploding exterior via P-saturation");
    let lit_exact = eval_region_literal(
        &region_from_flat_ops(pr_ops, 5),
        &nats(&big_init),
        &Nat::from_u64(1000),
        Some(1),
        &bgt_ub,
    )
    .unwrap();
    assert_eq!(
        fz_sat, lit_exact.first_zero,
        "saturated stop step must match exact literal stop"
    );
}

#[test]
fn positive_fir_clock_h4_h8_and_algebraic_shortcuts() {
    // PositiveFirClock h=4 and h=8 direct differential parity vs matrix powering at T=100 and T=1_000_000
    for h in [4usize, 8] {
        // Companion/Fibonacci-style positive DAG: x_{i} -> x_{i+1}, plus x_0 -> sum/lag observer row
        // Build rank-1 positive DAG matrix A of size h+1: node 0..h-1 shifts up, node h receives x_0 + x_{h-1},
        //Wait: A = Q + v*l where Q is strictly nilpotent DAG (subdiagonal or superdiagonal) and v*l has rank 1!
        let n = h + 2;
        let mut data = vec![Nat::ZERO; n * n];
        // Chain 0 <- 1 <- ... <- h-1 (Q moves i+1 -> i), and row 0 gets l = [1, 1, ..., 1] from state:
        // Wait: state update x_{t+1} = M * x_t with observer obs = e_h:
        // Let M shift x[0..h-1] -> x[1..h]: M[i+1][i] = 1 for i < h-1; row 0 reads sum of [1..h]:
        for i in 0..(h - 1) {
            data[(i + 1) * n + i] = Nat::ONE;
        }
        // Rank-1 feedback into node 0 from nodes 0..h (Fibonacci order h): M[0][j] = 1
        data[..h].fill(Nat::ONE);
        // Extra DAG taps into observer h and h+1: M[h][h-1] = 1, M[h+1][h] = 2 (offset > 0!)
        data[h * n + (h - 1)] = Nat::ONE;
        data[(h + 1) * n + h] = Nat::from_u64(2);
        let mat = NatMatrix::from_dense(n, n, data);
        let mut obs = vec![Nat::ZERO; n];
        obs[h + 1] = Nat::ONE;

        let fir = PositiveFirClock::recognize(&mat, &obs, 4)
            .expect("PositiveFirClock must recognize rank-1 DAG");
        assert!(fir.alpha.len() >= 4);
        let mut x0 = vec![Nat::ZERO; n];
        x0[0] = Nat::from_u64(2);
        x0[1] = Nat::from_u64(1);

        let cap = Nat::from_u64(5_000_000);
        let mut cur = x0.clone();
        let mut lit_sum = Nat::ZERO;
        for t in 1..=100u64 {
            lit_sum = lit_sum.add_ref(&cur[h + 1]).min_ref(&cap).clone();
            cur = mat.mul_vec(&cur, &BitBudget::unbounded()).unwrap();
            if t == 15 || t == 100 {
                assert_eq!(
                    fir.debit(&x0, &Nat::from_u64(t), &cap),
                    lit_sum,
                    "FIR h={h} t={t} parity"
                );
            }
        }
        let fuel = Nat::from_u64(1_000_000);
        let k_hit = fir
            .first_crossing(&x0, &fuel, Some(&Nat::from_u64(1_000_000)))
            .expect("FIR crossing must resolve in O(h^2 log T)");
        assert!(fir.debit(&x0, &k_hit, &fuel) >= fuel);
        assert!(fir.debit(&x0, &k_hit.sub_u64_checked(1).unwrap(), &fuel) < fuel);

        // Also test at huge T=1_000_000 with huge fuel
        let big_fuel = Nat::from_u64(2)
            .pow_u64_budget(400, &BitBudget::unbounded())
            .unwrap();
        let big_k = fir
            .first_crossing(&x0, &big_fuel, Some(&Nat::from_u64(1_000_000)))
            .expect("FIR h={h} T=1e6 crossing");
        assert!(big_k <= Nat::from_u64(1_000_000));
        assert!(fir.debit(&x0, &big_k, &big_fuel) >= big_fuel);
    }

    // Reservoir shortcuts: geometric (b*M = 2*b), nilpotent ((M-I)^2 = 0), and FunctionalCrossing at width=20 (> 16)!
    let ub = BitBudget::unbounded();
    // 1. Geometric: x_0 -> 2*x_0, debit b = [1]
    let m_geo = NatMatrix::from_dense(1, 1, nats(&[2]));
    let geo_res = try_shortcut_reservoir_step(
        &m_geo,
        &[nats(&[1])],
        &nats(&[3]),
        &nats(&[1000]),
        &nats(&[1000]),
        &Nat::from_u64(1_000_000),
        None,
        &ub,
    )
    .unwrap()
    .expect("geometric shortcut");
    match geo_res {
        blind_core::l0::positive_fir::ReservoirShortcutOutcome::Jumped {
            steps, debits, ..
        } => {
            // sum_{i=0}^{k-1} 3*2^i = 3*(2^k - 1) <= 1000 => k=8 (765 <= 1000, k=9 gives 1533 > 1000)
            assert_eq!(steps, Nat::from_u64(8));
            assert_eq!(debits[0], Nat::from_u64(765));
        }
        _ => panic!("expected Jumped"),
    }

    // 2. Nilpotent / Newton: u0 -> u0 + u1, u1 -> u1 (debit row = [1, 0])
    let m_nil = NatMatrix::from_dense(2, 2, nats(&[1, 1, 0, 1]));
    let nil_res = try_shortcut_reservoir_step(
        &m_nil,
        &[nats(&[1, 0])],
        &nats(&[2, 3]),
        &nats(&[500]),
        &nats(&[500]),
        &Nat::from_u64(1_000_000),
        None,
        &ub,
    )
    .unwrap()
    .expect("nilpotent Newton shortcut");
    match nil_res {
        blind_core::l0::positive_fir::ReservoirShortcutOutcome::Jumped {
            steps, debits, ..
        } => {
            // sum_{i=0}^{k-1} (2 + 3i) = 2k + 3k(k-1)/2 <= 500: k=18 -> 36 + 459 = 495, k=19 -> 551 > 500
            assert_eq!(steps, Nat::from_u64(18));
            assert_eq!(debits[0], Nat::from_u64(495));
        }
        _ => panic!("expected Jumped"),
    }

    // 3. FunctionalCrossing with width = 20 (> 16 wall lifted!) directly and in eval_l0_component:
    let mut fdata = vec![Nat::ZERO; 20 * 20];
    for i in 0..19 {
        fdata[((i + 1) % 19) * 20 + i] = Nat::ONE; // 19-cycle!
    }
    fdata[19 * 20 + 19] = Nat::ONE;
    let mf = NatMatrix::from_dense(20, 20, fdata);
    let mut brow = vec![Nat::ZERO; 20];
    brow[0] = Nat::ONE;
    brow[5] = Nat::from_u64(2);
    let mut u20 = vec![Nat::ZERO; 20];
    u20[0] = Nat::from_u64(3);
    u20[5] = Nat::from_u64(4);
    let fc_res = try_shortcut_reservoir_step(
        &mf,
        &[brow],
        &u20,
        &[Nat::from_u64(10_000)],
        &[Nat::from_u64(10_000)],
        &Nat::from_u64(1_000_000),
        None,
        &ub,
    )
    .unwrap()
    .expect("width=20 (>16) FunctionalCrossing must lift width<=16 wall");
    match fc_res {
        blind_core::l0::positive_fir::ReservoirShortcutOutcome::Jumped {
            steps, debits, ..
        } => {
            assert!(steps > Nat::from_u64(500) && debits[0] <= Nat::from_u64(10_000));
        }
        _ => panic!("expected Jumped on functional cycle"),
    }

    let fir_comp = vec![
        op(&[0], &[], &[3, 4]),
        op(&[3], &[], &[0, 1]),
        op(&[4], &[], &[0, 0]),
        op(&[1, 2], &[], &[]),
    ];
    let r_fc = eval_l0_component(
        &fir_comp,
        5,
        &nats(&[1, 1, 50_000, 0, 0]),
        &Nat::from_u64(25),
        Some(2),
        &ub,
        true,
    )
    .unwrap();
    assert_eval_parity(
        &fir_comp,
        5,
        &[1, 1, 50_000, 0, 0],
        25,
        Some(2),
        &r_fc,
        "geo_reservoir_comp",
    );

    // Order-4 PositiveFir DAG reservoir in eval_l0_component at T=100 & T=1_000_000:
    let pf4_ops = vec![
        op(&[0], &[], &[1]),
        op(&[1], &[], &[2]),
        op(&[2], &[], &[3]),
        op(&[3], &[], &[0, 4]),
        op(&[4, 5], &[], &[]),
    ];
    let pf4_init = [1u64, 2, 1, 1, 0, 200];
    let r_pf4 = eval_l0_component(
        &pf4_ops,
        6,
        &nats(&pf4_init),
        &Nat::from_u64(100),
        Some(5),
        &ub,
        true,
    )
    .unwrap();
    assert_eval_parity(
        &pf4_ops,
        6,
        &pf4_init,
        100,
        Some(5),
        &r_pf4,
        "pos_fir_comp_h4_T100",
    );
    let r_pf4_big = eval_l0_component(
        &pf4_ops,
        6,
        &nats(&[1, 2, 1, 1, 0, 500_000]),
        &Nat::from_u64(1_000_000),
        Some(5),
        &ub,
        true,
    )
    .unwrap();
    assert!(matches!(r_pf4_big.first_zero, StopResult::Found(_)));

    // 20-var functional component (> 16 width!): cycle 1..18 + 18->1,0 + delta(0, 19)->[]
    let mut w20_ops = vec![op(&[0, 19], &[], &[])];
    for i in 1..18 {
        w20_ops.push(op(&[i], &[], &[i + 1]));
    }
    w20_ops.push(op(&[18], &[], &[1, 0]));
    let mut w20_init = vec![0u64; 20];
    w20_init[1] = 2;
    w20_init[7] = 3;
    w20_init[19] = 100;
    let r20 = eval_l0_component(
        &w20_ops,
        20,
        &nats(&w20_init),
        &Nat::from_u64(120),
        Some(19),
        &ub,
        true,
    )
    .unwrap();
    assert_eval_parity(
        &w20_ops,
        20,
        &w20_init,
        120,
        Some(19),
        &r20,
        "width20_functional_comp",
    );
    let r20_big = eval_l0_component(
        &w20_ops,
        20,
        &nats(&w20_init),
        &Nat::from_u64(1_000_000),
        Some(19),
        &ub,
        true,
    )
    .unwrap();
    assert!(matches!(r20_big.first_zero, StopResult::Found(_)));
}

#[test]
fn finite_returns_comparable_monomial_euclid_and_budget() {
    let ub = BitBudget::unbounded();

    // 1. Private-bank Comparable with lag >= 1:
    // delta(0, 1) -> 2, 2 -> 3, 3 -> 0, 4 -> 4 (self tick): bank (0, 1) has lag=2 feedback into 0 only!
    let lag_ops = vec![
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[3]),
        op(&[3], &[], &[0]),
        op(&[4], &[], &[4]),
    ];
    let init_lag = [20u64, 9, 2, 1, 1];
    for t in [5u64, 40, 150] {
        let res = try_eval_finite_returns(
            &lag_ops,
            5,
            &nats(&init_lag),
            &Nat::from_u64(t),
            Some(1),
            &ub,
        )
        .unwrap()
        .expect("Comparable lag=2 should match");
        assert_eval_parity(&lag_ops, 5, &init_lag, t, Some(1), &res, "comparable_lag2");
    }
    let big_lag = try_eval_finite_returns(
        &lag_ops,
        5,
        &nats(&[1_000_000, 900_000, 2, 1, 1]),
        &Nat::from_u64(10_000_000),
        Some(1),
        &ub,
    )
    .unwrap()
    .expect("Comparable lag=2 T=1e7");
    assert!(matches!(big_lag.first_zero, StopResult::Found(_)));

    // 2. Single-lag Monomial: coprime lags p=2, q=3 and non-coprime negative control!
    // Pipeline: delta(0, 1) -> 2; 2 -> 3; 3 -> 0 + 4; 4 -> 1 (bank=(0,1): 0 has lag 3, 1 has lag 4!)
    // Actually in reverse order of ops, let's place D0 before delta so lag offsets match cleanly:
    // Order: delta(0, 1) -> 2; 4 -> 1; 3 -> 0 + 4; 2 -> 3
    // Wait: trace 1 impulse at step 0 into v2: step1: 2->3; step2: 3->0,4 (0 arrives lag 2?); step3: 4->1 (1 arrives lag 3!)
    let mono_ops = vec![
        op(&[0, 1], &[], &[2]),
        op(&[4], &[], &[1]),
        op(&[3], &[], &[0, 4]),
        op(&[2], &[], &[3]),
    ];
    let init_m = [10u64, 7, 1, 2, 0];
    for t in 1..=60u64 {
        let res =
            try_eval_finite_returns(&mono_ops, 5, &nats(&init_m), &Nat::from_u64(t), None, &ub)
                .unwrap()
                .expect("Monomial (2,3) should solve");
        assert_eval_parity(
            &mono_ops,
            5,
            &init_m,
            t,
            None,
            &res,
            &format!("mono_2_3_t{t}"),
        );
    }
    let r_streak = try_eval_finite_returns(
        &mono_ops,
        5,
        &nats(&[20, 20, 5, 5, 5]),
        &Nat::from_u64(1_000_000),
        Some(0),
        &ub,
    )
    .unwrap()
    .expect("Monomial positive streak should prove Never");
    assert_eq!(r_streak.first_zero, StopResult::Never);
    let mono_grow = vec![
        op(&[0, 1], &[], &[2]),
        op(&[4], &[], &[1]),
        op(&[3], &[], &[0, 5]),
        op(&[5], &[], &[0, 4]),
        op(&[2], &[], &[3]),
    ];
    let r_grow = try_eval_finite_returns(
        &mono_grow,
        6,
        &nats(&[5, 4, 2, 1, 1, 0]),
        &Nat::from_u64(50),
        Some(0),
        &ub,
    )
    .unwrap()
    .expect("Monomial growing should prove Never");
    assert_eq!(r_grow.first_zero, StopResult::Never);
    assert_eval_parity(
        &mono_grow,
        6,
        &[5, 4, 2, 1, 1, 0],
        50,
        Some(0),
        &r_grow,
        "mono_grow",
    );

    // Non-coprime / late-zero control (p=2, q=4, g=2): parity-separated residue draining v5 at late step!
    let mono_nc = vec![
        op(&[0, 1], &[], &[2]),
        op(&[5], &[], &[1]),
        op(&[4], &[], &[5]),
        op(&[3], &[], &[0, 4]),
        op(&[2], &[], &[3]),
    ];
    let init_nc = [15u64, 20, 1, 0, 2, 0];
    for t in [20u64, 70] {
        let res =
            try_eval_finite_returns(&mono_nc, 6, &nats(&init_nc), &Nat::from_u64(t), None, &ub)
                .unwrap()
                .expect("Monomial non-coprime (2,4)");
        assert_eval_parity(
            &mono_nc,
            6,
            &init_nc,
            t,
            None,
            &res,
            &format!("mono_2_4_t{t}"),
        );
    }

    // 3. Euclid (M^h (M - I)^3 = 0): GCD subtraction loop [delta(0,1)->2, 0->1, 2->0]
    let euclid_ops = vec![
        op(&[0, 1], &[], &[2]),
        op(&[0], &[], &[1]),
        op(&[2], &[], &[0]),
    ];
    let e_init = [21u64, 34, 0, 1];
    for t in 1..=30u64 {
        let res = try_eval_finite_returns(
            &euclid_ops,
            4,
            &nats(&e_init),
            &Nat::from_u64(t),
            Some(1),
            &ub,
        )
        .unwrap()
        .expect("Euclid GCD loop must trigger");
        assert_eval_parity(
            &euclid_ops,
            4,
            &e_init,
            t,
            Some(1),
            &res,
            &format!("euclid_t{t}"),
        );
    }
    let e_q = try_eval_finite_returns(
        &euclid_ops,
        4,
        &nats(&[21, 340, 0, 1]),
        &Nat::from_u64(100),
        Some(1),
        &ub,
    )
    .unwrap()
    .expect("Euclid early qzero stop");
    assert_eval_parity(
        &euclid_ops,
        4,
        &[21, 340, 0, 1],
        100,
        Some(1),
        &e_q,
        "euclid_qzero",
    );
    let e_nev = try_eval_finite_returns(
        &euclid_ops,
        4,
        &nats(&e_init),
        &Nat::from_u64(100),
        Some(3),
        &ub,
    )
    .unwrap()
    .expect("Euclid fixed background Never");
    assert_eq!(e_nev.first_zero, StopResult::Never);
    let e_big = try_eval_finite_returns(
        &euclid_ops,
        4,
        &nats(&[1_000_003, 1_500_009, 0, 1]),
        &Nat::from_u64(1_000_000),
        Some(1),
        &ub,
    )
    .unwrap()
    .expect("Euclid huge T=1e6");
    assert!(matches!(e_big.first_zero, StopResult::Found(_)));

    // 4. Budget gating: check_matrix_dims rejects before constructing graphs!
    let tiny_bgt = BitBudget {
        max_value_bits: None,
        max_matrix_cells: 4, // 5x5 = 25 > 4
        max_matrix_bits: 1024,
    };
    let err = try_eval_finite_returns(
        &lag_ops,
        5,
        &nats(&init_lag),
        &Nat::from_u64(10),
        Some(1),
        &tiny_bgt,
    );
    assert!(
        matches!(err, Err(EvalError::Budget(_))),
        "must reject before matrix alloc: {err:?}"
    );
}

#[test]
fn finite_returns_comparable_positive_gap_accumulation_parity() {
    let ub = BitBudget::unbounded();
    // Exact pos_fir_h4 program (width = 16): (0,1)->(2,3); (2)->(4,8); upper/delayed->0; lower->1.
    let h = 4usize;
    let mut n = 4usize;
    let mut fir_ops = vec![op(&[0, 1], &[], &[2, 3])];
    let upper: Vec<usize> = (n..n + h).collect();
    n += h;
    let delayed: Vec<usize> = (n..n + h + 1).collect();
    n += h + 1;
    fir_ops.push(op(&[2], &[], &[upper[0] as u32, delayed[0] as u32]));
    let mut lower = vec![3usize];
    lower.extend(n..n + h - 1);
    n += h - 1;
    assert_eq!(n, 16);
    for (stages, target) in [(&upper, 0u32), (&delayed, 0u32), (&lower, 1u32)] {
        for j in (0..stages.len()).rev() {
            let dst = if j + 1 == stages.len() {
                target
            } else {
                stages[j + 1] as u32
            };
            fir_ops.push(op(&[stages[j] as u32], &[], &[dst]));
        }
    }

    let mut init_flip = vec![1u64; n];
    init_flip[0] = 2;
    init_flip[1] = 10031;
    for t in [48u64, 49, 50, 100] {
        let fr = try_eval_finite_returns(
            &fir_ops,
            n,
            &nats(&init_flip),
            &Nat::from_u64(t),
            Some(0),
            &ub,
        )
        .unwrap()
        .expect("pos_fir_h4 try_comp must handle flip");
        assert_eval_parity(
            &fir_ops,
            n,
            &init_flip,
            t,
            Some(0),
            &fr,
            &format!("pos_fir_h4_direct_t{t}"),
        );
        let col = eval_l0_collaborative(
            &fir_ops,
            n,
            &nats(&init_flip),
            &Nat::from_u64(t),
            Some(0),
            &ub,
            true,
        )
        .unwrap();
        assert_eval_parity(
            &fir_ops,
            n,
            &init_flip,
            t,
            Some(0),
            &col,
            &format!("pos_fir_h4_collab_t{t}"),
        );
        if t == 50 {
            assert_eq!(col.values[0], Nat::from_u64(7303));
        }
        if t == 100 {
            assert_eq!(col.values[0], Nat::from_u64(133_087));
        }
    }

    let mut init_pos = vec![1u64; n];
    init_pos[0] = 100;
    init_pos[1] = 10;
    for t in [30u64, 80] {
        let fr = try_eval_finite_returns(
            &fir_ops,
            n,
            &nats(&init_pos),
            &Nat::from_u64(t),
            Some(0),
            &ub,
        )
        .unwrap()
        .expect("pos_fir_h4 sgn>0");
        assert_eval_parity(
            &fir_ops,
            n,
            &init_pos,
            t,
            Some(0),
            &fr,
            &format!("pos_fir_h4_pos_t{t}"),
        );
    }

    // 2-bank comparable system: bank 0 starts in sgn > 0 while bank 1 starts in sgn < 0.
    let two_bank_ops = vec![
        op(&[0, 1], &[], &[4]),
        op(&[5], &[], &[0]),
        op(&[4], &[], &[0, 5]),
        op(&[2, 3], &[], &[6]),
        op(&[9], &[], &[2]),
        op(&[8], &[], &[3]),
        op(&[7], &[], &[2, 9]),
        op(&[6], &[], &[7, 8]),
    ];
    let two_init = [50u64, 2, 1, 40, 1, 1, 1, 1, 1, 1];
    for t in [10u64, 30, 80] {
        let fr = try_eval_finite_returns(
            &two_bank_ops,
            10,
            &nats(&two_init),
            &Nat::from_u64(t),
            Some(3),
            &ub,
        )
        .unwrap()
        .expect("2-bank mixed sign try_comp");
        assert_eval_parity(
            &two_bank_ops,
            10,
            &two_init,
            t,
            Some(3),
            &fr,
            &format!("two_bank_mixed_direct_t{t}"),
        );
        let col = eval_l0_collaborative(
            &two_bank_ops,
            10,
            &nats(&two_init),
            &Nat::from_u64(t),
            Some(3),
            &ub,
            true,
        )
        .unwrap();
        assert_eval_parity(
            &two_bank_ops,
            10,
            &two_init,
            t,
            Some(3),
            &col,
            &format!("two_bank_mixed_collab_t{t}"),
        );
    }
}
