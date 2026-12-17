use std::time::Instant;

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::d0::NatMatrix;
use blind_core::l0::algebraic_ring::{
    positive_deg2_first_sum_ge, positive_deg2_sum_capped, QuadElem, QuadRing, ScaledQuadRecurrence,
};
use blind_core::l0::PositiveFirClock;
use blind_core::{Pool, PoolConfig, StopResult};

fn si(v: i64) -> SignedInt {
    SignedInt::from_i64(v)
}

fn nat(v: u64) -> Nat {
    Nat::from_u64(v)
}

fn literal_rec(p: i64, q: i64, a0: i64, a1: i64, n: usize) -> SignedInt {
    if n == 0 {
        return si(a0);
    }
    if n == 1 {
        return si(a1);
    }
    let (ps, qs) = (si(p), si(q));
    let (mut x0, mut x1) = (si(a0), si(a1));
    for _ in 2..=n {
        let x2 = ps.mul_ref(&x1).sub_ref(&qs.mul_ref(&x0));
        (x0, x1) = (x1, x2);
    }
    x1
}

#[test]
fn wave26_quad_ring_powering_recurrences_and_scaled_parity() {
    let ub = BitBudget::unbounded();
    // Fibonacci (p=1, q=-1), Pell (p=2, q=-1), Lucas (p=1, q=-1, seeds 2,1),
    // negative-q (p=3, q=-2), positive-q (p=3, q=2 and p=5, q=6), repeated root (p=2, q=1; p=4, q=4),
    // and complex roots (p=1, q=2).
    let cases = [
        (1i64, -1i64, 0i64, 1i64),
        (2, -1, 0, 1),
        (1, -1, 2, 1),
        (3, -2, 1, 4),
        (1, -5, 2, 3),
        (3, 2, 1, 3),
        (5, 6, 4, 7),
        (2, 1, 5, 12),
        (4, 4, 1, 5),
        (1, 2, 3, -1),
    ];
    for &(p, q, a0, a1) in &cases {
        let ring = QuadRing::from_i64(p, q);
        let mut lit_sum = SignedInt::ZERO;
        for n in 0usize..=40 {
            let expected = literal_rec(p, q, a0, a1, n);
            let got = ring
                .eval_recurrence(&si(a0), &si(a1), &nat(n as u64), &ub)
                .unwrap();
            assert_eq!(got, expected, "rec mismatch p={p} q={q} n={n}");
            let got_sum = ring
                .eval_sum(&si(a0), &si(a1), &nat(n as u64), &ub)
                .unwrap();
            assert_eq!(got_sum, lit_sum, "sum mismatch p={p} q={q} n={n}");
            lit_sum = lit_sum.add_ref(&expected);
        }
        // General (a + b*z)^T binary powering vs iterative multiplication.
        let base = QuadElem::from_i64(3, -2);
        let mut iter = QuadElem::ONE;
        for e in 0u64..=20 {
            let pow = ring.pow_budget(&base, &nat(e), &ub).unwrap();
            assert_eq!(pow, iter, "pow mismatch p={p} q={q} e={e}");
            iter = ring.mul_budget(&iter, &base, &ub).unwrap();
        }
    }

    // Cross-check Fibonacci & Pell against 2x2 NatMatrix powering at n=200.
    for &(p, neg_q) in &[(1u64, 1u64), (2, 1), (3, 2)] {
        let m = NatMatrix::from_dense(2, 2, vec![nat(0), nat(1), nat(neg_q), nat(p)]);
        let v200 = m.apply_power(&[nat(0), nat(1)], &nat(200), &ub).unwrap();
        let ring = QuadRing::from_i64(p as i64, -(neg_q as i64));
        let r200 = ring
            .eval_recurrence(&si(0), &si(1), &nat(200), &ub)
            .unwrap()
            .to_nat()
            .unwrap();
        assert_eq!(r200, v200[0]);
    }

    // Tight BitBudget enforcement before overflowing allocation.
    let tight = BitBudget {
        max_value_bits: Some(64),
        ..BitBudget::default()
    };
    let fib = QuadRing::from_i64(1, -1);
    assert!(fib.pow_z_budget(&nat(1 << 20), &tight).is_err());

    // Exact evaluation at T = 2^96 for linear repeated root (p=2, q=1: a_n = 7 + 5*n).
    let t2p96 = Nat::from_u64(2).pow_u64_budget(96, &ub).unwrap();
    let lin = QuadRing::from_i64(2, 1);
    let lin_val = lin.eval_recurrence(&si(7), &si(12), &t2p96, &ub).unwrap();
    let expected_lin = si(7).add_ref(&si(5).mul_ref(&SignedInt::from_nat(&t2p96)));
    assert_eq!(lin_val, expected_lin);

    // Non-monic scaled recurrences: 2*a_{n+2} = 5*a_{n+1} - 2*a_n with (1, 2) => a_n = 2^n.
    let scaled_pow2 = ScaledQuadRecurrence::new(nat(2), si(5), si(2), si(1), si(2));
    for n in 0u64..=30 {
        let got = scaled_pow2.eval_exact_int(&nat(n), &ub).unwrap().unwrap();
        let exp = SignedInt::from_nat(&nat(2).pow_u64_budget(n, &ub).unwrap());
        assert_eq!(got, exp);
    }
    // Non-integer rational case: 2*a_{n+2} = 5*a_{n+1} - 2*a_n with (1, 1) => a_2 = 3/2.
    let scaled_rat = ScaledQuadRecurrence::new(nat(2), si(5), si(2), si(1), si(1));
    let (num, den) = scaled_rat.eval_rational(&nat(2), &ub).unwrap();
    assert_eq!(
        num.mul_ref(&si(2)),
        si(3).mul_ref(&SignedInt::from_nat(&den))
    );
    assert_eq!(scaled_rat.eval_exact_int(&nat(2), &ub).unwrap(), None);
}

#[test]
fn wave26_quad_ring_thresholds_first_zero_and_zero_false_never() {
    let ub = BitBudget::unbounded();
    let cases = [
        // Positive FIR (monotone)
        (1i64, -1i64, 1i64, 1i64),
        (2, -1, 1, 2),
        (1, -2, 3, 1),
        // Positive q, alpha > 0, initially dipping then rising (a_n = 2^n + 30*1^n vs 3^n - 5*2^n)
        (3, 2, 31, 32),
        (5, 6, 10, 19),
        // Positive q, alpha < 0 (crosses zero cleanly on both parities)
        (3, 2, 100, 99),
        (5, 6, 100, 199),
        (5, 6, 10, 18),
        // Negative q, alpha < 0 (oscillating sign parity crossings)
        (1, -2, 10, -1),
        (2, -3, 100, 95),
        // Repeated root
        (2, 1, 20, 17),
        (2, 1, 20, 16),
        (4, 4, 10, 15),
        (4, 4, 10, 20),
        // Degenerate q == 0
        (3, 0, 5, 2),
        (-2, 0, 5, 2),
        // Complex oscillatory roots (MUST NEVER return false Never!)
        (1, 1, 1, 1),
        (1, 2, 5, 3),
    ];

    for &(p, q, a0, a1) in &cases {
        let ring = QuadRing::from_i64(p, q);
        let seq: Vec<SignedInt> = (0..=80).map(|n| literal_rec(p, q, a0, a1, n)).collect();
        for lim in [0usize, 1, 5, 20, 60] {
            let lim_nat = nat(lim as u64);
            let lit_le = (0..=lim).find(|&n| !seq[n].is_positive());
            let got_le = ring.first_le_zero(&si(a0), &si(a1), &lim_nat, &ub).unwrap();
            match (lit_le, &got_le) {
                (Some(n), StopResult::Found(k)) => assert_eq!(
                    *k,
                    nat(n as u64),
                    "le mismatch p={p} q={q} a=({a0},{a1}) lim={lim}"
                ),
                (None, StopResult::UpTo(_)) => {}
                (None, StopResult::Never) => {
                    assert!(
                        seq.iter().all(SignedInt::is_positive),
                        "FALSE Never (le_zero) p={p} q={q} a=({a0},{a1})"
                    );
                }
                other => panic!("unexpected le_zero {other:?} p={p} q={q} a=({a0},{a1}) lim={lim}"),
            }
            let lit_eq = (0..=lim).find(|&n| seq[n].is_zero());
            let got_eq = ring.first_eq_zero(&si(a0), &si(a1), &lim_nat, &ub).unwrap();
            match (lit_eq, &got_eq) {
                (Some(n), StopResult::Found(k)) => assert_eq!(
                    *k,
                    nat(n as u64),
                    "eq mismatch p={p} q={q} a=({a0},{a1}) lim={lim}"
                ),
                (None, StopResult::UpTo(_)) => {}
                (None, StopResult::Never) => {
                    assert!(
                        seq.iter().all(|v| !v.is_zero()),
                        "FALSE Never (eq_zero) p={p} q={q} a=({a0},{a1})"
                    );
                }
                other => panic!("unexpected eq_zero {other:?} p={p} q={q} a=({a0},{a1}) lim={lim}"),
            }
        }
        // Threshold first_ge checks for monotone families.
        if (p >= 1 && q <= 0 && a0 >= 0 && a1 >= 0)
            || (q > 0
                && ring.has_dominant_root_gt_one()
                && ring.dominant_coeff_sign(&si(a0), &si(a1)) == Some(1))
        {
            for &tau in &[1i64, 5, 50, 1000, 100_000] {
                let lit_ge = (0..=40).find(|&n| seq[n] >= si(tau));
                let got_ge = ring
                    .first_ge(&si(a0), &si(a1), &si(tau), Some(&nat(40)), &ub)
                    .unwrap();
                assert_eq!(
                    got_ge,
                    lit_ge.map(|n| nat(n as u64)),
                    "first_ge mismatch p={p} q={q} a=({a0},{a1}) tau={tau}"
                );
            }
        }
    }

    // Complex root p=1, q=1: a_0=1, a_1=1 => 1, 1, 0, -1, -1, 0... NEVER false Never at lim=1!
    let osc = QuadRing::from_i64(1, 1);
    assert_eq!(
        osc.first_eq_zero(&si(1), &si(1), &nat(1), &ub).unwrap(),
        StopResult::UpTo(nat(1))
    );
    assert_eq!(
        osc.first_eq_zero(&si(1), &si(1), &nat(10), &ub).unwrap(),
        StopResult::Found(nat(2))
    );

    // Huge linear crossing at n = 10^15 in O(1) without stepping.
    let lin = QuadRing::from_i64(2, 1);
    let big_n = 1_000_000_000_000_000i64;
    assert_eq!(
        lin.first_eq_zero(&si(big_n), &si(big_n - 1), &nat(2_000_000_000_000_000), &ub)
            .unwrap(),
        StopResult::Found(nat(big_n as u64))
    );

    // Positive degree-2 FIR capped sum & ladder descent parity (including > u64::MAX and T=2^96).
    let (a1, a2, s0, s1) = (nat(1), nat(1), nat(1), nat(1)); // Fibonacci 1, 1, 2, 3, 5, 8...
    let mut fibs = vec![nat(1), nat(1)];
    for _ in 2..40 {
        let len = fibs.len();
        fibs.push(fibs[len - 1].add_ref(&fibs[len - 2]));
    }
    let mut pref = Nat::ZERO;
    for (k, f) in fibs.iter().enumerate() {
        pref = pref.add_ref(f);
        let count = nat((k + 1) as u64);
        let cap = pref.add_u64(10);
        assert_eq!(
            positive_deg2_sum_capped(&a1, &a2, &s0, &s1, &count, &cap),
            pref
        );
        assert_eq!(
            positive_deg2_first_sum_ge(&a1, &a2, &s0, &s1, &pref, None),
            Some(count.clone())
        );
        assert_eq!(
            positive_deg2_first_sum_ge(&a1, &a2, &s0, &s1, &pref, Some(&count)),
            Some(count.clone())
        );
        if k > 0 {
            assert_eq!(
                positive_deg2_first_sum_ge(&a1, &a2, &s0, &s1, &pref, Some(&nat(k as u64))),
                None
            );
        }
    }
    let t2p96 = nat(2).pow_u64_budget(96, &ub).unwrap();
    let big_fuel = nat(2).pow_u64_budget(100, &ub).unwrap();
    let k_big = positive_deg2_first_sum_ge(&a1, &a2, &s0, &s1, &big_fuel, Some(&t2p96))
        .expect("Fibonacci crosses 2^100 well before 2^96");
    let sum_at_k = positive_deg2_sum_capped(&a1, &a2, &s0, &s1, &k_big, &big_fuel.add_u64(1));
    let sum_before = positive_deg2_sum_capped(
        &a1,
        &a2,
        &s0,
        &s1,
        &k_big.sub_u64_checked(1).unwrap(),
        &big_fuel.add_u64(1),
    );
    assert!(sum_at_k >= big_fuel && sum_before < big_fuel);
}

#[test]
fn wave26_positive_fir_clock_ladder_t2p96_and_pos_fir_h4_t100_under_25us() {
    let ub = BitBudget::unbounded();
    // 1. Degree-2 PositiveFirClock (Fibonacci companion) + T = 2^96 capped debit & first_crossing.
    let fib_mat = NatMatrix::from_dense(2, 2, vec![nat(0), nat(1), nat(1), nat(1)]);
    let fib_clock = PositiveFirClock::recognize(&fib_mat, &[nat(1), nat(0)], 2).unwrap();
    assert_eq!(fib_clock.alpha, vec![nat(1), nat(1)]);
    assert!(fib_clock.precompiled_levels() >= 4);
    let t2p96 = nat(2).pow_u64_budget(96, &ub).unwrap();
    let big_cap = nat(2).pow_u64_budget(80, &ub).unwrap();
    let k_fib = fib_clock
        .first_crossing(&[nat(1), nat(1)], &big_cap, Some(&t2p96))
        .unwrap();
    assert!(fib_clock.debit(&[nat(1), nat(1)], &k_fib, &big_cap) >= big_cap);
    assert!(
        fib_clock.debit(
            &[nat(1), nat(1)],
            &k_fib.sub_u64_checked(1).unwrap(),
            &big_cap
        ) < big_cap
    );

    // 2. Period-4 constant-rate PositiveFirClock at T = 2^96 (exact debit without saturation!).
    // y_{t+4} = y_t (cycle 0<-1<-2<-3<-0): every 4 steps adds s0+s1+s2+s3.
    let cyc4 = NatMatrix::from_dense(
        4,
        4,
        vec![
            nat(0),
            nat(1),
            nat(0),
            nat(0),
            nat(0),
            nat(0),
            nat(1),
            nat(0),
            nat(0),
            nat(0),
            nat(0),
            nat(1),
            nat(1),
            nat(0),
            nat(0),
            nat(0),
        ],
    );
    let cyc_clock =
        PositiveFirClock::recognize(&cyc4, &[nat(1), nat(0), nat(0), nat(0)], 4).unwrap();
    assert_eq!(cyc_clock.alpha, vec![nat(0), nat(0), nat(0), nat(1)]);
    let huge_cap = nat(2).pow_u64_budget(120, &ub).unwrap();
    let cyc_vals = [nat(1), nat(2), nat(3), nat(4)]; // sum per 4 steps = 10
    let deb_2p96 = cyc_clock.debit(&cyc_vals, &t2p96, &huge_cap);
    // 2^96 / 4 = 2^94 full cycles => exact sum = 10 * 2^94.
    let exp_2p96 = nat(10).mul_ref(&nat(2).pow_u64_budget(94, &ub).unwrap());
    assert_eq!(deb_2p96, exp_2p96);
    assert_eq!(
        cyc_clock.first_crossing(&cyc_vals, &exp_2p96, Some(&t2p96)),
        Some(t2p96.clone())
    );

    // 3. Exact pos_fir_h4_T100 benchmark matching benchmarks/compare_a3.py: must be < 25 us warm!
    let mk = |s: &[u32], t: &[u32]| Node::Ordinary(Row::new(s, &[][..], t));
    let h = 4usize;
    let mut n = 4usize;
    let mut nodes: Vec<Node> = vec![mk(&[0, 1], &[2, 3])];
    let upper: Vec<usize> = (n..n + h).collect();
    n += h;
    let delayed: Vec<usize> = (n..n + h + 1).collect();
    n += h + 1;
    nodes.push(mk(&[2], &[upper[0] as u32, delayed[0] as u32]));
    let mut lower = vec![3usize];
    lower.extend(n..n + h - 1);
    n += h - 1;
    for (stages, target) in [(&upper, 0u32), (&delayed, 0u32), (&lower, 1u32)] {
        for j in (0..stages.len()).rev() {
            let dst = if j + 1 == stages.len() {
                target
            } else {
                stages[j + 1] as u32
            };
            nodes.push(mk(&[stages[j] as u32], &[dst]));
        }
    }
    let lim = Limits {
        max_depth: Some(0),
        ..Limits::default()
    };
    let (pid, names) = encode(&nodes, &lim).unwrap();
    let mut init_raw = vec![1u64; n];
    init_raw[0] = 2;
    init_raw[1] = 10031;
    let init: Vec<Nat> = names
        .iter()
        .map(|&orig| nat(init_raw[orig as usize]))
        .collect();
    let sv = names.iter().position(|&orig| orig == 0).unwrap();
    let mut pool = Pool::new(PoolConfig::default());
    let ir = pool.analyze(&pid, &lim, None).unwrap();
    let t100 = nat(100);
    let r0 = pool.evaluate(&ir, &init, &t100, Some(sv)).unwrap();
    assert_eq!(r0.values[sv], nat(133_087));
    assert_eq!(r0.steps, t100);

    // Warm microbenchmark (300 iterations).
    let iters = 300u128;
    let start = Instant::now();
    for _ in 0..iters {
        let r = pool.evaluate(&ir, &init, &t100, Some(sv)).unwrap();
        assert_eq!(r.values[sv], nat(133_087));
    }
    let avg_ns = start.elapsed().as_nanos() / iters;
    let flat_ops = ir.flat_ops().unwrap();
    let s2 = Instant::now();
    for _ in 0..iters {
        let r = blind_core::l0::try_eval_finite_returns(flat_ops, n, &init, &t100, Some(sv), &ub)
            .unwrap()
            .unwrap();
        assert_eq!(r.values[sv], nat(133_087));
    }
    let fr_ns = s2.elapsed().as_nanos() / iters;
    let s3 = Instant::now();
    for _ in 0..iters {
        let _ = fib_clock.first_crossing(&[nat(1), nat(1)], &nat(10031), Some(&t100));
    }
    let fc_ns = s3.elapsed().as_nanos() / iters;
    eprintln!(
        "pos_fir_h4_T100: pool.evaluate={}.{:02} us, try_eval_finite_returns={}.{:02} us, fib_clock.first_crossing={}.{:02} us",
        avg_ns / 1000,
        (avg_ns % 1000) / 10,
        fr_ns / 1000,
        (fr_ns % 1000) / 10,
        fc_ns / 1000,
        (fc_ns % 1000) / 10,
    );
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(100_000);
        assert!(
            avg_ns < ceiling,
            "pos_fir_h4_T100 warm avg {avg_ns} ns exceeded {ceiling} ns release ceiling"
        );
    }
}
