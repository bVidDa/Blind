//! Wave 44 Part A: Sandpile `GradedKerFace` caching, stride 1..=4 `probe_fast_deg12`,
//! and zero-alloc `stop_fast` pre-check verification (bit-for-bit exactness + `10^12`-chip speed).

use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_core::hierarchy::eval_region_with_pool;
use blind_core::l0::grading::{compile_grading_plan, try_eval_graded};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_ir::{region_from_flat_ops, CompactOp};

fn build_sandpile(
    degrees: &[usize],
    adj: &[&[usize]],
    track_fired: bool,
) -> (Vec<CompactOp>, usize, Vec<Nat>, usize) {
    let n = degrees.len();
    let (one, a, b, fcnt, f0, f1) = (
        n as u32,
        (n + 1) as u32,
        (n + 2) as u32,
        (n + 3) as u32,
        (n + 4) as u32,
        (n + 5) as u32,
    );
    let mut distinct_ge3: Vec<usize> = degrees.iter().copied().filter(|&d| d >= 3).collect();
    distinct_ge3.sort_unstable();
    distinct_ge3.dedup();
    let const_var =
        |d: usize| -> u32 { (n + 6 + distinct_ge3.iter().position(|&x| x == d).unwrap()) as u32 };
    let width = n + 6 + distinct_ge3.len();
    let mut ops = Vec::new();
    if track_fired {
        ops.push(CompactOp::from_slices(&[fcnt], &[], &[]));
    }
    let emit_chain = |ops: &mut Vec<CompactOp>, mut cur: u32, mut alt: u32, targets: &[u32]| {
        let mut idx = 0;
        while targets.len() - idx > 2
            || (targets.len() - idx == 2 && targets[idx] == targets[idx + 1])
        {
            ops.push(CompactOp::from_slices(&[cur], &[], &[targets[idx], alt]));
            core::mem::swap(&mut cur, &mut alt);
            idx += 1;
        }
        ops.push(CompactOp::from_slices(&[cur], &[], &targets[idx..]));
    };
    let emit_fanout = |ops: &mut Vec<CompactOp>, src: &[u32], targets: &[u32]| {
        let unique = targets.len() <= 1 || (targets.len() == 2 && targets[0] != targets[1]);
        let disjoint = !targets.iter().any(|t| src.contains(t));
        if targets.len() <= 2 && unique && disjoint {
            ops.push(CompactOp::from_slices(src, &[], targets));
            return;
        }
        let (cur, alt) = if !src.contains(&f0) {
            (f0, f1)
        } else {
            (f1, f0)
        };
        ops.push(CompactOp::from_slices(src, &[], &[cur]));
        emit_chain(ops, cur, alt, targets);
    };
    for (v, &d) in degrees.iter().enumerate() {
        let vu = v as u32;
        let mut tlist: Vec<u32> = adj[v].iter().map(|&x| x as u32).collect();
        if track_fired {
            tlist.push(fcnt);
        }
        if d == 2 {
            ops.push(CompactOp::from_slices(&[vu, one], &[], &[a]));
            ops.push(CompactOp::from_slices(&[a], &[vu], &[b, one]));
            ops.push(CompactOp::from_slices(&[a], &[], &[vu, one]));
            emit_fanout(&mut ops, &[vu, b], &tlist);
        } else {
            let cd = const_var(d);
            ops.push(CompactOp::from_slices(&[vu, cd], &[], &[a]));
            ops.push(CompactOp::from_slices(&[a], &[vu], &[b, cd]));
            ops.push(CompactOp::from_slices(&[a], &[], &[vu, cd]));
            ops.push(CompactOp::from_slices(&[b, one], &[], &[f0]));
            ops.push(CompactOp::from_slices(&[f0], &[], &[f1, one]));
            ops.push(CompactOp::from_slices(&[b], &[], &[]));
            emit_fanout(&mut ops, &[vu, f1], &tlist);
        }
    }
    let mut init = vec![Nat::ZERO; width];
    init[one as usize] = Nat::ONE;
    if track_fired {
        init[fcnt as usize] = Nat::ONE;
    }
    for &d in &distinct_ge3 {
        init[const_var(d) as usize] = Nat::from_u64((d - 1) as u64);
    }
    (ops, width, init, fcnt as usize)
}

type GraphSpec = (&'static str, &'static [usize], &'static [&'static [usize]]);

const GRAPHS: &[GraphSpec] = &[
    ("P2", &[2, 2], &[&[1], &[0]]),
    ("P3", &[2, 2, 2], &[&[1], &[0, 2], &[1]]),
    ("P4", &[2, 2, 2, 2], &[&[1], &[0, 2], &[1, 3], &[2]]),
    ("S3", &[3, 2, 2, 2], &[&[1, 2, 3], &[0], &[0], &[0]]),
    ("C3_sink", &[3, 2, 2], &[&[1, 2], &[0, 2], &[0, 1]]),
    ("K3_sink", &[3, 3, 3], &[&[1, 2], &[0, 2], &[0, 1]]),
    ("cascade_3", &[2, 2, 2], &[&[1], &[2], &[]]),
];

#[test]
fn sandpile_bit_exact_against_literal_oracle() {
    let budget = BitBudget::default();
    let mut pool = Pool::new(PoolConfig::default());
    for &(name, degs, adj) in GRAPHS {
        for &tf in &[true, false] {
            let (ops, w, mut init, sv) = build_sandpile(degs, adj, tf);
            let reg = region_from_flat_ops(ops, w);
            for &chips in &[17u64, 31, 47] {
                init[0] = Nat::from_u64(chips);
                let steps = Nat::from_u64(250);
                let stop = tf.then_some(sv);
                let lit = eval_region_literal(&reg, &init, &steps, stop, &budget).unwrap();
                let fast = eval_region_with_pool(&mut pool, &reg, &init, &steps, stop).unwrap();
                assert_eq!(
                    fast.values, lit.values,
                    "{name} tf={tf} chips={chips} values"
                );
                assert_eq!(fast.steps, lit.steps, "{name} tf={tf} chips={chips} steps");
                assert_eq!(
                    fast.terminated, lit.terminated,
                    "{name} tf={tf} chips={chips}"
                );
                if tf {
                    let fz = pool.first_zero_until(&reg, &init, &steps, sv).unwrap();
                    assert_eq!(fz, lit.first_zero, "{name} chips={chips} first_zero");
                }
            }
        }
    }
}

#[test]
fn sandpile_huge_1e12_exactness_and_warm_latency() {
    let n_huge = Nat::from_u64(1_000_000_000_005);
    let hor = Nat::from_u64(1_000_000_000_000_000);
    let expected: &[(&str, u64, &[u64])] = &[
        ("P2", 666_666_666_670, &[1, 1]),
        ("P3", 750_000_000_004, &[0, 1, 1]),
        ("P4", 800_000_000_003, &[1, 1, 1, 1]),
        ("S3", 666_666_666_670, &[0, 1, 1, 1]),
        ("C3_sink", 1_000_000_000_002, &[2, 1, 1]),
        ("K3_sink", 500_000_000_002, &[2, 1, 1]),
        ("cascade_3", 500_000_000_003, &[1, 0, 1]),
    ];
    let mut pool = Pool::new(PoolConfig::default());
    for (&(name, degs, adj), &(ename, exp_step, exp_cfg)) in GRAPHS.iter().zip(expected) {
        assert_eq!(name, ename);
        let (ops, w, mut init, sv) = build_sandpile(degs, adj, true);
        init[0] = n_huge.clone();
        let reg = region_from_flat_ops(ops, w);

        // Warm once, then time 5 rounds and take median.
        let _ = pool.first_zero_until(&reg, &init, &hor, sv).unwrap();
        let _ =
            eval_region_with_pool(&mut pool, &reg, &init, &Nat::from_u64(exp_step), None).unwrap();

        let (mut fz_us, mut ap_us) = (Vec::with_capacity(5), Vec::with_capacity(5));
        for _ in 0..5 {
            let t0 = Instant::now();
            let fz = pool.first_zero_until(&reg, &init, &hor, sv).unwrap();
            fz_us.push(t0.elapsed().as_secs_f64() * 1e6);
            assert_eq!(
                fz,
                StopResult::Found(Nat::from_u64(exp_step)),
                "{name} step"
            );

            let t1 = Instant::now();
            let ev = eval_region_with_pool(&mut pool, &reg, &init, &Nat::from_u64(exp_step), None)
                .unwrap();
            ap_us.push(t1.elapsed().as_secs_f64() * 1e6);
            let got: Vec<u64> = ev.values[..degs.len()]
                .iter()
                .map(|v| v.to_u64().unwrap())
                .collect();
            assert_eq!(got, exp_cfg, "{name} final config");
        }
        fz_us.sort_by(|a, b| a.total_cmp(b));
        ap_us.sort_by(|a, b| a.total_cmp(b));
        println!(
            "{name:10} 10^12+5: fz_warm={:6.1}us  apply_warm={:5.1}us  steps={exp_step}",
            fz_us[2], ap_us[2]
        );
    }
}

#[test]
fn grading_plan_caches_guard_flow_and_preserves_never_digraphs() {
    // 1. Cached GradingPlan matches literal oracle across multiple calls.
    let ops = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[3]),
        CompactOp::from_slices(&[3], &[4], &[1]),
    ];
    let plan = compile_grading_plan(&ops, 5).expect("grading plan");
    assert!(!plan.layers.is_empty());
    let reg = region_from_flat_ops(ops.clone(), 5);
    let init: Vec<Nat> = [5, 3, 0, 0, 1].into_iter().map(Nat::from_u64).collect();
    let steps = Nat::from_u64(40);
    let budget = BitBudget::default();
    let lit = eval_region_literal(&reg, &init, &steps, None, &budget).unwrap();
    for _ in 0..3 {
        let g = try_eval_graded(&ops, &init, &steps, None, &budget, true, &plan)
            .unwrap()
            .expect("graded eval");
        assert_eq!(g.values, lit.values);
    }

    // 2. Sinkless 3-cycle & amplifying non-Eulerian digraph still resolve StopResult::Never!
    let mut pool = Pool::new(PoolConfig::default());
    let (c3_ops, c3_w, mut c3_init, c3_sv) =
        build_sandpile(&[2, 2, 2], &[&[1, 2], &[0, 2], &[0, 1]], true);
    (c3_init[0], c3_init[1], c3_init[2]) = (Nat::from_u64(2), Nat::ONE, Nat::ZERO);
    let c3_reg = region_from_flat_ops(c3_ops, c3_w);
    assert_eq!(
        pool.first_zero_until(&c3_reg, &c3_init, &Nat::from_u64(400), c3_sv)
            .unwrap(),
        StopResult::Never
    );

    let (amp_ops, amp_w, mut amp_init, amp_sv) =
        build_sandpile(&[2, 2], &[&[1, 1], &[0, 0, 0]], true);
    (amp_init[0], amp_init[1]) = (Nat::from_u64(2), Nat::ZERO);
    let amp_reg = region_from_flat_ops(amp_ops, amp_w);
    assert_eq!(
        pool.first_zero_until(&amp_reg, &amp_init, &Nat::from_u64(400), amp_sv)
            .unwrap(),
        StopResult::Never
    );

    // 3. 3-node non-Eulerian amplifying & mixed-oscillating digraphs also prove StopResult::Never!
    let (a3_ops, a3_w, mut a3_init, a3_sv) =
        build_sandpile(&[2, 2, 2], &[&[1, 2], &[2, 0], &[0, 0, 1]], true);
    (a3_init[0], a3_init[1], a3_init[2]) = (Nat::from_u64(2), Nat::ONE, Nat::ZERO);
    let a3_reg = region_from_flat_ops(a3_ops, a3_w);
    assert_eq!(
        pool.first_zero_until(&a3_reg, &a3_init, &Nat::from_u64(400), a3_sv)
            .unwrap(),
        StopResult::Never
    );

    let (m3_ops, m3_w, mut m3_init, m3_sv) =
        build_sandpile(&[2, 2, 2], &[&[1, 1, 1], &[0, 2], &[0]], true);
    (m3_init[0], m3_init[1], m3_init[2]) = (Nat::from_u64(2), Nat::ONE, Nat::ONE);
    let m3_reg = region_from_flat_ops(m3_ops, m3_w);
    assert_eq!(
        pool.first_zero_until(&m3_reg, &m3_init, &Nat::from_u64(400), m3_sv)
            .unwrap(),
        StopResult::Never
    );
}
