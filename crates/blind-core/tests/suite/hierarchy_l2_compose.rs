use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::eval_region_literal;
use blind_core::{Pool, StopResult};
use smallvec::SmallVec;

fn n(s: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::new(),
        SmallVec::from_slice(t),
    ))
}

fn r(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn c(tm: u32, g: &[u32], k: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            SmallVec::from_slice(&[tm]),
            SmallVec::from_slice(g),
            SmallVec::from_slice(k),
        ),
        body,
    }
}

fn eval_tree(
    pool: &mut Pool,
    nodes: &[Node],
    base: &[u128],
    ov: &[(usize, Nat)],
    hs: &[u128],
    sv: Option<usize>,
    chk: bool,
) -> (Vec<u32>, Vec<Nat>, blind_core::EvalResult) {
    let (pid, ord) = encode(nodes, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
    let mut orig: Vec<Nat> = base.iter().map(|&v| Nat::from_u128(v)).collect();
    for (i, val) in ov {
        orig[*i] = val.clone();
    }
    let init: Vec<Nat> = ord.iter().map(|&v| orig[v as usize].clone()).collect();
    let psv = sv.map(pos);
    for &h in hs {
        let hz = Nat::from_u128(h);
        let fast = pool.evaluate(&ir, &init, &hz, psv).unwrap();
        if chk && h <= 128 {
            let lit = eval_region_literal(&ir, &init, &hz, psv, &BitBudget::unbounded()).unwrap();
            assert_eq!(fast, lit, "parity mismatch at h={h} sv={sv:?}");
        }
        if h == *hs.last().unwrap() {
            return (ord, init, fast);
        }
    }
    unreachable!()
}

fn assert_parity(nodes: &[Node], base: &[u128], sv: Option<usize>, ts: &[u128]) {
    let mut pool = Pool::default();
    let (pid, ord) = encode(nodes, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
    let init: Vec<Nat> = ord
        .iter()
        .map(|&v| Nat::from_u128(base[v as usize]))
        .collect();
    let psv = sv.map(pos);
    for &t in ts {
        let tz = Nat::from_u128(t);
        let fast = pool.evaluate(&ir, &init, &tz, psv).unwrap();
        let lit = eval_region_literal(&ir, &init, &tz, psv, &BitBudget::unbounded()).unwrap();
        assert_eq!(
            fast.values, lit.values,
            "values mismatch at T={t}, sv={sv:?}"
        );
        assert_eq!(fast.steps, lit.steps, "steps mismatch at T={t}, sv={sv:?}");
        assert_eq!(
            fast.terminated, lit.terminated,
            "term mismatch at T={t}, sv={sv:?}"
        );
        if lit.terminated || !matches!(fast.first_zero, StopResult::Never) {
            assert_eq!(
                fast.first_zero, lit.first_zero,
                "stop mismatch at T={t}, sv={sv:?}"
            );
        }
    }
}

#[test]
fn timeout_patterns_2p96_and_periodic_parity() {
    let mut pool = Pool::default();
    let vb = vec![n(&[2, 3], &[4, 5]), n(&[4], &[2, 6]), n(&[5], &[3])];
    let var_n = vec![
        c(0, &[], &[], vb),
        n(&[6], &[0]),
        r(&[7], &[9], &[0, 8]),
        n(&[8], &[7]),
        n(&[9, 10], &[11]),
        n(&[11], &[10]),
    ];
    let b_v = [5, 0, 7, 1, 0, 0, 0, 1, 0, 11, 1, 0];
    let nn = 1u128 << 96;
    let nnz = Nat::from_u128(nn);
    let h1 = nn + 21;
    let (ov, _, rv) = eval_tree(
        &mut pool,
        &var_n,
        &b_v,
        &[(9, nnz.clone())],
        &[8, 10, 20, h1],
        Some(9),
        false,
    );
    let p = |v: usize| ov.iter().position(|&x| x as usize == v).unwrap();
    assert!(rv.terminated && rv.steps == nnz);
    assert_eq!(rv.values[p(0)], Nat::from_u128(nn + 5));

    let cb0 = vec![n(&[2, 3], &[4, 5]), n(&[4], &[3])];
    let cb1 = vec![n(&[10, 11], &[12, 13]), n(&[12], &[11])];
    let clip_n = vec![
        c(0, &[2], &[1], cb0),
        n(&[1], &[8]),
        c(8, &[], &[9], cb1),
        n(&[5], &[2, 0]),
        n(&[14], &[0, 15]),
        n(&[15], &[14]),
    ];
    let b_c = [11, 0, 2, 1, 0, 0, 0, 0, 0, 7, 11, 1, 0, 3, 1, 0];
    let (_, _, rc1) = eval_tree(
        &mut pool,
        &clip_n,
        &b_c,
        &[(0, nnz.clone()), (10, nnz.clone())],
        &[8, 15, 25, nn],
        Some(10),
        false,
    );
    assert!(rc1.terminated && rc1.steps == Nat::from_u128(nn.div_ceil(2)));

    let ov2 = [
        (0, Nat::from_u128(nn + 1)),
        (2, nnz.clone()),
        (10, nnz.mul_ref(&nnz)),
    ];
    let (_, _, rc2) = eval_tree(
        &mut pool,
        &clip_n,
        &b_c,
        &ov2,
        &[8, 15, 25, nn + 17],
        Some(10),
        false,
    );
    assert!(rc2.terminated && rc2.steps == nnz);
    let (oc2, _, rc2n) = eval_tree(
        &mut pool,
        &clip_n,
        &b_c,
        &ov2,
        &[8, 15, 25, nn + 17],
        None,
        false,
    );
    let pc2 = |v: usize| oc2.iter().position(|&x| x as usize == v).unwrap();
    assert_eq!(rc2n.values[pc2(0)], Nat::from_u128(2 * nn + 18));

    let nested_n = vec![c(16, &[], &[17], var_n), n(&[17], &[18]), n(&[18], &[16])];
    let b_n = [5, 0, 7, 1, 0, 0, 0, 1, 0, 13, 1, 0, 0, 0, 0, 0, 2, 0, 0];
    let st = 2 * nn - 1;
    let (on, _, rns) = eval_tree(
        &mut pool,
        &nested_n,
        &b_n,
        &[(9, Nat::from_u128(st))],
        &[8, 12, 20, h1],
        Some(9),
        false,
    );
    let pn = |v: usize| on.iter().position(|&x| x as usize == v).unwrap();
    assert!(rns.terminated && rns.steps == Nat::from_u128(nn));
    assert_eq!(rns.values[pn(0)], Nat::from_u128(st + 5));

    let pair = |a, b| vec![n(&[a], &[b]), n(&[b], &[a])];
    let alt = vec![
        c(0, &[1], &[], pair(3, 4)),
        n(&[0], &[5]),
        n(&[5], &[0]),
        n(&[1], &[2]),
        n(&[6], &[7, 1]),
        n(&[7], &[6]),
    ];
    let _ = eval_tree(
        &mut pool,
        &alt,
        &[5, 0, 0, 1, 0, 0, 1, 0],
        &[],
        &[8, 20, 40],
        Some(1),
        true,
    );

    let quad = vec![
        c(0, &[], &[5], pair(1, 2)),
        n(&[5], &[0]),
        n(&[3], &[4, 0]),
        n(&[4], &[3]),
    ];
    let t48 = 1u128 << 48;
    let (oq, _, rq) = eval_tree(
        &mut pool,
        &quad,
        &[5, 1, 0, 1, 0, 0],
        &[],
        &[16, 40, 80, t48],
        Some(0),
        false,
    );
    let pq = |v: usize| oq.iter().position(|&x| x as usize == v).unwrap();
    assert_eq!(rq.values[pq(0)], Nat::from_u128(t48 + 5));
    assert_eq!(rq.first_zero, StopResult::Never);

    let p3 = vec![
        n(&[0], &[3]),
        n(&[3], &[4]),
        n(&[4], &[0]),
        c(0, &[], &[1], pair(5, 6)),
        n(&[1], &[2]),
        n(&[2], &[1]),
    ];
    let bp = 1u128 << 72;
    let (_, _, rp3a) = eval_tree(
        &mut pool,
        &p3,
        &[7, 0, 0, 0, 0, 1, 0],
        &[],
        &[64, 70, 90, bp],
        Some(5),
        false,
    );
    let (_, _, rp3b) = eval_tree(
        &mut pool,
        &p3,
        &[7, 0, 0, 0, 0, 1, 0],
        &[],
        &[64, 70, 90, bp],
        Some(0),
        false,
    );
    assert_eq!(rp3a.first_zero, StopResult::Never);
    assert_eq!(rp3b.first_zero, StopResult::Found(Nat::from_u64(1)));
}

#[test]
fn nested_l2_l3_guarded_pure_d0_tree_const_and_poly_parity_1e9() {
    let leaf = vec![r(&[2], &[3], &[13]), n(&[13], &[2])];
    let mid = vec![
        c(1, &[3], &[9], leaf),
        n(&[9], &[1]),
        r(&[5], &[4], &[14]),
        n(&[14], &[5, 6]),
    ];
    let l2_tree = vec![
        c(0, &[], &[10], mid),
        n(&[10], &[0]),
        n(&[7], &[8, 0]),
        n(&[8], &[7]),
    ];
    let init = [2, 2, 3, 1, 1, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0];
    assert_parity(&l2_tree, &init, Some(4), &[0, 1, 5, 12, 25]);
    assert_parity(&l2_tree, &init, None, &[0, 1, 7, 19]);

    let l3_tree = vec![c(11, &[], &[12], l2_tree.clone()), n(&[12], &[11])];
    let init3 = [2, 2, 3, 1, 1, 5, 0, 1, 0, 0, 0, 3, 0, 0, 0];
    assert_parity(&l3_tree, &init3, Some(6), &[0, 1, 3, 8, 15]);

    let mut pool = Pool::default();
    let (pid, ord) = encode(&l2_tree, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
    let st: Vec<Nat> = ord
        .iter()
        .map(|&v| Nat::from_u128(init[v as usize]))
        .collect();
    let t1e9 = Nat::from_u64(1_000_000_000);
    let _ = pool.evaluate(&ir, &st, &t1e9, Some(pos(4))).unwrap();
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &st, &t1e9, Some(pos(4))).unwrap();
    let us = t0.elapsed().as_micros();
    eprintln!("nested_l2_guarded_pure_d0_tree T=1e9: {us} us");
    assert_eq!(res.first_zero, StopResult::Never);
    assert_eq!(res.values[pos(0)], Nat::from_u64(1_000_000_002));
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(250);
        assert!(
            us < ceiling,
            "expected < {ceiling} us at T=1e9, got {us} us"
        );
    }
}

#[test]
fn guarded_d0_periodic_face_growing_timer_parity_1e9() {
    let child = vec![
        n(&[2], &[6]),
        n(&[3], &[2]),
        n(&[6], &[3]),
        r(&[4], &[2], &[10]),
        n(&[10], &[4, 5]),
    ];
    let root = vec![
        c(0, &[], &[7], child),
        n(&[7], &[0]),
        n(&[8], &[9, 0]),
        n(&[9], &[8]),
    ];
    let init = [2, 0, 1, 0, 3, 0, 0, 0, 2, 0, 0];
    assert_parity(&root, &init, Some(2), &[0, 1, 3, 6, 15, 24]);
    assert_parity(&root, &init, None, &[0, 2, 5, 11, 21]);

    let mut pool = Pool::default();
    let (pid, ord) = encode(&root, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
    let st: Vec<Nat> = ord
        .iter()
        .map(|&v| Nat::from_u128(init[v as usize]))
        .collect();
    let t1e9 = Nat::from_u64(1_000_000_000);
    let _ = pool.evaluate(&ir, &st, &t1e9, None).unwrap();
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &st, &t1e9, None).unwrap();
    let us = t0.elapsed().as_micros();
    eprintln!("guarded_d0_periodic_face_growing_timer T=1e9: {us} us");
    assert_eq!(res.values[pos(0)], Nat::from_u64(2_000_000_002));
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(250);
        assert!(
            us < ceiling,
            "expected < {ceiling} us at T=1e9, got {us} us"
        );
    }
}

#[test]
fn cubic_and_quartic_affine_delta_growing_timer_parity_1e9() {
    let dc_body = vec![n(&[1, 2], &[3, 16]), n(&[3], &[1, 2]), n(&[16], &[1])];
    let mut quartic_tree = vec![
        c(0, &[11], &[12], dc_body),
        n(&[12], &[0]),
        n(&[13], &[14, 0]),
        n(&[14], &[13]),
        c(1, &[], &[15], vec![n(&[9], &[4, 10]), n(&[10], &[9])]),
        n(&[15], &[1]),
        n(&[4], &[5, 6]),
        n(&[6], &[4]),
    ];
    let init_q = [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0];
    assert_parity(&quartic_tree, &init_q, Some(11), &[0, 1, 3, 8, 20]);

    quartic_tree.push(n(&[11], &[]));
    let init_stop = [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 12, 0, 1, 0, 0, 0];
    assert_parity(&quartic_tree, &init_stop, Some(11), &[0, 5, 11, 12, 18]);

    let mut pool = Pool::default();
    quartic_tree.pop();
    let (pid, ord) = encode(&quartic_tree, &Limits::default()).unwrap();
    let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
    let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
    let st: Vec<Nat> = ord
        .iter()
        .map(|&v| Nat::from_u128(init_q[v as usize]))
        .collect();
    let n1e9 = 1_000_000_000u64;
    let t1e9 = Nat::from_u64(n1e9);
    let _ = pool.evaluate(&ir, &st, &t1e9, Some(pos(11))).unwrap();
    let t0 = Instant::now();
    let res = pool.evaluate(&ir, &st, &t1e9, Some(pos(11))).unwrap();
    let us = t0.elapsed().as_micros();
    eprintln!("quartic_affine_delta T=1e9: {us} us");
    assert_eq!(res.first_zero, StopResult::Never);
    assert_eq!(res.values[pos(0)], Nat::from_u64(n1e9 + 1));
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_u128(250);
        assert!(
            us < ceiling,
            "expected < {ceiling} us at T=1e9, got {us} us"
        );
    }
}

#[test]
fn multi_phase_period_2_to_8_stop_parity_and_2p64() {
    let pair = |a, b| vec![n(&[a], &[b]), n(&[b], &[a])];
    for per in 2u32..=8 {
        // 1) Guarded (GuardFlow) multi-phase period = per, routed through `try_proj_cycle -> try_proj_cycle_multi_phase`:
        let stages = 10u32;
        let s_base = per + 1;
        let p4 = s_base + stages;
        let (p5, p9, g_self, g_tmp) = (p4 + 1, p4 + 2, p4 + 3, p4 + 4);
        let pad_start = g_tmp + 1;
        let w = 34usize;
        let cyc3 = |a, b, d| vec![n(&[d], &[a]), n(&[b], &[d]), n(&[a], &[b])];
        let mut nodes = vec![
            c(per - 1, &[g_self], &[per], cyc3(p4, p5, p9)),
            n(&[g_self], &[g_tmp]),
            n(&[g_tmp], &[g_self]),
        ];
        for j in (0..per - 1).rev() {
            nodes.push(n(&[j], &[j + 1]));
        }
        nodes.push(r(&[s_base + stages - 1], &[1], &[]));
        for k in (0..stages - 1).rev() {
            nodes.push(r(&[s_base + k], &[1], &[s_base + k + 1]));
        }
        for v in pad_start..(w as u32 - 1) {
            nodes.push(n(&[v], &[v + 1]));
        }
        nodes.push(n(&[w as u32 - 1], &[p4]));
        nodes.push(n(&[per], &[0]));
        let mut init = vec![0u128; w];
        init[0] = 1;
        for k in stages - 3..stages {
            init[(s_base + k) as usize] = 1;
        }
        init[p4 as usize] = 1;
        init[g_self as usize] = 1;
        let sv = (s_base + stages - 1) as usize;
        let stop_step = (2 * per + 1) as u128;
        assert_parity(
            &nodes,
            &init,
            Some(sv),
            &[0, 1, 2, stop_step - 1, stop_step, stop_step + 4],
        );

        let mut pool = Pool::default();
        let (pid, ord) = encode(&nodes, &Limits::default()).unwrap();
        let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
        let pos = |v: usize| ord.iter().position(|&x| x as usize == v).unwrap();
        let st: Vec<Nat> = ord
            .iter()
            .map(|&v| Nat::from_u128(init[v as usize]))
            .collect();
        let t2p64 = Nat::from_u128(1u128 << 64);
        let res = pool.evaluate(&ir, &st, &t2p64, Some(pos(sv))).unwrap();
        assert_eq!(
            res.first_zero,
            StopResult::Found(Nat::from_u128(stop_step)),
            "guarded period={per} 2^64 STOP mismatch"
        );
        assert!(res.terminated);

        // 10-stage chain (`stop_big = 9 * per + 1`) exceeds inductive prefix so `try_proj_cycle_multi_phase` runs + Never checks:
        let mut init_big = vec![0u128; w];
        init_big[0] = 1;
        for k in 0..stages {
            init_big[(s_base + k) as usize] = 1;
        }
        init_big[p4 as usize] = 1;
        init_big[g_self as usize] = 1;
        let stop_big = ((stages - 1) * per + 1) as u128;
        assert_parity(
            &nodes,
            &init_big,
            Some(sv),
            &[0, stop_big - 1, stop_big, stop_big + 12],
        );
        let st_big: Vec<Nat> = ord
            .iter()
            .map(|&v| Nat::from_u128(init_big[v as usize]))
            .collect();
        let r_big = pool.evaluate(&ir, &st_big, &t2p64, Some(pos(sv))).unwrap();
        assert_eq!(
            r_big.first_zero,
            StopResult::Found(Nat::from_u128(stop_big)),
            "guarded big period={per} 2^64 STOP mismatch"
        );
        let r_1e9 = pool
            .evaluate(&ir, &st_big, &Nat::from_u64(1_000_000_000), Some(pos(sv)))
            .unwrap();
        assert_eq!(
            r_1e9.first_zero,
            StopResult::Found(Nat::from_u128(stop_big))
        );
        let r_live_never = pool
            .evaluate(&ir, &st_big, &t2p64, Some(pos(g_self as usize)))
            .unwrap();
        assert_eq!(r_live_never.first_zero, StopResult::Never);

        // 2) Unguarded (PureD0) multi-phase period = per:
        let ch_start = g_tmp + 1;
        let ch_len = per + 1;
        let mut u_nodes = vec![c(per - 1, &[], &[per], pair(p4, p5))];
        for j in (0..per - 1).rev() {
            u_nodes.push(n(&[j], &[j + 1]));
        }
        u_nodes.push(n(&[ch_start + ch_len - 1], &[p4]));
        for j in (0..ch_len - 1).rev() {
            u_nodes.push(n(&[ch_start + j], &[ch_start + j + 1]));
        }
        u_nodes.push(n(&[per], &[0]));
        let wu = (ch_start + ch_len) as usize;
        let mut init_u = vec![0u128; wu];
        init_u[0] = 1;
        init_u[p4 as usize] = 1;
        for j in 0..ch_len {
            init_u[(ch_start + j) as usize] = 1;
        }
        let sv_u = (ch_start + ch_len - 1) as usize;
        assert_parity(
            &u_nodes,
            &init_u,
            Some(sv_u),
            &[0, 1, per as u128, (per + 1) as u128, (per + 4) as u128],
        );
        let (pid_u, ord_u) = encode(&u_nodes, &Limits::default()).unwrap();
        let ir_u = pool.analyze(&pid_u, &Limits::default(), None).unwrap();
        let pos_u = |v: usize| ord_u.iter().position(|&x| x as usize == v).unwrap();
        let st_u: Vec<Nat> = ord_u
            .iter()
            .map(|&v| Nat::from_u128(init_u[v as usize]))
            .collect();
        let r_uf = pool
            .evaluate(&ir_u, &st_u, &t2p64, Some(pos_u(sv_u)))
            .unwrap();
        assert_eq!(
            r_uf.first_zero,
            StopResult::Found(Nat::from_u64((per + 1) as u64)),
            "unguarded period={per} Found(per+1)"
        );
        let r_un = pool
            .evaluate(&ir_u, &st_u, &t2p64, Some(pos_u(p4 as usize)))
            .unwrap();
        assert_eq!(
            r_un.first_zero,
            StopResult::Never,
            "unguarded period={per} Never"
        );
    }
}
