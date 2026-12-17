//! Exhaustive differential & performance tests for general `L2` algebraic loop composition
//! (`IteratedDiv`, `IteratedMul`, `ValP`), covering both 3-op ceil-div and 10-op `$divmod` idioms.

use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_core::hierarchy::{analyze_l2_alg_plan, L2AlgKind};
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, Pool, PoolConfig, StopResult};
use blind_ir::{lower_tree, RegionIr};
use smallvec::SmallVec;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

fn call(timer: u32, guard: &[u32], counter: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            SmallVec::from_slice(&[timer]),
            SmallVec::from_slice(guard),
            SmallVec::from_slice(counter),
        ),
        body,
    }
}

fn build_ir(nodes: &[Node]) -> (std::sync::Arc<RegionIr>, Vec<u32>) {
    let mut order = Vec::new();
    collect_order(nodes, &mut order);
    let ir = lower_tree(nodes).expect("lower_tree");
    // `lower_tree` assigns coordinates in first-appearance order (`0..ir.width`).
    assert_eq!(order.len(), ir.width);
    (ir, order)
}

fn collect_order(nodes: &[Node], order: &mut Vec<u32>) {
    for node in nodes {
        match node {
            Node::Ordinary(r) => {
                for &v in r.sources.iter().chain(&r.guards).chain(&r.targets) {
                    if !order.contains(&v) {
                        order.push(v);
                    }
                }
            }
            Node::Call { header, body } => {
                for &v in header
                    .sources
                    .iter()
                    .chain(&header.guards)
                    .chain(&header.targets)
                {
                    if !order.contains(&v) {
                        order.push(v);
                    }
                }
                collect_order(body, order);
            }
        }
    }
}

fn map_state(order: &[u32], pairs: &[(u32, Nat)]) -> Vec<Nat> {
    let mut out = vec![Nat::ZERO; order.len()];
    for (var, val) in pairs {
        if let Some(pos) = order.iter().position(|&v| v == *var) {
            out[pos] = val.clone();
        }
    }
    out
}

fn map_u64(order: &[u32], pairs: &[(u32, u64)]) -> Vec<Nat> {
    let mut out = vec![Nat::ZERO; order.len()];
    for &(var, val) in pairs {
        if let Some(pos) = order.iter().position(|&v| v == var) {
            out[pos] = Nat::from_u64(val);
        }
    }
    out
}

fn pos_of(order: &[u32], var: u32) -> usize {
    order.iter().position(|&v| v == var).expect("var in order")
}

fn assert_diff_parity(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    steps: &Nat,
    sv: Option<usize>,
    ctx: &str,
) {
    let fast = pool.evaluate(ir, init, steps, sv).expect("fast eval");
    let lit = eval_region_literal(ir, init, steps, sv, &BitBudget::unbounded()).expect("lit eval");
    assert_eq!(fast.values, lit.values, "values mismatch: {ctx}");
    assert_eq!(fast.steps, lit.steps, "steps mismatch: {ctx}");
    assert_eq!(fast.terminated, lit.terminated, "term mismatch: {ctx}");
    if lit.terminated {
        assert_eq!(fast.first_zero, lit.first_zero, "stop mismatch: {ctx}");
    } else if sv.is_some() {
        assert!(
            matches!(&fast.first_zero, StopResult::Never)
                || matches!(&fast.first_zero, StopResult::UpTo(u) if u == steps),
            "unexpected fast first_zero {:?}: {ctx}",
            fast.first_zero
        );
        assert!(
            matches!(&lit.first_zero, StopResult::Never)
                || matches!(&lit.first_zero, StopResult::UpTo(u) if u == steps),
            "unexpected lit first_zero {:?}: {ctx}",
            lit.first_zero
        );
    } else {
        assert_eq!(fast.first_zero, StopResult::Never, "sv=None stop: {ctx}");
    }
}

// ---- Idiom builders (arbitrary variable IDs, zero special-casing) ----

/// 3-op ceil-div + floor fixup body: `x := floor(x / B)` (+ optional `cnt += 1`).
/// Vars: 0=x, 1=B, 2=one, 3=div, 4=cota, 5=coc, 6=c, 7=r, 8=f, 9=ob, optional 10=cnt.
fn body_iter_div_3op(with_cnt: bool) -> Vec<Node> {
    let mut body = vec![
        op(&[0], &[], &[3, 4]),
        call(
            4,
            &[3],
            &[5],
            vec![
                op(&[1], &[], &[6, 7]),
                op(&[6], &[], &[1]),
                op(&[3, 7], &[], &[]),
            ],
        ),
        op(&[2], &[], &[8, 9]),
        op(&[9], &[], &[2]),
        op(&[5, 8], &[7], &[]),
        op(&[8], &[], &[]),
        op(&[7], &[], &[]),
        op(&[4], &[], &[]),
        op(&[5], &[], &[0]),
    ];
    if with_cnt {
        body.push(op(&[2], &[], &[10, 9]));
        body.push(op(&[9], &[], &[2]));
    }
    body
}

/// Reusable 10-op `$divmod` inner loop block (rem, base, one, t, dgo, q, u, ok, ob, da, trash).
#[allow(clippy::too_many_arguments)]
fn divmod_10op_call(
    rem: u32,
    base: u32,
    one: u32,
    t: u32,
    dgo: u32,
    q: u32,
    u: u32,
    ok: u32,
    ob: u32,
    da: u32,
    tr: &[u32],
) -> Node {
    call(
        t,
        &[dgo],
        &[],
        vec![
            op(&[rem, base], &[], &[u]),
            op(&[one], &[], &[ok, ob]),
            op(&[ob], &[], &[one]),
            op(&[ok], &[base], tr),
            op(&[u], &[base], &[rem, da]),
            op(&[u], &[], &[base]),
            op(&[da], &[], &[base]),
            op(&[dgo], &[], tr),
            op(&[ok], &[], &[dgo, q]),
        ],
    )
}

/// 10-op `$divmod` body: `x := floor(x / B)` (with or without `trash` sink).
/// Vars: 0=x, 1=B, 2=one, 3=rem, 4=t, 5=dgo, 6=q, 7=u, 8=ok, 9=ob, 10=da, optional 11=trash.
fn body_iter_div_10op(with_trash: bool) -> Vec<Node> {
    let tr: &[u32] = if with_trash { &[11] } else { &[] };
    vec![
        op(&[0], &[], &[3, 4]),
        op(&[2], &[], &[5, 9]),
        op(&[9], &[], &[2]),
        divmod_10op_call(3, 1, 2, 4, 5, 6, 7, 8, 9, 10, tr),
        op(&[3], &[], &[]),
        op(&[4], &[], &[]),
        op(&[5], &[], &[]),
        op(&[6], &[], &[0]),
    ]
}

/// 10-op `$divmod` `ValP` body: divides `cur` by `B` while `rem == 0`, sets `exp += 1, go = 1`,
/// else sets `go = 0`.
/// Vars: 0=cur, 1=B, 2=one, 3=go, 4=exp, 5=rem, 6=t, 7=dgo, 8=q, 9=u, 10=ok, 11=ob, 12=da,
///       13=ok2, optional 14=trash.
fn body_val_p_10op(with_trash: bool, pure_drain_go: bool) -> Vec<Node> {
    let tr: &[u32] = if with_trash { &[14] } else { &[] };
    let mut body = vec![
        op(&[0], &[], &[5, 6]),
        op(&[2], &[], &[7, 11]),
        op(&[11], &[], &[2]),
        divmod_10op_call(5, 1, 2, 6, 7, 8, 9, 10, 11, 12, tr),
        op(&[6], &[], &[]),
        op(&[7], &[], &[]),
    ];
    if pure_drain_go {
        // Pure-drain `go` + `ok2` flag idiom: `(go) ... (ok2||go, exp)`.
        body.extend([
            op(&[2], &[], &[13, 11]),
            op(&[11], &[], &[2]),
            op(&[13], &[5], &[]),
            op(&[3], &[], &[]),
            op(&[13], &[], &[3, 4]),
            op(&[8], &[3], &[0]),
            op(&[8], &[], &[]),
            op(&[5], &[], &[]),
        ]);
    } else {
        // Guarded-clear `(go|rem)` idiom.
        body.extend([
            op(&[3], &[5], &[]),
            op(&[8], &[3], &[0]),
            op(&[8], &[], &[]),
            op(&[5], &[], &[]),
            op(&[2], &[3], &[4, 11]),
            op(&[11], &[], &[2]),
        ]);
    }
    body
}

/// 3-op ceil-div `ValP` body: divides `cur` by `B` via `[cota|div|coc (B||c,r)(c||B)(div,r)]`.
/// Vars: 0=cur, 1=B, 2=one, 3=go, 4=exp, 5=div, 6=cota, 7=coc, 8=c, 9=r, 10=ob.
fn body_val_p_3op() -> Vec<Node> {
    vec![
        op(&[0], &[], &[5, 6]),
        call(
            6,
            &[5],
            &[7],
            vec![
                op(&[1], &[], &[8, 9]),
                op(&[8], &[], &[1]),
                op(&[5, 9], &[], &[]),
            ],
        ),
        op(&[6], &[], &[]),
        op(&[3], &[9], &[]),
        op(&[7], &[3], &[0]),
        op(&[7], &[], &[]),
        op(&[9], &[], &[]),
        op(&[2], &[3], &[4, 10]),
        op(&[10], &[], &[2]),
    ]
}

/// `IteratedMul` body variants: `x := x * B` (or `x := 2 * x * B`).
/// Vars: 0=x, 1=B, 2=t, 3=acc, 4=bak, 5=trash.
fn body_iter_mul_standard() -> Vec<Node> {
    vec![
        op(&[0], &[], &[2]),
        call(
            2,
            &[],
            &[],
            vec![op(&[1], &[], &[3, 4]), op(&[4], &[], &[1])],
        ),
        op(&[3], &[], &[0]),
    ]
}

fn body_iter_mul_direct_timer() -> Vec<Node> {
    vec![
        call(
            0,
            &[],
            &[],
            vec![op(&[1], &[], &[3, 4]), op(&[4], &[], &[1])],
        ),
        op(&[3], &[], &[0]),
    ]
}

fn body_iter_mul_with_trash() -> Vec<Node> {
    vec![
        op(&[1], &[], &[2, 4]),
        op(&[4], &[], &[1]),
        call(
            2,
            &[],
            &[],
            vec![op(&[0], &[], &[3, 4]), op(&[4], &[], &[0])],
        ),
        op(&[0], &[], &[5]),
        op(&[3], &[], &[0]),
    ]
}

fn body_iter_mul_factor2() -> Vec<Node> {
    vec![
        call(
            0,
            &[],
            &[],
            vec![
                op(&[1], &[], &[2, 4]),
                op(&[2], &[], &[3, 6]),
                op(&[6], &[], &[3]),
                op(&[4], &[], &[1]),
            ],
        ),
        op(&[3], &[], &[0]),
    ]
}

#[test]
fn l2_alg_iterated_div_3op_differential() {
    let mut pool = Pool::default();
    for with_cnt in [false, true] {
        let body = body_iter_div_3op(with_cnt);
        let (ir, ord) = build_ir(&body);
        assert!(
            matches!(
                analyze_l2_alg_plan(&ir).map(|p| p.kind),
                Some(L2AlgKind::IteratedDiv { .. })
            ),
            "3-op IteratedDiv (with_cnt={with_cnt}) must be recognized"
        );
        let x_pos = pos_of(&ord, 0);
        let b_pos = pos_of(&ord, 1);

        // Top-level differential across bases (including edge cases B=0, B=1) & stop_vars.
        for &base in &[0u64, 1, 2, 3, 5, 8, 16, 997] {
            let xs: Vec<u64> = if base <= 1 {
                vec![0, 1, 5, 13]
            } else {
                vec![
                    0,
                    1,
                    base - 1,
                    base,
                    base + 1,
                    base * base - 1,
                    base * base,
                    base * base + 1,
                    12345,
                ]
            };
            for &x in &xs {
                let init = map_u64(&ord, &[(0, x), (1, base), (2, 1)]);
                for &k in &[0u64, 1, 2, 3, 6, 15] {
                    let ks = Nat::from_u64(k);
                    for sv in [None, Some(x_pos), Some(b_pos)] {
                        let ctx = format!("3op cnt={with_cnt} B={base} x={x} k={k} sv={sv:?}");
                        assert_diff_parity(&mut pool, &ir, &init, &ks, sv, &ctx);
                    }
                }
            }
        }

        // Embedded outer `[k|x|outer_cnt ...]` exercising `try_step_l2_call_item`.
        let prog = vec![call(20, &[0], &[21], body)];
        let (pir, pord) = build_ir(&prog);
        for &base in &[0u64, 1, 2, 3, 5, 8, 16, 997] {
            for &x in &[0u64, 1, 7, 100, 9999] {
                for &k in &[0u64, 1, 3, 12] {
                    let init = map_u64(&pord, &[(20, k), (0, x), (1, base), (2, 1)]);
                    let ctx = format!("embedded 3op cnt={with_cnt} B={base} x={x} k={k}");
                    assert_diff_parity(&mut pool, &pir, &init, &Nat::ONE, None, &ctx);
                }
            }
        }
    }
}

#[test]
fn l2_alg_iterated_div_10op_differential() {
    let mut pool = Pool::default();
    for with_trash in [false, true] {
        let body = body_iter_div_10op(with_trash);
        let (ir, ord) = build_ir(&body);
        assert!(
            matches!(
                analyze_l2_alg_plan(&ir).map(|p| p.kind),
                Some(L2AlgKind::IteratedDiv { .. })
            ),
            "10-op IteratedDiv (with_trash={with_trash}) must be recognized"
        );
        let x_pos = pos_of(&ord, 0);
        for &base in &[0u64, 1, 2, 3, 5, 8, 16, 997] {
            for &x in &[0u64, 1, 2, 15, 16, 17, 255, 256, 257, 4096] {
                let init = map_u64(&ord, &[(0, x), (1, base), (2, 1)]);
                for &k in &[0u64, 1, 2, 4, 12] {
                    let ks = Nat::from_u64(k);
                    for sv in [None, Some(x_pos)] {
                        let ctx = format!("10op trash={with_trash} B={base} x={x} k={k} sv={sv:?}");
                        assert_diff_parity(&mut pool, &ir, &init, &ks, sv, &ctx);
                    }
                }
            }
        }

        // Embedded positional shift `[pos|x ...]` like `$l0_digito` / `$d0_decodificar`.
        let prog = vec![call(20, &[0], &[], body)];
        let (pir, pord) = build_ir(&prog);
        for &base in &[2u64, 3, 8, 16, 997] {
            for &k in &[0u64, 1, 3, 10] {
                let init = map_u64(&pord, &[(20, k), (0, 5000), (1, base), (2, 1)]);
                let ctx = format!("embedded 10op trash={with_trash} B={base} k={k}");
                assert_diff_parity(&mut pool, &pir, &init, &Nat::ONE, None, &ctx);
            }
        }
    }
}

#[test]
fn l2_alg_iterated_mul_differential_and_budget() {
    let mut pool = Pool::default();
    let variants: [(&str, Vec<Node>); 4] = [
        ("standard", body_iter_mul_standard()),
        ("direct_timer", body_iter_mul_direct_timer()),
        ("with_trash", body_iter_mul_with_trash()),
        ("factor2", body_iter_mul_factor2()),
    ];
    for (name, body) in variants {
        let (ir, ord) = build_ir(&body);
        assert!(
            matches!(
                analyze_l2_alg_plan(&ir).map(|p| p.kind),
                Some(L2AlgKind::IteratedMul { .. })
            ),
            "IteratedMul variant `{name}` must be recognized"
        );
        let x_pos = pos_of(&ord, 0);
        for &base in &[0u64, 1, 2, 3, 5, 8, 16] {
            for &x in &[0u64, 1, 3, 7] {
                let init = map_u64(&ord, &[(0, x), (1, base)]);
                let max_k = if base <= 3 { 5u64 } else { 3u64 };
                for k in 0..=max_k {
                    let ks = Nat::from_u64(k);
                    for sv in [None, Some(x_pos)] {
                        let ctx = format!("mul {name} B={base} x={x} k={k} sv={sv:?}");
                        assert_diff_parity(&mut pool, &ir, &init, &ks, sv, &ctx);
                    }
                }
            }
        }

        // Embedded `[k ...]` call item.
        let prog = vec![call(20, &[], &[21], body)];
        let (pir, pord) = build_ir(&prog);
        for &base in &[0u64, 1, 2, 5, 16] {
            let init = map_u64(&pord, &[(20, 4), (0, 3), (1, base)]);
            let ctx = format!("embedded mul {name} B={base}");
            assert_diff_parity(&mut pool, &pir, &init, &Nat::ONE, None, &ctx);
        }
    }

    // Large exact multiplication + BitBudget enforcement.
    let (ir, ord) = build_ir(&body_iter_mul_standard());
    let init = map_state(&ord, &[(0, Nat::from_u64(7)), (1, Nat::from_u64(5))]);
    let res = pool
        .evaluate(&ir, &init, &Nat::from_u64(400), None)
        .unwrap();
    let expected = Nat::from_u64(7).mul_ref(
        &Nat::from_u64(5)
            .pow_u64_budget(400, &BitBudget::unbounded())
            .unwrap(),
    );
    assert_eq!(res.values[pos_of(&ord, 0)], expected);

    // Budget exceeded must return Err(EvalError::Budget(_)).
    let mut tight_pool = Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(64),
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    });
    let err = tight_pool
        .evaluate(&ir, &init, &Nat::from_u64(100), None)
        .unwrap_err();
    assert!(matches!(err, EvalError::Budget(_)));
}

#[test]
fn l2_alg_val_p_both_idioms_differential() {
    let mut pool = Pool::default();
    let variants: [(&str, Vec<Node>); 4] = [
        ("10op_clean_guarded_clear", body_val_p_10op(false, false)),
        ("10op_trash_guarded_clear", body_val_p_10op(true, false)),
        ("10op_clean_pure_drain", body_val_p_10op(false, true)),
        ("3op_ceil_div", body_val_p_3op()),
    ];
    for (name, body) in variants {
        let (ir, ord) = build_ir(&body);
        assert!(
            matches!(
                analyze_l2_alg_plan(&ir).map(|p| p.kind),
                Some(L2AlgKind::ValP { .. })
            ),
            "ValP variant `{name}` must be recognized"
        );
        let go_pos = pos_of(&ord, 3);

        // Edge cases B=0, B=1 and general bases B=2, 3, 5, 8, 16, 997.
        for &base in &[0u64, 1, 2, 3, 5, 8, 16, 997] {
            let test_vals: Vec<(u64, u64)> = if base <= 1 {
                vec![(0, 3), (1, 3), (7, 4)]
            } else if base == 997 {
                vec![
                    (0, 3),
                    (1, 3),
                    (996, 3),
                    (997, 3),
                    (997 * 997, 1),
                    (997 * 997, 2),
                    (997 * 997, 4),
                    (3 * 997 * 997, 5),
                ]
            } else {
                let mut v = vec![(0, 0), (0, 4), (1, 0), (1, 3)];
                for exp in [0u32, 1, 2, 3, 5] {
                    let Some(bp) = base.checked_pow(exp) else {
                        continue;
                    };
                    for &m in &[1u64, base + 1] {
                        let Some(n) = bp.checked_mul(m) else {
                            continue;
                        };
                        if n > 200_000 {
                            continue;
                        }
                        for cap in [
                            0u64,
                            exp as u64,
                            (exp as u64).saturating_sub(1),
                            exp as u64 + 1,
                            exp as u64 + 4,
                        ] {
                            v.push((n, cap));
                        }
                    }
                }
                v
            };
            for (n, cap) in test_vals {
                let init = map_u64(&ord, &[(0, n), (1, base), (2, 1), (3, 1)]);
                let ctx = format!("val_p {name} B={base} n={n} cap={cap}");
                assert_diff_parity(
                    &mut pool,
                    &ir,
                    &init,
                    &Nat::from_u64(cap),
                    Some(go_pos),
                    &ctx,
                );
            }
        }

        // Embedded `$val_p` program: `[cap|go body]` evaluated for 1 root step.
        let prog = vec![call(20, &[3], &[21], body)];
        let (pir, pord) = build_ir(&prog);
        for &base in &[2u64, 3, 5, 8, 16] {
            let n = 7 * base.pow(4);
            for cap in [0u64, 2, 4, 5, 10] {
                let init = map_u64(&pord, &[(20, cap), (0, n), (1, base), (2, 1), (3, 1)]);
                let ctx = format!("embedded val_p {name} B={base} n={n} cap={cap}");
                assert_diff_parity(&mut pool, &pir, &init, &Nat::ONE, None, &ctx);
            }
        }
    }
}

#[test]
fn l2_alg_soundness_rejections_and_edge_cases() {
    let mut pool = Pool::default();

    // 1. Dirty scratch var & non-1 `one` constant must still match literal 100%.
    let (ir_div, ord_div) = build_ir(&body_iter_div_3op(false));
    let dirty_init = map_u64(&ord_div, &[(0, 100), (1, 3), (2, 1), (7, 2)]);
    assert_diff_parity(
        &mut pool,
        &ir_div,
        &dirty_init,
        &Nat::from_u64(5),
        None,
        "dirty",
    );

    let bad_one = map_u64(&ord_div, &[(0, 100), (1, 3), (2, 2)]);
    assert_diff_parity(
        &mut pool,
        &ir_div,
        &bad_one,
        &Nat::from_u64(5),
        None,
        "one==2",
    );

    // 2. Ceil-div WITHOUT fixup (`x := ceil(x / B)`) must NOT be recognized as IteratedDiv!
    let ceil_no_fixup = vec![
        op(&[0], &[], &[3, 4]),
        call(
            4,
            &[3],
            &[5],
            vec![
                op(&[1], &[], &[6, 7]),
                op(&[6], &[], &[1]),
                op(&[3, 7], &[], &[]),
            ],
        ),
        op(&[7], &[], &[]),
        op(&[4], &[], &[]),
        op(&[5], &[], &[0]),
    ];
    let (ir_ceil, ord_ceil) = build_ir(&ceil_no_fixup);
    assert!(analyze_l2_alg_plan(&ir_ceil).is_none());
    let init_ceil = map_state(&ord_ceil, &[(0, Nat::from_u64(100)), (1, Nat::from_u64(3))]);
    assert_diff_parity(
        &mut pool,
        &ir_ceil,
        &init_ceil,
        &Nat::from_u64(5),
        None,
        "ceil no fixup",
    );

    // 3. Affine drift `x := x * B + 1` must NOT be recognized as IteratedMul!
    let mul_plus_one = vec![
        call(
            0,
            &[],
            &[],
            vec![op(&[1], &[], &[3, 4]), op(&[4], &[], &[1])],
        ),
        op(&[2], &[], &[3, 5]),
        op(&[5], &[], &[2]),
        op(&[3], &[], &[0]),
    ];
    let (ir_mp1, ord_mp1) = build_ir(&mul_plus_one);
    assert!(analyze_l2_alg_plan(&ir_mp1).is_none());
    let init_mp1 = map_state(
        &ord_mp1,
        &[(0, Nat::from_u64(2)), (1, Nat::from_u64(3)), (2, Nat::ONE)],
    );
    assert_diff_parity(
        &mut pool,
        &ir_mp1,
        &init_mp1,
        &Nat::from_u64(4),
        None,
        "mul+1",
    );

    // 4. Huge `k` short-circuit in IteratedDiv without allocating `B^k`!
    let huge_x = Nat::from_u64(10)
        .pow_u64_budget(1000, &BitBudget::unbounded())
        .unwrap();
    let init_huge = map_state(
        &ord_div,
        &[(0, huge_x), (1, Nat::from_u64(16)), (2, Nat::ONE)],
    );
    let huge_k = Nat::from_u64(1_000_000_000_000_000_000);
    let res = pool.evaluate(&ir_div, &init_huge, &huge_k, None).unwrap();
    assert!(res.values[pos_of(&ord_div, 0)].is_zero());
    assert_eq!(res.steps, huge_k);

    // 5. Restoring `$val_p(n, p) -> (exp, odd_part)` where `cur` is backed up & restored on `rem > 0`.
    let restoring_valp = vec![
        op(&[0], &[], &[15, 16]),
        op(&[16], &[], &[5, 6]),
        op(&[2], &[], &[7, 11]),
        op(&[11], &[], &[2]),
        divmod_10op_call(5, 1, 2, 6, 7, 8, 9, 10, 11, 12, &[]),
        op(&[6], &[], &[]),
        op(&[7], &[], &[]),
        op(&[3], &[5], &[]),
        op(&[8], &[3], &[0]),
        op(&[15], &[5], &[0]),
        op(&[15], &[], &[]),
        op(&[8], &[], &[]),
        op(&[5], &[], &[]),
        op(&[2], &[3], &[4, 11]),
        op(&[11], &[], &[2]),
    ];
    let (ir_rv, ord_rv) = build_ir(&restoring_valp);
    assert!(matches!(
        analyze_l2_alg_plan(&ir_rv).map(|p| p.kind),
        Some(L2AlgKind::ValP { .. })
    ));
    let go_rv = pos_of(&ord_rv, 3);
    for (b, m, v, cap) in [
        (2u64, 5u64, 6u32, 20u64),
        (2, 5, 6, 4),
        (3, 7, 5, 10),
        (5, 13, 3, 10),
        (16, 19, 3, 10),
    ] {
        let n = m * b.pow(v);
        let init = map_u64(&ord_rv, &[(0, n), (1, b), (2, 1), (3, 1)]);
        let ctx = format!("restoring valp B={b} n={n} cap={cap}");
        assert_diff_parity(
            &mut pool,
            &ir_rv,
            &init,
            &Nat::from_u64(cap),
            Some(go_rv),
            &ctx,
        );
        if cap > v as u64 {
            let r = pool
                .evaluate(&ir_rv, &init, &Nat::from_u64(cap), Some(go_rv))
                .unwrap();
            assert_eq!(r.values[pos_of(&ord_rv, 4)], Nat::from_u64(v as u64));
            assert_eq!(r.values[pos_of(&ord_rv, 0)], Nat::from_u64(m));
        }
    }

    // 6. Multi-stage positional digit extraction (`[pos|x body_div]` followed by trailing `divmod`),
    //    matching `$l0_digito` / `$d0_decodificar` structure.
    let digit_prog = vec![
        call(20, &[0], &[], body_iter_div_3op(false)),
        op(&[0], &[], &[30, 31]),
        op(&[2], &[], &[32, 9]),
        op(&[9], &[], &[2]),
        divmod_10op_call(30, 1, 2, 31, 32, 36, 33, 34, 9, 35, &[]),
        op(&[31], &[], &[]),
        op(&[32], &[], &[]),
        op(&[36], &[], &[]),
    ];
    let (ir_dg, ord_dg) = build_ir(&digit_prog);
    for (x, b, pos) in [(0x1A2B3Cu64, 16u64, 3u64), (123456, 10, 2), (98765, 3, 4)] {
        let init = map_u64(&ord_dg, &[(20, pos), (0, x), (1, b), (2, 1)]);
        let ctx = format!("digit_extract x={x} B={b} pos={pos}");
        assert_diff_parity(&mut pool, &ir_dg, &init, &Nat::ONE, None, &ctx);
        let r = pool.evaluate(&ir_dg, &init, &Nat::ONE, None).unwrap();
        let want_digit = (x / b.pow(pos as u32)) % b;
        assert_eq!(r.values[pos_of(&ord_dg, 30)], Nat::from_u64(want_digit));
    }
}

#[test]
fn l2_alg_performance_sub_millisecond() {
    let mut pool = Pool::default();
    let ub = BitBudget::unbounded();

    // 1. ValP(5 * 2^2000, 2) via 10-op `$divmod` AND 3-op ceil-div, embedded in `[cap|go ...]`.
    let n_valp = Nat::from_u64(5).mul_ref(&Nat::from_u64(2).pow_u64_budget(2000, &ub).unwrap());
    let cap_valp = Nat::from_u64(10_000);
    for (label, body) in [
        ("ValP-10op", body_val_p_10op(true, false)),
        ("ValP-3op", body_val_p_3op()),
    ] {
        let prog = vec![call(20, &[3], &[], body)];
        let (ir, ord) = build_ir(&prog);
        let init = map_state(
            &ord,
            &[
                (20, cap_valp.clone()),
                (0, n_valp.clone()),
                (1, Nat::from_u64(2)),
                (2, Nat::ONE),
                (3, Nat::ONE),
            ],
        );
        // Warm plan cache once, then measure.
        let _ = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
        let t0 = Instant::now();
        let res = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
        let dt = t0.elapsed();
        eprintln!("[perf] {label}(5*2^2000, 2): {} us", dt.as_micros());
        assert_eq!(
            res.values[pos_of(&ord, 4)],
            Nat::from_u64(2000),
            "{label} exp"
        );
        assert_eq!(
            res.values[pos_of(&ord, 20)],
            Nat::from_u64(10_000 - 2001),
            "{label} rem cap"
        );
        let ceiling = crate::lean_batch::perf_ceiling_u128(1_000);
        assert!(
            dt.as_micros() < ceiling,
            "{label}(5*2^2000, 2) took {} us (expected < {ceiling} us)",
            dt.as_micros()
        );
    }

    // 2. ValP(7 * 3^600, 3) and ValP(11 * 997^300, 997) via O(log v) binary power doubling.
    let prog_vp = vec![call(20, &[3], &[], body_val_p_10op(false, false))];
    let (ir_vp, ord_vp) = build_ir(&prog_vp);
    for (m, b, v) in [(7u64, 3u64, 600u64), (11, 997, 300)] {
        let n = Nat::from_u64(m).mul_ref(&Nat::from_u64(b).pow_u64_budget(v, &ub).unwrap());
        let init = map_state(
            &ord_vp,
            &[
                (20, Nat::from_u64(v + 500)),
                (0, n),
                (1, Nat::from_u64(b)),
                (2, Nat::ONE),
                (3, Nat::ONE),
            ],
        );
        let t0 = Instant::now();
        let res = pool.evaluate(&ir_vp, &init, &Nat::ONE, None).unwrap();
        let dt = t0.elapsed();
        eprintln!("[perf] ValP({m}*{b}^{v}, {b}): {} us", dt.as_micros());
        assert_eq!(res.values[pos_of(&ord_vp, 4)], Nat::from_u64(v));
        let ceiling = crate::lean_batch::perf_ceiling_u128(5);
        assert!(
            dt.as_millis() < ceiling,
            "ValP({m}*{b}^{v}, {b}) took {} us (ceiling {ceiling} ms)",
            dt.as_micros()
        );
    }

    // 3. IteratedDiv(10^1000, 16, 400) via both 3-op and 10-op, embedded in `[pos|x ...]`.
    let ten_1000 = Nat::from_u64(10).pow_u64_budget(1000, &ub).unwrap();
    let expected_div = ten_1000
        .div_rem(&Nat::from_u64(16).pow_u64_budget(400, &ub).unwrap())
        .0;
    for (label, body) in [
        ("IterDiv-3op", body_iter_div_3op(false)),
        ("IterDiv-10op", body_iter_div_10op(true)),
    ] {
        let prog = vec![call(20, &[0], &[], body)];
        let (ir, ord) = build_ir(&prog);
        let init = map_state(
            &ord,
            &[
                (20, Nat::from_u64(400)),
                (0, ten_1000.clone()),
                (1, Nat::from_u64(16)),
                (2, Nat::ONE),
            ],
        );
        let _ = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
        let t0 = Instant::now();
        let res = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
        let dt = t0.elapsed();
        eprintln!("[perf] {label}(10^1000, 16, 400): {} us", dt.as_micros());
        assert_eq!(
            res.values[pos_of(&ord, 0)],
            expected_div,
            "{label} quotient"
        );
        let ceiling = crate::lean_batch::perf_ceiling_u128(1_000);
        assert!(
            dt.as_micros() < ceiling,
            "{label}(10^1000, 16, 400) took {} us (expected < {ceiling} us)",
            dt.as_micros()
        );
    }

    // 4. IteratedDiv(10^1000, 3, 1000) (non-pow2 base via pow_u64_budget + 1 division).
    let prog_d3 = vec![call(20, &[0], &[], body_iter_div_3op(false))];
    let (ir_d3, ord_d3) = build_ir(&prog_d3);
    let init_d3 = map_state(
        &ord_d3,
        &[
            (20, Nat::from_u64(1000)),
            (0, ten_1000.clone()),
            (1, Nat::from_u64(3)),
            (2, Nat::ONE),
        ],
    );
    let exp_d3 = ten_1000
        .div_rem(&Nat::from_u64(3).pow_u64_budget(1000, &ub).unwrap())
        .0;
    let t0 = Instant::now();
    let res_d3 = pool.evaluate(&ir_d3, &init_d3, &Nat::ONE, None).unwrap();
    let dt_d3 = t0.elapsed();
    eprintln!("[perf] IterDiv(10^1000, 3, 1000): {} us", dt_d3.as_micros());
    assert_eq!(res_d3.values[pos_of(&ord_d3, 0)], exp_d3);
    let ceiling_d3 = crate::lean_batch::perf_ceiling_u128(5);
    assert!(
        dt_d3.as_millis() < ceiling_d3,
        "IterDiv(10^1000, 3, 1000) took {} us (ceiling {ceiling_d3} ms)",
        dt_d3.as_micros()
    );

    // 5. IteratedMul(7, 5, 400) embedded in `[k ...]`.
    let prog_mul = vec![call(20, &[], &[], body_iter_mul_standard())];
    let (ir_mul, ord_mul) = build_ir(&prog_mul);
    let init_mul = map_state(
        &ord_mul,
        &[
            (20, Nat::from_u64(400)),
            (0, Nat::from_u64(7)),
            (1, Nat::from_u64(5)),
        ],
    );
    let _ = pool.evaluate(&ir_mul, &init_mul, &Nat::ONE, None).unwrap();
    let t0 = Instant::now();
    let res_mul = pool.evaluate(&ir_mul, &init_mul, &Nat::ONE, None).unwrap();
    let dt_mul = t0.elapsed();
    eprintln!("[perf] IterMul(7, 5, 400): {} us", dt_mul.as_micros());
    assert_eq!(
        res_mul.values[pos_of(&ord_mul, 0)],
        Nat::from_u64(7).mul_ref(&Nat::from_u64(5).pow_u64_budget(400, &ub).unwrap())
    );
    let ceiling_mul = crate::lean_batch::perf_ceiling_u128(1_000);
    assert!(
        dt_mul.as_micros() < ceiling_mul,
        "IterMul(7, 5, 400) took {} us (ceiling {ceiling_mul} us)",
        dt_mul.as_micros()
    );
}
