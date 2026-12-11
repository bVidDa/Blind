use super::*;
use crate::literal::eval_region_literal;
use blind_ir::region_from_flat_ops;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}
fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}
fn run(ops: &[CompactOp], w: usize, init: &[Nat], t: u64, sv: Option<usize>) -> EvalResult {
    eval_l0_dynamic(ops, w, init, &Nat::from_u64(t), sv, &BitBudget::default()).unwrap()
}
fn assert_lit(ops: &[CompactOp], w: usize, init: &[u64], t: u64, sv: Option<usize>) {
    let (reg, x0, tn, b) = (
        region_from_flat_ops(ops.to_vec(), w),
        nats(init),
        Nat::from_u64(t),
        BitBudget::default(),
    );
    let (fast, lit) = (
        run(ops, w, &x0, t, sv),
        eval_region_literal(&reg, &x0, &tn, sv, &b).unwrap(),
    );
    assert_eq!(
        (fast.values, fast.steps, fast.terminated),
        (lit.values, lit.steps, lit.terminated)
    );
}

#[test]
fn valid_forever_proves_stop_result_never() {
    let ops = [
        op(&[0, 1], &[], &[2, 3]),
        op(&[2], &[], &[0, 1]),
        op(&[3], &[], &[4]),
    ];
    let res = run(&ops, 5, &nats(&[10, 3, 0, 0, 0]), 1_000_000, Some(0));
    assert_eq!(res.first_zero, StopResult::Never);
    assert!(!res.terminated && res.values[4] == Nat::from_u64(3_000_000));
}

#[test]
fn period_2_flip_flop_quadratic_and_midcycle_stop() {
    let ops = [
        op(&[0], &[], &[2]),
        op(&[1], &[], &[0]),
        op(&[2], &[], &[1]),
        op(&[3, 0], &[], &[4]),
        op(&[4], &[], &[0]),
        op(&[6], &[], &[1, 7]),
        op(&[7], &[], &[6]),
    ];
    for t in [15u64, 16, 40] {
        assert_lit(&ops, 8, &[1, 10, 0, 200, 0, 0, 1, 0], t, None);
        assert_lit(&ops, 8, &[1, 10, 0, 200, 0, 0, 1, 0], t, Some(3));
    }
    let x0 = nats(&[1, 2, 0, 500_000, 0, 0, 1, 0]);
    let res = run(&ops, 8, &x0, 1_000_000, Some(3));
    assert!(res.terminated && res.values[3].is_zero());
}

#[test]
fn affine_geometric_doubling_matches_literal_and_budget() {
    let ops = [
        op(&[0, 1], &[], &[2]),
        op(&[2], &[], &[0, 3]),
        op(&[3], &[], &[1, 1]),
    ];
    assert_lit(&ops, 4, &[1000, 1, 0, 0], 15, Some(0));
    assert_lit(&ops, 4, &[1000, 1, 0, 0], 15, None);
    let b = BitBudget::default();
    let big = [
        Nat::from_u64(10).pow_u64_budget(30, &b).unwrap(),
        Nat::ONE,
        Nat::ZERO,
        Nat::ZERO,
    ];
    let res = run(&ops, 4, &big, 50, Some(0));
    assert_eq!(res.first_zero, StopResult::UpTo(Nat::from_u64(50)));
    assert_eq!(res.values[1], Nat::from_u64(1u64 << 50));
    let tiny = BitBudget {
        max_value_bits: Some(64),
        ..b
    };
    let x = nats(&[1u64 << 60, 1, 0, 0]);
    assert!(matches!(
        eval_l0_dynamic(&ops, 4, &x, &Nat::from_u64(500), None, &tiny),
        Err(EvalError::Budget(_))
    ));
}
