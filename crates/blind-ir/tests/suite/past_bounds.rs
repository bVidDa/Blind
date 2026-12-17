//! A probe cap is neither an emptiness proof nor evidence of an infinite fiber.
use blind_bigint::Nat;
use blind_ir::past::{
    has_concrete_predecessor, inv_prog_concrete, past_ancestor_tree, step_ops_nat, InDegreeKind,
    PreparedPastOps,
};
use blind_ir::CompactOp;

fn copy_then_erase() -> [CompactOp; 4] {
    [
        CompactOp::from_slices(&[0], &[], &[]),
        CompactOp::from_slices(&[1], &[], &[]),
        CompactOp::from_slices(&[2], &[], &[0, 1]),
        CompactOp::from_slices(&[0], &[], &[]),
    ]
}

#[test]
fn recession_can_have_one_fixed_sink_amount() {
    // All (a, b, n) map to (0, n, 0), even for n well beyond the probe window.
    let ops = copy_then_erase();
    let prep = PreparedPastOps::new(&ops, 3);
    for n in [0, 1, 63, 64, 65, 66, 8193, u64::MAX] {
        assert!(prep.has_concrete_predecessor_u64(&[0, n, 0]));
        assert!(!prep.has_concrete_predecessor_u64(&[1, n, 0]));
    }
    for n in [0, 64, 65, 1u128 << 99] {
        let y = [Nat::ZERO, Nat::from_u128(n), Nat::ZERO];
        for cap in [0, 1, 5] {
            let r = inv_prog_concrete(&ops, 3, &y, cap);
            assert_eq!(r.kind, InDegreeKind::InfiniteRay);
            assert_eq!(r.predecessors.len(), cap);
            for x in r.predecessors {
                assert_eq!(step_ops_nat(&ops, &x), y);
            }
        }
    }
}

#[test]
fn nested_fixed_sink_retries_from_original_state_on_overflow() {
    let mut ops = copy_then_erase().to_vec();
    ops.push(CompactOp::from_slices(&[3], &[], &[0]));
    let y = [1, u64::MAX, 0, 0];
    let prep = PreparedPastOps::new(&ops, 4);
    assert!(prep.has_concrete_predecessor_u64(&y));
    let target = y.map(Nat::from_u64);
    let result = inv_prog_concrete(&ops, 4, &target, 1);
    assert_eq!(result.kind, InDegreeKind::InfiniteRay);
    assert_eq!(step_ops_nat(&ops, &result.predecessors[0]), target);
}

#[test]
fn large_bounded_fiber_is_never_an_infinite_ray() {
    // The preimages are exactly the triples a+b+c=n.
    let ops = [
        CompactOp::from_slices(&[0], &[], &[1]),
        CompactOp::from_slices(&[1], &[], &[0, 2]),
        CompactOp::from_slices(&[0], &[], &[]),
    ];
    for n in [10, 65, 8191, 8192, 1u128 << 51, 1u128 << 99] {
        let y = [Nat::ZERO, Nat::ZERO, Nat::from_u128(n)];
        let r = inv_prog_concrete(&ops, 3, &y, 4);
        assert_eq!(r.kind, InDegreeKind::Finite);
        assert!(r.truncated);
        assert_eq!(r.predecessors.len(), 4);
        if n <= 65 {
            assert_eq!(r.exact_count, Some(((n + 1) * (n + 2) / 2) as u64));
        } else {
            assert_eq!(r.exact_count, None);
        }
        for x in r.predecessors {
            assert_eq!(step_ops_nat(&ops, &x), y);
        }
    }
}

#[test]
fn unresolved_prefix_must_not_prune_or_saturate() {
    // Outside symbolic width, d=65 is unreachable by probing alone.
    let ops = copy_then_erase();
    let width = blind_ir::past::MAX_PAST_VARS + 1;
    let mut y = vec![Nat::ZERO; width];
    y[1] = Nat::from_u64(65);
    let r = inv_prog_concrete(&ops, width, &y, 2);
    assert_eq!(r.kind, InDegreeKind::Unknown);
    assert!(r.truncated && r.exact_count.is_none());
    assert!(has_concrete_predecessor(&ops, width, &y));
    let mut v = vec![0; width];
    v[1] = 65;
    assert!(PreparedPastOps::new(&ops, width).has_concrete_predecessor_u64(&v));
    assert!(!past_ancestor_tree(&ops, width, &y, 3, 10, None).saturated);
}
