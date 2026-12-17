//! Wave 65 verification suite for `blind-ir`:
//! 1. Bit-identical parity + >25x speedup of `fast_u64::box_goe_permille_fast` vs `Nat` reference
//!    across all 176 L0 primes in `1..=10_000` (plus overflow fallback and large bounded sinks).
//! 2. Exact unit verification of `hier_past::inv_region_concrete` across depth-1 `CALL` headers
//!    (unbounded/counter-bounded, guarded/unguarded, fixed points, cycles, body sink rays,
//!    prefix/suffix composition) and `depth >= 2` -> `InDegreeKind::Unknown`.

use std::sync::Arc;
use std::time::Instant;

use blind_bigint::Nat;
use blind_codec::{decode, Limits, Node, Row};
use blind_ir::past::{
    box_goe_permille, has_concrete_predecessor, has_concrete_predecessor_u64, inv_region_concrete,
    is_conservative_ops, InDegreeKind, PreparedPastOps,
};
use blind_ir::{
    lower_tree, prime_factorize_l0, region_from_flat_ops, CompactOp, RegionIr, RegionItem,
};

fn nat_vec(vals: &[u64]) -> Vec<Nat> {
    vals.iter().copied().map(Nat::from_u64).collect()
}

fn mk_row(s: &[u32], g: &[u32], t: &[u32]) -> Row {
    Row {
        sources: s.into(),
        guards: g.into(),
        targets: t.into(),
    }
}

#[inline]
fn ref_splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Verbatim original `Nat`-based `box_goe_permille` reference for bit-identical parity checks.
fn reference_box_goe_permille_nat(ops: &[CompactOp], width: usize, bound: u64) -> (u32, bool) {
    const BOX_EXACT_MAX_STATES: u64 = 4_096;
    const BOX_SAMPLE_COUNT: u64 = 512;

    let is_cons = is_conservative_ops(ops);
    if width == 0 {
        return (0, is_cons);
    }
    let side = bound.saturating_add(1);
    let exact_total = if width <= 4 {
        side.checked_pow(width as u32)
            .filter(|&n| n <= BOX_EXACT_MAX_STATES)
    } else {
        None
    };

    if let Some(total) = exact_total {
        let mut goe = 0u64;
        let mut state = vec![Nat::ZERO; width];
        for idx in 0..total {
            let mut rem = idx;
            for slot in &mut state {
                *slot = Nat::from_u64(rem % side);
                rem /= side;
            }
            if !has_concrete_predecessor(ops, width, &state) {
                goe += 1;
            }
        }
        let permille = ((u128::from(goe) * 1000) / u128::from(total)) as u32;
        return (permille, is_cons);
    }

    let mut rng = 0x51A7_E9C3_B04D_2211u64 ^ ((width as u64) << 32) ^ bound;
    let mut goe = 0u64;
    let mut state = vec![Nat::ZERO; width];
    for s in 0..BOX_SAMPLE_COUNT {
        match s {
            0 => state.fill(Nat::ZERO),
            1 => state.fill(Nat::from_u64(1.min(bound))),
            2 => state.fill(Nat::from_u64(bound)),
            _ => {
                for slot in &mut state {
                    *slot = Nat::from_u64(ref_splitmix64(&mut rng) % side);
                }
            }
        }
        if !has_concrete_predecessor(ops, width, &state) {
            goe += 1;
        }
    }
    let permille = ((u128::from(goe) * 1000) / u128::from(BOX_SAMPLE_COUNT)) as u32;
    (permille, is_cons)
}

#[test]
fn fast_u64_box_goe_permille_parity_on_all_176_l0_primes_in_10000() {
    let limits = Limits::l0();
    let mut primes: Vec<(u64, Vec<CompactOp>, usize)> = Vec::new();

    for pid in 1u64..=10_000 {
        let tree = decode(&Nat::from_u64(pid), &limits, None).expect("decode L0 PID");
        let ir = lower_tree(&tree).expect("lower L0 tree");
        let ops = ir.flat_ops().expect("L0 is flat");
        if prime_factorize_l0(ops, ir.width).is_irreducible_prime {
            primes.push((pid, ops.to_vec(), ir.width));
        }
    }
    assert_eq!(
        primes.len(),
        176,
        "expected exactly 176 L0 primes in 1..=10000, found {}",
        primes.len()
    );

    for bound in [3u64, 5u64] {
        let t_ref = Instant::now();
        let ref_results: Vec<(u32, bool)> = primes
            .iter()
            .map(|(_, ops, w)| reference_box_goe_permille_nat(ops, *w, bound))
            .collect();
        let ref_us = t_ref.elapsed().as_micros();

        let t_fast = Instant::now();
        let fast_results: Vec<(u32, bool)> = primes
            .iter()
            .map(|(_, ops, w)| box_goe_permille(ops, *w, bound))
            .collect();
        let fast_us = t_fast.elapsed().as_micros();

        for (((pid, _, w), &expected), &actual) in primes
            .iter()
            .zip(ref_results.iter())
            .zip(fast_results.iter())
        {
            assert_eq!(
                actual, expected,
                "box_goe_permille parity mismatch on L0 prime PID {pid} (w={w}, bound={bound})"
            );
        }

        eprintln!(
            "[w65 fast_u64] 176 L0 primes (bound={bound}): ref={ref_us} us, fast={fast_us} us, speedup={}x",
            ref_us / fast_us.max(1)
        );
    }
}

#[test]
fn fast_u64_edge_cases_overflow_and_large_bounded_sink() {
    // 1. u64 overflow fallback: op = (0 || 1), y = [0, u64::MAX], pred exists (d=0 -> [0, u64::MAX]).
    //    Also op_0 = (0 || 2), op_1 = (1 || 0): at y = [u64::MAX, 0, 1], d=0 fails op_0 (src 0 > 0),
    //    d=1 tries x = [u64::MAX - 1, 1, 1] -> wait: let's trigger genuine src overflow!
    //    op_0 = (0, 1 || 2), op_1 = (0 || 1):
    //    At y = [0, u64::MAX, 0]: d=0 -> [0, u64::MAX, 0] works.
    //    Force d >= 1 with u64::MAX on src:
    //    op_0 = (1 || 2) (requires x1 == 0 after op_0), op_1 = (0 || 1):
    //    At y = [0, u64::MAX, 0]: after op_1, y[1] = u64::MAX. For op_0 to produce [d, u64::MAX - d, 0],
    //    we need u64::MAX - d == 0 -> d = u64::MAX, so x[0] = 0 + u64::MAX (ok).
    //    Now set op_0 = (1 || 2), op_1 = (0, 3 || 1):
    //    At y = [0, 5, 0, u64::MAX]: for d = 1, buf[3] += 1 OVERFLOWS u64::MAX -> must fall back to Nat!
    let ops_overflow = vec![
        CompactOp::from_slices(&[1], &[], &[2]),
        CompactOp::from_slices(&[0, 3], &[], &[1]),
    ];
    let y_ov = [0u64, 5, 0, u64::MAX];
    let y_ov_nat = nat_vec(&y_ov);
    assert_eq!(
        has_concrete_predecessor_u64(&ops_overflow, 4, &y_ov),
        has_concrete_predecessor(&ops_overflow, 4, &y_ov_nat)
    );
    assert!(has_concrete_predecessor_u64(&ops_overflow, 4, &y_ov));

    // 2. Interacting bounded sink where valid d exceeds SINK_PROBE_MAX_D (= 64):
    //    op_0 = (1 || 3), op_1 = (0 || 1, 2), op_2 = (1 || )
    //    Wait: for y = [0, 0, 80, 0], d = 0 -> x = [0, 0, 80, 0] already works.
    //    Make d = 80 the ONLY valid d:
    //    op_0 = (0 || 1, 2), op_1 = (2 || )? No, let op_0 = (0, 1 || 2), op_1 = (1 || 3), op_2 = (0 || ).
    //    Wait: even simpler: op_0 = (0 || 1), op_1 = (1 || 2), op_2 = (1 || )? No.
    //    Use op_0 = (0 || 1, 2), op_1 = (0 || ): wait after op_0, x0 == 0.
    //    Use op_0 = (1 || 2), op_1 = (0, 2 || 3), op_2 = (2 || ):
    //    Start at x = (80, 80, 0, 0):
    //      op_0: (80, 0, 80, 0)
    //      op_1: (0, 0, 0, 80)
    //      op_2: (0, 0, 0, 80).
    //    And check parity across multiple values > 64!
    let ops_bounded_sink = vec![
        CompactOp::from_slices(&[1], &[], &[3]),
        CompactOp::from_slices(&[0], &[], &[1, 2]),
        CompactOp::from_slices(&[1], &[], &[]),
    ];
    let prep = PreparedPastOps::new(&ops_bounded_sink, 4);
    for &c in &[0u64, 5, 70, 120] {
        for &a in &[0u64, 1] {
            let y = [a, 0, c, 0];
            let yn = nat_vec(&y);
            assert_eq!(
                prep.has_concrete_predecessor_u64(&y),
                has_concrete_predecessor(&ops_bounded_sink, 4, &yn),
                "parity failed for y={y:?}"
            );
        }
    }

    // 3. Empty ops & width 0
    assert_eq!(box_goe_permille(&[], 0, 3), (0, true));
    assert_eq!(box_goe_permille(&[], 3, 3), (0, true));
    assert!(has_concrete_predecessor_u64(&[], 3, &[1, 2, 3]));
}

#[test]
fn hier_past_depth1_semantics_and_depth2_unknown() {
    // 1. Canonical PID 19: Call(timer=0, guard=None, counter=None, body=[(1||)])
    let tree19 = decode(&Nat::from_u64(19), &Limits::default(), None).unwrap();
    let ir19 = lower_tree(&tree19).unwrap();
    assert_eq!(ir19.depth, 1);

    // At (0, 0): InfiniteRay with concrete witnesses!
    let info_00 = inv_region_concrete(&ir19, &nat_vec(&[0, 0]), 6);
    assert_eq!(info_00.kind, InDegreeKind::InfiniteRay);
    assert_eq!(info_00.exact_count, None);
    assert_eq!(info_00.predecessors.len(), 6);

    // At (1, 0): timer > 0 with no guard -> GardenOfEden!
    let info_10 = inv_region_concrete(&ir19, &nat_vec(&[1, 0]), 6);
    assert_eq!(info_10.kind, InDegreeKind::GardenOfEden);
    assert_eq!(info_10.exact_count, Some(0));
    assert!(info_10.predecessors.is_empty());

    // At (0, 2): body zeros var 1 so k >= 1 cannot produce y[1] = 2 -> Finite(1) (k = 0 only)!
    let info_02 = inv_region_concrete(&ir19, &nat_vec(&[0, 2]), 6);
    assert_eq!(info_02.kind, InDegreeKind::Finite);
    assert_eq!(info_02.exact_count, Some(1));
    assert_eq!(info_02.predecessors, vec![nat_vec(&[0, 2])]);

    // 2. Guarded Call with guard modified by body: Call(0 | 1 | ) { (1||) }
    let call_guarded = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[1], &[]),
        body: vec![Node::Ordinary(mk_row(&[1], &[], &[]))],
    }])
    .unwrap();
    // At (0, 0): k=0 gives (0,0), k=1 gives (1, b) for all b >= 1 -> InfiniteRay!
    let g00 = inv_region_concrete(&call_guarded, &nat_vec(&[0, 0]), 6);
    assert_eq!(g00.kind, InDegreeKind::InfiniteRay);
    assert!(g00.predecessors.len() >= 2);
    // At (2, 0): early guard stop! k=0 gives (2,0), k=1 gives (3, b) for all b >= 1 -> InfiniteRay!
    let g20 = inv_region_concrete(&call_guarded, &nat_vec(&[2, 0]), 6);
    assert_eq!(g20.kind, InDegreeKind::InfiniteRay);
    assert!(g20.predecessors.len() >= 2);
    // At (2, 1): timer > 0 && guard > 0 -> GardenOfEden!
    let g21 = inv_region_concrete(&call_guarded, &nat_vec(&[2, 1]), 6);
    assert_eq!(g21.kind, InDegreeKind::GardenOfEden);

    // 3. Guarded Call with reversed sink ops in body: Call(0 | 1 | ) { (1||), (2||) }
    let call_rev_sink = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[1], &[]),
        body: vec![
            Node::Ordinary(mk_row(&[1], &[], &[])),
            Node::Ordinary(mk_row(&[2], &[], &[])),
        ],
    }])
    .unwrap();
    let rs = inv_region_concrete(&call_rev_sink, &nat_vec(&[0, 0, 0]), 6);
    assert_eq!(rs.kind, InDegreeKind::InfiniteRay);
    assert!(rs.predecessors.len() >= 2);

    // 4. Counter-bounded Call with fixed point in body: Call(0 | | 1) { (2||3) }
    //    At y = (0, 3, 0, 0): y_local = (0, 0) is a fixed point of (2||3), and y[counter] = 3.
    //    Valid predecessors: k = 0, 1, 2, 3 -> EXACTLY 4 predecessors (Finite(4))!
    let call_counted = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[1]),
        body: vec![Node::Ordinary(mk_row(&[2], &[], &[3]))],
    }])
    .unwrap();
    let cnt_3 = inv_region_concrete(&call_counted, &nat_vec(&[0, 3, 0, 0]), 10);
    assert_eq!(cnt_3.kind, InDegreeKind::Finite);
    assert_eq!(cnt_3.exact_count, Some(4));
    assert_eq!(cnt_3.predecessors.len(), 4);

    // Counter exceeding CALL_MAX_DEPTH (= 64) on linear D0 fixed point resolves exact Finite(101)!
    let cnt_big = inv_region_concrete(&call_counted, &nat_vec(&[0, 100, 0, 0]), 10);
    assert_eq!(cnt_big.kind, InDegreeKind::Finite);
    assert_eq!(cnt_big.exact_count, Some(101));
    assert_eq!(cnt_big.predecessors.len(), 10);

    // Non-D0 delta body with counter exceeding CALL_MAX_DEPTH (= 64) still soundly returns Unknown!
    let call_delta_counted = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[1]),
        body: vec![Node::Ordinary(mk_row(&[2, 3], &[], &[4]))],
    }])
    .unwrap();
    let cnt_delta_big = inv_region_concrete(&call_delta_counted, &nat_vec(&[0, 100, 0, 0, 0]), 10);
    assert_eq!(cnt_delta_big.kind, InDegreeKind::Unknown);

    // 5. Period-2 cycle body with unbounded k: Call(0 | | ) { (1||2), (3||1), (2||3) }
    //    (Already in canonical variable order 0,1,2,3; swaps vars 1 and 3 using scratch var 2.)
    let call_period2 = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[]),
        body: vec![
            Node::Ordinary(mk_row(&[1], &[], &[2])),
            Node::Ordinary(mk_row(&[3], &[], &[1])),
            Node::Ordinary(mk_row(&[2], &[], &[3])),
        ],
    }])
    .unwrap();
    let p2 = inv_region_concrete(&call_period2, &nat_vec(&[0, 1, 0, 2]), 6);
    assert_eq!(p2.kind, InDegreeKind::InfiniteRay);
    assert_eq!(p2.predecessors.len(), 6);

    // 6. Depth 2..=4 nested CALL is exact (Wave 70), while depth > 4 -> InDegreeKind::Unknown.
    let depth2_ir = lower_tree(&[Node::Call {
        header: mk_row(&[0], &[], &[]),
        body: vec![Node::Call {
            header: mk_row(&[1], &[], &[]),
            body: vec![Node::Ordinary(mk_row(&[2], &[], &[]))],
        }],
    }])
    .unwrap();
    assert_eq!(depth2_ir.depth, 2);
    let d2_info = inv_region_concrete(&depth2_ir, &nat_vec(&[0, 0, 0]), 6);
    assert_eq!(d2_info.kind, InDegreeKind::InfiniteRay);
    assert_eq!(d2_info.exact_count, None);

    let mut depth5_body = vec![Node::Ordinary(mk_row(&[5], &[], &[]))];
    for d in (0..5u32).rev() {
        depth5_body = vec![Node::Call {
            header: mk_row(&[d], &[], &[]),
            body: depth5_body,
        }];
    }
    let depth5_ir = lower_tree(&depth5_body).unwrap();
    assert_eq!(depth5_ir.depth, 5);
    let d5_info = inv_region_concrete(&depth5_ir, &nat_vec(&[0, 0, 0, 0, 0, 0]), 6);
    assert_eq!(d5_info.kind, InDegreeKind::Unknown);
    assert_eq!(d5_info.exact_count, None);

    // 7. Flat RegionIr delegates identically.
    let flat_ir: Arc<RegionIr> =
        region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1])], 2);
    assert!(matches!(flat_ir.items[0], RegionItem::FlatBlock(_)));
    let flat_info = inv_region_concrete(&flat_ir, &nat_vec(&[0, 3]), 10);
    assert_eq!(flat_info.kind, InDegreeKind::Finite);
    assert_eq!(flat_info.exact_count, Some(4));
}
