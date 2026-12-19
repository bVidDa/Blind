use blind_bigint::{BitBudget, Nat};
use blind_core::d0::edge_dd_v3::{
    build_cascade_ops, build_fanin_ops, build_relu_layer_ops, compile_edge_dd_v3,
    decompile_edge_dd_v3_ops, leaf_matrix_v3, synthesize_v3, Mask256,
};
use blind_core::literal::step_ops_nat;
use blind_ir::CompactOp;
use std::time::Instant;

/// Deterministic 20-mask test bank covering boundary, word-edge, alternating, and PRNG masks.
fn build_20_masks(k: usize) -> Vec<Mask256> {
    let mut masks = Vec::with_capacity(20);

    // 1. All zeros
    masks.push(Mask256::ZERO);

    // 2. All k bits set
    let mut all_k = Mask256::ZERO;
    for i in 0..k {
        all_k.set(i);
    }
    masks.push(all_k);

    // 3. Single first bit (0)
    masks.push(Mask256::bit(0));

    // 4. Single last bit (k - 1)
    masks.push(Mask256::bit(k - 1));

    // 5. Alternating even bits
    let mut even = Mask256::ZERO;
    for i in (0..k).step_by(2) {
        even.set(i);
    }
    masks.push(even);

    // 6. Alternating odd bits
    let mut odd = Mask256::ZERO;
    for i in (1..k).step_by(2) {
        odd.set(i);
    }
    masks.push(odd);

    // 7. Lower half
    let mut lower = Mask256::ZERO;
    for i in 0..(k / 2) {
        lower.set(i);
    }
    masks.push(lower);

    // 8. Upper half
    let mut upper = Mask256::ZERO;
    for i in (k / 2)..k {
        upper.set(i);
    }
    masks.push(upper);

    // 9. Word boundary bits (0, 63, 64, 127, 128, 191, 192, 255 clipped to k)
    let mut edges = Mask256::ZERO;
    for b in [0, 63, 64, 127, 128, 191, 192, 255] {
        if b < k {
            edges.set(b);
        }
    }
    masks.push(edges);

    // 10. Every 3rd bit
    let mut every3 = Mask256::ZERO;
    for i in (0..k).step_by(3) {
        every3.set(i);
    }
    masks.push(every3);

    // 11..=20. Deterministic xorshift64 masks
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15 ^ (k as u64);
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..10 {
        let raw = Mask256::from_words([next_u64(), next_u64(), next_u64(), next_u64()]);
        masks.push(raw.intersect(all_k));
    }

    assert_eq!(masks.len(), 20);
    masks
}

/// Build an initial `Nat` state of length `width` where every guard register in `guard_vars`
/// reflects `mask` and all non-guard data registers carry distinct non-zero payload values.
fn build_state_for_mask(width: usize, guard_vars: &[u32], mask: Mask256) -> Vec<Nat> {
    let mut is_guard = vec![false; width];
    for &g in guard_vars {
        is_guard[g as usize] = true;
    }
    let mut state = vec![Nat::ZERO; width];
    for (i, slot) in state.iter_mut().enumerate() {
        if !is_guard[i] {
            *slot = Nat::from_u64(((i % 17) + 1) as u64);
        }
    }
    for (slot, &g) in guard_vars.iter().enumerate() {
        if mask.get(slot) {
            state[g as usize] = Nat::ONE;
        }
    }
    state
}

// ---------------------------------------------------------------------------
// 1. Mask256 & EdgeDdV3 Tests (k = 64, 128, 256)
// ---------------------------------------------------------------------------

#[test]
fn wave47_mask256_bitset_operations() {
    let mut a = Mask256::ZERO;
    assert!(a.is_empty());
    assert_eq!(a.count_ones(), 0);
    assert_eq!(a.iter_ones().count(), 0);

    let targets = [0usize, 1, 63, 64, 127, 128, 191, 192, 254, 255];
    for &bit in &targets {
        a.set(bit);
        assert!(a.get(bit));
    }
    // Out-of-range indices are safely ignored
    a.set(256);
    assert!(!a.get(256));
    assert_eq!(Mask256::bit(256), Mask256::ZERO);

    assert!(!a.is_empty());
    assert_eq!(a.count_ones(), targets.len() as u32);
    let collected: Vec<usize> = a.iter_ones().collect();
    assert_eq!(collected, targets);

    let b = Mask256::bit(64).union(Mask256::bit(200));
    let u = a.union(b);
    assert!(u.get(200));
    assert_eq!(u.count_ones(), targets.len() as u32 + 1);
    assert_eq!(a.intersect(b), Mask256::bit(64));
    assert_eq!(b.difference(a), Mask256::bit(200));

    let mut c = a;
    c.clear(128);
    assert!(!c.get(128));
    assert_eq!(c.count_ones(), targets.len() as u32 - 1);
    assert!(c < a);
}

#[test]
fn wave47_edge_dd_v3_k64_128_256_relu_fanin_cascade_parity_and_speed() {
    let budget = BitBudget::default();

    type BuilderFn = fn(usize) -> (Vec<CompactOp>, usize);
    let families: [(&str, BuilderFn); 3] = [
        ("relu_layer", build_relu_layer_ops),
        ("fanin", build_fanin_ops),
        ("cascade", build_cascade_ops),
    ];

    for &k in &[64usize, 128, 256] {
        let masks = build_20_masks(k);
        let mut hashes = Vec::new();

        for (name, builder) in families {
            let (ops, width) = builder(k);

            let t0 = Instant::now();
            let ed = leaf_matrix_v3(&ops, width, None)
                .unwrap_or_else(|| panic!("EdgeDdV3 must compile {name} k={k}"));
            let elapsed_us = t0.elapsed().as_micros();

            assert_eq!(ed.relevant_guards(), k);
            assert!(
                ed.node_count() <= 2 * k + 4,
                "{name} k={k}: node_count {} > {}",
                ed.node_count(),
                2 * k + 4
            );
            assert_eq!(ed.node_count(), k + 1);

            let summary = ed.summary();
            assert_eq!(summary.relevant_guards, k);
            assert_eq!(summary.node_count, ed.node_count());
            assert!(summary.supports_256);
            assert_eq!(summary.ops_count, k);
            assert_eq!(summary.quotient_hash.len(), 64);

            // Performance check: < 5 ms in release mode (and fast in debug too)
            #[cfg(not(debug_assertions))]
            assert!(
                elapsed_us < 5_000,
                "{name} k={k} took {elapsed_us} us (limit 5000 us)"
            );
            #[cfg(debug_assertions)]
            assert!(
                elapsed_us < 50_000,
                "{name} k={k} took {elapsed_us} us in debug mode"
            );

            // Deterministic quotient_hash across recompilation
            let ed2 = compile_edge_dd_v3(&ops, width, None).expect("deterministic recompile");
            assert_eq!(ed.hash, ed2.hash);
            hashes.push(ed.hash);

            // 100% literal parity against `step_ops_nat` across all 20 masks!
            for (mi, &mask) in masks.iter().enumerate() {
                let x0 = build_state_for_mask(width, &ed.guard_vars, mask);
                assert_eq!(ed.mask_from_state(&x0), mask);

                let got_mask = ed.evaluate_at_mask(mask, &x0, &budget).unwrap();
                let got_apply = ed.apply_state(&x0, &budget).unwrap();
                let mut want = x0.clone();
                step_ops_nat(&ops, &mut want);

                assert_eq!(
                    got_mask, want,
                    "evaluate_at_mask parity mismatch for {name} k={k} mask#{mi}"
                );
                assert_eq!(
                    got_apply, want,
                    "apply_state parity mismatch for {name} k={k} mask#{mi}"
                );
            }

            // Decompilation round-trip preserves exact hash and I/O
            let decomp_ops = decompile_edge_dd_v3_ops(&ed);
            assert_eq!(decomp_ops.len(), k);
            let ed_re = compile_edge_dd_v3(&decomp_ops, width, None).expect("recompile decomp");
            assert_eq!(ed_re.hash, ed.hash);
        }

        // Distinct topologies at same k produce distinct SHA-256 quotient hashes
        assert_ne!(hashes[0], hashes[1]);
        assert_ne!(hashes[1], hashes[2]);
        assert_ne!(hashes[0], hashes[2]);
    }

    // Exceeding 256 active guards cleanly returns None
    let (ops257, w257) = build_fanin_ops(257);
    assert!(compile_edge_dd_v3(&ops257, w257, None).is_none());

    // Full PID resynthesis round-trip on k = 16 fanin
    let (ops16, w16) = build_fanin_ops(16);
    let ed16 = compile_edge_dd_v3(&ops16, w16, None).unwrap();
    let syn16 = synthesize_v3(&ed16, None).expect("synthesize_v3 must succeed");
    assert_eq!(syn16.auxiliaries, 0);
    let ed16_re = compile_edge_dd_v3(&syn16.ops, syn16.width, None).unwrap();
    assert_eq!(ed16_re.hash, ed16.hash);
}
