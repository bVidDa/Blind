use blind_bigint::{BitBudget, Nat};
use blind_core::d0::edge_dd_v3::{
    build_cascade_ops, build_fanin_ops, build_relu_layer_ops, compile_edge_dd_v3,
    decompile_edge_dd_v3_ops, leaf_matrix_v3, synthesize_v3, Mask256,
};
use blind_core::d0::qdq_int8::{
    eval_qdq_network, export_qdq_smt2, shift_qdq, verify_qdq_int8, QdqLayer, QdqLinearClause,
    QdqNetwork, QdqUnsafeProperty, QdqVerdict,
};
use blind_core::literal::step_ops_nat;
use blind_ir::CompactOp;
use std::io::Write;
use std::process::{Command, Stdio};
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

fn check_z3_smt2(smt2: &str) -> String {
    let py_code = r"
import sys, z3
script = sys.stdin.read()
s = z3.Solver()
s.from_string(script)
print(s.check())
";
    let mut child = Command::new("python")
        .arg("-c")
        .arg(py_code)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("python with z3 must be available");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(smt2.as_bytes())
        .expect("write smt2");
    let output = child.wait_with_output().expect("wait python z3");
    assert!(
        output.status.success(),
        "z3 script failed: stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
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

// ---------------------------------------------------------------------------
// 2. Exact Zero-Float Signed INT8 QDQ Verifier & Live Z3 Tests
// ---------------------------------------------------------------------------

/// Build an 8-input, 16-ReLU (2 hidden layers of 8 neurons), 2-output signed negative-weight
/// INT8 QDQ network with right-shift truncation (`shift = 2`) and `[-128, 127]` clamping.
fn build_8in_16relu_signed_qdq_net() -> QdqNetwork {
    // Input box: 8 signed inputs in [-8, 12]
    let input_bounds = vec![
        (-4, 10),
        (-6, 8),
        (-2, 12),
        (-8, 6),
        (0, 10),
        (-5, 9),
        (-3, 7),
        (-4, 8),
    ];

    // Layer 0: 8 -> 8 ReLU, signed positive & negative weights, shift = 2 (floor div by 4)
    let w0 = vec![
        vec![3, -2, 1, -1, 2, 0, -1, 1],
        vec![-2, 4, -1, 2, -1, 1, 0, -2],
        vec![1, 1, 3, -3, 1, -2, 2, 0],
        vec![-1, -2, 2, 4, -2, 1, -1, 3],
        vec![2, 0, -2, 1, 3, -1, 2, -1],
        vec![-3, 2, 1, -1, 0, 4, -2, 1],
        vec![1, -1, -2, 2, 1, -2, 3, 2],
        vec![0, 2, -1, -2, 3, 1, -1, 2],
    ];
    let b0 = vec![10, 8, 12, 6, 14, 4, 9, 11];
    let layer0 = QdqLayer::int8(w0, b0, 2, false, true);

    // Layer 1: 8 -> 8 ReLU, signed positive & negative weights, shift = 2 (floor div by 4)
    let w1 = vec![
        vec![2, -1, 2, -1, 1, 0, 1, -1],
        vec![-1, 3, -1, 2, -1, 2, 0, 1],
        vec![1, -2, 3, -1, 2, -1, 1, 0],
        vec![0, 1, -1, 3, -2, 1, -1, 2],
        vec![2, 1, -2, 0, 3, -1, 2, -1],
        vec![-1, 2, 1, -2, 1, 3, -1, 1],
        vec![1, 0, 1, -1, 2, -1, 3, 2],
        vec![-2, 1, 0, 2, -1, 2, 1, 3],
    ];
    let b1 = vec![6, 5, 7, 4, 8, 5, 6, 7];
    let layer1 = QdqLayer::int8(w1, b1, 2, false, true);

    // Layer 2 (output): 8 -> 2 linear (`apply_relu = false`), shift = 1, `[-128, 127]` clamp
    // Output 0 has strong positive bias + mostly positive weights; Output 1 has lower values.
    let w2 = vec![
        vec![2, 1, 2, -1, 2, 1, 2, 1],
        vec![-1, 2, -1, 2, -1, 1, -1, 1],
    ];
    let b2 = vec![30, 0];
    let layer2 = QdqLayer::int8(w2, b2, 1, false, false);

    QdqNetwork {
        input_bounds,
        layers: vec![layer0, layer1, layer2],
    }
}

#[test]
fn wave47_qdq_int8_multilayer_8in_16relu_safe_and_unsafe_with_live_z3() {
    let net = build_8in_16relu_signed_qdq_net();
    assert!(net.validate().is_ok());

    // Case A: Provably Safe property `Y_0 <= -1` (impossible because output 0 is strongly positive)
    let safe_prop = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1, 0],
            rhs: -1,
        }],
    };
    let verdict_safe = verify_qdq_int8(&net, &safe_prop, 4_096);
    match verdict_safe {
        QdqVerdict::Safe {
            visited_regions,
            smt2,
            ..
        } => {
            assert!(visited_regions >= 1);
            let script = smt2.expect("Safe verdict must include QF_LIA smt2");
            assert!(script.contains("(set-logic QF_LIA)"));
            let z3_res = check_z3_smt2(&script);
            assert_eq!(z3_res, "unsat", "live z3 must independently confirm unsat");
        }
        other => panic!("expected Safe verdict, got {other:?}"),
    }

    // Case B: Unsafe property `Y_0 - Y_1 <= 20` (reachable -> verified Counterexample!)
    let unsafe_prop = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1, -1],
            rhs: 20,
        }],
    };
    let verdict_unsafe = verify_qdq_int8(&net, &unsafe_prop, 4_096);
    match verdict_unsafe {
        QdqVerdict::Counterexample { input, output } => {
            assert_eq!(input.len(), 8);
            assert_eq!(output.len(), 2);
            for (&x, &(lo, hi)) in input.iter().zip(net.input_bounds.iter()) {
                assert!(x >= lo && x <= hi, "counterexample input out of bounds");
            }
            // Independent exact re-evaluation parity
            let re_eval = eval_qdq_network(&net, &input);
            assert_eq!(re_eval, output);
            assert!(unsafe_prop.is_unsafe_output(&output));

            let script = export_qdq_smt2(&net, &unsafe_prop);
            let z3_res = check_z3_smt2(&script);
            assert_eq!(z3_res, "sat", "live z3 must independently confirm sat");
        }
        other => panic!("expected Counterexample verdict, got {other:?}"),
    }
}

#[test]
fn wave47_qdq_int8_adversarial_negative_rounding_saturation_and_cancellation() {
    // 1. Adversarial negative right-shift rounding:
    //    `-1 >> 1 == -1` (floor truncation) vs `(-1 + 1) >> 1 == 0` (half-up rounding),
    //    `-3 >> 1 == -2` vs `(-3 + 1) >> 1 == -1`, `-5 >> 2 == -2` vs `(-5 + 2) >> 2 == -1`.
    assert_eq!(shift_qdq(-1, 1, false), -1);
    assert_eq!(shift_qdq(-1, 1, true), 0);
    assert_eq!(shift_qdq(-3, 1, false), -2);
    assert_eq!(shift_qdq(-3, 1, true), -1);
    assert_eq!(shift_qdq(-5, 2, false), -2);
    assert_eq!(shift_qdq(-5, 2, true), -1);

    // Network: y = (-1 + x) >> 1 over x in [-4, 0]
    let net_floor = QdqNetwork {
        input_bounds: vec![(-4, 0)],
        layers: vec![QdqLayer::int8(vec![vec![1]], vec![-1], 1, false, false)],
    };
    let net_halfup = QdqNetwork {
        input_bounds: vec![(-4, 0)],
        layers: vec![QdqLayer::int8(vec![vec![1]], vec![-1], 1, true, false)],
    };
    // At x = 0: acc = -1 -> floor gives -1, half-up gives 0!
    assert_eq!(eval_qdq_network(&net_floor, &[0]), vec![-1]);
    assert_eq!(eval_qdq_network(&net_halfup, &[0]), vec![0]);

    // Check `Y_0 >= 0` (`-Y_0 <= 0`):
    // - For floor: max(acc) = -1 => max(y) = -1 => `-Y_0 <= 0` is SAFE (`unsat`)!
    // - For half-up: at x = 0, y = 0 => `-Y_0 <= 0` has COUNTEREXAMPLE `x = [0], y = [0]` (`sat`)!
    let prop_nonneg = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: 0,
        }],
    };
    let v_floor = verify_qdq_int8(&net_floor, &prop_nonneg, 64);
    assert!(matches!(v_floor, QdqVerdict::Safe { .. }));
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_floor, &prop_nonneg)),
        "unsat"
    );

    let v_halfup = verify_qdq_int8(&net_halfup, &prop_nonneg, 64);
    assert_eq!(
        v_halfup,
        QdqVerdict::Counterexample {
            input: vec![0],
            output: vec![0],
        }
    );
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_halfup, &prop_nonneg)),
        "sat"
    );

    // 2. Adversarial INT8 saturation overflow at -128 and +127:
    //    y = clamp(10 * x, -128, 127) for x in [-20, 20]
    let net_sat = QdqNetwork {
        input_bounds: vec![(-20, 20)],
        layers: vec![QdqLayer::int8(vec![vec![10]], vec![0], 0, false, false)],
    };
    assert_eq!(eval_qdq_network(&net_sat, &[-20]), vec![-128]);
    assert_eq!(eval_qdq_network(&net_sat, &[20]), vec![127]);

    // `Y_0 <= -129` must be SAFE (clamped at -128); `-Y_0 <= -128` (`Y_0 >= 128`) must be SAFE (clamped at 127)
    let prop_under = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1],
            rhs: -129,
        }],
    };
    let prop_over = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: -128,
        }],
    };
    assert!(matches!(
        verify_qdq_int8(&net_sat, &prop_under, 64),
        QdqVerdict::Safe { .. }
    ));
    assert!(matches!(
        verify_qdq_int8(&net_sat, &prop_over, 64),
        QdqVerdict::Safe { .. }
    ));
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_sat, &prop_under)),
        "unsat"
    );
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_sat, &prop_over)),
        "unsat"
    );

    // Exact boundary saturation `-128` and `+127` ARE reachable counterexamples
    let prop_hit_min = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1],
            rhs: -128,
        }],
    };
    let prop_hit_max = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: -127,
        }],
    };
    match verify_qdq_int8(&net_sat, &prop_hit_min, 64) {
        QdqVerdict::Counterexample { input, output } => {
            assert_eq!(output, vec![-128]);
            assert_eq!(eval_qdq_network(&net_sat, &input), output);
        }
        other => panic!("expected min-clamp counterexample, got {other:?}"),
    }
    match verify_qdq_int8(&net_sat, &prop_hit_max, 64) {
        QdqVerdict::Counterexample { input, output } => {
            assert_eq!(output, vec![127]);
            assert_eq!(eval_qdq_network(&net_sat, &input), output);
        }
        other => panic!("expected max-clamp counterexample, got {other:?}"),
    }

    // 3. Mixed signs canceling out across ReLU layers:
    //    Input x0, x1 in [-10, 10].
    //    Layer 0 (ReLU, shift=0):
    //      h0 = ReLU(x0 - x1)
    //      h1 = ReLU(x1 - x0)
    //      h2 = ReLU(x0 + x1 + 20)  (= x0 + x1 + 20 >= 0)
    //    Layer 1 (linear, shift=0):
    //      y0 = h0 + h1 + 1  (ALWAYS >= 1 because h0, h1 >= 0, and h0 + h1 = |x0 - x1|!)
    //      y1 = h0 - h1 - (x0 - x1)? Even better: y1 = h0 - h1 + h2 - 20 = 2*x0 (Wait: h0 - h1 = x0 - x1!)
    //      Actually test exact cancellation across two branches where naive IBP gives [-20, 20]:
    //      y0 = h0 - h1 + 20 - h2? No: (x0 - x1) - (x0 + x1 + 20) = -2*x1 - 20.
    //      Let's compute y0 = (h0 - h1) - (h2 - h3) where h2 = ReLU(x0 - x1 + 20) = x0 - x1 + 20, h3 = 20!
    //      Then h0 - h1 = x0 - x1, h2 - h3 = x0 - x1, so y0 = (x0 - x1) - (x0 - x1) = 0 IDENTICALLY!
    //      Naive IBP sees h0 in [0,20], h1 in [0,20], h2 in [0,40], h3 = 20 => y0_ibp in [-40, 40]!
    //      Our exact symbolic + BaB verifier proves `y0 <= -1` is SAFE (`unsat`) AND `y0 >= 1` is SAFE (`unsat`)!
    let net_cancel = QdqNetwork {
        input_bounds: vec![(-10, 10), (-10, 10)],
        layers: vec![
            QdqLayer::int8(
                vec![
                    vec![1, -1], // h0 = ReLU(x0 - x1)
                    vec![-1, 1], // h1 = ReLU(x1 - x0)
                    vec![1, -1], // h2 = ReLU(x0 - x1 + 20) = x0 - x1 + 20
                    vec![0, 0],  // h3 = ReLU(20) = 20
                ],
                vec![0, 0, 20, 20],
                0,
                false,
                true,
            ),
            QdqLayer::int8(
                vec![vec![1, -1, -1, 1]], // y0 = (h0 - h1) - (h2 - h3) == 0 everywhere!
                vec![0],
                0,
                false,
                false,
            ),
        ],
    };
    for x0 in [-10, -3, 0, 4, 10] {
        for x1 in [-10, -2, 0, 7, 10] {
            assert_eq!(eval_qdq_network(&net_cancel, &[x0, x1]), vec![0]);
        }
    }
    let prop_cancel_neg = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![1],
            rhs: -1,
        }],
    };
    let prop_cancel_pos = QdqUnsafeProperty {
        clauses: vec![QdqLinearClause {
            coeffs: vec![-1],
            rhs: -1,
        }],
    };
    let v_cn = verify_qdq_int8(&net_cancel, &prop_cancel_neg, 512);
    let v_cp = verify_qdq_int8(&net_cancel, &prop_cancel_pos, 512);
    assert!(
        matches!(
            v_cn,
            QdqVerdict::Safe {
                proved_by_intervals: false,
                ..
            }
        ),
        "mixed-sign cancellation y0 <= -1 must prove Safe via BaB splits, got {v_cn:?}"
    );
    assert!(
        matches!(
            v_cp,
            QdqVerdict::Safe {
                proved_by_intervals: false,
                ..
            }
        ),
        "mixed-sign cancellation y0 >= 1 must prove Safe via BaB splits, got {v_cp:?}"
    );
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_cancel, &prop_cancel_neg)),
        "unsat"
    );
    assert_eq!(
        check_z3_smt2(&export_qdq_smt2(&net_cancel, &prop_cancel_pos)),
        "unsat"
    );

    // 4. Budget exhaustion must return `Unknown`, NEVER falsely `Safe`!
    let v_tiny_budget = verify_qdq_int8(&net_cancel, &prop_cancel_neg, 1);
    assert!(
        matches!(v_tiny_budget, QdqVerdict::Unknown { visited_regions: 1 }),
        "budget=1 must return Unknown, got {v_tiny_budget:?}"
    );
}
