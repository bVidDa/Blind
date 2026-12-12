use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::d0::{
    analyze_d0_mortality, compile_leaf_matrix, compile_leaf_matrix_symbolic, compose_step,
    essential_vars, is_sum_non_increasing, normalize_dead_ports, prove_d0_never,
    restrict_zero_vars, GuardFlowPlan, MonomialRigidity, NatMatrix, PersistentGuardFlow,
    MAX_BDD_NODES,
};
use blind_core::l0::eval_l0_collaborative;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, Pool, PoolConfig, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp};

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn n(v: u64) -> Nat {
    Nat::from_u64(v)
}

fn cycle_ops(start: u32, len: u32, guard: Option<u32>) -> Vec<CompactOp> {
    let g: &[u32] = match guard {
        Some(ref gv) => core::slice::from_ref(gv),
        None => &[],
    };
    (0..len)
        .rev()
        .map(|i| op(&[start + i], g, &[start + (i + 1) % len]))
        .collect()
}

#[test]
fn symbolic_leaf_matrix_hash_bit_identical_for_rel_le_8() {
    let mut checked = 0usize;
    for pid in 1u64..=600 {
        let nodes = decode(&n(pid), &Limits::d0(), None).unwrap();
        let ir = lower_tree(&nodes).unwrap();
        let Some(ops) = ir.flat_ops() else { continue };
        let Some(tt) = compile_leaf_matrix(ops, ir.width, 8) else {
            continue;
        };
        let sym = compile_leaf_matrix_symbolic(ops, ir.width, 8, MAX_BDD_NODES)
            .expect("symbolic compiler must succeed whenever rel <= 8");
        assert_eq!(tt.hash, sym.hash, "LeafMatrixHash mismatch on D0 PID {pid}");
        assert_eq!(tt, sym, "LeafMatrix ROBDD mismatch on D0 PID {pid}");
        checked += 1;
    }
    assert!(checked >= 200, "expected >= 200 D0 programs checked");

    // Stress crafted tricky intra-pass cases (self-target, clearing, redundant guards, rel=8)
    let crafted: Vec<(usize, Vec<CompactOp>)> = vec![
        (
            4,
            vec![
                op(&[1], &[0], &[2]),
                op(&[1], &[0, 3], &[2]),
                op(&[2], &[0], &[1]),
            ],
        ),
        (
            5,
            vec![
                op(&[0], &[1], &[0, 2]),
                op(&[2], &[3], &[4]),
                op(&[1], &[4], &[3]),
            ],
        ),
        (
            8,
            vec![
                op(&[0], &[1, 2], &[3]),
                op(&[3], &[4], &[5, 6]),
                op(&[5], &[6, 7], &[0]),
                op(&[2], &[0], &[7]),
            ],
        ),
    ];
    for (w, ops) in crafted {
        let tt = compile_leaf_matrix(&ops, w, 8).unwrap();
        let sym = compile_leaf_matrix_symbolic(&ops, w, 8, MAX_BDD_NODES).unwrap();
        assert_eq!(tt.hash, sym.hash);
        assert_eq!(tt, sym);
    }
}

#[test]
fn symbolic_leaf_matrix_scales_rel_9_to_32_with_literal_parity() {
    let budget = BitBudget::default();
    for rel in [9usize, 12, 16, 24, 32] {
        let w = rel + 2;
        // Build a 1-guard alternating erase cascade testing all `rel` guards sequentially
        // (CompactOp has <= 2 inline guards): token starts in `rel` and survives to the
        // final slot iff every guard `0..rel` is positive. ROBDD size is O(rel).
        let mut ops = Vec::with_capacity(rel * 2);
        let mut cur = rel as u32;
        let mut alt = (rel + 1) as u32;
        for g in 0..rel as u32 {
            ops.push(op(&[cur], &[g], &[alt]));
            ops.push(op(&[cur], &[], &[]));
            core::mem::swap(&mut cur, &mut alt);
        }
        let lm = compile_leaf_matrix(&ops, w, 64)
            .unwrap_or_else(|| panic!("symbolic ADD should compile rel={rel}"));
        assert!(lm.nodes.len() <= MAX_BDD_NODES);
        let ess = essential_vars(&lm);
        let expected_ess: Vec<u32> = (0..rel as u32).collect();
        assert_eq!(ess, expected_ess, "all {rel} guards must be essential");

        let region = region_from_flat_ops(ops, w);
        // Test diverse masks: all-ones, all-zeros, alternating, single-zero-in-conjunction.
        let test_masks: Vec<Vec<bool>> = vec![
            vec![true; w],
            vec![false; w],
            (0..w).map(|i| i % 2 == 0).collect(),
            (0..w).map(|i| i != rel / 2).collect(),
            (0..w).map(|i| i % 3 != 1).collect(),
        ];
        for mask in test_masks {
            let x: Vec<Nat> = (0..w)
                .map(|i| if mask[i] { n(3 + i as u64) } else { Nat::ZERO })
                .collect();
            let got = lm.eval_mask(&mask).mul_vec(&x, &budget).unwrap();
            let lit = eval_region_literal(&region, &x, &Nat::ONE, None, &budget).unwrap();
            assert_eq!(got, lit.values, "parity mismatch at rel={rel}");
        }
    }

    // Node cap abort returns None cleanly without panicking.
    let mut hard_ops = Vec::new();
    for i in 0..14u32 {
        hard_ops.push(op(&[i], &[i + 1], &[i + 2]));
    }
    assert!(compile_leaf_matrix_symbolic(&hard_ops, 16, 32, 64).is_none());
}

#[test]
fn leaf_algebra_compose_step_essential_vars_and_dead_port_normalization() {
    let budget = BitBudget::default();
    let w = 5;
    let ops_a = vec![op(&[0], &[1], &[2]), op(&[2], &[3], &[4])];
    let ops_b = vec![op(&[4], &[2], &[0, 1]), op(&[1], &[0], &[3])];
    let mut concat = ops_a.clone();
    concat.extend_from_slice(&ops_b);

    let lm_a = compile_leaf_matrix(&ops_a, w, 16).unwrap();
    let lm_b = compile_leaf_matrix(&ops_b, w, 16).unwrap();
    let lm_concat = compile_leaf_matrix(&concat, w, 16).unwrap();
    let lm_comp = compose_step(&lm_a, &lm_b, &budget, MAX_BDD_NODES)
        .unwrap()
        .expect("compose_step must succeed");

    assert_eq!(
        lm_comp.hash, lm_concat.hash,
        "compose_step must produce canonical ROBDD bit-identical to concatenated ops"
    );
    assert_eq!(lm_comp, lm_concat);

    // Verify self-composition (squaring) against 2-step literal evaluation across all 2^5 masks.
    let lm_sq = compose_step(&lm_a, &lm_a, &budget, MAX_BDD_NODES)
        .unwrap()
        .unwrap();
    let reg_a = region_from_flat_ops(ops_a, w);
    for mask in 0..(1usize << w) {
        let bits: Vec<bool> = (0..w).map(|i| ((mask >> i) & 1) != 0).collect();
        let x: Vec<Nat> = (0..w)
            .map(|i| if bits[i] { n(2 + i as u64) } else { Nat::ZERO })
            .collect();
        let got = lm_sq.eval_mask(&bits).mul_vec(&x, &budget).unwrap();
        let lit = eval_region_literal(&reg_a, &x, &n(2), None, &budget).unwrap();
        assert_eq!(got, lit.values, "square mismatch mask={mask:#b}");
    }

    // essential_vars excludes redundant guards
    let ops_red = vec![
        op(&[1], &[0], &[2]),
        op(&[1], &[0, 3], &[2]),
        op(&[2], &[0], &[1]),
    ];
    let lm_red = compile_leaf_matrix(&ops_red, 4, 8).unwrap();
    assert_eq!(essential_vars(&lm_red), vec![0]);

    // normalize_dead_ports collapses branches on zero inputs and dead outputs
    let lm_zero_in = restrict_zero_vars(&lm_red, &[0]);
    assert!(essential_vars(&lm_zero_in).is_empty());
    let lm_dead_out = normalize_dead_ports(&lm_red, &[], &[1, 2]);
    assert!(essential_vars(&lm_dead_out).is_empty());

    let lm_partial = normalize_dead_ports(&lm_comp, &[3], &[4]);
    let reg_cat = region_from_flat_ops(concat, w);
    for mask in 0..(1usize << w) {
        if ((mask >> 3) & 1) != 0 {
            continue;
        }
        let bits: Vec<bool> = (0..w).map(|i| ((mask >> i) & 1) != 0).collect();
        let x: Vec<Nat> = (0..w)
            .map(|i| if bits[i] { n(5 + i as u64) } else { Nat::ZERO })
            .collect();
        let got = lm_partial.eval_mask(&bits).mul_vec(&x, &budget).unwrap();
        let lit = eval_region_literal(&reg_cat, &x, &Nat::ONE, None, &budget).unwrap();
        for r in 0..4 {
            assert_eq!(got[r], lit.values[r], "dead_ports mismatch r={r}");
        }
        assert!(got[4].is_zero());
    }
}

#[test]
fn monomial_rigidity_and_support_nfa_mortality_soundness() {
    let budget = BitBudget::default();
    // 1. Nilpotent monomial chain: 0 -> 1 -> 2 -> 3 -> ∅ (mortal at depths 1, 2, 3, 4)
    let ops_mortal = vec![
        op(&[3], &[], &[]),
        op(&[2], &[], &[3]),
        op(&[1], &[], &[2]),
        op(&[0], &[], &[1]),
    ];
    let mat_mortal = NatMatrix::from_d0_ops(&ops_mortal, 4);
    let rig = MonomialRigidity::analyze_matrix(&mat_mortal);
    assert!(rig.is_monomial && rig.is_unit_monomial && rig.is_sub_permutation);
    assert_eq!(rig.mortal_depth, vec![Some(1), Some(2), Some(3), Some(4)]);
    let x0 = [n(5), n(7), n(9), n(11)];
    for v in 0..4 {
        assert!(!rig.proves_never(&x0, v));
    }
    let rep = analyze_d0_mortality(&ops_mortal, 4, &x0);
    assert_eq!(rep.global_mortal_depth, Some(4));
    assert!(!rep.must_pos_inv.test(0));
    let reg_m = region_from_flat_ops(ops_mortal, 4);
    let after4 = eval_region_literal(&reg_m, &x0, &n(4), None, &budget).unwrap();
    assert!(after4.values.iter().all(Nat::is_zero));

    // 2. Guarded D0 where v0 is a persistent positive self-loop and v1 drains conditionally:
    //    (0 | 0 -> 0) keeps v0 > 0 forever; (1 | 2 -> 3) drains v1 when v2 > 0.
    let ops_g = vec![
        op(&[0], &[0], &[0]),
        op(&[1], &[2], &[3]),
        op(&[3], &[], &[2]),
    ];
    let xg = [n(4), n(6), n(1), Nat::ZERO];
    assert!(prove_d0_never(&ops_g, 4, &xg, 0));
    assert!(!prove_d0_never(&ops_g, 4, &xg, 1));
    let mut gf = GuardFlowPlan::new(ops_g, 4);
    let r = gf.evaluate(&xg, &n(50), Some(0), &budget).unwrap();
    assert_eq!(r.first_zero, StopResult::Never);

    // 3. Differential soundness check across 100 D0 PIDs:
    //    Whenever `prove_d0_never` returns true, literal stepping MUST never hit zero on `sv`.
    for pid in 1u64..=100 {
        let ir = lower_tree(&decode(&n(pid), &Limits::d0(), None).unwrap()).unwrap();
        let Some(ops) = ir.flat_ops() else { continue };
        let init: Vec<Nat> = (0..ir.width).map(|i| n(2 + i as u64)).collect();
        for sv in 0..ir.width {
            if prove_d0_never(ops, ir.width, &init, sv) {
                let lit = eval_region_literal(&ir, &init, &n(60), Some(sv), &budget).unwrap();
                assert!(
                    !lit.terminated,
                    "SOUNDNESS VIOLATION on PID {pid} sv={sv}: prove_d0_never=true but hit zero at {:?}",
                    lit.first_zero
                );
            }
        }
    }
}

fn wake_fixture() -> (Vec<CompactOp>, Vec<Nat>) {
    // Case A: Exact `dormant_delta_d0_wake_T5183` from benchmarks/suites.py (width = 62)
    let (wake_src, mid, b_var, a_var, out_var, b_bak) = (56u32, 57, 58, 59, 60, 61);
    let mut ops_d = vec![
        op(&[a_var, b_var], &[], &[out_var, b_bak]),
        op(&[b_bak], &[], &[b_var]),
        op(&[wake_src], &[1, 15], &[mid]),
        op(&[mid], &[33], &[b_var]),
        op(&[mid], &[], &[wake_src]),
    ];
    ops_d.extend(cycle_ops(0, 14, None));
    ops_d.extend(cycle_ops(14, 18, None));
    ops_d.extend(cycle_ops(32, 24, None));
    let mut init_d = vec![Nat::ZERO; 62];
    (init_d[2], init_d[16], init_d[34]) = (Nat::ONE, Nat::ONE, Nat::ONE);
    (init_d[wake_src as usize], init_d[a_var as usize]) = (Nat::ONE, n(100));

    (ops_d, init_d)
}

fn crt_fixture() -> (Vec<CompactOp>, Vec<Nat>) {
    // Case B: Exact `dormant_delta_crt_1M_steps` from benchmarks/suites.py (width = 64)
    let crt_lens = [8u32, 10, 6, 8, 6, 8, 4, 6];
    let mut crt_offs = Vec::new();
    let mut cur_off = 0u32;
    for clen in crt_lens {
        crt_offs.push(cur_off);
        cur_off += clen;
    }
    let (w_c, t1, t2, t3, b_c, a_c, out_c, bbak_c) = (56u32, 57, 58, 59, 60, 61, 62, 63);
    let mut ops_c = vec![
        op(&[a_c, b_c], &[], &[out_c, bbak_c]),
        op(&[bbak_c], &[], &[b_c]),
        op(&[w_c], &[crt_offs[0] + 1, crt_offs[1] + 1], &[t1]),
    ];
    ops_c.extend(cycle_ops(crt_offs[2], crt_lens[2], Some(t1)));
    ops_c.extend(cycle_ops(crt_offs[3], crt_lens[3], Some(t1)));
    ops_c.push(op(&[t1], &[crt_offs[2] + 1, crt_offs[3] + 1], &[t2]));
    ops_c.extend(cycle_ops(crt_offs[4], crt_lens[4], Some(t2)));
    ops_c.extend(cycle_ops(crt_offs[5], crt_lens[5], Some(t2)));
    ops_c.push(op(&[t2], &[crt_offs[4] + 1, crt_offs[5] + 1], &[t3]));
    ops_c.extend(cycle_ops(crt_offs[6], crt_lens[6], Some(t3)));
    ops_c.extend(cycle_ops(crt_offs[7], crt_lens[7], Some(t3)));
    ops_c.push(op(&[t3], &[crt_offs[6] + 1, crt_offs[7] + 1], &[b_c]));
    ops_c.push(op(&[t3], &[], &[w_c]));
    ops_c.push(op(&[t2], &[], &[w_c]));
    ops_c.push(op(&[t1], &[], &[w_c]));
    ops_c.extend(cycle_ops(crt_offs[0], crt_lens[0], None));
    ops_c.extend(cycle_ops(crt_offs[1], crt_lens[1], None));

    let mut init_c = vec![Nat::ZERO; 64];
    for &off in &crt_offs {
        init_c[(off + 2) as usize] = Nat::ONE;
    }
    (init_c[w_c as usize], init_c[a_c as usize]) = (Nat::ONE, n(25));

    (ops_c, init_c)
}

// Compare the whole region, including independent cycles, at the exact STOP date.
// The literal checkpoint is just before wake and neither STOP variable has fired yet.
fn check_wake_window(
    ops: Vec<CompactOp>,
    initial: Vec<Nat>,
    checkpoint: Vec<Nat>,
    wake: u64,
    drain: u64,
) {
    let ir = region_from_flat_ops(ops, initial.len());
    let mut pool = Pool::default();
    let budget = pool.config().bit_budget;
    let a = ir.width - 3;
    let start = wake - 1;
    let stop = wake + drain;
    for sv in [Some(a), None, Some(56)] {
        for t in [
            start,
            wake,
            wake + 1,
            wake + 8,
            wake + 9,
            stop - 1,
            stop,
            stop + 1,
        ] {
            let mut expected =
                eval_region_literal(&ir, &checkpoint, &n(t - start), sv, &budget).unwrap();
            expected.steps = expected.steps.add_u64(start);
            expected.first_zero = match expected.first_zero {
                StopResult::Found(k) => StopResult::Found(k.add_u64(start)),
                StopResult::UpTo(k) => StopResult::UpTo(k.add_u64(start)),
                StopResult::Never => StopResult::Never,
            };
            // The D0 orbit can certify the next zero beyond the horizon.
            // Verify that exact date by executing the next pass as well.
            if sv == Some(56) && t == start {
                let next = eval_region_literal(&ir, &checkpoint, &Nat::ONE, sv, &budget).unwrap();
                assert_eq!(next.first_zero, StopResult::Found(Nat::ONE));
                expected.first_zero = StopResult::Found(n(wake));
            }
            let actual = pool.evaluate(&ir, &initial, &n(t), sv).unwrap();
            assert_eq!(actual, expected, "wake={wake}, horizon={t}, stop={sv:?}");
        }
    }

    // Same support, different magnitudes. Drain in 13 passes with a partial last payment.
    let mut changed = initial.clone();
    let mut before = checkpoint;
    let rate = Nat::from_u128(1u128 << 70);
    for state in [&mut changed, &mut before] {
        state[56] = rate.clone();
        state[a] = Nat::from_u128((12u128 << 70) + 17);
    }
    let (_, hits, _) = pool.l0_plan_cache_stats();
    for sv in [None, Some(a)] {
        let expected = eval_region_literal(&ir, &before, &n(21), sv, &budget).unwrap();
        let actual = pool.evaluate(&ir, &changed, &n(start + 21), sv).unwrap();
        assert_eq!(actual.values, expected.values);
        assert_eq!(actual.steps, expected.steps.add_u64(start));
        assert_eq!(actual.terminated, expected.terminated);
        assert_eq!(
            actual.first_zero,
            if sv.is_some() {
                StopResult::Found(n(wake + 13))
            } else {
                StopResult::Never
            }
        );
    }
    assert!(pool.l0_plan_cache_stats().1 > hits);
}

#[test]
fn cached_wake_tail_matches_literal_state_and_stop_offsets() {
    let (ops, initial) = wake_fixture();
    let ir = region_from_flat_ops(ops.clone(), 62);
    let checkpoint =
        eval_region_literal(&ir, &initial, &n(5082), None, &BitBudget::default()).unwrap();
    check_wake_window(ops, initial, checkpoint.values, 5083, 100);
}

#[test]
fn cached_crt_tail_matches_independent_checkpoint() {
    let (ops, initial) = crt_fixture();
    // Descending cycles skip slot 0. The first pair gates before rotating;
    // each subsequent pair gates after rotating, on tick -1 modulo its period.
    let wake = 63 * (35 * (35 * (15 - 1) - 1) - 1);
    assert_eq!(wake, 1_078_182);
    // Before the successful pass, the first pair occupies position 1 and
    // the three guarded pairs occupy their last positions.
    let mut checkpoint = vec![Nat::ZERO; 64];
    for i in [1, 9, 23, 31, 37, 45, 49, 55, 56] {
        checkpoint[i] = Nat::ONE;
    }
    checkpoint[61] = n(25);
    check_wake_window(ops, initial, checkpoint, wake, 25);
}

#[test]
fn cached_wake_tail_stays_resident_under_32_kib() {
    for ((ops, mut input), a, wake) in [(wake_fixture(), 59, 5083), (crt_fixture(), 61, 1_078_182)]
    {
        let ir = region_from_flat_ops(ops, input.len());
        let mut pool = Pool::new(PoolConfig {
            max_ram_bytes: 32 * 1024,
            ..PoolConfig::default()
        });
        let mut resident = None;
        for amount in 20..36 {
            input[a] = n(amount);
            let result = pool.evaluate(&ir, &input, &n(wake + 100), Some(a)).unwrap();
            assert_eq!(result.first_zero, StopResult::Found(n(wake + amount)));
            assert_eq!(result.values[a + 1], n(amount));
            let stats = pool.stats();
            assert_eq!(
                (stats.matrix_entries, stats.support_entries, stats.evictions),
                (0, 0, 0)
            );
            let usage = (stats.tracked_bytes, pool.l0_plan_cache_stats().2);
            assert_eq!(*resident.get_or_insert(usage), usage);
        }
    }
}

#[test]
fn cached_residual_deletion_cannot_hide_a_transient_overflow() {
    // The disabled bridge splits the drain from a sibling that accumulates 256
    // on pass 1 and deletes it on pass 2, when the drain hits STOP.
    let ops = vec![
        op(&[0, 5], &[], &[3]),
        op(&[2], &[], &[]),
        op(&[0], &[], &[2]),
        op(&[1], &[], &[2]),
        op(&[3, 4], &[], &[6]),
        op(&[6], &[], &[4]),
    ];
    let ir = region_from_flat_ops(ops, 7);
    let budget = BitBudget {
        max_value_bits: Some(8),
        ..BitBudget::default()
    };
    let mut pool = Pool::new(PoolConfig {
        bit_budget: budget,
        ..PoolConfig::default()
    });
    for a in [254, 255, 254] {
        let input = [n(a), n(1), n(0), n(2), n(1), n(0), n(0)];
        for (horizon, sv) in [(9, Some(3)), (9, None), (100, None)] {
            let actual = pool.evaluate(&ir, &input, &n(horizon), sv);
            let literal = eval_region_literal(&ir, &input, &n(horizon), sv, &budget);
            if a == 255 {
                assert!(matches!(literal, Err(EvalError::Budget(_))));
                assert!(matches!(actual, Err(EvalError::Budget(_))));
            } else {
                assert_eq!(actual.unwrap(), literal.unwrap());
            }
        }
    }
}

#[test]
fn cached_wake_tail_checks_output_budget_and_survives_eviction() {
    let (ops, mut initial) = wake_fixture();
    let ir = region_from_flat_ops(ops, 62);
    let budget = BitBudget {
        max_value_bits: Some(64),
        ..BitBudget::default()
    };
    for max_ram_bytes in [1, PoolConfig::default().max_ram_bytes] {
        let mut pool = Pool::new(PoolConfig {
            bit_budget: budget,
            max_ram_bytes,
            ..PoolConfig::default()
        });
        // The accumulated output crosses the 64-bit limit on active pass 13.
        for output in [1, u64::MAX - 12, 1] {
            initial[60] = n(output);
            let result = pool.evaluate(&ir, &initial, &n(5200), Some(59));
            if output == 1 {
                let literal =
                    eval_region_literal(&ir, &initial, &n(5200), Some(59), &budget).unwrap();
                assert_eq!(result.unwrap(), literal);
            } else {
                assert!(matches!(result, Err(EvalError::Budget(_))));
            }
            assert!(pool.stats().tracked_bytes <= max_ram_bytes);
        }
        if max_ram_bytes == 1 {
            assert!(pool.stats().evictions > 0);
            assert_eq!(pool.l0_plan_cache_stats().0, 0);
        }
    }
}

#[test]
fn persistent_guard_flow_dormant_benchmarks_parity_and_value_generality() {
    let budget = BitBudget::default();

    let (ops_d, init_d) = wake_fixture();
    let (wake_src, b_var, a_var, out_var, b_bak) = (56u32, 58, 59, 60, 61);
    let d0_only_d: Vec<CompactOp> = ops_d.iter().copied().filter(|o| !o.is_delta()).collect();
    assert!(is_sum_non_increasing(&d0_only_d));

    // Call 1 (cold), Call 2 (populates DormantJumpSummary), Call 3 (hits jump cache)
    let r1 = eval_l0_collaborative(
        &ops_d,
        62,
        &init_d,
        &n(6000),
        Some(a_var as usize),
        &budget,
        true,
    )
    .unwrap();
    let r2 = eval_l0_collaborative(
        &ops_d,
        62,
        &init_d,
        &n(6000),
        Some(a_var as usize),
        &budget,
        true,
    )
    .unwrap();
    let r3 = eval_l0_collaborative(
        &ops_d,
        62,
        &init_d,
        &n(6000),
        Some(a_var as usize),
        &budget,
        true,
    )
    .unwrap();
    for r in [&r1, &r2, &r3] {
        assert!(r.terminated && r.steps == n(5183) && r.values[out_var as usize] == n(100));
    }

    // Value-generality test: DIFFERENT numeric values with same positivity mask (including BigInt!)
    let mut init_big = init_d.clone();
    let big_a = Nat::from_u128((1u128 << 70) + 17);
    init_big[wake_src as usize] = n(7);
    init_big[a_var as usize] = big_a.clone();
    let rb = eval_l0_collaborative(
        &ops_d,
        62,
        &init_big,
        &Nat::from_u128(1u128 << 80),
        Some(a_var as usize),
        &budget,
        true,
    )
    .unwrap();
    // Wakes at 5083 with b_var = 7, then drains big_a by 7 per step -> ceil(big_a / 7) steps!
    let expected_drain = big_a.add_u64(6).div_rem_u64(7).0;
    assert!(rb.terminated);
    assert_eq!(rb.steps, expected_drain.add_u64(5083));
    assert_eq!(rb.values[out_var as usize], big_a);

    let (ops_c, init_c) = crt_fixture();
    let (a_c, out_c) = (61u32, 62);
    let c1 = eval_l0_collaborative(
        &ops_c,
        64,
        &init_c,
        &n(1_200_000),
        Some(a_c as usize),
        &budget,
        true,
    )
    .unwrap();
    let c2 = eval_l0_collaborative(
        &ops_c,
        64,
        &init_c,
        &n(1_200_000),
        Some(a_c as usize),
        &budget,
        true,
    )
    .unwrap();
    let c3 = eval_l0_collaborative(
        &ops_c,
        64,
        &init_c,
        &n(1_200_000),
        Some(a_c as usize),
        &budget,
        true,
    )
    .unwrap();
    for c in [&c1, &c2, &c3] {
        assert!(c.terminated && c.steps == n(1_078_207) && c.values[out_c as usize] == n(25));
    }

    // Verify PersistentGuardFlow directly records jump_hits >= 1 on warm calls!
    let mut pgf = PersistentGuardFlow::new(
        ops_d.clone(),
        62,
        vec![op(&[a_var, b_var], &[], &[out_var, b_bak])],
        Some(smallvec::smallvec![(1u64 << a_var) | (1u64 << b_var)]),
    );
    let dummy_pred = |_: &[CompactOp], _: usize, _: &blind_core::d0::MaskKey| false;
    let p1 = pgf
        .evaluate_dormant(&init_d, &n(6000), Some(a_var as usize), &budget, dummy_pred)
        .unwrap();
    let p2 = pgf
        .evaluate_dormant(&init_d, &n(6000), Some(a_var as usize), &budget, dummy_pred)
        .unwrap();
    let p3 = pgf
        .evaluate_dormant(&init_d, &n(6000), Some(a_var as usize), &budget, dummy_pred)
        .unwrap();
    assert_eq!(p1.eval.steps, n(5083));
    assert_eq!(p2, p1);
    assert_eq!(p3, p1);
    assert_eq!(pgf.jump_hits, 1);
    assert_eq!(pgf.jumps.len(), 1);

    // Warm release-mode latency report (observable with `--nocapture`).
    let iters = 50u32;
    let t_wake = std::time::Instant::now();
    for _ in 0..iters {
        let r = eval_l0_collaborative(
            &ops_d,
            62,
            &init_d,
            &n(6000),
            Some(a_var as usize),
            &budget,
            true,
        )
        .unwrap();
        assert_eq!(r.steps, n(5183));
    }
    let wake_us = t_wake.elapsed().as_micros() as u64 / u64::from(iters);

    let t_crt = std::time::Instant::now();
    for _ in 0..iters {
        let c = eval_l0_collaborative(
            &ops_c,
            64,
            &init_c,
            &n(1_200_000),
            Some(a_c as usize),
            &budget,
            true,
        )
        .unwrap();
        assert_eq!(c.steps, n(1_078_207));
    }
    let crt_us = t_crt.elapsed().as_micros() as u64 / u64::from(iters);
    let t_pgf = std::time::Instant::now();
    for _ in 0..iters {
        let p = pgf
            .evaluate_dormant(&init_d, &n(6000), Some(a_var as usize), &budget, dummy_pred)
            .unwrap();
        assert_eq!(p.eval.steps, n(5083));
    }
    let pgf_us = t_pgf.elapsed().as_micros() as u64 / u64::from(iters);
    eprintln!(
        "[wave19-bench] dormant_delta_d0_wake_T5183={wake_us}us/call (dormant_only={pgf_us}us), dormant_delta_crt_1M_steps={crt_us}us/call"
    );

    // Also verify Pool::evaluate (`L0PlanCache` -> `eval_dormant_cached` -> PersistentGuardFlow)
    let mut pool = Pool::default();
    let reg_d = region_from_flat_ops(ops_d.clone(), 62);
    let reg_c = region_from_flat_ops(ops_c.clone(), 64);
    for _ in 0..3 {
        let pd = pool
            .evaluate(&reg_d, &init_d, &n(6000), Some(a_var as usize))
            .unwrap();
        assert!(pd.terminated && pd.steps == n(5183) && pd.values[out_var as usize] == n(100));
        let pc = pool
            .evaluate(&reg_c, &init_c, &n(1_200_000), Some(a_c as usize))
            .unwrap();
        assert!(pc.terminated && pc.steps == n(1_078_207) && pc.values[out_c as usize] == n(25));
    }
    let tp_d = std::time::Instant::now();
    for _ in 0..iters {
        let pd = pool
            .evaluate(&reg_d, &init_d, &n(6000), Some(a_var as usize))
            .unwrap();
        assert_eq!(pd.steps, n(5183));
    }
    let pool_wake_us = tp_d.elapsed().as_micros() as u64 / u64::from(iters);
    let tp_c = std::time::Instant::now();
    for _ in 0..iters {
        let pc = pool
            .evaluate(&reg_c, &init_c, &n(1_200_000), Some(a_c as usize))
            .unwrap();
        assert_eq!(pc.steps, n(1_078_207));
    }
    let pool_crt_us = tp_c.elapsed().as_micros() as u64 / u64::from(iters);
    eprintln!(
        "[wave19-pool-bench] Pool::evaluate wake={pool_wake_us}us/call, crt_1M={pool_crt_us}us/call"
    );
}

#[test]
fn persistent_guard_flow_non_injective_respects_bit_budget() {
    // A dormant D0 phase that runs a 39-step cycle before merging v40 and v41 into v42
    // (non-injective sub-stochastic routing). Verify tight BitBudget catches overflow!
    // Note: in `cycle_ops(0, 40)`, slot 0 is cleared at the end of the pass; test slot 2
    // starting from slot 3 (39 steps around 3->4->...->39->0->1->2).
    let mut ops = cycle_ops(0, 40, None);
    ops.push(op(&[40], &[2], &[42]));
    ops.push(op(&[41], &[2], &[42]));
    let delta_ops = vec![op(&[42, 43], &[], &[44])];
    let mut pgf = PersistentGuardFlow::new(
        ops,
        45,
        delta_ops,
        Some(smallvec::smallvec![(1u64 << 42) | (1u64 << 43)]),
    );
    let dummy_pred = |_: &[CompactOp], _: usize, _: &blind_core::d0::MaskKey| false;
    let mut init_small = vec![Nat::ZERO; 45];
    init_small[3] = Nat::ONE;
    init_small[40] = n(3);
    init_small[41] = n(5);
    init_small[43] = n(10);
    let generous = BitBudget::default();
    let r1 = pgf
        .evaluate_dormant(&init_small, &n(200), None, &generous, dummy_pred)
        .unwrap();
    let r2 = pgf
        .evaluate_dormant(&init_small, &n(200), None, &generous, dummy_pred)
        .unwrap();
    let r3 = pgf
        .evaluate_dormant(&init_small, &n(200), None, &generous, dummy_pred)
        .unwrap();
    assert_eq!(r1.eval.values[42], n(8));
    assert_eq!(r2, r1);
    assert_eq!(r3, r1);
    assert_eq!(pgf.jump_hits, 1);

    // Now test with huge values that exceed a tight 64-bit budget when summed:
    let mut init_big = init_small.clone();
    init_big[40] = Nat::from_u64(u64::MAX);
    init_big[41] = Nat::from_u64(u64::MAX);
    let tight = BitBudget {
        max_value_bits: Some(64),
        ..BitBudget::default()
    };
    let err = pgf.evaluate_dormant(&init_big, &n(200), None, &tight, dummy_pred);
    assert!(
        err.is_err(),
        "non-injective merge exceeding BitBudget must error, not bypass"
    );
}

#[test]
fn guard_flow_predicate_entry_trigger_cycle_stop_and_crt_smoke() {
    let budget = BitBudget::default();
    // 1. Predicate entry + trigger cycle stop (moved from d0/guard_flow.rs)
    let mut ops = cycle_ops(0, 6, None);
    ops.push(op(&[6], &[5], &[7]));
    let mut gf = GuardFlowPlan::new(ops, 8);
    let mut init = vec![Nat::ZERO; 8];
    init[0] = Nat::ONE;
    init[6] = n(5);
    let pred = |m: &blind_core::d0::MaskKey| m.test(7);
    let res = gf
        .evaluate_until_predicate(&init, &n(100), None, &budget, pred)
        .unwrap();
    assert!(res.triggered);
    assert_eq!(res.eval.steps, n(5));
    assert_eq!(res.eval.values[7], n(5));

    // 2. Two coprime independent cycles (lengths 5 and 7) synchronizing via CRT guard at step 35
    let mut ops_crt = cycle_ops(0, 5, None);
    ops_crt.extend(cycle_ops(5, 7, None));
    ops_crt.push(op(&[12], &[4, 11], &[13]));
    let mut gf_crt = GuardFlowPlan::new(ops_crt.clone(), 14);
    let mut init_crt = vec![Nat::ZERO; 14];
    init_crt[0] = Nat::ONE;
    init_crt[5] = Nat::ONE;
    init_crt[12] = n(9);
    let got = gf_crt
        .evaluate(&init_crt, &n(100), Some(12), &budget)
        .unwrap();
    let reg = region_from_flat_ops(ops_crt, 14);
    let lit = eval_region_literal(&reg, &init_crt, &n(100), Some(12), &budget).unwrap();
    assert_eq!(got.values, lit.values);
    assert_eq!(got.steps, lit.steps);
    assert_eq!(got.first_zero, lit.first_zero);
}
