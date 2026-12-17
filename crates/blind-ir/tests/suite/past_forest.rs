//! Wave 62A integration & parity verification suite for the "Forest of the Past" (`P^{-1}`)
//! exact concrete inversion, symbolic cone pullback, and backward halting basin saturation engine.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::past::{
    box_goe_permille, compute_backward_basin, cone_subsumes, has_concrete_predecessor,
    inv_prog_concrete, is_conservative_ops, is_symbolic_garden_of_eden, past_ancestor_tree,
    pullback_op, pullback_prog, state_in_basin, step_ops_nat, InDegreeKind, PastCone, PastExpr,
    MAX_PAST_VARS,
};
use blind_ir::{lower_tree, CompactOp};
use rustc_hash::{FxHashMap, FxHashSet};

fn decode_l0(pid: u64) -> (Vec<CompactOp>, usize) {
    let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).expect("decode L0 PID");
    let ir = lower_tree(&tree).expect("lower L0 tree");
    let ops = ir.flat_ops().expect("L0 is flat").to_vec();
    (ops, ir.width)
}

fn nat_vec(vals: &[u64]) -> Vec<Nat> {
    vals.iter().copied().map(Nat::from_u64).collect()
}

fn enumerate_box(width: usize, bound: u64) -> Vec<Vec<Nat>> {
    let side = bound + 1;
    let total = side.pow(width as u32);
    let mut out = Vec::with_capacity(total as usize);
    for idx in 0..total {
        let mut rem = idx;
        let mut v = Vec::with_capacity(width);
        for _ in 0..width {
            v.push(Nat::from_u64(rem % side));
            rem /= side;
        }
        out.push(v);
    }
    out
}

/// Test 1: 100% forward-verified concrete inversion + box completeness across 180 real L0 PIDs
/// (both conservative and sink programs).
#[test]
fn concrete_inversion_soundness_and_completeness_across_180_l0_pids() {
    let mut conservative_pids = 0usize;
    let mut sink_pids = 0usize;
    let mut total_pairs_verified = 0usize;
    let mut total_states_checked = 0usize;
    let mut total_goe_found = 0usize;
    let mut total_finite_found = 0usize;
    let mut total_infinite_found = 0usize;

    // Sample 180 diverse L0 PIDs spanning small, medium, and larger multi-op/delta/guarded programs.
    let mut pids: Vec<u64> = (1u64..=140).collect();
    for k in 0..40u64 {
        pids.push(300 + k * 73);
    }

    for pid in pids {
        let (ops, width) = decode_l0(pid);
        if is_conservative_ops(&ops) {
            conservative_pids += 1;
        } else {
            sink_pids += 1;
        }

        // Choose exhaustive box bound so total states <= 256 per PID.
        let bound: u64 = match width {
            0..=2 => 4,
            3 => 3,
            4 => 2,
            _ => 1,
        };

        let box_states = enumerate_box(width, bound);

        // Build exact forward map on box_states to verify completeness.
        let mut forward_map: FxHashMap<Vec<Nat>, Vec<Vec<Nat>>> = FxHashMap::default();
        for x in &box_states {
            let y = step_ops_nat(&ops, x);
            forward_map.entry(y).or_default().push(x.clone());
        }

        for y in &box_states {
            let info = inv_prog_concrete(&ops, width, y, 256);
            total_states_checked += 1;

            // Soundness: every returned predecessor MUST step forward to y, and be unique.
            let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
            for p in &info.predecessors {
                assert_eq!(p.len(), width);
                assert!(
                    seen.insert(p.clone()),
                    "duplicate predecessor {p:?} for PID {pid} y={y:?}"
                );
                let stepped = step_ops_nat(&ops, p);
                assert_eq!(
                    stepped, *y,
                    "soundness failure for PID {pid}: P({p:?}) = {stepped:?} != {y:?}"
                );
                total_pairs_verified += 1;
            }

            // Consistency between `has_concrete_predecessor` and `inv_prog_concrete`.
            assert_eq!(
                has_concrete_predecessor(&ops, width, y),
                info.kind != InDegreeKind::GardenOfEden,
                "has_concrete_predecessor mismatch for PID {pid} y={y:?}"
            );

            match info.kind {
                InDegreeKind::GardenOfEden => {
                    total_goe_found += 1;
                    assert!(info.predecessors.is_empty());
                    assert_eq!(info.exact_count, Some(0));
                    assert!(
                        !forward_map.contains_key(y),
                        "GoE false positive for PID {pid} y={y:?}: forward witnesses {:?}",
                        forward_map.get(y)
                    );
                }
                InDegreeKind::Finite => {
                    total_finite_found += 1;
                    assert!(!info.predecessors.is_empty());
                    if !info.truncated {
                        assert_eq!(info.exact_count, Some(info.predecessors.len() as u64));
                        // Completeness: EVERY x in box with P(x) == y MUST appear in predecessors!
                        if let Some(expected_xs) = forward_map.get(y) {
                            for x in expected_xs {
                                assert!(
                                    seen.contains(x),
                                    "completeness failure for PID {pid} y={y:?}: missing {x:?}"
                                );
                            }
                        }
                    }
                }
                InDegreeKind::InfiniteRay => {
                    total_infinite_found += 1;
                    assert!(
                        info.has_sink_op,
                        "InfiniteRay without sink op on PID {pid} y={y:?}"
                    );
                    assert!(!info.predecessors.is_empty());
                    assert_eq!(info.exact_count, None);
                    assert!(info.truncated);
                }
                InDegreeKind::Unknown => {
                    panic!("flat inv_prog_concrete must not return Unknown for PID {pid} y={y:?}");
                }
            }
        }
    }

    assert!(conservative_pids >= 30, "expected >= 30 conservative PIDs");
    assert!(sink_pids >= 30, "expected >= 30 sink PIDs");
    assert!(
        total_pairs_verified >= 5_000,
        "expected >= 5000 verified (p,y) pairs, got {total_pairs_verified}"
    );
    assert!(total_states_checked >= 5_000);
    assert!(total_goe_found > 0);
    assert!(total_finite_found > 0);
    assert!(total_infinite_found > 0);
    eprintln!(
        "[w62a concrete] pids=180 (conservative={conservative_pids}, sink={sink_pids}) states={total_states_checked} pairs={total_pairs_verified} goe={total_goe_found} finite={total_finite_found} inf={total_infinite_found}"
    );
}

/// Test 2: Tricky interacting-sink edge cases, pure delta sinks, BigInt states, ancestor trees,
/// and exact `box_goe_permille`.
#[test]
fn concrete_edge_cases_interacting_sinks_trees_and_bigint() {
    // Case A: Interacting BOUNDED sink:
    // op_0 = (1 || 3), op_1 = (0 || 1, 2), op_2 = (1 || )
    // P'(x) = (0, 0, x2 + x0, x3 + x1). For y = [0, 0, 5, 0], exact pre-image is
    // {[d, 0, 5-d, 0] : 0 <= d <= 5} -> EXACTLY 6 predecessors (Finite, NOT InfiniteRay!).
    let ops_bounded_sink = vec![
        CompactOp::from_slices(&[1], &[], &[3]),
        CompactOp::from_slices(&[0], &[], &[1, 2]),
        CompactOp::from_slices(&[1], &[], &[]),
    ];
    let y_a = nat_vec(&[0, 0, 5, 0]);
    let info_a = inv_prog_concrete(&ops_bounded_sink, 4, &y_a, 64);
    assert_eq!(info_a.kind, InDegreeKind::Finite);
    assert_eq!(info_a.exact_count, Some(6));
    assert!(!info_a.truncated);
    assert_eq!(info_a.predecessors.len(), 6);
    for p in &info_a.predecessors {
        assert_eq!(step_ops_nat(&ops_bounded_sink, p), y_a);
    }

    // Case B: Interacting EVEN-PARITY INFINITE sink:
    // op_0 = (1||3), op_1 = (2||4), op_2 = (0||1,2), op_3 = (1||2), op_4 = (2||)
    // P''(x) = (0, 0, 0, x3 + x1, x4 + x2).
    // Pre-image of [0,0,0,0,0] is {[m, 0, 0, 0, 0] : m >= 0} (InfiniteRay, even d=2m only!).
    let ops_even_sink = vec![
        CompactOp::from_slices(&[1], &[], &[3]),
        CompactOp::from_slices(&[2], &[], &[4]),
        CompactOp::from_slices(&[0], &[], &[1, 2]),
        CompactOp::from_slices(&[1], &[], &[2]),
        CompactOp::from_slices(&[2], &[], &[]),
    ];
    let y_b = nat_vec(&[0, 0, 0, 0, 0]);
    let info_b = inv_prog_concrete(&ops_even_sink, 5, &y_b, 8);
    assert_eq!(info_b.kind, InDegreeKind::InfiniteRay);
    assert_eq!(info_b.exact_count, None);
    assert!(info_b.predecessors.len() >= 4);
    for p in &info_b.predecessors {
        assert_eq!(step_ops_nat(&ops_even_sink, p), y_b);
    }

    // Case C: Pure delta sink (0, 1 || ) on y = [0, 3] -> InfiniteRay {[d, 3+d] : d >= 0}.
    let ops_delta_sink = vec![CompactOp::from_slices(&[0, 1], &[], &[])];
    let info_c = inv_prog_concrete(&ops_delta_sink, 2, &nat_vec(&[0, 3]), 6);
    assert_eq!(info_c.kind, InDegreeKind::InfiniteRay);
    assert_eq!(info_c.predecessors.len(), 6);
    for p in &info_c.predecessors {
        assert_eq!(step_ops_nat(&ops_delta_sink, p), nat_vec(&[0, 3]));
    }
    // And y = [2, 3] is Garden of Eden!
    let info_c_goe = inv_prog_concrete(&ops_delta_sink, 2, &nat_vec(&[2, 3]), 6);
    assert_eq!(info_c_goe.kind, InDegreeKind::GardenOfEden);
    assert_eq!(info_c_goe.exact_count, Some(0));

    // Case D: BigInt (> u64::MAX) exact 1-op inversion without iterating 2^64 times!
    let huge = Nat::from_u128(u128::from(u64::MAX) + 1_000_000);
    let ops_big = vec![CompactOp::from_slices(&[0], &[], &[1])];
    let y_big = vec![Nat::ZERO, huge.clone()];
    let info_big = inv_prog_concrete(&ops_big, 2, &y_big, 5);
    assert_eq!(info_big.kind, InDegreeKind::Finite);
    assert!(info_big.truncated);
    assert_eq!(info_big.predecessors.len(), 5);
    for p in &info_big.predecessors {
        assert_eq!(step_ops_nat(&ops_big, p), y_big);
    }

    // Case E: Ancestor tree saturation on a finite conservative halting program:
    // (0 || 1) -> halts in 1 step from any [k, m] with k > 0 into [0, k+m].
    // Ancestors of [0, 3] with stop_var = Some(0): depth 0 = {[0,3]}, depth 1 = {[1,2],[2,1],[3,0]},
    // depth 2 = empty (all depth-1 states have x[0] > 0 so they are GoE under (0||1)!).
    let tree = past_ancestor_tree(&ops_big, 2, &nat_vec(&[0, 3]), 5, 100, Some(0));
    assert!(tree.saturated);
    assert!(!tree.hit_infinite_ray);
    assert_eq!(tree.layer_counts, vec![1, 3]);
    assert_eq!(tree.total_nodes, 4);

    // Case F: Exact `box_goe_permille` on (0 || 1) over [0..=3]^2 (16 states):
    // Reachable states have y[0] == 0 (4 states); GoE states have y[0] > 0 (12 states) -> 750 permille.
    let (permille, is_cons) = box_goe_permille(&ops_big, 2, 3);
    assert!(is_cons);
    assert_eq!(permille, 750);

    // Non-conservative box check on wide w = 5 (sampling branch):
    let (perm_wide, is_cons_wide) = box_goe_permille(&ops_even_sink, 5, 3);
    assert!(!is_cons_wide);
    assert!(perm_wide <= 1000 && perm_wide > 0);
}

/// Test 3: 100% symbolic pullback soundness AND completeness parity across 60 real L0 programs
/// and multiple post-cones C over `[0..=bound]^w`.
#[test]
fn symbolic_pullback_exact_parity_across_60_l0_programs() {
    let mut programs_verified = 0usize;
    let mut cone_checks_verified = 0usize;
    let mut point_checks_verified = 0usize;
    let mut goe_cones_verified = 0usize;

    let mut pids: Vec<u64> = Vec::new();
    for pid in 1u64..=5_000 {
        let (ops, width) = decode_l0(pid);
        if (2..=4).contains(&width) && !ops.is_empty() {
            pids.push(pid);
            if pids.len() >= 60 {
                break;
            }
        }
    }
    // Also add 10 width-5 L0 programs (checked over [0..=2]^5 = 243 points each) for extra coverage!
    let mut w5_added = 0usize;
    for pid in 1u64..=5_000 {
        let (ops, width) = decode_l0(pid);
        if width == 5 && !ops.is_empty() {
            pids.push(pid);
            w5_added += 1;
            if w5_added >= 10 {
                break;
            }
        }
    }
    assert!(pids.len() >= 70);

    for pid in pids {
        let (ops, width) = decode_l0(pid);
        let bound: u64 = match width {
            2 => 4,
            3 => 4,
            4 => 3,
            _ => 2,
        };
        let box_states = enumerate_box(width, bound);

        // Build diverse post-cones C(y):
        // 1. y[0] == 0
        // 2. y[0] > 0
        // 3. y[0] > 0 && y[1] > 0 (often Garden of Eden for 2-source/1-source ops!)
        // 4. y[1] - y[0] >= 0 (mixed inequality!)
        // 5. y[0] - y[1] > 0 (strict inequality!)
        let mut test_cones: Vec<PastCone> = vec![
            PastCone::with_zero_var(width, 0),
            PastCone::with_pos_var(width, 0),
            PastCone {
                k: width,
                zero_mask: 0,
                pos_mask: 0b11,
                ineqs: smallvec::SmallVec::new(),
            },
        ];
        let diff_1_0 = PastExpr::unit(1).sub(&PastExpr::unit(0), width).unwrap();
        if let Some(c) = PastCone::full_nonneg(width)
            .with_ineq(diff_1_0, false)
            .unwrap()
        {
            test_cones.push(c);
        }
        let diff_0_1 = PastExpr::unit(0).sub(&PastExpr::unit(1), width).unwrap();
        if let Some(c) = PastCone::full_nonneg(width)
            .with_ineq(diff_0_1, true)
            .unwrap()
        {
            test_cones.push(c);
        }

        for cone in &test_cones {
            let pre_cones = pullback_prog(&ops, core::slice::from_ref(cone), 256)
                .expect("pullback_prog within budget on L0 PID");

            if pre_cones.is_empty() {
                assert!(is_symbolic_garden_of_eden(&ops, width, cone));
                goe_cones_verified += 1;
            } else {
                assert!(!is_symbolic_garden_of_eden(&ops, width, cone));
            }

            // Verify EXACT IFF parity on every point in the box!
            for x in &box_states {
                let y = step_ops_nat(&ops, x);
                let forward_in_c = cone.contains_nat(&y);
                let pullback_has_x = pre_cones.iter().any(|pc| pc.contains_nat(x));
                assert_eq!(
                    pullback_has_x, forward_in_c,
                    "SYMBOLIC PARITY MISMATCH on PID {pid} x={x:?} y={y:?}\npost_cone={cone:?}\npre_cones={pre_cones:?}"
                );
                point_checks_verified += 1;
            }
            cone_checks_verified += 1;
        }
        programs_verified += 1;
    }

    assert_eq!(programs_verified, 70);
    assert!(cone_checks_verified >= 350);
    assert!(point_checks_verified >= 30_000);
    assert!(goe_cones_verified > 0);
    eprintln!(
        "[w62a symbolic] programs={programs_verified} cone_checks={cone_checks_verified} point_checks={point_checks_verified} goe_cones={goe_cones_verified}"
    );
}

/// Test 4: Single-op pullback & `cone_subsumes` exactness including guarded deltas and pure sinks.
#[test]
fn symbolic_single_op_and_subsumption_exactness() {
    // Guarded delta: (0, 1 | 2 || 3)
    let op = CompactOp::from_slices(&[0, 1], &[2], &[3]);
    let box_states = enumerate_box(4, 3);

    // Post-cone: y[3] - y[0] > 0 && y[2] > 0
    let mut c = PastCone::with_pos_var(4, 2);
    let expr = PastExpr::unit(3).sub(&PastExpr::unit(0), 4).unwrap();
    c = c.with_ineq(expr, true).unwrap().unwrap();

    let pre = pullback_op(&op, &c);
    assert!(!pre.is_empty());
    for x in &box_states {
        let y = step_ops_nat(&[op], x);
        assert_eq!(
            pre.iter().any(|pc| pc.contains_nat(x)),
            c.contains_nat(&y),
            "guarded delta pullback mismatch at x={x:?}, y={y:?}"
        );
    }

    // Subsumption checks:
    // {x0 == 0, x1 > 0} ⊆ {x0 == 0}
    let big = PastCone::with_zero_var(3, 0);
    let small = PastCone {
        k: 3,
        zero_mask: 0b001,
        pos_mask: 0b010,
        ineqs: smallvec::SmallVec::new(),
    };
    assert!(cone_subsumes(&big, &small));
    assert!(!cone_subsumes(&small, &big));

    // {x1 - x0 > 0} ⊆ {x1 - x0 >= 0}
    let d = PastExpr::unit(1).sub(&PastExpr::unit(0), 3).unwrap();
    let ge = PastCone::full_nonneg(3)
        .with_ineq(d, false)
        .unwrap()
        .unwrap();
    let gt = PastCone::full_nonneg(3)
        .with_ineq(d, true)
        .unwrap()
        .unwrap();
    assert!(cone_subsumes(&ge, &gt));
    assert!(!cone_subsumes(&gt, &ge));
}

fn halts_within(ops: &[CompactOp], stop_var: usize, x0: &[Nat], max_steps: usize) -> Option<usize> {
    let mut cur = x0.to_vec();
    for step in 0..=max_steps {
        if cur[stop_var].is_zero() {
            return Some(step);
        }
        cur = step_ops_nat(ops, &cur);
    }
    None
}

/// Test 5: Exact Backward Halting Basin Saturation (`compute_backward_basin`) across real L0 PIDs:
/// - Verify saturated basins are 100% sound AND complete:
///   every state inside `B` halts within `layers` steps, and ZERO states outside `B` ever halt
///   across 100 forward steps!
/// - Verify 30+ halting PID/state pairs satisfy `state_in_basin(&basin.cones, &x0) == true`.
#[test]
fn backward_basin_saturation_and_halting_completeness() {
    let mut saturated_pids = 0usize;
    let mut nontrivial_saturated_pids = 0usize;
    let mut inside_verified = 0usize;
    let mut outside_never_halted_verified = 0usize;
    let mut halting_pid_state_pairs = 0usize;

    for pid in 1u64..=180 {
        let (ops, width) = decode_l0(pid);
        if width == 0 || width > MAX_PAST_VARS {
            continue;
        }
        let stop_var = 0usize;
        let basin = compute_backward_basin(&ops, width, stop_var, 8, 128);

        let bound: u64 = match width {
            1..=2 => 4,
            3 => 3,
            4 => 2,
            _ => 1,
        };
        let box_states = enumerate_box(width, bound);

        if basin.saturated {
            saturated_pids += 1;
            if basin.layers >= 1 {
                nontrivial_saturated_pids += 1;
            }
            for x in &box_states {
                let in_b = state_in_basin(&basin.cones, x);
                let halt_step = halts_within(&ops, stop_var, x, 100);
                if in_b {
                    let s = halt_step.unwrap_or_else(|| {
                        panic!("PID {pid}: state {x:?} inside saturated basin did not halt!")
                    });
                    assert!(
                        s <= basin.layers,
                        "PID {pid}: state {x:?} halted at {s} > layers {}",
                        basin.layers
                    );
                    inside_verified += 1;
                } else {
                    assert!(
                        halt_step.is_none(),
                        "PID {pid}: state {x:?} OUTSIDE saturated basin halted at {halt_step:?}!"
                    );
                    outside_never_halted_verified += 1;
                }
            }
        }

        // Regardless of saturation, any state halting within `basin.layers` steps MUST be in basin!
        let mut found_halting_for_pid = false;
        for x in &box_states {
            if x[stop_var].is_zero() {
                assert!(state_in_basin(&basin.cones, x));
                continue;
            }
            if let Some(s) = halts_within(&ops, stop_var, x, basin.layers) {
                assert!(
                    state_in_basin(&basin.cones, x),
                    "PID {pid}: halting state {x:?} (halted in {s} <= {} steps) missing from basin!",
                    basin.layers
                );
                if !found_halting_for_pid {
                    halting_pid_state_pairs += 1;
                    found_halting_for_pid = true;
                }
            }
        }
    }

    assert!(
        saturated_pids >= 40,
        "expected >= 40 saturated L0 PIDs, got {saturated_pids}"
    );
    assert!(
        nontrivial_saturated_pids >= 15,
        "expected >= 15 nontrivial (layers >= 1) saturated L0 PIDs, got {nontrivial_saturated_pids}"
    );
    assert!(
        halting_pid_state_pairs >= 30,
        "expected >= 30 halting PIDs verified inside basin, got {halting_pid_state_pairs}"
    );
    assert!(inside_verified >= 500);
    assert!(outside_never_halted_verified >= 100);
    eprintln!(
        "[w62a basin] pids=180 saturated={saturated_pids} nontrivial_saturated={nontrivial_saturated_pids} halting_pids={halting_pid_state_pairs} inside={inside_verified} outside_never_halted={outside_never_halted_verified}"
    );

    // BigInt (> u64::MAX) basin membership check on a 2-step halting chain:
    // op_0 = (0, 1 || 2): halts in 1 step iff x0 <= x1; if x0 > x1 then y = (x0 - x1, 0, x2 + x1)
    // which is a fixed point (never halts!).
    // Therefore exact halting basin is B_∞ = {x0 == 0} ∪ {x1 - x0 >= 0}, saturating at depth 1!
    let ops_delta_halt = vec![CompactOp::from_slices(&[0, 1], &[], &[2])];
    let basin_d = compute_backward_basin(&ops_delta_halt, 3, 0, 8, 64);
    assert!(basin_d.saturated);
    assert_eq!(basin_d.layers, 1);

    let big_a = Nat::from_u128(u128::from(u64::MAX) + 100);
    let big_b = Nat::from_u128(u128::from(u64::MAX) + 200);
    // big_a <= big_b -> inside basin!
    assert!(state_in_basin(
        &basin_d.cones,
        &[big_a.clone(), big_b.clone(), Nat::ZERO]
    ));
    // big_b > big_a -> outside basin (never halts)!
    assert!(!state_in_basin(
        &basin_d.cones,
        &[big_b, big_a, Nat::from_u64(999)]
    ));
}

/// Test 6: Multi-layer saturation (`layers >= 2`) + complex multi-op L0 benchmark PIDs.
#[test]
fn multi_layer_basin_and_complex_l0_benchmarks() {
    // 1. Exact depth-2 partial halting basin: P = [(0, 1 || 2), (3 || 1)], stop_var = 0.
    // Exact halting condition across all N^4: x0 <= x1 + x3 (halts in <= 2 steps; else fixed point!).
    let ops_depth2 = vec![
        CompactOp::from_slices(&[0, 1], &[], &[2]),
        CompactOp::from_slices(&[3], &[], &[1]),
    ];
    let b2 = compute_backward_basin(&ops_depth2, 4, 0, 8, 64);
    assert!(b2.saturated, "depth-2 partial basin must saturate");
    assert_eq!(b2.layers, 2);
    for x in enumerate_box(4, 3) {
        let x0 = x[0].to_u64().unwrap();
        let x1 = x[1].to_u64().unwrap();
        let x3 = x[3].to_u64().unwrap();
        let in_b = state_in_basin(&b2.cones, &x);
        assert_eq!(in_b, x0 <= x1 + x3, "mismatch at {x:?}");
        let halt = halts_within(&ops_depth2, 0, &x, 50);
        assert_eq!(halt.is_some(), in_b, "halting mismatch at {x:?}");
    }

    // 2. Exact depth-3 total halting pipeline: [(0||), (1||0), (2||1)], stop_var = 0.
    let ops_pipe3 = vec![
        CompactOp::from_slices(&[0], &[], &[]),
        CompactOp::from_slices(&[1], &[], &[0]),
        CompactOp::from_slices(&[2], &[], &[1]),
    ];
    let b3 = compute_backward_basin(&ops_pipe3, 3, 0, 8, 64);
    assert!(b3.saturated);
    assert_eq!(b3.layers, 3);
    for x in enumerate_box(3, 3) {
        assert!(state_in_basin(&b3.cones, &x));
        assert!(halts_within(&ops_pipe3, 0, &x, 3).is_some());
    }

    // 3. Real multi-op L0 benchmark PIDs (including delta-closed loops & cross-pass census PIDs).
    let bench_pids = [343u64, 1771, 1861, 2083, 154_142, 155_324, 161_918];
    let mut bench_sat = 0usize;
    let mut bench_unsat = 0usize;
    let mut bench_pullback_points = 0usize;
    for &pid in &bench_pids {
        let (ops, width) = decode_l0(pid);
        assert!(width <= MAX_PAST_VARS);

        let bound: u64 = if width <= 4 { 2 } else { 1 };
        let states = enumerate_box(width, bound);

        // Verify symbolic pullback on y[0] == 0 and y[0] > 0.
        for cone in [
            PastCone::with_zero_var(width, 0),
            PastCone::with_pos_var(width, 0),
        ] {
            if let Some(pre) = pullback_prog(&ops, core::slice::from_ref(&cone), 256) {
                for x in &states {
                    let y = step_ops_nat(&ops, x);
                    assert_eq!(
                        pre.iter().any(|c| c.contains_nat(x)),
                        cone.contains_nat(&y),
                        "benchmark PID {pid} symbolic parity mismatch at {x:?}"
                    );
                    bench_pullback_points += 1;
                }
            }
        }

        // Verify concrete inversion soundness on all states in box.
        for y in &states {
            let info = inv_prog_concrete(&ops, width, y, 32);
            for p in &info.predecessors {
                assert_eq!(step_ops_nat(&ops, p), *y);
            }
        }

        // Verify backward basin soundness & saturation.
        let basin = compute_backward_basin(&ops, width, 0, 6, 128);
        if basin.saturated {
            bench_sat += 1;
            for x in &states {
                let in_b = state_in_basin(&basin.cones, x);
                let h = halts_within(&ops, 0, x, 100);
                assert_eq!(
                    h.is_some(),
                    in_b,
                    "benchmark PID {pid} saturated basin mismatch at {x:?}"
                );
            }
        } else {
            bench_unsat += 1;
            for x in &states {
                if halts_within(&ops, 0, x, basin.layers).is_some() {
                    assert!(
                        state_in_basin(&basin.cones, x),
                        "benchmark PID {pid} halting state {x:?} missing from depth-{} basin",
                        basin.layers
                    );
                }
            }
        }
    }
    eprintln!(
        "[w62a bench] pids={} sat={} unsat={} pullback_pts={}",
        bench_pids.len(),
        bench_sat,
        bench_unsat,
        bench_pullback_points
    );
}
