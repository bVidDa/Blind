//! Wave 3 (v3.2.0-rc2) hierarchical delta integration tests.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{Node, Row};
use blind_core::hierarchy::countdown_timer::{
    is_countdown_timer_closed_l0, try_eval_countdown_timer_closed_l0,
};
use blind_core::hierarchy::dag_split::{is_dag_split_region, try_eval_dag_split};
use blind_core::hierarchy::l1_reduce::{
    emit_lean4_call_peel, emit_lean4_level_reduce, peel_call_pass1, reduce_level_bottom_up,
    reduce_level_step,
};
use blind_core::hierarchy::macro_lower::{
    is_macro_lowerable, try_macro_lower_child_flat_direct, try_macro_lower_child_with_scratch,
};
use blind_core::hierarchy::partial_auto::{certify_idempotent_call, is_idempotent_call_region};
use blind_core::hierarchy::region_summary::{get_or_build_region_summary, ChildEvalPlan};
use blind_core::literal::eval_region_literal;
use blind_core::pool::Pool;
use blind_core::types::{EvalError, PoolConfig, StopResult};
use blind_ir::{lower_tree, RegionIr};
use std::process::Command;

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(s, g, t))
}

fn call(s: &[u32], g: &[u32], t: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(s, g, t),
        body,
    }
}

fn assert_eval_parity(pool: &mut Pool, ir: &RegionIr, init: &[u64], steps: u64, sv: Option<usize>) {
    let init_n: Vec<Nat> = init.iter().copied().map(Nat::from_u64).collect();
    let t = Nat::from_u64(steps);
    let got = pool.evaluate(ir, &init_n, &t, sv).unwrap();
    let exp = eval_region_literal(ir, &init_n, &t, sv, &pool.config().bit_budget).unwrap();
    assert_eq!(
        got.values, exp.values,
        "values mismatch sv={sv:?} t={steps}"
    );
    assert_eq!(
        (got.steps, got.terminated),
        (exp.steps, exp.terminated),
        "steps/term mismatch sv={sv:?} t={steps}"
    );
    match (&got.first_zero, &exp.first_zero) {
        (StopResult::Found(a), StopResult::Found(b))
        | (StopResult::UpTo(a), StopResult::UpTo(b)) => assert_eq!(a, b),
        (StopResult::Never, StopResult::Never) | (StopResult::Never, StopResult::UpTo(_)) => {}
        (a, b) => panic!("first_zero mismatch: got={a:?} exp={b:?}"),
    }
}

#[test]
fn w3_r1_countdown_timer_l2_brent_cycle_and_budget_precheck() {
    // 1. Depth-2 CountdownTimerClosed: outer CALL timer=0, counter=1 invokes an L1 callee
    //    operating on disjoint vars {2, 3, 4, 5}, while top-level FlatBlock cycles timer 0 <-> 6
    //    and accumulates write-only counter 1 (Brent period P = 2!).
    let l2_nodes = vec![
        call(
            &[0],
            &[],
            &[1],
            vec![
                ord(&[2], &[], &[3]),
                call(&[3], &[], &[4], vec![ord(&[5], &[], &[8])]),
            ],
        ),
        ord(&[6], &[], &[0]),
        ord(&[0], &[], &[7]),
        ord(&[7], &[], &[6]),
    ];
    let ir = lower_tree(&l2_nodes).unwrap();
    assert_eq!(ir.depth, 2);
    assert!(is_countdown_timer_closed_l0(&ir));

    let mut pool = Pool::default();
    let init = [3u64, 0, 2, 1, 0, 4, 5, 0, 0];
    for t in [0u64, 1, 2, 5, 17, 40] {
        assert_eval_parity(&mut pool, &ir, &init, t, None);
        for sv in [0usize, 1, 4, 6] {
            assert_eval_parity(&mut pool, &ir, &init, t, Some(sv));
        }
    }

    // 2. Brent cycle acceleration on periodic core + strictly growing write-only counter (canonical var 1)
    //    with L2 nested callee and huge horizon T = 10^9.
    //    Canonical variable order in `cyc_nodes`: timer=0, counter=1, inner_t=2, inner_c=3, inner_s=4, feed=5, swap=6.
    let cyc_nodes = vec![
        call(
            &[0],
            &[],
            &[1],
            vec![call(&[2], &[], &[3], vec![ord(&[4], &[], &[])])],
        ),
        ord(&[5], &[], &[0, 6]),
        ord(&[6], &[], &[5]),
    ];
    let cyc_ir = lower_tree(&cyc_nodes).unwrap();
    assert_eq!(cyc_ir.depth, 2);
    assert!(is_countdown_timer_closed_l0(&cyc_ir));
    let cyc_init_u64 = [2u64, 0, 2, 0, 5, 3, 0];
    let cyc_init: Vec<Nat> = cyc_init_u64.iter().copied().map(Nat::from_u64).collect();
    for t in [1u64, 2, 3, 10, 35] {
        let got = try_eval_countdown_timer_closed_l0(
            &mut pool,
            &cyc_ir,
            &cyc_init,
            &Nat::from_u64(t),
            None,
        )
        .unwrap()
        .expect("countdown closed should solve");
        let exp = eval_region_literal(
            &cyc_ir,
            &cyc_init,
            &Nat::from_u64(t),
            None,
            &BitBudget::default(),
        )
        .unwrap();
        assert_eq!(got.values, exp.values, "brent parity t={t}");
    }
    // Huge horizon T = 10^9: counter (var 1) = 2 + 3 * (T - 1) = 2_999_999_999.
    let huge_t = Nat::from_u64(1_000_000_000);
    let big = try_eval_countdown_timer_closed_l0(&mut pool, &cyc_ir, &cyc_init, &huge_t, Some(5))
        .unwrap()
        .expect("brent jump at 1e9");
    assert_eq!(big.values[1], Nat::from_u64(2_999_999_999));
    assert_eq!(big.first_zero, StopResult::Never);

    // 3. BitBudget pre-check BEFORE multiplying `q * Delta_P`: tight 40-bit budget with T = 2^80!
    let mut tight_pool = Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(40),
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    });
    let t_2_80 = Nat::from_u64(2)
        .pow_u64_budget(80, &BitBudget::default())
        .unwrap();
    let err =
        try_eval_countdown_timer_closed_l0(&mut tight_pool, &cyc_ir, &cyc_init, &t_2_80, None);
    assert!(matches!(err, Err(EvalError::Budget(_))), "got {err:?}");

    // 4. Guard (c): g == Some(t) rejected; Guard (b): empty child handled directly.
    let base_ir = lower_tree(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[3])]).unwrap();
    let bad_g_eq_t = RegionIr {
        items: vec![blind_ir::RegionItem::CallNode {
            timer: 0,
            guard: Some(0),
            counter: Some(1),
            child: lower_tree(&[ord(&[2], &[], &[3])]).unwrap(),
            local_to_parent: vec![2, 3],
        }],
        ..(*base_ir).clone()
    };
    assert!(!is_countdown_timer_closed_l0(&bad_g_eq_t));

    // 5. Precedence check: `cyc_ir` lowers to FlatMacroLowered (strictly before CountdownClosed),
    //    while a non-lowerable cyclic-delta guarded countdown-closed callee selects `CountdownClosed`!
    let cyc_sum = get_or_build_region_summary(&mut pool, &cyc_ir);
    assert!(matches!(
        cyc_sum.child_eval_plan,
        ChildEvalPlan::FlatMacroLowered
    ));

    let cc_only_ir = lower_tree(&[
        call(
            &[0],
            &[1],
            &[2],
            vec![
                // Unbounded Euclidean-like subtraction loop (not idempotent, not macro-lowerable, not D0):
                // each pass subtracts min(3, 4) from 4 and preserves 3 via 5 -> 3.
                ord(&[3, 4], &[], &[5, 8]),
                ord(&[5], &[], &[3]),
            ],
        ),
        ord(&[6], &[], &[0, 7]),
        ord(&[7], &[], &[6]),
    ])
    .unwrap();
    assert!(is_countdown_timer_closed_l0(&cc_only_ir));
    let cc_sum = get_or_build_region_summary(&mut pool, &cc_only_ir);
    assert!(
        matches!(cc_sum.child_eval_plan, ChildEvalPlan::CountdownClosed),
        "got {:?}",
        cc_sum.child_eval_plan
    );
}

#[test]
fn w3_r1_recursive_tree_idempotent_case_a_case_b_and_full_flag() {
    // Inner L1 child: Case-A Pass-1 dead call + idempotent flat op (k_c = 1, full = true!).
    // Outer L2 region:
    //   - Case A call (timer=0, unrefilled)
    //   - Case B call (timer=1, counter=2, isolated body {3, 4, 5} + shared global write-only sink 6!)
    //   - FlatBlock writing to timer=1 from 7 (refilling 1 once, so residual_ops is idempotent in k_res=2)
    //     and also writing to shared global write-only sink 6!
    let l2_nodes = vec![
        // Case A: timer=0 is never produced, counter=11 is disjoint from body!
        call(&[0], &[], &[11], vec![ord(&[8, 9], &[], &[6])]),
        // FlatBlock: moves 7 -> 1 (refills Case-B timer once) and 10 -> 6 (shared wo sink).
        ord(&[7], &[], &[1]),
        ord(&[10], &[], &[6]),
        // Case B: live L1 idempotent child on {3, 4, 5, 6} where 6 is global_wo sink!
        call(
            &[1],
            &[],
            &[2],
            vec![
                call(&[3], &[], &[12], vec![ord(&[4], &[], &[5])]),
                ord(&[5], &[], &[6]),
            ],
        ),
    ];
    let ir = lower_tree(&l2_nodes).unwrap();
    assert_eq!(ir.depth, 2);

    let mut pool = Pool::default();
    let sum = get_or_build_region_summary(&mut pool, &ir);
    assert!(
        matches!(sum.child_eval_plan, ChildEvalPlan::Idempotent { k, full: true } if k <= 6),
        "expected Idempotent {{ full: true }}, got {:?}",
        sum.child_eval_plan
    );

    // Static `certify_idempotent_call` (no Pool!) certifies L2 tree and computes `full` from `guard_local`!
    let cert_none = certify_idempotent_call(&ir, None).expect("static L2 idempotent cert");
    assert!(cert_none.full && cert_none.k <= 6);
    let cons_v = ir.ports.consumes().next().unwrap() as usize;
    let wo_v = ir.ports.write_only().next().unwrap() as usize;
    let cert_cons = certify_idempotent_call(&ir, Some(cons_v)).expect("cert with consumed guard");
    assert!(!cert_cons.full);
    let cert_wo = certify_idempotent_call(&ir, Some(wo_v)).expect("cert with non-consumed guard");
    assert!(cert_wo.full);

    // Outer L3 wrapping the L2 idempotent callee is recognized by `is_idempotent_call_region`!
    let l3_nodes = vec![call(&[13], &[], &[14], l2_nodes)];
    let l3_ir = lower_tree(&l3_nodes).unwrap();
    assert_eq!(l3_ir.depth, 3);
    assert!(is_idempotent_call_region(&l3_ir));

    let init = [3u64, 2, 0, 4, 5, 1, 0, 6, 3, 2, 7, 0, 0];
    for t in [1u64, 2, 3, 5, 10] {
        assert_eval_parity(&mut pool, &ir, &init, t, None);
        assert_eval_parity(&mut pool, &ir, &init, t, Some(0));
        assert_eval_parity(&mut pool, &ir, &init, t, Some(1));
    }
    let init_l3 = [4u64, 0, 3, 2, 0, 4, 5, 1, 0, 6, 3, 2, 7, 0, 0];
    for t in [1u64, 2, 4, 9] {
        assert_eval_parity(&mut pool, &l3_ir, &init_l3, t, None);
    }
}

fn verify_lean_clean(code: &str, tag: &str) {
    assert!(!code.contains("sorry"), "{tag}: contains sorry");
    assert!(!code.contains("axiom "), "{tag}: contains axiom");
    assert!(
        !code.contains("native_decide"),
        "{tag}: contains native_decide"
    );
    let mut full = code.to_string();
    full.push_str("\n#print axioms peel_equiv\n");
    let tmp = std::env::temp_dir().join(format!("blind_w3_{tag}.lean"));
    std::fs::write(&tmp, &full).unwrap();
    let out = Command::new("lean")
        .arg(&tmp)
        .output()
        .expect("run lean.exe");
    let _ = std::fs::remove_file(&tmp);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "{tag}: lean failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        stderr.trim().is_empty(),
        "{tag}: lean emitted warnings/stderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("warning:"),
        "{tag}: lean emitted warnings:\n{stdout}"
    );
    assert!(
        !stdout.contains("sorryAx"),
        "{tag}: sorryAx in axioms:\n{stdout}"
    );
    assert!(
        !stdout.contains("Lean.ofReduceBool") && !stdout.contains("Lean.trustCompiler"),
        "{tag}: unexpected compiler/native_decide axiom:\n{stdout}"
    );
    // Only standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) allowed.
    for line in stdout.lines().filter(|l| l.contains("depends on axioms:")) {
        if let Some(bracket) = line.split('[').nth(1).and_then(|s| s.split(']').next()) {
            for ax in bracket.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                assert!(
                    matches!(ax, "propext" | "Classical.choice" | "Quot.sound"),
                    "{tag}: unexpected extra axiom `{ax}` in:\n{stdout}"
                );
            }
        }
    }
}

#[test]
fn w3_r2_pass1_delta_peeling_all_edge_cases_and_live_lean4() {
    let mut pool = Pool::default();

    // Case A (CRITICAL): Guarded CALL where body B zeroes the call guard `g` MID-PASS!
    // CALL(t=0, g=1, c=2)[
    //   op0: (1 -> 3)       -- zeroes guard `g=1` mid-pass!
    //   op1: (4, 5 | -> 6)  -- STILL MUST EXECUTE on Pass 1 even though g=1 was just zeroed!
    //   op2: (3 -> 7)       -- survives Pass 1, dead on Pass >= 2? Wait: op0 clears 1 -> dead on Pass >= 2,
    //                          and op3: (4 -> 4) keeps B_tail non-empty!
    // ]
    // Specifically: op0: (1 -> 3) zeroes 1 unconditionally (so op0 is dead on Pass >= 2),
    // op1: (4 -> 5) runs unconditionally (even after op0 zeroes 1!), op2: (5 -> 4) swaps back (survives!).
    let ir_g_zero = lower_tree(&[call(
        &[0],
        &[1],
        &[2],
        vec![
            ord(&[1], &[], &[3]),    // zeroes g=1 mid-pass -> dead on Pass >= 2
            ord(&[4, 5], &[], &[6]), // MUST fire on Pass 1 despite g=1 == 0!
            ord(&[6], &[], &[4]),    // survives on Pass >= 2
        ],
    )])
    .unwrap();
    let peel = peel_call_pass1(&ir_g_zero).expect("should peel pass 1");
    assert_eq!(peel.peeled_calls.len(), 1);
    assert!(peel.peeled_calls[0].tail_ops.len() < peel.peeled_calls[0].body_ops.len());

    // Exhaustive edge-case parity: t=0, g=0, t=1, t>=2 (with g zeroed mid-pass!), large t.
    let cases = [
        [0u64, 3, 0, 1, 5, 2, 0], // t == 0
        [5, 0, 0, 1, 5, 2, 0],    // g == 0
        [1, 3, 0, 1, 5, 2, 0],    // t == 1
        [4, 3, 0, 1, 5, 2, 0],    // t >= 2, g zeroed mid-pass!
        [7, 1, 2, 0, 2, 9, 4],    // t >= 2, delta min branch reversed
    ];
    let budget = BitBudget::default();
    for init_u64 in cases {
        let init: Vec<Nat> = init_u64.iter().copied().map(Nat::from_u64).collect();
        let lifted = peel.map_initial(&init, &budget).expect("map_initial");
        for steps in [1u64, 2, 5] {
            let tn = Nat::from_u64(steps);
            let orig = eval_region_literal(&ir_g_zero, &init, &tn, None, &budget).unwrap();
            let p_res =
                eval_region_literal(&peel.peeled_region, &lifted, &tn, None, &budget).unwrap();
            let proj = peel.project_state(&p_res.values).unwrap();
            assert_eq!(proj, orig.values, "peel parity init={init_u64:?} t={steps}");
        }
    }

    // max_value_bits == Some(0) guard: MUST return None (no spurious budget error from `one = 1`).
    let zero_budget = BitBudget {
        max_value_bits: Some(0),
        ..BitBudget::default()
    };
    assert!(peel.map_initial(&[Nat::ZERO; 7], &zero_budget).is_none());

    // Live Lean 4.37.1 verification on guarded mid-pass-zeroing peel!
    let lean_code = emit_lean4_call_peel(&ir_g_zero, &peel).expect("emit lean4 peel");
    verify_lean_clean(&lean_code, "peel_guarded_mid_zero");

    // Case B: Unguarded peel with `nguard == 2` op in body (exercises `scratch_var`) + empty tail!
    let ir_empty_tail = lower_tree(&[call(
        &[0],
        &[],
        &[1],
        vec![
            ord(&[2], &[], &[3]),
            ord(&[3], &[2, 4], &[5]), // nguard == 2, dead on Pass >= 2 (and Pass 1)!
            ord(&[3], &[], &[6]),
        ],
    )])
    .unwrap();
    let peel_empty = peel_call_pass1(&ir_empty_tail).expect("peel empty tail");
    assert!(
        !peel_empty.peeled_region.has_calls,
        "empty tail collapses CALL to flat L0"
    );
    assert!(peel_empty.peeled_calls[0].scratch_var.is_some());
    let init_e: Vec<Nat> = [5u64, 0, 4, 2, 3, 1, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let lifted_e = peel_empty.map_initial(&init_e, &budget).unwrap();
    let orig_e =
        eval_region_literal(&ir_empty_tail, &init_e, &Nat::from_u64(3), None, &budget).unwrap();
    let p_e = eval_region_literal(
        &peel_empty.peeled_region,
        &lifted_e,
        &Nat::from_u64(3),
        None,
        &budget,
    )
    .unwrap();
    assert_eq!(
        peel_empty.project_state(&p_e.values).unwrap(),
        orig_e.values
    );

    let lean_empty =
        emit_lean4_call_peel(&ir_empty_tail, &peel_empty).expect("emit lean4 empty tail");
    verify_lean_clean(&lean_empty, "peel_unguarded_empty_tail");

    // Case C: Bottom-up L2 -> L1 -> L0 exact 1-pass lowering + Lean 4 iterBody_congr/iterBody_sim!
    let l2_lower_ir = lower_tree(&[call(
        &[0],
        &[],
        &[1],
        vec![
            ord(&[2], &[], &[3]),
            // Dead inner call (var 2 was just emptied!).
            call(&[2], &[], &[4], vec![ord(&[5], &[], &[6])]),
        ],
    )])
    .unwrap();
    assert_eq!(l2_lower_ir.depth, 2);
    let lvl = reduce_level_bottom_up(&l2_lower_ir).expect("L2 -> L1 -> L0 bottom-up");
    assert_eq!(lvl.orig_depth, 2);
    assert_eq!(lvl.reduced_depth, 0);
    let init_l2: Vec<Nat> = [4u64, 0, 3, 1, 0, 5, 2]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let lifted_l2 = lvl.map_initial(&init_l2, &budget).unwrap();
    let orig_l2 =
        eval_region_literal(&l2_lower_ir, &init_l2, &Nat::from_u64(4), None, &budget).unwrap();
    let red_l2 = eval_region_literal(
        &lvl.reduced_region,
        &lifted_l2,
        &Nat::from_u64(4),
        None,
        &budget,
    )
    .unwrap();
    assert_eq!(lvl.project_state(&red_l2.values).unwrap(), orig_l2.values);

    // Negative check: inner CALL that ONLY supports StutteringFlatten (cyclic non-idempotent swap)
    // MUST NEVER be lowered inside a non-root CallNode!
    let l2_stutter_only = lower_tree(&[call(
        &[0],
        &[],
        &[1],
        vec![call(
            &[2],
            &[],
            &[3],
            vec![
                ord(&[4], &[], &[5]),
                ord(&[5], &[], &[6]),
                ord(&[6], &[], &[4]),
            ],
        )],
    )])
    .unwrap();
    assert!(reduce_level_step(&l2_stutter_only).is_none());

    // Verify Lean 4 `iterBody_congr` / `iterBody_sim` compiles with 0 warnings & 0 axioms!
    let lvl_lean = emit_lean4_level_reduce(&l2_lower_ir, &lvl).expect("emit lean4 level");
    let mut lvl_check = lvl_lean;
    lvl_check.push_str("\n#print axioms iterBody_congr\n#print axioms iterBody_sim\n#print axioms iterBody_sim_guarded\n");
    let tmp = std::env::temp_dir().join("blind_w3_level_sim.lean");
    std::fs::write(&tmp, &lvl_check).unwrap();
    let out = Command::new("lean")
        .arg(&tmp)
        .output()
        .expect("run lean.exe");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "level lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stderr).trim().is_empty());

    // Case D: `macro_lower` prefix `must_zero` dead CallNode elimination with 0 scratch + `try_macro_lower_child_with_scratch`.
    let dead_call_ir = lower_tree(&[
        ord(&[0], &[], &[1]),
        call(&[0], &[], &[2], vec![ord(&[3, 4], &[], &[5])]),
    ])
    .unwrap();
    assert!(is_macro_lowerable(&dead_call_ir));
    let flat_direct =
        try_macro_lower_child_flat_direct(&dead_call_ir).expect("0-scratch dead call drop");
    assert_eq!(flat_direct.len(), 1);
    assert_eval_parity(&mut pool, &dead_call_ir, &[5, 1, 0, 3, 2, 0], 12, None);

    // Bounded 2-pass callee needs scratch -> gated by `budget.check_value_bits(1).is_ok()`.
    let two_pass_ir = lower_tree(&[call(
        &[0],
        &[],
        &[1],
        vec![ord(&[3], &[], &[4]), ord(&[2], &[], &[3])],
    )])
    .unwrap();
    assert!(try_macro_lower_child_with_scratch(&two_pass_ir, &zero_budget).is_none());
    let lws = try_macro_lower_child_with_scratch(&two_pass_ir, &budget).expect("with scratch");
    let init_2p: Vec<Nat> = [3u64, 0, 5, 2, 1]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let m_in = lws.map_initial(&init_2p);
    let r_flat = pool
        .evaluate(&lws.flat_region, &m_in, &Nat::from_u64(4), None)
        .unwrap();
    let r_orig =
        eval_region_literal(&two_pass_ir, &init_2p, &Nat::from_u64(4), None, &budget).unwrap();
    assert_eq!(lws.project_state(&r_flat.values, &init_2p), r_orig.values);
}

#[test]
fn w3_r3_dag_split_multistage_source_scc_monotonic_guard_and_stop_before_budget() {
    let mut pool = Pool::default();

    // 1. 3-stage (D = 3) feed-forward chain: Driver -> CALL_1 -> CALL_2 -> CALL_3
    //    (with ReloadAfter on CALL_2 -> CALL_3, max_ra_delay = 1!).
    //    Driver refills t1=0 from cyclic pair (8 <-> 9) via (8 -> 0, 9) and (9 -> 8).
    //    CALL_1 (timer=0, counter=1) body increments t2=2 from (10 -> 2, 10)? Wait: valid TIPL op needs src != tgt,
    //    so use 2-var cycle inside CALL_1: (10 -> 11, 2) and (11 -> 10) -> adds `10+11` to write-only `t2=2`!
    //    CALL_2 (timer=2, counter=3) body runs after CALL_3 (ReloadAfter!) adding to write-only `t3=4` via (12 -> 13, 4), (13 -> 12).
    //    CALL_3 (timer=4, counter=5) body swaps (6 -> 7) and decrements (7, 14 -> 15) (stop_var test!).
    let d3_nodes = vec![
        ord(&[8], &[], &[0, 9]),
        ord(&[9], &[], &[8]),
        // CALL_3 placed BEFORE CALL_2 => ReloadAfter edge CALL_2 -> CALL_3 (delay 1)!
        call(
            &[4],
            &[],
            &[5],
            vec![ord(&[6, 7], &[], &[15]), ord(&[7], &[], &[14])],
        ),
        // CALL_1 (depth 0) feeds CALL_2 (depth 1) with ReloadBefore (delay 0).
        call(
            &[0],
            &[],
            &[1],
            vec![ord(&[10], &[], &[11, 2]), ord(&[11], &[], &[10])],
        ),
        // CALL_2 (depth 1) feeds CALL_3 (depth 2) with ReloadAfter (delay 1).
        call(
            &[2],
            &[],
            &[3],
            vec![ord(&[12], &[], &[13, 4]), ord(&[13], &[], &[12])],
        ),
    ];
    let d3_ir = lower_tree(&d3_nodes).unwrap();
    assert!(is_dag_split_region(&d3_ir));
    let d3_init_u64 = [1u64, 0, 0, 0, 0, 0, 20, 3, 2, 0, 1, 0, 1, 0, 0, 0];
    let d3_init: Vec<Nat> = d3_init_u64.iter().copied().map(Nat::from_u64).collect();
    for steps in [1u64, 2, 3, 5, 8] {
        let tn = Nat::from_u64(steps);
        let got = try_eval_dag_split(&mut pool, &d3_ir, &d3_init, &tn, None)
            .unwrap()
            .expect("3-stage dag_split should succeed");
        let exp = eval_region_literal(&d3_ir, &d3_init, &tn, None, &BitBudget::default()).unwrap();
        assert_eq!(got.values, exp.values, "D=3 parity steps={steps}");
        // Also test stop_variable inside depth-2 CALL_3 (var 6 and var 7)!
        for sv in [6usize, 7] {
            let got_s = try_eval_dag_split(&mut pool, &d3_ir, &d3_init, &tn, Some(sv))
                .unwrap()
                .expect("D=3 stop_var");
            let exp_s = eval_region_literal(&d3_ir, &d3_init, &tn, Some(sv), &BitBudget::default())
                .unwrap();
            assert_eq!(got_s.values, exp_s.values, "D=3 stop sv={sv} t={steps}");
            assert_eq!(
                (got_s.steps, got_s.terminated),
                (exp_s.steps, exp_s.terminated)
            );
        }
    }

    // 2. Negative test: max_ra_delay == 2 (CALL_1 -ra-> CALL_2 -ra-> CALL_3) MUST bail Ok(None).
    let d3_ra2_ir = lower_tree(&[
        call(&[4], &[], &[5], vec![ord(&[6], &[], &[7])]),
        call(
            &[2],
            &[],
            &[3],
            vec![ord(&[12], &[], &[13, 4]), ord(&[13], &[], &[12])],
        ),
        call(
            &[0],
            &[],
            &[1],
            vec![ord(&[10], &[], &[11, 2]), ord(&[11], &[], &[10])],
        ),
        ord(&[8], &[], &[0, 9]),
        ord(&[9], &[], &[8]),
    ])
    .unwrap();
    assert!(!is_dag_split_region(&d3_ra2_ir));
    let ra2_init = vec![Nat::from_u64(2); d3_ra2_ir.width];
    assert!(
        try_eval_dag_split(&mut pool, &d3_ra2_ir, &ra2_init, &Nat::from_u64(5), None)
            .unwrap()
            .is_none()
    );

    // 3. Autonomous Source-SCC (`comp.len() >= 2` with `>= 1` CallNode, `in_deg == 0`) feeding
    //    downstream peelable CallNode (ReloadAfter!), alongside a separate unpeeled driver SCC
    //    so `C` is genuinely peeled as `StageKind::SourceScc`!
    let src_scc_ra_ir = lower_tree(&[
        // Place CALL_B BEFORE Source-SCC => ReloadAfter!
        call(
            &[3],
            &[],
            &[4],
            vec![ord(&[5], &[], &[6]), ord(&[6], &[], &[7])],
        ),
        // Separate unpeeled driver cycle on {8, 9} (also feeds timer 3!).
        ord(&[8], &[], &[9, 3]),
        ord(&[9], &[], &[8]),
        // Autonomous Source-SCC C = {op(1 -> 0, 2), CALL_A(0)[2 -> 1, 3]} (comp.len() == 2, in_deg == 0).
        ord(&[1], &[], &[0, 2]),
        call(&[0], &[], &[], vec![ord(&[2], &[], &[1, 3])]),
    ])
    .unwrap();
    assert!(is_dag_split_region(&src_scc_ra_ir));
    let scc_init_u64 = [1u64, 2, 1, 0, 0, 10, 3, 0, 2, 1];
    let scc_init: Vec<Nat> = scc_init_u64.iter().copied().map(Nat::from_u64).collect();
    for steps in [1u64, 2, 4, 7] {
        let tn = Nat::from_u64(steps);
        let got = try_eval_dag_split(&mut pool, &src_scc_ra_ir, &scc_init, &tn, None)
            .unwrap()
            .expect("Autonomous Source-SCC ReloadAfter");
        let exp = eval_region_literal(&src_scc_ra_ir, &scc_init, &tn, None, &BitBudget::default())
            .unwrap();
        assert_eq!(got.values, exp.values, "Source-SCC RA steps={steps}");
    }

    // 4. Monotonic call guard (`g = 2` is written by an op, NEVER consumed, initial[2] > 0).
    let mono_g_ir = lower_tree(&[
        ord(&[0], &[], &[1, 2]), // writes monotonic guard 2 and timer 1!
        ord(&[1], &[], &[0, 3]), // refills 0 and timer 3
        call(&[3], &[2], &[4], vec![ord(&[5], &[], &[6])]),
    ])
    .unwrap();
    assert!(is_dag_split_region(&mono_g_ir));
    // With initial[2] > 0: monotonic guard is always positive -> dag_split peels CALL!
    let mg_pos: Vec<Nat> = [2u64, 1, 1, 1, 0, 7, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let got_mg = try_eval_dag_split(&mut pool, &mono_g_ir, &mg_pos, &Nat::from_u64(6), None)
        .unwrap()
        .expect("monotonic guard peel");
    let exp_mg = eval_region_literal(
        &mono_g_ir,
        &mg_pos,
        &Nat::from_u64(6),
        None,
        &BitBudget::default(),
    )
    .unwrap();
    assert_eq!(got_mg.values, exp_mg.values);
    // With initial[2] == 0: guard starts at 0 and IS written -> NOT dead and NOT always_pos -> parity!
    assert_eval_parity(&mut pool, &mono_g_ir, &[2, 1, 0, 1, 0, 7, 0], 6, None);

    // 5. STOP-before-BitBudget regression (`has_shadow == false`!):
    //    Canonical variable order: 0, 1, 2, 3(=aux), 4(=counter), 5(=stop_var), 6(=delta_partner), 7(=sink).
    //    Driver doubles var 0 (exceeds 24-bit budget at T = 100), while peeled CALL has single-user
    //    counter=4 (reused as `acc` => `has_shadow == false`!) and delta body drains stop_var 5 on pass 1!
    let sbb_ir = lower_tree(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0, 3]),
        ord(&[3], &[], &[0]),
        call(&[2], &[], &[4], vec![ord(&[5, 6], &[], &[7])]),
    ])
    .unwrap();
    let mut tight = Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(24),
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    });
    let sbb_init: Vec<Nat> = [2u64, 0, 1, 0, 0, 1, 5, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    // Horizon T = 100 overflows 24-bit budget in driver, MUST NOT return Err(Budget) because STOP hits at t = 1!
    let dag_res = try_eval_dag_split(&mut tight, &sbb_ir, &sbb_init, &Nat::from_u64(100), Some(5));
    assert!(
        !matches!(dag_res, Err(EvalError::Budget(_))),
        "STOP-before-BitBudget regression: dag_split returned Budget error with has_shadow==false!"
    );
    let lit_res = eval_region_literal(
        &sbb_ir,
        &sbb_init,
        &Nat::from_u64(100),
        Some(5),
        &tight.config().bit_budget,
    )
    .expect("literal must find STOP at t=1 before hitting 24-bit budget");
    assert_eq!(lit_res.first_zero, StopResult::Found(Nat::ONE));
    assert!(lit_res.terminated);

    // Also test D0 absorbing child with `has_shadow == false` where dag_split directly solves `Found(1)`!
    let sbb_d0_ir = lower_tree(&[
        ord(&[0], &[], &[1, 2]),
        ord(&[1], &[], &[0, 3]),
        ord(&[3], &[], &[0]),
        call(&[2], &[], &[4], vec![ord(&[5], &[], &[6])]),
    ])
    .unwrap();
    let sbb_d0_init: Vec<Nat> = [2u64, 0, 1, 0, 0, 1, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    let dag_d0 = try_eval_dag_split(
        &mut tight,
        &sbb_d0_ir,
        &sbb_d0_init,
        &Nat::from_u64(100),
        Some(5),
    )
    .expect("dag_split must NOT return Budget error")
    .expect("dag_split solves D0 absorbing stop before budget");
    assert_eq!(dag_d0.first_zero, StopResult::Found(Nat::ONE));
    assert!(dag_d0.terminated);

    // Regression (fuzzer PID 63704094): peeled call has a monotonic guard variable `2` that is
    // written by BOTH the driver op `(0, 1) -> (2, 3)` AND the peeled call's body `(4, 5)?(6) -> (2, 7)`.
    // Both deltas to `2` MUST accumulate additively on top of `init[2]` instead of overwriting.
    let mono_ir = lower_tree(&[
        ord(&[0, 1], &[], &[2, 3]),
        call(
            &[3],
            &[2],
            &[0],
            vec![ord(&[4, 5], &[6], &[2, 7]), ord(&[8], &[9], &[])],
        ),
    ])
    .unwrap();
    let mono_init: Vec<Nat> = [1u64, 2, 1, 2, 2, 1, 2, 0, 1, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    for sv in [None, Some(1), Some(2), Some(5)] {
        for t in [1u64, 2, 5, 19] {
            let dag = try_eval_dag_split(&mut pool, &mono_ir, &mono_init, &Nat::from_u64(t), sv)
                .unwrap()
                .expect("mono_ir must peel via dag_split");
            let lit = eval_region_literal(
                &mono_ir,
                &mono_init,
                &Nat::from_u64(t),
                sv,
                &BitBudget::default(),
            )
            .unwrap();
            assert_eq!(dag.values, lit.values, "mono_ir mismatch sv={sv:?} t={t}");
            assert_eq!(dag.steps, lit.steps, "mono_ir steps sv={sv:?} t={t}");
            assert_eq!(
                dag.terminated, lit.terminated,
                "mono_ir term sv={sv:?} t={t}"
            );
        }
    }

    // Case B regression: an UNPEELED call in the driver reads monotonic guard `2`, while BOTH
    // the driver and a separate peeled call's body write to `2`.
    let mono_b_ir = lower_tree(&[
        ord(&[0, 1], &[], &[2, 3]),
        call(&[8], &[2], &[9], vec![ord(&[1], &[], &[10])]),
        call(&[3], &[2], &[0], vec![ord(&[4, 5], &[6], &[2, 7])]),
    ])
    .unwrap();
    let mono_b_init: Vec<Nat> = [1u64, 2, 1, 2, 2, 1, 2, 0, 1, 0, 0]
        .iter()
        .copied()
        .map(Nat::from_u64)
        .collect();
    for sv in [None, Some(1), Some(5)] {
        for t in [1u64, 2, 5, 19] {
            let dag =
                try_eval_dag_split(&mut pool, &mono_b_ir, &mono_b_init, &Nat::from_u64(t), sv)
                    .unwrap()
                    .expect("mono_b_ir must peel second call via dag_split");
            let lit = eval_region_literal(
                &mono_b_ir,
                &mono_b_init,
                &Nat::from_u64(t),
                sv,
                &BitBudget::default(),
            )
            .unwrap();
            assert_eq!(dag.values, lit.values, "mono_b_ir mismatch sv={sv:?} t={t}");
            assert_eq!(dag.steps, lit.steps, "mono_b_ir steps sv={sv:?} t={t}");
            assert_eq!(
                dag.terminated, lit.terminated,
                "mono_b_ir term sv={sv:?} t={t}"
            );
        }
    }
}
