//! Phase 3 L0 Pipeline Convergence regression suite:
//! - Warm `Pool::evaluate` parity with cold `eval_l0_collaborative` on parametric / positive-regime /
//!   periodic-stride L0 machines (PID 1908943, 20598152, 1223239, 2440309, 3342217, 6686005).
//! - `Pool::first_zero_until` at T = 10^12 on exponential positive-regime PIDs without `EvalError::Budget`.
//! - Cached `PhaseAtlas` O(1) `StopResult::Never` hit in `Pool::first_zero_until` and `Halts` fast-exit
//!   (`None`) in `Pool::prove_never` (verifying Coordinator Pre-Step P0 fix).
//! - `cvass_never` post-transient countdown guard-lock & `PassModularInvariant` fallback
//!   (verifying Coordinator Pre-Step P0 fix).

use std::sync::Arc;
use std::time::Instant;

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_core::l0::cvass_never::{try_prove_never_cvass_mod, NeverCertificate};
use blind_core::l0::phase::eval_l0_collaborative;
use blind_core::l0::PhaseKind;
use blind_core::literal::eval_region_literal;
use blind_core::pool::Pool;
use blind_core::{PoolConfig, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};

fn decode_l0(pid: u64) -> (Arc<RegionIr>, Vec<CompactOp>, usize) {
    let nodes = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
    let ir = lower_tree(&nodes).unwrap();
    let ops = ir.flat_ops().unwrap().to_vec();
    let w = ir.width;
    (ir, ops, w)
}

fn nats(xs: &[u64]) -> Vec<Nat> {
    xs.iter().copied().map(Nat::from_u64).collect()
}

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

#[test]
fn warm_pool_pid_1908943_t1e18_parity_no_hang() {
    let (ir, ops, w) = decode_l0(1_908_943);
    let init = nats(&[1, 2, 100, 3]);
    let t18 = Nat::from_u64(1_000_000_000_000_000_000);
    let bgt = BitBudget::default();

    let cold = eval_l0_collaborative(&ops, w, &init, &t18, Some(2), &bgt, true).unwrap();
    assert_eq!(cold.first_zero, StopResult::Never);

    let mut pool = Pool::new(PoolConfig::default());
    // First call compiles L0Plan; second call hits warm L0PlanCache.
    let warm1 = pool.evaluate(&ir, &init, &t18, Some(2)).unwrap();
    let t0 = Instant::now();
    let warm2 = pool.evaluate(&ir, &init, &t18, Some(2)).unwrap();
    let elapsed_ms = t0.elapsed().as_millis();

    assert_eq!(warm1.values, cold.values, "warm1 values mismatch");
    assert_eq!(warm1.steps, cold.steps);
    assert_eq!(warm1.first_zero, StopResult::Never);
    assert_eq!(warm2.values, cold.values, "warm2 values mismatch");
    assert_eq!(warm2.steps, cold.steps);
    assert_eq!(warm2.first_zero, StopResult::Never);
    let ceiling = crate::lean_batch::perf_ceiling_u128(500);
    assert!(
        elapsed_ms < ceiling,
        "warm PID 1908943 at T=10^18 took {elapsed_ms}ms (ceiling {ceiling}ms)"
    );

    // Also verify with dynamic induction disabled on Pool (`!dyn_en` branch).
    let mut pool_nodyn = Pool::new(PoolConfig {
        enable_dynamic_induction: false,
        ..PoolConfig::default()
    });
    let warm_nodyn = pool_nodyn.evaluate(&ir, &init, &t18, Some(2)).unwrap();
    assert_eq!(warm_nodyn.values, cold.values);
    assert_eq!(warm_nodyn.first_zero, StopResult::Never);
}

#[test]
fn warm_pool_pid_20598152_periodic_stride_t1e5_fast_and_exact() {
    let (ir, ops, w) = decode_l0(20_598_152);
    let init = nats(&[1, 6, 4, 1, 2]);
    let bgt = BitBudget::default();

    // Small-horizon literal parity check first.
    let mut pool = Pool::new(PoolConfig::default());
    for t in [1u64, 4, 10, 40, 120] {
        let tn = Nat::from_u64(t);
        let lit = eval_region_literal(&ir, &init, &tn, Some(0), &bgt).unwrap();
        let warm = pool.evaluate(&ir, &init, &tn, Some(0)).unwrap();
        assert_eq!(warm.values, lit.values, "20598152 values mismatch at t={t}");
        assert_eq!(warm.steps, lit.steps);
        assert!(!warm.terminated);
    }

    // T = 10^5: warm Pool::evaluate must match cold & exact periodic stride, and run fast.
    let t1e5 = Nat::from_u64(100_000);
    let cold = eval_l0_collaborative(&ops, w, &init, &t1e5, Some(0), &bgt, true).unwrap();
    assert_eq!(cold.first_zero, StopResult::Never);

    let warm1 = pool.evaluate(&ir, &init, &t1e5, Some(0)).unwrap();
    let t0 = Instant::now();
    let warm2 = pool.evaluate(&ir, &init, &t1e5, Some(0)).unwrap();
    let elapsed_ms = t0.elapsed().as_millis();

    assert_eq!(warm1.values, cold.values);
    assert_eq!(warm1.first_zero, StopResult::Never);
    assert_eq!(warm2.values, cold.values);
    assert_eq!(warm2.first_zero, StopResult::Never);
    let ceiling = crate::lean_batch::perf_ceiling_u128(25);
    assert!(
        elapsed_ms < ceiling,
        "warm PID 20598152 at T=10^5 took {elapsed_ms}ms (ceiling {ceiling}ms)"
    );

    // Also verify analytic formula: prefix t0=4, period p=6, stride d=[0,0,0,0,10].
    let k = (100_000u64 - 4) / 6;
    let r = (100_000u64 - 4) % 6;
    let mut expected = eval_region_literal(&ir, &init, &Nat::from_u64(4 + r), None, &bgt)
        .unwrap()
        .values;
    expected[4] = expected[4].add_ref(&Nat::from_u64(k * 10));
    assert_eq!(warm2.values, expected);
}

#[test]
fn warm_pool_parametric_and_positive_regime_corpus_parity() {
    let ub = BitBudget::unbounded();
    let bgt = BitBudget::default();

    // 1) PID 1223239 on huge 2^130 input & T = 2^140 (both exact-hit and Never).
    let (ir_122, ops_122, w_122) = decode_l0(1_223_239);
    let pow130 = Nat::from_u64(2).pow_u64_budget(130, &ub).unwrap();
    let a = pow130.add_u64(7);
    let c = pow130.add_u64(11);
    let s = a.add_ref(&c);
    let q = Nat::from_u64(2)
        .pow_u64_budget(129, &ub)
        .unwrap()
        .add_u64(12_345);
    let qs = q.mul_ref(&s);
    let huge_t = Nat::from_u64(2).pow_u64_budget(140, &ub).unwrap();

    let mut pool = Pool::new(PoolConfig {
        bit_budget: ub,
        ..PoolConfig::default()
    });
    let init_hit = vec![a.clone(), c.add_ref(&qs), c.clone()];
    let cold_hit =
        eval_l0_collaborative(&ops_122, w_122, &init_hit, &huge_t, Some(2), &ub, true).unwrap();
    let warm_hit = pool.evaluate(&ir_122, &init_hit, &huge_t, Some(2)).unwrap();
    assert_eq!(warm_hit.values, cold_hit.values);
    assert_eq!(warm_hit.steps, q.add_u64(2));
    assert_eq!(warm_hit.first_zero, StopResult::Found(q.add_u64(2)));
    assert!(warm_hit.terminated);

    let init_nev = vec![a, c.add_ref(&qs).add_u64(1), c];
    let cold_nev =
        eval_l0_collaborative(&ops_122, w_122, &init_nev, &huge_t, Some(2), &ub, true).unwrap();
    let warm_nev = pool.evaluate(&ir_122, &init_nev, &huge_t, Some(2)).unwrap();
    assert_eq!(warm_nev.values, cold_nev.values);
    assert_eq!(warm_nev.first_zero, StopResult::Never);
    assert!(!warm_nev.terminated);

    // 2) PID 2440309 (GeometricSaturation) at T = 10^18.
    let (ir_244, ops_244, w_244) = decode_l0(2_440_309);
    let init_244: Vec<Nat> = [1u64, 1, 100, 1, 2, 3]
        .iter()
        .take(w_244)
        .copied()
        .map(Nat::from_u64)
        .collect();
    let t18 = Nat::from_u64(1_000_000_000_000_000_000);
    let cold_244 =
        eval_l0_collaborative(&ops_244, w_244, &init_244, &t18, Some(0), &bgt, true).unwrap();
    let mut pool_def = Pool::new(PoolConfig::default());
    let warm_244 = pool_def
        .evaluate(&ir_244, &init_244, &t18, Some(0))
        .unwrap();
    assert_eq!(warm_244.values, cold_244.values);
    assert_eq!(warm_244.first_zero, StopResult::Never);

    // 3) PID 3342217 & PID 6686005 (PositiveRegime) warm parity at T = 2000.
    for pid in [3_342_217u64, 6_686_005] {
        let (ir, ops, w) = decode_l0(pid);
        let init = nats(&[1, 1, 1, 1]);
        let t2000 = Nat::from_u64(2000);
        let cold = eval_l0_collaborative(&ops, w, &init, &t2000, Some(2), &bgt, true).unwrap();
        let warm1 = pool_def.evaluate(&ir, &init, &t2000, Some(2)).unwrap();
        let warm2 = pool_def.evaluate(&ir, &init, &t2000, Some(2)).unwrap();
        assert_eq!(warm1.values, cold.values, "PID {pid} warm1 values");
        assert_eq!(warm1.first_zero, StopResult::Never, "PID {pid} warm1 fz");
        assert_eq!(warm2.values, cold.values, "PID {pid} warm2 values");
        assert_eq!(warm2.first_zero, StopResult::Never, "PID {pid} warm2 fz");

        let warm_sv1 = pool_def.evaluate(&ir, &init, &t2000, Some(1)).unwrap();
        assert_eq!(warm_sv1.first_zero, StopResult::Found(Nat::ONE));
        assert!(warm_sv1.terminated);
    }
}

#[test]
fn first_zero_until_t1e12_exponential_positive_regime_no_budget_err() {
    let mut pool = Pool::new(PoolConfig::default());
    let t12 = Nat::from_u64(1_000_000_000_000);
    let init = nats(&[1, 1, 1, 1]);

    for pid in [3_342_217u64, 3_343_513, 6_686_005] {
        let (ir, _, _) = decode_l0(pid);
        let sr = pool
            .first_zero_until(&ir, &init, &t12, 2)
            .unwrap_or_else(|e| panic!("PID {pid} at T=10^12 must not fail with {e:?}"));
        assert_eq!(
            sr,
            StopResult::Never,
            "PID {pid} sv=2 at T=10^12 must resolve StopResult::Never"
        );
        // Small horizon T=10 on halting variable sv=1 still returns exact Found(1).
        let sr_halt = pool
            .first_zero_until(&ir, &init, &Nat::from_u64(10), 1)
            .unwrap();
        assert_eq!(sr_halt, StopResult::Found(Nat::ONE));
    }
}

#[test]
fn cached_phase_atlas_never_hit_in_first_zero_and_halts_fast_exit_in_prove_never() {
    // Simple 2-variable delta machine: (x0, x1) -> x2; x2 -> x1
    // When x0 <= x1: x0 hits 0 at t=1 (Halts); when x0 > x1: x0 drops by x1 each pass?
    // Even cleaner: (x0, x1) -> x2 (x2 is sink, x0 & x1 both consumed by min(x0, x1)).
    //   - If x0 > x1: after 1 pass x0 = x0 - x1 > 0, x1 = 0 -> x0 stays positive forever (NeverHalt)!
    //   - If x0 <= x1 (with x0 > 0): after 1 pass x0 = 0 (Halts at t=1)!
    let ops = vec![op(&[0, 1], &[], &[2])];
    let ir = region_from_flat_ops(ops, 3);
    let mut pool = Pool::new(PoolConfig::default());

    let atlas = pool
        .get_or_build_phase_atlas(&ir, 0)
        .expect("3-var delta must build PhaseAtlas");
    let never_init = nats(&[10, 3, 0]);
    let halts_init = nats(&[3, 10, 0]);
    assert!(atlas.classify_state(&never_init).phase.is_never_halt());
    assert!(matches!(
        atlas.classify_state(&halts_init).phase,
        PhaseKind::Halts { .. }
    ));

    // 1) Cached PhaseAtlas O(1) StopResult::Never hit in Pool::first_zero_until.
    let sr_never = pool
        .first_zero_until(&ir, &never_init, &Nat::from_u64(1_000_000_000_000), 0)
        .unwrap();
    assert_eq!(sr_never, StopResult::Never);

    // 2) Halts state in first_zero_until MUST NOT short-circuit to Never; must return exact Found(1).
    let sr_halts = pool
        .first_zero_until(&ir, &halts_init, &Nat::from_u64(10), 0)
        .unwrap();
    assert_eq!(sr_halts, StopResult::Found(Nat::ONE));

    // 3) Cached PhaseAtlas Halts fast-exit (`None`) in Pool::prove_never (Coordinator P0 fix).
    let hits_before = pool.phase_atlas_cache_stats().1;
    assert!(
        pool.prove_never(&ir, &halts_init, 0, None).is_none(),
        "Halts state must fast-exit None from Pool::prove_never"
    );
    assert!(
        pool.phase_atlas_cache_stats().1 > hits_before,
        "Pool::prove_never must consult cached PhaseAtlas"
    );

    // 4) Never state in Pool::prove_never certifies cleanly from cached atlas.
    assert!(
        pool.prove_never(&ir, &never_init, 0, None).is_some(),
        "Never state must certify from cached PhaseAtlas"
    );
}

#[test]
fn cvass_never_post_transient_countdown_guard_lock_and_pass_modular_fallback() {
    // 1) Post-transient countdown guard-lock:
    //    x0 = 100 (stop_var), x1 = 1 (unit), x2 = 5 (countdown guard), x3 = 0 (sink).
    //    op0: (x0, x1 | x2 -> x1, x3)  [drains x0 by 1 while x2 > 0]
    //    op1: (x2, x1 -> x1, x3)       [decrements x2 by 1 each pass: 5->4->3->2->1->0]
    //    On passes 1..4, support mask {0,1,2,3} repeats identically!
    //    Coordinator P0 fix ensures probe does NOT break on repeated mask, so it reaches pass 5
    //    where x2 == 0 and certifies `RecurrentGuardLock { prefix_steps: 5 }`.
    let ops_countdown = vec![op(&[0, 1], &[2], &[1, 3]), op(&[2, 1], &[], &[1, 3])];
    let init_countdown = nats(&[100, 1, 5, 0]);
    let cert_lock = try_prove_never_cvass_mod(&ops_countdown, 4, &init_countdown, 0)
        .expect("countdown guard-lock must certify Never");
    assert_eq!(
        cert_lock,
        NeverCertificate::RecurrentGuardLock { prefix_steps: 5 }
    );

    // 2) PassModularInvariant fallback:
    //    Canonical TIPL `x0 -> 3*x0` (Farkas UNSAT, guard-lock probe does not lock,
    //    so `try_prove_never_cvass_mod` falls through to `PassModularInvariant`).
    let ops_3x = vec![
        op(&[0], &[], &[1, 2]),
        op(&[1], &[], &[0, 3]),
        op(&[2], &[], &[0]),
        op(&[3], &[], &[0]),
    ];
    let init_3x = nats(&[5, 0, 0, 0]);
    let cert_mod = try_prove_never_cvass_mod(&ops_3x, 4, &init_3x, 0)
        .expect("3x must fall back to PassModularInvariant");
    assert_eq!(
        cert_mod,
        NeverCertificate::PassModularInvariant {
            modulus: 2,
            residue: 1,
            support_zero_mask: (1u64 << 1) | (1u64 << 2) | (1u64 << 3),
        }
    );
}
