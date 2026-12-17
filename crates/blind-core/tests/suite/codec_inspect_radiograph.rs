use blind_bigint::{BitBudget, Nat};
use blind_codec::{encode, Limits, Node, Row};
use blind_core::literal::eval_region_literal;
use blind_core::{GrowthLaw, MinimalSublanguage, Pool, PoolConfig, VarRole};
use blind_ir::{region_from_flat_ops, CompactOp};
use smallvec::SmallVec;
use std::time::Instant;

fn op(s: &[u32], g: &[u32], t: &[u32]) -> CompactOp {
    CompactOp::from_slices(s, g, t)
}

fn row_n(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(
        SmallVec::from_slice(s),
        SmallVec::from_slice(g),
        SmallVec::from_slice(t),
    ))
}

#[test]
fn wave22_inspect_sublanguages_roles_dag_and_growth_laws() {
    let mut pool = Pool::default();

    // 1) PID 7 = (0 || 1): PureD0, v0 draining/mortal -> v1 write-only sink/immortal, DAG 0 -> 1.
    let c7 = pool
        .inspect(&Nat::from_u64(7), &Limits::default(), None)
        .unwrap();
    assert_eq!(c7.canonical_pid, "7");
    assert!(c7.is_canonical);
    assert_eq!(c7.minimal_sublanguage, MinimalSublanguage::PureD0);
    assert_eq!(c7.width, 2);
    assert_eq!(c7.depth, 0);
    assert_eq!(c7.finite_mortal_vars, vec![0]);
    assert_eq!(c7.immortal_never_vars, vec![1]);
    assert!(c7.conditional_stop_vars.is_empty());
    assert_eq!(c7.var_roles[0].role, VarRole::MonotoneDraining);
    assert_eq!(c7.var_roles[1].role, VarRole::WriteOnlySink);
    assert_eq!(c7.components.len(), 2);
    assert_eq!(c7.components[0].downstream_sccs, vec![1]);
    assert_eq!(c7.components[1].upstream_sccs, vec![0]);
    assert!(c7.solver_recipe.iter().any(|s| s.contains("PureD0")));

    // 2) PureD0 exponential doubling: 0 -> 1 -> 0, 2; 2 -> 0.
    let exp_ir = region_from_flat_ops(
        vec![
            op(&[0], &[], &[1]),
            op(&[1], &[], &[0, 2]),
            op(&[2], &[], &[0]),
        ],
        3,
    );
    let c_exp = pool.inspect_ir(&exp_ir, None, None).unwrap();
    assert_eq!(c_exp.minimal_sublanguage, MinimalSublanguage::PureD0);
    assert!(c_exp.immortal_never_vars.contains(&0));
    assert!(c_exp
        .components
        .iter()
        .any(|c| c.growth_law == GrowthLaw::Exponential));

    // 3) PureD0 period-2 permutation: 0 -> 2, 1 -> 0, 2 -> 1.
    let per_ir = region_from_flat_ops(
        vec![
            op(&[0], &[], &[2]),
            op(&[1], &[], &[0]),
            op(&[2], &[], &[1]),
        ],
        3,
    );
    let c_per = pool.inspect_ir(&per_ir, None, None).unwrap();
    assert!(c_per
        .components
        .iter()
        .any(|c| c.growth_law == GrowthLaw::Periodic(2)));

    // 4) GuardFlowD0 with read-only guard v2: (0 | 2 | 1).
    let (gf_pid, _) = encode(&[row_n(&[0], &[2], &[1])], &Limits::d0()).unwrap();
    let c_gf = pool.inspect(&gf_pid, &Limits::d0(), Some(8)).unwrap();
    assert_eq!(c_gf.minimal_sublanguage, MinimalSublanguage::GuardFlowD0);
    assert!(c_gf
        .var_roles
        .iter()
        .any(|r| r.role == VarRole::ReadOnlyGuard && r.in_guard));
    assert!(c_gf
        .components
        .iter()
        .any(|c| !c.essential_guards.is_empty()));
    assert!(c_gf.solver_recipe.iter().any(|s| s.contains("GuardFlowD0")));

    // 5) FlatL0 FiniteSupply / ResourceLoop with Lyapunov grading: (0,1 -> 2), (2 -> 1).
    let l0_ir = region_from_flat_ops(vec![op(&[0, 1], &[], &[2]), op(&[2], &[], &[1])], 3);
    let c_l0 = pool.inspect_ir(&l0_ir, None, None).unwrap();
    assert_eq!(c_l0.minimal_sublanguage, MinimalSublanguage::FlatL0);
    assert!(c_l0.immortal_never_vars.contains(&1));
    assert!(c_l0.components.iter().any(|c| c.lyapunov_grading.is_some()));

    // 6) Hierarchical L1 (PID 4293974908 — k-state-idempotent macro-lowerable) & L2 (tanda4_alt_2p96).
    let c_4908 = pool
        .inspect(&Nat::from_u64(4_293_974_908), &Limits::default(), None)
        .unwrap();
    assert!(c_4908.depth >= 1);
    assert!(c_4908
        .solver_recipe
        .iter()
        .any(|s| s.contains("MacroLower")));

    let tanda_pid =
        Nat::from_decimal_str("3444076349770118074715967255015836845401740578851").unwrap();
    let c_tanda = pool.inspect(&tanda_pid, &Limits::default(), None).unwrap();
    assert_eq!(
        c_tanda.minimal_sublanguage,
        MinimalSublanguage::HierarchicalLk(2)
    );
    assert_eq!(c_tanda.depth, 2);
}

#[test]
fn wave22_inspect_simulation_free_and_mortality_soundness() {
    // Tiny 8-bit budget proves inspect never runs simulation or M^T v!
    let mut tight_pool = Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(8),
            max_matrix_bits: 8,
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    });
    let exp_ir = region_from_flat_ops(
        vec![
            op(&[0], &[], &[1]),
            op(&[1], &[], &[0, 2]),
            op(&[2], &[], &[0]),
        ],
        3,
    );
    let cert = tight_pool.inspect_ir(&exp_ir, None, None).unwrap();
    assert_eq!(cert.width, 3);

    // Differential mortality soundness across 150 real PIDs:
    // - immortal_never_vars NEVER hit 0 in 40 steps from positive init
    // - finite_mortal_vars ALWAYS hit 0 within width+1 steps from positive init
    // - exact disjoint partition of 0..width
    let mut pool = Pool::default();
    let lim = Limits::default();
    let mut checked = 0usize;
    for raw_pid in (1u64..=100).chain(4_293_974_890u64..4_293_974_950) {
        let pid = Nat::from_u64(raw_pid);
        let Ok(ir) = pool.analyze(&pid, &lim, None) else {
            continue;
        };
        if ir.width == 0 || ir.width > 16 {
            continue;
        }
        let c = pool.inspect(&pid, &lim, None).unwrap();
        let total_part = c.immortal_never_vars.len()
            + c.finite_mortal_vars.len()
            + c.conditional_stop_vars.len();
        assert_eq!(total_part, c.width, "partition mismatch on PID {raw_pid}");
        let init: Vec<Nat> = (0..c.width)
            .map(|i| Nat::from_u64(((i as u64 + raw_pid) % 4) + 1))
            .collect();
        for &iv in &c.immortal_never_vars {
            let lit = eval_region_literal(
                &ir,
                &init,
                &Nat::from_u64(40),
                Some(iv),
                &BitBudget::unbounded(),
            )
            .unwrap();
            assert!(
                !lit.terminated,
                "FALSE immortal var {iv} on PID {raw_pid}: zero at {:?}",
                lit.first_zero
            );
        }
        for &mv in &c.finite_mortal_vars {
            let lit = eval_region_literal(
                &ir,
                &init,
                &Nat::from_u64((c.width + 2) as u64),
                Some(mv),
                &BitBudget::unbounded(),
            )
            .unwrap();
            assert!(
                lit.terminated,
                "FALSE finite_mortal var {mv} on PID {raw_pid}"
            );
        }
        checked += 1;
    }
    assert!(
        checked >= 150,
        "expected >= 150 PIDs checked, got {checked}"
    );
}

#[test]
fn wave22_inspect_latency_under_half_ms() {
    let mut pool = Pool::default();
    let lim = Limits::default();
    let pids: Vec<Nat> = (1u64..=100)
        .chain(4_293_974_860u64..4_293_974_910)
        .chain(18_446_744_073_708_551_616u64..18_446_744_073_708_551_666)
        .map(Nat::from_u64)
        .collect();
    // Warm up allocator/thread state on first 5 PIDs.
    for p in &pids[..5] {
        let _ = pool.inspect(p, &lim, None).unwrap();
    }
    let t0 = Instant::now();
    for p in &pids {
        let c = pool.inspect(p, &lim, None).unwrap();
        assert!(!c.ir_hash.is_empty() && !c.quotient_hash.is_empty());
    }
    let avg_us = t0.elapsed().as_secs_f64() * 1e6 / pids.len() as f64;
    eprintln!(
        "Pool::inspect avg across {} PIDs = {avg_us:.2} us",
        pids.len()
    );
    #[cfg(not(debug_assertions))]
    {
        let ceiling = crate::lean_batch::perf_ceiling_f64(500.0);
        assert!(
            avg_us < ceiling,
            "Pool::inspect exceeded {ceiling:.1} us target: {avg_us:.2} us"
        );
    }
}
