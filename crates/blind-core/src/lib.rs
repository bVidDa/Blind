pub mod census;
mod census_fast_tree;
pub mod d0;
pub mod fractran;
pub mod hierarchy;
pub mod inspect;
pub use blind_its as its;
pub mod l0;
pub mod lean4_export;
pub mod literal;
pub mod pool;
pub mod proof_cert;
pub mod smt2_export;
pub mod tipl_parse;
pub mod types;

pub use census::{
    classify_region_engine, run_census, CensusClassStats, CensusReport, EngineClass,
    L1H1D0RegimeStats,
};
pub use inspect::{
    ComponentSummary, GrowthLaw, MinimalSublanguage, ProgramCertificate, VarRole, VarRoleSummary,
};
pub use pool::Pool;
pub use proof_cert::{
    export_lean4_theorem, prove_growth_certificate, prove_never_certificate,
    try_export_lean4_theorem, verify_proof_certificate, ProofAxiom, ProofCertificate, ProofError,
};
pub use smt2_export::export_smt2_theorem;
pub use tipl_parse::{
    compile_tipl_source, format_tipl_nodes, parse_tipl_source, TiplCompileReport,
    TiplL1ReductionSummary,
};
pub use types::{EvalError, EvalResult, PoolConfig, PoolStats, StopResult};

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::Nat;
    use blind_codec::{decode, encode, Limits, Node, Row};
    use blind_ir::lower_tree;
    use smallvec::smallvec;

    #[test]
    fn d0_pid7_matches_readme_contract() {
        let mut pool = Pool::default();
        let ir = pool
            .analyze(&Nat::from_u64(7), &Limits::default(), None)
            .unwrap();
        let res = pool
            .evaluate(
                &ir,
                &[Nat::from_u64(3), Nat::from_u64(4)],
                &Nat::from_u64(2),
                Some(0),
            )
            .unwrap();
        assert_eq!(res.values, vec![Nat::from_u64(0), Nat::from_u64(7)]);
        assert_eq!(res.steps, Nat::from_u64(1));
        assert_eq!(res.first_zero, StopResult::Found(Nat::from_u64(1)));
        assert!(res.terminated);
    }

    #[test]
    fn fibonacci_and_guarded_d0_match_literal_oracle() {
        let mut pool = Pool::default();
        // Fibonacci-like 2x2 matrix: x0 -> x1, x1 -> x0, x1 -> ... wait:
        // (0 -> 2), (1 -> 0, 2), (2 -> 1) => next(a, b) = (b, a+b)!
        let fib_tree = vec![
            Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![2])),
            Node::Ordinary(Row::new(smallvec![1], smallvec![], smallvec![0, 2])),
            Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1])),
        ];
        let (pid, order) = encode(&fib_tree, &Limits::default()).unwrap();
        let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
        let orig_init = [Nat::from_u64(1), Nat::from_u64(1), Nat::ZERO];
        let init: Vec<Nat> = order
            .iter()
            .map(|&orig| orig_init[orig as usize].clone())
            .collect();
        let stop_v = order.iter().position(|&orig| orig == 0).unwrap();
        let fast = pool
            .evaluate(&ir, &init, &Nat::from_u64(40), Some(stop_v))
            .unwrap();
        let lit = literal::eval_region_literal(
            &ir,
            &init,
            &Nat::from_u64(40),
            Some(stop_v),
            &pool.config().bit_budget,
        )
        .unwrap();
        assert_eq!(fast.values, lit.values);
        assert_eq!(fast.first_zero, StopResult::Never);

        // Guarded D0 cycle: test against literal across PIDs 1..150
        for p in 1u64..=150 {
            let tree = decode(&Nat::from_u64(p), &Limits::d0(), None).unwrap();
            let ir_p = lower_tree(&tree).unwrap();
            let x0 = vec![Nat::from_u64(3); ir_p.width];
            for sv in [None, Some(0)] {
                let fast = pool.evaluate(&ir_p, &x0, &Nat::from_u64(25), sv).unwrap();
                let lit = literal::eval_region_literal(
                    &ir_p,
                    &x0,
                    &Nat::from_u64(25),
                    sv,
                    &pool.config().bit_budget,
                )
                .unwrap();
                assert_eq!(fast.values, lit.values, "PID {p} sv={sv:?} values mismatch");
                assert_eq!(fast.steps, lit.steps, "PID {p} sv={sv:?} steps mismatch");
                assert_eq!(
                    fast.terminated, lit.terminated,
                    "PID {p} sv={sv:?} terminated mismatch"
                );
            }
        }
    }

    #[test]
    fn resource_loops_1771_1879_2402_2420_match_literal_and_scale() {
        let mut pool = Pool::default();
        for pid in [1771u64, 1879, 2402, 2420] {
            let ir = pool
                .analyze(&Nat::from_u64(pid), &Limits::l0(), None)
                .unwrap();
            let init = vec![
                Nat::from_u64(17),
                Nat::from_u64(5),
                Nat::from_u64(2),
                Nat::from_u64(1),
            ][..ir.width]
                .to_vec();
            for sv in [None, Some(0)] {
                let fast = pool.evaluate(&ir, &init, &Nat::from_u64(50), sv).unwrap();
                let lit = literal::eval_region_literal(
                    &ir,
                    &init,
                    &Nat::from_u64(50),
                    sv,
                    &pool.config().bit_budget,
                )
                .unwrap();
                assert_eq!(fast.values, lit.values, "PID {pid} values mismatch");
                assert_eq!(fast.steps, lit.steps, "PID {pid} steps mismatch");
                assert_eq!(fast.terminated, lit.terminated);
            }
        }

        // Large-horizon quadratic/triangular countdown using CALL + inductive acceleration:
        // Body: (0, 1 -> 7), (7 -> 1) subtracts x1 from x0 while preserving x1!
        // Then (2 -> 1, 4), (4 -> 2) increments x1 by 1; (5 -> 3, 6), (6 -> 5) restores timer x3=1.
        // At k=1000, x0 drops quadratically: sum_{i=1..1000} i = 500,500!
        let outer_tri = vec![
            Node::Call {
                header: Row::new(smallvec![3], smallvec![], smallvec![]),
                body: vec![
                    Node::Ordinary(Row::new(smallvec![0, 1], smallvec![], smallvec![7])),
                    Node::Ordinary(Row::new(smallvec![7], smallvec![], smallvec![1])),
                ],
            },
            Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1, 4])),
            Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
            Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![3, 6])),
            Node::Ordinary(Row::new(smallvec![6], smallvec![], smallvec![5])),
        ];
        let (tri_pid, order) = encode(&outer_tri, &Limits::default()).unwrap();
        let tri_ir = pool.analyze(&tri_pid, &Limits::default(), None).unwrap();
        let orig_tri = [
            Nat::from_u64(1_000_000),
            Nat::from_u64(1),
            Nat::from_u64(1),
            Nat::from_u64(1),
            Nat::ZERO,
            Nat::from_u64(1),
            Nat::ZERO,
            Nat::ZERO,
        ];
        let tri_init: Vec<Nat> = order
            .iter()
            .map(|&orig| orig_tri[orig as usize].clone())
            .collect();
        let pos0 = order.iter().position(|&orig| orig == 0).unwrap();
        let pos1 = order.iter().position(|&orig| orig == 1).unwrap();
        let tri_res = pool
            .evaluate(&tri_ir, &tri_init, &Nat::from_u64(1000), None)
            .unwrap();
        assert_eq!(tri_res.values[pos0], Nat::from_u64(499_500));
        assert_eq!(tri_res.values[pos1], Nat::from_u64(1001));

        // Now test huge T = 10_000_000 with x0 = 500_000_500_000 and STOP on x0!
        let mut orig_huge = orig_tri;
        orig_huge[0] = Nat::from_u64(500_000_500_000);
        let huge_init: Vec<Nat> = order
            .iter()
            .map(|&orig| orig_huge[orig as usize].clone())
            .collect();
        let stop_res = pool
            .evaluate(&tri_ir, &huge_init, &Nat::from_u64(10_000_000), Some(pos0))
            .unwrap();
        assert_eq!(stop_res.steps, Nat::from_u64(1_000_000));
        assert!(stop_res.terminated);
        assert_eq!(stop_res.values[pos0], Nat::ZERO);
    }

    #[test]
    fn t1_root_accelerates_large_child_call() {
        let mut pool = Pool::default();
        // Root runs T=1 calling a quadratic triangular countdown child with B=1_000_000!
        // Child body: (0, 1 -> 5), (5 -> 1), (2 -> 1, 4), (4 -> 2)
        // Each child pass subtracts x1 from x0 and increments x1 by x2=1.
        let tree = vec![Node::Call {
            header: Row::new(smallvec![3], smallvec![], smallvec![]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![0, 1], smallvec![], smallvec![5])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![1])),
                Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1, 4])),
                Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
            ],
        }];
        let (pid, order) = encode(&tree, &Limits::default()).unwrap();
        let ir = pool.analyze(&pid, &Limits::default(), None).unwrap();
        let orig = [
            Nat::from_u64(500_000_500_000), // x0 = sum_{i=1..1_000_000} i
            Nat::from_u64(1),               // x1
            Nat::from_u64(1),               // x2
            Nat::from_u64(1_000_000),       // x3 = timer B
            Nat::ZERO,                      // x4
            Nat::ZERO,                      // x5
        ];
        let init: Vec<Nat> = order.iter().map(|&o| orig[o as usize].clone()).collect();
        let pos0 = order.iter().position(|&o| o == 0).unwrap();
        let pos1 = order.iter().position(|&o| o == 1).unwrap();
        let res = pool.evaluate(&ir, &init, &Nat::ONE, None).unwrap();
        assert_eq!(res.values[pos0], Nat::ZERO);
        assert_eq!(res.values[pos1], Nat::from_u64(1_000_001));
    }

    #[test]
    fn memory_budget_enforces_lru_eviction() {
        let cfg = PoolConfig {
            max_ram_bytes: 2048,
            ..PoolConfig::default()
        };
        let mut pool = Pool::new(cfg);
        for p in 1u64..=80 {
            let _ = pool
                .analyze(&Nat::from_u64(p), &Limits::l0(), None)
                .unwrap();
        }
        let stats = pool.stats();
        assert!(
            stats.evictions > 0,
            "expected LRU evictions under tight RAM budget"
        );
        assert!(stats.tracked_bytes <= 2048 + 512); // bounded near ceiling
    }
}
