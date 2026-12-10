use blind_bigint::{BitBudget, Nat};
use blind_codec::{Limits, Node, Row};
use blind_core::d0::{MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use blind_core::hierarchy::clocks::{resolve_autonomous_child_stop, ClockQuery};
use blind_core::hierarchy::lift::try_eval_l1_resource_loop;
use blind_core::literal::eval_region_literal;
use blind_core::{EvalError, Pool, PoolConfig, StopResult};
use blind_ir::{lower_tree, region_from_flat_ops, CompactOp, RegionIr};
use smallvec::SmallVec;
use std::collections::BTreeSet;
use std::sync::Arc;

fn pow2(k: u32) -> Nat {
    Nat::from_u64(2)
        .pow_u64_budget(u64::from(k), &BitBudget::unbounded())
        .unwrap()
}

fn nats(v: &[u64]) -> Vec<Nat> {
    v.iter().map(|&x| Nat::from_u64(x)).collect()
}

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

fn call_n(s: &[u32], g: &[u32], t: &[u32], body: Vec<Node>) -> Node {
    Node::Call {
        header: Row::new(
            SmallVec::from_slice(s),
            SmallVec::from_slice(g),
            SmallVec::from_slice(t),
        ),
        body,
    }
}

fn collect_ord(nodes: &[Node], seen: &mut BTreeSet<u32>, out: &mut Vec<u32>) {
    for n in nodes {
        match n {
            Node::Ordinary(r) => {
                for &v in r.sources.iter().chain(&r.guards).chain(&r.targets) {
                    if seen.insert(v) {
                        out.push(v);
                    }
                }
            }
            Node::Call { header, body } => {
                for &v in header
                    .sources
                    .iter()
                    .chain(&header.guards)
                    .chain(&header.targets)
                {
                    if seen.insert(v) {
                        out.push(v);
                    }
                }
                collect_ord(body, seen, out);
            }
        }
    }
}

fn build_tree(nodes: &[Node]) -> (Arc<RegionIr>, Vec<u32>) {
    let ir = lower_tree(nodes).unwrap();
    let (mut seen, mut ord) = (BTreeSet::new(), Vec::with_capacity(ir.width));
    collect_ord(nodes, &mut seen, &mut ord);
    (ir, ord)
}

fn remap(orig: &[u64], ord: &[u32]) -> Vec<Nat> {
    ord.iter()
        .map(|&v| Nat::from_u64(orig[v as usize]))
        .collect()
}

fn idx_of(ord: &[u32], orig: u32) -> usize {
    ord.iter().position(|&v| v == orig).unwrap()
}

fn tight_pool(max_bits: u64) -> Pool {
    Pool::new(PoolConfig {
        bit_budget: BitBudget {
            max_value_bits: Some(max_bits),
            max_matrix_bits: max_bits,
            ..BitBudget::default()
        },
        ..PoolConfig::default()
    })
}

fn assert_fz_parity(
    pool: &mut Pool,
    ir: &RegionIr,
    init: &[Nat],
    steps: u64,
    sv: usize,
    ext_steps: u64,
    label: &str,
) -> StopResult {
    let t = Nat::from_u64(steps);
    let fast = pool.first_zero_until(ir, init, &t, sv).unwrap();
    let lit = eval_region_literal(ir, init, &t, Some(sv), &BitBudget::unbounded()).unwrap();
    match (&fast, lit.terminated) {
        (StopResult::Found(ft), true) => {
            assert_eq!(StopResult::Found(ft.clone()), lit.first_zero, "{label}");
        }
        (StopResult::Never, false) => {
            let lit_ext = eval_region_literal(
                ir,
                init,
                &Nat::from_u64(ext_steps),
                Some(sv),
                &BitBudget::unbounded(),
            )
            .unwrap();
            assert!(
                !lit_ext.terminated,
                "FALSE StopResult::Never on {label}: literal zero at {:?}!",
                lit_ext.first_zero
            );
        }
        (StopResult::UpTo(u), false) => {
            assert_eq!(u, &t, "{label} UpTo horizon mismatch");
        }
        _ => panic!(
            "{label}: fast={fast:?} vs lit=({:?}, term={})",
            lit.first_zero, lit.terminated
        ),
    }
    fast
}

#[test]
fn wave23_date_only_zero_materialization_pured0_guardflow_linear_2p96() {
    let huge = pow2(96);

    // 1) PureD0 with exponential doubling on v0 (overflows 64-bit budget by t=65),
    //    plus a 2-cycle v2<->v3 (with v2=1, v3=1 -> Never) and draining chain v4->v5.
    let pure_ops = vec![
        op(&[0], &[], &[1]),
        op(&[1], &[], &[0, 6]),
        op(&[6], &[], &[0]), // v0 doubles every pass!
        op(&[2], &[], &[3]),
        op(&[3], &[], &[2]),
        op(&[4], &[], &[5]),
    ];
    let pure_ir = region_from_flat_ops(pure_ops, 7);
    let init = nats(&[1, 0, 1, 1, 1, 0, 0]);
    let mut pool = tight_pool(64);
    // Full evaluation of v0 fails BitBudget at T=2^96, proving M^T v cannot be materialized.
    assert!(matches!(
        pool.evaluate(&pure_ir, &init, &huge, None),
        Err(EvalError::Budget(_))
    ));
    assert_eq!(
        pool.first_zero_until(&pure_ir, &init, &huge, 0).unwrap(),
        StopResult::Never
    );
    assert_eq!(
        pool.first_zero_until(&pure_ir, &init, &huge, 2).unwrap(),
        StopResult::Never
    );
    assert_eq!(
        pool.first_zero_until(&pure_ir, &init, &huge, 4).unwrap(),
        StopResult::Found(Nat::ONE)
    );
    // Also test a variable that hits zero at t=2 (v4 -> v5 -> v7) with horizon 1 -> UpTo(1) (NOT Never!).
    let chain_ir = region_from_flat_ops(
        vec![
            op(&[0], &[], &[1]),
            op(&[1], &[], &[0, 2]),
            op(&[2], &[], &[0]),
            op(&[4], &[], &[5]),
            op(&[3], &[], &[4]),
        ],
        6,
    );
    let c_init = nats(&[1, 0, 0, 1, 1, 0]);
    assert_eq!(
        pool.first_zero_until(&chain_ir, &c_init, &Nat::ONE, 4)
            .unwrap(),
        StopResult::UpTo(Nat::ONE)
    );
    assert_eq!(
        pool.first_zero_until(&chain_ir, &c_init, &huge, 4).unwrap(),
        StopResult::Found(Nat::from_u64(2))
    );

    // 2) GuardFlowD0 with exponential doubling on v0 guarded by true period-2 oscillating v2<->v3 (via tmp v7).
    let gf_ops = vec![
        op(&[0], &[2], &[1]),
        op(&[1], &[2], &[0, 6]),
        op(&[6], &[], &[0]),
        op(&[2], &[], &[7]),
        op(&[3], &[], &[2]),
        op(&[7], &[], &[3]),
        op(&[4], &[2], &[5]),
    ];
    let gf_ir = region_from_flat_ops(gf_ops, 8);
    let gf_init = nats(&[1, 0, 1, 0, 1, 0, 0, 0]);
    assert!(matches!(
        pool.evaluate(&gf_ir, &gf_init, &huge, None),
        Err(EvalError::Budget(_))
    ));
    assert_eq!(
        pool.first_zero_until(&gf_ir, &gf_init, &huge, 0).unwrap(),
        StopResult::Never
    );
    assert_eq!(
        pool.first_zero_until(&gf_ir, &gf_init, &huge, 2).unwrap(),
        StopResult::Found(Nat::ONE)
    );
    assert_eq!(
        pool.first_zero_until(&gf_ir, &gf_init, &huge, 4).unwrap(),
        StopResult::Found(Nat::from_u64(2))
    );
    assert_fz_parity(&mut pool, &gf_ir, &gf_init, 10, 0, 60, "gf_sv0");
    assert_fz_parity(&mut pool, &gf_ir, &gf_init, 10, 2, 60, "gf_sv2");
    assert_fz_parity(&mut pool, &gf_ir, &gf_init, 10, 4, 60, "gf_sv4");

    // 3) LinearPass / PostPass1::LinearAfterOne flat L0 with exponential doubling under tight budget:
    //    dead delta (7, 8) -> drained on pass 1, leaving doubling v0 and self-sustaining v2.
    let pp1_ops = vec![
        op(&[7, 8], &[], &[]),
        op(&[0], &[], &[1]),
        op(&[1], &[], &[0, 6]),
        op(&[6], &[], &[0]),
        op(&[2], &[], &[3]),
        op(&[3], &[], &[2]),
    ];
    let pp1_ir = region_from_flat_ops(pp1_ops, 9);
    let pp1_init = nats(&[1, 0, 1, 1, 0, 0, 0, 5, 3]);
    assert_eq!(
        pool.first_zero_until(&pp1_ir, &pp1_init, &huge, 0).unwrap(),
        StopResult::Never
    );
    assert_eq!(
        pool.first_zero_until(&pp1_ir, &pp1_init, &huge, 8).unwrap(),
        StopResult::Found(Nat::ONE)
    );
}

#[test]
fn wave23_support_graph_backward_cone_slicing_and_crt() {
    // 40-var SupportMatrix with unrelated prime-length cycles (2, 3, 5, 7, 11 => LCM 2310)
    // plus an isolated 3-var chain 37 -> 38 -> 39.
    let w = 40usize;
    let mut data = vec![Nat::ZERO; w * w];
    let mut add_cyc = |start: usize, len: usize| {
        for i in 0..len {
            let from = start + i;
            let to = start + (i + 1) % len;
            data[to * w + from] = Nat::ONE;
        }
    };
    add_cyc(0, 2);
    add_cyc(2, 3);
    add_cyc(5, 5);
    add_cyc(10, 7);
    add_cyc(17, 11);
    // 3-var chain 37 -> 38 -> 39
    data[38 * w + 37] = Nat::ONE;
    data[39 * w + 38] = Nat::ONE;

    let smat = SupportMatrix::from_nat_matrix(&NatMatrix::from_dense(w, w, data));
    let cone39 = smat.backward_cone_u64(39);
    assert_eq!(cone39, (1u64 << 37) | (1u64 << 38) | (1u64 << 39));

    let mut start = MaskKey::zeros(w);
    for b in [0, 2, 5, 10, 17, 37, 38, 39] {
        start.set(b);
    }
    let mut sg = SupportGraph::new(smat.clone());
    assert_eq!(sg.first_zero(&start, 37), StopResult::Found(Nat::ONE));
    assert_eq!(
        sg.first_zero(&start, 38),
        StopResult::Found(Nat::from_u64(2))
    );
    assert_eq!(
        sg.first_zero(&start, 39),
        StopResult::Found(Nat::from_u64(3))
    );
    assert_eq!(sg.first_zero(&start, 0), StopResult::Found(Nat::ONE));
    assert_eq!(sg.first_zero(&start, 17), StopResult::Found(Nat::ONE));

    // Also test width=68 (> 64 multi-word) backward cone slicing.
    let w68 = 68usize;
    let mut d68 = vec![Nat::ZERO; w68 * w68];
    d68[w68] = Nat::ONE;
    d68[1] = Nat::ONE; // 0 <-> 1
    d68[66 * w68 + 65] = Nat::ONE;
    d68[67 * w68 + 66] = Nat::ONE; // 65 -> 66 -> 67
    let sm68 = SupportMatrix::from_nat_matrix(&NatMatrix::from_dense(w68, w68, d68));
    let cone67 = sm68.backward_cone(67);
    assert!(cone67.test(65) && cone67.test(66) && cone67.test(67) && !cone67.test(0));
    let mut s68 = MaskKey::zeros(w68);
    for b in [0, 1, 65, 66, 67] {
        s68.set(b);
    }
    let mut sg68 = SupportGraph::new(sm68);
    assert_eq!(sg68.first_zero(&s68, 0), StopResult::Never);
    assert_eq!(
        sg68.first_zero(&s68, 67),
        StopResult::Found(Nat::from_u64(3))
    );
}

#[test]
fn wave23_l0_stop_solvers_core_quotient_and_saturated_under_tight_budget() {
    // Produced-reservoir L0: reservoir v0 drained by unit v1 GUARDED by v3,
    // while v3 doubles every step (v3 -> v4 -> v3,v5; v5 -> v3).
    // Because v3 guards (0, 1 | 3 | 2), v3 is IN the backward cone of v0 (date_slice cannot drop it!),
    // so full pool.evaluate(&ir, &init, &t_big, Some(0)) fails BitBudget at T=2000,
    // while Pool::first_zero_until resolves v0's exact crossing date via first_zero_saturated!
    let ops = vec![
        op(&[0, 1], &[3], &[2]),
        op(&[2], &[], &[1]),
        op(&[3], &[], &[4]),
        op(&[4], &[], &[3, 5]),
        op(&[5], &[], &[3]),
    ];
    let ir = region_from_flat_ops(ops, 6);
    let init = nats(&[500, 1, 0, 1, 0, 0]);
    let mut pool = tight_pool(64);
    let t_big = Nat::from_u64(2000);
    assert!(matches!(
        pool.evaluate(&ir, &init, &t_big, Some(0)),
        Err(EvalError::Budget(_))
    ));
    assert_eq!(
        pool.first_zero_until(&ir, &init, &t_big, 0).unwrap(),
        StopResult::Found(Nat::from_u64(500))
    );
    // Horizon before crossing (T=200 < 500): must return UpTo(200), NEVER false Never!
    assert_eq!(
        pool.first_zero_until(&ir, &init, &Nat::from_u64(200), 0)
            .unwrap(),
        StopResult::UpTo(Nat::from_u64(200))
    );
    // Structurally-never variable v1 (refilled immediately by v2):
    assert_eq!(
        pool.first_zero_until(&ir, &init, &t_big, 1).unwrap(),
        StopResult::Never
    );
}

#[test]
fn wave23_proven_never_across_pair_resources_lift_and_feedback() {
    let mut pool = Pool::default();

    // 1) l0/resources.rs: zero-debit reservoir loop (v0 is reservoir, debit source v2=0, v1 self-loops).
    let res_never_ops = vec![
        op(&[0, 2], &[], &[3]),
        op(&[1], &[], &[4]),
        op(&[4], &[], &[1]),
    ];
    let res_never_ir = region_from_flat_ops(res_never_ops, 5);
    let r_init = nats(&[10, 3, 0, 0, 0]);
    assert_eq!(
        pool.evaluate(&res_never_ir, &r_init, &Nat::from_u64(50), Some(0))
            .unwrap()
            .first_zero,
        StopResult::Never
    );
    // Negative control: debit source v2 > 0 drains v0 at t=10 -> at T=5 MUST be UpTo(5)!
    let res_drain_ops = vec![
        op(&[0, 2], &[], &[3]),
        op(&[3], &[], &[2]),
        op(&[1], &[], &[4]),
        op(&[4], &[], &[1]),
    ];
    let res_drain_ir = region_from_flat_ops(res_drain_ops, 5);
    let rd_init = nats(&[10, 3, 1, 0, 0]);
    assert_eq!(
        pool.evaluate(&res_drain_ir, &rd_init, &Nat::from_u64(5), Some(0))
            .unwrap()
            .first_zero,
        StopResult::UpTo(Nat::from_u64(5))
    );
    assert_eq!(
        pool.evaluate(&res_drain_ir, &rd_init, &Nat::from_u64(20), Some(0))
            .unwrap()
            .first_zero,
        StopResult::Found(Nat::from_u64(10))
    );

    // 2) l0/pair_phases.rs: synchronized pair (0, 1) with gap 5 > 0 never debited (v2=0),
    //    vs negative control where gap drains at t=5 -> UpTo(3) at T=3 and Found(5) at T=10!
    let pair_ops = vec![
        op(&[0, 1], &[], &[2, 3]),
        op(&[2], &[], &[0]),
        op(&[3], &[], &[1]),
        op(&[4, 5], &[], &[6]),
        op(&[6], &[], &[5, 0]),
    ];
    let pair_ir = region_from_flat_ops(pair_ops, 7);
    let p_never = nats(&[2, 7, 0, 0, 0, 0, 0]);
    assert_eq!(
        assert_fz_parity(&mut pool, &pair_ir, &p_never, 30, 1, 80, "pair_never"),
        StopResult::Never
    );
    let p_drain = nats(&[2, 7, 0, 0, 10, 1, 0]);
    assert_eq!(
        assert_fz_parity(&mut pool, &pair_ir, &p_drain, 3, 4, 80, "pair_drain_before"),
        StopResult::UpTo(Nat::from_u64(3))
    );
    assert_eq!(
        assert_fz_parity(&mut pool, &pair_ir, &p_drain, 20, 4, 80, "pair_drain_hit"),
        StopResult::Found(Nat::from_u64(10))
    );

    // 3) hierarchy/lift.rs: L1 PureD0Tree with constant-refilled timer & non-zero sv -> Never!
    let lift_tree = vec![
        call_n(
            &[0],
            &[],
            &[1],
            vec![row_n(&[2], &[], &[3]), row_n(&[3], &[], &[2])],
        ),
        row_n(&[4], &[], &[0, 5]),
        row_n(&[5], &[], &[4]),
    ];
    let (lift_ir, lift_ord) = build_tree(&lift_tree);
    let lift_init = remap(&[2, 0, 1, 1, 2, 0], &lift_ord);
    let lift_res = try_eval_l1_resource_loop(
        &mut pool,
        &lift_ir,
        &lift_init,
        &Nat::from_u64(100),
        Some(idx_of(&lift_ord, 2)),
    )
    .unwrap()
    .expect("lift should handle constant-refilled L1 tree");
    assert_eq!(lift_res.first_zero, StopResult::Never);

    // 4) hierarchy/feedback_clock.rs + feedback_split.rs:
    //    True period-2 payload (6 -> 9, 7 -> 6, 9 -> 7): with v6=1, v7=0, v6 is 0 on odd ticks, 1 on even ticks!
    //    4a) Clock-conditional Never: constant-forever affine core paying a=2 ticks/step -> always even ticks -> Never!
    let cyc2_body = vec![
        row_n(&[6], &[], &[9]),
        row_n(&[7], &[], &[6]),
        row_n(&[9], &[], &[7]),
    ];
    let fb_even_tree = vec![
        call_n(&[0], &[], &[1], cyc2_body.clone()),
        row_n(&[2], &[], &[0, 3]),
        row_n(&[3], &[], &[2]),
        row_n(&[4, 5], &[], &[8]), // core delta makes it hierarchical L0+call
        row_n(&[8], &[], &[4, 5]), // self-sustaining delta -> core_forever!
    ];
    let (fb_ir, fb_ord) = build_tree(&fb_even_tree);
    let fb_init = remap(&[2, 0, 2, 0, 3, 3, 1, 0, 0, 0], &fb_ord);
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &fb_ir,
            &fb_init,
            50,
            idx_of(&fb_ord, 6),
            120,
            "fb_even_never"
        ),
        StopResult::Never
    );

    //    4b) Negative control (core NOT forever): reservoir v4 drains at t=10, changing payment from 2 to 1
    //        at t=11 -> odd tick -> v6 hits 0 at t=11! At T=6 MUST return UpTo(6), NEVER false Never!
    let fb_neg_tree = vec![
        call_n(&[0], &[], &[1], cyc2_body),
        row_n(&[4, 5], &[], &[0, 8]),
        row_n(&[8], &[], &[5]),
        row_n(&[2], &[], &[0, 3]),
        row_n(&[3], &[], &[2]),
    ];
    let (fb_neg_ir, fb_neg_ord) = build_tree(&fb_neg_tree);
    // While v4 > 0 (t=1..10): pays 1 (from v4,v5) + 1 (from v2) = 2 ticks/step (even => v6 > 0).
    // At t=11: v4 == 0, so pays only 1 tick (from v2) => total ticks = 21 (odd => v6 == 0)!
    let fb_neg_init = remap(&[2, 0, 1, 0, 10, 1, 1, 0, 0, 0], &fb_neg_ord);
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &fb_neg_ir,
            &fb_neg_init,
            6,
            idx_of(&fb_neg_ord, 6),
            40,
            "fb_neg_before_cut"
        ),
        StopResult::UpTo(Nat::from_u64(6))
    );
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &fb_neg_ir,
            &fb_neg_init,
            25,
            idx_of(&fb_neg_ord, 6),
            40,
            "fb_neg_after_cut"
        ),
        StopResult::Found(Nat::from_u64(12))
    );
}

#[test]
fn wave23_clocks_upto_cascade_and_no_false_never() {
    let mut pool = Pool::default();

    // Autonomous delta child: countdown v0 drained by unit v1 (hits 0 at tick 100),
    // driven by root paying 1 tick/step (v2 -> call, v3 -> v2,v4; v4 -> v3).
    let child_ir = region_from_flat_ops(vec![op(&[0, 1], &[], &[2]), op(&[2], &[], &[1])], 3);
    let drv_ir = region_from_flat_ops(
        vec![
            op(&[0], &[], &[1]),
            op(&[2], &[], &[0, 3]),
            op(&[3], &[], &[2]),
        ],
        4,
    );
    let drv_init = nats(&[1, 0, 1, 0]);
    let clk = ClockQuery {
        driver_region: &drv_ir,
        driver_init: &drv_init,
        paid_slot: 1,
    };
    let sub_in = nats(&[100, 1, 0]);

    // Horizon 10 < 100: MUST return Some(UpTo(10)) — NOT None (no cascade abort) and NOT Never!
    let r10 =
        resolve_autonomous_child_stop(&mut pool, &clk, &child_ir, &sub_in, 0, &Nat::from_u64(10))
            .unwrap();
    assert_eq!(r10, Some(StopResult::UpTo(Nat::from_u64(10))));

    // Horizon 120 >= 100: returns exact Found(100)!
    let r120 =
        resolve_autonomous_child_stop(&mut pool, &clk, &child_ir, &sub_in, 0, &Nat::from_u64(120))
            .unwrap();
    assert_eq!(r120, Some(StopResult::Found(Nat::from_u64(100))));

    // Full tree test: autonomous call peeling completes with UpTo(10) at T=10 and Found(100) at T=120!
    let full_tree = vec![
        call_n(
            &[0],
            &[],
            &[1],
            vec![row_n(&[4, 5], &[], &[6]), row_n(&[6], &[], &[5])],
        ),
        row_n(&[2], &[], &[0, 3]),
        row_n(&[3], &[], &[2]),
    ];
    let (full_ir, full_ord) = build_tree(&full_tree);
    let full_init = remap(&[1, 0, 1, 0, 100, 1, 0], &full_ord);
    let sv4 = idx_of(&full_ord, 4);
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &full_ir,
            &full_init,
            10,
            sv4,
            150,
            "auto_upto_10"
        ),
        StopResult::UpTo(Nat::from_u64(10))
    );
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &full_ir,
            &full_init,
            120,
            sv4,
            150,
            "auto_found_100"
        ),
        StopResult::Found(Nat::from_u64(100))
    );

    // Child whose stop var is never zeroed (v5 refilled every tick): returns Never!
    let sv5 = idx_of(&full_ord, 5);
    assert_eq!(
        assert_fz_parity(
            &mut pool,
            &full_ir,
            &full_init,
            10,
            sv5,
            150,
            "auto_never_v5"
        ),
        StopResult::Never
    );
}

#[test]
fn wave23_differential_oracle_d0_l0_l1_l2_zero_false_never() {
    let mut pool = Pool::default();
    let lim = Limits::default();
    let mut tested = 0usize;

    let ranges: [(u64, u64); 3] = [
        (1, 120),
        (4_293_974_850, 4_293_974_960),
        (18_446_744_073_708_551_616, 18_446_744_073_708_551_690),
    ];
    for (lo, hi) in ranges {
        for raw_pid in lo..hi {
            let Ok(ir) = pool.analyze(&Nat::from_u64(raw_pid), &lim, None) else {
                continue;
            };
            if ir.width == 0 || ir.width > 16 {
                continue;
            }
            let init: Vec<Nat> = (0..ir.width)
                .map(|i| Nat::from_u64(((i as u64 + raw_pid) % 5) + 1))
                .collect();
            for sv in 0..ir.width.min(4) {
                for &h in &[1u64, 7, 23] {
                    let lbl = format!("pid={raw_pid} sv={sv} h={h}");
                    let _ = assert_fz_parity(&mut pool, &ir, &init, h, sv, 90, &lbl);
                }
            }
            tested += 1;
        }
    }
    assert!(tested >= 250, "expected >= 250 PIDs tested, got {tested}");
}
